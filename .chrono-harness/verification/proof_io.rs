use super::setup_io::{checked, command, install_traps, interrupted, redirect_error, substitution};
use super::{trim_newlines, Entry};
use crate::proof_driver::{first, mode, next, Mode, Step};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::process::Command;

const ROOT: &str = ".chrono-harness/verification/template_setup.rs";
const MANIFEST: &str = ".chrono-harness/verification/link-observer/Cargo.toml";
const SETUP: (&str, &str) = ("setup.sh", ".chrono-harness/setup.sh");
const MISE: (&str, &str) = (
    "template-bootstrap.toml",
    ".config/mise/conf.d/template-bootstrap.toml",
);
const HOST: (&str, &str) = (
    "check-template-host.sh",
    ".chrono-harness/check-template-host.sh",
);

fn proof_args(command: &mut Command, stage: &Path) {
    command
        .args([
            "--no-cheating",
            "--no-external-by-default",
            "--compile",
            "--edition=2021",
            "-o",
        ])
        .arg(stage.join("template-setup"))
        .arg(ROOT);
}

struct Driver<'a> {
    entry: &'a Entry,
    stage: &'a Path,
}

impl Driver<'_> {
    fn project(&self, arg: Option<&str>, file: &str, line: u32) -> Result<(), i32> {
        let output = self.stage.join(file);
        let file = File::create(&output)
            .map_err(|e| redirect_error(self.entry, line, &output, e, true))?;
        let mut cmd = Command::new(self.stage.join("template-setup"));
        cmd.args(arg).stdout(file);
        checked(self.entry, &mut cmd, line)
    }

    fn copy(&self, projection: (&str, &str), line: u32) -> Result<(), i32> {
        checked(
            self.entry,
            Command::new("cp")
                .arg(self.stage.join(projection.0))
                .arg(projection.1),
            line,
        )
    }

    fn step(&self, step: Step) -> Result<(), i32> {
        match step {
            Step::Compile => {
                let mut cmd = command("mise", &["exec", "--", "verus"]);
                proof_args(&mut cmd, self.stage);
                checked(self.entry, &mut cmd, 14)
            }
            Step::Test | Step::Build => {
                let (operation, line) = if step == Step::Test {
                    ("test", 19)
                } else {
                    ("build", 20)
                };
                checked(
                    self.entry,
                    &mut command(
                        "mise",
                        &[
                            "exec",
                            "--",
                            "cargo",
                            "+1.100.1",
                            operation,
                            "--locked",
                            "--manifest-path",
                            MANIFEST,
                        ],
                    ),
                    line,
                )
            }
            Step::Observe => {
                let Some(dir) = self.entry.args.get(1).filter(|d| !d.is_empty()) else {
                    self.entry.diagnostic(
                        21,
                        OsStr::new("output"),
                        "missing Linux observation directory",
                    );
                    // macOS sh exits this failed parameter expansion with the
                    // preceding successful build status after the EXIT trap.
                    return Err(if cfg!(target_os = "macos") { 0 } else { 2 });
                };
                let mut cmd = command("mise", &["exec", "--"]);
                cmd.arg(self.stage.join("observer-target/debug/observe-linux-link"))
                    .arg(dir)
                    .arg(self.stage);
                proof_args(&mut cmd, self.stage);
                checked(self.entry, &mut cmd, 21)
            }
            Step::Setup => self.project(None, SETUP.0, 29),
            Step::Mise => self.project(Some("--mise"), MISE.0, 30),
            Step::Host => self.project(Some("--host-check"), HOST.0, 31),
            Step::Compare => checked(
                self.entry,
                Command::new(self.stage.join("template-setup"))
                    .arg("--compare")
                    .arg(self.stage),
                35,
            ),
            Step::CopySetup => self.copy(SETUP, 38),
            Step::CopyMise => self.copy(MISE, 39),
            Step::CopyHost => self.copy(HOST, 40),
            Step::Reject => {
                eprintln!("usage: sh .chrono-harness/verification/check.sh [--write | --observe-linux DIR]");
                Err(2)
            }
            Step::Done | Step::Failed => unreachable!(),
        }
    }

    fn run(&self, mode: Mode) -> Result<i32, i32> {
        if mode == Mode::Observe {
            env::set_var("CARGO_TARGET_DIR", self.stage.join("observer-target"));
        }
        let mut step = first(mode);
        loop {
            let result = self.step(step);
            step = next(mode, step, result.is_ok());
            match step {
                Step::Done => return Ok(0),
                Step::Failed => return Err(result.unwrap_err()),
                _ => (),
            }
        }
    }
}

pub(super) fn run(entry: &Entry) -> Result<i32, i32> {
    // In cd's argument, shell command substitution uses dirname's output
    // regardless of its exit code.
    let mut dirname = Command::new("dirname");
    dirname.arg(&entry.script);
    let mut dir = entry
        .capture_status(&mut dirname, 3, None)
        .map(|(_, out)| out)
        .unwrap_or_default();
    trim_newlines(&mut dir);
    dir.extend(b"/../..");
    let root = OsString::from_vec(dir);
    env::set_current_dir(&root).map_err(|e| {
        if cfg!(target_os = "macos") {
            entry.diagnostic(
                3,
                &OsString::from(format!("cd: {}", root.to_string_lossy())),
                e.to_string()
                    .split(" (os error")
                    .next()
                    .unwrap_or("cannot cd"),
            );
            1
        } else {
            let mut message = OsString::from("cd: can't cd to ");
            message.push(&root);
            eprint!(
                "{}: 3: {}\n",
                entry.script.to_string_lossy(),
                message.to_string_lossy()
            );
            2
        }
    })?;
    if let Ok(pwd) = env::current_dir() {
        env::set_var("PWD", pwd);
    }
    let mut temp = env::var_os("RUNNER_TEMP")
        .filter(|p| !p.is_empty())
        .or_else(|| env::var_os("TMPDIR").filter(|p| !p.is_empty()))
        .unwrap_or_else(|| OsString::from("/tmp"));
    temp.push("/chrono-template-proof.XXXXXXXX");
    let mut mktemp = command("mktemp", &["-d"]);
    mktemp.arg(temp);
    let stage = PathBuf::from(substitution(entry, mktemp, 4)?);
    install_traps();
    let selected = mode(entry.args.first().map_or(b"", |s| s.as_bytes()));
    let result = Driver {
        entry,
        stage: &stage,
    }
    .run(selected);
    let line = if cfg!(target_os = "macos") { 43 } else { 1 };
    checked(entry, command("rm", &["-rf", "--"]).arg(&stage), line)?;
    interrupted()?;
    result
}
