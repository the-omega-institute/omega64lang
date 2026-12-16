use super::{code, trim_newlines, Entry};
use crate::{disabled_bootstrap, digest_end, next, setup_source, Bootstrap, Next};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::io::{self, Write};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};

static INTERRUPTED: AtomicBool = AtomicBool::new(false);
extern "C" fn interrupt(_: i32) {
    INTERRUPTED.store(true, Ordering::Relaxed);
}
extern "C" {
    fn signal(signum: i32, handler: usize) -> usize;
}

pub(super) fn install_traps() {
    // POSIX sh defers HUP, INT and TERM while the foreground command runs.
    // Signals ignored on entry to the shell stay ignored.
    for number in [1, 2, 15] {
        unsafe {
            if signal(number, interrupt as *const () as usize) == 1 {
                signal(number, 1);
            }
        }
    }
}

pub(super) fn interrupted() -> Result<(), i32> {
    if INTERRUPTED.load(Ordering::Relaxed) {
        Err(1)
    } else {
        Ok(())
    }
}

pub(super) fn command(program: &str, args: &[&str]) -> Command {
    let mut cmd = Command::new(program);
    cmd.args(args);
    cmd
}

pub(super) fn checked(entry: &Entry, cmd: &mut Command, line: u32) -> Result<(), i32> {
    let status = cmd
        .status()
        .map_err(|e| entry.failed_launch(line, cmd.get_program(), e))?;
    interrupted()?;
    if status.success() {
        Ok(())
    } else {
        Err(code(status))
    }
}

pub(super) fn substitution(entry: &Entry, cmd: Command, line: u32) -> Result<OsString, i32> {
    let mut value = entry.capture(cmd, line, None)?;
    interrupted()?;
    trim_newlines(&mut value);
    Ok(OsString::from_vec(value))
}

pub(super) fn redirect_error(entry: &Entry, line: u32, path: &Path, error: io::Error, writing: bool) -> i32 {
    let message = error.to_string();
    let description = message.split(" (os error ").next().unwrap_or(&message);
    if cfg!(target_os = "macos") {
        entry.diagnostic(line, path.as_os_str(), description);
        1
    } else {
        let mut target = OsString::from(if writing {
            "cannot create "
        } else {
            "cannot open "
        });
        target.push(path);
        entry.diagnostic(
            line,
            &target,
            if error.kind() == io::ErrorKind::NotFound {
                if writing { "Directory nonexistent" } else { "No such file" }
            } else {
                description
            },
        );
        2
    }
}

fn save_pin(entry: &Entry, cmd: &mut Command, pin: &Path, line: u32) -> Result<(), i32> {
    let output = File::create(pin).map_err(|e| redirect_error(entry, line, pin, e, true))?;
    checked(entry, cmd.stdout(output), line)
}

fn available(program: &str) -> bool {
    env::split_paths(&env::var_os("PATH").unwrap_or_default()).any(|prefix| {
        std::fs::metadata(prefix.join(program))
            .is_ok_and(|f| f.is_file() && f.permissions().mode() & 0o111 != 0)
    })
}

fn verify_pin(entry: &Entry, executable: &OsStr, pin: &Path) -> Result<bool, i32> {
    let (mut sum, line) = if available("sha256sum") {
        (Command::new("sha256sum"), 35)
    } else {
        (command("shasum", &["-a", "256"]), 37)
    };
    let path = Path::new(executable);
    sum.stdin(File::open(path).map_err(|e| redirect_error(entry, line, path, e, false))?);
    let record = substitution(entry, sum, line)?;
    let digest = &record.as_bytes()[..digest_end(record.as_bytes())];
    let mut text = b"sha256:".to_vec();
    text.extend_from_slice(digest);
    text.push(b'\n');
    let mut cmp = command("cmp", &["-s", "-"]);
    cmp.arg(pin).stdin(Stdio::piped());
    match cmp.spawn() {
        Ok(mut child) => {
            let _ = child.stdin.take().unwrap().write_all(&text);
            let result = child.wait().map_err(|err| {
                eprintln!("{err}");
                1
            })?;
            interrupted()?;
            Ok(result.success())
        }
        Err(err) => {
            entry.failed_launch(39, OsStr::new("cmp"), err);
            Ok(false)
        }
    }
}

fn setup(entry: &Entry, platform: &OsStr, scratch: &Path) -> Result<i32, i32> {
    let pin = scratch.join("pin");
    let mut key = OsString::from("tools.\"http:chrono-host-bootstrap\".platforms.");
    key.push(platform);
    key.push(".checksum");
    let disabled = substitution(
        entry,
        command("mise", &["settings", "get", "disable_tools"]),
        9,
    )?;
    let Some(source) = setup_source(entry.args.len(), disabled_bootstrap(disabled.as_bytes())) else {
        eprintln!("expected a platform and optional Action executable and recipe");
        return Err(2);
    };
    let executable = match source {
        Bootstrap::ActionFixed => {
            let mut cfg = command("mise", &["config", "get", "--file"]);
            save_pin(entry, cfg.arg(&entry.args[2]).arg(&key), &pin, 13)?;
            entry.args[1].clone()
        }
        Bootstrap::TemporaryFixed => {
            let recipe = scratch.join("mise.toml");
            let once = scratch.join("once");
            checked(
                entry,
                command("cp", &[".config/mise/conf.d/chrono-harness.toml"]).arg(&recipe),
                21,
            )?;
            save_pin(
                entry,
                command("mise", &["config", "get", "--file"])
                    .arg(&recipe)
                    .arg(&key),
                &pin,
                22,
            )?;
            let mut trusted = scratch.as_os_str().to_owned();
            if let Some(old) =
                env::var_os("MISE_TRUSTED_CONFIG_PATHS").filter(|old| !old.is_empty())
            {
                trusted.push(":");
                trusted.push(old);
            }
            checked(
                entry,
                command("mise", &["-C"])
                    .arg(scratch)
                    .args(["install-into", "http:chrono-host-bootstrap"])
                    .arg(&once)
                    .env("MISE_TRUSTED_CONFIG_PATHS", trusted)
                    .env("MISE_DISABLE_TOOLS", ""),
                24,
            )?;
            once.join("chrono-host-bootstrap").into_os_string()
        }
        // The generated mise expression already resolves the selected or fixed pin.
        Bootstrap::InstalledFixed | Bootstrap::InstalledDynamic => {
            save_pin(
                entry,
                &mut command("mise", &["vars", "template_bootstrap_checksum"]),
                &pin,
                28,
            )?;
            substitution(
                entry,
                command("mise", &["which", "chrono-host-bootstrap"]),
                29,
            )?
        }
    };
    match next(verify_pin(entry, &executable, &pin)?, false, false) {
        Next::Prepare => {
            let repository = substitution(
                entry,
                command(
                    "jq",
                    &[
                        "-er",
                        ".template_branch_binding.template_repository",
                        ".chrono-harness/ci/github.json",
                    ],
                ),
                40,
            )?;
            checked(
                entry,
                Command::new(executable)
                    .args(["prepare-template", "--template-repository"])
                    .arg(repository),
                41,
            )?;
        }
        Next::RejectChecksum => {
            eprintln!("template setup executable checksum differs from the mise pin");
            return Err(2);
        }
        _ => unreachable!(),
    }
    let retention = ".chrono-harness/setup-check-retention.sh";
    if let Next::InitializeRetention = next(true, true, Path::new(retention).is_file()) {
        checked(entry, &mut command("sh", &[retention]), 47)?;
    }
    Ok(0)
}

pub(super) fn run(entry: &Entry) -> Result<i32, i32> {
    let platform = entry.argument(1, "missing mise platform", true, 5)?;
    let scratch = PathBuf::from(substitution(
        entry,
        command("mktemp", &["-d", "/tmp/chrono-template.XXXXXXXX"]),
        6,
    )?);
    install_traps();
    let outcome = setup(entry, platform, &scratch);
    let mut cleanup = command("rm", &["-rf", "--"]);
    let line = if cfg!(target_os = "macos") { 49 } else { 1 };
    checked(entry, cleanup.arg(&scratch), line)?;
    interrupted()?;
    outcome
}
