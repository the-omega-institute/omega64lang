use super::ci_bootstrap::{self as policy, Linked, Platform};
use super::host_io::{code, Entry};
use std::env;
use std::ffi::{CString, OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};

const BIN: &str = ".chrono-harness/bin";
const CI: &str = ".chrono-harness/ci/github.json";
const MISE_URL: &str =
    "https://github.com/jdx/mise/releases/download/v2026.11.12/mise-v2026.11.12-linux-x64";
const MISE_CHECK: &[u8] =
    b"9c12c24f5eac6b6357e5265e2629166cc3005459037f5d747680a99e375ff2ab  mise\n";
const TOOLS: &str = r#".tools[].program | select(startswith(".chrono-harness/bin/"))"#;
const PROFILE_TOOLS: &str = r#".policy.tools[]? | select(startswith(".chrono-harness/bin/"))"#;

type Result<T> = std::result::Result<T, i32>;

fn command(name: &str, args: &[&str]) -> Command {
    let mut command = Command::new(name);
    command.args(args);
    command
}

fn joined(prefix: impl AsRef<OsStr>, suffix: impl AsRef<OsStr>) -> OsString {
    let mut value = prefix.as_ref().to_owned();
    value.push(suffix);
    value
}

fn checked(status: ExitStatus) -> Result<()> {
    if status.success() {
        Ok(())
    } else {
        Err(code(status))
    }
}

fn system_error(err: io::Error) -> i32 {
    eprintln!("{err}");
    1
}

fn shell_value(mut value: Vec<u8>) -> OsString {
    value.retain(|&byte| byte != 0);
    while value.last() == Some(&b'\n') {
        value.pop();
    }
    OsString::from_vec(value)
}

fn has_mise() -> bool {
    unsafe extern "C" {
        fn access(path: *const std::ffi::c_char, mode: i32) -> i32;
    }
    env::split_paths(&env::var_os("PATH").unwrap_or_default()).any(|dir| {
        let candidate = dir.join("mise");
        candidate.is_file()
            && CString::new(candidate.as_os_str().as_bytes())
                .is_ok_and(|c| unsafe { access(c.as_ptr(), 1) == 0 })
    })
}

impl Entry {
    fn execute(&self, cmd: &mut Command, line: u32) -> Result<()> {
        checked(
            cmd.status()
                .map_err(|e| self.failed_launch(line, cmd.get_program(), e))?,
        )
    }

    fn collect(
        &self,
        cmd: &mut Command,
        line: u32,
        input: Option<&[u8]>,
    ) -> Result<(ExitStatus, OsString)> {
        self.capture_status(cmd, line, input)
            .map(|(status, out)| (status, shell_value(out)))
    }

    fn value(&self, cmd: &mut Command, line: u32) -> Result<OsString> {
        let (status, value) = self.collect(cmd, line, None)?;
        checked(status)?;
        Ok(value)
    }

    fn required(&self, key: &str, message: &str, line: u32) -> Result<OsString> {
        env::var_os(key).filter(|v| !v.is_empty()).ok_or_else(|| {
            self.diagnostic(line, OsStr::new(key), message);
            if cfg!(target_os = "macos") {
                1
            } else {
                2
            }
        })
    }

    fn path_file(&self, path: &OsStr, line: u32) -> Result<File> {
        OpenOptions::new()
            .append(true)
            .create(true)
            .open(path)
            .map_err(|e| {
                let message = e.to_string();
                let reason = message.split(" (os error ").next().unwrap_or(&message);
                if cfg!(target_os = "macos") {
                    self.diagnostic(line, path, reason);
                    1
                } else {
                    let mut stderr = io::stderr().lock();
                    let _ = stderr.write_all(self.script.as_bytes());
                    let _ = write!(stderr, ": {line}: cannot create ");
                    let _ = stderr.write_all(path.as_bytes());
                    let _ = writeln!(
                        stderr,
                        ": {}",
                        if e.kind() == io::ErrorKind::NotFound {
                            "Directory nonexistent"
                        } else {
                            reason
                        }
                    );
                    2
                }
            })
    }

    fn append_path(&self, path: &OsStr, value: &OsStr, line: u32) -> Result<()> {
        let mut file = self.path_file(path, line)?;
        file.write_all(value.as_bytes())
            .and_then(|()| file.write_all(b"\n"))
            .map_err(system_error)
    }

    fn bootstrap_mise(&self) -> Result<()> {
        if has_mise() {
            return Ok(());
        }
        let temp = self.required("RUNNER_TEMP", "install mise to use the checks locally", 6)?;
        let manager = self.value(
            command("mktemp", &["-d"]).arg(joined(temp, "/template-mise.XXXXXXXX")),
            7,
        )?;
        let binary = joined(&manager, "/mise");
        self.execute(
            command(
                "curl",
                &[
                    "--fail",
                    "--silent",
                    "--show-error",
                    "--location",
                    MISE_URL,
                    "--output",
                ],
            )
            .arg(&binary),
            8,
        )?;
        let mut verify = command("sha256sum", &["-c", "-"]);
        verify.current_dir(&manager).stdin(Stdio::piped());
        let mut child = verify
            .spawn()
            .map_err(|e| self.failed_launch(12, verify.get_program(), e))?;
        if let Some(mut pipe) = child.stdin.take() {
            let _ = pipe.write_all(MISE_CHECK);
        }
        checked(child.wait().map_err(system_error)?)?;
        self.execute(command("chmod", &["700"]).arg(&binary), 13)?;
        env::set_var(
            "PATH",
            joined(
                joined(&manager, ":"),
                env::var_os("PATH").unwrap_or_default(),
            ),
        );
        let file = self.required("GITHUB_PATH", "missing Actions path file", 15)?;
        self.append_path(&file, &manager, 15)
    }

    fn programs(&self, standalone: bool) -> Result<OsString> {
        self.execute(&mut command("mkdir", &["-p", BIN]), 19)?;
        // Command substitution in the original case expression retained stdout
        // even when uname exited nonzero.
        let uname = |opt| {
            self.collect(&mut command("uname", &[opt]), 21, None)
                .map(|(_, out)| out)
                .unwrap_or_default()
        };
        let platform = match policy::platform(uname("-s").as_bytes(), uname("-m").as_bytes()) {
            Platform::Linux => "linux-x86_64",
            Platform::Macos => "macos-aarch64",
            Platform::Unsupported => {
                eprintln!("Unsupported installation platform.");
                return Err(1);
            }
        };
        let config = self.value(
            &mut command(
                "jq",
                &[
                    "-er",
                    "--arg",
                    "platform",
                    platform,
                    ".platforms[$platform]",
                    ".chrono-harness/config.json",
                ],
            ),
            26,
        )?;
        let mut programs = self.value(command("jq", &["-r", TOOLS]).arg(config), 27)?;
        if programs.is_empty() {
            eprintln!("Missing registered host tools.");
            return Err(2);
        }
        if standalone {
            let profile =
                self.value(&mut command("jq", &["-er", ".standalone_profile", CI]), 31)?;
            let extra = self.value(command("jq", &["-r", PROFILE_TOOLS]).arg(profile), 32)?;
            if !extra.is_empty() {
                programs.push("\n");
                programs.push(extra);
            }
        }
        Ok(programs)
    }

    fn bind(&self) -> Result<()> {
        self.bootstrap_mise()?;
        let actions = env::var_os("GITHUB_ACTIONS").unwrap_or_default();
        let job = env::var_os("GITHUB_JOB").unwrap_or_default();
        let mode = policy::mode(
            actions.as_bytes(),
            job.as_bytes(),
            self.args.first().map(|a| a.as_bytes()),
        );
        let programs = self.programs(mode.standalone)?;
        let entries = || {
            programs
                .as_bytes()
                .split(|&byte| byte == b'\n')
                .map(OsStr::from_bytes)
        };
        if mode.hosted {
            let mut install = command("mise", &["install"]);
            for program in entries() {
                let name = tool_name(program, b"Invalid registered tool path: ")?;
                install.arg(joined("http:", name));
            }
            self.execute(&mut command("mise", &["trust"]), 50)?;
            self.execute(&mut install, 51)?;
        }
        let mut linked = Linked {
            ci: false,
            runner: false,
        };
        for program in entries() {
            let name = tool_name(program, b"Invalid tool path: ")?;
            if mode.installed {
                let selected = self.value(
                    command("mise", &["ls", "--current", "--json"]).arg(joined("http:", name)),
                    60,
                )?;
                let data = joined(selected, "\n");
                // This substitution was inside a test for the text "0": jq's
                // diagnostic is visible and its status does not stop the loop.
                let length = self
                    .collect(
                        &mut command("jq", &["-er", "length"]),
                        61,
                        Some(data.as_bytes()),
                    )
                    .map(|(_, out)| out)
                    .unwrap_or_default();
                if !policy::should_link(length.as_bytes()) {
                    continue;
                }
            }
            let installed = self.value(command("mise", &["which"]).arg(name), 63)?;
            let path = Path::new(program);
            if policy::occupied(
                path.exists(),
                fs::symlink_metadata(path).is_ok_and(|m| m.is_symlink()),
            ) {
                return Err(path_message(
                    b"A file already occupies the registered tool path: ",
                    program,
                ));
            }
            self.execute(command("ln", &["-sfn"]).arg(&installed).arg(program), 68)?;
            linked.record(name.as_bytes());
        }
        if let Some(path) = env::var_os("GITHUB_PATH").filter(|v| !v.is_empty()) {
            if mode.hosted {
                let pwd = env::var_os("PWD").unwrap_or_default();
                self.append_path(&path, &joined(pwd, "/.chrono-harness/bin"), 78)?;
            } else {
                let file = self.path_file(&path, 80)?;
                self.execute(command("mise", &["bin-paths"]).stdout(file), 80)?;
            }
        }
        if linked.generate(&mode) {
            self.execute(
                &mut command(
                    ".chrono-harness/bin/chrono-ci",
                    &["generate", "--host-root", ".", "--config", CI],
                ),
                86,
            )?;
        }
        Ok(())
    }
}

fn path_message(prefix: &[u8], program: &OsStr) -> i32 {
    let mut stderr = io::stderr().lock();
    let _ = stderr.write_all(prefix);
    // sh echo expands backslashes in the path, including octal bytes and
    // the stop-output escape. macOS sh additionally accepts hex bytes.
    let mut bytes = program.as_bytes().iter().copied().peekable();
    while let Some(byte) = bytes.next() {
        if byte != b'\\' {
            let _ = stderr.write_all(&[byte]);
            continue;
        }
        let escaped = match bytes.peek().copied() {
            Some(b'c') => return 1,
            Some(b'a') => 7,
            Some(b'b') => 8,
            Some(b'f') => 12,
            Some(b'n') => 10,
            Some(b'r') => 13,
            Some(b't') => 9,
            Some(b'v') => 11,
            Some(b'\\') => b'\\',
            Some(radix @ (b'0' | b'x')) if radix == b'0' || cfg!(target_os = "macos") => {
                bytes.next();
                let (base, max) = if radix == b'0' { (8, 3) } else { (16, 2) };
                let mut n = 0u8;
                let mut count = 0;
                while count < max {
                    let Some(value) = bytes.peek().and_then(|&b| char::from(b).to_digit(base))
                    else {
                        break;
                    };
                    bytes.next();
                    n = n.wrapping_mul(base as u8).wrapping_add(value as u8);
                    count += 1;
                }
                if radix == b'x' && count == 0 {
                    let _ = stderr.write_all(b"\\x");
                } else {
                    let _ = stderr.write_all(&[n]);
                }
                continue;
            }
            _ => {
                let _ = stderr.write_all(b"\\");
                continue;
            }
        };
        bytes.next();
        let _ = stderr.write_all(&[escaped]);
    }
    let _ = stderr.write_all(b"\n");
    1
}

fn tool_name<'a>(program: &'a OsStr, error: &[u8]) -> Result<&'a OsStr> {
    let bytes = program.as_bytes();
    let name = bytes.strip_prefix(b".chrono-harness/bin/").unwrap_or(bytes);
    if policy::valid_name(name) {
        Ok(OsStr::from_bytes(name))
    } else {
        Err(path_message(error, program))
    }
}

pub(super) fn check() -> i32 {
    let mut args = env::args_os().skip(1);
    let entry = Entry {
        script: args.next().unwrap_or_default(),
        args: args.collect(),
    };
    entry.bind().err().unwrap_or(0)
}
