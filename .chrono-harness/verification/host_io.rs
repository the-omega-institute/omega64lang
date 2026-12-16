#[path = "proof_io.rs"]
mod proof_io;
#[path = "setup_io.rs"]
mod setup_io;
use super::{binding_action, link_action, request_action, HostCheck};
use std::ffi::{OsStr, OsString};
use std::io::{self, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::ExitStatusExt;
use std::process::{Command, ExitStatus, Stdio};

const REQUESTS: &str = r#"
    if length == 1 and (.[0] | type == "array")
    then .[0]
    else error("expected one mise tool request array")
    end"#;
const BINDING: &str = r#"
    if length == 1 and (.[0] | type == "object")
    then .[0] | [.repository, .base]
    else error("expected one chrono-pr configuration object")
    end"#;

pub(super) struct Entry {
    pub(super) script: OsString,
    pub(super) args: Vec<OsString>,
}

pub(super) fn code(status: ExitStatus) -> i32 {
    status
        .code()
        .unwrap_or_else(|| 128 + status.signal().unwrap_or(0))
}

impl Entry {
    pub(super) fn diagnostic(&self, line: u32, name: &OsStr, reason: &str) {
        let mut stderr = io::stderr().lock();
        let _ = stderr.write_all(self.script.as_bytes());
        let _ = if cfg!(target_os = "macos") {
            write!(stderr, ": line {line}: ")
        } else {
            write!(stderr, ": {line}: ")
        };
        let _ = stderr.write_all(name.as_bytes());
        let _ = writeln!(stderr, ": {reason}");
    }

    fn argument(
        &self,
        n: usize,
        message: &str,
        require_nonempty: bool,
        line: u32,
    ) -> Result<&OsStr, i32> {
        if let Some(value) = self.args.get(n - 1) {
            if !require_nonempty || !value.is_empty() {
                return Ok(value);
            }
        }
        self.diagnostic(line, OsStr::new(&n.to_string()), message);
        Err(if cfg!(target_os = "macos") { 1 } else { 2 })
    }

    pub(super) fn failed_launch(&self, line: u32, program: &OsStr, error: io::Error) -> i32 {
        let (status, reason) = match error.kind() {
            io::ErrorKind::NotFound
                if cfg!(target_os = "macos") && program.as_bytes().contains(&b'/') =>
            {
                (1, "No such file or directory")
            }
            io::ErrorKind::NotFound if cfg!(target_os = "macos") => (127, "command not found"),
            io::ErrorKind::NotFound => (127, "not found"),
            io::ErrorKind::PermissionDenied => (126, "Permission denied"),
            _ => {
                self.diagnostic(line, program, &error.to_string());
                return 1;
            }
        };
        self.diagnostic(line, program, reason);
        status
    }

    pub(super) fn capture_status(
        &self,
        command: &mut Command,
        line: u32,
        input: Option<&[u8]>,
    ) -> Result<(ExitStatus, Vec<u8>), i32> {
        if input.is_some() {
            command.stdin(Stdio::piped());
        }
        command.stdout(Stdio::piped());
        let mut child = command
            .spawn()
            .map_err(|e| self.failed_launch(line, command.get_program(), e))?;
        let output = if let (Some(mut pipe), Some(bytes)) = (child.stdin.take(), input) {
            std::thread::scope(|scope| {
                let writer = scope.spawn(move || pipe.write_all(bytes));
                let output = child.wait_with_output();
                if let Err(e) = writer.join().unwrap() {
                    if e.kind() != io::ErrorKind::BrokenPipe {
                        return Err(e);
                    }
                }
                output
            })
        } else {
            child.wait_with_output()
        };
        let output = output.map_err(|e| {
            eprintln!("{e}");
            1
        })?;
        Ok((output.status, output.stdout))
    }

    fn capture(
        &self,
        mut command: Command,
        line: u32,
        input: Option<&[u8]>,
    ) -> Result<Vec<u8>, i32> {
        let (status, stdout) = self.capture_status(&mut command, line, input)?;
        if status.success() {
            Ok(stdout)
        } else {
            Err(code(status))
        }
    }

    fn run(&self) -> Result<i32, i32> {
        let mut readlink = Command::new("readlink");
        readlink.args(["-n", "AGENTS.md"]);
        let link = self.capture(readlink, 6, None).unwrap_or_default();
        if link_action(&link) == HostCheck::RejectLink {
            eprintln!("AGENTS.md must be a symbolic link to CLAUDE.md");
            return Ok(1);
        }

        let mut mise = Command::new("mise");
        mise.args(["ls", "--current", "--json", "http:chrono-pr"]);
        let mut requests = self.capture(mise, 12, None)?;
        trim_newlines(&mut requests);
        requests.push(b'\n');
        let mut selection = Command::new("jq");
        selection.args(["-cs", REQUESTS]);
        // The original multiline substitution is reported at its opening line by
        // dash and its closing line by the macOS sh.
        let selection_line = if cfg!(target_os = "macos") { 17 } else { 13 };
        let mut selected = self.capture(selection, selection_line, Some(&requests))?;
        trim_newlines(&mut selected);
        if request_action(&selected) == HostCheck::SkipPr {
            return Ok(0);
        }

        let mut jq = Command::new("jq");
        jq.args(["-cs", BINDING, ".chrono-harness/pr.json"]);
        let binding_line = if cfg!(target_os = "macos") { 26 } else { 22 };
        let mut binding = self.capture(jq, binding_line, None)?;
        trim_newlines(&mut binding);
        let repo = self.argument(1, "missing host repository", false, 27)?;
        let base = self.argument(2, "missing host default branch", false, 27)?;
        let mut jq = Command::new("jq");
        jq.args(["-cn", "--arg", "repo"])
            .arg(repo)
            .args(["--arg", "base"])
            .arg(base)
            .arg("[$repo, $base]");
        let mut expected = self.capture(jq, 27, None)?;
        trim_newlines(&mut expected);
        if binding_action(&binding, &expected) == HostCheck::RejectBinding {
            eprintln!("chrono-pr repository or base differs from this GitHub host");
            return Ok(1);
        }
        let program = self.argument(3, "missing verified chrono-pr executable", true, 32)?;
        let status = Command::new(program)
            .arg("pr-reminders")
            .status()
            .map_err(|e| self.failed_launch(32, program, e))?;
        Ok(code(status))
    }
}

fn trim_newlines(bytes: &mut Vec<u8>) {
    while bytes.last() == Some(&b'\n') {
        bytes.pop();
    }
}

pub(super) fn check() -> i32 {
    let mut args = std::env::args_os().skip(1);
    let first = args.next().unwrap_or_default();
    let setup = first == "--setup";
    let proof = first == "--proof";
    let entry = Entry {
        script: if setup || proof {
            args.next().unwrap_or_default()
        } else {
            first
        },
        args: args.collect(),
    };
    (if proof {
        proof_io::run(&entry)
    } else if setup {
        setup_io::run(&entry)
    } else {
        entry.run()
    })
    .unwrap_or_else(|code| code)
}
