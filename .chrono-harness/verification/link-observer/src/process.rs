use crate::Result;
use crate::files::Name;
use serde::Serialize;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, Write};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::Path;
use std::process::{Command, Stdio};

/// Native execution is the single mockable boundary. Named output streams go
/// directly into their artifact files, including when a command fails.
pub trait Runner {
    fn linker_inputs(&self, depfile: &Path, stage: &Path) -> Result<Vec<crate::files::Input>> {
        crate::files::linker_inputs(depfile, &stage.canonicalize()?)
    }

    fn json_bytes(&self, raw: String, pretty: bool) -> Result<Vec<u8>> {
        if pretty {
            Ok(format!("{raw}\n").into_bytes())
        } else {
            Ok(raw.into_bytes())
        }
    }

    fn invoke(
        &self,
        args: &[OsString],
        exe: Option<&OsStr>,
        input: Option<&[u8]>,
        outputs: Option<(&Path, &Path)>,
    ) -> Result<(i32, Vec<u8>)>;
}

pub fn encoded(runner: &dyn Runner, value: &impl Serialize, pretty: bool) -> Result<Vec<u8>> {
    let raw = if pretty {
        serde_json::to_string_pretty(value)?
    } else {
        serde_json::to_string(value)?
    };
    runner.json_bytes(raw, pretty)
}

pub fn write_record(runner: &dyn Runner, path: &Path, value: &impl Serialize) -> Result<()> {
    fs::write(path, encoded(runner, value, true)?)?;
    Ok(())
}

pub struct Native;
impl Runner for Native {
    fn invoke(
        &self,
        args: &[OsString],
        exe: Option<&OsStr>,
        input: Option<&[u8]>,
        outputs: Option<(&Path, &Path)>,
    ) -> Result<(i32, Vec<u8>)> {
        let mut cmd = Command::new(exe.unwrap_or(&args[0]));
        cmd.arg0(&args[0]).args(&args[1..]);
        if input.is_some() {
            cmd.stdin(Stdio::piped());
        }
        if let Some((out, err)) = outputs {
            cmd.stdout(fs::File::create(out)?)
                .stderr(fs::File::create(err)?);
        } else {
            cmd.stdout(Stdio::piped());
        }
        let mut child = cmd.spawn()?;
        let write_result = input.map(|data| child.stdin.take().unwrap().write_all(data));
        let result = child.wait_with_output()?;
        if let Some(Err(error)) = write_result {
            if error.kind() != io::ErrorKind::BrokenPipe {
                return Err(error.into());
            }
        }
        let rc = result
            .status
            .code()
            .unwrap_or_else(|| -result.status.signal().unwrap());
        Ok((rc, result.stdout))
    }
}

#[derive(Debug)]
pub struct ChildFailure(pub i32);
impl std::fmt::Display for ChildFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "child exited {}", self.0)
    }
}
impl std::error::Error for ChildFailure {}

pub struct Commands<'a> {
    pub runner: &'a dyn Runner,
    pub output: &'a Path,
    pub stdout: &'a mut dyn Write,
    pub stderr: &'a mut dyn Write,
}

impl Commands<'_> {
    pub fn run(
        &mut self,
        name: &str,
        argv: &[OsString],
        executable: Option<&OsStr>,
        show: bool,
    ) -> Result<Vec<u8>> {
        let stdout = self.output.join(format!("{name}.stdout"));
        let stderr = self.output.join(format!("{name}.stderr"));
        let (rc, _) = self
            .runner
            .invoke(argv, executable, None, Some((&stdout, &stderr)))?;
        #[derive(Serialize)]
        struct Receipt {
            argv: Vec<Name>,
            executable: Option<Name>,
            returncode: i32,
        }
        write_record(
            self.runner,
            &self.output.join(format!("{name}.json")),
            &Receipt {
                argv: argv.iter().cloned().map(Name).collect(),
                executable: executable.map(|s| Name(s.to_owned())),
                returncode: rc,
            },
        )?;
        let bytes = fs::read(stdout)?;
        if show || rc != 0 {
            self.stdout.write_all(&bytes)?;
            io::copy(&mut fs::File::open(stderr)?, self.stderr)?;
        }
        if rc != 0 {
            return Err(Box::new(ChildFailure(rc)));
        }
        Ok(bytes)
    }
}

pub fn argv(items: &[&str]) -> Vec<OsString> {
    items.iter().map(OsString::from).collect()
}
