mod files;
mod origin;
mod policy;
mod process;
#[cfg(feature = "public-tests")]
mod public_case;
#[cfg(feature = "python")]
mod python_entry;
#[cfg(feature = "python")]
mod python_files;
#[cfg(feature = "python")]
mod python_process;
#[cfg(feature = "python")]
mod python_trace;
mod trace;

use files::{Identity, Input, identity};
use process::{ChildFailure, Commands, Native, argv};
use serde::Serialize;
use serde_json::Value;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(any(test, feature = "public-tests"))]
fn write_json(path: &Path, value: &impl Serialize) -> Result<()> {
    process::write_record(&Native, path, value)
}

#[derive(Serialize)]
struct Observer {
    version: String,
    executable: Identity,
}
#[derive(Serialize)]
#[serde(rename_all = "lowercase")]
enum Reporter {
    Observer(Observer),
    Python(Observer),
}

#[derive(Serialize)]
struct Observation<'a> {
    commit: &'a str,
    runner_image: Option<String>,
    #[serde(flatten)]
    reporter: Reporter,
    toolchain: &'a str,
    target: &'a str,
    verus: Identity,
    compiler_driver: Identity,
    linker: Identity,
    linker_launchers: Vec<Identity>,
    rust_compiler_driver: Identity,
    interpreters: Vec<Identity>,
    linker_inputs: Vec<Input>,
}

fn selected_verus() -> Result<PathBuf> {
    let path = env::var_os("PATH").unwrap_or_else(|| OsString::from("/bin:/usr/bin"));
    for directory in env::split_paths(&path) {
        let file = directory.join("verus");
        if fs::metadata(&file).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0) {
            return Ok(env::current_dir()?.join(file));
        }
    }
    Err("Verus is missing from the mise execution environment".into())
}

fn observe(
    cmd: &mut Commands,
    stage: &Path,
    proof: &[OsString],
    commit: &str,
    config_path: &Path,
    find_verus: impl FnOnce() -> Result<PathBuf>,
    python: Option<(&str, &OsStr)>,
) -> Result<()> {
    let output = cmd.output;
    if let Some(parent) = output.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::create_dir(output)?;
    let config: Value = serde_json::from_slice(&fs::read(config_path)?)?;
    let tool = config["tools"]
        .as_array()
        .and_then(|items| items.iter().find(|t| t["id"] == "verus"))
        .ok_or("missing Verus registration")?;
    let registered = tool["program"].as_str().ok_or("missing Verus program")?;
    let pin = config["environment"]["inputs"]
        .as_array()
        .and_then(|inputs| inputs.iter().find(|i| i["location"] == registered))
        .ok_or("missing Verus pin")?;
    let launcher = find_verus()?;
    let verus = identity(launcher.as_os_str())?;
    let selected = fs::metadata(&launcher)?;
    let required = fs::metadata(registered)?;
    if (selected.dev(), selected.ino()) != (required.dev(), required.ino())
        || pin["sha256"] != verus.sha256
    {
        return Err(
            "mise selected a Verus executable different from the Linux registration".into(),
        );
    }
    let mut version_args = vec![launcher.clone().into_os_string()];
    for arg in tool["version_argv"]
        .as_array()
        .ok_or("missing version_argv")?
    {
        version_args.push(arg.as_str().ok_or("invalid version argument")?.into());
    }
    collect(
        cmd,
        stage,
        proof,
        commit,
        launcher,
        verus,
        &version_args,
        tool,
        python,
    )
}

fn collect(
    cmd: &mut Commands,
    stage: &Path,
    proof: &[OsString],
    commit: &str,
    launcher: PathBuf,
    verus: Identity,
    version_args: &[OsString],
    tool: &Value,
    python: Option<(&str, &OsStr)>,
) -> Result<()> {
    let output = cmd.output;
    let version = String::from_utf8(cmd.run("verus-version", version_args, None, false)?)?;
    if tool["expected_version"] != version.trim_end() {
        return Err("selected Verus version differs from the Linux registration".into());
    }
    let toolchain = version
        .lines()
        .find_map(|l| l.strip_prefix("  Toolchain: "))
        .and_then(|line| line.split_ascii_whitespace().next())
        .ok_or("missing Verus toolchain")?;
    cmd.run(
        "strace-version",
        &argv(&["strace", "--version"]),
        None,
        false,
    )?;
    let depfile = output.canonicalize()?.join("link.d");
    let mut marker = OsString::from("--dependency-file=");
    marker.push(&depfile);
    let mut args = argv(&[
        "strace",
        "-ff",
        "-qq",
        "-xx",
        "-s",
        "65535",
        "-e",
        "trace=execve,openat",
        "-o",
    ]);
    args.extend([
        output.join("trace").into_os_string(),
        "--".into(),
        launcher.into(),
    ]);
    args.extend_from_slice(proof);
    args.push("-C".into());
    let mut flag = OsString::from("link-arg=-Wl,");
    flag.push(&marker);
    args.push(flag);
    cmd.run("proof", &args, None, true)?;
    let selected_commands = trace::commands(output, &marker)?;
    let files = cmd.runner.linker_inputs(&depfile, stage)?;
    let driver = selected_commands.driver.path;
    let linker = selected_commands.linker.path;
    let linker_args = selected_commands.linker.argv;
    let driver_info = identity(&driver)?;
    let linker_info = identity(&linker)?;
    let rust_driver = identity(&selected_commands.rust_driver)?;
    let helpers = selected_commands
        .launchers
        .iter()
        .map(|path| identity(path))
        .collect::<io::Result<_>>()?;
    let mut interpreters = Vec::new();
    for (index, arg) in linker_args.iter().enumerate() {
        let mut fields = arg.as_bytes().splitn(2, |b| *b == b'=');
        if matches!(
            fields.next(),
            Some(b"-dynamic-linker" | b"--dynamic-linker")
        ) {
            let path = match fields.next() {
                Some(raw) => OsStr::from_bytes(raw),
                None => linker_args
                    .get(index + 1)
                    .ok_or("missing dynamic linker argument")?
                    .as_os_str(),
            };
            interpreters.push(identity(path)?);
        }
    }
    cmd.run(
        "driver-version",
        &[driver.clone(), "--version".into()],
        None,
        false,
    )?;
    cmd.run(
        "driver-target",
        &[driver, "-dumpmachine".into()],
        None,
        false,
    )?;
    let mut args = vec![linker_args.first().ok_or("empty linker argv")?.clone()];
    if linker_args.get(1).is_some_and(|a| a == "-flavor") {
        args.extend(linker_args.iter().skip(1).take(2).cloned());
    }
    args.push("--version".into());
    cmd.run("linker-version", &args, Some(&linker), false)?;
    process::write_record(
        cmd.runner,
        &output.join("observation.json"),
        &Observation {
            commit,
            runner_image: env::var("ImageVersion").ok(),
            reporter: match python {
                Some((version, path)) => Reporter::Python(Observer {
                    version: version.to_owned(),
                    executable: identity(path)?,
                }),
                None => Reporter::Observer(Observer {
                    version: env!("CARGO_PKG_VERSION").to_owned(),
                    executable: identity(env::current_exe()?.as_os_str())?,
                }),
            },
            toolchain,
            target: toolchain
                .split_once('-')
                .ok_or("missing toolchain target")?
                .1,
            verus,
            compiler_driver: driver_info,
            linker: linker_info,
            linker_launchers: helpers,
            rust_compiler_driver: rust_driver,
            interpreters,
            linker_inputs: files,
        },
    )
}

fn entry() -> Result<()> {
    let mut args = env::args_os().skip(1).peekable();
    #[cfg(feature = "public-tests")]
    if args.next_if(|value| value == "--unittest").is_some() {
        let name = args.next().ok_or("missing unittest selector")?;
        return tests::run_named(name.to_str().ok_or("invalid unittest selector")?);
    }
    let output = PathBuf::from(args.next().ok_or("missing observation directory")?);
    let stage = PathBuf::from(args.next().ok_or("missing stage")?);
    let commit = origin::checkout(&Native, env::var("TEMPLATE_COMMIT").ok().as_deref())?;
    observe_checkout(&output, &stage, &args.collect::<Vec<_>>(), &commit, None)
}

fn observe_checkout(
    output: &Path,
    stage: &Path,
    proof: &[OsString],
    commit: &str,
    python: Option<(&str, &OsStr)>,
) -> Result<()> {
    let mut cmd = Commands {
        runner: &Native,
        output,
        stdout: &mut io::stdout(),
        stderr: &mut io::stderr(),
    };
    observe(
        &mut cmd,
        stage,
        proof,
        commit,
        Path::new(".chrono-harness/config-linux-x86_64.json"),
        selected_verus,
        python,
    )?;
    origin::check(&Native, output, origin::snapshot(&Native, commit)?)
}

pub fn cli() {
    if let Err(error) = entry() {
        if let Some(ChildFailure(rc)) = error.downcast_ref() {
            std::process::exit(if *rc < 0 { 128 - rc } else { *rc });
        }
        eprintln!("{error}");
        std::process::exit(1);
    }
}

#[cfg(any(test, feature = "public-tests"))]
mod tests;
