use super::*;
use process::Runner;
use serde_json::json;
use std::cell::Cell;
#[cfg(test)]
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::symlink;

struct Mock<F>(F);
impl<F> Runner for Mock<F>
where
    F: Fn(
        &[OsString],
        Option<&OsStr>,
        Option<&[u8]>,
        Option<(&Path, &Path)>,
    ) -> Result<(i32, Vec<u8>)>,
{
    fn invoke(
        &self,
        args: &[OsString],
        exe: Option<&OsStr>,
        input: Option<&[u8]>,
        paths: Option<(&Path, &Path)>,
    ) -> Result<(i32, Vec<u8>)> {
        (self.0)(args, exe, input, paths)
    }
}

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}
fn q(bytes: &OsStr) -> String {
    let body: String = bytes
        .as_bytes()
        .iter()
        .map(|b| format!("\\x{b:02x}"))
        .collect();
    format!("\"{body}\"")
}
fn exec(path: &Path, args: &[&OsStr], rc: &str) -> String {
    let args = args.iter().map(|arg| q(arg)).collect::<Vec<_>>().join(", ");
    format!(
        "execve({}, [{args}], 0x0 /* 5 vars */) = {rc}\n",
        q(path.as_os_str())
    )
}

#[cfg_attr(test, test)]
fn observes_link_trace_and_forwards_proof_streams() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path().canonicalize()?;
    let output = root.join("result");
    let stage = root.join("stage");
    fs::create_dir(&stage)?;
    let tools = root.join("tools");
    fs::create_dir(&tools)?;
    symlink(&tools, root.join("bin"))?;
    for name in [
        "verus",
        "gcc",
        "collect2",
        "lld",
        "lib a.so",
        "librustc_driver-ab.so",
    ] {
        fs::write(tools.join(name), name.as_bytes())?;
    }
    fs::create_dir(tools.join("gcc-ld"))?;
    fs::write(tools.join("gcc-ld/ld"), b"wrapper")?;
    symlink("gcc", tools.join("cc"))?;
    let verus = tools.join("verus");
    let version = "Verus\n  Toolchain: 1.100.1-x86_64-unknown-linux-gnu (overridden by environment variable RUSTUP_TOOLCHAIN)";
    let cfg = root.join("cfg");
    write_json(
        &cfg,
        &json!({
            "tools":[{"id":"verus","program":verus,"expected_version":version,"version_argv":["--version"]}],
            "environment":{"inputs":[{"location":verus,"sha256":identity(verus.as_os_str())?.sha256}]}
        }),
    )?;
    let linker = tools.join("lld");
    let lib = tools.join("lib a.so");
    let driver = root.join("bin/cc");
    let proof_args = argv(&["--compile", "proof.rs"]);
    let marker = format!("--dependency-file={}", output.join("link.d").display());
    let helper = tools.join("collect2");
    let wrapper = tools.join("gcc-ld/ld");
    let rust_driver = tools.join("librustc_driver-ab.so");
    let trace = exec(
        &root.join("missing"),
        &[OsStr::new(&format!("-Wl,{marker}"))],
        "-1 ENOENT (missing)",
    ) + &exec(
        &driver,
        &[OsStr::new("cc"), OsStr::new(&format!("-Wl,{marker}"))],
        "0",
    ) + &exec(&helper, &[OsStr::new("collect2"), OsStr::new(&marker)], "0")
        + &exec(&helper, &[OsStr::new("collect2"), OsStr::new(&marker)], "0")
        + &exec(&wrapper, &[OsStr::new("ld"), OsStr::new(&marker)], "0")
        + &exec(
            &linker,
            &[
                OsStr::new("ld.lld"),
                OsStr::new("-flavor"),
                OsStr::new("gnu"),
                OsStr::new(&marker),
                OsStr::new("-dynamic-linker"),
                lib.as_os_str(),
            ],
            "0",
        )
        + &format!(
            "openat(AT_FDCWD, {}, O_RDONLY) = 3\n",
            q(rust_driver.as_os_str())
        );
    let count = Cell::new(0);
    let runner = Mock(
        |args: &[OsString],
         exe: Option<&OsStr>,
         input: Option<&[u8]>,
         paths: Option<(&Path, &Path)>| {
            assert!(input.is_none());
            let (stdout, stderr) = paths.unwrap();
            let mut expected_proof = argv(&[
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
            expected_proof.extend([
                output.join("trace").into(),
                "--".into(),
                verus.clone().into(),
            ]);
            expected_proof.extend_from_slice(&proof_args);
            expected_proof.extend(["-C".into(), format!("link-arg=-Wl,{marker}").into()]);
            let (wanted, executable, data): (Vec<OsString>, Option<&OsStr>, &[u8]) =
                match count.get() {
                    0 => (
                        vec![verus.clone().into(), "--version".into()],
                        None,
                        version.as_bytes(),
                    ),
                    1 => (argv(&["strace", "--version"]), None, b"strace"),
                    2 => {
                        fs::write(output.join("trace.42"), &trace)?;
                        let escaped = lib.to_str().unwrap().replace(' ', "\\ ");
                        fs::write(
                            output.join("link.d"),
                            format!(
                                "target: {escaped} \\\n {}/symbols.o\n\n{escaped}:\n",
                                stage.display()
                            ),
                        )?;
                        (expected_proof, None, b"3 verified\n")
                    }
                    3 => (
                        vec![driver.clone().into(), "--version".into()],
                        None,
                        b"gcc",
                    ),
                    4 => (
                        vec![driver.clone().into(), "-dumpmachine".into()],
                        None,
                        b"x86_64",
                    ),
                    5 => (
                        argv(&["ld.lld", "-flavor", "gnu", "--version"]),
                        Some(linker.as_os_str()),
                        b"lld",
                    ),
                    _ => panic!("extra command"),
                };
            assert_eq!(args, wanted);
            assert_eq!(exe, executable);
            fs::write(stdout, data)?;
            fs::write(
                stderr,
                if count.get() == 2 {
                    b"\x1b[33mdiagnostic\n".as_slice()
                } else {
                    b""
                },
            )?;
            count.set(count.get() + 1);
            Ok((0, vec![]))
        },
    );
    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let mut cmd = Commands {
        runner: &runner,
        output: &output,
        stdout: &mut stdout,
        stderr: &mut stderr,
    };
    observe(
        &mut cmd,
        &stage,
        &proof_args,
        &"a".repeat(40),
        &cfg,
        || Ok(verus.clone()),
        None,
    )?;
    assert_eq!(count.get(), 6);
    assert_eq!(stdout, b"3 verified\n");
    assert_eq!(stderr, fs::read(output.join("proof.stderr"))?);
    let report = read(&output.join("observation.json"));
    assert_eq!(report["toolchain"], "1.100.1-x86_64-unknown-linux-gnu");
    assert_eq!(report["target"], "x86_64-unknown-linux-gnu");
    assert_eq!(
        report["observer"]["executable"]["resolved"],
        env::current_exe()?.canonicalize()?.to_str().unwrap()
    );
    assert_eq!(report["linker"]["path"], linker.to_str().unwrap());
    assert_eq!(
        report["compiler_driver"]["links"],
        json!([
        {"path":root.join("bin"),"target":tools},{"path":tools.join("cc"),"target":"gcc"}])
    );
    assert_eq!(
        report["linker_launchers"][0]["path"],
        helper.to_str().unwrap()
    );
    assert_eq!(
        report["linker_launchers"][1]["path"],
        wrapper.to_str().unwrap()
    );
    assert_eq!(
        report["rust_compiler_driver"]["path"],
        rust_driver.to_str().unwrap()
    );
    assert_eq!(report["interpreters"][0], report["linker_inputs"][0]);
    assert_eq!(
        report["linker_inputs"][1]["state"],
        "temporary input removed after compilation"
    );
    Ok(())
}

#[cfg_attr(test, test)]
fn rejects_a_different_selection() -> Result<()> {
    let root = tempfile::tempdir()?;
    let cfg = root.path().join("cfg");
    let registered = root.path().join("registered");
    let other = root.path().join("other");
    fs::write(&registered, b"registered")?;
    fs::write(&other, b"other")?;
    write_json(
        &cfg,
        &json!({
            "tools":[{"id":"verus","program":registered}],
            "environment":{"inputs":[{"location":registered,"sha256":identity(registered.as_os_str())?.sha256}]}
        }),
    )?;
    let output = root.path().join("result");
    let mut cmd = Commands {
        runner: &NoCommands,
        output: &output,
        stdout: &mut Vec::new(),
        stderr: &mut Vec::new(),
    };
    let error = observe(&mut cmd, root.path(), &[], "a", &cfg, || Ok(other), None).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("different from the Linux registration")
    );
    assert!(!output.join("observation.json").exists());
    Ok(())
}

struct NoCommands;
impl Runner for NoCommands {
    fn invoke(
        &self,
        args: &[OsString],
        _: Option<&OsStr>,
        _: Option<&[u8]>,
        _: Option<(&Path, &Path)>,
    ) -> Result<(i32, Vec<u8>)> {
        panic!("unexpected external command: {args:?}")
    }
}

#[cfg_attr(test, test)]
fn failed_and_signalled_commands_keep_raw_output() -> Result<()> {
    for code in [7, -15] {
        let tmp = tempfile::tempdir()?;
        let runner = Mock(
            |_: &[OsString], _: Option<&OsStr>, _: Option<&[u8]>, paths: Option<(&Path, &Path)>| {
                let (stdout, stderr) = paths.unwrap();
                fs::write(stdout, b"\xffout")?;
                fs::write(stderr, b"\x1b[33merr")?;
                Ok((code, vec![]))
            },
        );
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let mut cmd = Commands {
            runner: &runner,
            output: tmp.path(),
            stdout: &mut stdout,
            stderr: &mut stderr,
        };
        let error = cmd
            .run("proof", &argv(&["strace"]), None, false)
            .unwrap_err();
        assert_eq!(error.downcast_ref::<ChildFailure>().unwrap().0, code);
        assert_eq!(read(&tmp.path().join("proof.json"))["returncode"], code);
        assert_eq!(stdout, b"\xffout");
        assert_eq!(stderr, b"\x1b[33merr");
    }
    Ok(())
}

#[cfg_attr(test, test)]
fn checkout_commit_matches_the_release_request() -> Result<()> {
    let commit = "b".repeat(40);
    let runner = Mock(
        |args: &[OsString], _: Option<&OsStr>, _: Option<&[u8]>, _: Option<(&Path, &Path)>| {
            assert_eq!(args, argv(&["git", "rev-parse", "--verify", "HEAD"]));
            Ok((0, format!("{commit}\n").into_bytes()))
        },
    );
    assert_eq!(origin::checkout(&runner, None)?, commit);
    assert_eq!(origin::checkout(&runner, Some(&commit))?, commit);
    assert!(origin::checkout(&runner, Some("bad")).is_err());
    Ok(())
}

#[cfg_attr(test, test)]
fn missing_compiler_alias() -> Result<()> {
    let root = tempfile::tempdir()?;
    origin::check(
        &NoCommands,
        root.path(),
        json!({"effective_path":"empty","values":{"empty":{"environment":{"inputs":[]}}}}),
    )?;
    assert_eq!(
        read(&root.path().join("compiler-origin.json")),
        json!({"registered":false})
    );
    Ok(())
}

#[cfg_attr(test, test)]
fn snapshot_and_compiler_alias_queries() -> Result<()> {
    let root = tempfile::tempdir()?;
    let rows = json!({"id":"proof-link-cc","location":"/usr/bin/cc","sha256":"a".repeat(64),"length":50,"system_alias":{"platform":"linux-x86_64"}});
    let commit = "b".repeat(40);
    let endpoint =
        json!({"effective_path":"linux","values":{"linux":{"environment":{"inputs":[rows]}}}});
    let count = Cell::new(0);
    let runner = Mock(
        |args: &[OsString],
         exe: Option<&OsStr>,
         input: Option<&[u8]>,
         paths: Option<(&Path, &Path)>| {
            assert!(exe.is_none());
            if args == argv(&["chrono-harness", "git-facts-v1"]) {
                let lines: Vec<Value> = std::str::from_utf8(input.unwrap())?
                    .lines()
                    .map(serde_json::from_str)
                    .collect::<serde_json::Result<_>>()?;
                assert_eq!(
                    lines,
                    vec![
                        json!({"mode":"config","config":".chrono-harness/config.json","base":commit,"candidate":commit}),
                        json!({"op":"registry-snapshot","endpoint":"candidate"})
                    ]
                );
                return Ok((
                    0,
                    format!("{}\n{}\n", json!({"Ok":null}), json!({"Ok":endpoint})).into_bytes(),
                ));
            }
            assert_eq!(
                args,
                argv(&["chrono-judge-registration", "capture-plan-v1"])
            );
            let req: Value = serde_json::from_slice(input.unwrap())?;
            assert_eq!(req["required"], json!(["proof-link-cc"]));
            let row = &req["documents"]["linux"]["environment"]["inputs"][0];
            let (out, err) = paths.unwrap();
            let n = count.get();
            count.set(n + 1);
            fs::write(out, b"")?;
            fs::write(err, b"")?;
            if n == 0 {
                assert_eq!(row, &rows);
                write_json(
                    out,
                    &json!({"system_aliases":{"proof-link-cc":{"alias":rows["system_alias"],"sha256":rows["sha256"],"length":50}}}),
                )?;
                Ok((0, vec![]))
            } else {
                assert_eq!(row["sha256"], format!("0{}", "a".repeat(63)));
                fs::write(
                    err,
                    b"/usr/bin/cc: system alias endpoint digest or length changed",
                )?;
                Ok((2, vec![]))
            }
        },
    );
    origin::check(&runner, root.path(), origin::snapshot(&runner, &commit)?)?;
    assert_eq!(count.get(), 2);
    assert_eq!(
        read(&root.path().join("compiler-changed-digest.json")),
        json!({"returncode":2})
    );
    Ok(())
}

#[cfg_attr(test, test)]
fn missing_external_dependency() -> Result<()> {
    let root = tempfile::tempdir()?;
    let dep = root.path().join("link.d");
    fs::write(&dep, format!("target: {}/absent\n", root.path().display()))?;
    assert!(files::linker_inputs(&dep, &root.path().join("stage")).is_err());
    Ok(())
}

#[test]
fn dependency_boundaries_and_non_utf8_paths() -> Result<()> {
    assert_eq!(
        trace::prerequisites("a: 'x y' x\\ y \"a\\$b\" #literal\nphony:\n")?,
        ["x y", "a\\$b", "#literal"]
    );
    for bad in ["", "a:", "a: 'unclosed", "a: x\\"] {
        assert!(trace::prerequisites(bad).is_err());
    }
    assert_eq!(
        serde_json::to_string(&files::Name(OsString::from_vec(vec![b'f', 0xff])))?,
        r#""f\udcff""#
    );
    for byte in [0, 1, 15, 16, 127, 128, 255] {
        assert_eq!(
            policy::decode_escapes(format!("\\x{byte:02x}").as_bytes()),
            Some(vec![byte])
        );
    }
    for bad in [b"\\xFf".as_slice(), b"\\x0", b"\\z01"] {
        assert!(policy::decode_escapes(bad).is_none());
    }
    Ok(())
}

#[cfg(feature = "public-tests")]
pub(super) fn run_named(name: &str) -> Result<()> {
    use public_case::PublicCase::*;
    match public_case::select(name) {
        Some(LinkTrace) => observes_link_trace_and_forwards_proof_streams(),
        Some(Checkout) => checkout_commit_matches_the_release_request(),
        Some(MissingAlias) => missing_compiler_alias(),
        Some(DigestDrift) => snapshot_and_compiler_alias_queries(),
        Some(Selection) => rejects_a_different_selection(),
        Some(ProofFailure) => failed_and_signalled_commands_keep_raw_output(),
        Some(Dependency) => missing_external_dependency(),
        None => Err(format!("unknown observer test: {name}").into()),
    }
}
