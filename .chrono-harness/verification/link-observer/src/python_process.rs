use crate::Result;
use crate::process::Runner;
use crate::python_trace::{Failure, Frame};
use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyDict};
use std::ffi::{OsStr, OsString};
use std::path::Path;

pub struct Interpreter<'py>(pub Python<'py>);

impl Runner for Interpreter<'_> {
    fn linker_inputs(&self, depfile: &Path, stage: &Path) -> Result<Vec<crate::files::Input>> {
        Ok(crate::python_files::inputs(self.0, depfile, stage)?)
    }

    fn json_bytes(&self, raw: String, pretty: bool) -> Result<Vec<u8>> {
        let py = self.0;
        let json = py.import("json")?;
        let value = json.call_method1("loads", (raw,))?;
        let options = PyDict::new(py);
        if pretty {
            options.set_item("indent", 2)?;
        }
        let mut ascii: String = json
            .call_method("dumps", (value,), Some(&options))?
            .extract()?;
        if pretty {
            ascii.push('\n');
        }
        Ok(ascii.into_bytes())
    }

    fn invoke(
        &self,
        args: &[OsString],
        executable: Option<&OsStr>,
        input: Option<&[u8]>,
        outputs: Option<(&Path, &Path)>,
    ) -> Result<(i32, Vec<u8>)> {
        let py = self.0;
        let options = PyDict::new(py);
        let subprocess = py.import("subprocess")?;
        let name = outputs
            .and_then(|(out, _)| out.file_stem())
            .and_then(OsStr::to_str);
        let frames = command_frames(name);
        let streams = if let Some((out, err)) = outputs {
            let path = py.import("pathlib")?.getattr("Path")?;
            let stdout = path.call1((out,))?.call_method1("open", ("wb",))?;
            let stderr = path.call1((err,))?.call_method1("open", ("wb",))?;
            options.set_item("stdout", &stdout)?;
            options.set_item("stderr", &stderr)?;
            Some((stdout, stderr))
        } else {
            options.set_item("stdout", subprocess.getattr("PIPE")?)?;
            None
        };
        options.set_item("check", outputs.is_none())?;
        if let Some(bytes) = input {
            options.set_item("input", PyBytes::new(py, bytes))?;
        }
        if input.is_none() {
            options.set_item("executable", executable)?;
        }
        let result = subprocess.call_method("run", (args.to_vec(),), Some(&options));
        if let Some((stdout, stderr)) = streams {
            stderr.call_method0("close")?;
            stdout.call_method0("close")?;
        }
        let result = result.map_err(|error| Failure { error, frames })?;
        let code: i32 = result.getattr("returncode")?.extract()?;
        let stdout: Option<Vec<u8>> = result.getattr("stdout")?.extract()?;
        Ok((code, stdout.unwrap_or_default()))
    }
}

fn command_frames(name: Option<&str>) -> Vec<Frame> {
    let outer = match name {
        Some("verus-version") => Frame {
            line: 156,
            function: "observe",
            source: "    version = run(output, \"verus-version\", [str(launcher), *tool[\"version_argv\"]]).decode()",
            expression: "run(output, \"verus-version\", [str(launcher), *tool[\"version_argv\"]])",
        },
        Some("strace-version") => Frame {
            line: 162,
            function: "observe",
            source: "    run(output, \"strace-version\", [\"strace\", \"--version\"])",
            expression: "run(output, \"strace-version\", [\"strace\", \"--version\"])",
        },
        Some("proof") => Frame {
            line: 165,
            function: "observe",
            source: "    run(output, \"proof\", [\n        \"strace\", \"-ff\", \"-qq\", \"-xx\", \"-s\", \"65535\", \"-e\", \"trace=execve,openat\",\n        \"-o\", str(output / \"trace\"), \"--\", str(launcher), *proof_args,\n        \"-C\", f\"link-arg=-Wl,{marker}\",\n    ], show=True)",
            expression: "run(output, \"proof\", [\n        \"strace\", \"-ff\", \"-qq\", \"-xx\", \"-s\", \"65535\", \"-e\", \"trace=execve,openat\",\n        \"-o\", str(output / \"trace\"), \"--\", str(launcher), *proof_args,\n        \"-C\", f\"link-arg=-Wl,{marker}\",\n    ], show=True)",
        },
        Some("driver-version") => Frame {
            line: 184,
            function: "observe",
            source: "    run(output, \"driver-version\", [driver, \"--version\"])",
            expression: "run(output, \"driver-version\", [driver, \"--version\"])",
        },
        Some("driver-target") => Frame {
            line: 185,
            function: "observe",
            source: "    run(output, \"driver-target\", [driver, \"-dumpmachine\"])",
            expression: "run(output, \"driver-target\", [driver, \"-dumpmachine\"])",
        },
        Some("linker-version") => Frame {
            line: 187,
            function: "observe",
            source: "    run(output, \"linker-version\", [linker_argv[0], *flavor, \"--version\"], executable=linker)",
            expression: "run(output, \"linker-version\", [linker_argv[0], *flavor, \"--version\"], executable=linker)",
        },
        None => {
            return vec![Frame {
                line: 245,
                function: "<module>",
                source: "    replies = subprocess.run([\"chrono-harness\", \"git-facts-v1\"], check=True, stdout=subprocess.PIPE,\n                             input=\"\".join(json.dumps(request) + \"\\n\" for request in requests).encode())",
                expression: "subprocess.run([\"chrono-harness\", \"git-facts-v1\"], check=True, stdout=subprocess.PIPE,\n                             input=\"\".join(json.dumps(request) + \"\\n\" for request in requests).encode())",
            }];
        }
        Some(_) => {
            return vec![
                Frame {
                    line: 248,
                    function: "<module>",
                    source: "    check_compiler_origin(Path(results), entry, endpoint[\"values\"], endpoint[\"effective_path\"])",
                    expression: "check_compiler_origin(Path(results), entry, endpoint[\"values\"], endpoint[\"effective_path\"])",
                },
                Frame {
                    line: 221,
                    function: "check_compiler_origin",
                    source: "            result = subprocess.run([\"chrono-judge-registration\", \"capture-plan-v1\"],\n                                    input=json.dumps(request).encode(), stdout=stdout, stderr=stderr, check=False)",
                    expression: "subprocess.run([\"chrono-judge-registration\", \"capture-plan-v1\"],\n                                    input=json.dumps(request).encode(), stdout=stdout, stderr=stderr, check=False)",
                },
            ];
        }
    };
    vec![
        Frame {
            line: 241,
            function: "<module>",
            source: "    observe(Path(results), Path(stage), proof_args, commit)",
            expression: "observe(Path(results), Path(stage), proof_args, commit)",
        },
        outer,
        Frame {
            line: 30,
            function: "run",
            source: "        result = subprocess.run(\n            argv, executable=executable, stdout=stdout, stderr=stderr, check=False\n        )",
            expression: "subprocess.run(\n            argv, executable=executable, stdout=stdout, stderr=stderr, check=False\n        )",
        },
    ]
}
