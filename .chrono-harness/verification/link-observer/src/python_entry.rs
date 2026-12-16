use super::python_trace::{Failure, Frame};
use super::{
    collect, origin, policy,
    process::{ChildFailure, Commands},
};
use pyo3::{
    exceptions::{PyStopIteration, PyValueError},
    prelude::*,
    types::{PyDict, PyList},
};
use serde_json::Value;
use std::{
    ffi::OsString,
    io,
    path::{Path, PathBuf},
};

const ARGS: Frame = Frame {
    line: 239,
    function: "<module>",
    source: "    results, stage, *proof_args = sys.argv[1:]",
    expression: "results, stage, *proof_args",
};
const CHECKOUT: Frame = Frame {
    line: 240,
    function: "<module>",
    source: "    commit = checkout_commit(os.environ.get(\"TEMPLATE_COMMIT\"))",
    expression: "checkout_commit(os.environ.get(\"TEMPLATE_COMMIT\"))",
};
const GIT: Frame = Frame {
    line: 136,
    function: "checkout_commit",
    source: "    commit = subprocess.check_output([\"git\", \"rev-parse\", \"--verify\", \"HEAD\"], text=True).strip()",
    expression: "subprocess.check_output([\"git\", \"rev-parse\", \"--verify\", \"HEAD\"], text=True)",
};
const INVALID: Frame = Frame {
    line: 138,
    function: "checkout_commit",
    source: "        raise ValueError(f\"invalid template checkout commit: {commit!r}\")",
    expression: "",
};
const MISMATCH: Frame = Frame {
    line: 140,
    function: "checkout_commit",
    source: "        raise ValueError(f\"template checkout is {commit}, expected {expected}\")",
    expression: "",
};
pub(super) const OBSERVE: Frame = Frame {
    line: 241,
    function: "<module>",
    source: "    observe(Path(results), Path(stage), proof_args, commit)",
    expression: "observe(Path(results), Path(stage), proof_args, commit)",
};
const DIRECTORY: Frame = Frame {
    line: 145,
    function: "observe",
    source: "    output.mkdir(parents=True, exist_ok=False)",
    expression: "output.mkdir(parents=True, exist_ok=False)",
};
const CONFIG_READ: Frame = Frame {
    line: 146,
    function: "observe",
    source: "    config = json.loads(CONFIG.read_bytes())",
    expression: "CONFIG.read_bytes()",
};
const CONFIG_JSON: Frame = Frame {
    line: 146,
    function: "observe",
    source: "    config = json.loads(CONFIG.read_bytes())",
    expression: "json.loads(CONFIG.read_bytes())",
};
const TOOLS: Frame = Frame {
    line: 147,
    function: "observe",
    source: "    tool = next(row for row in config[\"tools\"] if row[\"id\"] == \"verus\")",
    expression: "config[\"tools\"]",
};
const TOOL: Frame = Frame {
    line: 147,
    function: "observe",
    source: "    tool = next(row for row in config[\"tools\"] if row[\"id\"] == \"verus\")",
    expression: "next(row for row in config[\"tools\"] if row[\"id\"] == \"verus\")",
};
const ROWS: Frame = Frame {
    line: 148,
    function: "observe",
    source: "    pin = next(row for row in config[\"environment\"][\"inputs\"] if row.get(\"location\") == tool[\"program\"])",
    expression: "config[\"environment\"][\"inputs\"]",
};
const ENVIRONMENT: Frame = Frame {
    expression: r#"config["environment"]"#,
    ..ROWS
};
const PIN: Frame = Frame {
    line: 148,
    function: "observe",
    source: "    pin = next(row for row in config[\"environment\"][\"inputs\"] if row.get(\"location\") == tool[\"program\"])",
    expression: "next(row for row in config[\"environment\"][\"inputs\"] if row.get(\"location\") == tool[\"program\"])",
};
const WHICH: Frame = Frame {
    line: 149,
    function: "observe",
    source: "    selected = shutil.which(\"verus\")",
    expression: "shutil.which(\"verus\")",
};
const NO_VERUS: Frame = Frame {
    line: 151,
    function: "observe",
    source: "        raise ValueError(\"Verus is missing from the mise execution environment\")",
    expression: "",
};
const FILE_ID: Frame = Frame {
    line: 153,
    function: "observe",
    source: "    verus = file_identity(launcher)",
    expression: "file_identity(launcher)",
};
const SAME_FILE: Frame = Frame {
    line: 154,
    function: "observe",
    source: "    if not launcher.samefile(tool[\"program\"]) or verus[\"sha256\"] != pin[\"sha256\"]:",
    expression: "launcher.samefile(tool[\"program\"])",
};
const WRONG_VERUS: Frame = Frame {
    line: 155,
    function: "observe",
    source: "        raise ValueError(\"mise selected a Verus executable different from the Linux registration\")",
    expression: "",
};
const WRONG_VERSION: Frame = Frame {
    line: 158,
    function: "observe",
    source: "        raise ValueError(\"selected Verus version differs from the Linux registration\")",
    expression: "",
};

const TRACE: Frame = Frame {
    line: 171,
    function: "observe",
    source: "    (driver, _), (linker, linker_argv), launchers, rust_driver = link_commands(\n        sorted(output.glob(\"trace.*\")), marker\n    )",
    expression: "link_commands(\n        sorted(output.glob(\"trace.*\")), marker\n    )",
};
const DRIVER: Frame = Frame {
    line: 109,
    function: "link_commands",
    source: "        one(drivers, \"compiler driver\"),",
    expression: "one(drivers, \"compiler driver\")",
};
const LINKER: Frame = Frame {
    line: 110,
    function: "link_commands",
    source: "        one(linkers, \"linker\"),",
    expression: "one(linkers, \"linker\")",
};
const RUST_DRIVER: Frame = Frame {
    line: 112,
    function: "link_commands",
    source: "        one(rust_drivers, \"Rust compiler driver library\"),",
    expression: "one(rust_drivers, \"Rust compiler driver library\")",
};
const UNIQUE: Frame = Frame {
    line: 85,
    function: "one",
    source: "        raise ValueError(f\"expected one {role} from the proof trace, observed {unique!r}\")",
    expression: "",
};

pub(super) trait At<T> {
    fn at(self, frames: &[Frame]) -> Result<T, Failure>;
}
impl<T> At<T> for PyResult<T> {
    fn at(self, frames: &[Frame]) -> Result<T, Failure> {
        self.map_err(|error| Failure {
            error,
            frames: frames.to_vec(),
        })
    }
}

pub(super) fn reject(message: impl Into<String>, frames: &[Frame]) -> Failure {
    Failure {
        error: PyValueError::new_err(message.into()),
        frames: frames.to_vec(),
    }
}

fn checkout(py: Python<'_>) -> Result<String, Failure> {
    let options = PyDict::new(py);
    options.set_item("text", true).at(&[CHECKOUT, GIT])?;
    let git = ["git", "rev-parse", "--verify", "HEAD"];
    let commit = py
        .import("subprocess")
        .and_then(|m| m.getattr("check_output"))
        .and_then(|f| f.call((git.to_vec(),), Some(&options)))
        .and_then(|output| output.call_method0("strip"))
        .at(&[CHECKOUT, GIT])?;
    let text: String = commit.extract().at(&[CHECKOUT, GIT])?;
    if !policy::checkout_oid(text.as_bytes()) {
        let repr = commit
            .repr()
            .and_then(|s| s.extract::<String>())
            .at(&[CHECKOUT, INVALID])?;
        return Err(reject(
            format!("invalid template checkout commit: {repr}"),
            &[CHECKOUT, INVALID],
        ));
    }
    let expected: Option<String> = py
        .import("os")
        .and_then(|os| os.getattr("environ"))
        .and_then(|env| env.call_method1("get", ("TEMPLATE_COMMIT",)))
        .and_then(|v| v.extract())
        .at(&[CHECKOUT])?;
    if let Some(expected) = expected {
        if expected != text {
            return Err(reject(
                format!("template checkout is {text}, expected {expected}"),
                &[CHECKOUT, MISMATCH],
            ));
        }
    }
    Ok(text)
}

fn execute(py: Python<'_>, args: &[OsString]) -> Result<i32, Failure> {
    let [output, stage, proof @ ..] = args else {
        return Err(reject(
            format!(
                "not enough values to unpack (expected at least 2, got {})",
                args.len()
            ),
            &[ARGS],
        ));
    };
    let commit = checkout(py)?;
    let path = py
        .import("pathlib")
        .and_then(|m| m.getattr("Path"))
        .at(&[OBSERVE])?;
    let out = path.call1((output,)).at(&[OBSERVE])?;
    let mkdir = PyDict::new(py);
    mkdir.set_item("parents", true).at(&[OBSERVE, DIRECTORY])?;
    mkdir
        .set_item("exist_ok", false)
        .at(&[OBSERVE, DIRECTORY])?;
    out.call_method("mkdir", (), Some(&mkdir))
        .at(&[OBSERVE, DIRECTORY])?;
    let config_path = ".chrono-harness/config-linux-x86_64.json";
    let bytes = path
        .call1((config_path,))
        .and_then(|p| p.call_method0("read_bytes"))
        .at(&[OBSERVE, CONFIG_READ])?;
    let json = py.import("json").at(&[OBSERVE, CONFIG_JSON])?;
    let config = json
        .call_method1("loads", (bytes,))
        .at(&[OBSERVE, CONFIG_JSON])?;
    let tools = config.get_item("tools").at(&[OBSERVE, TOOLS])?;
    let mut tool = None;
    for row in tools.try_iter().at(&[OBSERVE, TOOL])? {
        let row = row.at(&[OBSERVE, TOOL])?;
        if row
            .get_item("id")
            .and_then(|v| v.eq("verus"))
            .at(&[OBSERVE, TOOL])?
        {
            tool = Some(row);
            break;
        }
    }
    let tool = tool.ok_or_else(|| Failure {
        error: PyStopIteration::new_err(()),
        frames: vec![OBSERVE, TOOL],
    })?;
    let rows = config
        .get_item("environment")
        .at(&[OBSERVE, ENVIRONMENT])?
        .get_item("inputs")
        .at(&[OBSERVE, ROWS])?;
    let mut pin = None;
    for row in rows.try_iter().at(&[OBSERVE, PIN])? {
        let row = row.at(&[OBSERVE, PIN])?;
        let loc = row.call_method1("get", ("location",)).at(&[OBSERVE, PIN])?;
        if loc
            .eq(tool.get_item("program").at(&[OBSERVE, PIN])?)
            .at(&[OBSERVE, PIN])?
        {
            pin = Some(row);
            break;
        }
    }
    let pin = pin.ok_or_else(|| Failure {
        error: PyStopIteration::new_err(()),
        frames: vec![OBSERVE, PIN],
    })?;
    let selected = py
        .import("shutil")
        .and_then(|m| m.call_method1("which", ("verus",)))
        .at(&[OBSERVE, WHICH])?;
    if selected.is_none() {
        return Err(reject(
            "Verus is missing from the mise execution environment",
            &[OBSERVE, NO_VERUS],
        ));
    }
    let selected = path
        .call1((selected,))
        .and_then(|v| v.call_method0("absolute"))
        .at(&[OBSERVE, FILE_ID])?;
    let launcher: PathBuf = selected.extract().at(&[OBSERVE, FILE_ID])?;
    let verus = crate::python_files::identify(py, launcher.as_os_str(), &[OBSERVE, FILE_ID])?;
    let registered = tool.get_item("program").at(&[OBSERVE, SAME_FILE])?;
    let same: bool = selected
        .call_method1("samefile", (registered,))
        .and_then(|v| v.extract())
        .at(&[OBSERVE, SAME_FILE])?;
    if !same
        || !pin
            .get_item("sha256")
            .and_then(|v| v.eq(&verus.sha256))
            .at(&[OBSERVE, SAME_FILE])?
    {
        return Err(reject(
            "mise selected a Verus executable different from the Linux registration",
            &[OBSERVE, WRONG_VERUS],
        ));
    }
    let mut argv = vec![launcher.clone().into_os_string()];
    argv.extend(
        tool.get_item("version_argv")
            .and_then(|v| v.extract::<Vec<OsString>>())
            .at(&[OBSERVE])?,
    );
    let tool_json: String = json
        .call_method1("dumps", (tool,))
        .and_then(|v| v.extract())
        .at(&[OBSERVE])?;
    let tool: Value =
        serde_json::from_str(&tool_json).map_err(|e| reject(e.to_string(), &[OBSERVE]))?;
    let version: String = py
        .import("platform")
        .and_then(|m| m.call_method0("python_version"))
        .and_then(|v| v.extract())
        .at(&[OBSERVE])?;
    let executable: OsString = py
        .import("sys")
        .and_then(|m| m.getattr("executable"))
        .and_then(|v| v.extract())
        .at(&[OBSERVE])?;
    let output = Path::new(output);
    let runner = crate::python_process::Interpreter(py);
    let mut cmd = Commands {
        runner: &runner,
        output,
        stdout: &mut io::stdout(),
        stderr: &mut io::stderr(),
    };
    if let Err(error) = collect(
        &mut cmd,
        Path::new(stage),
        proof,
        &commit,
        launcher,
        verus,
        &argv,
        &tool,
        Some((&version, &executable)),
    ) {
        if let Some(ChildFailure(code)) = error.downcast_ref() {
            return Ok(if *code < 0 { 128 - code } else { *code });
        }
        let error = match error.downcast::<Failure>() {
            Ok(failure) => return Err(*failure),
            Err(other) => other,
        };
        if let Some(failure) = trace_error(py, error.as_ref()) {
            return Err(failure);
        }
        let message = error.to_string();
        let frames = if message == "selected Verus version differs from the Linux registration" {
            vec![OBSERVE, WRONG_VERSION]
        } else {
            vec![OBSERVE]
        };
        return Err(reject(message, &frames));
    }
    let endpoint = origin::snapshot(&runner, &commit).map_err(origin_error)?;
    origin::check(&runner, output, endpoint).map_err(origin_error)?;
    Ok(0)
}

fn trace_error(py: Python<'_>, error: &(dyn std::error::Error + 'static)) -> Option<Failure> {
    use crate::trace::{Cardinality, Invocation};
    use pyo3::types::PyTuple;
    let observed = PyList::empty(py);
    let (role, site, converted) = if let Some(e) = error.downcast_ref::<Cardinality<Invocation>>() {
        let site = if e.role == "compiler driver" {
            DRIVER
        } else {
            LINKER
        };
        let convert = || -> PyResult<()> {
            for child in &e.items {
                let args = PyTuple::new(py, &child.argv)?;
                observed.append((&child.path, args))?;
            }
            Ok(())
        };
        (e.role, site, convert())
    } else if let Some(e) = error.downcast_ref::<Cardinality<OsString>>() {
        let convert = || -> PyResult<()> {
            for path in &e.items {
                observed.append(path)?;
            }
            Ok(())
        };
        (e.role, RUST_DRIVER, convert())
    } else {
        return None;
    };
    let frames = vec![OBSERVE, TRACE, site, UNIQUE];
    let message = converted
        .and_then(|_| observed.repr())
        .and_then(|s| s.extract::<String>());
    Some(match message {
        Ok(items) => reject(
            format!("expected one {role} from the proof trace, observed {items}"),
            &frames,
        ),
        Err(error) => Failure { error, frames },
    })
}

fn origin_error(error: Box<dyn std::error::Error>) -> Failure {
    match error.downcast::<Failure>() {
        Ok(failure) => *failure,
        Err(other) => reject(other.to_string(), &[]),
    }
}

#[pyfunction]
fn run(py: Python<'_>, entry: PathBuf, args: &Bound<'_, PyList>) -> PyResult<i32> {
    match execute(py, &args.extract::<Vec<OsString>>()?) {
        Ok(code) => Ok(code),
        Err(failure) => {
            failure.display(py, &entry)?;
            Ok(1)
        }
    }
}
#[pymodule]
fn link_observer(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_function(wrap_pyfunction!(run, module)?)?;
    Ok(())
}
