use crate::files::{Identity, Input, Name, resolve};
use crate::policy;
use crate::python_entry::{At, OBSERVE, reject};
use crate::python_trace::{Failure, Frame};
use pyo3::{
    exceptions::{PyFileNotFoundError, PyValueError},
    prelude::*,
    types::PyDict,
};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
const INPUTS: Frame = Frame {
    line: 174,
    function: "observe",
    source: "    files = linker_inputs(depfile, stage.resolve())",
    expression: "linker_inputs(depfile, stage.resolve())",
};
const STAGE: Frame = Frame {
    line: 174,
    function: "observe",
    source: "    files = linker_inputs(depfile, stage.resolve())",
    expression: "stage.resolve()",
};
const READ: Frame = Frame {
    line: 119,
    function: "linker_inputs",
    source: "    rule = depfile.read_text(encoding=\"utf-8\").replace(\"\\\\\\n\", \" \").splitlines()[0]",
    expression: "depfile.read_text(encoding=\"utf-8\")",
};
const INDEX: Frame = Frame {
    line: 119,
    function: "linker_inputs",
    source: "    rule = depfile.read_text(encoding=\"utf-8\").replace(\"\\\\\\n\", \" \").splitlines()[0]",
    expression: "depfile.read_text(encoding=\"utf-8\").replace(\"\\\\\\n\", \" \").splitlines()[0]",
};
const SPLIT: Frame = Frame {
    line: 120,
    function: "linker_inputs",
    source: "    _, prerequisites = rule.split(\":\", 1)",
    expression: "_, prerequisites",
};
const NAMES: Frame = Frame {
    line: 121,
    function: "linker_inputs",
    source: "    names = list(dict.fromkeys(shlex.split(prerequisites)))",
    expression: "shlex.split(prerequisites)",
};
const NONE: Frame = Frame {
    line: 123,
    function: "linker_inputs",
    source: "        raise ValueError(\"the linker reported no prerequisites\")",
    expression: "",
};
const IDENTITY: Frame = Frame {
    line: 127,
    function: "linker_inputs",
    source: "            result.append(file_identity(name))",
    expression: "file_identity(name)",
};
const STAT: Frame = Frame {
    line: 66,
    function: "file_identity",
    source: "    size = terminal.stat().st_size",
    expression: "terminal.stat()",
};
const REGULAR: Frame = Frame {
    line: 68,
    function: "file_identity",
    source: "        raise ValueError(f\"expected a regular file at {terminal}\")",
    expression: "",
};
const OPEN: Frame = Frame {
    line: 69,
    function: "file_identity",
    source: "    with terminal.open(\"rb\") as source:",
    expression: "terminal.open(\"rb\")",
};
const DIGEST_FN: Frame = Frame {
    line: 70,
    function: "file_identity",
    source: "        digest = hashlib.file_digest(source, \"sha256\").hexdigest()",
    expression: "hashlib.file_digest",
};
const DIGEST: Frame = Frame {
    line: 70,
    function: "file_identity",
    source: "        digest = hashlib.file_digest(source, \"sha256\").hexdigest()",
    expression: "hashlib.file_digest(source, \"sha256\")",
};

pub fn identify(py: Python<'_>, name: &OsStr, caller: &[Frame]) -> Result<Identity, Failure> {
    let at = |site: Frame, error: PyErr| {
        let mut frames = caller.to_vec();
        frames.push(site);
        Failure { error, frames }
    };
    let (terminal, links) = resolve(name).map_err(|e| at(STAT, e.into()))?;
    let path = py
        .import("pathlib")
        .and_then(|m| m.call_method1("Path", (&terminal,)))
        .map_err(|e| at(STAT, e))?;
    let length = path
        .call_method0("stat")
        .and_then(|m| m.getattr("st_size"))
        .and_then(|n| n.extract())
        .map_err(|e| at(STAT, e))?;
    let regular: bool = path
        .call_method0("is_file")
        .and_then(|v| v.extract())
        .map_err(|e| at(REGULAR, e))?;
    if !regular {
        return Err(at(
            REGULAR,
            PyValueError::new_err(format!("expected a regular file at {}", terminal.display())),
        ));
    }
    let file = path
        .call_method1("open", ("rb",))
        .map_err(|e| at(OPEN, e))?;
    let digest = py
        .import("hashlib")
        .and_then(|m| m.getattr("file_digest"))
        .map_err(|e| at(DIGEST_FN, e))
        .and_then(|f| {
            f.call1((&file, "sha256"))
                .and_then(|d| d.call_method0("hexdigest"))
                .and_then(|v| v.extract())
                .map_err(|e| at(DIGEST, e))
        });
    file.call_method0("close").map_err(|e| at(OPEN, e))?;
    Ok(Identity {
        path: Name(name.to_owned()),
        links,
        resolved: Name(terminal.into()),
        length,
        sha256: digest?,
    })
}

pub fn inputs(py: Python<'_>, depfile: &Path, stage: &Path) -> Result<Vec<Input>, Failure> {
    let path = py
        .import("pathlib")
        .and_then(|m| m.getattr("Path"))
        .at(&[OBSERVE, INPUTS])?;
    let stage: PathBuf = path
        .call1((stage,))
        .and_then(|p| p.call_method0("resolve"))
        .and_then(|p| p.extract())
        .at(&[OBSERVE, STAGE])?;
    let options = PyDict::new(py);
    options
        .set_item("encoding", "utf-8")
        .at(&[OBSERVE, INPUTS, READ])?;
    let data = path
        .call1((depfile,))
        .and_then(|p| p.call_method("read_text", (), Some(&options)))
        .at(&[OBSERVE, INPUTS, READ])?;
    let line = data
        .call_method1("replace", ("\\\n", " "))
        .and_then(|v| v.call_method0("splitlines"))
        .and_then(|v| v.get_item(0))
        .at(&[OBSERVE, INPUTS, INDEX])?;
    let fields = line
        .call_method1("split", (":", 1))
        .at(&[OBSERVE, INPUTS, SPLIT])?;
    if fields.len().at(&[OBSERVE, INPUTS, SPLIT])? != 2 {
        return Err(reject(
            "not enough values to unpack (expected 2, got 1)",
            &[OBSERVE, INPUTS, SPLIT],
        ));
    }
    let rhs = fields.get_item(1).at(&[OBSERVE, INPUTS, SPLIT])?;
    let names: Vec<String> = py
        .import("shlex")
        .and_then(|m| m.call_method1("split", (rhs,)))
        .and_then(|n| n.extract())
        .at(&[OBSERVE, INPUTS, NAMES])?;
    if names.is_empty() {
        return Err(reject(
            "the linker reported no prerequisites",
            &[OBSERVE, INPUTS, NONE],
        ));
    }
    let mut seen = std::collections::HashSet::new();
    let mut records = Vec::new();
    for name in names {
        if !seen.insert(name.clone()) {
            continue;
        }
        match identify(py, OsStr::new(&name), &[OBSERVE, INPUTS, IDENTITY]) {
            Ok(record) => records.push(Input::Present(record)),
            Err(error) => {
                let absolute = std::env::current_dir()
                    .map_err(|e| reject(e.to_string(), &[OBSERVE, INPUTS]))?
                    .join(&name);
                if !policy::retained_missing(
                    error.error.is_instance_of::<PyFileNotFoundError>(py),
                    absolute.starts_with(&stage),
                ) {
                    return Err(error);
                }
                records.push(Input::Removed {
                    path: name,
                    state: "temporary input removed after compilation",
                });
            }
        }
    }
    Ok(records)
}
