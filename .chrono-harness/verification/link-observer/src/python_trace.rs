//! Source positions exposed by the original observer command. The interpreter
//! formats its own standard-library frames, exception text and position markers.
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList};
use std::path::Path;

#[derive(Debug)]
pub struct Failure {
    pub error: PyErr,
    pub frames: Vec<Frame>,
}

#[derive(Clone, Copy, Debug)]
pub struct Frame {
    pub line: usize,
    pub function: &'static str,
    pub source: &'static str,
    pub expression: &'static str,
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.error.fmt(f)
    }
}
impl std::error::Error for Failure {}

impl Failure {
    pub fn display(self, py: Python<'_>, entry: &Path) -> PyResult<()> {
        let traceback = py.import("traceback")?;
        let sys = py.import("sys")?;
        let report = traceback.getattr("TracebackException")?.call1((
            self.error.get_type(py),
            self.error.value(py),
            self.error.traceback(py),
        ))?;
        let original = report.getattr("stack")?;
        let minor: u32 = sys.getattr("version_info")?.getattr("minor")?.extract()?;
        let mut positions = false;
        if minor >= 11 {
            let code = py.import("builtins")?.getattr("compile")?.call1((
                "value[0]",
                "<observer location>",
                "eval",
            ))?;
            for row in code.call_method0("co_positions")?.try_iter()? {
                if !row?.get_item(2)?.is_none() {
                    positions = true;
                    break;
                }
            }
        }
        let filename = py.import("os")?.call_method1("fsdecode", (entry,))?;
        let frames = PyList::empty(py);
        for frame in self.frames {
            let kwargs = PyDict::new(py);
            kwargs.set_item("lookup_line", false)?;
            let source = if minor >= 13 {
                frame.source
            } else {
                frame.source.lines().next().unwrap_or("")
            };
            kwargs.set_item("line", format!("{source}\n"))?;
            if positions && !frame.expression.is_empty() {
                let start = frame
                    .source
                    .find(frame.expression)
                    .expect("diagnostic expression is part of its source line");
                let lines = frame.expression.lines().count();
                let end = if lines == 1 {
                    start + frame.expression.len()
                } else {
                    frame.expression.lines().last().unwrap().len()
                };
                kwargs.set_item("end_lineno", frame.line + lines - 1)?;
                kwargs.set_item("colno", start)?;
                kwargs.set_item("end_colno", end)?;
            }
            frames.append(
                traceback
                    .getattr("FrameSummary")?
                    .call((&filename, frame.line, frame.function), Some(&kwargs))?,
            )?;
        }
        frames.call_method1("extend", (&original,))?;
        let stack = traceback
            .getattr("StackSummary")?
            .call_method1("from_list", (frames,))?;
        report.setattr("stack", stack)?;
        sys.getattr("stderr")?
            .call_method1("writelines", (report.call_method0("format")?,))?;
        Ok(())
    }
}
