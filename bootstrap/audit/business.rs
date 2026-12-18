//! Validate a closed business translation against receiver-selected inputs.

use omega64lang_core::business_graph::{ObservationError, ViewError, ViewProblem};
use omega64lang_core::business_input::InputError;
use omega64lang_core::business_render::{BodyError, Part, ProgramError};
use omega64lang_core::business_runtime::proved_prefix;
use omega64lang_core::business_verdict::{check, Error};
use omega64lang_core::scalar_closure::Failure;

// verus-boundary 6bd524b1c1ed2ccde14c93693c0f914bcec3d6351bb312775853a9218e5ba61b 宿主检查两份输入的 UTF-8，将四份实际字节交给已证判决并格式化首错。
pub(super) fn check_business<'a>(
    source: &[u8],
    goals: &[u8],
    rust: &'a [u8],
    trusted: &[u8],
) -> Result<&'a [u8], String> {
    for (role, bytes) in [("source", source), ("goals", goals)] {
        std::str::from_utf8(bytes).map_err(|error| {
            format!(
                "business {role}: invalid UTF-8 at byte {}",
                error.valid_up_to()
            )
        })?;
    }
    let line_at = |end| 1 + rust[..end].iter().filter(|&&b| b == b'\n').count();
    check(source, goals, rust, trusted).map_err(|error| match error {
        Error::Input(target, error) => {
            let role = if target { "goal" } else { "source" };
            match error {
                InputError::Syntax(line) => format!("business {role} syntax at line {line}"),
                InputError::Limit => format!("business {role} exceeds the byte or row limit"),
            }
        }
        Error::Empty => "business source has no rows".into(),
        Error::Length(n, m) => {
            let first = n.min(m);
            format!("business goal row {first}: source has {n} rows, goals have {m}")
        }
        Error::Program(count, error) => match error {
            ProgramError::MissingEntry => "trusted business program has no canonical entry".into(),
            ProgramError::InvalidEntry => "trusted business program needs a nonempty prefix and one entry".into(),
            ProgramError::Prefix(first) => {
                let line = line_at(first);
                let reason = if first == rust.len() { "got EOF" } else { "mismatch" };
                format!("trusted business prefix: line {line}, byte {first}: {reason}")
            }
            ProgramError::Body(_, BodyError::UnknownOpcode(row)) => {
                format!("business source row {row}: unknown opcode")
            }
            ProgramError::Body(split, BodyError::Bytes(error)) => {
                let (subject, line) = match error.part {
                    Part::Entry => ("business entry".to_owned(), 0),
                    Part::Row(row) => (format!("business Rust row {row}"), row + 1),
                    Part::End => ("business entry end".to_owned(), count + 1),
                    Part::Trailing => ("business Rust trailing bytes".to_owned(), count + 2),
                };
                let at = split + error.offset;
                super::byte_mismatch(
                    &subject,
                    line_at(split) + line,
                    at,
                    error.expected,
                    rust.get(at).copied()
                )
            }
        },
        Error::Closure(error) => match error {
            Failure::Graph(row) | Failure::Premise(row) | Failure::Rule(row) =>
                format!("business goal row {row}: K5 {error:?}"),
            Failure::Limit | Failure::Shape => format!("business goals: K5 {error:?}"),
        },
        Error::Binding => "business source or goal bytes disagree with projected rows".into(),
        Error::Observation(ObservationError::Shape) =>
            "business goals: invalid observation shape".into(),
        Error::Observation(ObservationError::Row(row)) =>
            format!("business goal row {row}: observation disagreement"),
        Error::Division(row) => format!("business goal row {row}: division relation disagreement"),
        Error::View(ViewError { row, problem: ViewProblem::Layout(slot) }) =>
            format!("business source row {row}: incompatible layout at operand {slot}"),
        Error::View(ViewError { row, problem: ViewProblem::Reference(slot) }) =>
            format!("business source row {row}: invalid prior reference at operand {slot}"),
    })
}

// verus-boundary 3bec704d69149eaa11d44ba68025bf2de8f09b76b5faa29ed27d0619e7da90bd 在 CLI 边界用已证的首差比较器对照完整前缀，格式化错位诊断。
pub(super) fn bind_runtime(prefix: &[u8]) -> Result<(), String> {
    let proved = proved_prefix()?;
    if let Some(at) = super::first_difference(proved.as_bytes(), prefix) {
        return Err(format!(
            "runtime differs from verified arithmetic source at byte {at}"
        ));
    }
    Ok(())
}

// verus-boundary 5cebabb1b6ac083f3212cfee151c67849b67abe029df0b7f2766aefb4f040066 用整文件检查返回的同一段前缀核对机器源码与证明模块。
pub(super) fn audit_runtime(prefix: &[u8]) -> Result<(), String> {
    super::machine::bind_machine(prefix)?;
    bind_runtime(prefix)
}
