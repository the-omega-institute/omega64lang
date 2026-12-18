//! Validate a closed business translation against receiver-selected inputs.

use omega64lang_core::business_graph::{
    check_observations, graph_views, Observation, ObservationError, RawNode, ViewError, ViewProblem,
};
use omega64lang_core::business_input::{bind_inputs, read_inputs, InputError, NAMES};
use omega64lang_core::business_render::{check_program, BodyError, Part, ProgramError};
use omega64lang_core::business_runtime::proved_prefix;
use omega64lang_core::scalar_closure::{check_all, Failure};

// verus-boundary 8fb784699b1e10171a6006c9bd4c94163eff3b82bf79b530a9068b146c2c22ba 将同一组原节点和观测交给闭合、字节绑定、执行器复核及布局检查，保留宿主首错次序。
fn check_targets(
    raw_nodes: &[RawNode], goals: &[Observation],
    source: &[u8], expected: &[u8], names: &[&[u8]],
) -> Result<(), String> {
    check_all(raw_nodes, goals).map_err(|error| match error {
        Failure::Graph(row)
        | Failure::Premise(row)
        | Failure::Rule(row) => format!("business goal row {row}: K5 {error:?}"),
        Failure::Limit | Failure::Shape => format!("business goals: K5 {error:?}"),
    })?;

    if !bind_inputs(source, expected, raw_nodes, goals, names) {
        return Err("business source or goal bytes disagree with projected rows".into());
    }
    check_observations(raw_nodes, goals).map_err(|error| match error {
        ObservationError::Shape => "business goals: invalid observation shape".to_owned(),
        ObservationError::Row(row) => format!("business goal row {row}: observation disagreement"),
    })?;

    // Preserve row order, with division before layout on the same row.
    let view_error = graph_views(raw_nodes).err();
    let through_first_error = match view_error {
        Some(error) => &goals[..=error.row],
        None => goals,
    };
    for (row, goal) in through_first_error.iter().enumerate() {
        if matches!(goal.op, 11 | 12 | 30 | 31)
            && omega64lang_core::division_proof::eval_division(goal.op, goal.x, goal.y, goal.z)
                != Some(goal.out)
        {
            return Err(format!(
                "business goal row {row}: division relation disagreement"
            ));
        }
    }
    match view_error {
        Some(ViewError { row, problem: ViewProblem::Layout(slot) }) =>
            Err(format!("business source row {row}: incompatible layout at operand {slot}")),
        Some(ViewError { row, problem: ViewProblem::Reference(slot) }) =>
            Err(format!("business source row {row}: invalid prior reference at operand {slot}")),
        None => Ok(()),
    }
}

/// Bind the supported Rust grammar to the original graph and independently
/// check the requested closed observations. Prefix identity relies on the
/// receiver's trust decision about the supplied reference program.
// verus-boundary 7c54102cefbd5d25af0a7a97c21eba50420b3333df07d585dce54620de667fa5 先检查两份 UTF-8 输入，再调用已证读取器。同一操作表与节点用于核对原始字节、Rust 和视图。宿主选择文件并格式化诊断。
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
    let expected = goals;
    let names = NAMES.map(str::as_bytes);
    let (nodes, goals) = read_inputs(source, expected, &names).map_err(|(target, error)| {
        let role = if target { "goal" } else { "source" };
        match error {
            InputError::Syntax(line) => format!("business {role} syntax at line {line}"),
            InputError::Limit => format!("business {role} exceeds the byte or row limit"),
        }
    })?;
    if nodes.is_empty() {
        return Err("business source has no rows".into());
    }
    if nodes.len() != goals.len() {
        let first = nodes.len().min(goals.len());
        return Err(format!(
            "business goal row {first}: source has {} rows, goals have {}",
            nodes.len(),
            goals.len(),
        ));
    }

    let line_at = |end| 1 + rust[..end].iter().filter(|&&b| b == b'\n').count();
    let prefix = check_program(rust, trusted, &nodes, &names).map_err(|error| match error {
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
                Part::End => ("business entry end".to_owned(), nodes.len() + 1),
                Part::Trailing => ("business Rust trailing bytes".to_owned(), nodes.len() + 2),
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
    })?;
    check_targets(&nodes, &goals, source, expected, &names)?;
    Ok(prefix)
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
