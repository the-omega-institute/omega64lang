//! Validate a closed business translation against receiver-selected inputs.

use omega64lang_core::audit_rules::single_annotation;
use omega64lang_core::business_graph::{
    check_observations, graph_views, Observation, ObservationError, RawNode, ViewError, ViewProblem,
};
use omega64lang_core::business_input::bind_inputs;
use omega64lang_core::business_render::{check_program, BodyError, Part, ProgramError};
use omega64mm0_core::{check_closed, input, Failure, Goal, Node, CLOSED, OPS};


// verus-boundary f8fdc9f30e092a37d6c5b9703222c8fc93be56005342a44cc74aa5af35c2066c 将冻结输入解析的语法和资源错误格式化为审计诊断。
fn input_error(role: &str, error: input::Error) -> String {
    match error {
        input::Error::Syntax(line) => format!("business {role} syntax at line {line}"),
        input::Error::Limit => format!("business {role} exceeds the byte or row limit"),
    }
}

// verus-boundary 07e79e76928f53cc73a39c7e2cf5561a21b0e08c27bac7d2abaf6cc6ff0f6f56 从原图和目标组装冻结 K5 输入并投影目标，调用已证的原始字节绑定、图闭合、视图传播和除法求值，在宿主组合首错。
fn check_targets(
    nodes: &[Node], raw_nodes: &[RawNode], goals: &[Goal],
    source: &[u8], expected: &[u8], names: &[&[u8]],
) -> Result<(), String> {
    // The witness is derived from the caller's nodes and goals. Frozen K5
    // checks the order, arity, three premises and closed result of each row.
    let mut witness = Vec::with_capacity(2 + 6 * nodes.len());
    witness.extend([CLOSED, nodes.len() as u64]);
    for (node, goal) in nodes.iter().zip(goals) {
        witness.extend([
            node.op,
            node.refs,
            node.x,
            node.y,
            node.z,
            goal.x ^ goal.out,
        ]);
    }
    check_closed(nodes, goals, &witness).map_err(|error| match error {
        Failure::Graph(row)
        | Failure::Premise(row)
        | Failure::Rule(row)
        | Failure::Conclusion(row) => format!("business goal row {row}: K5 {error:?}"),
        Failure::Limit | Failure::Shape => format!("business goals: K5 {error:?}"),
    })?;

    drop(witness);
    let observations: Vec<_> = goals.iter().map(|g| Observation {
        op: g.op, x: g.x, y: g.y, z: g.z, out: g.out,
    }).collect();
    if !bind_inputs(source, expected, raw_nodes, &observations, names) {
        return Err("business source or goal bytes disagree with projected rows".into());
    }
    check_observations(raw_nodes, &observations).map_err(|error| match error {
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
// verus-boundary 3c9496c25868a65fb3ac12f55a393834808a6539e0ca80c7265f93d372f6b9e5 调用冻结解析器并投影原节点，用同一目录表和输入核对原始字节、Rust 文本及视图，格式化诊断。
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
    let nodes = input::program(source).map_err(|e| input_error("source", e))?;
    let expected = goals;
    let goals = input::goals(expected).map_err(|e| input_error("goal", e))?;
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

    let raw_nodes: Vec<_> = nodes
        .iter()
        .map(|node| RawNode {
            op: node.op,
            refs: node.refs,
            x: node.x,
            y: node.y,
            z: node.z,
        })
        .collect();
    let names = OPS.map(str::as_bytes);
    let line_at = |end| 1 + rust[..end].iter().filter(|&&b| b == b'\n').count();
    let prefix = check_program(rust, trusted, &raw_nodes, &names).map_err(|error| match error {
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
    check_targets(&nodes, &raw_nodes, &goals, source, expected, &names)?;
    Ok(prefix)
}

// Reconstruct the actual runtime from the module used by verify.omega-core.
// Keep the executable text verbatim. Only ghost annotations are removable.
// The one external print is fixed explicitly and lies outside the proof.
// verus-boundary 8acb8832f18d0568db2bcd512e1c5cba3d1d3f7d2911997a10c6bde6dc518c3c 读取 Verus 已登记模块的文本，识别单行注解、固定外部打印语句和行守卫。字符串解析及注解提取需独立复核。
pub(super) fn proved_prefix() -> Result<String, &'static str> {
    extract_prefix(include_str!("../../crates/omega64lang-core/src/native_proof.rs"))
}

// verus-boundary ba1d96e712a5f2489d43abbc7ffa5eb07d865ca184870fecf20724744017abef 解析证明模块的标记和行格式，核对固定打印与守卫。单行注解边界由已证 single_annotation 检查，源码切分仍为外部前提。
pub(super) fn extract_prefix(proof: &str) -> Result<String, &'static str> {
    const START: &str = "// Generated runtime starts here.\n";
    const END: &str = "// End of generated runtime.\n";
    let (before, rest) = proof.split_once(START).ok_or("missing runtime start")?;
    let (body, after) = rest.split_once(END).ok_or("missing runtime end")?;
    if (!before.is_empty() && !before.ends_with('\n')) || !body.ends_with('\n')
        || before.contains(END) || rest.contains(START) || after.contains(END)
    {
        return Err("ambiguous runtime markers");
    }
    let mut prefix =
        String::from("#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]\n");
    let mut lines = body.lines();
    let mut printed = false;
    while let Some(line) = lines.next() {
        if line.starts_with("#[cfg_attr(verus_keep_ghost, verus_spec(") && line.ends_with("))]")
            && single_annotation(&line.as_bytes()[1..], b'[', b']')
        {
            continue;
        }
        if line == "#[cfg(verus_keep_ghost)]" {
            let ghost = lines.next().ok_or("missing proof")?;
            // Only the standalone program prints. Preserve the entire row
            // function when stripping its no_std receiver build guard.
            if ghost == "fn m_row(label:&str,mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,mut r4:u64,)->u64{" {
                prefix.push_str(ghost);
                prefix.push('\n');
                continue;
            }
            if !ghost.starts_with("proof! {") || !single_annotation(&ghost.as_bytes()[7..], b'{', b'}') {
                return Err("unrecognized proof annotation");
            }
            continue;
        }
        if line == "#[cfg(not(verus_keep_ghost))]" {
            let print = lines.next().ok_or("missing print")?;
            if printed || print != "{let a=s0;let b=s1;let c=s2;let d=s3;println!(\"{label} {a} {b} {c} {d}\");}" {
                return Err("unrecognized external statement");
            }
            printed = true;
            prefix.push_str(&print[1..print.len() - 1]);
        } else if line.starts_with('#') || line.starts_with("proof!") {
            return Err("unknown annotation");
        } else {
            prefix.push_str(line);
        }
        prefix.push('\n');
    }
    if !printed {
        return Err("no external print");
    }
    let (_, gate) = proof.split_once("fn row_gate(").ok_or("missing gate")?;
    let (_, gate) = gate.split_once(" -> u64 {\n").ok_or("missing gate body")?;
    let (gate, _) = gate.split_once("\ns0}\n").ok_or("missing gate end")?;
    let (_, row) = prefix.split_once("fn m_row(").ok_or("missing row")?;
    let (_, row) = row.split_once(")->u64{\n").ok_or("missing row body")?;
    let (guard, _) = row
        .split_once("\nlet a=s0;let b=s1;assert!(a!=0,\"row {b} {label}\");\n")
        .ok_or("missing row assertion")?;
    if gate != guard {
        return Err("row gate differs from proof");
    }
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
