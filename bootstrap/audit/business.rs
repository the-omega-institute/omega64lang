//! Validate a closed business translation against receiver-selected inputs.

use omega64lang_core::business_graph::{reference_slot, RawNode};
use omega64lang_core::business_render::{check_body, BodyError, Part, ENTRY};
use omega64lang_core::layout;
use omega64mm0_core::{check_closed, input, Failure, Goal, Node, CLOSED, OPS};


// verus-boundary f8fdc9f30e092a37d6c5b9703222c8fc93be56005342a44cc74aa5af35c2066c 将冻结输入解析的语法和资源错误格式化为审计诊断。
fn input_error(role: &str, error: input::Error) -> String {
    match error {
        input::Error::Syntax(line) => format!("business {role} syntax at line {line}"),
        input::Error::Limit => format!("business {role} exceeds the byte or row limit"),
    }
}

/// The caller supplies a separately pinned and reviewed program. Its entry
/// locates the end of the trusted prefix. No candidate bytes select the split.
// verus-boundary 3326fbf690914438fae1c1b547e844cb136e42139f38f16b42ce88056cb60f64 以唯一规范入口切分接收者参考文件，参考版本的来源由接收者固定。
fn trusted_prefix(program: &[u8]) -> Result<&[u8], String> {
    let mut offset = 0;
    let mut entry = None;
    for line in program.split_inclusive(|&byte| byte == b'\n') {
        if line == ENTRY.as_slice() && (offset == 0 || entry.replace(offset).is_some()) {
            return Err("trusted business program needs a nonempty prefix and one entry".into());
        }
        offset += line.len();
    }
    entry
        .map(|offset| &program[..offset])
        .ok_or_else(|| "trusted business program has no canonical entry".into())
}

// verus-boundary 314eabb7987422d1bbe0f72aa5821714342aa23fd7cca5152496463e87d800ec 从原图和目标组装冻结 K5 检查输入，沿已核验的边调用语言布局规则并报告首个失败。
fn check_targets(nodes: &[Node], goals: &[Goal]) -> Result<(), String> {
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

    // K5 proves the word-level graph. Referenced layouts are a language rule.
    let mut views = Vec::with_capacity(nodes.len());
    for (row, node) in nodes.iter().enumerate() {
        let goal = &goals[row];
        if matches!(goal.op, 11 | 12 | 30 | 31)
            && omega64lang_core::division_proof::eval_division(goal.op, goal.x, goal.y, goal.z)
                != Some(goal.out)
        {
            return Err(format!(
                "business goal row {row}: division relation disagreement"
            ));
        }
        let inputs = [node.x, node.y, node.z];
        let [x, y, z] = std::array::from_fn(|slot| {
            reference_slot(node.refs, slot).then(|| views[inputs[slot] as usize])
        });
        let view = layout(node.op, x, y, z).map_err(|slot| {
            format!("business source row {row}: incompatible layout at operand {slot}")
        })?;
        views.push(view);
    }
    Ok(())
}

/// Bind the supported Rust grammar to the original graph and independently
/// check the requested closed observations. Prefix identity relies on the
/// receiver's trust decision about the supplied reference program.
// verus-boundary 6ebf839dd241a7874e470fdbb5af81358928c02850a32f1c64ce19094bf1b250 解析冻结输入、投影原始图和助记符、检查接收端前缀并格式化字节诊断。语句字节比较由已证 check_body 执行，目标由冻结 K5 核验。
pub(super) fn check_business(
    source: &[u8],
    goals: &[u8],
    rust: &[u8],
    trusted: &[u8],
) -> Result<(), String> {
    for (role, bytes) in [("source", source), ("goals", goals)] {
        std::str::from_utf8(bytes).map_err(|error| {
            format!(
                "business {role}: invalid UTF-8 at byte {}",
                error.valid_up_to()
            )
        })?;
    }
    let nodes = input::program(source).map_err(|e| input_error("source", e))?;
    let goals = input::goals(goals).map_err(|e| input_error("goal", e))?;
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

    let prefix = trusted_prefix(trusted)?;
    let head = &rust[..prefix.len().min(rust.len())];
    let line_at = |end| 1 + head[..end].iter().filter(|&&b| b == b'\n').count();
    if let Some(first) = super::first_difference(prefix, head) {
        let line = line_at(first);
        let reason = if first == head.len() {
            "got EOF"
        } else {
            "mismatch"
        };
        return Err(format!(
            "trusted business prefix: line {line}, byte {first}: {reason}"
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
    check_body(&rust[head.len()..], &raw_nodes, &names).map_err(|error| match error {
        BodyError::UnknownOpcode(row) => format!("business source row {row}: unknown opcode"),
        BodyError::Bytes(error) => {
            let (subject, line) = match error.part {
                Part::Entry => ("business entry".to_owned(), 0),
                Part::Row(row) => (format!("business Rust row {row}"), row + 1),
                Part::End => ("business entry end".to_owned(), nodes.len() + 1),
                Part::Trailing => ("business Rust trailing bytes".to_owned(), nodes.len() + 2),
            };
            let at = head.len() + error.offset;
            super::byte_mismatch(
                &subject,
                line_at(head.len()) + line,
                at,
                error.expected,
                rust.get(at).copied()
            )
        }
    })?;
    check_targets(&nodes, &goals)
}

// Reconstruct the actual runtime from the module used by verify.omega-core.
// Keep the executable text verbatim. Only ghost annotations are removable.
// The one external print is fixed explicitly and lies outside the proof.
// verus-boundary 9e8b516acc07d87b66867cdac09d5fc82bdc7670dab5cb6d6d01074803a7c399 读取 Verus 已登记模块的文本，识别单行注解、固定外部打印语句和行守卫。字符串解析及注解提取需独立复核。
pub(super) fn proved_prefix() -> Result<String, &'static str> {
    let proof = include_str!("../../crates/omega64lang-core/src/native_proof.rs");
    let (_, body) = proof
        .split_once("// Generated runtime starts here.\n")
        .ok_or("missing runtime start")?;
    let (body, _) = body
        .split_once("// End of generated runtime.\n")
        .ok_or("missing runtime end")?;
    let mut prefix =
        String::from("#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]\n");
    let mut lines = body.lines();
    let mut printed = false;
    while let Some(line) = lines.next() {
        if line.starts_with("#[cfg_attr(verus_keep_ghost, verus_spec(") && line.ends_with("))]") {
            continue;
        }
        if line == "#[cfg(verus_keep_ghost)]" {
            let ghost = lines.next().ok_or("missing proof")?;
            if !ghost.starts_with("proof! {") || !ghost.ends_with('}') {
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

// verus-boundary 30db545e7279978f6c1401893f819b560b90a2d539fa55f371214008629fdf00 切分实际业务入口，依次检查机器源码到 Rust 前缀及 Rust 前缀到证明模块的绑定。
pub(super) fn audit_runtime(program: &[u8]) -> Result<(), String> {
    let prefix = trusted_prefix(program)?;
    super::machine::bind_machine(prefix)?;
    bind_runtime(prefix)
}
