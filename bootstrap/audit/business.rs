//! Validate a closed business translation against receiver-selected inputs.

use omega64lang_core::business_graph::reference_slot;
use omega64lang_core::layout;
use omega64mm0_core::{check_closed, input, Failure, Goal, Node, CLOSED, OPS};

const ENTRY: &[u8] = b"fn main(){\n";
const END: &[u8] = b"}\n";

// verus-boundary f8fdc9f30e092a37d6c5b9703222c8fc93be56005342a44cc74aa5af35c2066c 将冻结输入解析的语法和资源错误格式化为审计诊断。
fn input_error(role: &str, error: input::Error) -> String {
    match error {
        input::Error::Syntax(line) => format!("business {role} syntax at line {line}"),
        input::Error::Limit => format!("business {role} exceeds the byte or row limit"),
    }
}

/// The caller supplies a separately pinned and reviewed program. Its entry
/// locates the end of the trusted prefix. No candidate bytes select the split.
// verus-boundary 93fc0f8170b9db54db9b8a33c5c842116253633dae18ac9dea284cc685b878ee 以唯一规范入口切分接收者参考文件，参考版本的来源由接收者固定。
fn trusted_prefix(program: &[u8]) -> Result<&[u8], String> {
    let mut offset = 0;
    let mut entry = None;
    for line in program.split_inclusive(|&byte| byte == b'\n') {
        if line == ENTRY && (offset == 0 || entry.replace(offset).is_some()) {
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

struct Candidate<'a> {
    bytes: &'a [u8],
    offset: usize,
    line: usize,
}

impl Candidate<'_> {
    // Compare the next complete piece, reporting coordinates in the whole file.
    // verus-boundary ecffbe4575b7866f4cbfbd9e6b2d9e8bd96f5c3a221e3c31e8587b64fbd9581c 将剩余字节切片交给首差规则，成功后前移完整文件坐标。
    fn expect(&mut self, subject: &str, expected: &[u8]) -> Result<(), String> {
        let end = self.bytes.len().min(self.offset + expected.len());
        super::compare_at(
            subject,
            expected,
            &self.bytes[self.offset..end],
            self.line,
            self.offset,
        )?;
        self.offset = end;
        self.line += expected.iter().filter(|&&byte| byte == b'\n').count();
        Ok(())
    }
}

/// Bind the supported Rust grammar to the original graph and independently
/// check the requested closed observations. Prefix identity relies on the
/// receiver's trust decision about the supplied reference program.
// verus-boundary 66daad63ba56250b927415f4a1960d4ee7d540f3fe637d43777210080a2232e8 使用独立的有限业务 Rust 文法对照三槽和前缀全字节，调用冻结 K5 核验接收者目标。Rust 求值语义另证。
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
    let mut candidate = Candidate {
        bytes: rust,
        offset: head.len(),
        line: line_at(head.len()),
    };
    candidate.expect("business entry", ENTRY)?;
    for (row, node) in nodes.iter().enumerate() {
        // This grammar describes the sole permitted statement. The raw node
        // still carries edge ordinals, including edges with equal resolved values.
        let name = OPS[(node.op - 1) as usize];
        let [x, y, z] = std::array::from_fn(|slot| {
            let raw = [node.x, node.y, node.z][slot];
            if !reference_slot(node.refs, slot) {
                format!("{raw}u64")
            } else {
                format!("v{raw}")
            }
        });
        let statement = format!(
            "let v{row}=m_row(\"{name}\",{row},{},{x},{y},{z});\n",
            node.op
        );
        candidate.expect(&format!("business Rust row {row}"), statement.as_bytes())?;
    }
    candidate.expect("business entry end", END)?;
    super::compare_at(
        "business Rust trailing bytes",
        b"",
        &rust[candidate.offset..],
        candidate.line,
        candidate.offset,
    )?;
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

// verus-boundary 0531159c3744f555cf1489a756c967d077bdc9b2a4b0c7a37dfd119fd9448a1e 解析业务文件入口并对照证明源码，文件切分属于外部解析边界。
pub(super) fn audit_runtime(program: &[u8]) -> Result<(), String> {
    bind_runtime(trusted_prefix(program)?)
}
