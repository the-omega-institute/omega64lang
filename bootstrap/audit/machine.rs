//! Translation validation for the scalar machine prefix, using the independent
//! source parser and concrete target byte comparison.

use super::source::{self, Kind, PRIMITIVES, REQUIRE_ROW, SHOW_ROW, VALUE_LIMIT};
use omega64lang_core::audit_rules::{
    append_machine_call, append_machine_local, append_word_instruction, stack_after, word_lowering,
    WORD_RULES,
};
use std::io::Write as _;

const PREDICATES: &[u8] = include_bytes!("../predicates.o64");
const MACHINE: &[u8] = include_bytes!("../machine.o64");
const NATIVE: &[u8] = include_bytes!("../native.o64");
const HEADER: &str = "#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]\n";

const REQUIRE_EXPR: &str = "assert!(a!=0,\"row {b} {label}\")";
const SHOW_EXPR: &str = "println!(\"{label} {a} {b} {c} {d}\")";

// verus-boundary d6e90848cecb366e37daaecd164562ceb4eba44dc4381249902b0324480c8908 将编译时嵌入的三个原始文件交给独立机器翻译检查器。
pub(super) fn bind_machine(target: &[u8]) -> Result<(), String> {
    validate(PREDICATES, MACHINE, NATIVE, target)
}

/// Reconstruct each target instruction from source identity and stack slots.
/// This uses the audit parser's resolved calls and checked control structure.
// verus-boundary 5f49c2ea019b04c3f8ac494f2fe6d0121d7c5a4d04eddf75326f33f186e28c0f 独立解析机器和包装，用同一指令的栈深调用已证的字节写入，串接其余目标语句，再比较实际前缀。
pub(super) fn validate(
    predicates: &[u8],
    machine: &[u8],
    native: &[u8],
    target: &[u8],
) -> Result<(), String> {
    let mut templates: Vec<_> = WORD_RULES
        .iter()
        .map(|&(name, expr)| (name, "2", "1", expr))
        .collect();
    templates.extend([
        ("drop", "1", "0", "let _=a"),
        ("require_row", "2", "0", REQUIRE_EXPR),
        ("show_row", "4", "0", SHOW_EXPR),
    ]);
    source::native_rules(native, &templates)?;
    let wrapper = source::machine_row(native)?;
    let source = [predicates, b"\n", machine, b"\n", wrapper].concat();
    let functions = source::parse_machine(&source)?;
    let names = functions
        .iter()
        .map(|function| source::function_name(&source, function))
        .collect::<Result<Vec<_>, _>>()?;
    // Local instructions, calls and binary operations use the checked operand stack.
    let mut expected = HEADER.as_bytes().to_vec();
    for (function, name) in functions.iter().zip(&names) {
        write!(expected, "fn {name}(").unwrap();
        if *name == "m_row" {
            expected.extend_from_slice(b"label:&str,");
        }
        for arg in 0..function.args {
            write!(expected, "mut r{arg}:u64,").unwrap();
        }
        expected.extend_from_slice(b")->u64{\n");
        for slot in function.args..function.slots {
            writeln!(expected, "let mut r{slot}=0u64;").unwrap();
        }
        for instruction in &function.code {
            let depth = instruction.depth;
            match instruction.kind {
                Kind::Local(local) => {
                    append_machine_local(&mut expected, local, depth, VALUE_LIMIT)
                        .ok_or_else(|| format!(
                            "machine source byte {}: local stack depth differs",
                            instruction.pos
                        ))?;
                }
                Kind::Call(callee) => {
                    append_machine_call(
                        &mut expected,
                        names[callee].as_bytes(),
                        depth,
                        functions[callee].args,
                        VALUE_LIMIT,
                    )
                    .ok_or_else(|| format!(
                        "machine source byte {}: call stack depth differs",
                        instruction.pos
                    ))?;
                }
                Kind::Op(op) => {
                    if op < WORD_RULES.len() {
                        let rule = word_lowering(op, depth).ok_or_else(|| {
                            format!(
                                "machine source byte {}: binary stack underflow",
                                instruction.pos
                            )
                        })?;
                        append_word_instruction(
                            &mut expected,
                            rule.left,
                            rule.right,
                            rule.expression.as_bytes(),
                        );
                        continue;
                    }
                    let (take, expr) = match op {
                        REQUIRE_ROW => (2, REQUIRE_EXPR),
                        SHOW_ROW => (4, SHOW_EXPR),
                        _ if PRIMITIVES.get(op).is_some_and(|entry| entry.0 == "drop") => {
                            (1, "let _=a")
                        }
                        _ => {
                            return Err(format!(
                                "machine source byte {}: unsupported primitive",
                                instruction.pos
                            ))
                        }
                    };
                    if matches!(op, REQUIRE_ROW | SHOW_ROW) && *name != "m_row" {
                        return Err(format!(
                            "machine source byte {}: row effect outside m_row",
                            instruction.pos
                        ));
                    }
                    let start = stack_after(depth, take, 0, VALUE_LIMIT).ok_or_else(|| format!(
                        "machine source byte {}: primitive stack depth differs",
                        instruction.pos
                    ))?;
                    for (argument, slot) in ["a", "b", "c", "d"].iter().zip(start..depth) {
                        write!(expected, "let {argument}=s{slot};").unwrap();
                    }
                    writeln!(expected, "{expr};").unwrap();
                }
                Kind::If(_) => expected.extend_from_slice(b"if s0!=0{\n"),
                Kind::Else(_) => expected.extend_from_slice(b"}else{\n"),
                Kind::End(_) => expected.extend_from_slice(b"}\n"),
                Kind::Loop => expected.extend_from_slice(b"loop{\n"),
                Kind::Break(_) => expected.extend_from_slice(b"break;\n"),
                Kind::Return => expected.extend_from_slice(b"return s0;\n"),
                Kind::Finish => expected.extend_from_slice(b"s0}\n"),
                Kind::Text { .. } => {
                    return Err(format!(
                        "machine source byte {}: text in scalar body",
                        instruction.pos
                    ))
                }
            }
        }
    }
    super::compare("machine source -> native Rust prefix", &expected, target)
}
