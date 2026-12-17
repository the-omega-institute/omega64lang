//! Translation validation for the scalar machine prefix, using the independent
//! source parser and concrete target byte comparison.

use super::source::{self, Kind, PRIMITIVES, REQUIRE_ROW, SHOW_ROW};
use std::fmt::Write as _;

const PREDICATES: &[u8] = include_bytes!("../predicates.o64");
const MACHINE: &[u8] = include_bytes!("../machine.o64");
const NATIVE: &[u8] = include_bytes!("../native.o64");
const HEADER: &str = "#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]\n";

const REQUIRE_EXPR: &str = "assert!(a!=0,\"row {b} {label}\")";
const SHOW_EXPR: &str = "println!(\"{label} {a} {b} {c} {d}\")";
const WORD_EXPRESSIONS: [&str; 12] = [
    "a.wrapping_add(b)",
    "a.wrapping_sub(b)",
    "a.wrapping_mul(b)",
    "a/b",
    "a%b",
    "if b<64 {a<<(b as u32)}else{0}",
    "if b<64 {a>>(b as u32)}else{0}",
    "a&b",
    "a|b",
    "a^b",
    "if a==b {1u64}else{0u64}",
    "if a<b {1u64}else{0u64}",
];

// verus-boundary d6e90848cecb366e37daaecd164562ceb4eba44dc4381249902b0324480c8908 将编译时嵌入的三个原始文件交给独立机器翻译检查器。
pub(super) fn bind_machine(target: &[u8]) -> Result<(), String> {
    validate(PREDICATES, MACHINE, NATIVE, target)
}

/// Reconstruct each target instruction from source identity and stack slots.
/// This uses the audit parser's resolved calls and checked control structure.
// verus-boundary 693730b118b0475111af613e95083912bbf1604d9cf2fb7bfe06a3e9b310f56f 将独立解析的机器动作与栈槽编码为目标 Rust 文法，调用已证首差比较器对照实际前缀。机器生成器不参与此比较。
pub(super) fn validate(
    predicates: &[u8],
    machine: &[u8],
    native: &[u8],
    target: &[u8],
) -> Result<(), String> {
    let mut templates: Vec<_> = WORD_EXPRESSIONS
        .iter()
        .zip(PRIMITIVES)
        .map(|(expr, (name, _, _))| (name, "2", "1", *expr))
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
    let mut expected = String::from(HEADER);
    for (function, name) in functions.iter().zip(&names) {
        write!(expected, "fn {name}(").unwrap();
        if *name == "m_row" {
            expected.push_str("label:&str,");
        }
        for arg in 0..function.args {
            write!(expected, "mut r{arg}:u64,").unwrap();
        }
        expected.push_str(")->u64{\n");
        for slot in function.args..function.slots {
            writeln!(expected, "let mut r{slot}=0u64;").unwrap();
        }
        let mut depth = 0;
        for instruction in &function.code {
            match instruction.kind {
                Kind::Push(value) => {
                    writeln!(expected, "let s{depth}={value}u64;").unwrap();
                    depth += 1;
                }
                Kind::Get(slot) => {
                    writeln!(expected, "let s{depth}=r{slot};").unwrap();
                    depth += 1;
                }
                Kind::Set(slot) => {
                    depth -= 1;
                    writeln!(expected, "r{slot}=s{depth};").unwrap();
                }
                Kind::Call(callee) => {
                    let argc = functions[callee].args;
                    depth -= argc;
                    write!(expected, "let s{depth}={}(", names[callee]).unwrap();
                    for arg in depth..depth + argc {
                        write!(expected, "s{arg},").unwrap();
                    }
                    expected.push_str(");\n");
                    depth += 1;
                }
                Kind::Op(op) => {
                    let (take, give, expr) = match op {
                        0..=11 => (2, 1, WORD_EXPRESSIONS[op]),
                        REQUIRE_ROW => (2, 0, REQUIRE_EXPR),
                        SHOW_ROW => (4, 0, SHOW_EXPR),
                        _ if PRIMITIVES.get(op).is_some_and(|entry| entry.0 == "drop") => {
                            (1, 0, "let _=a")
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
                    depth -= take;
                    for (argument, slot) in ["a", "b", "c", "d"].iter().zip(depth..depth + take) {
                        write!(expected, "let {argument}=s{slot};").unwrap();
                    }
                    if give != 0 {
                        write!(expected, "let s{depth}=").unwrap();
                    }
                    writeln!(expected, "{expr};").unwrap();
                    depth += give;
                }
                Kind::If(_) => {
                    expected.push_str("if s0!=0{\n");
                    depth = 0;
                }
                Kind::Else(_) => expected.push_str("}else{\n"),
                Kind::End(_) => expected.push_str("}\n"),
                Kind::Loop => expected.push_str("loop{\n"),
                Kind::Break(_) => expected.push_str("break;\n"),
                Kind::Return => {
                    expected.push_str("return s0;\n");
                    depth = 0;
                }
                Kind::Finish => expected.push_str("s0}\n"),
                Kind::Text { .. } => {
                    return Err(format!(
                        "machine source byte {}: text in scalar body",
                        instruction.pos
                    ))
                }
            }
        }
    }
    super::compare(
        "machine source -> native Rust prefix",
        expected.as_bytes(),
        target,
    )
}
