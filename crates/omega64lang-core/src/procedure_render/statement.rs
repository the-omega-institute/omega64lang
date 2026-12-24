//! Render one decoded instruction after flow has selected its visibility.
use alloc::vec::Vec;
use crate::procedure::{Instruction, Kind};
use crate::business_render::{append, write_decimal};
use crate::control::append_local;
#[cfg(verus_keep_ghost)]
use crate::{business_render::decimal, control::{local_node, local_statement}};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn valid(ins: Instruction, bytes: Seq<u8>) -> bool {
    match ins.kind {
        Kind::Text { start, end } => start <= end && end <= bytes.len(),
        _ => true,
    }
}

pub open spec fn node_line(ins: Instruction) -> Seq<u8> {
    decimal(ins.pos as u64) + b" "@ + match ins.kind {
        Kind::Local(op) => local_node(op),
        Kind::Call(i) => b"call "@ + decimal(i as u64) + b"\n"@,
        Kind::Op(i) => b"op "@ + decimal(i as u64) + b"\n"@,
        Kind::Text { start, end } => b"text "@ + decimal((end - start) as u64) + b"\n"@,
        Kind::If(_) => b"if\n"@,
        Kind::Else(_) => b"else\n"@,
        Kind::End(_) => b"end\n"@,
        Kind::Loop => b"loop\n"@,
        Kind::Break(_) => b"break\n"@,
        Kind::Return => b"return\n"@,
        Kind::Finish => b";\n"@,
    }
}

pub open spec fn payload(bytes: Seq<u8>, start: usize, end: usize) -> Seq<u8>
    decreases end - start when start <= end && end <= bytes.len()
{
    if start >= end || end > bytes.len() { Seq::empty() }
    else { payload(bytes, start, (end - 1) as usize) + decimal(bytes[end - 1] as u64) + b","@ }
}

pub open spec fn rust_line(ins: Instruction, bytes: Seq<u8>, enabled: bool) -> Seq<u8> {
    if !enabled { Seq::empty() } else {
        match ins.kind {
            Kind::Local(op) => local_statement(op),
            Kind::Call(i) => b"f"@ + decimal(i as u64) + b"(h);\n"@,
            Kind::Op(i) => b"h.op("@ + decimal(i as u64) + b");\n"@,
            Kind::Text { start, end } => b"h.text(&["@ + payload(bytes, start, end) + b"]);\n"@,
            Kind::If(_) => b"if h.take()!=0{\n"@,
            Kind::Else(_) => b"}else{\n"@,
            Kind::End(_) | Kind::Finish => b"}\n"@,
            Kind::Loop => b"loop{h.tick();\n"@,
            Kind::Break(_) => b"break;\n"@,
            Kind::Return => b"return;\n"@,
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == valid(ins, bytes@),
        ok ==> final(rust)@ == old(rust)@ + rust_line(ins, bytes@, enabled),
        ok ==> final(nodes)@ == old(nodes)@ + node_line(ins),
))]
pub fn emit(rust: &mut Vec<u8>, nodes: &mut Vec<u8>, ins: Instruction, bytes: &[u8], enabled: bool) -> bool {
    if let Kind::Text { start, end } = ins.kind {
        if start > end || end > bytes.len() {
            return false;
        }
    }
    write_decimal(nodes, ins.pos as u64);
    append(nodes, b" ");
    match ins.kind {
        Kind::Local(op) => append_local(rust, nodes, op, enabled),
        Kind::Call(i) => {
            append(nodes, b"call ");
            write_decimal(nodes, i as u64);
            append(nodes, b"\n");
            if enabled {
                append(rust, b"f");
                write_decimal(rust, i as u64);
                append(rust, b"(h);\n");
            }
        }
        Kind::Op(i) => {
            append(nodes, b"op ");
            write_decimal(nodes, i as u64);
            append(nodes, b"\n");
            if enabled {
                append(rust, b"h.op(");
                write_decimal(rust, i as u64);
                append(rust, b");\n");
            }
        }
        Kind::Text { start, end } => {
            append(nodes, b"text ");
            write_decimal(nodes, (end - start) as u64);
            append(nodes, b"\n");
            if enabled {
                append(rust, b"h.text(&[");
                let mut i = start;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        start <= i <= end <= bytes.len(),
                        rust@ == old(rust)@ + b"h.text(&["@ + payload(bytes@, start, i),
                        nodes@ == old(nodes)@ + node_line(ins),
                        ins.kind == (Kind::Text { start, end }),
                        enabled,
                    decreases end - i,
                ))]
                while i < end {
                    write_decimal(rust, bytes[i] as u64);
                    append(rust, b",");
                    i += 1;
                }
                append(rust, b"]);\n");
            }
        }
        _ => {
            let (node, line): (&[u8], &[u8]) = match ins.kind {
                Kind::If(_) => (b"if\n", b"if h.take()!=0{\n"),
                Kind::Else(_) => (b"else\n", b"}else{\n"),
                Kind::End(_) => (b"end\n", b"}\n"),
                Kind::Loop => (b"loop\n", b"loop{h.tick();\n"),
                Kind::Break(_) => (b"break\n", b"break;\n"),
                Kind::Return => (b"return\n", b"return;\n"),
                Kind::Finish => (b";\n", b"}\n"),
                _ => return false,
            };
            append(nodes, node);
            if enabled {
                append(rust, line);
            }
        }
    }
    true
}
