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

#[cfg(verus_keep_ghost)]
verus! {

use crate::control::{values, ReplayProgress};
use crate::front_guard::RowPoint;
use crate::procedure::{
    buffer_arity, buffer_completion, buffer_effect, buffer_kind, buffer_transition, can_invoke,
    data_cost, issued, output_status, step_result, valid_program, BufferResult, Function,
    ReplayState, PRIMITIVES,
};

/// The successful effect on the recorded heaps and physical value stack.
/// The heap conclusion applies when the input history has a last entry.
pub open spec fn buffer_action(fs: Seq<Function>, bytes: Seq<u8>, q: RowPoint, r: RowPoint) -> bool {
    let kind = q.active.kind(fs);
    if buffer_kind(kind) && q.heaps.len() > 0 {
        let a = q.active.vm;
        let b = r.active.vm;
        let (take, give, ticks) = data_cost(kind, PRIMITIVES@).unwrap();
        let before = values(a.stack);
        let after = values(b.stack);
        let n = before.len() - take;
        let args = a.stack.subrange(n, a.stack.len() as int);
        let h = q.heaps.last();
        let next = r.heaps.last();
        let result: BufferResult = if give == 1 { Ok(Some(b.stack.last())) } else { Ok(None) };
        &&& a.frame.base + take <= before.len()
        &&& b.fuel + ticks == a.fuel
        &&& r.heaps == q.heaps.push(next) && next.valid()
        &&& values(args) == before.skip(n)
        &&& after == if give == 1 { before.take(n).push(b.stack.last().value) }
            else { before.take(n) }
        &&& can_invoke(kind, PRIMITIVES@, h.words().len() as usize, a.frame.base, a.stack, a.fuel)
        &&& buffer_effect(kind, bytes, &h, &next, args, result)
        &&& match kind {
            Kind::Text { start, end } => {
                &&& start <= end <= bytes.len()
                &&& after.last() == h.words().len()
                &&& h.added(&next, Seq::new((end - start) as nat, |i: int| bytes[start + i] as u64))
            },
            _ => true,
        }
    } else {
        true
    }
}

pub proof fn prove_buffer(fs: Seq<Function>, bytes: Seq<u8>, q: RowPoint, r: RowPoint)
    requires
        valid_program(fs, PRIMITIVES@),
        q.active.id < fs.len(),
        q.active.vm.frame.pc < fs[q.active.id as int].code@.len(),
        q.vm_step(fs, bytes, r),
    ensures buffer_action(fs, bytes, q, r),
{
    let kind = q.active.kind(fs);
    if !buffer_kind(kind) || q.heaps.len() == 0 {
        return;
    }
    let a = q.active.vm;
    let b = r.active.vm;
    let id = q.active.id as int;
    let ready = choose |s: ReplayState| #[trigger] q.data_done(fs, bytes, r, s)
        && step_result::<()>(fs, id, s, b, Ok(ReplayProgress::Moved));
    assert(ready.frame == a.frame);
    assert(ext_equal(b.stack, ready.stack) && b.fuel == ready.fuel);

    let h = q.heaps.last();
    let next = r.heaps.last();
    let (take, give, ticks) = data_cost(kind, PRIMITIVES@).unwrap();
    let n = a.stack.len() - take;
    let args = a.stack.subrange(n, a.stack.len() as int);
    buffer_arity(kind);
    assert(buffer_transition(kind, bytes, &h, &next, a.frame.base, a.stack, b.stack,
        a.fuel, b.fuel, Ok(())));
    assert(can_invoke(kind, PRIMITIVES@, h.words().len() as usize, a.frame.base, a.stack, a.fuel));
    let result = choose |x: BufferResult| #[trigger]
        buffer_completion(kind, bytes, &h, &next, a.stack, b.stack, a.fuel, b.fuel, x, Ok(()));
    assert(buffer_effect(kind, bytes, &h, &next, args, result));
    assert(output_status(kind, a.stack, a.fuel, (take, give, ticks), result) == Ok(()));
    assert(result.is_ok());
    assert(give == if result.unwrap().is_some() { 1nat } else { 0nat });

    let before = values(a.stack);
    let after = values(b.stack);
    vstd::assert_seqs_equal!(values(args), before.skip(n));
    if give == 1 {
        assert(b.stack.last() == result.unwrap().unwrap());
        vstd::assert_seqs_equal!(after, before.take(n).push(b.stack.last().value));
    } else {
        vstd::assert_seqs_equal!(after, before.take(n));
    }

    if let Kind::Text { start, end } = kind {
        assert(start <= end <= bytes.len());
        let literal = bytes.subrange(start as int, end as int);
        let handle = choose |x: Result<usize, crate::buffer_rules::HeapFault>|
            #[trigger] issued(x) == result && h.allocate_effect(&next, literal, x);
        assert(handle.is_ok());
        assert(after.last() == h.words().len());
        vstd::assert_seqs_equal!(
            Seq::new(literal.len(), |i: int| literal[i] as u64),
            Seq::new((end - start) as nat, |i: int| bytes[start + i] as u64)
        );
    }
}

}
