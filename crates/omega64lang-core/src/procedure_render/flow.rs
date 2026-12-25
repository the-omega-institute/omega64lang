//! Reachability and Rust emission for one audit rendering instruction.

use crate::control::{close_reach, BlockKind, Reach};
use crate::procedure::Kind;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use crate::control::fall_code;
#[cfg(verus_keep_ghost)]
use crate::procedure::{
    Closing, Function, Instruction, PRIMITIVES, delimiters, nearest_loop, preceding, targets,
    valid_function, valid_row,
};
#[cfg(verus_keep_ghost)]
use super::{Cursor, Output, Positions, interval};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// A static successor of an instruction within its procedure.
pub open spec fn edge(k: Kind, pc: int, dst: int) -> bool {
    match k {
        Kind::If(d) => dst == pc + 1 || dst == d,
        Kind::End(Some(d)) | Kind::Else(d) | Kind::Break(d) => dst == d,
        Kind::Return | Kind::Finish => false,
        _ => dst == pc + 1,
    }
}

/// A static successor of a live instruction is live in the audit rendering.
pub proof fn follow(
    p: super::Positions, fs: Seq<crate::procedure::Function>, bytes: Seq<u8>,
    files: super::Output, id: usize, pc: int, dst: int,
)
    requires
        id < fs.len(),
        crate::procedure::valid_function(fs, crate::procedure::PRIMITIVES@, id as int),
        p.located(fs, bytes, id, files),
        0 <= pc < fs[id as int].code.len(),
        p.at[pc].live,
        0 <= dst < fs[id as int].code.len(),
        edge(fs[id as int].code[pc].kind, pc, dst),
    ensures
        p.at[dst].live,
{
    let code = fs[id as int].code@;
    let before = p.at[pc];
    let after = p.at[pc + 1];
    let closing = delimiters(code, pc);
    let tail = delimiters(code, pc + 1);
    frames_through(p, fs, bytes, files, id, code.len() as int);
    assert(aligned(code, p.at, pc));
    assert(aligned(code, p.at, pc + 1));
    render_step(p, code, bytes, files, pc);
    assert(valid_row(fs, PRIMITIVES@, id as int, pc));
    assert(targets(code, pc, tail));
    assert(closing == preceding(code[pc].kind, pc as usize, tail));

    match code[pc].kind {
        Kind::If(d) => {
            if dst != pc + 1 {
                pending_from(p, fs, bytes, files, id, pc + 1);
                let top = tail.len() - 1;
                assert(tail[top] == tail.last() && after.blocks[top] == after.blocks.last());
                assert(pending_frame(p.at, tail[top], after.blocks[top]));
                assert(pending_frame(p.at, tail.last(), after.blocks.last()));
                assert(dst == d);
            }
        }
        Kind::Else(d) => {
            pending_from(p, fs, bytes, files, id, pc + 1);
            let top = tail.len() - 1;
            assert(tail[top] == tail.last() && after.blocks[top] == after.blocks.last());
            assert(pending_frame(p.at, tail[top], after.blocks[top]));
            assert(pending_frame(p.at, tail.last(), after.blocks.last()));
            assert(before.blocks[top] == before.blocks.last());
            assert(before.blocks[top].entry);
            assert(after.blocks.last().fallthrough);
            assert(dst == d);
        }
        Kind::Break(d) => {
            let i = choose |i: int| 0 <= i < before.blocks.len()
                && (#[trigger] before.blocks[i]).kind == BlockKind::Loop
                && no_loop_from(before.blocks, i + 1)
                && after.blocks == before.blocks.update(i, Reach {
                    kind: BlockKind::Loop, entry: before.blocks[i].entry, fallthrough: true,
                });
            assert forall |j: int| 0 <= j < tail.len() implies
                ((#[trigger] tail[j]) is Loop) == (before.blocks[j].kind == BlockKind::Loop)
            by {
                assert(paired_frame(code, p.at, pc, tail[j], before.blocks[j]));
            }
            nearest_at(tail, before.blocks, i);
            pending_from(p, fs, bytes, files, id, pc + 1);
            assert(pending_frame(p.at, tail[i], after.blocks[i]));
            assert(before.blocks[i].entry);
            assert(after.blocks[i].fallthrough);
            assert(dst == d);
        }
        Kind::End(Some(d)) => {
            let top = closing.len() - 1;
            assert(closing[top] == closing.last() && before.blocks[top] == before.blocks.last());
            assert(paired_frame(code, p.at, pc, closing[top], before.blocks[top]));
            assert(paired_frame(code, p.at, pc, closing.last(), before.blocks.last()));
            assert(before.blocks[top].entry);
            assert(dst == d);
        }
        Kind::End(None) => {
            let top = closing.len() - 1;
            assert(closing[top] == closing.last() && before.blocks[top] == before.blocks.last());
            assert(paired_frame(code, p.at, pc, closing[top], before.blocks[top]));
            assert(paired_frame(code, p.at, pc, closing.last(), before.blocks.last()));
            assert(before.blocks[top].entry);
        }
        _ => {},
    }
}

/// A live instruction emits a Rust line in the audit rendering.
pub proof fn emitted(
    p: super::Positions, fs: Seq<crate::procedure::Function>, bytes: Seq<u8>,
    files: super::Output, id: usize, pc: int,
)
    requires
        id < fs.len(),
        crate::procedure::valid_function(fs, crate::procedure::PRIMITIVES@, id as int),
        p.located(fs, bytes, id, files),
        0 <= pc < fs[id as int].code.len(),
        p.at[pc].live,
    ensures
        p.emit[pc],
{
    let code = fs[id as int].code@;
    frames_through(p, fs, bytes, files, id, pc);
    assert(aligned(code, p.at, pc));
    render_step(p, code, bytes, files, pc);
    let blocks = p.at[pc].blocks;
    if blocks.len() > 0 {
        assert(blocks[blocks.len() - 1] == blocks.last());
        assert(blocks[blocks.len() - 1].entry);
    }
}

/// Transfer the per-row rendering evidence to the reachability relation.
proof fn render_step(p: Positions, code: Seq<Instruction>, bytes: Seq<u8>, files: Output, pc: int)
    requires p.lines(code, bytes, code.len(), files), 0 <= pc < code.len(),
    ensures step(p.at[pc].blocks, p.at[pc].live, code[pc].kind,
        p.at[pc + 1].blocks, p.emit[pc], p.at[pc + 1].live),
{
    assert(interval(p.at[pc], code[pc], bytes, p.emit[pc], p.at[pc + 1], files));
}

/// Each renderer frame owns one remaining delimiter. A loop also records
/// whether its corresponding head was live when the frame was opened.
spec fn paired_frame(
    code: Seq<Instruction>, at: Seq<Cursor>, pc: int, close: Closing, frame: Reach,
) -> bool {
    match close {
        Closing::Else(_) => frame.kind == BlockKind::If,
        Closing::End(_) => frame.kind == BlockKind::If || frame.kind == BlockKind::Else,
        Closing::Loop(end) => frame.kind == BlockKind::Loop && end < code.len()
            && match code[end as int].kind {
                Kind::End(Some(head)) => head < pc && frame.entry == at[head as int].live,
                _ => false,
            },
    }
}

spec fn aligned(code: Seq<Instruction>, at: Seq<Cursor>, pc: int) -> bool {
    let blocks = at[pc].blocks;
    let close = delimiters(code, pc);
    &&& blocks.len() == close.len()
    &&& forall |i: int| 0 <= i < blocks.len() ==>
        #[trigger] paired_frame(code, at, pc, close[i], blocks[i])
    &&& forall |i: int| 0 <= i < blocks.len() && at[pc].live ==> (#[trigger] blocks[i]).entry
    &&& forall |i: int, j: int| #![trigger blocks[i], blocks[j]]
        0 <= i < j < blocks.len() && blocks[j].entry ==> blocks[i].entry
}

#[verifier::spinoff_prover]
proof fn align_next(code: Seq<Instruction>, at: Seq<Cursor>, pc: int, emit: bool)
    requires 0 <= pc < code.len() <= usize::MAX, at.len() == code.len() + 1, aligned(code, at, pc),
        targets(code, pc, delimiters(code, pc + 1)),
        step(at[pc].blocks, at[pc].live, code[pc].kind, at[pc + 1].blocks, emit, at[pc + 1].live),
    ensures aligned(code, at, pc + 1),
{
    let before = at[pc].blocks;
    let after = at[pc + 1].blocks;
    let close = delimiters(code, pc);
    let tail = delimiters(code, pc + 1);
    let kind = code[pc].kind;
    assert(close == preceding(kind, pc as usize, tail));

    let common = if matches!(kind, Kind::Else(_) | Kind::End(_)) {
        before.len() - 1
    } else {
        before.len() as int
    };
    if matches!(kind, Kind::Break(_)) && at[pc].live {
        let hit = choose |i: int| 0 <= i < before.len() && (#[trigger] before[i]).kind == BlockKind::Loop
            && no_loop_from(before, i + 1)
            && after == before.update(i, Reach {
                kind: BlockKind::Loop, entry: before[i].entry, fallthrough: true,
            });
        assert forall |i: int| 0 <= i < before.len() implies
            (#[trigger] after[i]).entry == before[i].entry && after[i].kind == before[i].kind by {
            if i == hit {}
        }
    }

    assert(after.len() == tail.len());
    assert forall |i: int| 0 <= i < after.len() && i < before.len() implies
        (#[trigger] after[i]).entry == before[i].entry by {
        if matches!(kind, Kind::Else(_)) && i == common {
            assert(before[i] == before.last());
        }
    }
    assert forall |i: int| 0 <= i < after.len() implies
        #[trigger] paired_frame(code, at, pc + 1, tail[i], after[i]) by {
        if i < common {
            assert(tail[i] == close[i]);
            assert(paired_frame(code, at, pc, close[i], before[i]));
            assert(after[i].kind == before[i].kind);
        } else {
            assert(tail[i] == tail.last());
            assert(after[i] == after.last());
        }
    }
    assert forall |i: int| 0 <= i < after.len() && at[pc + 1].live implies
        (#[trigger] after[i]).entry by {
        if matches!(kind, Kind::Else(_) | Kind::End(_)) {
            let top = before.len() - 1;
            assert(before[top] == before.last());
            assert(before[top].entry);
        }
    }
    assert forall |i: int, j: int| #![trigger after[i], after[j]]
        0 <= i < j < after.len() && after[j].entry implies after[i].entry by {
        if j < before.len() {
            assert(before[j].entry);
        } else {
            assert(at[pc].live);
        }
    }
}

proof fn frames_through(p: Positions, fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, pc: int)
    requires id < fs.len(), valid_function(fs, PRIMITIVES@, id as int), p.located(fs, bytes, id, files),
        0 <= pc <= fs[id as int].code@.len(),
    ensures forall |i: int| 0 <= i <= pc ==> #[trigger] aligned(fs[id as int].code@, p.at, i),
    decreases pc,
{
    let code = fs[id as int].code@;
    assert(code.len() == fs[id as int].code.len());
    if pc == 0 {
        assert(aligned(code, p.at, 0));
    } else {
        frames_through(p, fs, bytes, files, id, pc - 1);
        assert(valid_row(fs, PRIMITIVES@, id as int, pc - 1));
        render_step(p, code, bytes, files, pc - 1);
        align_next(code, p.at, pc - 1, p.emit[pc - 1]);
    }
    assert forall |i: int| 0 <= i <= pc implies #[trigger] aligned(code, p.at, i) by {
        if i < pc {
            assert(aligned(code, p.at, i));
        }
    }
}

/// The reverse scan's nearest loop and the renderer's innermost loop agree.
proof fn nearest_at(close: Seq<Closing>, blocks: Seq<Reach>, hit: int)
    requires close.len() == blocks.len(), 0 <= hit < blocks.len(),
        blocks[hit].kind == BlockKind::Loop, no_loop_from(blocks, hit + 1),
        forall |i: int| 0 <= i < close.len() ==>
            ((#[trigger] close[i]) is Loop) == (blocks[i].kind == BlockKind::Loop),
    ensures match close[hit] {
        Closing::Loop(end) => nearest_loop(close) == Some(end),
        _ => false,
    },
    decreases close.len(),
{
    let last = close.len() - 1;
    assert(close[last] == close.last());
    if hit < last {
        assert(!(close[last] is Loop));
        assert forall |i: int| 0 <= i < close.drop_last().len() implies
            ((#[trigger] close.drop_last()[i]) is Loop)
                == (blocks.drop_last()[i].kind == BlockKind::Loop) by {
            assert(close.drop_last()[i] == close[i]);
        }
        assert(no_loop_from(blocks.drop_last(), hit + 1)) by {
            assert forall |i: int| hit + 1 <= i < blocks.drop_last().len() implies
                (#[trigger] blocks.drop_last()[i]).kind != BlockKind::Loop by {
                assert(blocks.drop_last()[i] == blocks[i]);
            }
        }
        nearest_at(close.drop_last(), blocks.drop_last(), hit);
    }
}

/// An open frame with a live exit makes the row after its delimiter live.
/// An if without an else always has its false path, even if its body returns.
spec fn pending_frame(at: Seq<Cursor>, close: Closing, frame: Reach) -> bool {
    match close {
        Closing::Else(end) => frame.entry ==> at[end + 1].live,
        Closing::End(end) => frame.entry && (frame.kind == BlockKind::If || frame.fallthrough)
            ==> at[end + 1].live,
        Closing::Loop(end) => frame.entry && frame.fallthrough ==> at[end + 1].live,
    }
}

spec fn pending(code: Seq<Instruction>, at: Seq<Cursor>, pc: int) -> bool {
    let close = delimiters(code, pc);
    forall |i: int| 0 <= i < close.len() ==> #[trigger] pending_frame(at, close[i], at[pc].blocks[i])
}

#[verifier::spinoff_prover]
proof fn pending_prev(code: Seq<Instruction>, at: Seq<Cursor>, pc: int, emit: bool)
    requires 0 <= pc < code.len() <= usize::MAX, at.len() == code.len() + 1,
        aligned(code, at, pc), aligned(code, at, pc + 1),
        targets(code, pc, delimiters(code, pc + 1)),
        step(at[pc].blocks, at[pc].live, code[pc].kind, at[pc + 1].blocks, emit, at[pc + 1].live),
        pending(code, at, pc + 1),
    ensures pending(code, at, pc),
{
    let before = at[pc].blocks;
    let after = at[pc + 1].blocks;
    let close = delimiters(code, pc);
    let tail = delimiters(code, pc + 1);
    let kind = code[pc].kind;
    assert(close == preceding(kind, pc as usize, tail));

    if matches!(kind, Kind::Break(_)) && at[pc].live {
        let hit = choose |i: int| 0 <= i < before.len() && (#[trigger] before[i]).kind == BlockKind::Loop
            && no_loop_from(before, i + 1)
            && after == before.update(i, Reach {
                kind: BlockKind::Loop, entry: before[i].entry, fallthrough: true,
            });
        assert forall |i: int| 0 <= i < before.len() implies
            (#[trigger] after[i]).entry == before[i].entry && after[i].kind == before[i].kind
                && (before[i].fallthrough ==> after[i].fallthrough) by {
            if i == hit {}
        }
    }
    assert forall |i: int| 0 <= i < close.len() implies #[trigger] pending_frame(at, close[i], before[i]) by {
        if matches!(kind, Kind::Else(_) | Kind::End(_)) && i == close.len() - 1 {
            assert(close[i] == close.last());
            assert(before[i] == before.last());
            assert(paired_frame(code, at, pc, close[i], before[i]));
            assert(pending_frame(at, close[i], before[i]));
        } else {
            assert(i < tail.len() && close[i] == tail[i]);
            assert(after[i].entry == before[i].entry);
            assert(after[i].kind == before[i].kind);
            assert(before[i].fallthrough ==> after[i].fallthrough);
            assert(pending_frame(at, tail[i], after[i]));
            assert(pending_frame(at, close[i], before[i]));
        }
    }
}

proof fn pending_from(p: Positions, fs: Seq<Function>, bytes: Seq<u8>, files: Output, id: usize, pc: int)
    requires id < fs.len(), valid_function(fs, PRIMITIVES@, id as int), p.located(fs, bytes, id, files),
        0 <= pc <= fs[id as int].code@.len(),
        forall |i: int| 0 <= i <= fs[id as int].code@.len() ==>
            #[trigger] aligned(fs[id as int].code@, p.at, i),
    ensures pending(fs[id as int].code@, p.at, pc),
    decreases fs[id as int].code@.len() - pc,
{
    let code = fs[id as int].code@;
    assert(code.len() == fs[id as int].code.len());
    if pc < code.len() {
        pending_from(p, fs, bytes, files, id, pc + 1);
        assert(valid_row(fs, PRIMITIVES@, id as int, pc));
        render_step(p, code, bytes, files, pc);
        pending_prev(code, p.at, pc, p.emit[pc]);
    }
}

/// No loop remains in the suffix starting at this stack index.
pub open spec fn no_loop_from(blocks: Seq<Reach>, start: int) -> bool {
    forall |i: int| start <= i < blocks.len() ==> (#[trigger] blocks[i]).kind != BlockKind::Loop
}

/// The three frame errors of the audit renderer.
pub open spec fn missing_frame(blocks: Seq<Reach>, live: bool, kind: Kind) -> bool {
    match kind {
        Kind::Else(_) | Kind::End(_) => blocks.len() == 0,
        Kind::Break(_) => live && no_loop_from(blocks, 0),
        _ => false,
    }
}

/// One transition of the audit renderer, with the top of the stack last.
pub open spec fn step(
    before: Seq<Reach>, live: bool, kind: Kind, after: Seq<Reach>, emit: bool, next: bool,
) -> bool {
    match kind {
        Kind::If(_) | Kind::Loop => {
            let block_kind = if matches!(kind, Kind::Loop) { BlockKind::Loop } else { BlockKind::If };
            after == before.push(Reach { kind: block_kind, entry: live, fallthrough: false })
                && emit == live && next == live
        }
        Kind::Else(_) => {
            let top = before.last();
            before.len() > 0
                && after == before.update(before.len() - 1, Reach {
                    kind: BlockKind::Else, entry: top.entry, fallthrough: live,
                })
                && emit == top.entry && next == top.entry
        }
        Kind::End(_) => {
            let top = before.last();
            before.len() > 0 && after == before.drop_last()
                && emit == top.entry && next == (top.entry && fall_code(top, live))
        }
        Kind::Break(_) => {
            emit == live && !next && if live {
                exists |i: int| 0 <= i < before.len() && (#[trigger] before[i]).kind == BlockKind::Loop
                    && no_loop_from(before, i + 1)
                    && after == before.update(i, Reach {
                        kind: BlockKind::Loop, entry: before[i].entry, fallthrough: true,
                    })
            } else {
                after == before
            }
        }
        Kind::Return => after == before && emit == live && !next,
        Kind::Finish => after == before && emit && next == live,
        Kind::Local(_) | Kind::Call(_) | Kind::Op(_) | Kind::Text { .. } =>
            after == before && emit == live && next == live,
    }
}

}

/// Return whether to emit Rust for this instruction and the live bit for the next.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none() == missing_frame(old(blocks)@, live, kind),
        match out {
            Some((emit, next)) => step(old(blocks)@, live, kind, final(blocks)@, emit, next),
            None => final(blocks)@ == old(blocks)@,
        },
))]
pub fn advance(blocks: &mut Vec<Reach>, live: bool, kind: Kind) -> Option<(bool, bool)> {
    match kind {
        Kind::If(_) | Kind::Loop => {
            let block_kind = if matches!(kind, Kind::Loop) { BlockKind::Loop } else { BlockKind::If };
            blocks.push(Reach { kind: block_kind, entry: live, fallthrough: false });
            Some((live, live))
        }
        Kind::Else(_) => {
            let len = blocks.len();
            if len == 0 {
                return None;
            }
            // The host requires a frame here. The parser checks its kind.
            let top = blocks[len - 1];
            blocks[len - 1] = Reach { kind: BlockKind::Else, entry: top.entry, fallthrough: live };
            Some((top.entry, top.entry))
        }
        Kind::End(_) => {
            let Some(top) = blocks.pop() else { return None; };
            Some((top.entry, close_reach(top, live)))
        }
        Kind::Break(_) => {
            if !live {
                return Some((false, false));
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = blocks@; }
            // Only the first loop found from the top receives the break.
            let mut i = blocks.len();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    live, matches!(kind, Kind::Break(_)), before == old(blocks)@,
                    blocks@ == before, i <= before.len(), no_loop_from(before, i as int),
                decreases i,
            ))]
            while i > 0 {
                i -= 1;
                let block = blocks[i];
                if let BlockKind::Loop = block.kind {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(before[i as int].kind == BlockKind::Loop);
                        assert(no_loop_from(before, i + 1));
                        assert(!no_loop_from(before, 0)) by {
                            if no_loop_from(before, 0) {
                                assert(before[i as int].kind != BlockKind::Loop);
                            }
                        }
                    }
                    blocks[i] = Reach { fallthrough: true, ..block };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(blocks@ == before.update(i as int, Reach {
                            kind: BlockKind::Loop, entry: before[i as int].entry, fallthrough: true,
                        }));
                        assert(step(before, live, kind, blocks@, true, false));
                    }
                    return Some((true, false));
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(no_loop_from(before, i as int));
                }
            }
            None
        }
        Kind::Return => Some((live, false)),
        Kind::Finish => Some((true, live)),
        Kind::Local(_) | Kind::Call(_) | Kind::Op(_) | Kind::Text { .. } => Some((live, live)),
    }
}

#[cfg(verus_keep_ghost)]
verus! {

use crate::control::{ReplayProgress, ReplayWord, values};
use crate::front_guard::RowPoint;
use crate::procedure::{ReplayState, step_result, valid_program};

/// Physical value-stack effects of a successful adjacent control edge.
pub open spec fn action(fs: Seq<Function>, q: RowPoint, r: RowPoint) -> bool {
    let a = q.active;
    let b = r.active;
    let stack = values(a.vm.stack);
    let after = values(b.vm.stack);
    let pc = a.vm.frame.pc as int;
    let kind = a.kind(fs);
    match kind {
        Kind::Call(id) => {
            let f = fs[id as int];
            let base = b.vm.frame.base as int;
            let args = stack.skip(base);
            &&& id < fs.len() && b.id == id && b.vm.frame.pc == 0
            &&& r.callers == q.callers.push(a)
            &&& a.vm.frame.base <= base && b.vm.frame.depth == a.vm.frame.depth + 1
            &&& base + f.args == stack.len()
            &&& after == stack.take(base)
            &&& values(b.slots) == args + Seq::new((f.slots - f.args) as nat, |i: int| 0u64)
            &&& b.vm.fuel + f.args == a.vm.fuel
        },
        Kind::Return | Kind::Finish => {
            let p = q.callers.last();
            &&& q.callers.len() > 0 && r.callers == q.callers.drop_last()
            &&& stack.len() == a.vm.frame.base + 1
            &&& b.id == p.id && values(b.slots) == values(p.slots)
            &&& b.vm.frame.base == p.vm.frame.base && b.vm.frame.depth == p.vm.frame.depth
            &&& (p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
                && p.kind(fs) is Call) ==> {
                &&& b.vm.frame.pc == p.vm.frame.pc + 1
                &&& after == stack
                &&& b.vm.fuel == a.vm.fuel
            }
        },
        Kind::If(_) | Kind::Loop | Kind::End(_) | Kind::Break(_) | Kind::Else(_) => {
            &&& b.id == a.id && r.callers == q.callers
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& values(b.slots) == values(a.slots)
            &&& match kind {
                Kind::If(dst) => {
                    &&& a.vm.frame.base < stack.len()
                    &&& after == stack.drop_last()
                    &&& b.vm.fuel + 1 == a.vm.fuel
                    &&& b.vm.frame.pc as int == if stack.last() != 0 { pc + 1 } else { dst as int }
                },
                Kind::Loop => after == stack && b.vm.fuel + 1 == a.vm.fuel
                    && b.vm.frame.pc as int == pc + 1,
                Kind::End(None) => after == stack && b.vm.fuel == a.vm.fuel
                    && b.vm.frame.pc as int == pc + 1,
                Kind::End(Some(dst)) | Kind::Break(dst) | Kind::Else(dst) =>
                    after == stack && b.vm.fuel == a.vm.fuel && b.vm.frame.pc == dst,
                _ => false,
            }
        },
        _ => true,
    }
}

/// Extract the physical control action from the recorded successful VM edge.
pub proof fn prove_action(fs: Seq<Function>, bytes: Seq<u8>, q: RowPoint, r: RowPoint)
    requires
        valid_program(fs, PRIMITIVES@),
        q.active.id < fs.len(),
        q.active.vm.frame.pc < fs[q.active.id as int].code@.len(),
        q.vm_step(fs, bytes, r),
    ensures action(fs, q, r),
{
    let a = q.active;
    let b = r.active;
    let stack = values(a.vm.stack);
    let after = values(b.vm.stack);
    let kind = a.kind(fs);
    match kind {
        Kind::Call(id) => {
            let f = fs[id as int];
            let base = b.vm.frame.base as int;
            assert(q.call(fs, r));
            assert(id == b.id);
            assert(valid_function(fs, PRIMITIVES@, id as int));
            assert(a.vm.frame.base <= base);
            vstd::assert_seqs_equal!(after, stack.take(base));
            let args = stack.skip(base);
            let zeros = Seq::new((f.slots - f.args) as nat, |i: int| 0u64);
            vstd::assert_seqs_equal!(values(b.slots), args + zeros, i => {
                assert(b.slots[i] == if i < f.args {
                    a.vm.stack[base + i]
                } else {
                    ReplayWord { value: 0, origin: None }
                });
            });
        },
        Kind::Return | Kind::Finish => {
            let p = q.callers.last();
            let ready = ReplayState { frame: p.vm.frame, ..a.vm };
            assert(q.resume(fs, r));
            assert(step_result::<()>(fs, a.id as int, a.vm, a.vm, Ok(ReplayProgress::Returned)));
            assert(a.vm.stack.len() == a.vm.frame.base + 1);
            assert(step_result::<()>(fs, p.id as int, ready, b.vm, Ok(ReplayProgress::Moved)));
            if p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
                && p.kind(fs) is Call
            {
                assert(b.vm.frame.pc == p.vm.frame.pc + 1);
                assert(b.vm.stack =~= a.vm.stack);
            }
        },
        Kind::If(_) => {
            assert(step_result::<()>(fs, a.id as int, a.vm, b.vm, Ok(ReplayProgress::Moved)));
            assert(a.vm.fuel > 0 && a.vm.frame.base < a.vm.stack.len());
            assert(b.vm.stack =~= a.vm.stack.drop_last());
            vstd::assert_seqs_equal!(after, stack.drop_last());
            assert(stack.last() == a.vm.stack.last().value);
        },
        Kind::Loop | Kind::End(_) | Kind::Break(_) | Kind::Else(_) => {
            assert(step_result::<()>(fs, a.id as int, a.vm, b.vm, Ok(ReplayProgress::Moved)));
            assert(b.vm.stack =~= a.vm.stack);
            match kind {
                Kind::Loop => { assert(a.vm.fuel > 0); },
                Kind::End(_) | Kind::Break(_) | Kind::Else(_) => {},
                _ => {},
            }
        },
        _ => {},
    }
}


use crate::control::frame_prefix;
use crate::front_guard::{DrivePath, record_run};

/// A move inside one function can touch only words above its frame base.
#[verifier::spinoff_prover]
proof fn same_frame(fs: Seq<Function>, bytes: Seq<u8>, q: RowPoint, r: RowPoint)
    requires
        q.vm_step(fs, bytes, r),
        q.active.id < fs.len(), q.active.vm.frame.pc < fs[q.active.id as int].code@.len(),
        q.active.vm.frame.base <= q.active.vm.stack.len(),
        !matches!(q.active.kind(fs), Kind::Call(_) | Kind::Return | Kind::Finish),
    ensures ({
        let a = q.active.vm;
        let b = r.active.vm;
        &&& q.callers == r.callers && q.active.id == r.active.id
        &&& a.frame.base == b.frame.base && a.frame.depth == b.frame.depth
        &&& b.fuel <= a.fuel && frame_prefix(a.stack, b.stack, a.frame.base as nat)
    }),
{
    let a = q.active.vm;
    let b = r.active.vm;
    let k = q.active.kind(fs);
    let base = a.frame.base as int;
    let before = a.stack;
    let after = b.stack;
    match k {
        Kind::Local(_) | Kind::Op(_) | Kind::Text { .. } => {
            let ready = choose |x: ReplayState| #[trigger] q.data_done(fs, bytes, r, x)
                && step_result::<()>(fs, q.active.id as int, x, b, Ok(ReplayProgress::Moved));
            assert(b.stack == ready.stack && b.fuel == ready.fuel);
            let cost = crate::procedure::data_cost(k, PRIMITIVES@).unwrap();
            let n = before.len() - cost.0;
            assert(base <= n);
            if crate::procedure::buffer_kind(k) {
                let h = q.heaps.last();
                let next = r.heaps.last();
                let result = choose |result| #[trigger] crate::procedure::buffer_completion(
                    k, bytes, &h, &next, before, after, a.fuel, b.fuel, result, Ok(()));
                assert(after == if cost.1 == 1 { before.take(n).push(result.unwrap().unwrap()) }
                    else { before.take(n) });
            } else if let Kind::Local(op) = k {
                assert(after == crate::control::local_stack(op, before, q.active.slots));
            } else {
                assert(crate::procedure::result_stack(k, before, after));
            }
            vstd::assert_seqs_equal!(before.take(base), after.take(base));
        },
        Kind::If(_) => {
            assert(base < before.len() && after == before.drop_last());
            vstd::assert_seqs_equal!(before.take(base), after.take(base));
        },
        _ => { assert(before == after); },
    }
}

/// The returned child owns exactly the part of the stack above its
/// entry base. In particular every older word retains its origin.
spec fn span(v: Seq<RowPoint>, start: int, stop: int) -> bool {
    let a = v[start];
    let b = v[stop];
    &&& start <= stop < v.len()
    &&& b.callers == a.callers && b.active.id == a.active.id
    &&& b.active.vm.frame.base == a.active.vm.frame.base
    &&& b.active.vm.frame.depth == a.active.vm.frame.depth
    &&& b.active.vm.fuel <= a.active.vm.fuel
    &&& frame_prefix(a.active.vm.stack, b.active.vm.stack, a.active.vm.frame.base as nat)
    &&& forall |i: int| start <= i <= stop ==> {
        &&& (#[trigger] v[i]).callers.len() >= a.callers.len()
        &&& v[i].callers.take(a.callers.len() as int) == a.callers
    }
}

#[verifier::spinoff_prover]
proof fn after_child(fs: Seq<Function>, v: Seq<RowPoint>, i: int, j: int)
    requires
        0 <= i, i+2 <= j < v.len(), v[i].call(fs, v[i+1]),
        span(v, i+1, j-1), v[j-1].resume(fs, v[j]),
        v[i].active.id < fs.len(), v[i].active.vm.frame.pc < fs[v[i].active.id as int].code@.len(),
    ensures ({
        let a = v[i].active;
        let b = v[j].active;
        let c = v[j-1].active;
        &&& v[j].callers == v[i].callers && a.id == b.id && a.slots == b.slots
        &&& a.vm.frame.base == b.vm.frame.base && a.vm.frame.depth == b.vm.frame.depth
        &&& b.vm.frame.pc == a.vm.frame.pc + 1
        &&& b.vm.fuel == c.vm.fuel && b.vm.stack == c.vm.stack
        &&& b.vm.stack == v[i+1].active.vm.stack.push(c.vm.stack.last())
        &&& b.vm.fuel <= a.vm.fuel && frame_prefix(a.vm.stack, b.vm.stack, a.vm.frame.base as nat)
    }),
{
    let a = v[i].active;
    let b = v[j].active;
    let c = v[j-1].active;
    let p = v[j-1].callers;
    let child = v[i+1].active.vm;
    assert(p.last() == a && ext_equal(p.drop_last(), v[i].callers));
    let ready = ReplayState { frame: a.vm.frame, ..c.vm };
    assert(step_result::<()>(fs, a.id as int, ready, b.vm, Ok(ReplayProgress::Moved)));
    assert(ext_equal(b.vm.stack, c.vm.stack));
    assert(c.vm.stack.len() == child.frame.base + 1);
    assert(ext_equal(child.stack, c.vm.stack.take(child.frame.base as int)));
    vstd::assert_seqs_equal!(b.vm.stack, child.stack.push(c.vm.stack.last()));
    let base = a.vm.frame.base as int;
    assert(base <= child.frame.base);
    vstd::assert_seqs_equal!(a.vm.stack.take(base), b.vm.stack.take(base));
}

/// Follow this frame until its own return. A nested call is paired first,
/// so its return cannot be selected as this frame's continuation.
#[verifier::spinoff_prover]
proof fn leave(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath, i: int) -> (j: int)
    requires
        super::projected(fs, bytes, files, path),
        0 <= i < path.v.len(), path.v[i].callers.len() > 0,
        path.v.last().callers.len() == 0,
    ensures i < j < path.v.len(), span(path.v, i, j-1), path.v[j-1].resume(fs, path.v[j]),
    decreases path.v.len() - i,
{
    let v = path.v;
    let q = v[i];
    let a = q.active;
    let d = q.callers.len() as int;
    assert(q != v.last());
    assert(i + 1 < v.len());
    assert(super::visit(fs, bytes, files, path, i));
    if matches!(a.kind(fs), Kind::Return | Kind::Finish) {
        assert(ext_equal(q.callers.take(d), q.callers));
        assert(span(v, i, i));
        i+1
    } else {
        let next = if a.kind(fs) is Call {
            assert(q.call(fs, v[i+1]));
            let n = leave(fs, bytes, files, path, i+1);
            after_child(fs, v, i, n);
            n
        } else {
            same_frame(fs, bytes, q, v[i+1]);
            i+1
        };
        assert(v[next].callers == q.callers);
        let end = leave(fs, bytes, files, path, next);
        assert forall |k: int| i <= k < end implies {
            &&& (#[trigger] v[k]).callers.len() >= q.callers.len()
            &&& v[k].callers.take(d) == q.callers
        } by {
            let stack = v[k].callers;
            if k == i {
                assert(ext_equal(stack.take(d), q.callers));
            } else if k < next {
                assert(span(v, i+1, next-1));
                assert(stack.take(d+1) == q.callers.push(a));
                vstd::assert_seqs_equal!(stack.take(d), q.callers, t => {
                    assert(stack[t] == stack.take(d+1)[t]);
                });
            }
        }
        end
    }
}

/// The interval after a call and before its first matching continuation
/// preserves the saved caller, even at a return from a deeper invocation.
pub open spec fn paired(fs: Seq<Function>, path: DrivePath, at: int, j: int) -> bool {
    let v = path.v;
    let p = v[at];
    let entry = v[at+1];
    let ret = v[j-1];
    let back = v[j];
    let d = p.callers.len() as int;
    let a = p.active;
    let b = back.active;
    let c = ret.active;
    &&& 0 <= at && at+2 <= j < v.len()
    &&& p.call(fs, entry) && p.files == entry.files && path.seg[at] == path.seg[at+1]
    &&& forall |i: int| at < i < j ==> {
        &&& (#[trigger] v[i]).callers.len() > d
        &&& v[i].callers.take(d+1) == p.callers.push(a)
        &&& v[i].callers[d] == a
    }
    &&& ret.callers == p.callers.push(a) && c.id == entry.active.id
    &&& c.vm.frame.base == entry.active.vm.frame.base
    &&& c.vm.frame.depth == entry.active.vm.frame.depth
    &&& c.vm.stack.len() == c.vm.frame.base + 1
    &&& matches!(c.kind(fs), Kind::Return | Kind::Finish) && ret.resume(fs, back)
    &&& back.callers == p.callers && b.id == a.id && b.slots == a.slots
    &&& b.vm.frame.pc == a.vm.frame.pc + 1
    &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
    &&& b.vm.fuel == c.vm.fuel && c.vm.fuel <= entry.active.vm.fuel
    &&& b.vm.stack == c.vm.stack && b.vm.stack == entry.active.vm.stack.push(c.vm.stack.last())
    &&& ret.heaps == back.heaps && ret.files == back.files && path.seg[j-1] == path.seg[j]
}

#[verifier::spinoff_prover]
pub proof fn match_call(fs: Seq<Function>, bytes: Seq<u8>, files: Output, path: DrivePath, at: int)
    -> (j: int)
    requires
        super::projected(fs, bytes, files, path), record_run(fs, bytes, path.v, path.seg),
        0 <= at < path.v.len()-1, path.v[at].active.kind(fs) is Call,
        path.v.last().callers.len() == 0,
    ensures paired(fs, path, at, j),
{
    let v = path.v;
    let p = v[at];
    let d = p.callers.len() as int;
    assert(super::visit(fs, bytes, files, path, at));
    assert(p.call(fs, v[at+1]));
    let j = leave(fs, bytes, files, path, at+1);
    assert(super::visit(fs, bytes, files, path, j-1));
    after_child(fs, v, at, j);
    assert forall |i: int| at < i < j implies {
        &&& (#[trigger] v[i]).callers.len() > d
        &&& v[i].callers.take(d+1) == p.callers.push(p.active)
        &&& v[i].callers[d] == p.active
    } by {
        assert(v[i].callers.take(d+1) == v[at+1].callers);
        assert(v[i].callers[d] == v[i].callers.take(d+1)[d]);
    }
    j
}
}
