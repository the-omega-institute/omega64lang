//! Control-flow checks on the actual decoded procedure, before replay.
use crate::control::{Local, PcMove, ReplayControl};
#[cfg(verus_keep_ghost)]
use crate::control::{selected_pc, valid_pc_move};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const VALUE_LIMIT: usize = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Local(Local),
    Call(usize),
    Op(usize),
    Text { start: usize, end: usize },
    If(usize),
    Else(usize),
    End(Option<usize>),
    Loop,
    Break(usize),
    Return,
    Finish,
}

#[derive(Clone, Copy, Debug)]
pub struct Instruction {
    pub pos: usize,
    pub depth: usize,
    pub kind: Kind,
}

pub struct Function {
    pub pos: usize,
    pub args: usize,
    pub slots: usize,
    pub code: Vec<Instruction>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Closing {
    End(usize),
    Else(usize),
    Loop(usize),
}

#[cfg(verus_keep_ghost)]
verus! {
/// Block delimiters remaining to the right of pc, inner delimiter last.
/// Opening targets do not participate in constructing their own witnesses.
pub open spec fn delimiters(code: Seq<Instruction>, pc: int) -> Seq<Closing>
    recommends 0 <= pc <= code.len(),
    decreases code.len() - pc,
{
    if pc < 0 || pc >= code.len() { Seq::empty() }
    else { preceding(code[pc].kind, pc as usize, delimiters(code, pc + 1)) }
}

pub open spec fn preceding(kind: Kind, pc: usize, tail: Seq<Closing>) -> Seq<Closing> {
    match kind {
        Kind::End(None) => tail.push(Closing::End(pc)),
        Kind::End(Some(_)) => tail.push(Closing::Loop(pc)),
        Kind::Else(_) => tail.drop_last().push(Closing::Else(pc)),
        Kind::If(_) => tail.drop_last(),
        Kind::Loop => tail.drop_last(),
        _ => tail,
    }
}

pub open spec fn nearest_loop(tail: Seq<Closing>) -> Option<usize>
    decreases tail.len(),
{
    if tail.len() == 0 { None }
    else {
        match tail.last() {
            Closing::Loop(end) => Some(end),
            _ => nearest_loop(tail.drop_last()),
        }
    }
}

pub open spec fn targets(code: Seq<Instruction>, pc: int, tail: Seq<Closing>) -> bool
    recommends 0 <= pc < code.len(),
{
    match code[pc].kind {
        Kind::If(dst) => tail.len() > 0 && match tail.last() {
            Closing::End(end) => dst == end + 1,
            Closing::Else(end) => dst == end + 1,
            _ => false,
        },
        Kind::Else(dst) => tail.len() > 0 && match tail.last() {
            Closing::End(end) => dst == end + 1,
            _ => false,
        },
        Kind::Loop => tail.len() > 0 && match tail.last() {
            Closing::Loop(end) => pc < end < code.len()
                && code[end as int].kind == Kind::End(Some(pc as usize)),
            _ => false,
        },
        Kind::Break(dst) => match nearest_loop(tail) {
            Some(end) => dst == end + 1,
            None => false,
        },
        _ => true,
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == match nearest_loop(tail@) {
        Some(end) => dst == end + 1,
        None => false,
    },
))]
fn exits_loop(tail: &[Closing], dst: usize) -> bool {
    let mut i = tail.len();
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(tail@.take(i as int), tail@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tail.len(), nearest_loop(tail@) == nearest_loop(tail@.take(i as int)),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix = tail@.take(i + 1);
            assert(prefix.last() == tail@[i as int]);
            assert(ext_equal(prefix.drop_last(), tail@.take(i as int)));
            assert(nearest_loop(prefix) == nearest_loop(tail@));
        }
        let entry = tail[i];
        if let Closing::Loop(end) = entry {
            return dst > 0 && dst - 1 == end;
        }
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires pc < code.len(),
    ensures ok ==> targets(code@, pc as int, old(tail)@)
        && final(tail)@ == preceding(code@[pc as int].kind, pc, old(tail)@),
))]
fn check_target(code: &[Instruction], pc: usize, tail: &mut Vec<Closing>) -> bool {
    let ins = code[pc];
    match ins.kind {
        Kind::End(None) => tail.push(Closing::End(pc)),
        Kind::End(Some(_)) => tail.push(Closing::Loop(pc)),
        Kind::Else(dst) => {
            let top = tail.pop();
            let Some(Closing::End(end)) = top else { return false; };
            if dst == 0 || dst - 1 != end { return false; }
            tail.push(Closing::Else(pc));
        }
        Kind::If(dst) => {
            let top = tail.pop();
            return match top {
                Some(Closing::End(end)) => dst > 0 && dst - 1 == end,
                Some(Closing::Else(end)) => dst > 0 && dst - 1 == end,
                _ => false,
            };
        }
        Kind::Loop => {
            let top = tail.pop();
            let Some(Closing::Loop(end)) = top else { return false; };
            if end <= pc || end >= code.len() { return false; }
            let last = code[end];
            return matches!(last.kind, Kind::End(Some(start)) if start == pc);
        }
        Kind::Break(dst) => return exits_loop(tail, dst),
        _ => {}
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
/// Local stack effect. Calls consume the declared arguments and resume
/// with exactly one word. A return has no local successor.
pub open spec fn effect(kind: Kind, id: int, slots: usize, fs: Seq<Function>,
    ops: Seq<(&str, usize, usize)>) -> Option<(usize, usize)>
    recommends 0 <= id < fs.len(),
{
    match kind {
        Kind::Local(op) => if crate::control::local_slot_ok(op, slots as nat) {
            if op is Set { Some((1, 0)) } else { Some((0, 1)) }
        } else { None },
        Kind::Call(i) => if i < id { Some((fs[i as int].args, 1)) } else { None },
        Kind::Op(i) => if i < ops.len() { Some((ops[i as int].1, ops[i as int].2)) } else { None },
        Kind::Text { .. } => Some((0, 1)),
        Kind::If(_) | Kind::Return | Kind::Finish => Some((1, 0)),
        _ => Some((0, 0)),
    }
}

pub open spec fn depth_rule(ins: Instruction, take: usize, give: usize) -> bool {
    ins.depth <= VALUE_LIMIT && take <= ins.depth && ins.depth - take + give <= VALUE_LIMIT
    && match ins.kind {
        Kind::If(_) | Kind::Return | Kind::Finish => ins.depth == 1,
        Kind::Loop | Kind::Else(_) | Kind::End(_) | Kind::Break(_) => ins.depth == 0,
        _ => true,
    }
}

pub open spec fn destination(code: Seq<Instruction>, dst: int, height: int) -> bool {
    0 <= dst < code.len() && code[dst].depth == height
}

pub open spec fn successors(code: Seq<Instruction>, pc: int, height: int) -> bool
    recommends 0 <= pc < code.len(),
{
    match code[pc].kind {
        Kind::If(dst) => pc < dst && destination(code, dst as int, height)
            && destination(code, pc + 1, height),
        Kind::Else(dst) => pc < dst && destination(code, dst as int, height),
        Kind::Break(dst) => pc < dst && destination(code, dst as int, height),
        Kind::End(Some(dst)) => dst < pc && destination(code, dst as int, height)
            && code[dst as int].kind == Kind::Loop,
        Kind::Return | Kind::Finish => true,
        _ => destination(code, pc + 1, height),
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires id < fs.len(),
    ensures out == effect(kind, id as int, slots, fs@, ops@),
))]
fn stack_effect(kind: Kind, id: usize, slots: usize, fs: &[Function],
    ops: &[(&str, usize, usize)]) -> Option<(usize, usize)> {
    match kind {
        Kind::Local(op) => {
            if let Local::Get(i) | Local::Set(i) = op {
                if i >= slots { return None; }
            }
            Some(crate::control::local_effect(op))
        }
        Kind::Call(i) => if i < id { Some((fs[i].args, 1)) } else { None },
        Kind::Op(i) => if i < ops.len() { Some((ops[i].1, ops[i].2)) } else { None },
        Kind::Text { .. } => Some((0, 1)),
        Kind::If(_) | Kind::Return | Kind::Finish => Some((1, 0)),
        _ => Some((0, 0)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires pc < code.len(),
    ensures ok ==> depth_rule(code@[pc as int], take, give)
        && successors(code@, pc as int, code@[pc as int].depth - take + give),
))]
fn check_depth(code: &[Instruction], pc: usize, take: usize, give: usize) -> bool {
    let ins = code[pc];
    if ins.depth > VALUE_LIMIT { return false; }
    let Some(next) = crate::audit_rules::stack_after(ins.depth, take, give, VALUE_LIMIT)
        else { return false; };
    match ins.kind {
        Kind::If(_) | Kind::Return | Kind::Finish => if ins.depth != 1 { return false; },
        Kind::Loop | Kind::Else(_) | Kind::End(_) | Kind::Break(_) => if ins.depth != 0 { return false; },
        _ => {}
    }
    match ins.kind {
        Kind::If(dst) => {
            if dst <= pc || dst >= code.len() || code[dst].depth != next { return false; }
        }
        Kind::Else(dst) | Kind::Break(dst) =>
            return pc < dst && dst < code.len() && code[dst].depth == next,
        Kind::End(Some(dst)) => {
            if dst >= pc { return false; }
            let head = code[dst];
            return head.depth == next && matches!(head.kind, Kind::Loop);
        }
        Kind::Return | Kind::Finish => return true,
        _ => {}
    }
    pc + 1 < code.len() && code[pc + 1].depth == next
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn valid_row(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int, pc: int) -> bool
    recommends 0 <= id < fs.len(), 0 <= pc < fs[id].code@.len(),
{
    let code = fs[id].code@;
    let ins = code[pc];
    &&& (ins.kind == Kind::Finish) == (pc + 1 == code.len())
    &&& targets(code, pc, delimiters(code, pc + 1))
    &&& match effect(ins.kind, id, fs[id].slots, fs, ops) {
        None => false,
        Some((take, give)) => depth_rule(ins, take, give)
            && successors(code, pc, ins.depth - take + give),
    }
}

pub open spec fn valid_function(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int) -> bool
    recommends 0 <= id < fs.len(),
{
    let f = fs[id];
    &&& f.args <= f.slots <= 64
    &&& f.code@.len() > 0
    &&& f.code@[0].depth == 0
    &&& delimiters(f.code@, 0).len() == 0
    &&& forall |pc: int| 0 <= pc < f.code@.len() ==> #[trigger] valid_row(fs, ops, id, pc)
}

pub open spec fn valid_program(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>) -> bool {
    &&& fs.len() > 0
    &&& fs.last().args == 0
    &&& forall |id: int| 0 <= id < fs.len() ==> #[trigger] valid_function(fs, ops, id)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires id < fs.len(),
    ensures out.is_ok() ==> valid_function(fs@, ops@, id as int),
))]
fn check_function(fs: &[Function], ops: &[(&str, usize, usize)], id: usize) -> Result<(), usize> {
    let f = &fs[id];
    let code = &f.code;
    if f.args > f.slots || f.slots > 64 || code.is_empty() || code[0].depth != 0 {
        return Err(0);
    }
    let mut tail = Vec::new();
    let mut pc = code.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pc <= code.len(), id < fs.len(), f == &fs@[id as int], code == &f.code,
            f.args <= f.slots <= 64, code.len() > 0, code@[0].depth == 0,
            tail@ == delimiters(code@, pc as int),
            forall |i: int| pc <= i < code.len() ==> #[trigger] valid_row(fs@, ops@, id as int, i),
        decreases pc,
    ))]
    while pc > 0 {
        pc -= 1;
        let ins = code[pc];
        if matches!(ins.kind, Kind::Finish) != (pc + 1 == code.len()) {
            return Err(pc);
        }
        let Some((take, give)) = stack_effect(ins.kind, id, f.slots, fs, ops)
            else { return Err(pc); };
        if !check_depth(code, pc, take, give) || !check_target(code, pc, &mut tail) {
            return Err(pc);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(valid_row(fs@, ops@, id as int, pc as int));
            assert(tail@ == delimiters(code@, pc as int));
        }
    }
    if tail.is_empty() { Ok(()) } else { Err(0) }
}

/// Check every function, including rows omitted from live Rust and calls
/// not taken on this particular input. Errors identify a function and pc.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() ==> valid_program(fs@, ops@),
))]
pub fn check_program(fs: &[Function], ops: &[(&str, usize, usize)]) -> Result<(), (usize, usize)> {
    if fs.is_empty() || fs[fs.len() - 1].args != 0 { return Err((0, 0)); }
    let mut id = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant id <= fs.len(), fs.len() > 0, fs@.last().args == 0,
            forall |i: int| 0 <= i < id ==> #[trigger] valid_function(fs@, ops@, i),
        decreases fs.len() - id,
    ))]
    while id < fs.len() {
        if let Err(pc) = check_function(fs, ops, id) { return Err((id, pc)); }
        id += 1;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn decoded(kind: Kind) -> ReplayControl {
    match kind {
        Kind::If(target) => ReplayControl::If(target),
        Kind::Else(target) => ReplayControl::Move(PcMove::Forward(target)),
        Kind::Break(target) => ReplayControl::Move(PcMove::Forward(target)),
        Kind::End(Some(head)) => ReplayControl::Move(PcMove::Backward(head)),
        Kind::Loop => ReplayControl::Loop,
        Kind::Return | Kind::Finish => ReplayControl::Return,
        _ => ReplayControl::Move(PcMove::Next),
    }
}
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == decoded(kind),
))]
pub fn action(kind: Kind) -> ReplayControl {
    match kind {
        Kind::If(target) => ReplayControl::If(target),
        Kind::Else(target) | Kind::Break(target) => ReplayControl::Move(PcMove::Forward(target)),
        Kind::End(Some(head)) => ReplayControl::Move(PcMove::Backward(head)),
        Kind::Loop => ReplayControl::Loop,
        Kind::Return | Kind::Finish => ReplayControl::Return,
        _ => ReplayControl::Move(PcMove::Next),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn chosen(kind: Kind, truth: bool) -> PcMove {
    match decoded(kind) {
        ReplayControl::If(target) => PcMove::IfFalse { target, truth },
        c => crate::control::direct_control_move(c),
    }
}

/// The checked program, not a successful dynamic arrival test, supplies
/// both possible successors and the required local stack depth.
pub proof fn next_depth(
    fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int, pc: usize, truth: bool,
    take: usize, give: usize,
)
    requires
        valid_program(fs, ops), 0 <= id < fs.len(), pc < fs[id].code@.len(),
        fs[id].code@.len() <= usize::MAX,
        decoded(fs[id].code@[pc as int].kind) != ReplayControl::Return,
        effect(fs[id].code@[pc as int].kind, id, fs[id].slots, fs, ops) == Some((take, give)),
    ensures ({
        let code = fs[id].code@;
        let ins = code[pc as int];
        let edge = chosen(ins.kind, truth);
        let dst = selected_pc(pc, edge);
        &&& depth_rule(ins, take, give)
        &&& valid_pc_move(pc, code.len() as usize, edge)
        &&& destination(code, dst, ins.depth - take + give)
        &&& dst <= pc ==> code[dst].kind == Kind::Loop && ins.kind == Kind::End(Some(dst as usize))
    }),
{
    assert(valid_function(fs, ops, id));
    assert(valid_row(fs, ops, id, pc as int));
    let code = fs[id].code@;
    let ins = code[pc as int];
    assert(successors(code, pc as int, ins.depth - take + give));
    match ins.kind {
        Kind::If(_) => {},
        Kind::Else(_) | Kind::Break(_) => {},
        Kind::End(Some(_)) => {},
        _ => {},
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// One normal step in a function. A completed call is summarized by the
/// declared argument count and one returned word. No arrival depth check
/// or target bound is assumed in the trace.
pub struct Point {
    pub pc: usize,
    pub height: nat,
    pub truth: bool,
}

pub open spec fn transition(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    a: Point, b: Point) -> bool
    recommends 0 <= id < fs.len(),
{
    let code = fs[id].code@;
    &&& a.pc < code.len()
    &&& {
        let kind = code[a.pc as int].kind;
        let edge = chosen(kind, a.truth);
        &&& decoded(kind) != ReplayControl::Return
        &&& b.pc == selected_pc(a.pc, edge)
        &&& match effect(kind, id, fs[id].slots, fs, ops) {
            Some((take, give)) => b.height == a.height - take + give,
            None => false,
        }
    }
}

pub open spec fn arrived(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    p: Point) -> bool
    recommends 0 <= id < fs.len(),
{
    let f = fs[id];
    &&& destination(f.code@, p.pc as int, p.height as int)
    &&& p.height <= VALUE_LIMIT
    &&& {
        let kind = f.code@[p.pc as int].kind;
        &&& (decoded(kind) == ReplayControl::Return ==> p.height == 1)
        &&& match effect(kind, id, f.slots, fs, ops) {
            Some((take, give)) => take <= p.height && p.height - take + give <= VALUE_LIMIT,
            None => false,
        }
    }
}

pub proof fn path_depth(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    path: Seq<Point>, last: nat)
    requires valid_program(fs, ops), 0 <= id < fs.len(), fs[id].code@.len() <= usize::MAX,
        last < path.len(), path[0].pc == 0, path[0].height == 0,
        forall |j: int| 0 <= j < last ==> #[trigger] transition(fs, ops, id, path[j], path[j+1]),
    ensures arrived(fs, ops, id, path[last as int]),
    decreases last,
{
    assert(valid_function(fs, ops, id));
    let f = fs[id];
    let p = path[last as int];
    if last > 0 {
        let j = (last - 1) as nat;
        let prev = path[j as int];
        assert forall |i: int| 0 <= i < j implies
            #[trigger] transition(fs, ops, id, path[i], path[i+1]) by {
            assert(transition(fs, ops, id, path[i], path[i+1]));
        }
        path_depth(fs, ops, id, path, j);
        assert(transition(fs, ops, id, path[j as int], path[j as int + 1]));
        assert(transition(fs, ops, id, prev, p));
        let row = f.code@[prev.pc as int];
        let pair = effect(row.kind, id, f.slots, fs, ops).unwrap();
        next_depth(fs, ops, id, prev.pc, prev.truth, pair.0, pair.1);
    }
    assert(destination(f.code@, p.pc as int, p.height as int));
    assert(valid_row(fs, ops, id, p.pc as int));
    let ins = f.code@[p.pc as int];
    match ins.kind {
        Kind::Return | Kind::Finish => {},
        _ => {},
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Compose the parent call site, the actual argument transfer and a
/// complete callee path. The callee leaves its result in place.
pub proof fn resume_depth(
    fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int, caller: Point,
    callee: usize, path: Seq<Point>, last: nat, base: nat, child_base: nat,
)
    requires
        valid_program(fs, ops), 0 <= id < fs.len(), fs[id].code@.len() <= usize::MAX,
        arrived(fs, ops, id, caller),
        fs[id].code@[caller.pc as int].kind == Kind::Call(callee),
        callee < fs.len(), fs[callee as int].code@.len() <= usize::MAX,
        child_base + fs[callee as int].args == base + caller.height,
        last < path.len(), path[0].pc == 0, path[0].height == 0,
        forall |j: int| 0 <= j < last ==> #[trigger] transition(fs, ops, callee as int, path[j], path[j+1]),
        path[last as int].pc < fs[callee as int].code@.len(),
        decoded(fs[callee as int].code@[path[last as int].pc as int].kind) == ReplayControl::Return,
    ensures ({
        let height = child_base + path[last as int].height;
        &&& callee < id
        &&& child_base >= base
        &&& path[last as int].height == 1
        &&& destination(fs[id].code@, caller.pc + 1, height - base)
        &&& transition(fs, ops, id, caller,
            Point { pc: (caller.pc + 1) as usize, height: (height - base) as nat, truth: false })
    }),
{
    path_depth(fs, ops, callee as int, path, last);
    let args = fs[callee as int].args;
    assert(effect(Kind::Call(callee), id, fs[id].slots, fs, ops) == Some((args, 1)));
    next_depth(fs, ops, id, caller.pc, caller.truth, args, 1);
}
}
