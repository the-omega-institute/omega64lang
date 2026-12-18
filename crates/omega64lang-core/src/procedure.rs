//! Control-flow checks on the actual decoded procedure, before replay.
use crate::control::{
    advance_replay_pc, replay_control_step, Local, PcMove, ReplayControl, ReplayFrame,
    ReplayProgress, ReplayWord,
};
#[cfg(verus_keep_ghost)]
use crate::control::{
    replay_control_outcome, replay_control_stack, replay_control_ticks, selected_pc, valid_pc_move,
};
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
    destination_arrived(fs, ops, id, p);
}

proof fn destination_arrived(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int, p: Point)
    requires valid_program(fs, ops), 0 <= id < fs.len(),
        destination(fs[id].code@, p.pc as int, p.height as int),
    ensures arrived(fs, ops, id, p),
{
    let f = fs[id];
    assert(valid_function(fs, ops, id));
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

#[cfg(verus_keep_ghost)]
verus! {
/// The stack here already includes effects of a local, primitive or finished
/// call. Only the control part of an instruction can change it further.
pub open spec fn dispatched<E>(
    stack: Seq<ReplayWord>, frame: ReplayFrame, len: usize, fuel: usize, kind: Kind,
    after: Seq<ReplayWord>, next: ReplayFrame, left: usize, out: Result<ReplayProgress<ReplayWord>, E>,
) -> bool {
    let control = decoded(kind);
    let raw = replay_control_outcome(stack, frame, len, fuel, control);
    let edge = chosen(kind, stack.len() > 0 && stack.last().value != 0);
    &&& next.base == frame.base && next.depth == frame.depth
    &&& left == fuel - replay_control_ticks(fuel, control)
    &&& ext_equal(after, replay_control_stack(stack, raw))
    &&& next.pc as int == if out == Ok(ReplayProgress::Moved) {
        selected_pc(frame.pc, edge)
    } else { frame.pc as int }
    &&& match raw {
        ReplayProgress::Condition { .. } => out.is_err() || out == Ok(
            if valid_pc_move(frame.pc, len, edge) { ReplayProgress::Moved }
            else { ReplayProgress::InvalidTarget }),
        _ => out == Ok(raw),
    }
}
}

/// K5 records the actual popped word before the branch commits. Its only
/// influence on the PC is that an error prevents any move.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |w: ReplayWord| #[trigger] record.requires((w,)),
    ensures
        dispatched(old(stack)@, *old(frame), len, *old(fuel), kind,
            final(stack)@, *final(frame), *final(fuel), out),
        match replay_control_outcome(old(stack)@, *old(frame), len, *old(fuel), decoded(kind)) {
            ReplayProgress::Condition { word, .. } =>
                record.ensures((word,), match out { Err(e) => Err(e), _ => Ok(()) }),
            _ => true,
        },
))]
pub fn dispatch<E, F: FnOnce(ReplayWord) -> Result<(), E>>(
    stack: &mut Vec<ReplayWord>, frame: &mut ReplayFrame, len: usize, fuel: &mut usize,
    kind: Kind, record: F,
) -> Result<ReplayProgress<ReplayWord>, E> {
    let step = replay_control_step(stack, frame, len, fuel, action(kind));
    if let ReplayProgress::Condition { target, word } = step {
        record(word)?;
        let edge = PcMove::IfFalse { target, truth: word.value != 0 };
        if advance_replay_pc(frame, len, edge) {
            Ok(ReplayProgress::Moved)
        } else {
            Ok(ReplayProgress::InvalidTarget)
        }
    } else {
        Ok(step)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
/// States at instruction boundaries, including the suspended caller prefix.
pub struct ReplayState {
    pub frame: ReplayFrame,
    pub stack: Seq<ReplayWord>,
    pub fuel: usize,
}

pub open spec fn point(s: ReplayState) -> Point {
    Point {
        pc: s.frame.pc,
        height: (s.stack.len() - s.frame.base) as nat,
        truth: s.stack.len() > s.frame.base && s.stack.last().value != 0,
    }
}

/// The interpreter runs data operations and complete calls before dispatch.
/// For control instructions there is no intervening host step.
pub open spec fn prepared(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    a: ReplayState, ready: ReplayState) -> bool
    recommends 0 <= id < fs.len(), a.frame.pc < fs[id].code@.len(),
{
    let row = fs[id].code@[a.frame.pc as int];
    match row.kind {
        Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) | Kind::Call(_) => {
            &&& ready.frame == a.frame
            &&& ready.fuel <= a.fuel
            &&& match effect(row.kind, id, fs[id].slots, fs, ops) {
                Some((take, give)) => ready.stack.len() == a.stack.len() - take + give,
                None => false,
            }
        },
        _ => ready == a,
    }
}

pub open spec fn step_result<E>(fs: Seq<Function>, id: int, ready: ReplayState,
    b: ReplayState, out: Result<ReplayProgress<ReplayWord>, E>) -> bool
    recommends 0 <= id < fs.len(), ready.frame.pc < fs[id].code@.len(),
{
    let code = fs[id].code@;
    dispatched(ready.stack, ready.frame, code.len() as usize, ready.fuel,
        code[ready.frame.pc as int].kind, b.stack, b.frame, b.fuel, out)
}

/// A checked instruction either commits its exact successor, returns one
/// word, runs out of fuel, or propagates a condition recording error.
pub proof fn dispatch_step<E>(
    fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int, a: ReplayState, ready: ReplayState,
    b: ReplayState, out: Result<ReplayProgress<ReplayWord>, E>,
)
    requires valid_program(fs, ops), 0 <= id < fs.len(), fs[id].code@.len() <= usize::MAX,
        a.frame.base <= a.stack.len(), arrived(fs, ops, id, point(a)),
        prepared(fs, ops, id, a, ready), step_result(fs, id, ready, b, out),
    ensures ({
        let code = fs[id].code@;
        let kind = code[a.frame.pc as int].kind;
        let charged = matches!(kind, Kind::Loop | Kind::If(_));
        &&& b.frame.base == a.frame.base && b.frame.depth == a.frame.depth
        &&& b.frame.base <= b.stack.len()
        &&& b.fuel <= a.fuel
        &&& (out == Ok(ReplayProgress::Fuel) <==> charged && a.fuel == 0)
        &&& (out == Ok(ReplayProgress::Returned) <==> decoded(kind) == ReplayControl::Return)
        &&& match out {
            Ok(ReplayProgress::Moved) => {
                &&& transition(fs, ops, id, point(a), point(b))
                &&& arrived(fs, ops, id, point(b))
                &&& charged ==> b.fuel + 1 == a.fuel
                &&& b.frame.pc <= a.frame.pc ==> code[b.frame.pc as int].kind == Kind::Loop
            },
            Ok(ReplayProgress::Returned) => b == a && b.frame.base + 1 == b.stack.len(),
            Ok(ReplayProgress::Fuel) => b == a,
            Err(_) => kind is If && b.frame == a.frame && b.fuel + 1 == a.fuel
                && b.stack == a.stack.drop_last(),
            _ => false,
        }
    }),
{
    let code = fs[id].code@;
    let row = code[a.frame.pc as int];
    let pair = effect(row.kind, id, fs[id].slots, fs, ops).unwrap();
    let raw = replay_control_outcome(ready.stack, ready.frame, code.len() as usize,
        ready.fuel, decoded(row.kind));
    if decoded(row.kind) == ReplayControl::Return {
        assert(out == Ok(ReplayProgress::Returned));
        assert(b == a);
        return;
    }
    next_depth(fs, ops, id, a.frame.pc, point(a).truth, pair.0, pair.1);
    match row.kind {
        Kind::If(_) => {
            assert(ready == a && a.frame.base < a.stack.len());
            if a.fuel > 0 {
                assert(raw is Condition);
                assert(out.is_err() || out == Ok(ReplayProgress::Moved));
            }
        },
        Kind::Loop => {},
        _ => {},
    }
    if out == Ok(ReplayProgress::Moved) {
        assert(b.stack.len() == a.stack.len() - pair.0 + pair.1);
        assert(transition(fs, ops, id, point(a), point(b)));
        destination_arrived(fs, ops, id, point(b));
    } else if !out.is_err() {
        assert(out == Ok(ReplayProgress::Fuel));
        assert(b == a);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// A back edge is free but lands at a loop header. Give headers offset
/// zero because leaving one always consumes fuel.
pub open spec fn remaining(code: Seq<Instruction>, state: ReplayState) -> nat
    recommends state.frame.pc < code.len(),
{
    let pc = state.frame.pc as int;
    let offset = if code[pc].kind == Kind::Loop { 0nat } else { (code.len() - pc) as nat };
    state.fuel as nat * (code.len() + 1) + offset
}

proof fn decrease(n: nat, fuel: nat, left: nat, u: nat, v: nat)
    requires u <= n, v <= n, left <= fuel, left == fuel ==> v < u,
    ensures left * (n + 1) + v < fuel * (n + 1) + u,
{
    if left < fuel {
        assert((left + 1) * (n + 1) <= fuel * (n + 1)) by(nonlinear_arith)
            requires left + 1 <= fuel;
        assert((left + 1) * (n + 1) == left * (n + 1) + n + 1) by(nonlinear_arith);
    }
}

/// A prefix contains the actual before-dispatch stacks and residual fuel.
/// A completed nested call counts once in its caller. Neither the PC edge
/// nor any bound on the length of this prefix is a premise.
pub open spec fn committed<E>(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    a: ReplayState, ready: ReplayState, b: ReplayState) -> bool
    recommends 0 <= id < fs.len(),
{
    &&& a.frame.pc < fs[id].code@.len()
    &&& prepared(fs, ops, id, a, ready)
    &&& step_result(fs, id, ready, b, Ok::<ReplayProgress<ReplayWord>, E>(ReplayProgress::Moved))
}

pub proof fn bounded_prefix<E>(
    fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    states: Seq<ReplayState>, ready: Seq<ReplayState>, last: nat,
)
    requires valid_program(fs, ops), 0 <= id < fs.len(), fs[id].code@.len() <= usize::MAX,
        last < states.len(), last <= ready.len(),
        states[0].frame.pc == 0, states[0].frame.base == states[0].stack.len(),
        forall |j: int| 0 <= j < last ==> #[trigger]
            committed::<E>(fs, ops, id, states[j], ready[j], states[j+1]),
    ensures ({
        let code = fs[id].code@;
        let b = states[last as int];
        &&& arrived(fs, ops, id, point(b))
        &&& b.frame.base == states[0].frame.base && b.frame.base <= b.stack.len()
        &&& b.stack.len() <= states[0].stack.len() + 128
        &&& b.frame.depth == states[0].frame.depth
        &&& last + remaining(code, b) <= remaining(code, states[0])
        &&& last <= states[0].fuel * (code.len() + 1) + code.len()
    }),
    decreases last,
{
    let code = fs[id].code@;
    let b = states[last as int];
    assert(valid_function(fs, ops, id));
    if last == 0 {
        destination_arrived(fs, ops, id, point(b));
    } else {
        let j = (last - 1) as nat;
        let i = j as int;
        let a = states[i];
        assert forall |k: int| 0 <= k < j implies #[trigger]
            committed::<E>(fs, ops, id, states[k], ready[k], states[k+1]) by {
            assert(committed::<E>(fs, ops, id, states[k], ready[k], states[k+1]));
        }
        bounded_prefix::<E>(fs, ops, id, states, ready, j);
        assert(committed::<E>(fs, ops, id, states[i], ready[i], states[i+1]));
        dispatch_step::<E>(fs, ops, id, a, ready[i], b, Ok(ReplayProgress::Moved));
        let x = a.frame.pc as int;
        let y = b.frame.pc as int;
        let u = if code[x].kind == Kind::Loop { 0nat } else { (code.len() - x) as nat };
        let v = if code[y].kind == Kind::Loop { 0nat } else { (code.len() - y) as nat };
        if b.fuel == a.fuel {
            assert(code[x].kind != Kind::Loop);
            assert(y > x || code[y].kind == Kind::Loop);
            assert(v < u);
        }
        decrease(code.len(), a.fuel as nat, b.fuel as nat, u, v);
        assert(remaining(code, b) < remaining(code, a));
    }
}
}
