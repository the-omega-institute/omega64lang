//! Control-flow checks on the actual decoded procedure, before replay.
use crate::control::{
    advance_replay_pc, commit_output, has_first_handle_guard, literal, replay_control_step,
    replay_local, take_operands, Fault, Local, LocalFault, PcMove, ReplayControl, ReplayFrame,
    ReplayProgress, ReplayWord,
};
#[cfg(verus_keep_ghost)]
use crate::control::{
    frame_prefix, operand_ticks, paid_pops, replay_control_outcome, replay_control_stack, replay_control_ticks,
    selected_pc, valid_pc_move,
};
use crate::buffer_rules::{HeapFault, ReplayHeap};
use crate::scalar_closure::{RawEvent, ReplaySegment, Seal, SealFault};
use crate::scalar_closure::expansion::{Expansion, Written};
#[cfg(verus_keep_ghost)]
use crate::scalar_closure::expansion::{self, Receipt};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const VALUE_LIMIT: usize = 128;

pub use crate::audit_rules::PRIMITIVES;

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

#[derive(Debug)]
pub enum FetchFault {
    Index,
    Frame,
    Depth { pos: usize, expected: usize, actual: usize },
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn fetched(code: Seq<Instruction>, frame: ReplayFrame, words: int,
    result: Result<(Instruction, usize), FetchFault>) -> bool {
    if frame.pc >= code.len() { result == Err(FetchFault::Index) }
    else if words < frame.base { result == Err(FetchFault::Frame) }
    else {
        let i = code[frame.pc as int];
        let height = words - frame.base;
        if height == i.depth { result == Ok((i, i.depth)) }
        else { result == Err(FetchFault::Depth {
            pos: i.pos, expected: i.depth, actual: height as usize,
        }) }
    }
}
}

/// Read only the active frame's suffix. A bad depth is a counted attempt,
/// whereas a missing PC or frame is rejected before an instruction is reached.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures fetched(code@, frame, words as int, out),
))]
pub fn fetch_instruction(code: &[Instruction], frame: ReplayFrame, words: usize)
    -> Result<(Instruction, usize), FetchFault>
{
    if frame.pc >= code.len() { return Err(FetchFault::Index); }
    let ins = code[frame.pc];
    let Some(local) = crate::charge(words, frame.base) else { return Err(FetchFault::Frame); };
    if !crate::audit_rules::stack_matches(local, ins.depth) {
        return Err(FetchFault::Depth { pos: ins.pos, expected: ins.depth, actual: local });
    }
    Ok((ins, local))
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
pub(crate) fn stack_effect(kind: Kind, id: usize, slots: usize, fs: &[Function],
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
        out.is_ok() ==> fs@[id as int].code@.len() <= usize::MAX,
        out.is_err() ==> out.unwrap_err() <= fs@[id as int].code@.len(),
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
        out.is_ok() ==> forall |i: int| 0 <= i < fs.len() ==>
            #[trigger] fs@[i].code@.len() <= usize::MAX,
        out.is_err() ==> ({
            let (id, pc) = out.unwrap_err();
            if fs.len() == 0 { id == 0 && pc == 0 }
            else { id < fs.len() && pc <= fs@[id as int].code@.len() }
        }),
))]
pub fn check_program(fs: &[Function], ops: &[(&str, usize, usize)]) -> Result<(), (usize, usize)> {
    if fs.is_empty() || fs[fs.len() - 1].args != 0 { return Err((0, 0)); }
    let mut id = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant id <= fs.len(), fs.len() > 0, fs@.last().args == 0,
            forall |i: int| 0 <= i < id ==> #[trigger] valid_function(fs@, ops@, i),
            forall |i: int| 0 <= i < id ==> #[trigger] fs@[i].code@.len() <= usize::MAX,
        decreases fs.len() - id,
    ))]
    while id < fs.len() {
        if let Err(pc) = check_function(fs, ops, id) { return Err((id, pc)); }
        id += 1;
    }
    Ok(())
}

/// Owned inputs to the first dispatch. Nothing from an earlier run is reused.
pub struct ReplayStart {
    pub id: usize,
    pub frame: ReplayFrame,
    pub slots: [ReplayWord; 64],
    pub stack: Vec<ReplayWord>,
    pub heap: ReplayHeap,
    pub segment: ReplaySegment,
    pub files: ReplayOutputs,
    pub fuel: usize,
}

#[derive(Debug)]
pub enum StartFault {
    Control(usize, usize),
    Heap(HeapFault),
    Fuel,
}

#[cfg(verus_keep_ghost)]
verus! {
impl ReplayStart {
    pub open spec fn initial(&self, fs: Seq<Function>, bytes: Seq<u8>, budget: usize) -> bool {
        &&& valid_program(fs, PRIMITIVES@)
        &&& forall |i: int| 0 <= i < fs.len() ==> #[trigger] fs[i].code@.len() <= usize::MAX
        &&& self.id + 1 == fs.len()
        &&& self.frame == (ReplayFrame { pc: 0, base: 0, depth: 1 })
        &&& self.stack@.len() == 0
        &&& forall |i: int| 0 <= i < 64 ==>
            #[trigger] self.slots@[i] == (ReplayWord { value: 0, origin: None })
        &&& self.fuel + 3 == budget
        &&& self.files.view() == (ReplayFiles { rust: None, nodes: None })
        &&& self.segment.shaped() && self.segment.number() == 0 && self.segment.nodes().len() == 0
        &&& self.heap.valid() && self.heap.words().len() == 4
        &&& self.heap.words()[1]@ == Seq::new(bytes.len(), |i: int| bytes[i] as u64)
        &&& self.heap.words()[2]@.len() == 0 && self.heap.words()[3]@.len() == 0
        &&& self.heap.active() == bytes.len() && self.heap.high() == bytes.len()
        &&& self.heap.used() == bytes.len()
    }
}
}

/// Validate the graph before allocating or charging the root frame.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match out {
        Ok(root) => root.initial(fs@, bytes@, budget),
        Err(StartFault::Control(id, pc)) => if fs.len() == 0 { id == 0 && pc == 0 }
            else { id < fs.len() && pc <= fs@[id as int].code@.len() },
        Err(StartFault::Heap(e)) => valid_program(fs@, PRIMITIVES@) && e == HeapFault::Cells
            && bytes.len() > crate::buffer_rules::MEMORY_BYTES / crate::buffer_rules::WORD_BYTES,
        Err(StartFault::Fuel) => valid_program(fs@, PRIMITIVES@) && budget < 3
            && bytes.len() <= crate::buffer_rules::MEMORY_BYTES / crate::buffer_rules::WORD_BYTES,
    },
))]
pub fn begin_replay(fs: &[Function], bytes: &[u8], budget: usize) -> Result<ReplayStart, StartFault> {
    if let Err((id, pc)) = check_program(fs, &PRIMITIVES) {
        return Err(StartFault::Control(id, pc));
    }
    #[cfg(verus_keep_ghost)]
    proof! { crate::buffer_rules::replay_limits(); }
    let mut heap = crate::buffer_rules::empty_replay_heap();
    if let Err(e) = heap.allocate(bytes) { return Err(StartFault::Heap(e)); }
    if let Err(e) = heap.allocate(&[]) { return Err(StartFault::Heap(e)); }
    if let Err(e) = heap.allocate(&[]) { return Err(StartFault::Heap(e)); }
    let mut fuel = budget;
    if !crate::control::debit_replay_ticks(&mut fuel, 3) { return Err(StartFault::Fuel); }
    Ok(ReplayStart {
        id: fs.len() - 1,
        frame: ReplayFrame { pc: 0, depth: 1, base: 0 },
        slots: [literal(0); 64],
        stack: Vec::new(),
        heap,
        segment: crate::scalar_closure::empty_segment(),
        files: ReplayOutputs { rust: None, nodes: None },
        fuel,
    })
}

#[derive(Debug)]
pub enum FinishFault {
    Stack,
    Nonzero(u64),
    Seal(SealFault),
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn completed(stack: Seq<ReplayWord>, s: &ReplaySegment, t: &ReplaySegment,
    out: Result<Option<Seal>, FinishFault>) -> bool {
    if stack.len() != 1 {
        *t == *s && out == Err(FinishFault::Stack)
    } else if stack[0].value != 0 {
        *t == *s && out == Err(FinishFault::Nonzero(stack[0].value))
    } else if s.nodes().len() == 0 {
        *t == *s && out == Ok(None)
    } else {
        match out {
            Ok(Some(receipt)) => s.sealed(t, Ok(receipt)),
            Err(FinishFault::Seal(e)) => s.sealed(t, Err(e)),
            _ => false,
        }
    }
}
}

/// Preserve the main return diagnostic before attempting the last seal.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(segment).shaped(),
    ensures final(segment).shaped(), completed(stack@, old(segment), final(segment), out),
))]
pub fn finish_replay(stack: &[ReplayWord], segment: &mut ReplaySegment)
    -> Result<Option<Seal>, FinishFault>
{
    let Some(word) = crate::control::return_word(stack, 0) else {
        return Err(FinishFault::Stack);
    };
    if word.value != 0 { return Err(FinishFault::Nonzero(word.value)); }
    if segment.rows() == 0 { return Ok(None); }
    match segment.seal() {
        Ok(s) => Ok(Some(s)),
        Err(e) => Err(FinishFault::Seal(e)),
    }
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

/// Export the numeric limit to proofs outside this module, where
/// the executable constant in arrived is opaque.
pub proof fn arrived_height(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int, p: Point)
    requires 0 <= id < fs.len(), arrived(fs,ops,id,p),
    ensures p.height <= 128,
{}

/// Share the executable height limit with the proof of a moved answer.
pub(crate) proof fn value_limit()
    ensures VALUE_LIMIT == 128,
{}

pub proof fn destination_arrived(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int, p: Point)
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

/// Only a completed condition produces an event. Its rows remain committed
/// even if the subsequent target check rejects the jump.
pub type DispatchStatus = (
    Result<ReplayProgress<ReplayWord>, SealFault>, Option<(Option<Seal>, Written)>,
);

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn recorded_dispatch(
    stack: Seq<ReplayWord>, frame: ReplayFrame, len: usize, fuel: usize, kind: Kind,
    after: Seq<ReplayWord>, next: ReplayFrame, left: usize,
    s: &ReplaySegment, t: &ReplaySegment, out: DispatchStatus,
) -> bool {
    &&& dispatched(stack, frame, len, fuel, kind, after, next, left, out.0)
    &&& match replay_control_outcome(stack, frame, len, fuel, decoded(kind)) {
        ReplayProgress::Condition { word, .. } => {
            let e = Expansion::Condition(word);
            match out.0 {
                Err(f) => out.1.is_none() && expansion::transition(s, t, e, Err(f)),
                Ok(_) => out.1.is_some() && expansion::transition(s, t, e,
                    Ok((out.1.unwrap().0, Some(out.1.unwrap().1)))),
            }
        },
        _ => *s == *t && out.1.is_none(),
    }
}
}

/// Pop and pay first. Seal and write the actual word before moving the PC.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(segment).shaped(),
    ensures final(segment).shaped(),
        recorded_dispatch(old(stack)@, *old(frame), len, *old(fuel), kind,
            final(stack)@, *final(frame), *final(fuel), old(segment), final(segment), out),
))]
pub fn dispatch(
    stack: &mut Vec<ReplayWord>, frame: &mut ReplayFrame, len: usize, fuel: &mut usize,
    kind: Kind, segment: &mut ReplaySegment,
) -> DispatchStatus {
    let step = replay_control_step(stack, frame, len, fuel, action(kind));
    if let ReplayProgress::Condition { target, word } = step {
        let (sealed, written) = match segment.expand(Expansion::Condition(word)) {
            Ok(receipt) => receipt,
            Err(f) => return (Err(f), None),
        };
        let edge = PcMove::IfFalse { target, truth: word.value != 0 };
        let progress = if advance_replay_pc(frame, len, edge) {
            ReplayProgress::Moved
        } else {
            ReplayProgress::InvalidTarget
        };
        (Ok(progress), Some((sealed, written.unwrap())))
    } else {
        (Ok(step), None)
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

/// A committed step preserves the frame bounds and reduces the remaining budget.
pub proof fn committed_progress<E>(
    fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    a: ReplayState, ready: ReplayState, b: ReplayState,
)
    requires valid_program(fs, ops), 0 <= id < fs.len(), fs[id].code@.len() <= usize::MAX,
        a.frame.base <= a.stack.len(), arrived(fs, ops, id, point(a)),
        committed::<E>(fs, ops, id, a, ready, b),
    ensures arrived(fs, ops, id, point(b)),
        b.frame.depth == a.frame.depth, b.frame.base == a.frame.base,
        b.frame.base <= b.stack.len(), b.fuel <= a.fuel,
        remaining(fs[id].code@, b) < remaining(fs[id].code@, a),
{
    let code = fs[id].code@;
    dispatch_step::<E>(fs, ops, id, a, ready, b, Ok(ReplayProgress::Moved));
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
        committed_progress::<E>(fs, ops, id, a, ready[i], b);
    }
}
}

#[derive(Debug, PartialEq, Eq)]
pub enum DataFault<E> {
    Local(LocalFault),
    Frame,
    Unknown,
    Arity,
    Numeric,
    Take(Fault),
    Index,
    Handle(u64),
    Host(E),
    Output(Fault),
}

#[cfg(verus_keep_ghost)]
verus! {
/// First failure, completed pops, and ticks spent before reaching the host.
/// An invalid right handle ends the instruction after its first pop, even
/// if taking the missing left operand would have exhausted the budget.
pub open spec fn argument_status<E>(op: usize, take: usize, buffers: usize,
    base: usize, stack: Seq<ReplayWord>, fuel: usize) -> (Result<(), DataFault<E>>, nat, int) {
    let guarded = matches!(op, 17 | 20 | 24);
    let local = stack.len() - base;
    let pops = paid_pops(local, take, fuel, true);
    let spent = operand_ticks(local, take, fuel, true);
    let right = stack.last().value;
    if take > 4 || guarded && take != 2 {
        (Err(DataFault::Arity), 0, 0)
    } else if guarded && pops > 0 && right > usize::MAX {
        (Err(DataFault::Index), 1, 2)
    } else if guarded && pops > 0 && !(0 < right < buffers) {
        (Err(DataFault::Handle(right)), 1, 2)
    } else if local >= take && fuel >= 1 + take {
        (Ok(()), pops, spent)
    } else if fuel < 1 + (if local >= take { take as int } else { local + 1 }) {
        (Err(DataFault::Take(Fault::Fuel)), pops, spent)
    } else {
        (Err(DataFault::Take(Fault::Stack)), pops, spent)
    }
}

/// Rejection before a non-local instruction can invoke its callback.
pub open spec fn rejected<E>(kind: Kind, ops: Seq<(&str, usize, usize)>, buffers: usize,
    base: usize, stack: Seq<ReplayWord>, fuel: usize, out: Result<(), DataFault<E>>,
    after: Seq<ReplayWord>, left: usize) -> bool {
    if base > stack.len() {
        out == Err(DataFault::Frame) && after == stack && left == fuel
    } else {
        match kind {
            Kind::Op(i) if i < ops.len() => {
                let status = argument_status(i, ops[i as int].1, buffers, base, stack, fuel);
                &&& out.is_err() && out == status.0
                &&& after == stack.take(stack.len() - status.1)
                &&& left + status.2 == fuel
            },
            _ => out == Err(DataFault::Unknown) && after == stack && left == fuel,
        }
    }
}
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires base <= old(stack)@.len(), take <= 4,
    ensures
        *final(fuel) + operand_ticks(old(stack)@.len() - base, take, *old(fuel), first) == *old(fuel),
        final(stack)@ == old(stack)@.take(old(stack)@.len()
            - paid_pops(old(stack)@.len() - base, take, *old(fuel), first)),
        out == Err(Fault::Fuel) <==> (*old(fuel) as int) < crate::control::dispatch_tick(first)
            + (if old(stack)@.len() - base >= take { take as int } else { old(stack)@.len() - base + 1 }),
        *final(fuel) <= *old(fuel),
        frame_prefix(old(stack)@, final(stack)@, base as nat),
        first && *old(fuel) == 0 ==> out == Err(Fault::Fuel) && final(stack)@ == old(stack)@,
        base + take <= old(stack)@.len() && *old(fuel) >= take + (if first { 1int } else { 0int })
            ==> out.is_ok(),
        out.is_ok() ==> base + take <= old(stack)@.len()
            && final(stack)@ == old(stack)@.take(old(stack)@.len() - take)
            && *final(fuel) + take + (if first { 1int } else { 0int }) == *old(fuel)
            && forall |i: int| 0 <= i < take ==> #[trigger] final(args)@[i]
                == old(stack)@[old(stack)@.len() - take + i],
))]
fn take_group(stack: &mut Vec<ReplayWord>, args: &mut [ReplayWord; 4], base: usize,
    take: usize, fuel: &mut usize, first: bool) -> Result<(), Fault> {
    let (spent, result) = take_operands(stack, args, base, take, *fuel, first);
    *fuel -= spent;
    result
}

/// cat, same and save check the right handle before touching the left
/// operand. Both paths deliver the original words in source order.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires base <= old(stack)@.len(),
    ensures
        *final(fuel) <= *old(fuel),
        frame_prefix(old(stack)@, final(stack)@, base as nat),
        ({
            let status = argument_status::<E>(op, take, buffers, base, old(stack)@, *old(fuel));
            &&& out == status.0
            &&& final(stack)@ == old(stack)@.take(old(stack)@.len() - status.1)
            &&& *final(fuel) + status.2 == *old(fuel)
        }),
        *old(fuel) == 0 && take <= 4 && (!matches!(op, 17 | 20 | 24) || take == 2)
            ==> out == Err(DataFault::Take(Fault::Fuel)) && final(stack)@ == old(stack)@,
        take <= 4 && base + take <= old(stack)@.len() && *old(fuel) >= take + 1
            && (!matches!(op, 17 | 20 | 24) || take == 2 && 0 < old(stack)@.last().value < buffers)
            ==> out.is_ok(),
        out.is_ok() ==> take <= 4 && *final(fuel) + take + 1 == *old(fuel)
            && base + take <= old(stack)@.len()
            && final(stack)@ == old(stack)@.take(old(stack)@.len() - take)
            && (forall |i: int| 0 <= i < take ==> #[trigger] final(args)@[i]
                == old(stack)@[old(stack)@.len() - take + i])
            && (matches!(op, 17 | 20 | 24) ==> take == 2 && 0 < final(args)@[1].value < buffers),
))]
fn arguments<E>(op: usize, take: usize, buffers: usize, stack: &mut Vec<ReplayWord>,
    args: &mut [ReplayWord; 4], base: usize, fuel: &mut usize) -> Result<(), DataFault<E>> {
    if take > 4 { return Err(DataFault::Arity); }
    if has_first_handle_guard(op) {
        if take != 2 { return Err(DataFault::Arity); }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = stack@; }
        if let Err(e) = take_group(stack, args, base, 1, fuel, true) {
            return Err(DataFault::Take(e));
        }
        let right = args[0];
        if right.value > usize::MAX as u64 { return Err(DataFault::Index); }
        if !crate::audit_rules::valid_handle(right.value as usize, buffers) {
            return Err(DataFault::Handle(right.value));
        }
        if let Err(e) = take_group(stack, args, base, 1, fuel, false) {
            return Err(DataFault::Take(e));
        }
        args[1] = right;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(stack@, before.take(before.len() - 2)));
            assert(args@[0] == before[before.len() - 2]);
            assert(args@[1] == before[before.len() - 1]);
        }
        Ok(())
    } else {
        match take_group(stack, args, base, take, fuel, true) {
            Err(e) => Err(DataFault::Take(e)),
            Ok(()) => Ok(()),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
/// Number of stack words consumed, words produced and total ticks on
/// success. A text literal allocates before paying only its output tick.
pub open spec fn data_cost(kind: Kind, ops: Seq<(&str, usize, usize)>) -> Option<(nat, nat, nat)> {
    match kind {
        Kind::Local(Local::Set(_)) => Some((1, 0, 1)),
        Kind::Local(_) | Kind::Text { .. } => Some((0, 1, 1)),
        Kind::Op(i) => if i < ops.len() {
            let take = ops[i as int].1 as nat;
            let give = ops[i as int].2 as nat;
            Some((take, give, 1 + take + give))
        } else { None },
        _ => None,
    }
}

pub open spec fn data_effect(kind: Kind, ops: Seq<(&str, usize, usize)>, base: usize,
    stack: Seq<ReplayWord>, fuel: usize, after: Seq<ReplayWord>, left: usize) -> bool {
    match data_cost(kind, ops) {
        Some((take, give, ticks)) => base + take <= stack.len()
            && after.len() == stack.len() - take + give && fuel == left + ticks,
        None => false,
    }
}

/// Stack shape after a successful primitive, retaining the entire unconsumed prefix.
pub open spec fn result_stack(kind: Kind, stack: Seq<ReplayWord>, after: Seq<ReplayWord>) -> bool {
    match kind {
        Kind::Op(i) => {
            let n = stack.len() - PRIMITIVES@[i as int].1;
            after == if PRIMITIVES@[i as int].2 == 1 { stack.take(n).push(after.last()) }
                else { stack.take(n) }
        },
        _ => true,
    }
}

proof fn result_stack_from_output(kind: Kind, stack: Seq<ReplayWord>, after: Seq<ReplayWord>,
    output: Option<ReplayWord>)
    requires {
        let cost = data_cost(kind, PRIMITIVES@);
        let (take, give, _) = cost.unwrap();
        let prefix = stack.take(stack.len() - take);
        &&& cost.is_some()
        &&& give == if output.is_some() { 1nat } else { 0nat }
        &&& after == match output { Some(word) => prefix.push(word), None => prefix }
    },
    ensures result_stack(kind, stack, after),
{
    if let Some(word) = output {
        let prefix = stack.take(stack.len() - data_cost(kind, PRIMITIVES@).unwrap().0);
        assert(after == prefix.push(word));
        assert(after.last() == word);
    }
}

/// Resource and handle checks before calling the host. No output credit
/// is needed yet, since a host error precedes the write.
pub open spec fn can_invoke(kind: Kind, ops: Seq<(&str, usize, usize)>, buffers: usize,
    base: usize, stack: Seq<ReplayWord>, fuel: usize) -> bool {
    &&& base <= stack.len()
    &&& match kind {
        Kind::Text { .. } => true,
        Kind::Op(i) => i < ops.len() && {
            let take = ops[i as int].1;
            &&& take <= 4 && base + take <= stack.len() && take + 1 <= fuel
            &&& matches!(i, 17 | 20 | 24) ==> take == 2 && 0 < stack.last().value < buffers
        },
        _ => false,
    }
}

pub open spec fn valid_output(kind: Kind, stack: Seq<ReplayWord>, take: nat, give: nat,
    fuel: usize, ticks: nat, value: Option<ReplayWord>) -> bool {
    &&& give == if value.is_some() { 1nat } else { 0nat }
    &&& ticks <= fuel
    &&& value.is_some() ==> stack.len() - take < 16384
    &&& match kind {
        Kind::Op(i) if i <= 11 => take == 2 && give == 1 && stack.len() >= 2
            && crate::audit_rules::word_result(i, stack[stack.len()-2].value,
                stack.last().value, value.unwrap().value),
        _ => true,
    }
}

/// The host runs after the last pop, before the output tick. Check its
/// answer before attempting to push, even if no fuel remains.
pub open spec fn output_status<E>(kind: Kind, stack: Seq<ReplayWord>, fuel: usize,
    cost: (nat, nat, nat), result: Result<Option<ReplayWord>, E>) -> Result<(), DataFault<E>> {
    let (take, give, ticks) = cost;
    match result {
        Err(e) => Err(DataFault::Host(e)),
        Ok(value) => {
            let numeric = matches!(kind, Kind::Op(i) if i <= 11);
            if give != (if value.is_some() { 1nat } else { 0nat })
                || numeric && (take != 2 || give != 1) {
                Err(DataFault::Arity)
            } else if match kind {
                Kind::Op(i) if i <= 11 => !crate::audit_rules::word_result(i,
                    stack[stack.len()-2].value, stack.last().value, value.unwrap().value),
                _ => false,
            } {
                Err(DataFault::Numeric)
            } else if value.is_some() && fuel < ticks {
                Err(DataFault::Output(Fault::Fuel))
            } else if value.is_some() && stack.len() - take >= 16384 {
                Err(DataFault::Output(Fault::Stack))
            } else {
                Ok(())
            }
        },
    }
}

#[verifier::prophetic]
pub open spec fn host_outcome<E, F: FnOnce([ReplayWord; 4], usize) -> Result<Option<ReplayWord>, E>>(
    host: F, kind: Kind, stack: Seq<ReplayWord>, fuel: usize, cost: (nat, nat, nat),
    out: Result<(), DataFault<E>>,
) -> bool {
    exists |a: [ReplayWord; 4], r: Result<Option<ReplayWord>, E>| {
        &&& #[trigger] response(host, kind, stack, fuel, cost, a, r, out.is_ok())
        &&& out == output_status(kind, stack, fuel, cost, r)
    }
}

#[verifier::prophetic]
pub open spec fn response<E, F: FnOnce([ReplayWord; 4], usize) -> Result<Option<ReplayWord>, E>>(
    host: F, kind: Kind, stack: Seq<ReplayWord>, fuel: usize, cost: (nat, nat, nat),
    args: [ReplayWord; 4], result: Result<Option<ReplayWord>, E>, ok: bool,
) -> bool {
    let (take, give, ticks) = cost;
    &&& forall |i: int| 0 <= i < take ==> #[trigger] args@[i] == stack[stack.len() - take + i]
    &&& host.ensures((args, take as usize), result)
    &&& ok == match result {
        Ok(value) => valid_output(kind, stack, take, give, fuel, ticks, value),
        Err(_) => false,
    }
}

#[verifier::prophetic]
pub open spec fn answered<E, F: FnOnce([ReplayWord; 4], usize) -> Result<Option<ReplayWord>, E>>(
    host: F, kind: Kind, stack: Seq<ReplayWord>, fuel: usize, cost: (nat, nat, nat), ok: bool,
) -> bool {
    exists |a: [ReplayWord; 4], r: Result<Option<ReplayWord>, E>| #[trigger]
        response(host, kind, stack, fuel, cost, a, r, ok)
}

#[verifier::prophetic]
pub open spec fn delivered<E, F: FnOnce([ReplayWord; 4], usize) -> Result<Option<ReplayWord>, E>>(
    host: F, stack: Seq<ReplayWord>, after: Seq<ReplayWord>, take: nat, give: nat,
    args: [ReplayWord; 4], result: Option<ReplayWord>,
) -> bool {
    &&& take <= 4 && take <= stack.len()
    &&& forall |i: int| 0 <= i < take ==> #[trigger] args@[i] == stack[stack.len() - take + i]
    &&& host.ensures((args, take as usize), Ok(result))
    &&& give == if result.is_some() { 1nat } else { 0nat }
    &&& after == if result.is_some() { stack.take(stack.len() - take).push(result.unwrap()) }
        else { stack.take(stack.len() - take) }
}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BufferFault {
    Heap(HeapFault),
    Text,
    Get,
    Put,
    Cut,
    Index,
    Handle(u64),
}

pub type BufferResult = Result<Option<ReplayWord>, BufferFault>;

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn buffer_kind(kind: Kind) -> bool {
    matches!(kind, Kind::Text { .. } | Kind::Op(12..=21))
}

pub proof fn buffer_arity(kind: Kind)
    requires buffer_kind(kind),
    ensures data_cost(kind, PRIMITIVES@) == Some(match kind {
        Kind::Text { .. } => (0nat, 1nat, 1nat),
        Kind::Op(12) => (0, 1, 2),
        Kind::Op(13) => (1, 1, 3),
        Kind::Op(14 | 20) => (2, 1, 4),
        Kind::Op(15) => (3, 0, 4),
        Kind::Op(19) => (3, 1, 5),
        _ => (2, 0, 3),
    }),
{
    crate::audit_rules::buffer_rows();
}

pub open spec fn returned(x: u64) -> BufferResult {
    Ok(Some(ReplayWord { value: x, origin: None }))
}

pub open spec fn issued(r: Result<usize, HeapFault>) -> BufferResult {
    match r {
        Ok(i) => returned(i as u64),
        Err(e) => Err(BufferFault::Heap(e)),
    }
}

pub open spec fn appended(ok: bool) -> BufferResult {
    if ok { Ok(None) } else { Err(BufferFault::Heap(HeapFault::Cells)) }
}

/// Effect after successful argument collection. For cat and same, argument
/// collection already checked the right handle before taking the left one.
pub open spec fn buffer_effect(kind: Kind, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
    args: Seq<ReplayWord>, r: BufferResult) -> bool {
    match kind {
        Kind::Text { start, end } => if start <= end <= bytes.len() {
            exists |a| #[trigger] issued(a) == r
                && h.allocate_effect(next, bytes.subrange(start as int, end as int), a)
        } else { *next == *h && r == Err(BufferFault::Text) },
        Kind::Op(12) => exists |a| #[trigger] issued(a) == r
            && h.allocate_effect(next, Seq::empty(), a),
        Kind::Op(i) => {
            let x = args[0].value;
            let y = if args.len() > 1 { args[1].value } else { 0u64 };
            let value = if args.len() > 2 { args[2].value } else { 0u64 };
            if x > usize::MAX {
                *next == *h && r == Err(BufferFault::Index)
            } else if !h.handle(x as usize) {
                *next == *h && r == Err(BufferFault::Handle(x))
            } else if matches!(i, 14 | 15 | 18) && y > usize::MAX {
                *next == *h && r == Err(BufferFault::Index)
            } else {
                let cells = h.words()[x as int]@;
                let dst = x as usize;
                match i {
                    13 => *next == *h && r == returned(cells.len() as u64),
                    14 => *next == *h && r == if y < cells.len() { returned(cells[y as int]) }
                        else { Err(BufferFault::Get) },
                    15 => if y < cells.len() {
                        h.edited(next, dst, cells.update(y as int, value)) && h.grew(next, 0) && r == Ok(None)
                    } else { *next == *h && r == Err(BufferFault::Put) },
                    16 => if h.used() < crate::buffer_rules::MEMORY_BYTES / crate::buffer_rules::WORD_BYTES {
                        h.edited(next, dst, cells.push(y)) && h.grew(next, 1) && r == Ok(None)
                    } else { *next == *h && r == Err(BufferFault::Heap(HeapFault::Cells)) },
                    17 => h.cat_effect(next, dst, y as usize, r.is_ok()) && r == appended(r.is_ok()),
                    18 => if y <= cells.len() {
                        &&& h.edited(next, dst, cells.take(y as int))
                        &&& next.used() == h.used() && next.high() == h.high()
                        &&& next.active() + cells.len() == h.active() + y
                        &&& r == Ok(None)
                    } else { *next == *h && r == Err(BufferFault::Cut) },
                    19 => exists |a| #[trigger] issued(a) == r && h.slice_effect(next, dst, y, value, a),
                    20 => *next == *h && r == returned(if cells == h.words()[y as int]@ { 1 } else { 0 }),
                    21 => h.decimal_effect(next, dst, y, r.is_ok()) && r == appended(r.is_ok()),
                    _ => false,
                }
            }
        },
        _ => false,
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == issued(a)))]
fn issue_handle(a: Result<usize, HeapFault>) -> BufferResult {
    match a {
        Ok(i) => Ok(Some(literal(i as u64))),
        Err(e) => Err(BufferFault::Heap(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == appended(ok)))]
fn append_result(ok: bool) -> BufferResult {
    if ok { Ok(None) } else { Err(BufferFault::Heap(HeapFault::Cells)) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (a@ == b@)))]
pub(crate) fn same_cells(a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() { return false; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant a.len() == b.len(), i <= a.len(),
            forall |j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(a@, b@)); }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(h).valid(), buffer_kind(kind), args.len() <= 4,
        args.len() == data_cost(kind, PRIMITIVES@).unwrap().0,
        matches!(kind, Kind::Op(17 | 20)) ==> 0 < args@[1].value < old(h).words().len(),
    ensures final(h).valid(), buffer_effect(kind, bytes@, old(h), final(h), args@, r),
))]
fn buffer_call(kind: Kind, bytes: &[u8], h: &mut ReplayHeap, args: &[ReplayWord]) -> BufferResult {
    #[cfg(verus_keep_ghost)]
    proof! { buffer_arity(kind); }
    let i = match kind {
        Kind::Text { start, end } => {
            if start > end || end > bytes.len() { return Err(BufferFault::Text); }
            return issue_handle(h.allocate(&bytes[start..end]));
        }
        Kind::Op(12) => {
            let empty: &[u8] = &[];
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(empty@, Seq::empty())); }
            return issue_handle(h.allocate(empty));
        }
        Kind::Op(i) => i,
        _ => return Err(BufferFault::Text),
    };
    let x = args[0].value;
    if x > usize::MAX as u64 { return Err(BufferFault::Index); }
    let dst = x as usize;
    if !crate::audit_rules::valid_handle(dst, h.buffers().len()) {
        return Err(BufferFault::Handle(x));
    }
    if i == 13 { return Ok(Some(literal(h.buffers()[dst].len() as u64))); }
    let y = args[1].value;
    if matches!(i, 14 | 15 | 18) && y > usize::MAX as u64 { return Err(BufferFault::Index); }
    match i {
        14 => {
            let pos = y as usize;
            let cells = &h.buffers()[dst];
            if pos >= cells.len() { return Err(BufferFault::Get); }
            Ok(Some(literal(cells[pos])))
        }
        15 => if h.put(dst, y as usize, args[2].value) { Ok(None) } else { Err(BufferFault::Put) },
        16 => append_result(h.push(dst, y)),
        17 => append_result(h.cat(dst, y as usize)),
        18 => if h.cut(dst, y as usize) { Ok(None) } else { Err(BufferFault::Cut) },
        19 => issue_handle(h.slice(dst, y, args[2].value)),
        20 => {
            let same = same_cells(&h.buffers()[dst], &h.buffers()[y as usize]);
            Ok(Some(literal(if same { 1 } else { 0 })))
        }
        _ => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(i == 21); }
            append_result(h.decimal(dst, y))
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
/// The same heap mutation survives either output failure. A full stack
/// spends the output tick, whereas an exhausted budget cannot spend it.
pub open spec fn buffer_completion(kind: Kind, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
    stack: Seq<ReplayWord>, after: Seq<ReplayWord>, fuel: usize, left: usize,
    r: BufferResult, out: Result<(), DataFault<BufferFault>>) -> bool {
    let cost = data_cost(kind, PRIMITIVES@).unwrap();
    let n = stack.len() - cost.0;
    &&& buffer_effect(kind, bytes, h, next, stack.subrange(n, stack.len() as int), r)
    &&& out == output_status(kind, stack, fuel, cost, r)
    &&& left + (cost.2 - cost.1) + (if out.is_ok() { cost.1 as int }
        else if out == Err(DataFault::Output(Fault::Stack)) { 1int } else { 0int }) == fuel
    &&& after == if out.is_ok() && cost.1 == 1 { stack.take(n).push(r.unwrap().unwrap()) }
        else { stack.take(n) }
}

pub open spec fn buffer_transition(kind: Kind, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
    base: usize, stack: Seq<ReplayWord>, after: Seq<ReplayWord>, fuel: usize, left: usize,
    out: Result<(), DataFault<BufferFault>>) -> bool {
    let count = h.words().len() as usize;
    if can_invoke(kind, PRIMITIVES@, count, base, stack, fuel) {
        exists |r| #[trigger] buffer_completion(kind, bytes, h, next, stack, after, fuel, left, r, out)
    } else {
        *next == *h && out.is_err()
            && rejected(kind, PRIMITIVES@, count, base, stack, fuel, out, after, left)
    }
}
}

/// None delegates a non-buffer instruction without touching the machine.
/// Buffer instructions never call the host, including on malformed text.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(h).valid(),
    ensures
        final(h).valid(), *final(fuel) <= *old(fuel),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
        result.is_some() == buffer_kind(kind),
        result.is_none() ==> *final(h) == *old(h) && final(stack)@ == old(stack)@
            && *final(fuel) == *old(fuel),
        result.is_some() ==> buffer_transition(kind, bytes@, old(h), final(h), base,
            old(stack)@, final(stack)@, *old(fuel), *final(fuel), result.unwrap()),
        result == Some(Ok(())) ==> data_effect(kind, PRIMITIVES@, base,
            old(stack)@, *old(fuel), final(stack)@, *final(fuel)),
))]
pub fn buffer_step(kind: Kind, bytes: &[u8], h: &mut ReplayHeap,
    stack: &mut Vec<ReplayWord>, base: usize, fuel: &mut usize,
) -> Option<Result<(), DataFault<BufferFault>>> {
    if !matches!(kind, Kind::Text { .. } | Kind::Op(12..=21)) { return None; }
    if base > stack.len() { return Some(Err(DataFault::Frame)); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = stack@; let ghost initial = *fuel; let ghost prior = *h; }
    let mut args = [literal(0); 4];
    let count = h.buffers().len();
    let (take, give) = if let Kind::Op(i) = kind {
        let (_, take, give) = PRIMITIVES[i];
        if let Err(e) = arguments(i, take, count, stack, &mut args, base, fuel) {
            return Some(Err(e));
        }
        (take, give)
    } else { (0, 1) };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(can_invoke(kind, PRIMITIVES@, count, base, before, initial));
        assert(ext_equal(stack@, before.take(before.len() - take)));
        assert(forall |i: int| 0 <= i < take ==> #[trigger] args@[i] == before[before.len() - take + i]);
    }
    let operands = &args[..take];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(operands@, before.subrange(before.len() - take, before.len() as int)));
    }
    let r = buffer_call(kind, bytes, h, operands);
    let out = match r {
        Err(e) => Err(DataFault::Host(e)),
        Ok(value) => {
            let n = if value.is_some() { 1 } else { 0 };
            if n != give { Err(DataFault::Arity) } else {
                let (spent, status) = commit_output(stack, base, value, *fuel);
                *fuel -= spent;
                match status {
                    Err(e) => Err(DataFault::Output(e)),
                    Ok(()) => Ok(()),
                }
            }
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let cost = data_cost(kind, PRIMITIVES@).unwrap();
        assert(cost.0 == take && cost.1 == give);
        assert(out == output_status(kind, before, initial, cost, r));
        assert(buffer_completion(kind, bytes@, &prior, h, before, stack@, initial, *fuel, r, out));
    }
    Some(out)
}

pub type RawStatus = (Result<(), DataFault<SealFault>>, Option<RawEvent>);

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn raw_completion(kind: Kind, old_seg: &ReplaySegment, next: &ReplaySegment,
    stack: Seq<ReplayWord>, after: Seq<ReplayWord>, fuel: usize, left: usize,
    r: Result<(ReplayWord, RawEvent), SealFault>, out: RawStatus) -> bool {
    let n = stack.len() - 4;
    let valid = kind == Kind::Op(26);
    &&& crate::scalar_closure::raw_transition(old_seg, next, valid, stack[n].value,
        stack[n+1], stack[n+2], stack[n+3], r)
    &&& match r {
        Err(e) => out == (Err(DataFault::Host(e)), None) && after == stack.take(n)
            && left + 5 == fuel,
        Ok((word, event)) => {
            &&& out.1 == Some(event)
            &&& out.0 == if fuel == 5 { Err(DataFault::Output(Fault::Fuel)) }
                else if n >= 16384 { Err(DataFault::Output(Fault::Stack)) } else { Ok(()) }
            &&& after == if out.0.is_ok() { stack.take(n).push(word) } else { stack.take(n) }
            &&& left + (if fuel == 5 { 5int } else { 6int }) == fuel
        },
    }
}

pub open spec fn raw_instruction(kind: Kind, old_seg: &ReplaySegment, next: &ReplaySegment,
    base: usize, stack: Seq<ReplayWord>, after: Seq<ReplayWord>, fuel: usize, left: usize,
    out: RawStatus) -> bool {
    if can_invoke(kind, PRIMITIVES@, 0, base, stack, fuel) {
        exists |r| #[trigger] raw_completion(kind, old_seg, next, stack, after, fuel, left, r, out)
    } else {
        *next == *old_seg && out.1.is_none() && out.0.is_err()
            && rejected(kind, PRIMITIVES@, 0, base, stack, fuel, out.0, after, left)
    }
}
}

/// eval and valid take four words in the VM's actual stack order. Preserve
/// the row event even if paying the final push fails.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(seg).shaped(),
    ensures
        final(seg).shaped(), *final(fuel) <= *old(fuel),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
        result.is_some() == matches!(kind, Kind::Op(25 | 26)),
        result.is_none() ==> *final(seg) == *old(seg) && final(stack)@ == old(stack)@
            && *final(fuel) == *old(fuel),
        result.is_some() ==> raw_instruction(kind, old(seg), final(seg), base,
            old(stack)@, final(stack)@, *old(fuel), *final(fuel), result.unwrap()),
        result.is_some() && result.unwrap().0.is_ok() ==> data_effect(kind, PRIMITIVES@, base,
            old(stack)@, *old(fuel), final(stack)@, *final(fuel)),
        result.is_some() && result.unwrap().0.is_ok() ==> result_stack(kind, old(stack)@, final(stack)@),
))]
pub fn raw_step(kind: Kind, seg: &mut ReplaySegment,
    stack: &mut Vec<ReplayWord>, base: usize, fuel: &mut usize,
) -> Option<RawStatus> {
    let Kind::Op(i @ (25 | 26)) = kind else { return None; };
    if base > stack.len() { return Some((Err(DataFault::Frame), None)); }
    #[cfg(verus_keep_ghost)]
    proof! { crate::audit_rules::raw_rows(); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = stack@; let ghost initial = *fuel; let ghost prior = *seg; }
    let mut args = [literal(0); 4];
    if let Err(e) = arguments(i, PRIMITIVES[i].1, 0, stack, &mut args, base, fuel) {
        return Some((Err(e), None));
    }
    let r = seg.raw(i == 26, args[0].value, args[1], args[2], args[3]);
    let out = match r {
        Err(e) => (Err(DataFault::Host(e)), None),
        Ok((word, event)) => {
            let (spent, status) = commit_output(stack, base, Some(word), *fuel);
            *fuel -= spent;
            let answer = match status {
                Err(e) => Err(DataFault::Output(e)),
                Ok(()) => Ok(()),
            };
            (answer, Some(event))
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(can_invoke(kind, PRIMITIVES@, 0, base, before, initial));
        assert(raw_completion(kind, &prior, seg, before, stack@, initial, *fuel, r, out));
        if out.0.is_ok() {
            let output = match r { Ok((word, _)) => Some(word), Err(_) => None };
            result_stack_from_output(kind, before, stack@, output);
        }
    }
    Some(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumericFault {
    Seal(SealFault),
    Undefined(usize),
}

pub type NumericStatus = (Result<(), DataFault<NumericFault>>, Option<(Option<Seal>, u64)>);

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn operands(i: usize, stack: Seq<ReplayWord>) -> Expansion {
    Expansion::Numeric(i, stack[stack.len()-2], stack.last())
}

pub open spec fn numeric_completion(i: usize, prev: &ReplaySegment, next: &ReplaySegment,
    stack: Seq<ReplayWord>, after: Seq<ReplayWord>, fuel: usize, left: usize,
    r: Receipt, out: NumericStatus) -> bool {
    let prefix = stack.take(stack.len() - 2);
    let e = operands(i, stack);
    &&& expansion::transition(prev, next, e, r)
    &&& match r {
        Err(f) => out == (Err(DataFault::Host(NumericFault::Seal(f))), None)
            && after == prefix && left + 3 == fuel,
        Ok((seal, None)) => out == (Err(DataFault::Host(NumericFault::Undefined(i))), Some((seal, 0u64)))
            && after == prefix && left + 3 == fuel,
        Ok((seal, Some((word, edges)))) => {
            &&& out.1 == Some((seal, edges))
            &&& out.0 == if fuel == 3 { Err(DataFault::Output(Fault::Fuel)) }
                else if prefix.len() >= 16384 { Err(DataFault::Output(Fault::Stack)) } else { Ok(()) }
            &&& left + (if fuel == 3 { 3int } else { 4int }) == fuel
            &&& after == if out.0.is_ok() { prefix.push(word) } else { prefix }
            &&& word == expansion::tagged(next.number(), next.nodes().len()-1, word.value)
            &&& expansion::sourced(next, word)
            &&& edges == expansion::edge_count(next.number(), e)
            &&& expansion::wiring(next, next.nodes().len() - expansion::cost(e), e, word.value)
        },
    }
}

pub open spec fn numeric_instruction(i: usize, prev: &ReplaySegment, next: &ReplaySegment,
    base: usize, stack: Seq<ReplayWord>, after: Seq<ReplayWord>, fuel: usize, left: usize,
    out: NumericStatus) -> bool {
    if can_invoke(Kind::Op(i), PRIMITIVES@, 0, base, stack, fuel) {
        exists |r| #[trigger] numeric_completion(i, prev, next, stack, after, fuel, left, r, out)
    } else {
        *next == *prev && out.1.is_none() && out.0.is_err()
            && rejected(Kind::Op(i), PRIMITIVES@, 0, base, stack, fuel, out.0, after, left)
    }
}
}

/// The only candidate for the output push is the actual final K5 row.
/// A failed push still accounts for the rows and any completed seal.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(seg).shaped(),
    ensures
        final(seg).shaped(), *final(fuel) <= *old(fuel),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
        result.is_some() == matches!(kind, Kind::Op(0..=11)),
        result.is_none() ==> *final(seg) == *old(seg) && final(stack)@ == old(stack)@
            && *final(fuel) == *old(fuel),
        result.is_some() && result.unwrap().0.is_ok() ==> data_effect(kind, PRIMITIVES@, base,
            old(stack)@, *old(fuel), final(stack)@, *final(fuel)),
        result.is_some() && result.unwrap().0.is_ok() ==> result_stack(kind, old(stack)@, final(stack)@),
        forall |w: ReplayWord| #[trigger] expansion::sourced(old(seg), w) ==> expansion::sourced(final(seg), w),
        match kind {
            Kind::Op(i) if i <= 11 => {
                &&& numeric_instruction(i, old(seg), final(seg), base, old(stack)@, final(stack)@,
                    *old(fuel), *final(fuel), result.unwrap())
                &&& expansion::sound(old(seg)) && old(stack)@.len() >= 2
                    && expansion::supplied(old(seg), operands(i, old(stack)@)) ==> expansion::sound(final(seg))
                &&& result.unwrap().0.is_ok() ==> {
                    let word = final(stack)@.last();
                    &&& word == expansion::tagged(final(seg).number(), final(seg).nodes().len()-1, word.value)
                    &&& expansion::answer(operands(i, old(stack)@), word.value)
                    &&& expansion::sourced(final(seg), word)
                }
            },
            _ => true,
        },
))]
pub fn numeric_step(kind: Kind, seg: &mut ReplaySegment,
    stack: &mut Vec<ReplayWord>, base: usize, fuel: &mut usize,
) -> Option<NumericStatus> {
    let Kind::Op(i @ 0..=11) = kind else { return None; };
    if base > stack.len() { return Some((Err(DataFault::Frame), None)); }
    #[cfg(verus_keep_ghost)]
    proof! { crate::audit_rules::numeric_row(i); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = stack@; let ghost initial = *fuel; let ghost prior = *seg; }
    let mut args = [literal(0); 4];
    if let Err(e) = arguments(i, PRIMITIVES[i].1, 0, stack, &mut args, base, fuel) {
        return Some((Err(e), None));
    }
    let request = Expansion::Numeric(i, args[0], args[1]);
    #[cfg(verus_keep_ghost)]
    proof! { assert(request == operands(i, before)); }
    let r = seg.expand(request);
    let out = match r {
        Err(e) => (Err(DataFault::Host(NumericFault::Seal(e))), None),
        Ok((seal, None)) => (Err(DataFault::Host(NumericFault::Undefined(i))), Some((seal, 0))),
        Ok((seal, Some((word, edges)))) => {
            let (spent, status) = commit_output(stack, base, Some(word), *fuel);
            *fuel -= spent;
            let answer = match status {
                Err(e) => Err(DataFault::Output(e)),
                Ok(()) => Ok(()),
            };
            (answer, Some((seal, edges)))
        },
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(can_invoke(kind, PRIMITIVES@, 0, base, before, initial));
        assert(numeric_completion(i, &prior, seg, before, stack@, initial, *fuel, r, out));
        if out.0.is_ok() {
            let output = match r { Ok((_, Some((word, _)))) => Some(word), _ => None };
            result_stack_from_output(kind, before, stack@, output);
        }
    }
    Some(out)
}

pub const ARTIFACT_LIMIT: usize = 16 * 1024 * 1024;
pub const RUST_NAME: &[u8; 10] = &[b'p', b'r', b'o', b'g', b'r', b'a', b'm', b'.', b'r', b's'];
pub const NODES_NAME: &[u8; 13] = b"program.nodes";

#[derive(Debug, PartialEq, Eq)]
pub enum SaveFault {
    Name,
    NonByte,
    TooLarge(bool),
    Duplicate(bool),
}

#[derive(Debug, PartialEq, Eq)]
pub struct SavedFile {
    pub nodes: bool,
    pub bytes: Vec<u8>,
}

pub type SaveResult = Result<SavedFile, DataFault<SaveFault>>;

/// In-memory self outputs. An empty saved file still occupies its slot.
#[derive(Debug, PartialEq, Eq)]
pub struct ReplayOutputs {
    pub rust: Option<Vec<u8>>,
    pub nodes: Option<Vec<u8>>,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) proof fn rust_output_name()
    ensures RUST_NAME@ == seq![b'p', b'r', b'o', b'g', b'r', b'a', b'm', b'.', b'r', b's'],
{}

pub(crate) proof fn bootstrap_output_bounds()
    ensures ARTIFACT_LIMIT == 16777216, NODES_NAME@ == b"program.nodes"@,
{}

/// Erased view shared with the instruction trace.
pub struct ReplayFiles {
    pub rust: Option<Seq<u8>>,
    pub nodes: Option<Seq<u8>>,
}

impl ReplayOutputs {
    pub open spec fn view(&self) -> ReplayFiles {
        ReplayFiles {
            rust: match self.rust { Some(b) => Some(b@), None => None },
            nodes: match self.nodes { Some(b) => Some(b@), None => None },
        }
    }
}

impl ReplayFiles {
    pub open spec fn at(self, nodes: bool) -> Option<Seq<u8>> {
        if nodes { self.nodes } else { self.rust }
    }

    pub open spec fn present(self) -> (bool, bool) {
        (self.rust.is_some(), self.nodes.is_some())
    }

    pub open spec fn insert(self, file: SavedFile) -> Self {
        if file.nodes { Self { nodes: Some(file.bytes@), ..self } }
        else { Self { rust: Some(file.bytes@), ..self } }
    }
}

/// The data handle has already passed the guard on the first pop.
pub open spec fn save_plan(h: &ReplayHeap, name: u64, data: u64, limit: usize,
    present: (bool, bool)) -> Result<(bool, Seq<u8>), DataFault<SaveFault>>
    recommends 0 < data < h.words().len(),
{
    let n = if 0 < name < h.words().len() { h.words()[name as int]@ } else { Seq::empty() };
    let d = h.words()[data as int]@;
    let nodes = byte_values(n) == NODES_NAME@;
    if name > usize::MAX { Err(DataFault::Index) }
    else if !(0 < name < h.words().len()) { Err(DataFault::Handle(name)) }
    else if !byte_cells(n) { Err(DataFault::Host(SaveFault::NonByte)) }
    else if !nodes && byte_values(n) != RUST_NAME@ { Err(DataFault::Host(SaveFault::Name)) }
    else if d.len() > limit { Err(DataFault::Host(SaveFault::TooLarge(nodes))) }
    else if (if nodes { present.1 } else { present.0 }) {
        Err(DataFault::Host(SaveFault::Duplicate(nodes)))
    }
    else if !byte_cells(d) { Err(DataFault::Host(SaveFault::NonByte)) }
    else { Ok((nodes, byte_values(d))) }
}

pub open spec fn save_transition(h: &ReplayHeap, base: usize, before: Seq<ReplayWord>,
    fuel: usize, limit: usize, present: (bool, bool), after: Seq<ReplayWord>, left: usize,
    result: SaveResult) -> bool {
    if base > before.len() {
        result == Err(DataFault::Frame) && after == before && left == fuel
    } else {
        let status = argument_status::<SaveFault>(24, 2, h.words().len() as usize, base, before, fuel);
        &&& after == before.take(before.len() - status.1)
        &&& left + status.2 == fuel
        &&& match status.0 {
            Err(e) => result == Err(e),
            Ok(()) => {
                let data = before.last().value;
                &&& base + 2 <= before.len() && 0 < data < h.words().len()
                &&& after == before.take(before.len()-2) && left + 3 == fuel
                &&& save_plan(h, before[before.len()-2].value, data, limit, present)
                    == match result {
                        Ok(file) => Ok((file.nodes, file.bytes@)),
                        Err(e) => Err(e),
                    }
            },
        }
    }
}

pub open spec fn save_commit(h: &ReplayHeap, base: usize, before: Seq<ReplayWord>,
    fuel: usize, limit: usize, files: ReplayFiles, after: Seq<ReplayWord>, left: usize,
    next: ReplayFiles, out: Result<(), DataFault<SaveFault>>) -> bool {
    match out {
        Err(f) => next == files && save_transition(h, base, before, fuel, limit, files.present(),
            after, left, Err(f)),
        Ok(()) => exists |f: SavedFile| #[trigger] save_transition(h, base, before, fuel, limit,
            files.present(), after, left, Ok(f)) && files.at(f.nodes).is_none()
            && next == files.insert(f),
    }
}
}

/// The destination cannot be changed between inspection and commit.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures save_commit(h, base, old(stack)@, *old(fuel), limit, old(files).view(),
            final(stack)@, *final(fuel), final(files).view(), out),
        *final(fuel) <= *old(fuel),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn save_step(h: &ReplayHeap, stack: &mut Vec<ReplayWord>, base: usize, fuel: &mut usize,
    limit: usize, files: &mut ReplayOutputs) -> Result<(), DataFault<SaveFault>>
{
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost prior = files.view(); let ghost before = stack@; let ghost initial = *fuel; }
    let present = (files.rust.is_some(), files.nodes.is_some());
    let file = prepare_save(h, stack, base, fuel, limit, present)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost saved = file; }
    if file.nodes {
        files.nodes = Some(file.bytes);
    } else {
        files.rust = Some(file.bytes);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(save_transition(h, base, before, initial, limit, prior.present(),
            stack@, *fuel, Ok(saved)));
        assert(prior.at(saved.nodes).is_none());
        assert(files.view() == prior.insert(saved));
    }
    Ok(())
}

/// Validate the operands and snapshot bytes before either slot changes.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures save_transition(h, base, old(stack)@, *old(fuel), limit, present,
            final(stack)@, *final(fuel), out),
        *final(fuel) <= *old(fuel),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
fn prepare_save(h: &ReplayHeap, stack: &mut Vec<ReplayWord>, base: usize, fuel: &mut usize,
    limit: usize, present: (bool, bool)) -> SaveResult
{
    if base > stack.len() { return Err(DataFault::Frame); }
    let buffers = h.buffers();
    let mut args = [literal(0); 4];
    arguments(24, 2, buffers.len(), stack, &mut args, base, fuel)?;
    let name = args[0].value;
    if name > usize::MAX as u64 { return Err(DataFault::Index); }
    if !crate::audit_rules::valid_handle(name as usize, buffers.len()) {
        return Err(DataFault::Handle(name));
    }
    let Some(label) = replay_bytes(&buffers[name as usize]) else {
        return Err(DataFault::Host(SaveFault::NonByte));
    };
    let nodes = crate::audit_rules::first_difference(NODES_NAME, &label).is_none();
    if !nodes && crate::audit_rules::first_difference(RUST_NAME, &label).is_some() {
        return Err(DataFault::Host(SaveFault::Name));
    }
    let data = &buffers[args[1].value as usize];
    if data.len() > limit { return Err(DataFault::Host(SaveFault::TooLarge(nodes))); }
    let exists = if nodes { present.1 } else { present.0 };
    if exists { return Err(DataFault::Host(SaveFault::Duplicate(nodes))); }
    match replay_bytes(data) {
        Some(bytes) => Ok(SavedFile { nodes, bytes }),
        None => Err(DataFault::Host(SaveFault::NonByte)),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
/// A fail instruction either stops while taking its argument or supplies
/// the entire original word for diagnosis. Neither outcome can dispatch.
pub open spec fn fail_transition(base: usize, before: Seq<ReplayWord>, fuel: usize,
    after: Seq<ReplayWord>, left: usize, fault: DataFault<ReplayWord>) -> bool {
    if base > before.len() {
        fault == DataFault::Frame && after == before && left == fuel
    } else {
        let status = argument_status::<ReplayWord>(23, 1, 0, base, before, fuel);
        &&& after == before.take(before.len() - status.1)
        &&& left + status.2 == fuel
        &&& fault == match status.0 {
            Ok(()) => DataFault::Host(before.last()),
            Err(e) => e,
        }
    }
}
}

/// Unlike a generic zero-result callback, fail can never succeed.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(fault =>
    ensures
        fail_transition(base, old(stack)@, *old(fuel), final(stack)@, *final(fuel), fault),
        *final(fuel) <= *old(fuel),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn fail_step(stack: &mut Vec<ReplayWord>, base: usize, fuel: &mut usize)
    -> DataFault<ReplayWord>
{
    if base > stack.len() { return DataFault::Frame; }
    let mut args = [literal(0); 4];
    match arguments(23, 1, 0, stack, &mut args, base, fuel) {
        Err(fault) => fault,
        Ok(()) => DataFault::Host(args[0]),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn byte_cells(cells: Seq<u64>) -> bool {
    forall |i: int| 0 <= i < cells.len() ==> #[trigger] cells[i] <= 255
}

pub open spec fn byte_values(cells: Seq<u64>) -> Seq<u8> {
    Seq::new(cells.len(), |i: int| cells[i] as u8)
}
}

/// Decode buffer cells in order, rejecting any cell outside the byte range.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() <==> byte_cells(cells@),
        out.is_some() ==> out.unwrap()@ == byte_values(cells@),
))]
pub fn replay_bytes(cells: &[u64]) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cells.len(),
            forall |j: int| 0 <= j < i ==> #[trigger] cells@[j] <= 255,
            bytes@ == Seq::new(i as nat, |j: int| cells@[j] as u8),
        decreases cells.len() - i,
    ))]
    while i < cells.len() {
        let cell = cells[i];
        if cell > 255 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(cells@[i as int] > 255);
                assert(!byte_cells(cells@));
            }
            return None;
        }
        bytes.push(cell as u8);
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(bytes@, Seq::new(i as nat, |j: int| cells@[j] as u8)));
        }
    }
    Some(bytes)
}

#[cfg(verus_keep_ghost)]
verus! {
/// The local arm returns before invoking the host or advancing the PC.
pub open spec fn local_attempt<E>(op: Local, base: usize, stack: Seq<ReplayWord>,
    slots: Seq<ReplayWord>, fuel: usize, after: Seq<ReplayWord>, locals: Seq<ReplayWord>,
    left: usize, out: Result<(), DataFault<E>>) -> bool {
    let status = crate::control::local_status(op, slots.len(), base, stack.len(), fuel);
    &&& out == match status { Ok(()) => Ok(()), Err(e) => Err(DataFault::Local(e)) }
    &&& out.is_err() ==> after == stack && locals == slots
    &&& left as int == if crate::control::local_slot_ok(op, slots.len())
        && base <= stack.len() && fuel > 0 { fuel as int - 1 } else { fuel as int }
}
}

/// The host receives a copy of the inputs. It cannot mutate the operand
/// stack or spend the instruction's fuel. A missing or extra output is a
/// hard error, including in release builds.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |a: [ReplayWord; 4], n: usize| n <= 4 ==> #[trigger] host.requires((a, n)),
    ensures
        *final(fuel) <= *old(fuel),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
        match kind {
            Kind::Op(i) => {
                &&& base <= old(stack)@.len() && i < ops.len() && *old(fuel) == 0
                    && ops@[i as int].1 <= 4 && (!matches!(i, 17 | 20 | 24) || ops@[i as int].1 == 2)
                    ==> out == Err(DataFault::Take(Fault::Fuel))
                        && final(stack)@ == old(stack)@ && final(slots)@ == old(slots)@
                &&& out.is_ok() && matches!(i, 17 | 20 | 24) ==>
                    base + 2 <= old(stack)@.len() && 0 < old(stack)@.last().value < buffers
                &&& out.is_ok() && i <= 11 ==> base + 2 <= old(stack)@.len()
                    && final(stack)@.len() + 1 == old(stack)@.len()
                    && crate::audit_rules::word_result(i, old(stack)@[old(stack)@.len()-2].value,
                        old(stack)@.last().value, final(stack)@.last().value)
            },
            _ => true,
        },
        match kind {
            Kind::Local(op) => local_attempt(op, base, old(stack)@, old(slots)@,
                *old(fuel), final(stack)@, final(slots)@, *final(fuel), out),
            _ => out.is_ok() ==> can_invoke(kind, ops@, buffers, base, old(stack)@, *old(fuel)),
        },
        !matches!(kind, Kind::Local(_))
            && !can_invoke(kind, ops@, buffers, base, old(stack)@, *old(fuel)) ==>
            rejected(kind, ops@, buffers, base, old(stack)@, *old(fuel),
                out, final(stack)@, *final(fuel)),
        can_invoke(kind, ops@, buffers, base, old(stack)@, *old(fuel)) ==>
            answered(host, kind, old(stack)@, *old(fuel), data_cost(kind, ops@).unwrap(), out.is_ok()),
        can_invoke(kind, ops@, buffers, base, old(stack)@, *old(fuel)) ==> {
            let cost = data_cost(kind, ops@).unwrap();
            &&& host_outcome(host, kind, old(stack)@, *old(fuel), cost, out)
            &&& out.is_err() ==> final(stack)@ == old(stack)@.take(old(stack)@.len() - cost.0)
                && *final(fuel) + (cost.2 - cost.1)
                    + (if out == Err(DataFault::Output(Fault::Stack)) { 1int } else { 0int })
                    == *old(fuel)
        },
        out.is_err() ==> final(slots)@ == old(slots)@,
        out.is_ok() ==> data_effect(kind, ops@, base,
            old(stack)@, *old(fuel), final(stack)@, *final(fuel)),
        out.is_ok() && ops@ == PRIMITIVES@ ==> result_stack(kind, old(stack)@, final(stack)@),
        out.is_ok() ==> match kind {
            Kind::Local(op) => final(stack)@ == crate::control::local_stack(op, old(stack)@, old(slots)@)
                && final(slots)@ == crate::control::local_slots(op, old(stack)@, old(slots)@),
            _ => {
                let cost = data_cost(kind, ops@).unwrap();
                &&& final(slots)@ == old(slots)@
                &&& exists |a: [ReplayWord; 4], result: Option<ReplayWord>| #[trigger]
                    delivered(host, old(stack)@, final(stack)@, cost.0, cost.1, a, result)
            }
        },
))]
pub fn data_step<E, F: FnOnce([ReplayWord; 4], usize) -> Result<Option<ReplayWord>, E>>(
    kind: Kind, ops: &[(&str, usize, usize)], buffers: usize, stack: &mut Vec<ReplayWord>,
    slots: &mut [ReplayWord], base: usize, fuel: &mut usize, host: F,
) -> Result<(), DataFault<E>> {
    if let Kind::Local(op) = kind {
        return match replay_local(op, stack, slots, base, fuel) {
            Err(e) => Err(DataFault::Local(e)),
            Ok(()) => Ok(()),
        };
    }
    if base > stack.len() { return Err(DataFault::Frame); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = stack@; let ghost initial = *fuel; }
    let mut args = [literal(0); 4];
    let (take, give) = match kind {
        Kind::Text { .. } => (0, 1),
        Kind::Op(op) => {
            if op >= ops.len() { return Err(DataFault::Unknown); }
            let (_, take, give) = ops[op];
            arguments(op, take, buffers, stack, &mut args, base, fuel)?;
            (take, give)
        },
        _ => return Err(DataFault::Unknown),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(base + take <= before.len());
        assert(ext_equal(stack@, before.take(before.len() - take)));
        assert(forall |i: int| 0 <= i < take ==> #[trigger] args@[i] == before[before.len() - take + i]);
    }
    let result = host(args, take);
    #[cfg(verus_keep_ghost)]
    proof! {
        let cost = data_cost(kind, ops@).unwrap();
        assert(cost.0 == take && cost.1 == give && cost.2 == initial - *fuel + give);
        let ok = match result {
            Ok(value) => valid_output(kind, before, take as nat, give as nat, initial, cost.2, value),
            Err(_) => false,
        };
        assert(response(host, kind, before, initial, cost, args, result, ok));
        assert(answered(host, kind, before, initial, cost, ok));
        let status = output_status(kind, before, initial, cost, result);
        assert(status.is_ok() == ok);
        assert(host_outcome(host, kind, before, initial, cost, status));
    }
    let output = match result {
        Ok(value) => value,
        Err(e) => return Err(DataFault::Host(e)),
    };
    let count = if output.is_some() { 1 } else { 0 };
    if count != give { return Err(DataFault::Arity); }
    if let Kind::Op(i) = kind {
        if i <= 11 {
            if take != 2 || give != 1 { return Err(DataFault::Arity); }
            let expected = crate::audit_rules::word_binary(i, args[0].value, args[1].value);
            if expected != Some(output.unwrap().value) { return Err(DataFault::Numeric); }
        }
    }
    let (spent, status) = commit_output(stack, base, output, *fuel);
    *fuel -= spent;
    if let Err(e) = status { return Err(DataFault::Output(e)); }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(host.ensures((args, take), Ok(output)));
        assert(ext_equal(stack@, if output.is_some() { before.take(before.len() - take).push(output.unwrap()) }
            else { before.take(before.len() - take) }));
        assert(delivered(host, before, stack@, take as nat, give as nat, args, output));
        let cost = data_cost(kind, ops@).unwrap();
        assert(cost.0 == take && cost.1 == give);
        assert(exists |a: [ReplayWord; 4], result: Option<ReplayWord>| #[trigger]
            delivered(host, before, stack@, cost.0, cost.1, a, result));
        if ops@ == PRIMITIVES@ {
            result_stack_from_output(kind, before, stack@, output);
        }
    }
    Ok(())
}

pub const REPLAY_MODE: u64 = 3;

#[cfg(verus_keep_ghost)]
verus! {
pub proof fn replay_mode()
    ensures REPLAY_MODE == 3,
{}

pub open spec fn intrinsic_result(kind: Kind, mode: u64, base: usize,
    before: Seq<ReplayWord>, slots: Seq<ReplayWord>, fuel: usize,
    after: Seq<ReplayWord>, locals: Seq<ReplayWord>, left: usize,
    out: Result<(), DataFault<()>>) -> bool {
    match kind {
        Kind::Local(op) => {
            &&& local_attempt(op, base, before, slots, fuel, after, locals, left, out)
            &&& out.is_ok() ==> after == crate::control::local_stack(op, before, slots)
                && locals == crate::control::local_slots(op, before, slots)
        },
        Kind::Op(22 | 27) => {
            let read = kind == Kind::Op(27);
            let status = argument_status::<()>(if read { 27 } else { 22 },
                if read { 0 } else { 1 }, 0, base, before, fuel);
            &&& slots == locals
            &&& if base > before.len() {
                out == Err(DataFault::Frame) && before == after && fuel == left
            } else if status.0.is_err() || !read {
                out == status.0 && after == before.take(before.len() - status.1)
                    && left + status.2 == fuel
            } else if fuel == 1 {
                out == Err(DataFault::Output(Fault::Fuel)) && after == before && left == 0
            } else if before.len() >= 16384 {
                out == Err(DataFault::Output(Fault::Stack)) && after == before && left + 2 == fuel
            } else {
                out.is_ok() && left + 2 == fuel
                    && after == before.push(ReplayWord { value: mode, origin: None })
            }
        },
        _ => out == Err(DataFault::Unknown) && after == before && locals == slots && fuel == left,
    }
}
}

/// The remaining data operations neither read the heap nor modify K5.
/// Fix the response here so a callback cannot substitute a different mode.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures intrinsic_result(kind, mode, base, old(stack)@, old(slots)@, *old(fuel),
            final(stack)@, final(slots)@, *final(fuel), out),
        *final(fuel) <= *old(fuel),
        out.is_ok() ==> data_effect(kind, PRIMITIVES@, base,
            old(stack)@, *old(fuel), final(stack)@, *final(fuel)),
        out.is_ok() ==> result_stack(kind, old(stack)@, final(stack)@),
))]
pub fn intrinsic_step(kind: Kind, mode: u64, stack: &mut Vec<ReplayWord>,
    slots: &mut [ReplayWord], base: usize, fuel: &mut usize) -> Result<(), DataFault<()>>
{
    let value = match kind {
        Kind::Local(_) | Kind::Op(22) => None,
        Kind::Op(27) => Some(literal(mode)),
        _ => return Err(DataFault::Unknown),
    };
    let reply = |_: [ReplayWord; 4], _: usize| {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::ensures(|r: Result<Option<ReplayWord>, ()>| [equal(r, Ok(value))]);
        Ok::<_, ()>(value)
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = stack@; let ghost initial = *fuel; }
    let out = data_step(kind, &PRIMITIVES, 0, stack, slots, base, fuel, reply);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::audit_rules::mode_row();
        crate::audit_rules::drop_row();
        assert(ext_equal(before.take(before.len() as int), before));
        if can_invoke(kind, PRIMITIVES@, 0, base, before, initial) {
            let cost = data_cost(kind, PRIMITIVES@).unwrap();
            let (a, r) = choose |a: [ReplayWord; 4], r: Result<Option<ReplayWord>, ()>|
                #[trigger] response(reply, kind, before, initial, cost, a, r, out.is_ok())
                && out == output_status(kind, before, initial, cost, r);
            assert(r == Ok(value));
            if out.is_ok() {
                let (args, result) = choose |args: [ReplayWord; 4], result: Option<ReplayWord>|
                    #[trigger] delivered(reply, before, stack@, cost.0, cost.1, args, result);
                assert(result == value);
            }
            if kind == Kind::Op(27) {
                assert(cost == (0nat, 1nat, 2nat));
                assert(out.is_ok() <==> initial >= 2 && before.len() < 16384);
                assert(out.is_ok() ==> stack@ == before.push(value.unwrap()));
            } else {
                assert(kind == Kind::Op(22) && out.is_ok());
            }
        }
    }
    out
}

/// A late output fault can still carry a committed row or a sealed segment.
/// Keep the original receipt alongside the result consumed by the host.
pub enum Operation {
    Buffer(Result<(), DataFault<BufferFault>>),
    Numeric(NumericStatus),
    Raw(RawStatus),
    Save(Result<(), DataFault<SaveFault>>),
    Fail(DataFault<ReplayWord>),
    Intrinsic(Result<(), DataFault<()>>),
}

#[cfg(verus_keep_ghost)]
verus! {
impl Operation {
    pub open spec fn completed(self) -> bool {
        match self {
            Operation::Buffer(r) => r.is_ok(),
            Operation::Numeric(r) => r.0.is_ok(),
            Operation::Raw(r) => r.0.is_ok(),
            Operation::Save(r) => r.is_ok(),
            Operation::Fail(_) => false,
            Operation::Intrinsic(r) => r.is_ok(),
        }
    }
}

/// Only the selected operation can touch its part of the machine. Preserve
/// the exact rejection state, including any already consumed operands.
pub open spec fn operation_result(
    kind: Kind, mode: u64, bytes: Seq<u8>, base: usize,
    h: &ReplayHeap, next: &ReplayHeap, s: &ReplaySegment, t: &ReplaySegment,
    files: ReplayFiles, saved: ReplayFiles, stack: Seq<ReplayWord>, after: Seq<ReplayWord>,
    slots: Seq<ReplayWord>, locals: Seq<ReplayWord>, fuel: usize, left: usize, out: Operation,
) -> bool {
    &&& next.valid() && t.shaped() && left <= fuel
    &&& !buffer_kind(kind) ==> *next == *h
    &&& !matches!(kind, Kind::Op(0..=11 | 25 | 26)) ==> *s == *t
    &&& kind != Kind::Op(24) ==> files == saved
    &&& !(kind is Local) ==> slots == locals
    &&& match out {
        Operation::Buffer(r) => buffer_kind(kind)
            && buffer_transition(kind, bytes, h, next, base, stack, after, fuel, left, r)
            && (r.is_ok() ==> data_effect(kind, PRIMITIVES@, base, stack, fuel, after, left)),
        Operation::Numeric(r) => match kind {
            Kind::Op(i) if i <= 11 =>
                numeric_instruction(i, s, t, base, stack, after, fuel, left, r),
            _ => false,
        },
        Operation::Raw(r) => matches!(kind, Kind::Op(25 | 26))
            && raw_instruction(kind, s, t, base, stack, after, fuel, left, r),
        Operation::Save(r) => kind == Kind::Op(24)
            && save_commit(h, base, stack, fuel, ARTIFACT_LIMIT, files, after, left, saved, r),
        Operation::Fail(f) => kind == Kind::Op(23)
            && fail_transition(base, stack, fuel, after, left, f),
        Operation::Intrinsic(r) => !buffer_kind(kind) && !matches!(kind, Kind::Op(0..=11 | 23..=26))
            && intrinsic_result(kind, mode, base, stack, slots, fuel, after, locals, left, r),
    }
}
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(h).valid(), old(seg).shaped(),
    ensures operation_result(kind, mode, bytes@, base, old(h), final(h), old(seg), final(seg),
        old(files).view(), final(files).view(), old(stack)@, final(stack)@, old(slots)@,
        final(slots)@, *old(fuel), *final(fuel), out),
))]
pub fn replay_operation(
    kind: Kind, mode: u64, bytes: &[u8], h: &mut ReplayHeap, seg: &mut ReplaySegment,
    files: &mut ReplayOutputs, stack: &mut Vec<ReplayWord>, slots: &mut [ReplayWord],
    base: usize, fuel: &mut usize,
) -> Operation {
    if let Some(r) = buffer_step(kind, bytes, h, stack, base, fuel) {
        Operation::Buffer(r)
    } else if let Some(r) = numeric_step(kind, seg, stack, base, fuel) {
        Operation::Numeric(r)
    } else if let Some(r) = raw_step(kind, seg, stack, base, fuel) {
        Operation::Raw(r)
    } else if let Kind::Op(24) = kind {
        Operation::Save(save_step(h, stack, base, fuel, ARTIFACT_LIMIT, files))
    } else if let Kind::Op(23) = kind {
        Operation::Fail(fail_step(stack, base, fuel))
    } else {
        Operation::Intrinsic(intrinsic_step(kind, mode, stack, slots, base, fuel))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
/// Compose data_step and dispatch for a checked row. The data step acts on
/// the stack and fuel only. It does not receive a mutable frame.
pub proof fn data_transition<E>(
    fs: Seq<Function>, ops: Seq<(&str, usize, usize)>, id: int,
    a: ReplayState, ready: ReplayState, b: ReplayState, out: Result<ReplayProgress<ReplayWord>, E>,
)
    requires valid_program(fs, ops), 0 <= id < fs.len(), fs[id].code@.len() <= usize::MAX,
        a.frame.base <= a.stack.len(), arrived(fs, ops, id, point(a)), ready.frame == a.frame,
        data_effect(fs[id].code@[a.frame.pc as int].kind, ops, a.frame.base,
            a.stack, a.fuel, ready.stack, ready.fuel),
        step_result(fs, id, ready, b, out),
    ensures
        prepared(fs, ops, id, a, ready),
        out == Ok(ReplayProgress::Moved),
        committed::<E>(fs, ops, id, a, ready, b),
        transition(fs, ops, id, point(a), point(b)),
        arrived(fs, ops, id, point(b)),
        b.frame.pc == a.frame.pc + 1, b.stack == ready.stack, b.fuel == ready.fuel < a.fuel,
{
    let kind = fs[id].code@[a.frame.pc as int].kind;
    match kind {
        Kind::Local(op) => { match op { Local::Set(_) => {}, _ => {} } },
        Kind::Op(_) => {},
        Kind::Text { .. } => {},
        _ => {},
    }
    assert(prepared(fs, ops, id, a, ready));
    dispatch_step(fs, ops, id, a, ready, b, out);
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// The callee uses the declared prefix of a fresh array. Entries in
/// the argument range retain the complete word, including its source.
pub open spec fn entered(fs: Seq<Function>, caller: usize, callee: usize, a: ReplayState,
    child: ReplayState, slots: Seq<ReplayWord>) -> bool {
    let f = fs[callee as int];
    let n = f.args;
    let base = child.frame.base;
    &&& callee < fs.len()
    &&& crate::control::shared_call_allowed(caller, callee, n, a.frame.depth, a.frame.base, a.stack.len())
    &&& child.frame.pc == 0 && child.frame.depth == a.frame.depth + 1
    &&& child.fuel + n == a.fuel && base + n == a.stack.len()
    &&& child.stack == a.stack.take(base as int) && base == child.stack.len()
    &&& slots.len() == f.slots
    &&& forall |i:int| 0 <= i < slots.len() ==> #[trigger] slots[i] ==
        if i < n { a.stack[base+i] } else { ReplayWord { value: 0, origin: None } }
}
}

/// None denotes an unknown callee. Invalid frame shape and exhausted
/// argument fuel keep their distinct VM diagnostics.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none() == (callee >= fs@.len()),
        *final(fuel) <= *old(fuel),
        final(stack)@ == old(stack)@.take(old(stack)@.len() - (*old(fuel) - *final(fuel))),
        match out {
            None => *final(fuel) == *old(fuel),
            Some(Err(Fault::Stack)) => *final(fuel) == *old(fuel)
                && !crate::control::shared_call_allowed(caller, callee, fs@[callee as int].args,
                    parent.depth, parent.base, old(stack)@.len()),
            Some(Err(Fault::Fuel)) => *final(fuel) == 0 && *old(fuel) < fs@[callee as int].args
                && crate::control::shared_call_allowed(caller, callee, fs@[callee as int].args,
                    parent.depth, parent.base, old(stack)@.len()),
            Some(Ok(frame)) => fs@[callee as int].slots <= 64 ==> entered(fs@, caller, callee,
                ReplayState { frame: parent, stack: old(stack)@, fuel: *old(fuel) },
                ReplayState { frame, stack: final(stack)@, fuel: *final(fuel) },
                final(slots)@.take(fs@[callee as int].slots as int)),
        },
))]
pub fn enter_function(fs: &[Function], caller: usize, callee: usize, parent: ReplayFrame,
    stack: &mut Vec<ReplayWord>, slots: &mut [ReplayWord; 64], fuel: &mut usize)
    -> Option<Result<ReplayFrame, Fault>>
{
    if callee >= fs.len() { return None; }
    let n = fs[callee].args;
    *slots = [literal(0); 64];
    let result = crate::control::enter_replay_child(stack, slots, caller, callee, n, parent, fuel);
    Some(result)
}
