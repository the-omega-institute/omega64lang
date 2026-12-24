//! line_end returns on every input it can be given. No recorded run is a
//! premise here. Each step ranges over every outcome that the contracts of
//! the replay operations allow, faults included.
use super::*;
use crate::control::{local_slots, local_stack, local_status, replay_control_outcome, ReplayFrame};
use crate::procedure::{committed, decoded, remaining, numeric_instruction, operands};
use crate::procedure::{BufferFault, DataFault, NumericStatus};
use crate::scalar_closure::{ReplaySegment, SealFault};
use crate::scalar_closure::expansion::{self, sound, sourced, supplied, Expansion, Receipt};

verus! {
/// Everything one instruction of a frame can read or change.
pub struct LineState {
    pub vm: ReplayState,
    pub slots: Seq<ReplayWord>,
    pub heap: ReplayHeap,
    pub seg: ReplaySegment,
}

pub enum Answer { Moved, Returned, Stopped }

/// The host leaves the function on a return and reports any other result
/// except a move. It also stops when the frame outgrows its value limit.
spec fn answer(r: Result<ReplayProgress<ReplayWord>, SealFault>, b: ReplayState) -> Answer {
    match r {
        Ok(ReplayProgress::Moved) => if b.stack.len() - b.frame.base <= VALUE_LIMIT {
            Answer::Moved
        } else { Answer::Stopped },
        Ok(ReplayProgress::Returned) => Answer::Returned,
        _ => Answer::Stopped,
    }
}

/// Rows may be sealed and added, but no word loses its source.
spec fn kept(prev: &ReplaySegment, next: &ReplaySegment) -> bool {
    forall |w: ReplayWord| #[trigger] sourced(prev, w) ==> sourced(next, w)
}

/// Contract of ReplaySegment::expand.
spec fn recorded(prev: &ReplaySegment, next: &ReplaySegment, e: Expansion, r: Receipt) -> bool {
    &&& next.shaped() && expansion::transition(prev, next, e, r)
    &&& sound(prev) && supplied(prev, e) ==> sound(next)
    &&& kept(prev, next)
}

/// Contract of dispatch when a branch word goes to the K5 segment first.
spec fn settled(fs: Seq<Function>, id: usize, seg: &ReplaySegment, ready: ReplayState,
    b: LineState, out: Answer) -> bool {
    let code = fs[id as int].code@;
    let kind = code[ready.frame.pc as int].kind;
    let raw = replay_control_outcome(ready.stack, ready.frame, code.len() as usize,
        ready.fuel, decoded(kind));
    exists |r: Result<ReplayProgress<ReplayWord>, SealFault>| {
        &&& #[trigger] step_result(fs, id as int, ready, b.vm, r)
        &&& out == answer(r, b.vm)
        &&& match raw {
            ReplayProgress::Condition { word, .. } => exists |w: Receipt|
                #[trigger] recorded(seg, &b.seg, Expansion::Condition(word), w)
                    && r.is_err() == w.is_err(),
            _ => b.seg == *seg,
        }
    }
}

/// Contract of buffer_step.
spec fn buffered(kind: Kind, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
    a: ReplayState, ready: ReplayState, r: Result<(), DataFault<BufferFault>>) -> bool {
    &&& ready.frame == a.frame && next.valid()
    &&& buffer_transition(kind, bytes, h, next, a.frame.base, a.stack, ready.stack,
        a.fuel, ready.fuel, r)
}

/// Contract of numeric_step.
spec fn computed(n: usize, prev: &ReplaySegment, next: &ReplaySegment,
    a: ReplayState, ready: ReplayState, r: NumericStatus) -> bool {
    &&& ready.frame == a.frame && next.shaped()
    &&& numeric_instruction(n, prev, next, a.frame.base, a.stack, ready.stack, a.fuel, ready.fuel, r)
    &&& sound(prev) && a.stack.len() >= 2 && supplied(prev, operands(n, a.stack)) ==> sound(next)
    &&& kept(prev, next)
    &&& r.0.is_ok() ==> {
        &&& expansion::answer(operands(n, a.stack), ready.stack.last().value)
        &&& sourced(next, ready.stack.last())
    }
}

/// One round of the host loop, from the depth check to the next pc. An
/// instruction outside this function's code may do anything.
spec fn step(fs: Seq<Function>, id: usize, bytes: Seq<u8>, a: LineState, b: LineState,
    out: Answer) -> bool {
    let code = fs[id as int].code@;
    let f = a.vm.frame;
    if f.pc >= code.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != code[f.pc as int].depth {
        out == Answer::Stopped
    } else {
        match code[f.pc as int].kind {
            Kind::Local(op) => {
                let r = local_status(op, a.slots.len(), f.base, a.vm.stack.len(), a.vm.fuel);
                let ready = ReplayState { frame: f, stack: local_stack(op, a.vm.stack, a.slots),
                    fuel: (a.vm.fuel - 1) as usize };
                if r.is_err() { out == Answer::Stopped } else {
                    &&& b.heap == a.heap && b.slots == local_slots(op, a.vm.stack, a.slots)
                    &&& settled(fs, id, &a.seg, ready, b, out)
                }
            },
            Kind::Op(n) if n <= 11 => exists |mid: ReplaySegment, ready: ReplayState, r: NumericStatus| {
                &&& #[trigger] computed(n, &a.seg, &mid, a.vm, ready, r)
                &&& if r.0.is_err() { out == Answer::Stopped } else {
                    b.heap == a.heap && b.slots == a.slots && settled(fs, id, &mid, ready, b, out)
                }
            },
            Kind::Op(13 | 14) => exists |ready: ReplayState, r: Result<(), DataFault<BufferFault>>| {
                &&& #[trigger] buffered(code[f.pc as int].kind, bytes, &a.heap, &b.heap, a.vm, ready, r)
                &&& if r.is_err() { out == Answer::Stopped } else {
                    b.slots == a.slots && settled(fs, id, &a.seg, ready, b, out)
                }
            },
            Kind::Op(_) | Kind::Text { .. } | Kind::Call(_) => true,
            _ => b.heap == a.heap && b.slots == a.slots && settled(fs, id, &a.seg, a.vm, b, out),
        }
    }
}

/// Every run from this state returns within n more rounds, whichever
/// allowed outcome each instruction takes. A single stop refutes it.
spec fn finishes(fs: Seq<Function>, id: usize, bytes: Seq<u8>, a: LineState, n: nat,
    goal: spec_fn(LineState) -> bool) -> bool
    decreases n,
{
    forall |b: LineState, out: Answer| #[trigger] step(fs, id, bytes, a, b, out) ==> match out {
        Answer::Returned => goal(b),
        Answer::Moved => n > 0 && finishes(fs, id, bytes, b, (n-1) as nat, goal),
        Answer::Stopped => false,
    }
}

/// The facts that check_line establishes on the decoded production code.
spec fn line_code(fs: Seq<Function>, line: usize) -> bool {
    &&& valid_program(fs, PRIMITIVES@) && line < fs.len()
    &&& fs[line as int].code@.len() <= usize::MAX
    &&& fs[line as int].args == 2 && fs[line as int].slots == 2
    &&& line_steps(fs[line as int].code@)
    &&& fs[line as int].code@[21].kind == Kind::Local(Local::Get(1))
    &&& fs[line as int].code@[22].kind == Kind::Finish
}

/// The words fixed for one call. Nothing here speaks of its outcome.
pub struct LineInput {
    pub s: Seq<u8>,
    pub src: ReplayWord,
    pub start: int,
    pub heap: ReplayHeap,
    pub seg: ReplaySegment,
    pub outer: Seq<ReplayWord>,
    pub depth: usize,
    pub spare: int,
}

/// Ticks from the loop head at cursor i to the return.
spec fn cost(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if i >= s.len() { 12 } else if s[i] == 10 { 24 } else { 30 + cost(s, i+1) }
}

/// Ticks already spent in this pass before the instruction at pc.
spec fn spent(pc: int) -> int {
    if pc <= 3 { pc } else if pc == 4 { 6 } else if pc == 5 { 10 }
    else if pc <= 8 { 11 } else if pc <= 10 { pc+3 } else if pc <= 12 { pc+6 }
    else if pc == 13 { 22 } else if pc <= 16 { 23 } else if pc <= 18 { pc+7 }
    else if pc == 19 { 29 } else { 0 }
}

spec fn left(s: Seq<u8>, pc: int, i: int) -> int {
    if pc == 21 { 1 } else if pc == 22 { 0 } else { cost(s, i) - spent(pc) }
}

/// Exact operands above the caller's words at each reachable pc.
spec fn shape(s: Seq<u8>, src: u64, i: u64, pc: usize, n: int, x: Seq<ReplayWord>) -> bool {
    let eof = i == s.len();
    let lf = s[i as int] == 10;
    let one = x.len() == n+1;
    let two = x.len() == n+2;
    match pc {
        0 | 1 | 20 => x.len() == n,
        2 => one && x[n].value == i,
        3 => two && x[n].value == i && x[n+1].value == src,
        4 => two && x[n].value == i && x[n+1].value == s.len(),
        5 => one && (x[n].value != 0) == eof,
        6 => x.len() == n && eof,
        8 => x.len() == n && !eof,
        9 => one && !eof && x[n].value == src,
        10 => two && !eof && x[n].value == src && x[n+1].value == i,
        11 => one && !eof && x[n].value == s[i as int],
        12 => two && !eof && x[n].value == s[i as int] && x[n+1].value == 10,
        13 => one && !eof && (x[n].value != 0) == lf,
        14 => x.len() == n && !eof && lf,
        16 => x.len() == n && !eof && !lf,
        17 => one && !eof && !lf && x[n].value == i,
        18 => two && !eof && !lf && x[n].value == i && x[n+1].value == 1,
        19 => one && !eof && !lf && x[n].value == i+1,
        21 => x.len() == n && (eof || lf),
        22 => one && x[n].value == i && (eof || lf),
        _ => false,
    }
}

impl LineInput {
    spec fn valid(self) -> bool {
        &&& token_bytes(&self.heap, self.src.value, self.s)
        &&& 0 <= self.start <= self.s.len()
        &&& self.outer.len() <= 16129
        &&& 0 <= self.spare
    }

    spec fn on_path(self, fs: Seq<Function>, line: usize, a: LineState) -> bool {
        let f = a.vm.frame;
        let i = a.slots[1].value;
        let n = self.outer.len() as int;
        &&& arrived(fs, PRIMITIVES@, line as int, point(a.vm))
        &&& f.base == n && f.depth == self.depth && a.heap == self.heap
        &&& a.vm.stack.len() >= n && a.vm.stack.take(n) == self.outer
        &&& a.slots.len() == 2 && a.slots[0] == self.src
        &&& self.start <= i <= self.s.len()
        &&& line_limit(self.s, i as int) == line_limit(self.s, self.start)
        &&& shape(self.s, self.src.value, i, f.pc, n, a.vm.stack)
        &&& a.vm.fuel == self.spare + left(self.s, f.pc as int, i as int)
        &&& a.seg.shaped() && sound(&a.seg) && a.seg.number() + a.vm.fuel <= usize::MAX
        &&& sourced(&a.seg, a.slots[0]) && sourced(&a.seg, a.slots[1])
        &&& kept(&self.seg, &a.seg)
        &&& forall |j: int| n <= j < a.vm.stack.len() ==> #[trigger] sourced(&a.seg, a.vm.stack[j])
    }

    /// The caller finds its own words, one new word and the exact change.
    spec fn done(self, b: LineState) -> bool {
        let n = self.outer.len() as int;
        &&& b.heap == self.heap && b.vm.fuel == self.spare
        &&& b.vm.frame.base == n && b.vm.frame.depth == self.depth
        &&& b.vm.stack.len() == n+1 && b.vm.stack.take(n) == self.outer
        &&& b.vm.stack[n].value == line_limit(self.s, self.start)
        &&& b.seg.shaped() && sound(&b.seg) && b.seg.number() + b.vm.fuel <= usize::MAX
        &&& sourced(&b.seg, b.vm.stack[n])
        &&& kept(&self.seg, &b.seg)
    }
}

proof fn cost_bounds(s: Seq<u8>, i: int)
    requires 0 <= i <= s.len(),
    ensures i <= line_limit(s, i) <= s.len(),
        cost(s, i) == 30 * (line_limit(s, i) - i)
            + (if line_limit(s, i) == s.len() { 12int } else { 24int }),
        12 <= cost(s, i) <= 30 * (s.len() - i) + 12,
        i < s.len() && s[i] != 10 ==> line_limit(s, i) == line_limit(s, i+1)
            && cost(s, i) == 30 + cost(s, i+1),
        i == s.len() || s[i] == 10 ==> line_limit(s, i) == i,
    decreases s.len() - i,
{
    if i < s.len() && s[i] != 10 { cost_bounds(s, i+1); }
}

/// A sound segment cannot be refused, and its number has room to grow
/// because every expansion was paid for with at least one tick.
proof fn accepted(prev: &ReplaySegment, next: &ReplaySegment, e: Expansion, r: Receipt)
    requires prev.shaped(), sound(prev), prev.number() < usize::MAX,
        expansion::defined(e), expansion::transition(prev, next, e, r),
    ensures r is Ok, r.unwrap().1 is Some, next.number() <= prev.number() + 1,
{
    crate::audit_rules::k5_row_limit();
    match r {
        Err(f) => {
            let nodes = prev.nodes();
            let goals = prev.goals();
            let mode = prev.scalar_only();
            assert(nodes.len() > 0);
            assert forall |i: int| 0 <= i < nodes.len() implies
                #[trigger] crate::scalar_closure::accepted_row(nodes, goals, i, mode) by {
                assert(crate::business_graph::closed_row(nodes, goals, i));
            }
            assert(crate::scalar_closure::established_for(nodes, goals, mode));
            assert(false);
        },
        Ok((_, None)) => {},
        Ok((seal, Some(w))) => {
            let start = choose |start: ReplaySegment| #[trigger] expansion::ready(prev, &start,
                expansion::cost(e), Ok(seal)) && start.shaped() && expansion::emitted(&start, next, e, w);
            assert(expansion::extends(&start, next, expansion::cost(e) as int));
        },
    }
}

/// After a data step has succeeded, the pc must move. The checked code
/// supplies the target and depth, the sound segment accepts the branch.
proof fn moves(fs: Seq<Function>, id: usize, a: ReplayState, seg: &ReplaySegment,
    ready: ReplayState, b: LineState, out: Answer)
    requires valid_program(fs, PRIMITIVES@), id < fs.len(), fs[id as int].code@.len() <= usize::MAX,
        a.frame.base <= a.stack.len(), arrived(fs, PRIMITIVES@, id as int, point(a)),
        crate::procedure::prepared(fs, PRIMITIVES@, id as int, a, ready),
        settled(fs, id, seg, ready, b, out),
        seg.shaped(), sound(seg),
        ({
            let kind = fs[id as int].code@[a.frame.pc as int].kind;
            &&& decoded(kind) != crate::control::ReplayControl::Return
            &&& kind is Loop ==> a.fuel > 0
            &&& kind is If ==> a.fuel > 0 && a.stack.len() > a.frame.base
                && sourced(seg, a.stack.last()) && seg.number() < usize::MAX
        }),
    ensures ({
        let kind = fs[id as int].code@[a.frame.pc as int].kind;
        let paid = if kind is Loop || kind is If { 1int } else { 0int };
        let edge = crate::procedure::chosen(kind, ready.stack.len() > 0 && ready.stack.last().value != 0);
        &&& out == Answer::Moved
        &&& arrived(fs, PRIMITIVES@, id as int, point(b.vm))
        &&& b.vm.frame.pc == crate::control::selected_pc(a.frame.pc, edge)
        &&& b.vm.frame.base == a.frame.base && b.vm.frame.depth == a.frame.depth
        &&& b.vm.fuel + paid == ready.fuel
        &&& b.vm.stack == if kind is If { ready.stack.drop_last() } else { ready.stack }
        &&& b.seg.shaped() && sound(&b.seg)
        &&& b.seg.number() <= seg.number() + paid
        &&& kept(seg, &b.seg)
        &&& remaining(fs[id as int].code@, b.vm) < remaining(fs[id as int].code@, a)
    }),
{
    let code = fs[id as int].code@;
    let kind = code[a.frame.pc as int].kind;
    let raw = replay_control_outcome(ready.stack, ready.frame, code.len() as usize,
        ready.fuel, decoded(kind));
    let r = choose |r: Result<ReplayProgress<ReplayWord>, SealFault>| {
        &&& #[trigger] step_result(fs, id as int, ready, b.vm, r)
        &&& out == answer(r, b.vm)
        &&& match raw {
            ReplayProgress::Condition { word, .. } => exists |w: Receipt|
                #[trigger] recorded(seg, &b.seg, Expansion::Condition(word), w)
                    && r.is_err() == w.is_err(),
            _ => b.seg == *seg,
        }
    };
    dispatch_step(fs, PRIMITIVES@, id as int, a, ready, b.vm, r);
    if kind is If {
        assert(raw is Condition);
        let word = ready.stack.last();
        let w = choose |w: Receipt| #[trigger] recorded(seg, &b.seg, Expansion::Condition(word), w)
            && r.is_err() == w.is_err();
        accepted(seg, &b.seg, Expansion::Condition(word), w);
    }
    assert(r == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved));
    assert(committed::<SealFault>(fs, PRIMITIVES@, id as int, a, ready, b.vm));
    crate::procedure::committed_progress::<SealFault>(fs, PRIMITIVES@, id as int, a, ready, b.vm);
}

impl LineInput {
    proof fn local(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: LineState,
        b: LineState, out: Answer)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            step(fs, line, bytes, a, b, out),
            fs[line as int].code@[a.vm.frame.pc as int].kind is Local,
        ensures out == Answer::Moved, self.on_path(fs, line, b),
            remaining(fs[line as int].code@, b.vm) < remaining(fs[line as int].code@, a.vm),
    {
        let i = a.slots[1].value as int;
        let n = self.outer.len() as int;
        let x = a.vm.stack;
        cost_bounds(self.s, i);
        if i < self.s.len() { cost_bounds(self.s, i+1); }
        let kind = fs[line as int].code@[a.vm.frame.pc as int].kind;
        let op = match kind { Kind::Local(op) => op, _ => Local::Get(0) };
        let ready = ReplayState { frame: a.vm.frame, stack: local_stack(op, x, a.slots),
            fuel: (a.vm.fuel - 1) as usize };
        assert(local_status(op, a.slots.len(), a.vm.frame.base, x.len(), a.vm.fuel).is_ok());
        assert(crate::procedure::prepared(fs, PRIMITIVES@, line as int, a.vm, ready));
        moves(fs, line, a.vm, &a.seg, ready, b, out);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
        assert(b.vm.frame.pc == a.vm.frame.pc + 1);
        assert forall |j: int| n <= j < b.vm.stack.len() implies
            #[trigger] sourced(&b.seg, b.vm.stack[j]) by {
            if j < x.len() { assert(sourced(&a.seg, x[j])); }
        }
        if op is Set { assert(sourced(&a.seg, x[n])); }
    }

    proof fn fetch(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: LineState,
        b: LineState, out: Answer)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            step(fs, line, bytes, a, b, out),
            a.vm.frame.pc == 3 || a.vm.frame.pc == 10,
        ensures out == Answer::Moved, self.on_path(fs, line, b),
            remaining(fs[line as int].code@, b.vm) < remaining(fs[line as int].code@, a.vm),
    {
        crate::audit_rules::buffer_rows();
        let i = a.slots[1].value as int;
        let n = self.outer.len() as int;
        let x = a.vm.stack;
        cost_bounds(self.s, i);
        if i < self.s.len() { cost_bounds(self.s, i+1); }
        let kind = fs[line as int].code@[a.vm.frame.pc as int].kind;
        buffer_arity(kind);
        let (ready, r) = choose |ready: ReplayState, r: Result<(), DataFault<BufferFault>>| {
            &&& #[trigger] buffered(kind, bytes, &a.heap, &b.heap, a.vm, ready, r)
            &&& if r.is_err() { out == Answer::Stopped } else {
                b.slots == a.slots && settled(fs, line, &a.seg, ready, b, out)
            }
        };
        let v = choose |v| #[trigger] buffer_completion(kind, bytes, &a.heap, &b.heap,
            x, ready.stack, a.vm.fuel, ready.fuel, v, r);
        let take = if a.vm.frame.pc == 3 { 1int } else { 2int };
        let args = x.subrange(x.len() - take, x.len() as int);
        assert(args[0].value == self.src.value);
        if take == 2 {
            assert(args[1].value == i);
            assert(self.heap.words()[self.src.value as int]@[i] == self.s[i] as u64);
        }
        let word = if take == 1 { self.s.len() as u64 } else { self.s[i] as u64 };
        assert(b.heap == a.heap && v == returned(word));
        assert(r.is_ok());
        assert(ready.stack == x.take(x.len() - take).push(arg(word)));
        assert(crate::procedure::prepared(fs, PRIMITIVES@, line as int, a.vm, ready));
        moves(fs, line, a.vm, &a.seg, ready, b, out);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
        assert forall |j: int| n <= j < b.vm.stack.len() implies
            #[trigger] sourced(&b.seg, b.vm.stack[j]) by {
            if j < x.len() - take { assert(sourced(&a.seg, x[j])); }
        }
    }

    proof fn compute(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: LineState,
        b: LineState, out: Answer)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            step(fs, line, bytes, a, b, out),
            a.vm.frame.pc == 4 || a.vm.frame.pc == 12 || a.vm.frame.pc == 18,
        ensures out == Answer::Moved, self.on_path(fs, line, b),
            remaining(fs[line as int].code@, b.vm) < remaining(fs[line as int].code@, a.vm),
    {
        let i = a.slots[1].value as int;
        let n = self.outer.len() as int;
        let x = a.vm.stack;
        cost_bounds(self.s, i);
        if i < self.s.len() { cost_bounds(self.s, i+1); }
        let op = if a.vm.frame.pc == 18 { 0usize } else { 10usize };
        crate::audit_rules::numeric_row(op);
        assert(fs[line as int].code@[a.vm.frame.pc as int].kind == Kind::Op(op));
        let (mid, ready, r) = choose |mid: ReplaySegment, ready: ReplayState, r: NumericStatus| {
            &&& #[trigger] computed(op, &a.seg, &mid, a.vm, ready, r)
            &&& if r.0.is_err() { out == Answer::Stopped } else {
                b.heap == a.heap && b.slots == a.slots && settled(fs, line, &mid, ready, b, out)
            }
        };
        let e = operands(op, x);
        assert(sourced(&a.seg, x[n]) && sourced(&a.seg, x[n+1]));
        assert(supplied(&a.seg, e));
        let w = choose |w: Receipt| #[trigger] crate::procedure::numeric_completion(op, &a.seg, &mid,
            x, ready.stack, a.vm.fuel, ready.fuel, w, r);
        accepted(&a.seg, &mid, e, w);
        assert(r.0.is_ok());
        assert(ext_equal(x.take(x.len() - 2), x.take(n)));
        assert(crate::procedure::prepared(fs, PRIMITIVES@, line as int, a.vm, ready));
        moves(fs, line, a.vm, &mid, ready, b, out);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
        assert(b.vm.stack[n] == ready.stack.last());
    }

    proof fn control(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: LineState,
        b: LineState, out: Answer)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            step(fs, line, bytes, a, b, out),
            ({
                let kind = fs[line as int].code@[a.vm.frame.pc as int].kind;
                kind is Loop || kind is If || kind is Break || kind is End
            }),
        ensures out == Answer::Moved, self.on_path(fs, line, b),
            remaining(fs[line as int].code@, b.vm) < remaining(fs[line as int].code@, a.vm),
    {
        let i = a.slots[1].value as int;
        let n = self.outer.len() as int;
        let x = a.vm.stack;
        cost_bounds(self.s, i);
        if i < self.s.len() { cost_bounds(self.s, i+1); }
        let kind = fs[line as int].code@[a.vm.frame.pc as int].kind;
        if kind is If { assert(sourced(&a.seg, x[n])); }
        moves(fs, line, a.vm, &a.seg, a.vm, b, out);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
    }

    /// No allowed outcome of a reachable instruction is a fault.
    proof fn advance(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: LineState,
        b: LineState, out: Answer)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            step(fs, line, bytes, a, b, out), a.vm.frame.pc != 22,
        ensures out == Answer::Moved, self.on_path(fs, line, b),
            remaining(fs[line as int].code@, b.vm) < remaining(fs[line as int].code@, a.vm),
    {
        match a.vm.frame.pc {
            3 | 10 => self.fetch(fs, line, bytes, a, b, out),
            4 | 12 | 18 => self.compute(fs, line, bytes, a, b, out),
            0 | 5 | 6 | 13 | 14 | 20 => self.control(fs, line, bytes, a, b, out),
            _ => self.local(fs, line, bytes, a, b, out),
        }
    }

    proof fn leave(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: LineState,
        b: LineState, out: Answer)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            step(fs, line, bytes, a, b, out), a.vm.frame.pc == 22,
        ensures out == Answer::Returned, self.done(b),
    {
        let i = a.slots[1].value as int;
        let n = self.outer.len() as int;
        cost_bounds(self.s, i);
        assert(sourced(&a.seg, a.vm.stack[n]));
        assert(b.vm.stack[n] == a.vm.stack[n]);
    }

    spec fn goal(self) -> spec_fn(LineState) -> bool { |b: LineState| self.done(b) }

    proof fn run(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: LineState, n: nat)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            remaining(fs[line as int].code@, a.vm) <= n,
        ensures finishes(fs, line, bytes, a, n, self.goal()),
        decreases n,
    {
        assert forall |b: LineState, out: Answer| #[trigger] step(fs, line, bytes, a, b, out)
            implies match out {
                Answer::Returned => self.goal()(b),
                Answer::Moved => n > 0 && finishes(fs, line, bytes, b, (n-1) as nat, self.goal()),
                Answer::Stopped => false,
            } by {
            if a.vm.frame.pc == 22 { self.leave(fs, line, bytes, a, b, out); }
            else {
                self.advance(fs, line, bytes, a, b, out);
                self.run(fs, line, bytes, b, (n-1) as nat);
            }
        }
    }
}
}

verus! {
/// Contract of enter_function. A refusal must name its own cause.
spec fn entering(fs: Seq<Function>, caller: usize, callee: usize, a: LineState,
    child: LineState, out: Option<Result<(), crate::control::Fault>>) -> bool {
    let n = fs[callee as int].args;
    let f = a.vm.frame;
    &&& out.is_none() == (callee >= fs.len())
    &&& match out {
        None => true,
        Some(Err(crate::control::Fault::Stack)) => !crate::control::shared_call_allowed(
            caller, callee, n, f.depth, f.base, a.vm.stack.len()),
        Some(Err(crate::control::Fault::Fuel)) => a.vm.fuel < n,
        Some(Ok(())) => child.heap == a.heap && child.seg == a.seg
            && (fs[callee as int].slots <= 64 ==>
                crate::procedure::entered(fs, caller, callee, a.vm, child.vm, child.slots)),
    }
}

/// A caller about to run Call(line_end) with a byte string and a cursor
/// inside it. The fuel bound depends only on the input that is left.
spec fn calling(fs: Seq<Function>, caller: usize, line: usize, a: LineState, s: Seq<u8>) -> bool {
    let f = a.vm.frame;
    let x = a.vm.stack;
    let n = x.len();
    &&& caller < fs.len() && fs[caller as int].code@.len() <= usize::MAX
    &&& f.base <= n && arrived(fs, PRIMITIVES@, caller as int, point(a.vm))
    &&& fs[caller as int].code@[f.pc as int].kind == Kind::Call(line)
    &&& 1 <= f.depth < 128 && f.base <= (f.depth - 1) * 127
    &&& a.seg.shaped() && sound(&a.seg) && a.seg.number() + a.vm.fuel <= usize::MAX
    &&& n >= 2 && sourced(&a.seg, x[n-2]) && sourced(&a.seg, x[n-1])
    &&& token_bytes(&a.heap, x[n-2].value, s) && x[n-1].value <= s.len()
    &&& a.vm.fuel >= 30 * (s.len() - x[n-1].value) + 14
}

/// Fixed words of the call. The spare fuel is what the bytes leave over.
spec fn line_input(a: LineState, s: Seq<u8>) -> LineInput {
    let x = a.vm.stack;
    let n = x.len();
    LineInput {
        s, src: x[n-2], start: x[n-1].value as int, heap: a.heap, seg: a.seg, outer: x.take(n-2),
        depth: (a.vm.frame.depth + 1) as usize,
        spare: a.vm.fuel - 2 - cost(s, x[n-1].value as int),
    }
}

/// The caller at its next instruction, with one word for the two arguments.
spec fn came_back(a: LineState, s: Seq<u8>, b: LineState, next: ReplayState) -> bool {
    let x = a.vm.stack;
    let n = x.len();
    let p = x[n-1].value as int;
    let end = line_limit(s, p);
    &&& next.frame == crate::control::ReplayFrame { pc: next.frame.pc, ..a.vm.frame }
    &&& next.frame.pc == a.vm.frame.pc + 1
    &&& next.stack.len() == n-1 && next.stack.take(n-2) == x.take(n-2)
    &&& next.stack.last().value == end && p <= end <= s.len()
    &&& next.fuel + 2 + 30 * (end - p) + (if end == s.len() { 12int } else { 24int }) == a.vm.fuel
    &&& next.fuel + 30 * (s.len() - p) + 14 >= a.vm.fuel
    &&& b.heap == a.heap && b.seg.shaped() && sound(&b.seg)
    &&& sourced(&b.seg, next.stack.last()) && b.seg.number() + next.fuel <= usize::MAX
    &&& kept(&a.seg, &b.seg)
}

proof fn enters(fs: Seq<Function>, caller: usize, line: usize, a: LineState, s: Seq<u8>,
    child: LineState, out: Option<Result<(), crate::control::Fault>>)
    requires line_code(fs, line), calling(fs, caller, line, a, s),
        entering(fs, caller, line, a, child, out),
    ensures out == Some(Ok::<(), crate::control::Fault>(())),
        line_input(a, s).valid(), line_input(a, s).on_path(fs, line, child),
{
    let x = a.vm.stack;
    let n = x.len();
    let f = a.vm.frame;
    let p = x[n-1].value as int;
    let c = line_input(a, s);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, caller as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, caller as int, f.pc as int));
    crate::procedure::arrived_height(fs, PRIMITIVES@, caller as int, point(a.vm));
    let row = fs[caller as int].code@[f.pc as int];
    assert(crate::procedure::effect(row.kind, caller as int, fs[caller as int].slots, fs, PRIMITIVES@)
        == Some((2usize, 1usize)));
    assert(row.depth == n - f.base && 2 <= row.depth <= 128);
    assert(line < caller);
    assert(crate::control::shared_call_allowed(caller, line, 2, f.depth, f.base, n));
    match out {
        Some(Ok(u)) => { assert(u == ()); },
        Some(Err(e)) => { assert(false); },
        None => { assert(false); },
    }
    cost_bounds(s, p);
    assert((f.depth - 1) * 127 <= 126 * 127) by(nonlinear_arith) requires f.depth < 128;
    assert(child.slots[0] == x[n-2] && child.slots[1] == x[n-1]);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, line as int));
    crate::procedure::destination_arrived(fs, PRIMITIVES@, line as int, point(child.vm));
    assert(ext_equal(child.vm.stack.take(c.outer.len() as int), c.outer));
}

/// The child's return leaves the caller's own dispatch, which cannot fail.
proof fn resumes(fs: Seq<Function>, caller: usize, line: usize, a: LineState, s: Seq<u8>,
    b: LineState, next: ReplayState, r: Result<ReplayProgress<ReplayWord>, SealFault>)
    requires line_code(fs, line), calling(fs, caller, line, a, s), line_input(a, s).done(b),
        step_result(fs, caller as int, ReplayState { frame: a.vm.frame, ..b.vm }, next, r),
    ensures r == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved),
        came_back(a, s, b, next), arrived(fs, PRIMITIVES@, caller as int, point(next)),
{
    let x = a.vm.stack;
    let n = x.len();
    let ready = ReplayState { frame: a.vm.frame, ..b.vm };
    cost_bounds(s, x[n-1].value as int);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, caller as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, caller as int, a.vm.frame.pc as int));
    assert(crate::procedure::prepared(fs, PRIMITIVES@, caller as int, a.vm, ready));
    dispatch_step(fs, PRIMITIVES@, caller as int, a.vm, ready, next, r);
}

/// Every call of line_end on a byte string returns, by a bound read off
/// the input. No step before, inside or after the callee can stop it.
proof fn call_finishes(fs: Seq<Function>, caller: usize, line: usize, bytes: Seq<u8>,
    a: LineState, s: Seq<u8>)
    requires line_code(fs, line), calling(fs, caller, line, a, s),
    ensures
        forall |child: LineState, out: Option<Result<(), crate::control::Fault>>|
            #[trigger] entering(fs, caller, line, a, child, out) ==>
                out == Some(Ok::<(), crate::control::Fault>(()))
                && finishes(fs, line, bytes, child, remaining(fs[line as int].code@, child.vm),
                    line_input(a, s).goal()),
        forall |b: LineState, next: ReplayState, r: Result<ReplayProgress<ReplayWord>, SealFault>|
            line_input(a, s).done(b) && #[trigger] step_result(fs, caller as int,
                ReplayState { frame: a.vm.frame, ..b.vm }, next, r) ==>
                r == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved)
                && came_back(a, s, b, next) && arrived(fs, PRIMITIVES@, caller as int, point(next)),
{
    let c = line_input(a, s);
    assert forall |child: LineState, out: Option<Result<(), crate::control::Fault>>|
        #[trigger] entering(fs, caller, line, a, child, out) implies
            out == Some(Ok::<(), crate::control::Fault>(()))
            && finishes(fs, line, bytes, child, remaining(fs[line as int].code@, child.vm), c.goal()) by {
        enters(fs, caller, line, a, s, child, out);
        c.run(fs, line, bytes, child, remaining(fs[line as int].code@, child.vm));
    }
    assert forall |b: LineState, next: ReplayState, r: Result<ReplayProgress<ReplayWord>, SealFault>|
        c.done(b) && #[trigger] step_result(fs, caller as int,
            ReplayState { frame: a.vm.frame, ..b.vm }, next, r) implies
            r == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved)
            && came_back(a, s, b, next) && arrived(fs, PRIMITIVES@, caller as int, point(next)) by {
        resumes(fs, caller, line, a, s, b, next, r);
    }
}

/// The production parser has such a call at pc 19. check_fields supplies
/// field_sites for the decoded source of the compiler.
proof fn parse_call(fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize)
    requires valid_program(fs, PRIMITIVES@), field_sites(fs, parse, line, fields, row),
        fs[line as int].code@.len() <= usize::MAX,
    ensures line_code(fs, line), fs[parse as int].code@[19].kind == Kind::Call(line),
{
    let l = Seq::new(8, |i: int| 0u64);
    assert(dispatch(fs[parse as int].code@, l, 0, 0, false, line, fields, row));
}
}

verus! {
spec fn now(frame: ReplayFrame, stack: Seq<ReplayWord>, fuel: usize, slots: Seq<ReplayWord>,
    heap: ReplayHeap, seg: ReplaySegment) -> LineState {
    LineState { vm: ReplayState { frame, stack, fuel }, slots, heap, seg }
}

/// The host's round, built from the operations the host calls. The
/// postcondition shows that step leaves out none of their outcomes.
fn round(fs: &[Function], id: usize, bytes: &[u8], heap: &mut ReplayHeap, seg: &mut ReplaySegment,
    slots: &mut [ReplayWord], frame: &mut ReplayFrame, stack: &mut Vec<ReplayWord>, fuel: &mut usize)
    -> (out: Answer)
    requires id < fs@.len(), old(heap).valid(), old(seg).shaped(),
    ensures final(heap).valid(), final(seg).shaped(),
        step(fs@, id, bytes@, now(*old(frame), old(stack)@, *old(fuel), old(slots)@, *old(heap), *old(seg)),
            now(*final(frame), final(stack)@, *final(fuel), final(slots)@, *final(heap), *final(seg)), out),
{
    let ghost a = now(*frame, stack@, *fuel, slots@, *heap, *seg);
    let code = &fs[id].code;
    if frame.pc >= code.len() || frame.base > stack.len()
        || !crate::audit_rules::stack_matches(stack.len() - frame.base, code[frame.pc].depth) {
        return Answer::Stopped;
    }
    let kind = code[frame.pc].kind;
    let ghost mut paid: NumericStatus = (Ok(()), None);
    match kind {
        Kind::Local(_) => {
            let count = heap.buffers().len();
            let r = crate::procedure::data_step(kind, &PRIMITIVES, count, stack, slots, frame.base, fuel,
                |x: [ReplayWord; 4], n: usize| -> (r: Result<Option<ReplayWord>, ()>) { Err(()) });
            if r.is_err() { return Answer::Stopped; }
        },
        Kind::Op(13 | 14) => match crate::procedure::buffer_step(kind, bytes, heap, stack, frame.base, fuel) {
            Some(r) => {
                proof {
                    let t = ReplayState { frame: *frame, stack: stack@, fuel: *fuel };
                    let h = *heap;
                    assert(buffered(kind, bytes@, &a.heap, &h, a.vm, t, r));
                }
                if r.is_err() {
                    proof {
                        let t = ReplayState { frame: *frame, stack: stack@, fuel: *fuel };
                        let b = now(*frame, stack@, *fuel, slots@, *heap, *seg);
                        assert(b.heap == *heap);
                        assert(buffered(fs@[id as int].code@[a.vm.frame.pc as int].kind, bytes@,
                            &a.heap, &b.heap, a.vm, t, r));
                        assert(step(fs@, id, bytes@, a, b, Answer::Stopped));
                    }
                    return Answer::Stopped;
                }
            },
            None => return Answer::Stopped,
        },
        Kind::Op(0..=11) => match crate::procedure::numeric_step(kind, seg, stack, frame.base, fuel) {
            Some(r) => {
                proof {
                    paid = r;
                    let t = ReplayState { frame: *frame, stack: stack@, fuel: *fuel };
                    if let Kind::Op(n) = kind { assert(computed(n, &a.seg, seg, a.vm, t, r)); }
                }
                if r.0.is_err() { return Answer::Stopped; }
            },
            None => return Answer::Stopped,
        },
        Kind::Op(_) | Kind::Text { .. } | Kind::Call(_) => return Answer::Stopped,
        _ => {},
    }
    let ghost ready = ReplayState { frame: *frame, stack: stack@, fuel: *fuel };
    let ghost mid = *seg;
    let mut row: Result<(), SealFault> = Ok(());
    let ghost mut receipt: Receipt = Ok((None, None));
    if let Kind::If(_) = kind {
        if *fuel > 0 && frame.base < stack.len() {
            let w = seg.expand(Expansion::Condition(stack[stack.len() - 1]));
            proof { receipt = w; }
            if let Err(e) = w { row = Err(e); }
        }
    }
    let r = crate::procedure::dispatch(stack, frame, code.len(), fuel, kind,
        |w: ReplayWord| -> (o: Result<(), SealFault>) ensures o == row { row });
    let ghost b = now(*frame, stack@, *fuel, slots@, *heap, *seg);
    proof {
        assert(step_result(fs@, id as int, ready, b.vm, r));
        let raw = replay_control_outcome(ready.stack, ready.frame, code@.len() as usize,
            ready.fuel, decoded(kind));
        if raw is Condition {
            assert(recorded(&mid, &b.seg, Expansion::Condition(ready.stack.last()), receipt));
        }
        assert(settled(fs@, id, &mid, ready, b, answer(r, b.vm)));
        match kind {
            Kind::Op(n) if n <= 11 => { assert(computed(n, &a.seg, &mid, a.vm, ready, paid)); },
            Kind::Op(13 | 14) => {
                assert(buffered(kind, bytes@, &a.heap, &b.heap, a.vm, ready, Ok(())));
            },
            _ => {},
        }
    }
    match r {
        Ok(ReplayProgress::Moved) => if stack.len() - frame.base <= VALUE_LIMIT {
            Answer::Moved
        } else { Answer::Stopped },
        Ok(ReplayProgress::Returned) => Answer::Returned,
        _ => Answer::Stopped,
    }
}

/// A complete call from the caller's Call to its next instruction. The
/// result is the accepted path itself, so the statements above are not
/// vacuous. Termination is checked, not assumed.
fn call_line(fs: &[Function], caller: usize, line: usize, bytes: &[u8], heap: &mut ReplayHeap,
    seg: &mut ReplaySegment, frame: &mut ReplayFrame, stack: &mut Vec<ReplayWord>, fuel: &mut usize,
    Ghost(s): Ghost<Seq<u8>>) -> (out: Result<(), ()>)
    requires line_code(fs@, line),
        calling(fs@, caller, line, now(*old(frame), old(stack)@, *old(fuel), Seq::empty(), *old(heap), *old(seg)), s),
    ensures out.is_ok(),
        came_back(now(*old(frame), old(stack)@, *old(fuel), Seq::empty(), *old(heap), *old(seg)), s,
            now(*final(frame), final(stack)@, *final(fuel), Seq::empty(), *final(heap), *final(seg)),
            ReplayState { frame: *final(frame), stack: final(stack)@, fuel: *final(fuel) }),
        arrived(fs@, PRIMITIVES@, caller as int,
            point(ReplayState { frame: *final(frame), stack: final(stack)@, fuel: *final(fuel) })),
{
    let ghost a = now(*frame, stack@, *fuel, Seq::empty(), *heap, *seg);
    let ghost c = line_input(a, s);
    let mut array = [crate::control::literal(0); 64];
    let entry = crate::procedure::enter_function(fs, caller, line, *frame, stack, &mut array, fuel);
    proof {
        let child = match entry {
            Some(Ok(f)) => now(f, stack@, *fuel, array@.take(2), *heap, *seg),
            _ => a,
        };
        let out = match entry {
            None => None,
            Some(Ok(_)) => Some(Ok(())),
            Some(Err(e)) => Some(Err(e)),
        };
        assert(entering(fs@, caller, line, a, child, out));
        enters(fs@, caller, line, a, s, child, out);
    }
    let mut active = match entry { Some(Ok(f)) => f, _ => return Err(()) };
    let mut local = [array[0], array[1]];
    let mut more = true;
    assert(local@ =~= array@.take(2));
    while more
        invariant line_code(fs@, line), c.valid(), heap.valid(), seg.shaped(),
            more ==> c.on_path(fs@, line, now(active, stack@, *fuel, local@, *heap, *seg)),
            !more ==> c.done(now(active, stack@, *fuel, local@, *heap, *seg)),
        decreases (if more { 1int } else { 0int }), remaining(fs@[line as int].code@,
            ReplayState { frame: active, stack: stack@, fuel: *fuel }),
    {
        let ghost x = now(active, stack@, *fuel, local@, *heap, *seg);
        let left = round(fs, line, bytes, heap, seg, &mut local, &mut active, stack, fuel);
        proof {
            let y = now(active, stack@, *fuel, local@, *heap, *seg);
            if x.vm.frame.pc == 22 { c.leave(fs@, line, bytes@, x, y, left); }
            else { c.advance(fs@, line, bytes@, x, y, left); }
        }
        more = matches!(left, Answer::Moved);
    }
    let ghost b = now(active, stack@, *fuel, local@, *heap, *seg);
    let r = crate::procedure::dispatch(stack, frame, fs[caller].code.len(), fuel, fs[caller].code[frame.pc].kind,
        |w: ReplayWord| -> (o: Result<(), SealFault>) { Ok(()) });
    proof {
        resumes(fs@, caller, line, a, s, b, ReplayState { frame: *frame, stack: stack@, fuel: *fuel }, r);
    }
    match r { Ok(ReplayProgress::Moved) => Ok(()), _ => Err(()) }
}
}
