//! line_end returns on every input it can be given. No recorded run is a
//! premise here. Each step ranges over every outcome that the contracts of
//! the replay operations allow, faults included.
use super::*;
use crate::control::{local_stack, local_status, ReplayFrame};
use crate::procedure::{recorded_dispatch, remaining, operands, REPLAY_MODE};
use crate::scalar_closure::{ReplaySegment, SealFault};
use crate::scalar_closure::expansion::{self, sound, sourced, supplied, Expansion, Receipt};

verus! {
pub enum Answer { Moved, Returned, Stopped }

/// The host leaves the function on a return and reports any other result
/// except a move. It also stops when the frame outgrows its value limit.
spec fn answer(r: DispatchStatus, b: ReplayState) -> Answer {
    match r.0 {
        Ok(ReplayProgress::Moved) => if 0 <= b.stack.len() - b.frame.base <= VALUE_LIMIT {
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

/// A control instruction changes the frame, the stack, the fuel and, for
/// a condition, the K5 segment.
spec fn controlled(kind: Kind, len: usize, a: DataBoundary, b: DataBoundary, r: DispatchStatus) -> bool {
    &&& b.heap == a.heap && b.slots == a.slots && b.files == a.files && b.segment.shaped()
    &&& recorded_dispatch(a.vm.stack, a.vm.frame, len, a.vm.fuel, kind,
        b.vm.stack, b.vm.frame, b.vm.fuel, &a.segment, &b.segment, r)
}

/// One round of the host loop, from the depth check to the next pc. The
/// two branches are the postconditions of advance_operation and dispatch.
/// An instruction outside this function's code may do anything.
spec fn step(fs: Seq<Function>, id: usize, bytes: Seq<u8>, a: DataBoundary, b: DataBoundary,
    out: Answer) -> bool {
    let code = fs[id as int].code@;
    let f = a.vm.frame;
    let len = code.len() as usize;
    if f.pc >= code.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != code[f.pc as int].depth {
        out == Answer::Stopped
    } else {
        let kind = code[f.pc as int].kind;
        match kind {
            Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) =>
                exists |op: Operation, r: Option<DispatchStatus>| {
                    &&& a.applied(kind, REPLAY_MODE, bytes, b, op)
                    &&& #[trigger] a.control(kind, len, b, op, r)
                    &&& out == match r { Some(s) => answer(s, b.vm), None => Answer::Stopped }
                },
            Kind::Call(_) => true,
            _ => exists |r: DispatchStatus| #[trigger] controlled(kind, len, a, b, r)
                && out == answer(r, b.vm),
        }
    }
}

/// Every run from this state returns within n more rounds, whichever
/// allowed outcome each instruction takes. A single stop refutes it.
spec fn finishes(fs: Seq<Function>, id: usize, bytes: Seq<u8>, a: DataBoundary, n: nat,
    goal: spec_fn(DataBoundary) -> bool) -> bool
    decreases n,
{
    forall |b: DataBoundary, out: Answer| #[trigger] step(fs, id, bytes, a, b, out) ==> match out {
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

    spec fn on_path(self, fs: Seq<Function>, line: usize, a: DataBoundary) -> bool {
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
        &&& a.segment.shaped() && sound(&a.segment) && a.segment.number() + a.vm.fuel <= usize::MAX
        &&& sourced(&a.segment, a.slots[0]) && sourced(&a.segment, a.slots[1])
        &&& kept(&self.seg, &a.segment)
        &&& forall |j: int| n <= j < a.vm.stack.len() ==> #[trigger] sourced(&a.segment, a.vm.stack[j])
    }

    /// The caller finds its own words, one new word and the exact change.
    spec fn done(self, b: DataBoundary) -> bool {
        let n = self.outer.len() as int;
        &&& b.heap == self.heap && b.vm.fuel == self.spare
        &&& b.vm.frame.base == n && b.vm.frame.depth == self.depth
        &&& b.vm.stack.len() == n+1 && b.vm.stack.take(n) == self.outer
        &&& b.vm.stack[n].value == line_limit(self.s, self.start)
        &&& b.segment.shaped() && sound(&b.segment) && b.segment.number() + b.vm.fuel <= usize::MAX
        &&& sourced(&b.segment, b.vm.stack[n])
        &&& kept(&self.seg, &b.segment)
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
    requires prev.shaped(), next.shaped(), sound(prev), prev.number() < usize::MAX,
        expansion::defined(e), supplied(prev, e), expansion::transition(prev, next, e, r),
    ensures r is Ok, r.unwrap().1 is Some, next.number() <= prev.number() + 1,
        sound(next), kept(prev, next),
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
            expansion::after_reserve(prev, &start, e, seal);
            assert(expansion::extends(&start, next, expansion::cost(e) as int));
            assert forall |w: ReplayWord| #[trigger] sourced(prev, w) implies sourced(next, w) by {
                assert(sourced(&start, w));
                if w.origin.is_some() && w.origin.unwrap().0 == next.number() {
                    let i = w.origin.unwrap().1 as int;
                    assert(next.goals()[i] == start.goals()[i]);
                }
            }
        },
    }
}

/// After a data step has succeeded, the pc must move by one.
proof fn shifts(fs: Seq<Function>, id: usize, a: DataBoundary, b: DataBoundary, op: Operation,
    r: Option<DispatchStatus>)
    requires valid_program(fs, PRIMITIVES@), id < fs.len(), fs[id as int].code@.len() <= usize::MAX,
        a.vm.frame.base <= a.vm.stack.len(), arrived(fs, PRIMITIVES@, id as int, point(a.vm)),
        op.completed(),
        ({
            let kind = fs[id as int].code@[a.vm.frame.pc as int].kind;
            &&& a.control(kind, fs[id as int].code@.len() as usize, b, op, r)
            &&& crate::procedure::data_effect(kind, PRIMITIVES@, a.vm.frame.base,
                a.vm.stack, a.vm.fuel, b.vm.stack, b.vm.fuel)
        }),
    ensures r is Some, answer(r.unwrap(), b.vm) == Answer::Moved,
        arrived(fs, PRIMITIVES@, id as int, point(b.vm)),
        b.vm.frame == (ReplayFrame { pc: b.vm.frame.pc, ..a.vm.frame }),
        b.vm.frame.pc == a.vm.frame.pc + 1,
        remaining(fs[id as int].code@, b.vm) < remaining(fs[id as int].code@, a.vm),
{
    let ready = ReplayState { frame: a.vm.frame, ..b.vm };
    let s = r.unwrap().0;
    assert(step_result(fs, id as int, ready, b.vm, s));
    crate::procedure::data_transition(fs, PRIMITIVES@, id as int, a.vm, ready, b.vm, s);
    crate::procedure::committed_progress::<SealFault>(fs, PRIMITIVES@, id as int, a.vm, ready, b.vm);
    crate::procedure::arrived_height(fs, PRIMITIVES@, id as int, point(b.vm));
}

/// A control instruction other than a return must move. The checked code
/// supplies the target and depth, the sound segment accepts the branch.
proof fn moves(fs: Seq<Function>, id: usize, a: DataBoundary, b: DataBoundary, r: DispatchStatus)
    requires valid_program(fs, PRIMITIVES@), id < fs.len(), fs[id as int].code@.len() <= usize::MAX,
        a.vm.frame.base <= a.vm.stack.len(), arrived(fs, PRIMITIVES@, id as int, point(a.vm)),
        a.segment.shaped(), sound(&a.segment),
        ({
            let kind = fs[id as int].code@[a.vm.frame.pc as int].kind;
            &&& controlled(kind, fs[id as int].code@.len() as usize, a, b, r)
            &&& kind is Loop || kind is If || kind is Else || kind is End || kind is Break
            &&& kind is Loop ==> a.vm.fuel > 0
            &&& kind is If ==> a.vm.fuel > 0 && a.vm.stack.len() > a.vm.frame.base
                && sourced(&a.segment, a.vm.stack.last()) && a.segment.number() < usize::MAX
        }),
    ensures ({
        let kind = fs[id as int].code@[a.vm.frame.pc as int].kind;
        let paid = if kind is Loop || kind is If { 1int } else { 0int };
        let edge = crate::procedure::chosen(kind, a.vm.stack.len() > 0 && a.vm.stack.last().value != 0);
        &&& answer(r, b.vm) == Answer::Moved
        &&& arrived(fs, PRIMITIVES@, id as int, point(b.vm))
        &&& b.vm.frame.pc == crate::control::selected_pc(a.vm.frame.pc, edge)
        &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
        &&& b.vm.fuel + paid == a.vm.fuel
        &&& b.vm.stack == if kind is If { a.vm.stack.drop_last() } else { a.vm.stack }
        &&& sound(&b.segment) && b.segment.number() <= a.segment.number() + paid
        &&& kept(&a.segment, &b.segment)
        &&& remaining(fs[id as int].code@, b.vm) < remaining(fs[id as int].code@, a.vm)
    }),
{
    let kind = fs[id as int].code@[a.vm.frame.pc as int].kind;
    dispatch_step(fs, PRIMITIVES@, id as int, a.vm, a.vm, b.vm, r.0);
    if kind is If {
        let e = Expansion::Condition(a.vm.stack.last());
        let w: Receipt = match r.0 {
            Err(f) => Err(f),
            Ok(_) => Ok((r.1.unwrap().0, Some(r.1.unwrap().1))),
        };
        assert(expansion::transition(&a.segment, &b.segment, e, w));
        accepted(&a.segment, &b.segment, e, w);
    }
    assert(r.0 == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved));
    crate::procedure::committed_progress::<SealFault>(fs, PRIMITIVES@, id as int, a.vm, a.vm, b.vm);
    crate::procedure::arrived_height(fs, PRIMITIVES@, id as int, point(b.vm));
}

impl LineInput {
    proof fn local(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: DataBoundary,
        b: DataBoundary, out: Answer)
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
        let len = fs[line as int].code@.len() as usize;
        let what = match kind { Kind::Local(op) => op, _ => Local::Get(0) };
        let (op, r) = choose |op: Operation, r: Option<DispatchStatus>| {
            &&& a.applied(kind, REPLAY_MODE, bytes, b, op)
            &&& #[trigger] a.control(kind, len, b, op, r)
            &&& out == match r { Some(s) => answer(s, b.vm), None => Answer::Stopped }
        };
        assert(local_status(what, a.slots.len(), a.vm.frame.base, x.len(), a.vm.fuel).is_ok());
        assert(op is Intrinsic && op.completed());
        assert(b.vm.stack == local_stack(what, x, a.slots));
        shifts(fs, line, a, b, op, r);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
        assert forall |j: int| n <= j < b.vm.stack.len() implies
            #[trigger] sourced(&b.segment, b.vm.stack[j]) by {
            if j < x.len() { assert(sourced(&a.segment, x[j])); }
        }
        if what is Set { assert(sourced(&a.segment, x[n])); }
    }

    proof fn fetch(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: DataBoundary,
        b: DataBoundary, out: Answer)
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
        let len = fs[line as int].code@.len() as usize;
        buffer_arity(kind);
        let (op, r) = choose |op: Operation, r: Option<DispatchStatus>| {
            &&& a.applied(kind, REPLAY_MODE, bytes, b, op)
            &&& #[trigger] a.control(kind, len, b, op, r)
            &&& out == match r { Some(s) => answer(s, b.vm), None => Answer::Stopped }
        };
        let told = match op { Operation::Buffer(q) => q, _ => Ok(()) };
        assert(op == Operation::Buffer(told));
        let v = choose |v| #[trigger] buffer_completion(kind, bytes, &a.heap, &b.heap,
            x, b.vm.stack, a.vm.fuel, b.vm.fuel, v, told);
        let take = if a.vm.frame.pc == 3 { 1int } else { 2int };
        let args = x.subrange(x.len() - take, x.len() as int);
        assert(args[0].value == self.src.value);
        if take == 2 {
            assert(args[1].value == i);
            assert(self.heap.words()[self.src.value as int]@[i] == self.s[i] as u64);
        }
        let word = if take == 1 { self.s.len() as u64 } else { self.s[i] as u64 };
        assert(b.heap == a.heap && v == returned(word));
        assert(op.completed());
        assert(b.vm.stack == x.take(x.len() - take).push(arg(word)));
        shifts(fs, line, a, b, op, r);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
        assert forall |j: int| n <= j < b.vm.stack.len() implies
            #[trigger] sourced(&b.segment, b.vm.stack[j]) by {
            if j < x.len() - take { assert(sourced(&a.segment, x[j])); }
        }
    }

    proof fn compute(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: DataBoundary,
        b: DataBoundary, out: Answer)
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
        let which = if a.vm.frame.pc == 18 { 0usize } else { 10usize };
        crate::audit_rules::numeric_row(which);
        let kind = fs[line as int].code@[a.vm.frame.pc as int].kind;
        let len = fs[line as int].code@.len() as usize;
        assert(kind == Kind::Op(which));
        let (op, r) = choose |op: Operation, r: Option<DispatchStatus>| {
            &&& a.applied(kind, REPLAY_MODE, bytes, b, op)
            &&& #[trigger] a.control(kind, len, b, op, r)
            &&& out == match r { Some(s) => answer(s, b.vm), None => Answer::Stopped }
        };
        let told = match op { Operation::Numeric(q) => q, _ => (Ok(()), None) };
        assert(op == Operation::Numeric(told));
        let e = operands(which, x);
        assert(sourced(&a.segment, x[n]) && sourced(&a.segment, x[n+1]));
        assert(supplied(&a.segment, e));
        let w = choose |w: Receipt| #[trigger] crate::procedure::numeric_completion(which, &a.segment, &b.segment,
            x, b.vm.stack, a.vm.fuel, b.vm.fuel, w, told);
        accepted(&a.segment, &b.segment, e, w);
        assert(op.completed());
        assert(ext_equal(x.take(x.len() - 2), x.take(n)));
        shifts(fs, line, a, b, op, r);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
    }

    proof fn control(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: DataBoundary,
        b: DataBoundary, out: Answer)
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
        let len = fs[line as int].code@.len() as usize;
        if kind is If { assert(sourced(&a.segment, x[n])); }
        let r = choose |r: DispatchStatus| #[trigger] controlled(kind, len, a, b, r)
            && out == answer(r, b.vm);
        moves(fs, line, a, b, r);
        assert(ext_equal(b.vm.stack.take(n), x.take(n)));
    }

    /// No allowed outcome of a reachable instruction is a fault.
    proof fn advance(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: DataBoundary,
        b: DataBoundary, out: Answer)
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

    proof fn leave(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: DataBoundary,
        b: DataBoundary, out: Answer)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            step(fs, line, bytes, a, b, out), a.vm.frame.pc == 22,
        ensures out == Answer::Returned, self.done(b),
    {
        let i = a.slots[1].value as int;
        let n = self.outer.len() as int;
        cost_bounds(self.s, i);
        assert(sourced(&a.segment, a.vm.stack[n]));
        assert(b.vm.stack[n] == a.vm.stack[n]);
    }

    spec fn goal(self) -> spec_fn(DataBoundary) -> bool { |b: DataBoundary| self.done(b) }

    proof fn run(self, fs: Seq<Function>, line: usize, bytes: Seq<u8>, a: DataBoundary, n: nat)
        requires line_code(fs, line), self.valid(), self.on_path(fs, line, a),
            remaining(fs[line as int].code@, a.vm) <= n,
        ensures finishes(fs, line, bytes, a, n, self.goal()),
        decreases n,
    {
        assert forall |b: DataBoundary, out: Answer| #[trigger] step(fs, line, bytes, a, b, out)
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
spec fn entering(fs: Seq<Function>, caller: usize, callee: usize, a: DataBoundary,
    child: DataBoundary, out: Option<Result<(), crate::control::Fault>>) -> bool {
    let n = fs[callee as int].args;
    let f = a.vm.frame;
    &&& out.is_none() == (callee >= fs.len())
    &&& match out {
        None => true,
        Some(Err(crate::control::Fault::Stack)) => !crate::control::shared_call_allowed(
            caller, callee, n, f.depth, f.base, a.vm.stack.len()),
        Some(Err(crate::control::Fault::Fuel)) => a.vm.fuel < n,
        Some(Ok(())) => child.heap == a.heap && child.segment == a.segment
            && (fs[callee as int].slots <= 64 ==>
                crate::procedure::entered(fs, caller, callee, a.vm, child.vm, child.slots)),
    }
}

/// A caller about to run Call(line_end) with a byte string and a cursor
/// inside it. The fuel bound depends only on the input that is left.
spec fn calling(fs: Seq<Function>, caller: usize, line: usize, a: DataBoundary, s: Seq<u8>) -> bool {
    let f = a.vm.frame;
    let x = a.vm.stack;
    let n = x.len();
    &&& caller < fs.len() && fs[caller as int].code@.len() <= usize::MAX
    &&& f.base <= n && arrived(fs, PRIMITIVES@, caller as int, point(a.vm))
    &&& fs[caller as int].code@[f.pc as int].kind == Kind::Call(line)
    &&& 1 <= f.depth < 128 && f.base <= (f.depth - 1) * 127
    &&& a.segment.shaped() && sound(&a.segment) && a.segment.number() + a.vm.fuel <= usize::MAX
    &&& n >= 2 && sourced(&a.segment, x[n-2]) && sourced(&a.segment, x[n-1])
    &&& token_bytes(&a.heap, x[n-2].value, s) && x[n-1].value <= s.len()
    &&& a.vm.fuel >= 30 * (s.len() - x[n-1].value) + 14
}

/// Fixed words of the call. The spare fuel is what the bytes leave over.
spec fn line_input(a: DataBoundary, s: Seq<u8>) -> LineInput {
    let x = a.vm.stack;
    let n = x.len();
    LineInput {
        s, src: x[n-2], start: x[n-1].value as int, heap: a.heap, seg: a.segment, outer: x.take(n-2),
        depth: (a.vm.frame.depth + 1) as usize,
        spare: a.vm.fuel - 2 - cost(s, x[n-1].value as int),
    }
}

/// The caller at its next instruction, with one word for the two arguments.
spec fn came_back(a: DataBoundary, s: Seq<u8>, b: DataBoundary, next: ReplayState) -> bool {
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
    &&& b.heap == a.heap && b.segment.shaped() && sound(&b.segment)
    &&& sourced(&b.segment, next.stack.last()) && b.segment.number() + next.fuel <= usize::MAX
    &&& kept(&a.segment, &b.segment)
}

proof fn enters(fs: Seq<Function>, caller: usize, line: usize, a: DataBoundary, s: Seq<u8>,
    child: DataBoundary, out: Option<Result<(), crate::control::Fault>>)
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
proof fn resumes(fs: Seq<Function>, caller: usize, line: usize, a: DataBoundary, s: Seq<u8>,
    b: DataBoundary, next: ReplayState, r: Result<ReplayProgress<ReplayWord>, SealFault>)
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
    a: DataBoundary, s: Seq<u8>)
    requires line_code(fs, line), calling(fs, caller, line, a, s),
    ensures
        forall |child: DataBoundary, out: Option<Result<(), crate::control::Fault>>|
            #[trigger] entering(fs, caller, line, a, child, out) ==>
                out == Some(Ok::<(), crate::control::Fault>(()))
                && finishes(fs, line, bytes, child, remaining(fs[line as int].code@, child.vm),
                    line_input(a, s).goal()),
        forall |b: DataBoundary, next: ReplayState, r: Result<ReplayProgress<ReplayWord>, SealFault>|
            line_input(a, s).done(b) && #[trigger] step_result(fs, caller as int,
                ReplayState { frame: a.vm.frame, ..b.vm }, next, r) ==>
                r == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved)
                && came_back(a, s, b, next) && arrived(fs, PRIMITIVES@, caller as int, point(next)),
{
    let c = line_input(a, s);
    assert forall |child: DataBoundary, out: Option<Result<(), crate::control::Fault>>|
        #[trigger] entering(fs, caller, line, a, child, out) implies
            out == Some(Ok::<(), crate::control::Fault>(()))
            && finishes(fs, line, bytes, child, remaining(fs[line as int].code@, child.vm), c.goal()) by {
        enters(fs, caller, line, a, s, child, out);
        c.run(fs, line, bytes, child, remaining(fs[line as int].code@, child.vm));
    }
    assert forall |b: DataBoundary, next: ReplayState, r: Result<ReplayProgress<ReplayWord>, SealFault>|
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
    heap: ReplayHeap, segment: ReplaySegment, files: ReplayFiles) -> DataBoundary {
    DataBoundary { vm: ReplayState { frame, stack, fuel }, slots, heap, segment, files }
}

/// The host's round. It calls the two entries that the host calls. The
/// postcondition shows that step leaves out none of their outcomes.
fn round(fs: &[Function], id: usize, bytes: &[u8], heap: &mut ReplayHeap, seg: &mut ReplaySegment,
    files: &mut ReplayOutputs, slots: &mut [ReplayWord], frame: &mut ReplayFrame,
    stack: &mut Vec<ReplayWord>, fuel: &mut usize) -> (out: Answer)
    requires id < fs@.len(), old(heap).valid(), old(seg).shaped(),
    ensures final(heap).valid(), final(seg).shaped(),
        step(fs@, id, bytes@, now(*old(frame), old(stack)@, *old(fuel), old(slots)@, *old(heap), *old(seg), old(files).view()),
            now(*final(frame), final(stack)@, *final(fuel), final(slots)@, *final(heap), *final(seg), final(files).view()), out),
{
    let ghost a = now(*frame, stack@, *fuel, slots@, *heap, *seg, files.view());
    let code = &fs[id].code;
    if frame.pc >= code.len() || frame.base > stack.len()
        || !crate::audit_rules::stack_matches(stack.len() - frame.base, code[frame.pc].depth) {
        return Answer::Stopped;
    }
    let kind = code[frame.pc].kind;
    let status = match kind {
        Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) => {
            let (op, r) = advance_operation(kind, REPLAY_MODE, bytes, heap, seg, files, stack,
                slots, frame, code.len(), fuel);
            proof {
                let b = now(*frame, stack@, *fuel, slots@, *heap, *seg, files.view());
                assert(a.applied(kind, REPLAY_MODE, bytes@, b, op));
                assert(a.control(kind, code@.len() as usize, b, op, r));
            }
            match r { Some(s) => s, None => return Answer::Stopped }
        },
        Kind::Call(_) => return Answer::Stopped,
        _ => {
            let r = crate::procedure::dispatch(stack, frame, code.len(), fuel, kind, seg);
            proof {
                let b = now(*frame, stack@, *fuel, slots@, *heap, *seg, files.view());
                assert(controlled(kind, code@.len() as usize, a, b, r));
            }
            r
        },
    };
    match status.0 {
        Ok(ReplayProgress::Moved) => if frame.base <= stack.len() && stack.len() - frame.base <= VALUE_LIMIT {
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
    seg: &mut ReplaySegment, files: &mut ReplayOutputs, frame: &mut ReplayFrame,
    stack: &mut Vec<ReplayWord>, fuel: &mut usize, Ghost(s): Ghost<Seq<u8>>) -> (out: Result<(), ()>)
    requires line_code(fs@, line),
        calling(fs@, caller, line, now(*old(frame), old(stack)@, *old(fuel), Seq::empty(), *old(heap), *old(seg), old(files).view()), s),
    ensures out.is_ok(),
        came_back(now(*old(frame), old(stack)@, *old(fuel), Seq::empty(), *old(heap), *old(seg), old(files).view()), s,
            now(*final(frame), final(stack)@, *final(fuel), Seq::empty(), *final(heap), *final(seg), final(files).view()),
            ReplayState { frame: *final(frame), stack: final(stack)@, fuel: *final(fuel) }),
        arrived(fs@, PRIMITIVES@, caller as int,
            point(ReplayState { frame: *final(frame), stack: final(stack)@, fuel: *final(fuel) })),
{
    let ghost a = now(*frame, stack@, *fuel, Seq::empty(), *heap, *seg, files.view());
    let ghost c = line_input(a, s);
    let mut array = [crate::control::literal(0); 64];
    let entry = crate::procedure::enter_function(fs, caller, line, *frame, stack, &mut array, fuel);
    proof {
        let child = match entry {
            Some(Ok(f)) => now(f, stack@, *fuel, array@.take(2), *heap, *seg, files.view()),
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
            more ==> c.on_path(fs@, line, now(active, stack@, *fuel, local@, *heap, *seg, files.view())),
            !more ==> c.done(now(active, stack@, *fuel, local@, *heap, *seg, files.view())),
        decreases (if more { 1int } else { 0int }), remaining(fs@[line as int].code@,
            ReplayState { frame: active, stack: stack@, fuel: *fuel }),
    {
        let ghost x = now(active, stack@, *fuel, local@, *heap, *seg, files.view());
        let left = round(fs, line, bytes, heap, seg, files, &mut local, &mut active, stack, fuel);
        proof {
            let y = now(active, stack@, *fuel, local@, *heap, *seg, files.view());
            if x.vm.frame.pc == 22 { c.leave(fs@, line, bytes@, x, y, left); }
            else { c.advance(fs@, line, bytes@, x, y, left); }
        }
        more = matches!(left, Answer::Moved);
    }
    let ghost b = now(active, stack@, *fuel, local@, *heap, *seg, files.view());
    let kind = fs[caller].code[frame.pc].kind;
    let r = crate::procedure::dispatch(stack, frame, fs[caller].code.len(), fuel, kind, seg);
    proof {
        resumes(fs@, caller, line, a, s, b, ReplayState { frame: *frame, stack: stack@, fuel: *fuel }, r.0);
    }
    match r.0 { Ok(ReplayProgress::Moved) => Ok(()), _ => Err(()) }
}
}
