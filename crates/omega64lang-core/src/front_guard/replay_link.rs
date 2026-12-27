//! Every outcome that the replay entries allow is the plain step. This file
//! alone reads the contracts of advance_operation, advance_control and
//! enter_call, so a change of those entries is absorbed here.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use crate::control::{local_status, Fault, ReplayFrame};
use crate::procedure::{operands, recorded_dispatch, Operation, ReplayStart, REPLAY_MODE};
use crate::scalar_closure::{ReplaySegment, SealFault};
use crate::scalar_closure::expansion::{self, sound, sourced, supplied, Expansion, Receipt};

verus! {
pub enum Answer { Moved, Returned, Failed(ReplayWord), Stopped }

/// The host leaves the function on a return and reports any other result
/// except a move. It also stops when the frame outgrows its value limit.
pub(super) open spec fn answer(r: DispatchStatus, b: ReplayState) -> Answer {
    match r.0 {
        Ok(ReplayProgress::Moved) => if 0 <= b.stack.len() - b.frame.base <= VALUE_LIMIT {
            Answer::Moved
        } else { Answer::Stopped },
        Ok(ReplayProgress::Returned) => Answer::Returned,
        _ => Answer::Stopped,
    }
}

/// Rows may be sealed and added, but no word loses its source.
pub(super) open spec fn kept(prev: &ReplaySegment, next: &ReplaySegment) -> bool {
    forall |w: ReplayWord| #[trigger] sourced(prev, w) ==> sourced(next, w)
}

/// A control instruction changes the frame, the stack, the fuel and, for
/// a condition, the K5 segment.
pub(super) open spec fn controlled(kind: Kind, len: usize, a: DataBoundary, b: DataBoundary,
    r: DispatchStatus) -> bool {
    &&& b.heap == a.heap && b.slots == a.slots && b.files == a.files && b.segment.shaped()
    &&& recorded_dispatch(a.vm.stack, a.vm.frame, len, a.vm.fuel, kind,
        b.vm.stack, b.vm.frame, b.vm.fuel, &a.segment, &b.segment, r)
}

/// Contract of enter_call. A refusal must name its own cause.
pub(super) open spec fn entering(fs: Seq<Function>, caller: usize, callee: usize, a: DataBoundary,
    child: DataBoundary, out: Option<Result<(), Fault>>) -> bool {
    let n = fs[callee as int].args;
    let f = a.vm.frame;
    &&& out.is_none() == (callee >= fs.len())
    &&& match out {
        None => true,
        Some(Err(Fault::Stack)) => !crate::control::shared_call_allowed(
            caller, callee, n, f.depth, f.base, a.vm.stack.len()),
        Some(Err(Fault::Fuel)) => a.vm.fuel < n,
        Some(Ok(())) => child.heap == a.heap && child.segment == a.segment && child.files == a.files
            && (fs[callee as int].slots <= 64 ==>
                crate::procedure::entered(fs, caller, callee, a.vm, child.vm, child.slots)),
    }
}

/// A caller at its Call instruction, before the arguments left the stack.
pub struct Waiting { pub id: usize, pub vm: ReplayState, pub slots: Seq<ReplayWord> }

/// The active frame, the shared parts and the suspended callers.
pub struct Machine { pub id: usize, pub b: DataBoundary, pub callers: Seq<Waiting> }

pub(super) open spec fn failure(op: Operation) -> Answer {
    match op {
        Operation::Fail(crate::procedure::DataFault::Host(w)) => Answer::Failed(w),
        _ => Answer::Stopped,
    }
}

/// One round of the host loop, from the depth check to the next pc. A
/// returning callee also completes the call instruction of its caller.
pub(super) open spec fn host(fs: Seq<Function>, bytes: Seq<u8>, m: Machine, n: Machine, out: Answer)
    -> bool {
    let a = m.b;
    let code = fs[m.id as int].code@;
    let f = a.vm.frame;
    let len = code.len() as usize;
    if m.id >= fs.len() || f.pc >= code.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != code[f.pc as int].depth {
        out == Answer::Stopped
    } else {
        let kind = code[f.pc as int].kind;
        match kind {
            Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) => n.id == m.id && n.callers == m.callers
                && exists |op: Operation, r: Option<DispatchStatus>| {
                    &&& a.applied(kind, REPLAY_MODE, bytes, n.b, op)
                    &&& #[trigger] a.control(kind, len, n.b, op, r)
                    &&& out == match r { Some(s) => answer(s, n.b.vm), None => failure(op) }
                },
            Kind::Call(callee) => exists |o: Option<Result<(), Fault>>|
                #[trigger] entering(fs, m.id, callee, a, n.b, o) && if o == Some(Ok::<(), Fault>(())) {
                    out == Answer::Moved && n.id == callee
                        && n.callers == m.callers.push(Waiting { id: m.id, vm: a.vm, slots: a.slots })
                } else { out == Answer::Stopped },
            _ => exists |mid: DataBoundary, r: DispatchStatus| #[trigger] controlled(kind, len, a, mid, r)
                && if r.0 == Ok::<_, SealFault>(ReplayProgress::Returned) && m.callers.len() > 0 {
                    resumed(fs, m.callers, mid, n, out)
                } else {
                    n == (Machine { b: mid, ..m }) && out == answer(r, mid.vm)
                },
        }
    }
}

pub(super) open spec fn resumed(fs: Seq<Function>, callers: Seq<Waiting>, mid: DataBoundary,
    n: Machine, out: Answer) -> bool {
    let w = callers.last();
    let code = fs[w.id as int].code@;
    let at = DataBoundary { vm: ReplayState { frame: w.vm.frame, ..mid.vm }, slots: w.slots, ..mid };
    &&& n.id == w.id && n.callers == callers.drop_last()
    &&& exists |r: DispatchStatus| #[trigger] controlled(code[w.vm.frame.pc as int].kind,
        code.len() as usize, at, n.b, r) && out == answer(r, n.b.vm)
}

/// A sound segment cannot be refused, and its number has room to grow
/// because every expansion was paid for with at least one tick.
pub(super) proof fn accepted(prev: &ReplaySegment, next: &ReplaySegment, e: Expansion, r: Receipt)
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
pub(super) proof fn shifts(fs: Seq<Function>, id: usize, a: DataBoundary, b: DataBoundary, op: Operation,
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
{
    let ready = ReplayState { frame: a.vm.frame, ..b.vm };
    let s = r.unwrap().0;
    assert(step_result(fs, id as int, ready, b.vm, s));
    crate::procedure::data_transition(fs, PRIMITIVES@, id as int, a.vm, ready, b.vm, s);
    crate::procedure::arrived_height(fs, PRIMITIVES@, id as int, point(b.vm));
}

/// A control instruction other than a return must move. The checked code
/// supplies the target and depth, the sound segment accepts the branch.
pub(super) proof fn moves(fs: Seq<Function>, id: usize, a: DataBoundary, b: DataBoundary, r: DispatchStatus)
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
    crate::procedure::arrived_height(fs, PRIMITIVES@, id as int, point(b.vm));
}

/// Lift the word relation of the replay entries to the plain function.
proof fn computed(n: usize, a: u64, b: u64, v: u64)
    requires crate::audit_rules::word_result(n, a, b, v),
    ensures numeric(n, a, b) == Some(v),
{
    if n == 2 {
        assert(0 <= (a * b) % 0x10000000000000000 < 0x10000000000000000);
    }
}

/// eval and valid record the row that they accept. The new row refers only
/// to earlier rows of the same segment, so the segment stays sound.
proof fn row_kept(s: &ReplaySegment, t: &ReplaySegment, valid: bool, op: u64,
    x: ReplayWord, y: ReplayWord, z: ReplayWord,
    r: Result<(ReplayWord, crate::scalar_closure::RawEvent), SealFault>)
    requires s.shaped(), t.shaped(), sound(s), s.number() < usize::MAX,
        sourced(s, x), sourced(s, y), sourced(s, z),
        crate::scalar_closure::raw_transition(s, t, valid, op, x, y, z, r),
    ensures r is Ok, sound(t), kept(s, t), t.number() <= s.number() + 1, sourced(t, r.unwrap().0),
        r.unwrap().0.value == {
            let ok = crate::business_graph::row_domain(op, x.value, y.value, z.value);
            if !ok { 0u64 } else if valid { 1 } else { row_value(op, x.value, y.value, z.value) }
        },
{
    crate::audit_rules::k5_row_limit();
    if crate::business_graph::row_domain(op, x.value, y.value, z.value) {
        let nodes = s.nodes();
        let goals = s.goals();
        let mode = s.scalar_only();
        assert forall |i: int| 0 <= i < nodes.len() implies
            #[trigger] crate::scalar_closure::accepted_row(nodes, goals, i, mode) by {
            assert(crate::business_graph::closed_row(nodes, goals, i));
        }
        match r {
            Err(f) => { assert(crate::scalar_closure::established_for(nodes, goals, mode)); assert(false); },
            Ok((word, event)) => {
                let full = nodes.len() == 4096;
                let n = if full { Seq::empty() } else { nodes };
                let g = if full { Seq::empty() } else { goals };
                let i = n.len() as int;
                let node = t.nodes().last();
                let goal = t.goals().last();
                assert(t.nodes() == n.push(node) && t.goals() == g.push(goal));
                assert(crate::business_graph::replay_accepts(op, x.value, y.value, z.value, goal.out));
                assert(t.goals().take(i) =~= g);
                assert forall |w: ReplayWord| #[trigger] sourced(s, w) implies
                    crate::scalar_closure::prior_word(t.number(), g, w) && sourced(t, w) by {
                    if w.origin.is_some() && w.origin.unwrap().0 == t.number() {
                        assert(!full);
                        assert(t.goals()[w.origin.unwrap().1 as int] == g[w.origin.unwrap().1 as int]);
                    }
                }
                crate::scalar_closure::raw_premises(t.number(), op, x, y, z, t.nodes(), t.goals(), i);
                assert forall |j: int| 0 <= j < t.nodes().len() implies
                    #[trigger] crate::business_graph::closed_row(t.nodes(), t.goals(), j) by {
                    if j < i {
                        assert(crate::business_graph::closed_row(nodes, goals, j));
                        assert(t.nodes()[j] == nodes[j] && t.goals()[j] == goals[j]);
                    }
                }
            },
        }
    }
}

/// The plain operands are the words between two positions of the stack.
pub(super) open spec fn stands(x: Words, stack: Seq<ReplayWord>, base: int, n: int) -> bool
    decreases x,
{
    match x {
        Words::Empty => n == base,
        Words::Put(v, r) => base < n <= stack.len() && stack[n-1].value == v && stands(*r, stack, base, n-1),
    }
}

pub(super) open spec fn valued(slots: Seq<ReplayWord>, l: Seq<u64>) -> bool {
    slots.len() == l.len() && forall |i: int| 0 <= i < l.len() ==> (#[trigger] slots[i]).value == l[i]
}

pub(super) open spec fn covered_slots(seg: &ReplaySegment, w: Waiting) -> bool {
    forall |i: int| 0 <= i < w.slots.len() ==> sourced(seg, #[trigger] w.slots[i])
}

/// Callers below a frame that starts at base, the nearest one last.
pub(super) open spec fn resting(fs: Seq<Function>, seg: &ReplaySegment, callers: Seq<Waiting>,
    rest: Frames, stack: Seq<ReplayWord>, fuel: int, base: int, depth: int) -> bool
    decreases rest,
{
    match rest {
        Frames::Bottom => callers.len() == 0,
        Frames::Above { id, pc, x, l, rest } => callers.len() > 0 && {
            let w = callers.last();
            let f = w.vm.frame;
            &&& w.id == id && f.pc == pc && id < fs.len() && arrived(fs, PRIMITIVES@, id as int, point(w.vm))
            &&& f.base <= w.vm.stack.len() && fuel <= w.vm.fuel
            &&& match fs[id as int].code@[pc as int].kind {
                Kind::Call(c) => c < id && base + fs[c as int].args == w.vm.stack.len(),
                _ => false,
            }
            &&& stands(x, stack, f.base as int, base) && valued(w.slots, l) && covered_slots(seg, w)
            &&& f.depth == depth - 1 && 1 <= f.depth && f.base <= (depth - 2) * 127
            &&& resting(fs, seg, callers.drop_last(), *rest, stack, fuel, f.base as int, depth - 1)
        },
    }
}

/// The concrete machine and the plain state describe the same position.
pub(super) open spec fn agrees(fs: Seq<Function>, total: int, m: Machine, p: Plain) -> bool {
    let vm = m.b.vm;
    let seg = &m.b.segment;
    let h = m.b.heap;
    &&& m.id == p.id && p.id < fs.len() && vm.frame.pc == p.pc && vm.frame.depth == p.depth
    &&& arrived(fs, PRIMITIVES@, p.id as int, point(vm)) && vm.frame.base <= vm.stack.len()
    &&& 1 <= p.depth <= 128 && vm.frame.base <= (p.depth - 1) * 127
    &&& stands(p.x, vm.stack, vm.frame.base as int, vm.stack.len() as int) && valued(m.b.slots, p.l)
    &&& resting(fs, seg, m.callers, p.rest, vm.stack, vm.fuel as int, vm.frame.base as int, p.depth)
    &&& h.valid() && h.words().len() == p.h.len() && h.used() == p.used
    &&& forall |i: int| 0 <= i < p.h.len() ==> (#[trigger] h.words()[i])@ == p.h[i]
    &&& vm.fuel + p.paid == total
    &&& seg.shaped() && sound(seg) && seg.number() + vm.fuel <= usize::MAX
    &&& forall |i: int| 0 <= i < vm.stack.len() ==> sourced(seg, #[trigger] vm.stack[i])
    &&& forall |i: int| 0 <= i < m.b.slots.len() ==> sourced(seg, #[trigger] m.b.slots[i])
}

/// The production limits on ticks, handles and cells.
pub(super) open spec fn within(total: int, p: Plain) -> bool {
    p.paid <= total && p.h.len() <= 2_000_001 && p.used <= 32_000_000
}

proof fn stands_on(x: Words, s: Seq<ReplayWord>, t: Seq<ReplayWord>, base: int, n: int)
    requires stands(x, s, base, n), 0 <= base, n <= t.len(), n <= s.len(),
        forall |j: int| base <= j < n ==> #[trigger] s[j] == t[j],
    ensures stands(x, t, base, n), base <= n,
    decreases x,
{
    if let Words::Put(_, r) = x { stands_on(*r, s, t, base, n - 1); }
}

proof fn resting_on(fs: Seq<Function>, a: &ReplaySegment, b: &ReplaySegment, callers: Seq<Waiting>,
    rest: Frames, s: Seq<ReplayWord>, t: Seq<ReplayWord>, fuel: int, less: int, base: int, depth: int)
    requires resting(fs, a, callers, rest, s, fuel, base, depth), kept(a, b), less <= fuel,
        0 <= base <= s.len(), base <= t.len(), forall |j: int| 0 <= j < base ==> #[trigger] s[j] == t[j],
    ensures resting(fs, b, callers, rest, t, less, base, depth),
    decreases rest,
{
    if let Frames::Above { x, rest, .. } = rest {
        let w = callers.last();
        stands_on(x, s, t, w.vm.frame.base as int, base);
        resting_on(fs, a, b, callers.drop_last(), *rest, s, t, fuel, less, w.vm.frame.base as int, depth - 1);
    }
}

/// A data step replaced the last k operands with at most one word.
proof fn landed(fs: Seq<Function>, total: int, m: Machine, n: Machine, p: Plain, q: Plain,
    k: int, x: Words, w: Option<ReplayWord>, op: Operation, r: Option<DispatchStatus>)
    requires valid_program(fs, PRIMITIVES@), agrees(fs, total, m, p),
        fs[p.id as int].code@.len() <= usize::MAX,
        n.id == m.id && n.callers == m.callers, op.completed(),
        ({
            let kind = fs[p.id as int].code@[p.pc as int].kind;
            let s = m.b.vm.stack;
            &&& m.b.control(kind, fs[p.id as int].code@.len() as usize, n.b, op, r)
            &&& crate::procedure::data_effect(kind, PRIMITIVES@, m.b.vm.frame.base, s, m.b.vm.fuel,
                n.b.vm.stack, n.b.vm.fuel)
            &&& 0 <= k <= s.len() - m.b.vm.frame.base
            &&& stands(x, s, m.b.vm.frame.base as int, s.len() - k)
            &&& n.b.vm.stack == match w { Some(w) => s.take(s.len() - k).push(w), None => s.take(s.len() - k) }
            &&& q.x == match w { Some(w) => Words::Put(w.value, Box::new(x)), None => x }
        }),
        w is Some ==> sourced(&n.b.segment, w.unwrap()),
        q.id == p.id && q.pc == p.pc + 1 && q.rest == p.rest && q.depth == p.depth,
        q.paid - p.paid == m.b.vm.fuel - n.b.vm.fuel,
        valued(n.b.slots, q.l),
        forall |i: int| 0 <= i < n.b.slots.len() ==> sourced(&n.b.segment, #[trigger] n.b.slots[i]),
        n.b.heap.valid(), n.b.heap.words().len() == q.h.len(), n.b.heap.used() == q.used,
        forall |i: int| 0 <= i < q.h.len() ==> (#[trigger] n.b.heap.words()[i])@ == q.h[i],
        n.b.segment.shaped(), sound(&n.b.segment), kept(&m.b.segment, &n.b.segment),
        n.b.segment.number() + n.b.vm.fuel <= usize::MAX, n.b.vm.fuel <= m.b.vm.fuel,
    ensures r is Some, answer(r.unwrap(), n.b.vm) == Answer::Moved, agrees(fs, total, n, q),
{
    let s = m.b.vm.stack;
    let t = n.b.vm.stack;
    let base = m.b.vm.frame.base as int;
    shifts(fs, p.id, m.b, n.b, op, r);
    stands_on(x, s, t, base, s.len() - k);
    resting_on(fs, &m.b.segment, &n.b.segment, m.callers, p.rest, s, t, m.b.vm.fuel as int,
        n.b.vm.fuel as int, base, p.depth);
    assert forall |i: int| 0 <= i < t.len() implies sourced(&n.b.segment, #[trigger] t[i]) by {
        if i < s.len() - k { assert(sourced(&m.b.segment, s[i])); }
    }
}

/// Premises on the decoded program and on the current state.
pub(super) open spec fn poised(fs: Seq<Function>, total: int, m: Machine, p: Plain) -> bool {
    &&& valid_program(fs, PRIMITIVES@) && agrees(fs, total, m, p)
    &&& forall |i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).code@.len() <= usize::MAX
}

spec fn kind_at(fs: Seq<Function>, p: Plain) -> Kind { fs[p.id as int].code@[p.pc as int].kind }

/// A step of the data entry together with its two results.
spec fn entered_data(fs: Seq<Function>, bytes: Seq<u8>, m: Machine, n: Machine, p: Plain,
    op: Operation, r: Option<DispatchStatus>, out: Answer) -> bool {
    let kind = kind_at(fs, p);
    &&& n.id == m.id && n.callers == m.callers
    &&& m.b.applied(kind, REPLAY_MODE, bytes, n.b, op)
    &&& m.b.control(kind, fs[p.id as int].code@.len() as usize, n.b, op, r)
    &&& out == match r { Some(s) => answer(s, n.b.vm), None => failure(op) }
}

proof fn data_entry(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine, p: Plain,
    out: Answer) -> (e: (Operation, Option<DispatchStatus>))
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out),
        matches!(kind_at(fs, p), Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)),
    ensures entered_data(fs, bytes, m, n, p, e.0, e.1, out),
{
    let kind = kind_at(fs, p);
    let len = fs[p.id as int].code@.len() as usize;
    choose |op: Operation, r: Option<DispatchStatus>| {
        &&& m.b.applied(kind, REPLAY_MODE, bytes, n.b, op)
        &&& #[trigger] m.b.control(kind, len, n.b, op, r)
        &&& out == match r { Some(s) => answer(s, n.b.vm), None => failure(op) }
    }
}

proof fn local_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out), kind_at(fs, p) is Local,
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    let (op, r) = data_entry(fs, bytes, total, m, n, p, out);
    let what = match kind_at(fs, p) { Kind::Local(op) => op, _ => Local::Get(0) };
    let s = m.b.vm.stack;
    let base = m.b.vm.frame.base;
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(m.b.vm));
    reveal_with_fuel(stands, 2);
    assert(local_status(what, m.b.slots.len(), base, s.len(), m.b.vm.fuel).is_ok());
    assert(op is Intrinsic && op.completed());
    match what {
        Local::Set(i) => {
            let rest = match p.x { Words::Put(_, r) => *r, _ => Words::Empty };
            assert(s.drop_last() =~= s.take(s.len() - 1));
            assert(sourced(&m.b.segment, s.last()));
            landed(fs, total, m, n, p, q, 1, rest, None, op, r);
        },
        Local::Get(i) => {
            assert(s.take(s.len() as int) =~= s);
            assert(sourced(&m.b.segment, m.b.slots[i as int]));
            landed(fs, total, m, n, p, q, 0, p.x, Some(m.b.slots[i as int]), op, r);
        },
        Local::Push(v) => {
            assert(s.take(s.len() as int) =~= s);
            landed(fs, total, m, n, p, q, 0, p.x, Some(arg(v)), op, r);
        },
    }
}

proof fn numeric_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, i: usize, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out), kind_at(fs, p) == Kind::Op(i), i <= 11,
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    crate::audit_rules::numeric_row(i);
    let (op, r) = data_entry(fs, bytes, total, m, n, p, out);
    let s = m.b.vm.stack;
    let len = s.len() as int;
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(m.b.vm));
    reveal_with_fuel(stands, 3);
    let told = match op { Operation::Numeric(q) => q, _ => (Ok(()), None) };
    assert(op == Operation::Numeric(told));
    let e = operands(i, s);
    assert(sourced(&m.b.segment, s[len-2]) && sourced(&m.b.segment, s[len-1]));
    let w = choose |w: Receipt| #[trigger] crate::procedure::numeric_completion(i, &m.b.segment,
        &n.b.segment, s, n.b.vm.stack, m.b.vm.fuel, n.b.vm.fuel, w, told);
    accepted(&m.b.segment, &n.b.segment, e, w);
    let v = w.unwrap().1.unwrap().0;
    computed(i, s[len-2].value, s[len-1].value, v.value);
    assert(op.completed());
    let rest = match p.x {
        Words::Put(_, r) => match *r { Words::Put(_, r) => *r, _ => Words::Empty },
        _ => Words::Empty,
    };
    landed(fs, total, m, n, p, q, 2, rest, Some(v), op, r);
}

/// The heap of the next state, for the operations that keep every buffer
/// but one or add one buffer at the end.
proof fn buffer_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out),
        crate::procedure::buffer_kind(kind_at(fs, p)),
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    let kind = kind_at(fs, p);
    crate::audit_rules::buffer_rows();
    crate::buffer_rules::replay_limits();
    buffer_arity(kind);
    let (op, r) = data_entry(fs, bytes, total, m, n, p, out);
    let s = m.b.vm.stack;
    let len = s.len() as int;
    let h = m.b.heap;
    let next = n.b.heap;
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(m.b.vm));
    reveal_with_fuel(stands, 4);
    let told = match op { Operation::Buffer(q) => q, _ => Ok(()) };
    assert(op == Operation::Buffer(told));
    let (k, _, ticks) = crate::procedure::data_cost(kind, PRIMITIVES@).unwrap();
    assert(crate::procedure::can_invoke(kind, PRIMITIVES@, h.words().len() as usize,
        m.b.vm.frame.base, s, m.b.vm.fuel));
    let v = choose |v| #[trigger] buffer_completion(kind, bytes, &h, &next,
        s, n.b.vm.stack, m.b.vm.fuel, n.b.vm.fuel, v, told);
    let args = s.subrange(len - k, len);
    let (x1, x2, x3) = match p.x {
        Words::Put(_, r) => match *r {
            Words::Put(_, t) => match *t { Words::Put(_, u) => (*r, *t, *u), _ => (*r, *t, *t) },
            _ => (*r, *r, *r),
        },
        _ => (p.x, p.x, p.x),
    };
    if k >= 1 { assert(args[k-1] == s[len-1]); }
    if k >= 2 { assert(args[k-2] == s[len-2]); }
    if k >= 3 { assert(args[k-3] == s[len-3]); }
    match kind {
        Kind::Text { start, end } => {
            let part = bytes.subrange(start as int, end as int);
            assert(Seq::new(part.len(), |i: int| part[i] as u64) =~= cells(part));
            assert(v is Ok);
        },
        Kind::Op(12) => {
            let none = Seq::<u8>::empty();
            assert(Seq::new(none.len(), |i: int| none[i] as u64) =~= Seq::<u64>::empty());
            assert(v is Ok);
        },
        Kind::Op(13 | 16 | 19 | 20) => { assert(v is Ok); },
        Kind::Op(14 | 15 | 18) => {
            let c = h.words()[args[0].value as int];
            assert(c.len() == c@.len());
            assert(v is Ok);
        },
        Kind::Op(17) => {
            let c = h.words()[args[1].value as int]@;
            assert(c.take(c.len() as int) =~= c);
            assert(v is Ok);
        },
        Kind::Op(21) => {
            let d = crate::business_render::decimal(args[1].value);
            assert(Seq::new(d.len(), |i: int| d[i] as u64) =~= cells(d));
            assert(v is Ok);
        },
        _ => { assert(false); },
    }
    assert(v is Ok);
    assert(op.completed());
    let x = if k == 0 { p.x } else if k == 1 { x1 } else if k == 2 { x2 } else { x3 };
    landed(fs, total, m, n, p, q, k as int, x, v.unwrap(), op, r);
}

proof fn drop_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out), kind_at(fs, p) == Kind::Op(22),
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    crate::audit_rules::drop_row();
    let (op, r) = data_entry(fs, bytes, total, m, n, p, out);
    let s = m.b.vm.stack;
    reveal_with_fuel(stands, 2);
    let rest = match p.x { Words::Put(_, r) => *r, _ => Words::Empty };
    assert(op is Intrinsic && op.completed());
    landed(fs, total, m, n, p, q, 1, rest, None, op, r);
}

/// The program's own fail reports the word on top of the stack.
proof fn fail_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, v: u64, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out),
        p.turn(fs, bytes) == Turn::Fail(v, q), within(total, q),
    ensures out is Failed, out->Failed_0.value == v, n.b.heap == m.b.heap, q.h == p.h,
        n.b.vm.fuel + q.paid == total,
{
    let (op, r) = data_entry(fs, bytes, total, m, n, p, out);
    reveal_with_fuel(stands, 2);
    let told = match op { Operation::Fail(f) => f, _ => crate::procedure::DataFault::Frame };
    assert(op == Operation::Fail(told));
}

proof fn row_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, i: usize, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out), kind_at(fs, p) == Kind::Op(i),
        i == 25 || i == 26, p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    crate::audit_rules::raw_rows();
    let (op, r) = data_entry(fs, bytes, total, m, n, p, out);
    let s = m.b.vm.stack;
    let k = s.len() - 4;
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(m.b.vm));
    reveal_with_fuel(stands, 5);
    let told = match op { Operation::Raw(q) => q, _ => (Ok(()), None) };
    assert(op == Operation::Raw(told));
    let w = choose |w| #[trigger] crate::procedure::raw_completion(Kind::Op(i), &m.b.segment, &n.b.segment,
        s, n.b.vm.stack, m.b.vm.fuel, n.b.vm.fuel, w, told);
    row_kept(&m.b.segment, &n.b.segment, i == 26, s[k].value, s[k+1], s[k+2], s[k+3], w);
    assert(op.completed());
    let rest = match p.x {
        Words::Put(_, r) => match *r {
            Words::Put(_, r) => match *r {
                Words::Put(_, r) => match *r { Words::Put(_, r) => *r, _ => Words::Empty },
                _ => Words::Empty,
            },
            _ => Words::Empty,
        },
        _ => Words::Empty,
    };
    landed(fs, total, m, n, p, q, 4, rest, Some(w.unwrap().0), op, r);
}

proof fn control_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out),
        matches!(kind_at(fs, p), Kind::Loop | Kind::If(_) | Kind::Else(_) | Kind::Break(_) | Kind::End(_)),
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    let kind = kind_at(fs, p);
    let len = fs[p.id as int].code@.len() as usize;
    let s = m.b.vm.stack;
    let (mid, r) = choose |mid: DataBoundary, r: DispatchStatus| #[trigger] controlled(kind, len, m.b, mid, r)
        && if r.0 == Ok::<_, SealFault>(ReplayProgress::Returned) && m.callers.len() > 0 {
            resumed(fs, m.callers, mid, n, out)
        } else {
            n == (Machine { b: mid, ..m }) && out == answer(r, mid.vm)
        };
    reveal_with_fuel(stands, 2);
    if kind is If { assert(sourced(&m.b.segment, s[s.len() - 1])); }
    moves(fs, p.id, m.b, mid, r);
    assert(n.b == mid);
    let t = n.b.vm.stack;
    let base = m.b.vm.frame.base as int;
    stands_on(q.x, s, t, base, t.len() as int);
    resting_on(fs, &m.b.segment, &n.b.segment, m.callers, p.rest, s, t, m.b.vm.fuel as int,
        n.b.vm.fuel as int, base, p.depth);
    assert forall |i: int| 0 <= i < t.len() implies sourced(&n.b.segment, #[trigger] t[i]) by {
        assert(sourced(&m.b.segment, s[i]));
    }
}

/// The arguments leave the stack in source order.
proof fn topped(x: Words, k: nat, s: Seq<ReplayWord>, base: int, n: int)
    requires stands(x, s, base, n), top(x, k) is Some, 0 <= base, n <= s.len(),
    ensures ({
        let (a, rest) = top(x, k).unwrap();
        &&& a.len() == k && base <= n - k && stands(rest, s, base, n - k)
        &&& forall |i: int| 0 <= i < k ==> #[trigger] a[i] == s[n - k + i].value
    }),
    decreases k,
{
    if k > 0 {
        if let Words::Put(_, r) = x { topped(*r, (k-1) as nat, s, base, n - 1); }
    } else { stands_on(x, s, s, base, n); }
}

proof fn call_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, callee: usize, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out), kind_at(fs, p) == Kind::Call(callee),
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    let s = m.b.vm.stack;
    let f = m.b.vm.frame;
    let k = fs[callee as int].args;
    let (a, x) = top(p.x, k as nat).unwrap();
    topped(p.x, k as nat, s, f.base as int, s.len() as int);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, p.id as int));
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, callee as int));
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(m.b.vm));
    let o = choose |o: Option<Result<(), Fault>>|
        #[trigger] entering(fs, m.id, callee, m.b, n.b, o) && if o == Some(Ok::<(), Fault>(())) {
            out == Answer::Moved && n.id == callee
                && n.callers == m.callers.push(Waiting { id: m.id, vm: m.b.vm, slots: m.b.slots })
        } else { out == Answer::Stopped };
    let after = crate::procedure::Point { pc: (p.pc + 1) as usize,
        height: (s.len() - f.base - k + 1) as nat, truth: false };
    assert(k <= 64);
    crate::procedure::next_depth(fs, PRIMITIVES@, p.id as int, p.pc, false, k, 1);
    crate::procedure::destination_arrived(fs, PRIMITIVES@, p.id as int, after);
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, after);
    assert(crate::control::shared_call_allowed(p.id, callee, k, f.depth, f.base, s.len()));
    match o {
        Some(Ok(u)) => { assert(u == ()); },
        Some(Err(e)) => { assert(false); },
        None => { assert(false); },
    }
    let t = n.b.vm.stack;
    let base = n.b.vm.frame.base as int;
    crate::procedure::destination_arrived(fs, PRIMITIVES@, callee as int, point(n.b.vm));
    stands_on(x, s, t, f.base as int, base);
    resting_on(fs, &m.b.segment, &n.b.segment, m.callers, p.rest, s, t, m.b.vm.fuel as int,
        n.b.vm.fuel as int, f.base as int, p.depth);
    assert(n.callers.drop_last() =~= m.callers);
    assert(valued(n.b.slots, q.l)) by {
        assert forall |i: int| 0 <= i < q.l.len() implies (#[trigger] n.b.slots[i]).value == q.l[i] by {}
    }
    assert forall |i: int| 0 <= i < t.len() implies sourced(&n.b.segment, #[trigger] t[i]) by {
        assert(sourced(&m.b.segment, s[i]));
    }
    assert forall |i: int| 0 <= i < n.b.slots.len() implies sourced(&n.b.segment, #[trigger] n.b.slots[i]) by {
        if i < k { assert(sourced(&m.b.segment, s[base + i])); }
    }
}

proof fn back_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out),
        matches!(kind_at(fs, p), Kind::Return | Kind::Finish),
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    let kind = kind_at(fs, p);
    let len = fs[p.id as int].code@.len() as usize;
    let s = m.b.vm.stack;
    let base = m.b.vm.frame.base as int;
    let (mid, r) = choose |mid: DataBoundary, r: DispatchStatus| #[trigger] controlled(kind, len, m.b, mid, r)
        && if r.0 == Ok::<_, SealFault>(ReplayProgress::Returned) && m.callers.len() > 0 {
            resumed(fs, m.callers, mid, n, out)
        } else {
            n == (Machine { b: mid, ..m }) && out == answer(r, mid.vm)
        };
    dispatch_step(fs, PRIMITIVES@, p.id as int, m.b.vm, m.b.vm, mid.vm, r.0);
    assert(mid.vm == m.b.vm);
    let w = m.callers.last();
    let g = w.vm.frame;
    let code = fs[w.id as int].code@;
    let ready = ReplayState { frame: g, ..mid.vm };
    let at = DataBoundary { vm: ready, slots: w.slots, ..mid };
    let z = choose |z: DispatchStatus| #[trigger] controlled(code[g.pc as int].kind,
        code.len() as usize, at, n.b, z) && out == answer(z, n.b.vm);
    assert(crate::procedure::prepared(fs, PRIMITIVES@, w.id as int, w.vm, ready));
    dispatch_step(fs, PRIMITIVES@, w.id as int, w.vm, ready, n.b.vm, z.0);
    crate::procedure::arrived_height(fs, PRIMITIVES@, w.id as int, point(n.b.vm));
    let t = n.b.vm.stack;
    assert(t == s);
    reveal_with_fuel(stands, 2);
    let (x, rest) = match p.rest { Frames::Above { x, rest, .. } => (x, *rest), _ => (p.x, p.rest) };
    stands_on(x, s, t, g.base as int, base);
    resting_on(fs, &m.b.segment, &n.b.segment, m.callers.drop_last(), rest, s, t, m.b.vm.fuel as int,
        n.b.vm.fuel as int, g.base as int, p.depth - 1);
}

/// Each allowed outcome of one round agrees with the plain step.
proof fn mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    p: Plain, q: Plain, out: Answer)
    requires poised(fs, total, m, p), host(fs, bytes, m, n, out),
        p.turn(fs, bytes) == Turn::Go(q), within(total, q),
    ensures out == Answer::Moved, agrees(fs, total, n, q),
{
    match kind_at(fs, p) {
        Kind::Local(_) => local_mirrored(fs, bytes, total, m, n, p, q, out),
        Kind::Text { .. } => buffer_mirrored(fs, bytes, total, m, n, p, q, out),
        Kind::Op(i) => {
            if i <= 11 { numeric_mirrored(fs, bytes, total, m, n, p, q, i, out); }
            else if i <= 21 { buffer_mirrored(fs, bytes, total, m, n, p, q, out); }
            else if i == 22 { drop_mirrored(fs, bytes, total, m, n, p, q, out); }
            else { row_mirrored(fs, bytes, total, m, n, p, q, i, out); }
        },
        Kind::Call(c) => call_mirrored(fs, bytes, total, m, n, p, q, c, out),
        Kind::Return | Kind::Finish => back_mirrored(fs, bytes, total, m, n, p, q, out),
        _ => control_mirrored(fs, bytes, total, m, n, p, q, out),
    }
}

/// Totals never shrink, so the limits at the end cover each earlier state.
proof fn growing(fs: Seq<Function>, bytes: Seq<u8>, total: int, p: Plain, n: nat)
    requires match p.run(fs, bytes, n) { Turn::Go(q) => within(total, q), Turn::Fail(_, q) => within(total, q),
        Turn::Stuck => false },
    ensures within(total, p),
    decreases n,
{
    if n > 0 {
        if let Turn::Go(q) = p.turn(fs, bytes) { growing(fs, bytes, total, q, (n-1) as nat); }
    }
}

/// Every run from m reaches this result after n rounds or fewer, whichever
/// allowed outcome each instruction takes. A single stop refutes it.
pub(super) open spec fn surely(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: nat, o: Turn)
    -> bool
    decreases n,
{
    match o {
        Turn::Go(q) if n == 0 => agrees(fs, total, m, q),
        _ => n > 0 && forall |k: Machine, out: Answer| #[trigger] host(fs, bytes, m, k, out) ==> match out {
            Answer::Moved => surely(fs, bytes, total, k, (n-1) as nat, o),
            Answer::Failed(w) => match o {
                Turn::Fail(v, q) => w.value == v && k.b.vm.fuel + q.paid == total
                    && k.b.heap.valid() && k.b.heap.words().len() == q.h.len()
                    && forall |i: int| 0 <= i < q.h.len() ==> (#[trigger] k.b.heap.words()[i])@ == q.h[i],
                _ => false,
            },
            _ => false,
        },
    }
}

/// Buffers are host vectors, so their lengths fit a word.
pub(super) proof fn sized(fs: Seq<Function>, total: int, m: Machine, p: Plain)
    requires agrees(fs, total, m, p),
    ensures forall |i: int| 0 <= i < p.h.len() ==> (#[trigger] p.h[i]).len() <= u64::MAX,
        p.h.len() <= 2_000_001, p.used <= 32_000_000,
{
    crate::buffer_rules::replay_limits();
    assert forall |i: int| 0 <= i < p.h.len() implies (#[trigger] p.h[i]).len() <= u64::MAX by {
        let c = m.b.heap.words()[i];
        assert(c.len() == c@.len());
    }
}

/// The theorem that carries a plain run to the replay contracts. The only
/// resource premise is that the totals at the end are inside the limits.
pub(super) proof fn carried(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, p: Plain, o: Turn)
    -> (n: nat)
    requires poised(fs, total, m, p), p.leads(fs, bytes, o),
        match o { Turn::Go(q) => within(total, q), Turn::Fail(_, q) => within(total, q), Turn::Stuck => false },
    ensures surely(fs, bytes, total, m, n, o), p.run(fs, bytes, n) == o,
{
    let n = choose |n: nat| #[trigger] p.run(fs, bytes, n) == o;
    carry(fs, bytes, total, m, p, o, n);
    n
}

pub(super) proof fn carry(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, p: Plain, o: Turn, n: nat)
    requires poised(fs, total, m, p), p.run(fs, bytes, n) == o,
        match o { Turn::Go(q) => within(total, q), Turn::Fail(_, q) => within(total, q), Turn::Stuck => false },
    ensures surely(fs, bytes, total, m, n, o),
    decreases n,
{
    if n > 0 {
        assert forall |k: Machine, out: Answer| #[trigger] host(fs, bytes, m, k, out) implies match out {
            Answer::Moved => surely(fs, bytes, total, k, (n-1) as nat, o),
            Answer::Failed(w) => match o {
                Turn::Fail(v, q) => w.value == v && k.b.vm.fuel + q.paid == total
                    && k.b.heap.valid() && k.b.heap.words().len() == q.h.len()
                    && forall |i: int| 0 <= i < q.h.len() ==> (#[trigger] k.b.heap.words()[i])@ == q.h[i],
                _ => false,
            },
            _ => false,
        } by {
            match p.turn(fs, bytes) {
                Turn::Go(q) => {
                    growing(fs, bytes, total, q, (n-1) as nat);
                    mirrored(fs, bytes, total, m, k, p, q, out);
                    carry(fs, bytes, total, k, q, o, (n-1) as nat);
                },
                Turn::Fail(v, q) => { fail_mirrored(fs, bytes, total, m, k, p, q, v, out); },
                Turn::Stuck => {},
            }
        }
    }
}
}

verus! {
/// One frame as the host keeps it. The state at a call is proof data.
pub struct Active {
    pub id: usize,
    pub frame: ReplayFrame,
    pub slots: Vec<ReplayWord>,
    pub at: Ghost<ReplayState>,
}

/// Every run starts poised, so the premise on the run state is not empty.
/// carried keeps it at every later position that the plain run reaches.
pub(super) proof fn launched(fs: Seq<Function>, bytes: Seq<u8>, budget: usize, root: ReplayStart)
    -> (r: (Machine, Plain))
    requires root.initial(fs, bytes, budget),
    ensures poised(fs, budget as int, r.0, r.1), ({
        let (m, p) = r;
        &&& m.id == root.id && m.callers.len() == 0 && m.b.slots == root.slots@
        &&& m.b.vm == (ReplayState { frame: root.frame, stack: root.stack@, fuel: root.fuel })
        &&& m.b.heap == root.heap && m.b.segment == root.segment && m.b.files == root.files.view()
        &&& p.id + 1 == fs.len() && p.pc == 0 && p.x == Words::Empty && p.rest is Bottom
        &&& p.depth == 1 && p.paid == 3 && p.used == bytes.len()
        &&& p.h.len() == 4 && p.h[1] == cells(bytes) && p.h[2].len() == 0 && p.h[3].len() == 0
    }),
{
    let vm = ReplayState { frame: root.frame, stack: root.stack@, fuel: root.fuel };
    let m = Machine { id: root.id, callers: Seq::empty(), b: DataBoundary { vm, slots: root.slots@,
        heap: root.heap, segment: root.segment, files: root.files.view() } };
    let p = Plain { id: root.id, pc: 0, x: Words::Empty, l: Seq::new(64, |i: int| 0u64), rest: Frames::Bottom,
        depth: 1, h: Seq::new(4, |i: int| root.heap.words()[i]@), used: bytes.len() as int, paid: 3 };
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, root.id as int));
    crate::procedure::destination_arrived(fs, PRIMITIVES@, root.id as int, point(vm));
    assert(p.h[1] =~= cells(bytes));
    assert forall |i: int| 0 <= i < root.slots@.len() implies sourced(&root.segment, #[trigger] root.slots@[i]) by {
        assert(root.slots@[i] == (ReplayWord { value: 0, origin: None }));
    }
    (m, p)
}

spec fn waits(callers: Seq<Active>) -> Seq<Waiting> {
    Seq::new(callers.len(), |i: int| Waiting {
        id: callers[i].id, vm: callers[i].at@, slots: callers[i].slots@ })
}

spec fn rested(fs: Seq<Function>, callers: Seq<Active>) -> bool {
    forall |i: int| 0 <= i < callers.len() ==> {
        let w = #[trigger] callers[i];
        w.id < fs.len() && w.frame.pc < fs[w.id as int].code@.len() && w.at@.frame == w.frame
    }
}

spec fn machine(active: Active, callers: Seq<Active>, stack: Seq<ReplayWord>, fuel: usize,
    heap: ReplayHeap, segment: ReplaySegment, files: ReplayFiles) -> Machine {
    Machine { id: active.id, callers: waits(callers), b: DataBoundary {
        vm: ReplayState { frame: active.frame, stack, fuel }, slots: active.slots@, heap, segment, files } }
}

fn judge(r: DispatchStatus, frame: ReplayFrame, stack: &Vec<ReplayWord>, Ghost(fuel): Ghost<usize>)
    -> (out: Answer)
    ensures out == answer(r, ReplayState { frame, stack: stack@, fuel }),
{
    match r.0 {
        Ok(ReplayProgress::Moved) => if frame.base <= stack.len() && stack.len() - frame.base <= VALUE_LIMIT {
            Answer::Moved
        } else { Answer::Stopped },
        Ok(ReplayProgress::Returned) => Answer::Returned,
        _ => Answer::Stopped,
    }
}

/// The host's round over the entries that the host calls. The result shows
/// that host leaves out none of their outcomes.
fn round(fs: &[Function], bytes: &[u8], heap: &mut ReplayHeap, seg: &mut ReplaySegment,
    files: &mut ReplayOutputs, active: &mut Active, callers: &mut Vec<Active>,
    stack: &mut Vec<ReplayWord>, fuel: &mut usize) -> (out: Answer)
    requires old(heap).valid(), old(seg).shaped(), valid_program(fs@, PRIMITIVES@),
        rested(fs@, old(callers)@),
    ensures final(heap).valid(), final(seg).shaped(), rested(fs@, final(callers)@),
        host(fs@, bytes@, machine(*old(active), old(callers)@, old(stack)@, *old(fuel), *old(heap), *old(seg), old(files).view()),
            machine(*final(active), final(callers)@, final(stack)@, *final(fuel), *final(heap), *final(seg), final(files).view()), out),
{
    let ghost m = machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view());
    let id = active.id;
    if id >= fs.len() { return Answer::Stopped; }
    let code = &fs[id].code;
    let pc = active.frame.pc;
    if pc >= code.len() || active.frame.base > stack.len()
        || !crate::audit_rules::stack_matches(stack.len() - active.frame.base, code[pc].depth) {
        return Answer::Stopped;
    }
    let kind = code[pc].kind;
    match kind {
        Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) => {
            let (op, r) = advance_operation(kind, REPLAY_MODE, bytes, heap, seg, files, stack,
                active.slots.as_mut_slice(), &mut active.frame, code.len(), fuel);
            let ghost n = machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view());
            let failed = match &op {
                Operation::Fail(crate::procedure::DataFault::Host(w)) => Answer::Failed(*w),
                _ => Answer::Stopped,
            };
            assert(m.b.applied(kind, REPLAY_MODE, bytes@, n.b, op));
            assert(m.b.control(kind, code@.len() as usize, n.b, op, r));
            assert(failed == failure(op));
            match r {
                Some(s) => judge(s, active.frame, stack, Ghost(*fuel)),
                None => failed,
            }
        },
        Kind::Call(callee) => {
            let mut array = [crate::control::literal(0); 64];
            let entry = enter_call(fs, id, callee, active.frame, stack, &mut array, fuel);
            match entry {
                Some(Ok(frame)) => {
                    assert(crate::procedure::valid_function(fs@, PRIMITIVES@, callee as int));
                    let slots = first(&array, fs[callee].slots);
                    let mut caller = Active { id: callee, frame, slots, at: Ghost(m.b.vm) };
                    core::mem::swap(active, &mut caller);
                    caller.at = Ghost(m.b.vm);
                    callers.push(caller);
                    let ghost n = machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view());
                    assert(n.callers =~= m.callers.push(Waiting { id, vm: m.b.vm, slots: m.b.slots }));
                    assert(entering(fs@, id, callee, m.b, n.b, Some(Ok(()))));
                    Answer::Moved
                },
                Some(Err(e)) => {
                    let ghost n = machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view());
                    assert(entering(fs@, id, callee, m.b, n.b, Some(Err(e))));
                    Answer::Stopped
                },
                None => {
                    let ghost n = machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view());
                    assert(entering(fs@, id, callee, m.b, n.b, None));
                    Answer::Stopped
                },
            }
        },
        _ => {
            let r = advance_control(stack, &mut active.frame, code.len(), fuel, kind, seg);
            let ghost mid = machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view()).b;
            assert(controlled(kind, code@.len() as usize, m.b, mid, r));
            if let Ok(ReplayProgress::Returned) = r.0 {
                if let Some(w) = callers.pop() {
                    let ghost k = w;
                    let code = &fs[w.id].code;
                    let kind = code[w.frame.pc].kind;
                    *active = w;
                    let z = advance_control(stack, &mut active.frame, code.len(), fuel, kind, seg);
                    proof {
                        let n = machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view());
                        let c = m.callers.last();
                        assert(c == Waiting { id: k.id, vm: k.at@, slots: k.slots@ });
                        assert(n.callers =~= m.callers.drop_last());
                        let at = DataBoundary { vm: ReplayState { frame: c.vm.frame, ..mid.vm },
                            slots: c.slots, ..mid };
                        assert(controlled(kind, code@.len() as usize, at, n.b, z));
                    }
                    return judge(z, active.frame, stack, Ghost(*fuel));
                }
            }
            judge(r, active.frame, stack, Ghost(*fuel))
        },
    }
}

fn first(a: &[ReplayWord; 64], n: usize) -> (v: Vec<ReplayWord>)
    requires n <= 64,
    ensures v@ == a@.take(n as int),
{
    let mut v = Vec::new();
    let mut i = 0;
    while i < n
        invariant i <= n <= 64, v@ == a@.take(i as int),
        decreases n - i,
    {
        v.push(a[i]);
        i += 1;
        assert(v@ =~= a@.take(i as int));
    }
    v
}

/// Run the entries until the promised result. The loop is the evidence that
/// surely is not empty talk: it ends, and it ends where the plain run ends.
fn settle(fs: &[Function], bytes: &[u8], heap: &mut ReplayHeap, seg: &mut ReplaySegment,
    files: &mut ReplayOutputs, active: &mut Active, callers: &mut Vec<Active>,
    stack: &mut Vec<ReplayWord>, fuel: &mut usize, rounds: usize,
    Ghost(total): Ghost<int>, Ghost(o): Ghost<Turn>) -> (out: Answer)
    requires old(heap).valid(), old(seg).shaped(), valid_program(fs@, PRIMITIVES@),
        rested(fs@, old(callers)@),
        surely(fs@, bytes@, total, machine(*old(active), old(callers)@, old(stack)@, *old(fuel), *old(heap),
            *old(seg), old(files).view()), rounds as nat, o),
    ensures match o {
        Turn::Go(q) => out == Answer::Moved && agrees(fs@, total, machine(*final(active), final(callers)@,
            final(stack)@, *final(fuel), *final(heap), *final(seg), final(files).view()), q),
        Turn::Fail(v, q) => out is Failed && out->Failed_0.value == v,
        Turn::Stuck => false,
    },
{
    let mut left = rounds;
    while left > 0
        invariant_except_break heap.valid(), seg.shaped(), valid_program(fs@, PRIMITIVES@), rested(fs@, callers@),
            surely(fs@, bytes@, total, machine(*active, callers@, stack@, *fuel, *heap, *seg, files.view()),
                left as nat, o),
        ensures left == 0, surely(fs@, bytes@, total, machine(*active, callers@, stack@, *fuel, *heap, *seg,
            files.view()), 0, o),
        decreases left,
    {
        let out = round(fs, bytes, heap, seg, files, active, callers, stack, fuel);
        if let Answer::Failed(w) = out { return Answer::Failed(w); }
        left -= 1;
    }
    Answer::Moved
}
}
#[cfg(verus_keep_ghost)]
include!("replay_link/whole_step.rs");

verus! {
/// The host supplies the mode only to read_mode. Keep both the depth
/// check and all outcomes of advance_operation, including failed reads.
pub(super) open spec fn mode_read(fs: Seq<Function>, bytes: Seq<u8>, mode: u64, m: Machine, n: Machine, out: Answer)
    -> bool {
    let a = m.b;
    let c = fs[m.id as int].code@;
    let f = a.vm.frame;
    if m.id >= fs.len() || f.pc >= c.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != c[f.pc as int].depth {
        out == Answer::Stopped
    } else {
        let k = c[f.pc as int].kind;
        &&& n.id == m.id && n.callers == m.callers
        &&& exists |op: Operation, r: Option<DispatchStatus>| {
            &&& a.applied(k, mode, bytes, n.b, op)
            &&& #[trigger] a.control(k, c.len() as usize, n.b, op, r)
            &&& out == match r { Some(s) => answer(s, n.b.vm), None => failure(op) }
        }
    }
}

proof fn read_value(fs: Seq<Function>, bytes: Seq<u8>, mode: u64, total: int, m: Machine, n: Machine,
    p: Plain, out: Answer)
    requires poised(fs, total, m, p), mode_read(fs, bytes, mode, m, n, out),
        kind_at(fs, p) == Kind::Op(27), p.paid + 2 <= total, p.x == Words::Empty, p.depth == 1,
    ensures out == Answer::Moved, agrees(fs, total, n, Plain { pc: (p.pc + 1) as usize,
        x: Words::Put(mode, Box::new(p.x)), paid: p.paid + 2, ..p }),
{
    let k = kind_at(fs, p);
    let len = fs[m.id as int].code@.len() as usize;
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(m.b.vm));
    let (op, r) = choose |op: Operation, r: Option<DispatchStatus>| {
        &&& m.b.applied(k, mode, bytes, n.b, op)
        &&& #[trigger] m.b.control(k, len, n.b, op, r)
        &&& out == match r { Some(s) => answer(s, n.b.vm), None => failure(op) }
    };
    let s = m.b.vm.stack;
    mode_row();
    assert(s.len() == 0);
    assert(op is Intrinsic && op.completed());
    assert(ext_equal(s.take(0), s));
    let q = Plain { pc: (p.pc + 1) as usize, x: Words::Put(mode, Box::new(p.x)), paid: p.paid + 2, ..p };
    landed(fs, total, m, n, p, q, 0, p.x, Some(arg(mode)), op, r);
}

/// A comparison consumes one read and three unmodified host steps.
/// No PC or result is specified for the latter three.
pub(super) open spec fn mode_block(fs: Seq<Function>, bytes: Seq<u8>, mode: u64, v: Seq<Machine>,
    out: Seq<Answer>, i: int) -> bool {
    &&& 0 <= i && i+1 < v.len() && i < out.len()
    &&& mode_read(fs, bytes, mode, v[i], v[i+1], out[i])
    &&& out[i] == Answer::Moved ==> {
        &&& i+2 < v.len() && i+1 < out.len()
        &&& host(fs, bytes, v[i+1], v[i+2], out[i+1])
        &&& out[i+1] == Answer::Moved ==> {
            &&& i+3 < v.len() && i+2 < out.len()
            &&& host(fs, bytes, v[i+2], v[i+3], out[i+2])
            &&& out[i+2] == Answer::Moved ==> {
                &&& i+4 < v.len() && i+3 < out.len()
                &&& host(fs, bytes, v[i+3], v[i+4], out[i+3])
            }
        }
    }
}

proof fn mode_test(fs: Seq<Function>, bytes: Seq<u8>, mode: u64, total: int, v: Seq<Machine>,
    out: Seq<Answer>, i: int, p: Plain, names: usize, render: usize)
    requires main_render_code(fs, bytes, p.id, names, render), mode_block(fs, bytes, mode, v, out, i),
        poised(fs, total, v[i], p), p.depth == 1, p.x == Words::Empty, p.pc == 0 || p.pc == 8,
        p.paid + 8 <= total,
    ensures i+4 < v.len(), i+3 < out.len(), out[i] == Answer::Moved, out[i+1] == Answer::Moved, out[i+2] == Answer::Moved,
        out[i+3] == Answer::Moved,
        agrees(fs, total, v[i+4], Plain { pc: if p.pc == 0 {
            if mode == 3 { 4 } else { 8 }
        } else { if mode == 2 { 12 } else { 18 } }, paid: p.paid + 8, ..p }),
{
    let k = p.pc;
    let t = if k == 0 { 3u64 } else { 2u64 };
    let x = Words::Put(mode, Box::new(Words::Empty));
    let a = Plain { pc: (k+1) as usize, x, paid: p.paid + 2, ..p };
    let b = Plain { pc: (k+2) as usize, x: Words::Put(t, Box::new(x)), paid: p.paid + 3, ..p };
    let c = Plain { pc: (k+3) as usize, x: Words::Put((mode == t) as u64, Box::new(Words::Empty)),
        paid: p.paid + 7, ..p };
    let target = if mode == t { (k+4) as usize } else if k == 0 { 8usize } else { 18usize };
    let d = Plain { pc: target, paid: p.paid + 8, ..p };
    read_value(fs, bytes, mode, total, v[i], v[i+1], p, out[i]);
    sized(fs, total, v[i], p);
    mirrored(fs, bytes, total, v[i+1], v[i+2], a, b, out[i+1]);
    mirrored(fs, bytes, total, v[i+2], v[i+3], b, c, out[i+2]);
    mirrored(fs, bytes, total, v[i+3], v[i+4], c, d, out[i+3]);
}
}

verus! {
/// The first state is the actual state allocated for the user's text.
/// The decoded instructions refer to a separate byte sequence.
pub(super) open spec fn root_machine(root: ReplayStart) -> Machine {
    let vm = ReplayState { frame: root.frame, stack: root.stack@, fuel: root.fuel };
    Machine { id: root.id, callers: Seq::empty(), b: DataBoundary { vm, slots: root.slots@,
        heap: root.heap, segment: root.segment, files: root.files.view() } }
}

/// Supply results of the four calls per test, with no assumption on
/// whether any call advanced. Every allowed result must agree.
pub(super) proof fn launch_branch(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, budget: usize,
    root: ReplayStart, mode: u64, v: Seq<Machine>, out: Seq<Answer>, main: usize, names: usize, render: usize)
    -> (q: Plain)
    requires root.initial(fs, s, budget), main_render_code(fs, bytes, main, names, render),
        mode_block(fs, bytes, mode, v, out, 0), v[0] == root_machine(root),
        mode <= 3, if mode == 3 { budget >= 11 } else {
            budget >= 19 && (out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, mode, v, out, 4))
        },
    ensures ({
        let n = if mode == 3 { 4int } else { 8int };
        &&& n < v.len() && n <= out.len()
        &&& poised(fs, budget as int, v[n], q)
        &&& forall |i: int| 0 <= i < n ==> #[trigger] out[i] == Answer::Moved
        &&& q.id == main && q.depth == 1 && q.rest is Bottom && q.x == Words::Empty
        &&& q.pc == (if mode == 3 { 4usize } else if mode == 2 { 12 } else { 18 })
        &&& q.paid == (if mode == 3 { 11int } else { 19 }) && v[n].b.vm.fuel + q.paid == budget
        &&& q.h.len() == 4 && q.h[1] == cells(s) && q.used == s.len()
        &&& v[n].b.vm.stack.len() == 0 && v[n].b.vm.frame.pc == q.pc
        &&& v[n].b.heap.words()[1]@ == cells(s)
    }),
{
    let (m, p) = launched(fs, s, budget, root);
    assert(ext_equal(m.callers, Seq::empty()));
    assert(m == root_machine(root));
    assert(p.id == main);
    mode_test(fs, bytes, mode, budget as int, v, out, 0, p, names, render);
    let a = Plain { pc: if mode == 3 { 4 } else { 8 }, paid: 11, ..p };
    if mode == 3 { a } else {
        mode_test(fs, bytes, mode, budget as int, v, out, 4, a, names, render);
        Plain { pc: if mode == 2 { 12 } else { 18 }, paid: 19, ..a }
    }
}
}

use crate::mode_heap::{ModeHeap, covered, launch_heap};

verus! {
/// The native launch reserves both output streams even before parsing.
/// Selectors leave handle 2 empty until its first use.
pub(super) open spec fn startup_table(mode: u64, table: Seq<u8>) -> Seq<u8> {
    if mode == 1 { Seq::empty() } else { table }
}

pub(super) open spec fn loaded(mode: u64, s: Seq<u8>, table: Seq<u8>, r: &ReplayHeap, h: &ModeHeap) -> bool {
    let g = startup_table(mode, table);
    &&& r.valid() && h.valid() && h.kind() == mode && h.balanced() && covered(r, h)
    &&& r.words().len() == 6 && r.words()[1]@ == cells(s) && r.words()[2]@ == cells(g)
    &&& r.words()[3]@.len() == 0 && r.words()[4]@.len() == 0 && r.words()[5]@.len() == 0
    &&& r.used() == s.len() + g.len() && h.free() + 8 * r.used() == 256_000_000
}

// Use the allocation contract for all five openings.
proof fn slot_paid(h: &ReplayHeap, t: &ReplayHeap, s: Seq<u8>, res: Result<usize, crate::buffer_rules::HeapFault>)
    requires h.allocate_effect(t, s, res), h.words().len() <= 5, h.used() + s.len() <= 32_000_000,
    ensures res.is_ok(), res.unwrap() == h.words().len(), h.added(t, cells(s)),
{
    crate::buffer_rules::replay_limits();
    if let Err(f) = res {
        match f {
            crate::buffer_rules::HeapFault::Cells => { assert(false); },
            crate::buffer_rules::HeapFault::Handles => { assert(false); },
            crate::buffer_rules::HeapFault::Range => { assert(false); },
        }
    }
}

fn append_input(r: &mut ReplayHeap, s: &[u8])
    requires old(r).valid(), old(r).words().len() <= 5, old(r).used() + s@.len() <= 32_000_000,
    ensures final(r).valid(), old(r).added(final(r), cells(s@)),
{
    let ghost before = *r;
    let res = r.allocate(s);
    proof { slot_paid(&before, r, s@, res); }
}
/// Construct a word-for-word replay of the initial heap, before any stream
/// writes or cuts. There is no new runtime initialization path.
fn load_inputs(mode: u64, s: &[u8], table: &[u8]) -> (pair: (ReplayHeap, ModeHeap))
    requires mode <= 2, s@.len() <= 524288, table@.len() <= 524288,
    ensures loaded(mode, s@, table@, &pair.0, &pair.1),
{
    proof { crate::buffer_rules::byte_units(); crate::buffer_rules::replay_limits(); }
    let mut h = launch_heap(mode);
    let read = h.load(1, s);
    assert(read);
    let empty: &[u8] = &[];
    let g = if mode == 1 { empty } else {
        let copied = h.load(2, table);
        assert(copied);
        table
    };
    assert(ext_equal(g@, startup_table(mode, table@)));
    assert(h.words()[1]@ == cells(s@));
    assert(h.words()[2]@ == cells(g@));
    assert(h.free() + 8 * (s@.len() + g@.len()) == 256_000_000);
    let mut r = crate::buffer_rules::empty_replay_heap();
    append_input(&mut r, s);
    append_input(&mut r, g);
    append_input(&mut r, empty);
    append_input(&mut r, empty);
    append_input(&mut r, empty);
    assert(r.words().len() == 6);
    assert forall |j: int| 0 <= j < h.size() implies (#[trigger] h.words()[j])@ == r.words()[j]@ by {
        if j == 0 || j >= 3 { assert(ext_equal(h.words()[j]@, r.words()[j]@)); }
    }
    (r, h)
}
}

verus! {
/// Only the initial heap differs. The validated PC, segment, root slots,
/// original fuel and files are the ones returned by begin_replay.
pub(super) open spec fn prepared(root: ReplayStart, r: ReplayHeap) -> Machine {
    let m = root_machine(root);
    Machine { b: DataBoundary { heap: r, ..m.b }, ..m }
}

pub(super) proof fn business_branch(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, mode: u64, r: ReplayHeap, h: ModeHeap, v: Seq<Machine>, out: Seq<Answer>,
    main: usize, names: usize, render: usize) -> (q: Plain)
    requires root.initial(fs, s, 500_000_000), main_render_code(fs, bytes, main, names, render),
        mode <= 1, loaded(mode, s, table, &r, &h), mode_block(fs, bytes, mode, v, out, 0),
        v[0] == prepared(root, r),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, mode, v, out, 4),
    ensures v.len() > 8, out.len() >= 8, poised(fs, 500_000_000, v[8], q),
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        q.id == main, q.pc == 18, q.paid == 19, q.depth == 1, q.rest is Bottom, q.x == Words::Empty,
        q.h.len() == 6, q.used == s.len() + startup_table(mode, table).len(),
        forall |j: int| 0 <= j < 6 ==> #[trigger] q.h[j] == r.words()[j]@,
{
    let (m, p) = launched(fs, s, 500_000_000, root);
    assert(ext_equal(m.callers, Seq::empty()));
    assert(m == root_machine(root));
    let b = Plain { h: Seq::new(6, |j: int| r.words()[j]@), used: r.used() as int, ..p };
    assert(poised(fs, 500_000_000, v[0], b));
    mode_test(fs, bytes, mode, 500_000_000, v, out, 0, b, names, render);
    let a = Plain { pc: 8, paid: 11, ..b };
    mode_test(fs, bytes, mode, 500_000_000, v, out, 4, a, names, render);
    Plain { pc: 18, paid: 19, ..a }
}
}
#[cfg(verus_keep_ghost)]
include!("replay_link/mode_trace.rs");

mod leaf_scalars;
