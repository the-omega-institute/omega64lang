//! One statement for every instruction of every checked program: each
//! outcome that the replay contracts allow is a legal next state, the end
//! of the program, or a named hazard. No recorded run is a premise.
#![cfg(verus_keep_ghost)]
use super::*;
use crate::buffer_rules::{HANDLE_LIMIT, MEMORY_BYTES, WORD_BYTES};
use crate::control::{local_slots, local_stack, local_status, replay_control_outcome, ReplayControl, ReplayFrame};
use crate::procedure::{
    can_invoke, committed, data_cost, data_effect, decoded, entered, issued, numeric_instruction, operands,
    output_status, prepared, raw_instruction, BufferFault, BufferResult, DataFault, NumericStatus, RawStatus,
};
use crate::scalar_closure::{ReplaySegment, SealFault};
use crate::scalar_closure::expansion::{self, sound, sourced, supplied, Expansion, Receipt};

verus! {
/// Everything a step can read or change. The heaps of `at` list every
/// heap so far. The last one is live. `saved` holds the published names.
pub struct Machine {
    pub at: RowPoint,
    pub seg: ReplaySegment,
    pub saved: Seq<Seq<u64>>,
}

/// Answers of the host to the operations that leave the machine. The
/// statements below hold for every mode and every rule for saving.
pub struct Host {
    pub mode: u64,
    pub admits: spec_fn(ReplayHeap, Seq<Seq<u64>>, u64, u64) -> bool,
}

pub enum Outcome { Next, Finished, Stopped }

/// The complete list. Each entry is a fact about the state before the step.
pub enum Hazard {
    /// Less fuel than the price of the instruction.
    Fuel,
    /// Division or remainder by zero.
    Divisor,
    /// A text literal outside the program bytes.
    Text,
    /// A word used as a handle does not name a buffer.
    Handle,
    /// An offset, a cut or a slice beyond the end of its buffer.
    Range,
    /// No handle left for a new buffer.
    Handles,
    /// Fewer free cells than the instruction writes.
    Cells,
    /// The program itself reports a failure.
    Fail,
    /// The host refuses to save the file.
    Save,
    /// A call from a frame at the depth limit.
    Depth,
}

pub open spec fn capacity() -> int { (MEMORY_BYTES / WORD_BYTES) as int }

pub open spec fn data_kind(k: Kind) -> bool {
    matches!(k, Kind::Local(_) | Kind::Op(_) | Kind::Text { .. })
}

/// Fuel an instruction needs to complete.
pub open spec fn price(fs: Seq<Function>, k: Kind) -> int {
    match k {
        Kind::Call(i) => fs[i as int].args as int,
        Kind::If(_) | Kind::Loop => 1,
        _ => match data_cost(k, PRIMITIVES@) {
            Some((_, _, ticks)) => ticks as int,
            None => 0,
        },
    }
}

impl Machine {
    pub open spec fn heap(self) -> ReplayHeap { self.at.heaps.last() }

    pub open spec fn hazard(self, fs: Seq<Function>, bytes: Seq<u8>, host: Host, why: Hazard) -> bool {
        let a = self.at.active;
        let k = a.kind(fs);
        let x = a.vm.stack;
        let n = x.len() as int;
        let h = self.heap();
        let count = h.words().len();
        let free = capacity() - h.used();
        match why {
            Hazard::Fuel => a.vm.fuel < price(fs, k),
            Hazard::Divisor => matches!(k, Kind::Op(3 | 4)) && x[n-1].value == 0,
            Hazard::Text => match k {
                Kind::Text { start, end } => !(start <= end <= bytes.len()),
                _ => false,
            },
            Hazard::Handle => match k {
                Kind::Op(13) => !(0 < x[n-1].value < count),
                Kind::Op(14 | 16 | 18 | 21) => !(0 < x[n-2].value < count),
                Kind::Op(15 | 19) => !(0 < x[n-3].value < count),
                Kind::Op(17 | 20) => !(0 < x[n-2].value < count && 0 < x[n-1].value < count),
                Kind::Op(24) => !(0 < x[n-1].value < count),
                _ => false,
            },
            Hazard::Range => match k {
                Kind::Op(14) => x[n-1].value >= h.words()[x[n-2].value as int]@.len(),
                Kind::Op(15) => x[n-2].value >= h.words()[x[n-3].value as int]@.len(),
                Kind::Op(18) => x[n-1].value > h.words()[x[n-2].value as int]@.len(),
                Kind::Op(19) => x[n-2].value + x[n-1].value > h.words()[x[n-3].value as int]@.len(),
                _ => false,
            },
            Hazard::Handles => matches!(k, Kind::Text { .. } | Kind::Op(12 | 19)) && count > HANDLE_LIMIT,
            Hazard::Cells => match k {
                Kind::Text { start, end } => end - start > free,
                Kind::Op(16) => free < 1,
                Kind::Op(17) => h.words()[x[n-1].value as int]@.len() > free,
                Kind::Op(19) => x[n-1].value > free,
                Kind::Op(21) => crate::business_render::decimal(x[n-1].value).len() > free,
                _ => false,
            },
            Hazard::Fail => k == Kind::Op(23),
            Hazard::Save => k == Kind::Op(24)
                && !(host.admits)(h, self.saved, x[n-2].value, x[n-1].value),
            Hazard::Depth => k is Call && a.vm.frame.depth >= 128,
        }
    }

    pub open spec fn endangered(self, fs: Seq<Function>, bytes: Seq<u8>, host: Host) -> bool {
        exists |why: Hazard| #[trigger] self.hazard(fs, bytes, host, why)
    }
}

/// Rows may be sealed and added, but no word loses its source.
pub open spec fn kept(prev: &ReplaySegment, next: &ReplaySegment) -> bool {
    forall |w: ReplayWord| #[trigger] sourced(prev, w) ==> sourced(next, w)
}

/// Contract of ReplaySegment::expand.
pub open spec fn recorded(prev: &ReplaySegment, next: &ReplaySegment, e: Expansion, r: Receipt) -> bool {
    &&& next.shaped() && expansion::transition(prev, next, e, r)
    &&& sound(prev) && supplied(prev, e) ==> sound(next)
    &&& kept(prev, next)
}

/// Contract of numeric_step.
pub open spec fn computed(n: usize, prev: &ReplaySegment, next: &ReplaySegment,
    a: ReplayState, ready: ReplayState, r: NumericStatus) -> bool {
    &&& next.shaped()
    &&& numeric_instruction(n, prev, next, a.frame.base, a.stack, ready.stack, a.fuel, ready.fuel, r)
    &&& sound(prev) && a.stack.len() >= 2 && supplied(prev, operands(n, a.stack)) ==> sound(next)
    &&& kept(prev, next)
}

/// What the host tells data_step for the four operations left to it.
pub open spec fn reply(n: usize, host: Host, h: ReplayHeap, saved: Seq<Seq<u64>>, x: Seq<ReplayWord>)
    -> Result<Option<ReplayWord>, ()> {
    match n {
        22 => Ok(None),
        24 => if (host.admits)(h, saved, x[0].value, x[1].value) { Ok(None) } else { Err(()) },
        27 => Ok(Some(expansion::lit(host.mode))),
        _ => Err(()),
    }
}

/// Contract of data_step with that host. A refused step leaves no state
/// behind that a run could continue from.
pub open spec fn hosted(n: usize, host: Host, h: ReplayHeap, saved: Seq<Seq<u64>>,
    a: ReplayState, ready: ReplayState, ok: bool) -> bool {
    let k = Kind::Op(n);
    let x = a.stack;
    if can_invoke(k, PRIMITIVES@, h.words().len() as usize, a.frame.base, x, a.fuel) {
        let cost = data_cost(k, PRIMITIVES@).unwrap();
        let rest = x.len() - cost.0;
        let r = reply(n, host, h, saved, x.subrange(rest, x.len() as int));
        &&& ok == output_status(k, x, a.fuel, cost, r).is_ok()
        &&& ok ==> ready.fuel + cost.2 == a.fuel && ready.stack == match r {
            Ok(Some(w)) => x.take(rest).push(w),
            _ => x.take(rest),
        }
    } else { !ok }
}

/// The data part of one instruction, by the contract of the operation that
/// runs it. This is the only place that names those contracts.
pub open spec fn worked(k: Kind, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, ok: bool) -> bool {
    let p = a.at.active;
    let q = m.at.active;
    let v = p.vm;
    let w = q.vm;
    &&& m.at.callers == a.at.callers && q.id == p.id && w.frame == v.frame
    &&& buffer_kind(k) || m.at.heaps == a.at.heaps
    &&& matches!(k, Kind::Op(i) if i <= 11 || i == 25 || i == 26) || m.seg == a.seg
    &&& match k {
        Kind::Op(24) => ok ==> m.saved == a.saved.push(a.heap().words()[v.stack[v.stack.len()-2].value as int]@),
        _ => m.saved == a.saved,
    }
    &&& match k {
        Kind::Local(op) => {
            &&& ok == local_status(op, p.slots.len(), v.frame.base, v.stack.len(), v.fuel).is_ok()
            &&& ok ==> w.stack == local_stack(op, v.stack, p.slots) && w.fuel + 1 == v.fuel
                && q.slots == local_slots(op, v.stack, p.slots)
        },
        _ => q.slots == p.slots,
    }
    &&& match k {
        Kind::Text { .. } | Kind::Op(12..=21) => {
            &&& m.at.heaps == a.at.heaps.push(m.heap()) && m.heap().valid()
            &&& exists |r: Result<(), DataFault<BufferFault>>| ok == r.is_ok() && #[trigger] buffer_transition(
                k, bytes, &a.heap(), &m.heap(), v.frame.base, v.stack, w.stack, v.fuel, w.fuel, r)
        },
        Kind::Op(25 | 26) => {
            &&& m.seg.shaped()
            &&& exists |r: RawStatus| ok == r.0.is_ok() && #[trigger] raw_instruction(
                k, &a.seg, &m.seg, v.frame.base, v.stack, w.stack, v.fuel, w.fuel, r)
        },
        Kind::Op(n) => if n <= 11 {
            exists |r: NumericStatus| ok == r.0.is_ok() && #[trigger] computed(n, &a.seg, &m.seg, v, w, r)
        } else { hosted(n, host, a.heap(), a.saved, v, w, ok) },
        _ => true,
    }
}

/// Contract of dispatch, with the branch word recorded first, and the
/// host's check of the frame height after it.
pub open spec fn turned(fs: Seq<Function>, id: usize, seg: &ReplaySegment, ready: ReplayState,
    after: &ReplaySegment, b: ReplayState, out: Outcome) -> bool {
    let code = fs[id as int].code@;
    let raw = replay_control_outcome(ready.stack, ready.frame, code.len() as usize, ready.fuel,
        decoded(code[ready.frame.pc as int].kind));
    exists |r: Result<ReplayProgress<ReplayWord>, SealFault>| {
        &&& #[trigger] step_result(fs, id as int, ready, b, r)
        &&& (out is Next) == (r == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved)
            && b.stack.len() - b.frame.base <= VALUE_LIMIT)
        &&& !(out is Finished)
        &&& match raw {
            ReplayProgress::Condition { word, .. } => exists |w: Receipt|
                #[trigger] recorded(seg, after, Expansion::Condition(word), w) && r.is_err() == w.is_err(),
            _ => *after == *seg,
        }
    }
}

/// One round of the host loop. A return also runs the dispatch of the
/// caller, as the host does before it looks at another instruction.
pub open spec fn step(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, b: Machine, out: Outcome) -> bool {
    let p = a.at.active;
    let v = p.vm;
    let code = fs[p.id as int].code@;
    if p.id >= fs.len() || v.frame.pc >= code.len() || v.frame.base > v.stack.len()
        || v.stack.len() - v.frame.base != code[v.frame.pc as int].depth {
        out is Stopped
    } else {
        match code[v.frame.pc as int].kind {
            Kind::Call(i) => if i < fs.len() && v.fuel >= fs[i as int].args
                && crate::control::shared_call_allowed(p.id, i, fs[i as int].args, v.frame.depth,
                    v.frame.base, v.stack.len()) {
                out is Next && a.at.call(fs, b.at) && b.seg == a.seg && b.saved == a.saved
            } else { out is Stopped },
            Kind::Return | Kind::Finish => if v.frame.base + 1 != v.stack.len() { out is Stopped }
            else if a.at.callers.len() == 0 { out is Finished && b == a }
            else {
                let c = a.at.callers.last();
                &&& b.at.callers == a.at.callers.drop_last() && b.at.heaps == a.at.heaps && b.saved == a.saved
                &&& b.at.active.id == c.id && b.at.active.slots == c.slots
                &&& turned(fs, c.id, &a.seg, ReplayState { frame: c.vm.frame, ..v }, &b.seg, b.at.active.vm, out)
            },
            k => if data_kind(k) {
                exists |m: Machine, ok: bool| #[trigger] worked(k, bytes, host, a, m, ok)
                    && if ok { passed(fs, m, b, out) } else { out is Stopped }
            } else { passed(fs, a, b, out) },
        }
    }
}

/// Dispatch in the same frame.
pub open spec fn passed(fs: Seq<Function>, m: Machine, b: Machine, out: Outcome) -> bool {
    let q = m.at.active;
    &&& b.at.callers == m.at.callers && b.at.heaps == m.at.heaps && b.saved == m.saved
    &&& b.at.active.id == q.id && b.at.active.slots == q.slots
    &&& turned(fs, q.id, &m.seg, q.vm, &b.seg, b.at.active.vm, out)
}

/// The successful edges of a recorded run are the legal next states.
pub open spec fn follows(fs: Seq<Function>, bytes: Seq<u8>, a: Machine, b: Machine) -> bool {
    a.at.call(fs, b.at) || a.at.resume(fs, b.at)
        || exists |ready: ReplayState| #[trigger] a.at.moved(fs, bytes, b.at, ready)
}

/// The slots of a frame exist and every word in them has a source.
pub open spec fn furnished(fs: Seq<Function>, seg: &ReplaySegment, f: RowFrame) -> bool {
    &&& f.slots.len() == fs[f.id as int].slots
    &&& forall |i: int| 0 <= i < f.slots.len() ==> #[trigger] sourced(seg, f.slots[i])
}

/// The declared arity of save. The entry of a run checks it on the table.
pub open spec fn save_shape() -> bool {
    PRIMITIVES@.len() == 28 && PRIMITIVES@[24].1 == 2 && PRIMITIVES@[24].2 == 0
}

/// A property of the machine alone. `start` is the frame that a complete
/// run was entered with. It fixes the depth and the base of the root.
pub closed spec fn healthy(fs: Seq<Function>, a: Machine, start: RowFrame) -> bool {
    let p = a.at.active;
    let f = start.vm.frame;
    &&& valid_program(fs, PRIMITIVES@)
    &&& save_shape()
    &&& forall |i: int| 0 <= i < fs.len() ==> #[trigger] fs[i].code@.len() <= usize::MAX
    &&& p.linked(fs, a.at.callers, start)
    &&& 1 <= f.depth <= 128 && f.base <= 127 * (f.depth - 1)
    &&& a.at.heaps.len() > 0 && a.heap().valid()
    &&& a.seg.shaped() && sound(&a.seg) && a.seg.number() + p.vm.fuel <= usize::MAX
    &&& forall |i: int| 0 <= i < p.vm.stack.len() ==> #[trigger] sourced(&a.seg, p.vm.stack[i])
    &&& furnished(fs, &a.seg, p)
    &&& forall |i: int| 0 <= i < a.at.callers.len() ==> #[trigger] furnished(fs, &a.seg, a.at.callers[i])
}
}

verus! {
/// A sound segment cannot refuse a row while the ordinal is below the
/// remaining number range.
proof fn accepted(prev: &ReplaySegment, next: &ReplaySegment, e: Expansion, r: Receipt)
    requires prev.shaped(), sound(prev), prev.number() < usize::MAX,
        expansion::transition(prev, next, e, r),
    ensures r is Ok, r.unwrap().1 is Some == expansion::defined(e), next.number() <= prev.number() + 1,
{
    crate::audit_rules::k5_row_limit();
    match r {
        Err(f) => {
            established(prev);
            assert(false);
        },
        Ok((seal, None)) => {},
        Ok((seal, Some(w))) => {
            let start = choose |start: ReplaySegment| #[trigger] expansion::ready(prev, &start,
                expansion::cost(e), Ok(seal)) && start.shaped() && expansion::emitted(&start, next, e, w);
            assert(expansion::extends(&start, next, expansion::cost(e) as int));
        },
    }
}

proof fn established(s: &ReplaySegment)
    requires s.shaped(), sound(s), s.nodes().len() > 0,
    ensures crate::scalar_closure::established_for(s.nodes(), s.goals(), s.scalar_only()),
{
    crate::audit_rules::k5_row_limit();
    let nodes = s.nodes();
    let goals = s.goals();
    let mode = s.scalar_only();
    assert forall |i: int| 0 <= i < nodes.len() implies
        #[trigger] crate::scalar_closure::accepted_row(nodes, goals, i, mode) by {
        assert(crate::business_graph::closed_row(nodes, goals, i));
    }
}

/// Dispatch after a completed instruction cannot stop. The checked code
/// supplies the target and the height, the sound segment takes the branch.
proof fn turns(fs: Seq<Function>, id: usize, a: ReplayState, seg: &ReplaySegment,
    ready: ReplayState, after: &ReplaySegment, b: ReplayState, out: Outcome)
    requires valid_program(fs, PRIMITIVES@), id < fs.len(), fs[id as int].code@.len() <= usize::MAX,
        a.frame.base <= a.stack.len(), arrived(fs, PRIMITIVES@, id as int, point(a)),
        prepared(fs, PRIMITIVES@, id as int, a, ready), turned(fs, id, seg, ready, after, b, out),
        seg.shaped(), sound(seg), seg.number() + ready.fuel <= usize::MAX,
        ({
            let k = fs[id as int].code@[a.frame.pc as int].kind;
            &&& decoded(k) != ReplayControl::Return
            &&& k is If ==> sourced(seg, a.stack.last())
        }),
    ensures ({
        let k = fs[id as int].code@[a.frame.pc as int].kind;
        let paid = if k is Loop || k is If { 1int } else { 0int };
        if ready.fuel < paid { out is Stopped } else {
            &&& out is Next
            &&& committed::<()>(fs, PRIMITIVES@, id as int, a, ready, b)
            &&& arrived(fs, PRIMITIVES@, id as int, point(b))
            &&& b.frame.base == a.frame.base && b.frame.depth == a.frame.depth && b.frame.base <= b.stack.len()
            &&& b.fuel + paid == ready.fuel
            &&& b.stack == if k is If { ready.stack.drop_last() } else { ready.stack }
            &&& after.shaped() && sound(after) && after.number() <= seg.number() + paid
            &&& kept(seg, after)
        }
    }),
{
    let code = fs[id as int].code@;
    let k = code[a.frame.pc as int].kind;
    let raw = replay_control_outcome(ready.stack, ready.frame, code.len() as usize, ready.fuel, decoded(k));
    let r = choose |r: Result<ReplayProgress<ReplayWord>, SealFault>| {
        &&& #[trigger] step_result(fs, id as int, ready, b, r)
        &&& (out is Next) == (r == Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved)
            && b.stack.len() - b.frame.base <= VALUE_LIMIT)
        &&& !(out is Finished)
        &&& match raw {
            ReplayProgress::Condition { word, .. } => exists |w: Receipt|
                #[trigger] recorded(seg, after, Expansion::Condition(word), w) && r.is_err() == w.is_err(),
            _ => *after == *seg,
        }
    };
    dispatch_step(fs, PRIMITIVES@, id as int, a, ready, b, r);
    if raw is Condition {
        let word = ready.stack.last();
        let w = choose |w: Receipt| #[trigger] recorded(seg, after, Expansion::Condition(word), w)
            && r.is_err() == w.is_err();
        accepted(seg, after, Expansion::Condition(word), w);
    }
}
}

verus! {
/// The facts about one frame that the data lemmas below consume.
spec fn poised(fs: Seq<Function>, a: Machine) -> bool {
    let p = a.at.active;
    let v = p.vm;
    let code = fs[p.id as int].code@;
    &&& valid_program(fs, PRIMITIVES@) && p.id < fs.len() && code.len() <= usize::MAX
    &&& save_shape()
    &&& v.frame.base <= v.stack.len() < 16384 && arrived(fs, PRIMITIVES@, p.id as int, point(v))
    &&& v.stack.len() - v.frame.base == code[v.frame.pc as int].depth
    &&& p.slots.len() == fs[p.id as int].slots
    &&& a.at.heaps.len() > 0 && a.heap().valid()
    &&& a.seg.shaped() && sound(&a.seg) && a.seg.number() + v.fuel <= usize::MAX
    &&& forall |i: int| 0 <= i < v.stack.len() ==> #[trigger] sourced(&a.seg, v.stack[i])
    &&& forall |i: int| 0 <= i < p.slots.len() ==> #[trigger] sourced(&a.seg, p.slots[i])
}

/// What a completed data step leaves for the dispatch after it.
spec fn delivered(fs: Seq<Function>, a: Machine, m: Machine) -> bool {
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    &&& data_effect(a.at.active.kind(fs), PRIMITIVES@, v.frame.base, v.stack, v.fuel, w.stack, w.fuel)
    &&& m.seg.shaped() && sound(&m.seg) && kept(&a.seg, &m.seg)
    &&& m.seg.number() + w.fuel <= a.seg.number() + v.fuel
    &&& forall |i: int| 0 <= i < w.stack.len() ==> #[trigger] sourced(&m.seg, w.stack[i])
}

proof fn calm(a: Machine, fs: Seq<Function>, bytes: Seq<u8>, host: Host)
    requires !a.endangered(fs, bytes, host),
    ensures !a.hazard(fs, bytes, host, Hazard::Fuel), !a.hazard(fs, bytes, host, Hazard::Divisor),
        !a.hazard(fs, bytes, host, Hazard::Text), !a.hazard(fs, bytes, host, Hazard::Handle),
        !a.hazard(fs, bytes, host, Hazard::Range), !a.hazard(fs, bytes, host, Hazard::Handles),
        !a.hazard(fs, bytes, host, Hazard::Cells), !a.hazard(fs, bytes, host, Hazard::Fail),
        !a.hazard(fs, bytes, host, Hazard::Save), !a.hazard(fs, bytes, host, Hazard::Depth),
{}

proof fn literal_sourced(s: &ReplaySegment, w: ReplayWord)
    requires w.origin is None,
    ensures sourced(s, w),
{}

/// The local height covers the operands of a checked instruction.
proof fn supplied_height(fs: Seq<Function>, a: Machine, i: usize)
    requires poised(fs, a), a.at.active.kind(fs) == Kind::Op(i),
    ensures i < 28, PRIMITIVES@.len() == 28,
        a.at.active.vm.frame.base + PRIMITIVES@[i as int].1 <= a.at.active.vm.stack.len(),
{
    crate::audit_rules::drop_row();
}

proof fn local_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, ok: bool, op: Local)
    requires poised(fs, a), a.at.active.kind(fs) == Kind::Local(op),
        worked(Kind::Local(op), bytes, host, a, m, ok),
    ensures ok == !a.endangered(fs, bytes, host), ok ==> delivered(fs, a, m),
        ok ==> forall |i: int| 0 <= i < m.at.active.slots.len() ==> #[trigger] sourced(&m.seg, m.at.active.slots[i]),
        ok ==> m.at.active.slots.len() == a.at.active.slots.len(),
{
    let v = a.at.active.vm;
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(why is Fuel);
    } else {
        calm(a, fs, bytes, host);
        assert(v.fuel >= 1);
        assert(ok);
    }
    if ok {
        let w = m.at.active.vm;
        assert forall |i: int| 0 <= i < w.stack.len() implies #[trigger] sourced(&m.seg, w.stack[i]) by {
            if i < v.stack.len() { assert(w.stack[i] == v.stack[i]); }
            else if let Local::Get(j) = op { assert(sourced(&a.seg, a.at.active.slots[j as int])); }
        }
        if let Local::Set(j) = op { assert(sourced(&a.seg, v.stack[v.stack.len() - 1])); }
    }
}

proof fn numeric_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, ok: bool, n: usize)
    requires poised(fs, a), a.at.active.kind(fs) == Kind::Op(n), n <= 11,
        worked(Kind::Op(n), bytes, host, a, m, ok),
    ensures ok == !a.endangered(fs, bytes, host), ok ==> delivered(fs, a, m),
{
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    let x = v.stack;
    supplied_height(fs, a, n);
    crate::audit_rules::numeric_row(n);
    let r = choose |r: NumericStatus| ok == r.0.is_ok() && #[trigger] computed(n, &a.seg, &m.seg, v, w, r);
    let e = operands(n, x);
    assert(sourced(&a.seg, x[x.len()-2]) && sourced(&a.seg, x[x.len()-1]));
    assert(supplied(&a.seg, e));
    if can_invoke(Kind::Op(n), PRIMITIVES@, 0, v.frame.base, x, v.fuel) {
        let c = choose |c: Receipt| #[trigger] crate::procedure::numeric_completion(n, &a.seg, &m.seg,
            x, w.stack, v.fuel, w.fuel, c, r);
        accepted(&a.seg, &m.seg, e, c);
        if ok { assert(sourced(&m.seg, w.stack.last())); }
    }
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(why is Fuel || why is Divisor);
    } else {
        calm(a, fs, bytes, host);
        assert(v.fuel >= 4);
        assert(can_invoke(Kind::Op(n), PRIMITIVES@, 0, v.frame.base, x, v.fuel));
        assert(x.last() == x[x.len()-1]);
        assert(expansion::defined(e));
        assert(x.take(x.len() - 2).len() < 16384);
        assert(ok);
    }
    if ok {
        assert forall |i: int| 0 <= i < w.stack.len() implies #[trigger] sourced(&m.seg, w.stack[i]) by {
            if i < x.len() - 2 { assert(w.stack[i] == x[i]); assert(sourced(&a.seg, x[i])); }
            else { assert(w.stack[i] == w.stack.last()); }
        }
    }
}

/// An explicit K5 row carries its own meaning, and its references name
/// earlier rows because every operand has a source.
proof fn raw_sound(s: &ReplaySegment, t: &ReplaySegment, valid: bool, op: u64,
    x: ReplayWord, y: ReplayWord, z: ReplayWord, r: Result<(ReplayWord, crate::scalar_closure::RawEvent), SealFault>)
    requires s.shaped(), t.shaped(), sound(s), s.number() < usize::MAX,
        sourced(s, x), sourced(s, y), sourced(s, z),
        crate::scalar_closure::raw_transition(s, t, valid, op, x, y, z, r),
    ensures r is Ok, sound(t), kept(s, t), t.number() <= s.number() + 1, sourced(t, r.unwrap().0),
{
    crate::audit_rules::k5_row_limit();
    if !crate::business_graph::row_domain(op, x.value, y.value, z.value) { return; }
    if s.nodes().len() > 0 { established(s); }
    let full = s.nodes().len() == crate::audit_rules::K5_ROWS;
    let i = if full { 0int } else { s.nodes().len() as int };
    let nodes = t.nodes();
    let goals = t.goals();
    assert(nodes.len() == i + 1);
    assert(goals.take(i) == if full { Seq::empty() } else { s.goals() });
    crate::scalar_closure::raw_premises(t.number(), op, x, y, z, nodes, goals, i);
    assert(crate::business_graph::closed_row(nodes, goals, i));
    assert forall |j: int| 0 <= j < nodes.len() implies
        #[trigger] crate::business_graph::closed_row(nodes, goals, j) by {
        if j < i {
            assert(crate::business_graph::closed_row(s.nodes(), s.goals(), j));
            let n = s.nodes()[j];
            assert(nodes[j] == n);
            assert(goals[j] == s.goals()[j]);
            if n.x < j { assert(goals[n.x as int] == s.goals()[n.x as int]); }
            if n.y < j { assert(goals[n.y as int] == s.goals()[n.y as int]); }
            if n.z < j { assert(goals[n.z as int] == s.goals()[n.z as int]); }
        }
    }
    assert forall |w: ReplayWord| #[trigger] sourced(s, w) implies sourced(t, w) by {
        if w.origin.is_some() && w.origin.unwrap().0 == t.number() {
            let j = w.origin.unwrap().1 as int;
            assert(!full);
            assert(goals[j] == s.goals()[j]);
        }
    }
}

proof fn raw_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, ok: bool, n: usize)
    requires poised(fs, a), a.at.active.kind(fs) == Kind::Op(n), n == 25 || n == 26,
        worked(Kind::Op(n), bytes, host, a, m, ok),
    ensures ok == !a.endangered(fs, bytes, host), ok ==> delivered(fs, a, m),
{
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    let x = v.stack;
    let k = Kind::Op(n);
    supplied_height(fs, a, n);
    crate::audit_rules::raw_rows();
    let r = choose |r: RawStatus| ok == r.0.is_ok() && #[trigger] raw_instruction(
        k, &a.seg, &m.seg, v.frame.base, x, w.stack, v.fuel, w.fuel, r);
    let i = x.len() - 4;
    if can_invoke(k, PRIMITIVES@, 0, v.frame.base, x, v.fuel) {
        let c = choose |c: Result<(ReplayWord, crate::scalar_closure::RawEvent), SealFault>|
            #[trigger] crate::procedure::raw_completion(k, &a.seg, &m.seg, x, w.stack, v.fuel, w.fuel, c, r);
        assert(sourced(&a.seg, x[i+1]) && sourced(&a.seg, x[i+2]) && sourced(&a.seg, x[i+3]));
        raw_sound(&a.seg, &m.seg, n == 26, x[i].value, x[i+1], x[i+2], x[i+3], c);
    }
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(why is Fuel);
    } else {
        calm(a, fs, bytes, host);
        assert(v.fuel >= 6);
        assert(ok);
    }
    if ok {
        assert forall |j: int| 0 <= j < w.stack.len() implies #[trigger] sourced(&m.seg, w.stack[j]) by {
            if j < i { assert(w.stack[j] == x[j]); }
        }
    }
}

proof fn host_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, ok: bool, n: usize)
    requires poised(fs, a), a.at.active.kind(fs) == Kind::Op(n), 22 <= n <= 24 || n == 27,
        worked(Kind::Op(n), bytes, host, a, m, ok),
    ensures ok == !a.endangered(fs, bytes, host), ok ==> delivered(fs, a, m),
{
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    let x = v.stack;
    supplied_height(fs, a, n);
    crate::audit_rules::drop_row();
    crate::audit_rules::mode_row();
    let c = data_cost(Kind::Op(n), PRIMITIVES@).unwrap();
    let args = x.subrange(x.len() - c.0, x.len() as int);
    assert(forall |i: int| 0 <= i < c.0 ==> #[trigger] args[i] == x[x.len() - c.0 + i]);
    if n == 24 {
        crate::buffer_rules::replay_limits();
        assert(args[0] == x[x.len()-2] && args[1] == x[x.len()-1]);
    }
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(why is Fuel || why is Fail || why is Handle || why is Save);
    } else {
        calm(a, fs, bytes, host);
        assert(ok);
    }
    if ok {
        assert forall |j: int| 0 <= j < w.stack.len() implies #[trigger] sourced(&m.seg, w.stack[j]) by {
            if j < x.len() - c.0 { assert(w.stack[j] == x[j]); }
        }
    }
}

}

verus! {
/// The effect of a buffer operation on its own arguments fails exactly
/// when one of the listed hazards holds.
proof fn effect_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, t: &ReplayHeap, r: BufferResult)
    requires poised(fs, a), buffer_kind(a.at.active.kind(fs)),
        !a.hazard(fs, bytes, host, Hazard::Fuel),
        ({
            let k = a.at.active.kind(fs);
            let v = a.at.active.vm;
            let n = v.stack.len() as int;
            let c = data_cost(k, PRIMITIVES@).unwrap();
            &&& can_invoke(k, PRIMITIVES@, a.heap().words().len() as usize, v.frame.base, v.stack, v.fuel)
            &&& crate::procedure::buffer_effect(k, bytes, &a.heap(), t, v.stack.subrange(n - c.0, n), r)
        }),
    ensures r.is_ok() == !a.endangered(fs, bytes, host),
        r.is_ok() ==> r.unwrap().is_some() == (data_cost(a.at.active.kind(fs), PRIMITIVES@).unwrap().1 == 1),
        r.is_ok() && r.unwrap().is_some() ==> r.unwrap().unwrap().origin is None,
{
    let k = a.at.active.kind(fs);
    let x = a.at.active.vm.stack;
    let h = a.heap();
    let n = x.len() as int;
    buffer_arity(k);
    crate::buffer_rules::replay_limits();
    let c = data_cost(k, PRIMITIVES@).unwrap();
    let args = x.subrange(n - c.0, n);
    assert forall |i: int| 0 <= i < c.0 implies #[trigger] args[i] == x[n - c.0 + i] by {}
    match k {
        Kind::Text { start, end } => {
            if start <= end <= bytes.len() {
                let q = choose |q| #[trigger] issued(q) == r
                    && h.allocate_effect(t, bytes.subrange(start as int, end as int), q);
                assert(r.is_ok() == q.is_ok());
            }
        },
        Kind::Op(12) => {
            let q = choose |q| #[trigger] issued(q) == r && h.allocate_effect(t, Seq::empty(), q);
            assert(r.is_ok() == q.is_ok());
        },
        Kind::Op(i) => {
            assert(args[0] == x[n - c.0]);
            if h.handle(args[0].value as usize) && args[0].value <= usize::MAX {
                crate::buffer_rules::buffer_bound(h.words(), args[0].value as int, h.words().len());
                if i == 19 {
                    let q = choose |q| #[trigger] issued(q) == r
                        && h.slice_effect(t, args[0].value as usize, args[1].value, args[2].value, q);
                    assert(r.is_ok() == q.is_ok());
                }
                if i == 17 || i == 20 { assert(args[1] == x[n - 1]); }
            }
        },
        _ => {},
    }
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(!(why is Fuel || why is Divisor || why is Fail || why is Save || why is Depth));
        assert(r.is_err());
    } else {
        calm(a, fs, bytes, host);
        assert(r.is_ok());
    }
}

proof fn buffer_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, ok: bool)
    requires poised(fs, a), buffer_kind(a.at.active.kind(fs)),
        worked(a.at.active.kind(fs), bytes, host, a, m, ok),
    ensures ok == !a.endangered(fs, bytes, host), ok ==> delivered(fs, a, m),
{
    let k = a.at.active.kind(fs);
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    let x = v.stack;
    let h = a.heap();
    let t = m.heap();
    if let Kind::Op(i) = k { supplied_height(fs, a, i); }
    buffer_arity(k);
    crate::buffer_rules::replay_limits();
    let c = data_cost(k, PRIMITIVES@).unwrap();
    let r = choose |r: Result<(), DataFault<BufferFault>>| ok == r.is_ok() && #[trigger] buffer_transition(
        k, bytes, &h, &t, v.frame.base, x, w.stack, v.fuel, w.fuel, r);
    if can_invoke(k, PRIMITIVES@, h.words().len() as usize, v.frame.base, x, v.fuel) {
        let e = choose |e: BufferResult| #[trigger] buffer_completion(k, bytes, &h, &t,
            x, w.stack, v.fuel, w.fuel, e, r);
        if a.hazard(fs, bytes, host, Hazard::Fuel) {
            assert(!ok);
        } else {
            effect_total(fs, bytes, host, a, &t, e);
        }
        if ok {
            let rest = x.len() - c.0;
            assert forall |j: int| 0 <= j < w.stack.len() implies #[trigger] sourced(&m.seg, w.stack[j]) by {
                if j < rest { assert(w.stack[j] == x[j]); }
            }
        }
    } else {
        assert(!ok);
        assert(a.hazard(fs, bytes, host, Hazard::Fuel) || a.hazard(fs, bytes, host, Hazard::Handle));
    }
}
}

verus! {
/// One statement for every instruction with a data part.
proof fn data_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, ok: bool)
    requires poised(fs, a), data_kind(a.at.active.kind(fs)),
        worked(a.at.active.kind(fs), bytes, host, a, m, ok),
    ensures ok == !a.endangered(fs, bytes, host), ok ==> delivered(fs, a, m),
        ok ==> m.at.active.slots.len() == a.at.active.slots.len(),
        ok ==> forall |i: int| 0 <= i < m.at.active.slots.len() ==> #[trigger] sourced(&m.seg, m.at.active.slots[i]),
{
    let k = a.at.active.kind(fs);
    match k {
        Kind::Local(op) => local_total(fs, bytes, host, a, m, ok, op),
        Kind::Op(n) => {
            supplied_height(fs, a, n);
            if n <= 11 { numeric_total(fs, bytes, host, a, m, ok, n); }
            else if n <= 21 { buffer_total(fs, bytes, host, a, m, ok); }
            else if n == 25 || n == 26 { raw_total(fs, bytes, host, a, m, ok, n); }
            else { host_total(fs, bytes, host, a, m, ok, n); }
        },
        _ => buffer_total(fs, bytes, host, a, m, ok),
    }
    if ok && !(k is Local) {
        assert forall |i: int| 0 <= i < m.at.active.slots.len() implies
            #[trigger] sourced(&m.seg, m.at.active.slots[i]) by {
            assert(sourced(&a.seg, a.at.active.slots[i]));
        }
    }
}

proof fn poise(fs: Seq<Function>, a: Machine, start: RowFrame)
    requires healthy(fs, a, start),
    ensures poised(fs, a), 1 <= a.at.active.vm.frame.depth <= 128,
        a.at.active.vm.frame.base <= 127 * (a.at.active.vm.frame.depth - 1),
{
    let p = a.at.active;
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(p.vm));
}

/// The new state of a step in the same frame.
proof fn stays_healthy(fs: Seq<Function>, a: Machine, b: Machine, start: RowFrame)
    requires healthy(fs, a, start), b.at.active.linked(fs, b.at.callers, start),
        b.at.callers == a.at.callers, b.at.heaps.len() > 0, b.heap().valid(),
        b.seg.shaped(), sound(&b.seg), b.seg.number() + b.at.active.vm.fuel <= usize::MAX,
        kept(&a.seg, &b.seg), furnished(fs, &b.seg, b.at.active),
        forall |i: int| 0 <= i < b.at.active.vm.stack.len() ==> #[trigger] sourced(&b.seg, b.at.active.vm.stack[i]),
    ensures healthy(fs, b, start),
{
    assert forall |i: int| 0 <= i < b.at.callers.len() implies #[trigger] furnished(fs, &b.seg, b.at.callers[i]) by {
        let f = b.at.callers[i];
        assert(furnished(fs, &a.seg, a.at.callers[i]));
        assert forall |j: int| 0 <= j < f.slots.len() implies #[trigger] sourced(&b.seg, f.slots[j]) by {
            assert(sourced(&a.seg, f.slots[j]));
        }
    }
}

/// Data and dispatch in one frame.
proof fn data_step_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, start: RowFrame,
    m: Machine, ok: bool, b: Machine, out: Outcome)
    requires healthy(fs, a, start), data_kind(a.at.active.kind(fs)),
        worked(a.at.active.kind(fs), bytes, host, a, m, ok),
        if ok { passed(fs, m, b, out) } else { out is Stopped },
    ensures !(out is Finished), out is Stopped == a.endangered(fs, bytes, host),
        out is Next ==> follows(fs, bytes, a, b) && healthy(fs, b, start)
            && b.at.work(fs, start.vm.fuel) < a.at.work(fs, start.vm.fuel),
{
    let p = a.at.active;
    let k = p.kind(fs);
    let ready = m.at.active.vm;
    poise(fs, a, start);
    data_total(fs, bytes, host, a, m, ok);
    if ok {
        if let Kind::Op(i) = k { supplied_height(fs, a, i); }
        assert(prepared(fs, PRIMITIVES@, p.id as int, p.vm, ready));
        turns(fs, p.id, p.vm, &m.seg, ready, &b.seg, b.at.active.vm, out);
        same_frame(fs, bytes, host, a, m, b);
        a.at.nested_move(fs, bytes, ready, b.at, start);
        assert forall |i: int| 0 <= i < b.at.active.slots.len() implies
            #[trigger] sourced(&b.seg, b.at.active.slots[i]) by {
            assert(sourced(&m.seg, m.at.active.slots[i]));
        }
        assert forall |i: int| 0 <= i < b.at.active.vm.stack.len() implies
            #[trigger] sourced(&b.seg, b.at.active.vm.stack[i]) by {
            assert(sourced(&m.seg, ready.stack[i]));
        }
        assert(kept(&a.seg, &b.seg)) by {
            assert forall |w: ReplayWord| #[trigger] sourced(&a.seg, w) implies sourced(&b.seg, w) by {
                assert(sourced(&m.seg, w));
            }
        }
        stays_healthy(fs, a, b, start);
    }
}

/// The completed step is an edge of the recorded traces.
proof fn same_frame(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, b: Machine)
    requires poised(fs, a), data_kind(a.at.active.kind(fs)),
        worked(a.at.active.kind(fs), bytes, host, a, m, true),
        b.at.callers == m.at.callers, b.at.heaps == m.at.heaps,
        b.at.active.id == m.at.active.id, b.at.active.slots == m.at.active.slots,
        delivered(fs, a, m),
        committed::<()>(fs, PRIMITIVES@, a.at.active.id as int, a.at.active.vm, m.at.active.vm, b.at.active.vm),
    ensures a.at.moved(fs, bytes, b.at, m.at.active.vm), b.heap() == m.heap(), b.heap().valid(),
{
    let k = a.at.active.kind(fs);
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    let x = v.stack;
    if let Kind::Op(i) = k {
        supplied_height(fs, a, i);
        if !buffer_kind(k) {
            let n = x.len() - PRIMITIVES@[i as int].1;
            assert(ready_stack(k, x, w.stack)) by { ready_shape(fs, bytes, host, a, m, i); }
        }
    }
}

spec fn ready_stack(k: Kind, x: Seq<ReplayWord>, y: Seq<ReplayWord>) -> bool {
    match k {
        Kind::Op(i) => {
            let n = x.len() - PRIMITIVES@[i as int].1;
            y == if PRIMITIVES@[i as int].2 == 1 { x.take(n).push(y.last()) } else { x.take(n) }
        },
        _ => true,
    }
}

proof fn ready_shape(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, i: usize)
    requires poised(fs, a), a.at.active.kind(fs) == Kind::Op(i), !buffer_kind(Kind::Op(i)),
        worked(Kind::Op(i), bytes, host, a, m, true),
    ensures ready_stack(Kind::Op(i), a.at.active.vm.stack, m.at.active.vm.stack),
{
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    let x = v.stack;
    let k = Kind::Op(i);
    supplied_height(fs, a, i);
    crate::audit_rules::raw_rows();
    crate::audit_rules::drop_row();
    crate::audit_rules::mode_row();
    if i <= 11 {
        crate::audit_rules::numeric_row(i);
        let r = choose |r: NumericStatus| true == r.0.is_ok() && #[trigger] computed(i, &a.seg, &m.seg, v, w, r);
        let c = choose |c: Receipt| #[trigger] crate::procedure::numeric_completion(i, &a.seg, &m.seg,
            x, w.stack, v.fuel, w.fuel, c, r);
        assert(w.stack == x.take(x.len() - 2).push(c.unwrap().1.unwrap().0));
    } else if i == 25 || i == 26 {
        let r = choose |r: RawStatus| true == r.0.is_ok() && #[trigger] raw_instruction(
            k, &a.seg, &m.seg, v.frame.base, x, w.stack, v.fuel, w.fuel, r);
        let c = choose |c: Result<(ReplayWord, crate::scalar_closure::RawEvent), SealFault>|
            #[trigger] crate::procedure::raw_completion(k, &a.seg, &m.seg, x, w.stack, v.fuel, w.fuel, c, r);
        assert(w.stack == x.take(x.len() - 4).push(c.unwrap().0));
    }
}

proof fn control_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, start: RowFrame,
    b: Machine, out: Outcome)
    requires healthy(fs, a, start), step(fs, bytes, host, a, b, out),
        !data_kind(a.at.active.kind(fs)), !(a.at.active.kind(fs) is Call),
        decoded(a.at.active.kind(fs)) != ReplayControl::Return,
    ensures !(out is Finished), out is Stopped == a.endangered(fs, bytes, host),
        out is Next ==> follows(fs, bytes, a, b) && healthy(fs, b, start)
            && b.at.work(fs, start.vm.fuel) < a.at.work(fs, start.vm.fuel),
{
    let p = a.at.active;
    let k = p.kind(fs);
    let x = p.vm.stack;
    poise(fs, a, start);
    if k is If { assert(sourced(&a.seg, x[x.len() - 1])); }
    turns(fs, p.id, p.vm, &a.seg, p.vm, &b.seg, b.at.active.vm, out);
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(why is Fuel);
    } else {
        calm(a, fs, bytes, host);
    }
    if out is Next {
        assert(a.at.moved(fs, bytes, b.at, p.vm));
        a.at.nested_move(fs, bytes, p.vm, b.at, start);
        assert forall |i: int| 0 <= i < b.at.active.slots.len() implies
            #[trigger] sourced(&b.seg, b.at.active.slots[i]) by {
            assert(sourced(&a.seg, p.slots[i]));
        }
        assert forall |i: int| 0 <= i < b.at.active.vm.stack.len() implies
            #[trigger] sourced(&b.seg, b.at.active.vm.stack[i]) by {
            assert(sourced(&a.seg, x[i]));
        }
        stays_healthy(fs, a, b, start);
    }
}

proof fn call_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, start: RowFrame,
    b: Machine, out: Outcome)
    requires healthy(fs, a, start), step(fs, bytes, host, a, b, out), a.at.active.kind(fs) is Call,
    ensures !(out is Finished), out is Stopped == a.endangered(fs, bytes, host),
        out is Next ==> follows(fs, bytes, a, b) && healthy(fs, b, start)
            && b.at.work(fs, start.vm.fuel) < a.at.work(fs, start.vm.fuel),
{
    let p = a.at.active;
    let k = p.kind(fs);
    let v = p.vm;
    poise(fs, a, start);
    let i = match k { Kind::Call(i) => i, _ => 0 };
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(v));
    assert(i < p.id);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, i as int));
    // The height after the call bounds what stays below the callee.
    let args = fs[i as int].args;
    crate::procedure::next_depth(fs, PRIMITIVES@, p.id as int, v.frame.pc, false, args, 1);
    let next = crate::procedure::Point { pc: (v.frame.pc + 1) as usize,
        height: (v.stack.len() - v.frame.base - args + 1) as nat, truth: false };
    crate::procedure::destination_arrived(fs, PRIMITIVES@, p.id as int, next);
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, next);
    assert(v.frame.depth < 128 ==> crate::control::shared_call_allowed(p.id, i, args, v.frame.depth,
        v.frame.base, v.stack.len()));
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(why is Fuel || why is Depth);
    } else {
        calm(a, fs, bytes, host);
    }
    if out is Next {
        let c = b.at.active;
        a.at.nested_call(fs, b.at, start);
        assert forall |j: int| 0 <= j < c.vm.stack.len() implies #[trigger] sourced(&b.seg, c.vm.stack[j]) by {
            assert(c.vm.stack[j] == v.stack[j]);
        }
        assert forall |j: int| 0 <= j < c.slots.len() implies #[trigger] sourced(&b.seg, c.slots[j]) by {
            if j < fs[i as int].args { assert(sourced(&a.seg, v.stack[c.vm.frame.base + j])); }
        }
        assert forall |j: int| 0 <= j < b.at.callers.len() implies
            #[trigger] furnished(fs, &b.seg, b.at.callers[j]) by {
            if j < a.at.callers.len() { assert(furnished(fs, &a.seg, a.at.callers[j])); }
        }
    }
}

proof fn return_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, start: RowFrame,
    b: Machine, out: Outcome)
    requires healthy(fs, a, start), step(fs, bytes, host, a, b, out),
        decoded(a.at.active.kind(fs)) == ReplayControl::Return,
    ensures !a.endangered(fs, bytes, host), !(out is Stopped),
        out is Finished == (a.at.callers.len() == 0),
        out is Finished ==> b == a && a.at.active.vm.stack.len() == a.at.active.vm.frame.base + 1,
        out is Next ==> follows(fs, bytes, a, b) && healthy(fs, b, start)
            && b.at.work(fs, start.vm.fuel) < a.at.work(fs, start.vm.fuel),
{
    let c = a.at.active;
    let v = c.vm;
    poise(fs, a, start);
    if a.endangered(fs, bytes, host) {
        let why = choose |why: Hazard| #[trigger] a.hazard(fs, bytes, host, why);
        assert(false);
    }
    assert(step_result::<()>(fs, c.id as int, v, v, Ok(ReplayProgress::Returned)));
    if a.at.callers.len() > 0 {
        let p = a.at.callers.last();
        let ready = ReplayState { frame: p.vm.frame, ..v };
        assert(p.linked(fs, a.at.callers.drop_last(), start));
        assert(p.kind(fs) == Kind::Call(c.id));
        assert(prepared(fs, PRIMITIVES@, p.id as int, p.vm, ready));
        turns(fs, p.id, p.vm, &a.seg, ready, &b.seg, b.at.active.vm, out);
        assert(a.at.resume(fs, b.at));
        a.at.nested_resume(fs, b.at, start);
        assert(furnished(fs, &a.seg, a.at.callers[a.at.callers.len() - 1]));
        assert forall |i: int| 0 <= i < b.at.callers.len() implies
            #[trigger] furnished(fs, &b.seg, b.at.callers[i]) by {
            assert(furnished(fs, &a.seg, a.at.callers[i]));
        }
    }
}

/// Steps left at most, a finite number fixed by the program and the fuel.
pub closed spec fn limit(fs: Seq<Function>, a: Machine, start: RowFrame) -> nat {
    a.at.work(fs, start.vm.fuel)
}

/// Step totality. Every outcome that the contracts allow in a healthy
/// state is a healthy next state, the end of the root function, or a stop.
/// It stops exactly when a listed hazard holds before the instruction.
pub proof fn step_total(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, start: RowFrame,
    b: Machine, out: Outcome)
    requires healthy(fs, a, start), step(fs, bytes, host, a, b, out),
    ensures out is Stopped == a.endangered(fs, bytes, host),
        out is Next ==> follows(fs, bytes, a, b) && healthy(fs, b, start)
            && limit(fs, b, start) < limit(fs, a, start),
        out is Finished ==> b == a && a.at.callers.len() == 0
            && decoded(a.at.active.kind(fs)) == ReplayControl::Return
            && a.at.active.vm.stack.len() == a.at.active.vm.frame.base + 1,
{
    let k = a.at.active.kind(fs);
    poise(fs, a, start);
    if data_kind(k) {
        let (m, ok) = choose |m: Machine, ok: bool| #[trigger] worked(k, bytes, host, a, m, ok)
            && if ok { passed(fs, m, b, out) } else { out is Stopped };
        data_step_total(fs, bytes, host, a, start, m, ok, b, out);
    } else if k is Call {
        call_total(fs, bytes, host, a, start, b, out);
    } else if decoded(k) == ReplayControl::Return {
        return_total(fs, bytes, host, a, start, b, out);
    } else {
        control_total(fs, bytes, host, a, start, b, out);
    }
}

/// Every run of allowed outcomes from this state is over within n steps,
/// at the end of the root function or at a named hazard.
pub open spec fn settles(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, n: nat) -> bool
    decreases n,
{
    forall |b: Machine, out: Outcome| #[trigger] step(fs, bytes, host, a, b, out) ==> match out {
        Outcome::Finished => a.at.callers.len() == 0 && decoded(a.at.active.kind(fs)) == ReplayControl::Return,
        Outcome::Next => follows(fs, bytes, a, b) && n > 0 && settles(fs, bytes, host, b, (n - 1) as nat),
        Outcome::Stopped => a.endangered(fs, bytes, host),
    }
}

/// Neither a recorded run nor a successful outcome is a premise here.
pub proof fn every_run_settles(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, start: RowFrame, n: nat)
    requires healthy(fs, a, start), n >= limit(fs, a, start),
    ensures settles(fs, bytes, host, a, n),
    decreases n,
{
    assert forall |b: Machine, out: Outcome| #[trigger] step(fs, bytes, host, a, b, out) implies match out {
        Outcome::Finished => a.at.callers.len() == 0 && decoded(a.at.active.kind(fs)) == ReplayControl::Return,
        Outcome::Next => follows(fs, bytes, a, b) && n > 0 && settles(fs, bytes, host, b, (n - 1) as nat),
        Outcome::Stopped => a.endangered(fs, bytes, host),
    } by {
        step_total(fs, bytes, host, a, start, b, out);
        if out is Next { every_run_settles(fs, bytes, host, b, start, (n - 1) as nat); }
    }
}
}

verus! {
/// Two shape facts that the healthy state brings along. A branch goes
/// forward and a call names a function declared earlier.
pub proof fn no_way_back(fs: Seq<Function>, a: Machine, start: RowFrame)
    requires healthy(fs, a, start),
    ensures match a.at.active.kind(fs) {
        Kind::If(to) => a.at.active.vm.frame.pc < to < fs[a.at.active.id as int].code@.len(),
        Kind::Call(i) => i < a.at.active.id,
        _ => true,
    },
{
    let p = a.at.active;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, p.id as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, p.id as int, p.vm.frame.pc as int));
}

/// A run starts healthy in any function, whatever its arguments are. Only
/// the facts that the host establishes on entry are asked for.
pub proof fn fresh(fs: Seq<Function>, a: Machine)
    requires valid_program(fs, PRIMITIVES@), save_shape(),
        forall |i: int| 0 <= i < fs.len() ==> #[trigger] fs[i].code@.len() <= usize::MAX,
        a.at.callers.len() == 0, a.at.active.id < fs.len(),
        ({
            let v = a.at.active.vm;
            &&& v.frame.pc == 0 && v.frame.base == v.stack.len()
            &&& 1 <= v.frame.depth <= 128 && v.frame.base <= 127 * (v.frame.depth - 1)
            &&& a.seg.number() + v.fuel <= usize::MAX
            &&& forall |i: int| 0 <= i < v.stack.len() ==> #[trigger] sourced(&a.seg, v.stack[i])
        }),
        a.at.heaps.len() > 0, a.heap().valid(), a.seg.shaped(), sound(&a.seg),
        furnished(fs, &a.seg, a.at.active),
    ensures healthy(fs, a, a.at.active),
{
    let p = a.at.active;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, p.id as int));
    crate::procedure::destination_arrived(fs, PRIMITIVES@, p.id as int, point(p.vm));
}
}

verus! {
/// A suspended caller. The host keeps it on the native call stack.
struct Caller {
    id: usize,
    frame: ReplayFrame,
    slots: Vec<ReplayWord>,
    vm: Ghost<ReplayState>,
}

/// The parts of the host loop, held in one place.
struct Vm {
    id: usize,
    frame: ReplayFrame,
    slots: Vec<ReplayWord>,
    stack: Vec<ReplayWord>,
    fuel: usize,
    heap: ReplayHeap,
    seg: ReplaySegment,
    callers: Vec<Caller>,
    heaps: Ghost<Seq<ReplayHeap>>,
    saved: Ghost<Seq<Seq<u64>>>,
}

impl Caller {
    spec fn row(self) -> RowFrame { RowFrame { id: self.id, vm: self.vm@, slots: self.slots@ } }
}

impl Vm {
    spec fn view(self) -> Machine {
        Machine {
            at: RowPoint {
                active: RowFrame { id: self.id, slots: self.slots@,
                    vm: ReplayState { frame: self.frame, stack: self.stack@, fuel: self.fuel } },
                callers: Seq::new(self.callers@.len(), |i: int| self.callers@[i].row()),
                heaps: self.heaps@,
            },
            seg: self.seg,
            saved: self.saved@,
        }
    }

    spec fn held(self) -> bool {
        &&& self.heaps@.len() > 0 && self.heaps@.last() == self.heap && self.heap.valid()
        &&& self.seg.shaped()
        &&& forall |i: int| 0 <= i < self.callers@.len() ==>
            (#[trigger] self.callers@[i]).vm@.frame == self.callers@[i].frame
    }
}

/// A host that saves under any live name. It both accepts and refuses.
spec fn plain(mode: u64) -> Host {
    Host { mode, admits: |h: ReplayHeap, saved: Seq<Seq<u64>>, name: u64, data: u64| 0 < name < h.words().len() }
}

/// The data part, run by the operations that the host calls.
fn work_once(k: Kind, bytes: &[u8], mode: u64, vm: &mut Vm) -> (ok: bool)
    requires old(vm).held(), data_kind(k),
    ensures final(vm).held(), worked(k, bytes@, plain(mode), old(vm).view(), final(vm).view(), ok),
{
    let ghost a = vm.view();
    let base = vm.frame.base;
    match k {
        Kind::Text { .. } | Kind::Op(12..=21) => {
            let r = crate::procedure::buffer_step(k, bytes, &mut vm.heap, &mut vm.stack, base, &mut vm.fuel);
            proof { vm.heaps@ = vm.heaps@.push(vm.heap); }
            match r {
                Some(r) => {
                    proof {
                        let m = vm.view();
                        assert(m.at.callers =~= a.at.callers);
                        assert(buffer_transition(k, bytes@, &a.heap(), &m.heap(), base, a.at.active.vm.stack,
                            m.at.active.vm.stack, a.at.active.vm.fuel, m.at.active.vm.fuel, r));
                    }
                    r.is_ok()
                },
                None => { assert(false); false },
            }
        },
        Kind::Op(0..=11) => {
            let r = crate::procedure::numeric_step(k, &mut vm.seg, &mut vm.stack, base, &mut vm.fuel);
            match r {
                Some(r) => {
                    proof {
                        let m = vm.view();
                        assert(m.at.callers =~= a.at.callers);
                        if let Kind::Op(n) = k {
                            assert(computed(n, &a.seg, &m.seg, a.at.active.vm, m.at.active.vm, r));
                        }
                    }
                    r.0.is_ok()
                },
                None => { assert(false); false },
            }
        },
        Kind::Op(25 | 26) => {
            let r = crate::procedure::raw_step(k, &mut vm.seg, &mut vm.stack, base, &mut vm.fuel);
            match r {
                Some(r) => {
                    proof {
                        let m = vm.view();
                        assert(m.at.callers =~= a.at.callers);
                        assert(raw_instruction(k, &a.seg, &m.seg, base, a.at.active.vm.stack,
                            m.at.active.vm.stack, a.at.active.vm.fuel, m.at.active.vm.fuel, r));
                    }
                    r.0.is_ok()
                },
                None => { assert(false); false },
            }
        },
        _ => {
            let count = vm.heap.buffers().len();
            let op = match k { Kind::Op(op) => op, _ => 0 };
            let host = |x: [ReplayWord; 4], n: usize| -> (r: Result<Option<ReplayWord>, ()>)
                ensures k is Op ==> r == reply(op, plain(mode), a.heap(), a.saved, x@)
            {
                match op {
                    22 => Ok(None),
                    24 => if x[0].value > 0 && x[0].value < count as u64 { Ok(None) } else { Err(()) },
                    27 => Ok(Some(crate::control::literal(mode))),
                    _ => Err(()),
                }
            };
            let ghost asked = host;
            let r = crate::procedure::data_step(k, &PRIMITIVES, count, &mut vm.stack,
                vm.slots.as_mut_slice(), base, &mut vm.fuel, host);
            let ok = r.is_ok();
            proof {
                let v = a.at.active.vm;
                let x = v.stack;
                if ok && op == 24 { vm.saved@ = vm.saved@.push(a.heap().words()[x[x.len()-2].value as int]@); }
                let m = vm.view();
                assert(m.at.callers =~= a.at.callers);
                if k is Op && can_invoke(k, PRIMITIVES@, count, base, x, v.fuel) {
                    let cost = data_cost(k, PRIMITIVES@).unwrap();
                    let rest = x.len() - cost.0;
                    let args = x.subrange(rest, x.len() as int);
                    assert forall |i: int| 0 <= i < cost.0 implies #[trigger] args[i] == x[rest + i] by {}
                    let told = reply(op, plain(mode), a.heap(), a.saved, args);
                    let (y, e) = choose |y: [ReplayWord; 4], e: Result<Option<ReplayWord>, ()>|
                        #[trigger] crate::procedure::response(asked, k, x, v.fuel, cost, y, e, ok)
                        && r == output_status(k, x, v.fuel, cost, e);
                    if op == 24 { assert(y@[0] == args[0] && y@[1] == args[1]); }
                    assert(e == told);
                    if ok {
                        let (z, w) = choose |z: [ReplayWord; 4], w: Option<ReplayWord>| #[trigger]
                            crate::procedure::delivered(asked, x, vm.stack@, cost.0, cost.1, z, w);
                        if op == 24 { assert(z@[0] == args[0] && z@[1] == args[1]); }
                        assert(Ok::<Option<ReplayWord>, ()>(w) == told);
                    }
                }
            }
            ok
        },
    }
}

/// One round of the host loop from the real operations of the replay. The
/// postcondition says that step leaves out none of their outcomes.
fn round(fs: &[Function], bytes: &[u8], mode: u64, vm: &mut Vm, Ghost(start): Ghost<RowFrame>) -> (out: Outcome)
    requires old(vm).held(), healthy(fs@, old(vm).view(), start),
    ensures final(vm).held(), step(fs@, bytes@, plain(mode), old(vm).view(), final(vm).view(), out),
{
    let ghost a = vm.view();
    let code = &fs[vm.id].code;
    let pc = vm.frame.pc;
    if pc >= code.len() || vm.frame.base > vm.stack.len()
        || !crate::audit_rules::stack_matches(vm.stack.len() - vm.frame.base, code[pc].depth) {
        return Outcome::Stopped;
    }
    let k = code[pc].kind;
    match k {
        Kind::Call(callee) => return enter(fs, bytes, mode, vm, callee),
        Kind::Return | Kind::Finish => return leave(fs, bytes, mode, vm, Ghost(start)),
        Kind::Local(_) | Kind::Op(_) | Kind::Text { .. } => {
            let ok = work_once(k, bytes, mode, vm);
            let ghost m = vm.view();
            assert(worked(k, bytes@, plain(mode), a, m, ok));
            if !ok { return Outcome::Stopped; }
            proof { poise(fs@, a, start); data_total(fs@, bytes@, plain(mode), a, m, ok); }
            let out = turn(fs, vm);
            assert(passed(fs@, m, vm.view(), out));
            out
        },
        _ => turn(fs, vm),
    }
}

/// The dispatch at the end of a round, and the height check after it.
fn turn(fs: &[Function], vm: &mut Vm) -> (out: Outcome)
    requires old(vm).held(), old(vm).id < fs@.len(), old(vm).frame.pc < fs@[old(vm).id as int].code@.len(),
        old(vm).frame.base <= old(vm).stack@.len(),
    ensures final(vm).held(), passed(fs@, old(vm).view(), final(vm).view(), out),
        final(vm).callers == old(vm).callers, final(vm).heap == old(vm).heap,
{
    let ghost m = vm.view();
    let code = &fs[vm.id].code;
    let k = code[vm.frame.pc].kind;
    let mut row: Result<(), SealFault> = Ok(());
    let ghost mut receipt: Receipt = Ok((None, None));
    if let Kind::If(_) = k {
        if vm.fuel > 0 && vm.frame.base < vm.stack.len() {
            let w = vm.seg.expand(Expansion::Condition(vm.stack[vm.stack.len() - 1]));
            proof { receipt = w; }
            if let Err(e) = w { row = Err(e); }
        }
    }
    let ghost seg = vm.seg;
    let r = crate::procedure::dispatch(&mut vm.stack, &mut vm.frame, code.len(), &mut vm.fuel, k,
        |w: ReplayWord| -> (o: Result<(), SealFault>) ensures o == row { row });
    let out = match r {
        Ok(ReplayProgress::Moved) => if vm.stack.len() - vm.frame.base <= VALUE_LIMIT { Outcome::Next }
            else { Outcome::Stopped },
        _ => Outcome::Stopped,
    };
    proof {
        let b = vm.view();
        let q = m.at.active.vm;
        assert(b.at.callers =~= m.at.callers);
        assert(step_result(fs@, vm.id as int, q, b.at.active.vm, r));
        let raw = replay_control_outcome(q.stack, q.frame, code@.len() as usize, q.fuel, decoded(k));
        if raw is Condition {
            assert(recorded(&m.seg, &seg, Expansion::Condition(q.stack.last()), receipt));
        }
    }
    out
}

fn enter(fs: &[Function], bytes: &[u8], mode: u64, vm: &mut Vm, callee: usize) -> (out: Outcome)
    requires old(vm).held(), valid_program(fs@, PRIMITIVES@), old(vm).id < fs@.len(),
        old(vm).frame.pc < fs@[old(vm).id as int].code@.len(),
        old(vm).view().at.active.kind(fs@) == Kind::Call(callee),
        old(vm).frame.base <= old(vm).stack@.len(),
        old(vm).stack@.len() - old(vm).frame.base == fs@[old(vm).id as int].code@[old(vm).frame.pc as int].depth,
    ensures final(vm).held(), step(fs@, bytes@, plain(mode), old(vm).view(), final(vm).view(), out),
{
    let ghost a = vm.view();
    let ghost before = a.at.active.vm;
    let mut array = [crate::control::literal(0); 64];
    let entry = crate::procedure::enter_function(fs, vm.id, callee, vm.frame, &mut vm.stack, &mut array, &mut vm.fuel);
    let child = match entry { Some(Ok(f)) => f, _ => return Outcome::Stopped };
    proof { assert(crate::procedure::valid_function(fs@, PRIMITIVES@, callee as int)); }
    let n = fs[callee].slots;
    let mut slots: Vec<ReplayWord> = Vec::new();
    let mut i = 0;
    while i < n
        invariant i <= n <= 64, slots@.len() == i, forall |j: int| 0 <= j < i ==> #[trigger] slots@[j] == array@[j],
        decreases n - i,
    {
        slots.push(array[i]);
        i += 1;
    }
    proof { assert(slots@ =~= array@.take(n as int)); }
    core::mem::swap(&mut vm.slots, &mut slots);
    let parent = Caller { id: vm.id, frame: vm.frame, slots, vm: Ghost(before) };
    vm.callers.push(parent);
    vm.id = callee;
    vm.frame = child;
    proof {
        let b = vm.view();
        assert(b.at.callers =~= a.at.callers.push(a.at.active));
        assert(a.at.call(fs@, b.at));
    }
    Outcome::Next
}

fn leave(fs: &[Function], bytes: &[u8], mode: u64, vm: &mut Vm, Ghost(start): Ghost<RowFrame>) -> (out: Outcome)
    requires old(vm).held(), healthy(fs@, old(vm).view(), start),
        decoded(old(vm).view().at.active.kind(fs@)) == ReplayControl::Return,
    ensures final(vm).held(), step(fs@, bytes@, plain(mode), old(vm).view(), final(vm).view(), out),
{
    let ghost a = vm.view();
    if vm.stack.len() - vm.frame.base != 1 { return Outcome::Stopped; }
    proof {
        if a.at.callers.len() > 0 {
            let p = a.at.callers.last();
            assert(p.linked(fs@, a.at.callers.drop_last(), start));
            assert(p == vm.callers@.last().row());
        }
    }
    let caller = match vm.callers.pop() { Some(c) => c, None => return Outcome::Finished };
    vm.id = caller.id;
    vm.frame = caller.frame;
    vm.slots = caller.slots;
    let ghost m = vm.view();
    let out = turn(fs, vm);
    proof {
        assert(m.at.callers =~= a.at.callers.drop_last());
        assert(a.at.callers.last() == caller.row());
    }
    out
}
}

verus! {
/// Run the program from any healthy state. The result is the end of the
/// root function or a named hazard, after a finite number of real steps.
fn run(fs: &[Function], bytes: &[u8], mode: u64, vm: &mut Vm, Ghost(start): Ghost<RowFrame>) -> (out: Outcome)
    requires old(vm).held(), healthy(fs@, old(vm).view(), start),
    ensures !(out is Next), final(vm).held(),
        out is Finished ==> healthy(fs@, final(vm).view(), start) && final(vm).view().at.callers.len() == 0
            && decoded(final(vm).view().at.active.kind(fs@)) == ReplayControl::Return,
        out is Stopped ==> exists |last: Machine| healthy(fs@, last, start)
            && #[trigger] last.endangered(fs@, bytes@, plain(mode))
            && step(fs@, bytes@, plain(mode), last, final(vm).view(), out),
    decreases limit(fs@, old(vm).view(), start),
{
    let ghost a = vm.view();
    let out = round(fs, bytes, mode, vm, Ghost(start));
    proof { step_total(fs@, bytes@, plain(mode), a, start, vm.view(), out); }
    match out {
        Outcome::Next => run(fs, bytes, mode, vm, Ghost(start)),
        out => out,
    }
}

/// Everything a run needs is checked on the program and the table, or
/// holds in the state the host builds. Nothing is taken from a past run.
fn run_program(fs: &[Function], bytes: &[u8], mode: u64, fuel: usize) -> (out: Option<Outcome>)
    ensures out is Some ==> !(out.unwrap() is Next) && valid_program(fs@, PRIMITIVES@),
        out == Some(Outcome::Stopped) ==> exists |last: Machine, start: RowFrame| #[trigger] healthy(fs@, last, start)
            && last.endangered(fs@, bytes@, plain(mode)) && start.id == fs@.len() - 1,
{
    if crate::procedure::check_program(fs, &PRIMITIVES).is_err() { return None; }
    if PRIMITIVES[24].1 != 2 || PRIMITIVES[24].2 != 0 { return None; }
    let id = fs.len() - 1;
    let n = fs[id].slots;
    let mut slots: Vec<ReplayWord> = Vec::new();
    while slots.len() < n
        invariant slots@.len() <= n, forall |j: int| 0 <= j < slots@.len() ==>
            #[trigger] slots@[j] == (ReplayWord { value: 0, origin: None }),
        decreases n - slots@.len(),
    { slots.push(crate::control::literal(0)); }
    let heap = crate::buffer_rules::empty_replay_heap();
    let seg = crate::scalar_closure::empty_segment();
    let ghost heaps = Seq::empty().push(heap);
    let ghost none: Seq<Seq<u64>> = Seq::empty();
    let mut vm = Vm { id, frame: ReplayFrame { pc: 0, depth: 1, base: 0 }, slots, stack: Vec::new(), fuel, heap, seg,
        callers: Vec::new(), heaps: Ghost(heaps), saved: Ghost(none) };
    proof {
        assert forall |i: int| 0 <= i < fs@.len() implies #[trigger] fs@[i].code@.len() <= usize::MAX by {
            assert(fs@[i].code.len() == fs@[i].code@.len());
        }
        fresh(fs@, vm.view());
    }
    let ghost start = vm.view().at.active;
    Some(run(fs, bytes, mode, &mut vm, Ghost(start)))
}
}
