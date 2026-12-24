//! More fuel changes the fuel left at each state of a run and nothing
//! else. A bound shown with ample fuel can then use the cost theorems,
//! which speak of recorded runs.
#![cfg(verus_keep_ghost)]
use super::*;
use super::step_total::{computed, data_kind, hosted, passed, step, turned, worked, Hazard, Host, Machine, Outcome};
use crate::control::replay_control_outcome;
use crate::procedure::{committed, decoded, numeric_completion,
    raw_completion, raw_instruction, NumericStatus, RawStatus};
use crate::scalar_closure::{RawEvent, SealFault};
use crate::scalar_closure::expansion::Receipt;

verus! {
/// The same state with d more ticks.
pub open spec fn credit(s: ReplayState, d: int) -> ReplayState {
    ReplayState { fuel: (s.fuel + d) as usize, ..s }
}

pub open spec fn frame_credit(f: RowFrame, d: int) -> RowFrame { RowFrame { vm: credit(f.vm, d), ..f } }

pub open spec fn point_credit(p: RowPoint, d: int) -> RowPoint {
    RowPoint {
        active: frame_credit(p.active, d),
        callers: Seq::new(p.callers.len(), |i: int| frame_credit(p.callers[i], d)),
        heaps: p.heaps,
    }
}

pub open spec fn richer(a: Machine, d: int) -> Machine { Machine { at: point_credit(a.at, d), ..a } }

/// The larger number still fits, here and in every suspended caller.
pub open spec fn room(p: RowPoint, d: int) -> bool {
    &&& p.active.vm.fuel + d <= usize::MAX
    &&& forall |i: int| 0 <= i < p.callers.len() ==> #[trigger] p.callers[i].vm.fuel + d <= usize::MAX
}

proof fn shift_dispatch<E>(fs: Seq<Function>, id: int, ready: ReplayState, b: ReplayState,
    out: Result<ReplayProgress<ReplayWord>, E>, d: int)
    requires 0 <= d, ready.fuel + d <= usize::MAX, step_result::<E>(fs, id, ready, b, out),
        out == Ok::<ReplayProgress<ReplayWord>, E>(ReplayProgress::Moved)
            || out == Ok::<ReplayProgress<ReplayWord>, E>(ReplayProgress::Returned),
    ensures step_result::<E>(fs, id, credit(ready, d), credit(b, d), out), b.fuel <= ready.fuel,
{}

proof fn shift_buffer(k: Kind, bytes: Seq<u8>, h: &ReplayHeap, t: &ReplayHeap, base: usize,
    a: ReplayState, r: ReplayState, d: int)
    requires 0 <= d, a.fuel + d <= usize::MAX, buffer_kind(k),
        buffer_transition(k, bytes, h, t, base, a.stack, r.stack, a.fuel, r.fuel, Ok(())),
    ensures buffer_transition(k, bytes, h, t, base, a.stack, r.stack,
        credit(a, d).fuel, credit(r, d).fuel, Ok(())), r.fuel <= a.fuel,
{
    buffer_arity(k);
    let v = choose |v| #[trigger] buffer_completion(k, bytes, h, t, a.stack, r.stack, a.fuel, r.fuel, v, Ok(()));
    assert(buffer_completion(k, bytes, h, t, a.stack, r.stack, credit(a, d).fuel, credit(r, d).fuel, v, Ok(())));
}

/// Every edge of a recorded run is also an edge with d more ticks.
pub proof fn shift_edge(fs: Seq<Function>, bytes: Seq<u8>, a: RowPoint, b: RowPoint, ready: ReplayState, d: int)
    requires 0 <= d, room(a, d),
        a.call(fs, b) || a.resume(fs, b) || a.moved(fs, bytes, b, ready),
    ensures room(b, d),
        a.call(fs, b) ==> point_credit(a, d).call(fs, point_credit(b, d)),
        a.resume(fs, b) ==> point_credit(a, d).resume(fs, point_credit(b, d)),
        a.moved(fs, bytes, b, ready) ==>
            point_credit(a, d).moved(fs, bytes, point_credit(b, d), credit(ready, d)),
{
    let x = point_credit(a, d);
    let y = point_credit(b, d);
    if a.call(fs, b) {
        assert forall |i: int| 0 <= i < b.callers.len() implies #[trigger] b.callers[i].vm.fuel + d <= usize::MAX by {
            if i < a.callers.len() { assert(b.callers[i] == a.callers[i]); }
        }
        assert(ext_equal(y.callers, x.callers.push(x.active)));
    } else if a.resume(fs, b) {
        let p = a.callers.last();
        let ready = ReplayState { frame: p.vm.frame, ..a.active.vm };
        assert forall |i: int| 0 <= i < b.callers.len() implies #[trigger] b.callers[i].vm.fuel + d <= usize::MAX by {
            assert(b.callers[i] == a.callers[i]);
        }
        assert(ext_equal(y.callers, x.callers.drop_last()));
        shift_dispatch::<()>(fs, a.active.id as int, a.active.vm, a.active.vm, Ok(ReplayProgress::Returned), d);
        shift_dispatch::<()>(fs, p.id as int, ready, b.active.vm, Ok(ReplayProgress::Moved), d);
    }
    if a.moved(fs, bytes, b, ready) {
        let k = a.active.kind(fs);
        shift_dispatch::<()>(fs, a.active.id as int, ready, b.active.vm, Ok(ReplayProgress::Moved), d);
        if buffer_kind(k) {
            shift_buffer(k, bytes, &a.heaps.last(), &b.heaps.last(), a.active.vm.frame.base, a.active.vm, ready, d);
        }
        assert(ext_equal(x.callers, y.callers));
        assert(committed::<()>(fs, PRIMITIVES@, x.active.id as int, x.active.vm, credit(ready, d), y.active.vm));
    }
}

pub open spec fn trace_credit(t: RowTrace, d: int) -> RowTrace {
    RowTrace {
        points: Seq::new(t.points.len(), |i: int| point_credit(t.points[i], d)),
        ready: Seq::new(t.ready.len(), |i: int| credit(t.ready[i], d)),
    }
}

proof fn trace_room(t: RowTrace, fs: Seq<Function>, bytes: Seq<u8>, d: int, n: nat)
    requires 0 <= d, t.from_entry(fs, bytes), n < t.points.len(), t.points[0].active.vm.fuel + d <= usize::MAX,
    ensures room(t.points[n as int], d),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        trace_room(t, fs, bytes, d, i as nat);
        assert(t.edge(fs, bytes, i));
        shift_edge(fs, bytes, t.points[i], t.points[i + 1], t.ready[i], d);
    }
}

/// The recorded form. It is what the existing cost theorems consume.
pub proof fn shift_trace(t: RowTrace, fs: Seq<Function>, bytes: Seq<u8>, d: int)
    requires 0 <= d, t.points.len() > 0, t.from_entry(fs, bytes), t.points[0].active.vm.fuel + d <= usize::MAX,
    ensures trace_credit(t, d).from_entry(fs, bytes),
{
    let u = trace_credit(t, d);
    assert forall |i: int| 0 <= i < u.ready.len() implies #[trigger] u.edge(fs, bytes, i) by {
        trace_room(t, fs, bytes, d, i as nat);
        assert(t.edge(fs, bytes, i));
        shift_edge(fs, bytes, t.points[i], t.points[i + 1], t.ready[i], d);
    }
}
}

verus! {
proof fn shift_turn(fs: Seq<Function>, id: usize, a: Machine, ready: ReplayState, b: Machine, d: int)
    requires 0 <= d, ready.fuel + d <= usize::MAX,
        turned(fs, id, &a.seg, ready, &b.seg, b.at.active.vm, Outcome::Next),
    ensures turned(fs, id, &a.seg, credit(ready, d), &b.seg, credit(b.at.active.vm, d), Outcome::Next),
        b.at.active.vm.fuel <= ready.fuel,
{
    let code = fs[id as int].code@;
    let k = code[ready.frame.pc as int].kind;
    let moved = Ok::<ReplayProgress<ReplayWord>, SealFault>(ReplayProgress::Moved);
    assert(step_result(fs, id as int, ready, b.at.active.vm, moved));
    shift_dispatch(fs, id as int, ready, b.at.active.vm, moved, d);
    assert(replay_control_outcome(ready.stack, ready.frame, code.len() as usize, ready.fuel, decoded(k))
        == replay_control_outcome(ready.stack, ready.frame, code.len() as usize, credit(ready, d).fuel, decoded(k)));
}

/// A completed data step completes alike with more fuel.
proof fn shift_work(k: Kind, bytes: Seq<u8>, host: Host, a: Machine, m: Machine, d: int)
    requires 0 <= d, room(a.at, d), data_kind(k), worked(k, bytes, host, a, m, true),
    ensures worked(k, bytes, host, richer(a, d), richer(m, d), true),
        m.at.active.vm.fuel <= a.at.active.vm.fuel,
{
    let v = a.at.active.vm;
    let w = m.at.active.vm;
    let x = v.stack;
    let base = v.frame.base;
    let e = credit(v, d);
    let f = credit(w, d);
    assert(richer(m, d).heap() == m.heap() && richer(a, d).heap() == a.heap());
    let y = richer(a, d);
    let z = richer(m, d);
    assert(y.at.active.vm == e && z.at.active.vm == f);
    assert(ext_equal(z.at.callers, y.at.callers));
    match k {
        Kind::Text { .. } | Kind::Op(12..=21) => {
            assert(buffer_transition(k, bytes, &a.heap(), &m.heap(), base, x, w.stack, v.fuel, w.fuel, Ok(())));
            shift_buffer(k, bytes, &a.heap(), &m.heap(), base, v, w, d);
            assert(buffer_transition(k, bytes, &richer(a, d).heap(), &richer(m, d).heap(), base, x, f.stack,
                e.fuel, f.fuel, Ok(())));
            assert(worked(k, bytes, host, y, z, true));
        },
        Kind::Op(n) => if n <= 11 {
            crate::audit_rules::numeric_row(n);
            let r = choose |r: NumericStatus| true == r.0.is_ok() && #[trigger] computed(n, &a.seg, &m.seg, v, w, r);
            let c = choose |c: Receipt| #[trigger] numeric_completion(n, &a.seg, &m.seg, x, w.stack, v.fuel, w.fuel, c, r);
            assert(numeric_completion(n, &a.seg, &m.seg, x, f.stack, e.fuel, f.fuel, c, r));
            assert(computed(n, &y.seg, &z.seg, y.at.active.vm, z.at.active.vm, r));
            assert(worked(k, bytes, host, y, z, true));
        } else if n == 25 || n == 26 {
            crate::audit_rules::raw_rows();
            let r = choose |r: RawStatus| true == r.0.is_ok() && #[trigger] raw_instruction(
                k, &a.seg, &m.seg, base, x, w.stack, v.fuel, w.fuel, r);
            let c = choose |c: Result<(ReplayWord, RawEvent), SealFault>|
                #[trigger] raw_completion(k, &a.seg, &m.seg, x, w.stack, v.fuel, w.fuel, c, r);
            assert(raw_completion(k, &a.seg, &m.seg, x, f.stack, e.fuel, f.fuel, c, r));
            assert(raw_instruction(k, &y.seg, &z.seg, y.at.active.vm.frame.base, y.at.active.vm.stack,
                z.at.active.vm.stack, y.at.active.vm.fuel, z.at.active.vm.fuel, r));
            assert(worked(k, bytes, host, y, z, true));
        } else {
            assert(hosted(n, host, a.heap(), a.saved, e, f, true));
            assert(worked(k, bytes, host, y, z, true));
        },
        _ => {},
    }
}

/// With more fuel the same step has the same outcome, and the next state
/// differs in its fuel only.
pub proof fn shift_step(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, b: Machine, out: Outcome, d: int)
    requires 0 <= d, room(a.at, d), step(fs, bytes, host, a, b, out), !(out is Stopped),
    ensures room(b.at, d), step(fs, bytes, host, richer(a, d), richer(b, d), out),
{
    let p = a.at.active;
    let k = p.kind(fs);
    let x = richer(a, d);
    let y = richer(b, d);
    if data_kind(k) {
        let (m, ok) = choose |m: Machine, ok: bool| #[trigger] worked(k, bytes, host, a, m, ok)
            && if ok { passed(fs, m, b, out) } else { out is Stopped };
        shift_work(k, bytes, host, a, m, d);
        shift_turn(fs, m.at.active.id, m, m.at.active.vm, b, d);
        assert(ext_equal(y.at.callers, richer(m, d).at.callers));
        assert(worked(k, bytes, host, x, richer(m, d), true) && passed(fs, richer(m, d), y, out));
    } else if k is Call {
        shift_edge(fs, bytes, a.at, b.at, p.vm, d);
    } else if out is Finished {
    } else if decoded(k) == crate::control::ReplayControl::Return {
        let c = a.at.callers.last();
        shift_turn(fs, c.id, a, ReplayState { frame: c.vm.frame, ..p.vm }, b, d);
        assert(ext_equal(y.at.callers, x.at.callers.drop_last()));
        assert forall |i: int| 0 <= i < b.at.callers.len() implies
            #[trigger] b.at.callers[i].vm.fuel + d <= usize::MAX by {
            assert(b.at.callers[i] == a.at.callers[i]);
        }
    } else {
        shift_turn(fs, p.id, a, p.vm, b, d);
        assert(ext_equal(y.at.callers, x.at.callers));
    }
}

/// More fuel removes no hazard except a lack of fuel, and adds none.
pub proof fn shift_hazard(fs: Seq<Function>, bytes: Seq<u8>, host: Host, a: Machine, why: Hazard, d: int)
    requires 0 <= d, room(a.at, d),
    ensures !(why is Fuel) ==> richer(a, d).hazard(fs, bytes, host, why) == a.hazard(fs, bytes, host, why),
        richer(a, d).hazard(fs, bytes, host, Hazard::Fuel) ==> a.hazard(fs, bytes, host, Hazard::Fuel),
{}

/// A run is a chain of steps, each of them allowed by the contracts.
pub open spec fn ran(fs: Seq<Function>, bytes: Seq<u8>, host: Host, s: Seq<Machine>) -> bool {
    &&& s.len() > 0
    &&& forall |i: int| 0 <= i < s.len() - 1 ==> #[trigger] step(fs, bytes, host, s[i], s[i + 1], Outcome::Next)
}

/// The whole run with d more ticks. It has the same length, and by the
/// definition of richer the same heaps, stacks, slots, rows and files.
pub proof fn shift_run(fs: Seq<Function>, bytes: Seq<u8>, host: Host, s: Seq<Machine>, d: int, n: nat)
    requires 0 <= d, ran(fs, bytes, host, s), room(s[0].at, d), n < s.len(),
    ensures room(s[n as int].at, d),
        forall |i: int| 0 <= i < n ==>
            #[trigger] step(fs, bytes, host, richer(s[i], d), richer(s[i + 1], d), Outcome::Next),
    decreases n,
{
    if n > 0 {
        let j = n - 1;
        shift_run(fs, bytes, host, s, d, j as nat);
        assert(step(fs, bytes, host, s[j], s[j + 1], Outcome::Next));
        shift_step(fs, bytes, host, s[j], s[j + 1], Outcome::Next, d);
    }
}

/// The end of a run survives as well. It finishes in the same state, and
/// a stop for another reason than fuel names the same hazard.
pub proof fn shift_end(fs: Seq<Function>, bytes: Seq<u8>, host: Host, s: Seq<Machine>, d: int, b: Machine)
    requires 0 <= d, ran(fs, bytes, host, s), room(s[0].at, d),
    ensures step(fs, bytes, host, s.last(), b, Outcome::Finished) ==>
            step(fs, bytes, host, richer(s.last(), d), richer(b, d), Outcome::Finished),
        forall |why: Hazard| !(why is Fuel) && #[trigger] s.last().hazard(fs, bytes, host, why) ==>
            richer(s.last(), d).hazard(fs, bytes, host, why),
{
    shift_run(fs, bytes, host, s, d, (s.len() - 1) as nat);
    if step(fs, bytes, host, s.last(), b, Outcome::Finished) {
        shift_step(fs, bytes, host, s.last(), b, Outcome::Finished, d);
    }
    assert forall |why: Hazard| !(why is Fuel) && #[trigger] s.last().hazard(fs, bytes, host, why) implies
        richer(s.last(), d).hazard(fs, bytes, host, why) by {
        shift_hazard(fs, bytes, host, s.last(), why, d);
    }
}
}
