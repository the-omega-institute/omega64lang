//! The first eight rounds of a compile on the heap of the runtime. The main
//! function reads the mode twice and tests it for 3 and for 2. In modes 0
//! and 1 both tests fail and it goes on at instruction 18. These rounds use
//! no buffer. mode_entry covers them together with the state they lead to.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::replay_link::*;
use crate::control::values;
use crate::mode_heap::ModeHeap;
use crate::mode_transfer::{quota, rebase, rebased};
use crate::procedure::{Operation, ReplayStart, REPLAY_MODE};
use crate::mode_transfer::{HeapOp, mirror_step};
use crate::scalar_closure::SealFault;

verus! {
/// One round of the machine that runs, in the mode of its own heap. The
/// host hands that mode to instruction 27. mode_host describes the read in
/// the replay mode only, all other instructions do not depend on the mode.
pub(super) open spec fn mode_turn(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    out: ModeAnswer) -> bool {
    if a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        && fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Op(27) {
        &&& b.heap == a.heap && out.fault is None
        &&& exists |h: ReplayHeap| h.valid() && h.words() == a.heap.words()
            && #[trigger] mode_read(fs, bytes, a.heap.kind(), a.on(h), b.on(h), out.told)
    } else { mode_host(fs, bytes, a, b, out) }
}

pub(super) open spec fn moved() -> ModeAnswer { ModeAnswer { told: Answer::Moved, fault: None } }

/// Round i of a run, with the state before it, the state after it and its
/// answer.
pub(super) open spec fn turned(fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    i: int) -> bool {
    i + 1 < w.len() && i < o.len() && mode_turn(fs, bytes, w[i], w[i + 1], o[i])
}

pub(crate) closed spec fn ordinary_first_turn(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>) -> bool {
    w.len() == 2 && o.len() == 1 && turned(fs, bytes, w, o, 0) && o[0] == moved()
}

pub(super) proof fn first_turn_in_prefix(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>)
    requires w.len() >= 2, o.len() >= 1,
        ordinary_first_turn(fs, bytes, w.take(2), o.take(1)),
    ensures turned(fs, bytes, w, o, 0), o[0] == moved(),
{
    assert(w.take(2)[0] == w[0] && w.take(2)[1] == w[1] && o.take(1)[0] == o[0]);
}

/// The read at PC8 extends an existing prefix and leaves its segment intact.
pub(crate) closed spec fn ordinary_second_turn(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>) -> bool {
    w.len() == 6 && o.len() == 5 && turned(fs, bytes, w, o, 4) && o[4] == moved()
}

// Both states come from the root and the output of the first indexed Op27.
// No earlier replay turn is needed to construct its answer.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_first_mode_round(fs: Seq<Function>, bytes: Seq<u8>,
    first: RowPoint, next: RowPoint, heap: ModeHeap, u: DataBoundary, v: DataBoundary)
    -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires first.active.id < fs.len(),
        1 < fs[first.active.id as int].code@.len() <= usize::MAX,
        fs[first.active.id as int].code@[0].kind == Kind::Op(27),
        fs[first.active.id as int].code@[0].depth == 0,
        first.active.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 1 }),
        first.callers.len() == 0 && first.active.vm.stack.len() == 0,
        next.active.vm.frame.base == 0 && next.active.vm.stack.len() == 1,
        first.heaps.len() > 0 && first.heaps.last().valid(),
        heap.kind() == 0 && heap.words() == first.heaps.last().words(),
        next.active.id == first.active.id && next.callers == first.callers,
        u.matches_point(first, u.segment),
        v == (DataBoundary { vm: next.active.vm, ..u }),
        u.applied(Kind::Op(27), 0, bytes, v, Operation::Intrinsic(Ok(()))),
        u.control(Kind::Op(27), fs[first.active.id as int].code@.len() as usize,
            v, Operation::Intrinsic(Ok(())), Some((Ok(ReplayProgress::Moved), None))),
    ensures out.0.len() == 2 && out.1.len() == 1 && ordinary_first_turn(fs, bytes, out.0, out.1),
        out.0[0] == (ModeMachine { id: first.active.id, vm: first.active.vm, slots: first.active.slots,
            heap, segment: u.segment, files: first.files, callers: Seq::empty() }),
        out.0[1] == (ModeMachine { vm: next.active.vm, ..out.0[0] }),
        out.1[0] == (ModeAnswer { told: Answer::Moved, fault: None }),
{
    let a = ModeMachine { id: first.active.id, vm: first.active.vm, slots: first.active.slots,
        heap, segment: u.segment, files: first.files, callers: Seq::empty() };
    let b = ModeMachine { vm: next.active.vm, ..a };
    let h = first.heaps.last();
    assert(u == a.on(h).b && v == b.on(h).b);
    crate::procedure::value_limit();
    let height = b.vm.stack.len() - b.vm.frame.base;
    assert(height == 1 && 0 <= height <= VALUE_LIMIT);
    assert(answer((Ok(ReplayProgress::Moved), None), b.vm) == Answer::Moved);
    assert(mode_read(fs, bytes, 0, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    (seq![a, b], seq![moved()])
}

/// The host makes the next round after each that moved. As in mode_block,
/// nothing is said about any answer.
pub(super) open spec fn launching(fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>)
    -> bool {
    forall |i: int| 0 <= i < 8 && (i > 0 ==> o[i - 1] == moved()) ==> #[trigger] turned(fs, bytes, w, o, i)
}

/// The state before round i. Each test reads the mode (2 ticks), puts the
/// number to compare (1), compares (4) and branches (1). The first one, for
/// mode 3, starts at instruction 0 and leads to 8. The second one, for mode
/// 2, starts there and leads to 18.
pub(super) open spec fn launch_at(p: Plain, mode: u64, i: int) -> Plain {
    let k = if i < 4 { 0usize } else { 8usize };
    let t = if i < 4 { 3u64 } else { 2u64 };
    let n = if i < 4 { i } else { i - 4 };
    let from = if i < 4 { p.paid } else { p.paid + 8 };
    let x = Words::Put(mode, Box::new(Words::Empty));
    if n == 0 { Plain { pc: k, paid: from, ..p } }
    else if n == 1 { Plain { pc: (k + 1) as usize, x, paid: from + 2, ..p } }
    else if n == 2 { Plain { pc: (k + 2) as usize, x: Words::Put(t, Box::new(x)), paid: from + 3, ..p } }
    else if n == 3 {
        Plain { pc: (k + 3) as usize, x: Words::Put(0, Box::new(Words::Empty)), paid: from + 7, ..p }
    } else { Plain { pc: 18, paid: from + 8, ..p } }
}

/// Before the first round. The start of the run has charged three ticks.
pub(super) open spec fn at_start(p: Plain, main: usize, s: Seq<u8>, g: Seq<u8>) -> bool {
    &&& p.id == main && p.pc == 0 && p.paid == 3 && p.depth == 1 && p.rest is Bottom && p.x == Words::Empty
    &&& p.h.len() == 6 && p.h[1] == cells(s) && p.h[2] == cells(g)
    &&& p.h[0].len() == 0 && p.h[3].len() == 0 && p.h[4].len() == 0 && p.h[5].len() == 0
    &&& p.live() == s.len() + g.len() && p.live() <= quota()
}

spec fn kind_of(fs: Seq<Function>, p: Plain) -> Kind { fs[p.id as int].code@[p.pc as int].kind }

/// The instructions of the eight rounds.
proof fn launch_kinds(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, mode: u64, main: usize, names: usize,
    render: usize, i: int)
    requires main_render_code(fs, bytes, main, names, render), mode <= 1, 0 <= i < 8, p.id == main,
        p.x == Words::Empty,
    ensures kind_of(fs, launch_at(p, mode, i)) == (if i % 4 == 0 { Kind::Op(27) }
            else if i == 1 { Kind::Local(crate::control::Local::Push(3)) }
            else if i == 5 { Kind::Local(crate::control::Local::Push(2)) }
            else if i % 4 == 2 { Kind::Op(10) } else if i == 3 { Kind::If(8) } else { Kind::If(18) }),
        i % 4 != 0 ==> launch_at(p, mode, i).turn(fs, bytes) == Turn::Go(launch_at(p, mode, i + 1)),
{}

/// A round of the replay machine, with the mode given to instruction 27.
spec fn replay_turn(fs: Seq<Function>, bytes: Seq<u8>, mode: u64, m: Machine, n: Machine, out: Answer, i: int)
    -> bool {
    if i % 4 == 0 { mode_read(fs, bytes, mode, m, n, out) } else { host(fs, bytes, m, n, out) }
}

proof fn launch_step(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine, p: Plain,
    mode: u64, main: usize, names: usize, render: usize, i: int, out: Answer)
    requires main_render_code(fs, bytes, main, names, render), mode <= 1, 0 <= i < 8, p.id == main,
        p.x == Words::Empty, p.depth == 1, 0 <= p.paid, p.paid + 16 <= total,
        poised(fs, total, m, launch_at(p, mode, i)), replay_turn(fs, bytes, mode, m, n, out, i),
    ensures out == Answer::Moved, poised(fs, total, n, launch_at(p, mode, i + 1)),
{
    let a = launch_at(p, mode, i);
    launch_kinds(fs, bytes, p, mode, main, names, render, i);
    round_moves(fs, bytes, mode, total, m, n, a, launch_at(p, mode, i + 1), out);
}

/// The same round on the runtime heap.
proof fn mode_launch_step(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, b: ModeMachine,
    p: Plain, main: usize, names: usize, render: usize, i: int, out: ModeAnswer)
    requires main_render_code(fs, bytes, main, names, render), a.heap.kind() <= 1, 0 <= i < 8, p.id == main,
        p.x == Words::Empty, p.depth == 1, 0 <= p.paid, p.paid + 16 <= total,
        mode_poised(fs, total, a, launch_at(p, a.heap.kind(), i)), mode_turn(fs, bytes, a, b, out),
    ensures out == moved(), b.heap == a.heap, mode_poised(fs, total, b, launch_at(p, a.heap.kind(), i + 1)),
{
    let mode = a.heap.kind();
    let q = launch_at(p, mode, i);
    let z = launch_at(p, mode, i + 1);
    launch_kinds(fs, bytes, p, mode, main, names, render, i);
    poised_live(fs, total, a, q);
    if i % 4 == 0 {
        let h = choose |h: ReplayHeap| h.valid() && h.words() == a.heap.words()
            && #[trigger] mode_read(fs, bytes, mode, a.on(h), b.on(h), out.told);
        let c = p.counted(h.used() as int);
        same_heap(fs, total, a, rebased(&a.heap), h, q.counted(a.heap.active() as int));
        assert(launch_at(c, mode, i) == q.counted(h.used() as int));
        launch_step(fs, bytes, total, a.on(h), b.on(h), c, mode, main, names, render, i, out.told);
        assert(launch_at(c, mode, i + 1) == z.counted(h.used() as int));
        rebase(&b.heap);
        same_heap(fs, total, b, h, rebased(&b.heap), z.counted(h.used() as int));
    } else {
        assert(rebased(&a.heap).words().len() <= 2_000_001) by { crate::buffer_rules::replay_limits(); }
        mode_mirrored(fs, bytes, total, a, b, q, z, out);
    }
}

/// Both machines before round 0, from the premises that loaded and begin_replay
/// give.
proof fn launch_start(fs: Seq<Function>, s: Seq<u8>, table: Seq<u8>, root: ReplayStart, mode: u64,
    r: ReplayHeap, h: ModeHeap) -> (p: Plain)
    requires root.initial(fs, s, 500_000_000), loaded(mode, s, table, &r, &h),
    ensures poised(fs, 500_000_000, prepared(root, r), p), p.id == root.id,
        mode_poised(fs, 500_000_000, ModeMachine::of(prepared(root, r), h), p),
        at_start(p, root.id, s, startup_table(mode, table)),
{
    let (m, p) = launched(fs, s, 500_000_000, root);
    assert(ext_equal(m.callers, Seq::empty()));
    assert(m == root_machine(root));
    let b = Plain { h: Seq::new(6, |j: int| r.words()[j]@), used: r.used() as int, ..p };
    assert(poised(fs, 500_000_000, prepared(root, r), b));
    reveal_with_fuel(live, 7);
    mode_enter(fs, 500_000_000, prepared(root, r), b, h);
    b
}

/// Every run of the machine that runs makes these eight rounds. It starts
/// from the state that load_inputs prepares. No answer is assumed. The
/// buffers are the same heap in all nine states.
pub(super) proof fn mode_rounds(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, mode: u64, r: ReplayHeap, h: ModeHeap, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    main: usize, names: usize, render: usize) -> (p: Plain)
    requires root.initial(fs, s, 500_000_000), main_render_code(fs, bytes, main, names, render),
        mode <= 1, loaded(mode, s, table, &r, &h), w[0] == ModeMachine::of(prepared(root, r), h),
        launching(fs, bytes, w, o),
    ensures w.len() > 8, o.len() >= 8, at_start(p, main, s, startup_table(mode, table)),
        forall |i: int| 0 <= i < 8 ==> #[trigger] o[i] == moved(),
        forall |i: int| 0 <= i <= 8 ==> (#[trigger] w[i]).heap == h
            && mode_poised(fs, 500_000_000, w[i], launch_at(p, mode, i))
            && w[i].vm.fuel + launch_at(p, mode, i).paid == 500_000_000,
{
    let p = launch_start(fs, s, table, root, mode, r, h);
    rounds_from(fs, bytes, 500_000_000, w, o, p, h, main, names, render, 8);
    p
}

proof fn rounds_from(fs: Seq<Function>, bytes: Seq<u8>, total: int, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    p: Plain, h: ModeHeap, main: usize, names: usize, render: usize, n: int)
    requires main_render_code(fs, bytes, main, names, render), h.kind() <= 1, 0 <= n <= 8, p.id == main,
        p.x == Words::Empty, p.pc == 0, p.depth == 1, 0 <= p.paid, p.paid + 16 <= total,
        w[0].heap == h, mode_poised(fs, total, w[0], p), launching(fs, bytes, w, o),
    ensures n > 0 ==> w.len() > n && o.len() >= n,
        forall |i: int| 0 <= i < n ==> #[trigger] o[i] == moved(),
        forall |i: int| 0 <= i <= n ==> (#[trigger] w[i]).heap == h
            && mode_poised(fs, total, w[i], launch_at(p, h.kind(), i)),
    decreases n,
{
    if n == 0 { assert(launch_at(p, h.kind(), 0) == p); } else {
        rounds_from(fs, bytes, total, w, o, p, h, main, names, render, n - 1);
        assert(turned(fs, bytes, w, o, n - 1));
        mode_launch_step(fs, bytes, total, w[n - 1], w[n], p, main, names, render, n - 1, o[n - 1]);
    }
}

/// A round without a buffer instruction stays a round when the runtime heap
/// takes the place of the replay heap. All else in the states is the same.
proof fn round_on(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine, p: Plain, h: ModeHeap,
    main: usize, names: usize, render: usize, i: int)
    requires main_render_code(fs, bytes, main, names, render), h.kind() <= 1, 0 <= i < 8, p.id == main,
        p.x == Words::Empty, p.depth == 1, p.rest is Bottom,
        poised(fs, total, m, launch_at(p, h.kind(), i)),
        replay_turn(fs, bytes, h.kind(), m, n, Answer::Moved, i),
        h.valid(), h.balanced(), h.active() <= quota(),
    ensures n.b.heap == m.b.heap, mode_turn(fs, bytes, ModeMachine::of(m, h), ModeMachine::of(n, h), moved()),
{
    let q = launch_at(p, h.kind(), i);
    let mode = if i % 4 == 0 { h.kind() } else { REPLAY_MODE };
    let k = kind_of(fs, q);
    let len = fs[m.id as int].code@.len() as usize;
    launch_kinds(fs, bytes, p, h.kind(), main, names, render, i);
    crate::procedure::arrived_height(fs, PRIMITIVES@, q.id as int, point(m.b.vm));
    rebase(&h);
    let g = rebased(&h);
    let a = ModeMachine::of(m, h);
    let b = ModeMachine::of(n, h);
    if i % 4 == 3 {
        let (mid, r) = choose |mid: DataBoundary, r: DispatchStatus| #[trigger] controlled(k, len, m.b, mid, r)
            && if r.0 == Ok::<_, SealFault>(ReplayProgress::Returned) && m.callers.len() > 0 {
                resumed(fs, m.callers, mid, n, Answer::Moved)
            } else { n == (Machine { b: mid, ..m }) && Answer::Moved == answer(r, mid.vm) };
        assert(controlled(k, len, a.on(g).b, DataBoundary { heap: g, ..mid }, r));
        assert(host(fs, bytes, a.on(g), b.on(g), Answer::Moved));
    } else {
        let (op, r) = choose |op: Operation, r: Option<DispatchStatus>| {
            &&& m.b.applied(k, mode, bytes, n.b, op)
            &&& #[trigger] m.b.control(k, len, n.b, op, r)
            &&& Answer::Moved == match r { Some(s) => answer(s, n.b.vm), None => failure(op) }
        };
        assert(a.on(g).b.applied(k, mode, bytes, b.on(g).b, op));
        assert(a.on(g).b.control(k, len, b.on(g).b, op, r));
        if i % 4 == 0 { assert(mode_read(fs, bytes, mode, a.on(g), b.on(g), Answer::Moved)); }
        else { assert(host(fs, bytes, a.on(g), b.on(g), Answer::Moved)); }
    }
}

/// The four rounds of one test, from what mode_block says about them.
proof fn replay_four(fs: Seq<Function>, bytes: Seq<u8>, total: int, v: Seq<Machine>, out: Seq<Answer>, p: Plain,
    h: ModeHeap, main: usize, names: usize, render: usize, k: int)
    requires main_render_code(fs, bytes, main, names, render), h.kind() <= 1, k == 0 || k == 4, p.id == main,
        p.x == Words::Empty, p.depth == 1, p.rest is Bottom, 0 <= p.paid, p.paid + 16 <= total,
        poised(fs, total, v[k], launch_at(p, h.kind(), k)), mode_block(fs, bytes, h.kind(), v, out, k),
        h.valid(), h.balanced(), h.active() <= quota(),
    ensures k + 4 < v.len(), k + 3 < out.len(), out[k + 3] == Answer::Moved,
        poised(fs, total, v[k + 4], launch_at(p, h.kind(), k + 4)), ({
            let on = |i: int| ModeMachine::of(v[i], h);
            &&& mode_turn(fs, bytes, on(k), on(k + 1), moved()) && mode_turn(fs, bytes, on(k + 1), on(k + 2), moved())
            &&& mode_turn(fs, bytes, on(k + 2), on(k + 3), moved())
            &&& mode_turn(fs, bytes, on(k + 3), on(k + 4), moved())
        }),
{
    replay_step(fs, bytes, total, v[k], v[k + 1], p, h, main, names, render, k, out[k]);
    replay_step(fs, bytes, total, v[k + 1], v[k + 2], p, h, main, names, render, k + 1, out[k + 1]);
    replay_step(fs, bytes, total, v[k + 2], v[k + 3], p, h, main, names, render, k + 2, out[k + 2]);
    replay_step(fs, bytes, total, v[k + 3], v[k + 4], p, h, main, names, render, k + 3, out[k + 3]);
}

/// The rounds that business_branch and mode_launched speak about, read on
/// the runtime heap. Under the premises of mode_launched, unchanged, they
/// are a run of the machine that runs. Each of its states has the stack, the
/// frame and the fuel of the replay, and the heap from load_inputs. So the
/// premise launching of mode_rounds and mode_entry can be met, and v[8] with h
/// is the state that this run reaches.
pub(super) proof fn replay_rounds(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, mode: u64, r: ReplayHeap, h: ModeHeap, v: Seq<Machine>, out: Seq<Answer>,
    main: usize, names: usize, render: usize) -> (w: Seq<ModeMachine>)
    requires root.initial(fs, s, 500_000_000), main_render_code(fs, bytes, main, names, render),
        mode <= 1, loaded(mode, s, table, &r, &h), mode_block(fs, bytes, mode, v, out, 0),
        v[0] == prepared(root, r),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, mode, v, out, 4),
    ensures v.len() > 8, w.len() == 9, w[0] == ModeMachine::of(prepared(root, r), h),
        forall |i: int| 0 <= i <= 8 ==> #[trigger] w[i] == ModeMachine::of(v[i], h),
        launching(fs, bytes, w, Seq::new(8, |i: int| moved())),
{
    hide(mode_turn);
    hide(mode_block);
    let p = launch_start(fs, s, table, root, mode, r, h);
    let w = Seq::new(9, |i: int| ModeMachine::of(v[i], h));
    let o = Seq::new(8, |i: int| moved());
    assert(launch_at(p, mode, 0) == p);
    replay_four(fs, bytes, 500_000_000, v, out, p, h, main, names, render, 0);
    replay_four(fs, bytes, 500_000_000, v, out, p, h, main, names, render, 4);
    assert forall |i: int| 0 <= i < 8 implies #[trigger] turned(fs, bytes, w, o, i) by {
        assert(mode_turn(fs, bytes, ModeMachine::of(v[i], h), ModeMachine::of(v[i + 1], h), moved()));
    }
    w
}

proof fn replay_step(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine, p: Plain,
    h: ModeHeap, main: usize, names: usize, render: usize, i: int, out: Answer)
    requires main_render_code(fs, bytes, main, names, render), h.kind() <= 1, 0 <= i < 8, p.id == main,
        p.x == Words::Empty, p.depth == 1, p.rest is Bottom, 0 <= p.paid, p.paid + 16 <= total,
        poised(fs, total, m, launch_at(p, h.kind(), i)), replay_turn(fs, bytes, h.kind(), m, n, out, i),
        h.valid(), h.balanced(), h.active() <= quota(),
    ensures out == Answer::Moved, poised(fs, total, n, launch_at(p, h.kind(), i + 1)),
        mode_turn(fs, bytes, ModeMachine::of(m, h), ModeMachine::of(n, h), moved()),
{
    launch_step(fs, bytes, total, m, n, p, h.kind(), main, names, render, i, out);
    round_on(fs, bytes, total, m, n, p, h, main, names, render, i);
}

/// From the state that load_inputs prepares to the call of the names
/// function in one theorem. A user meets neither the mode tests nor a
/// replay heap that runs.
pub(super) proof fn mode_entry(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, mode: u64, r: ReplayHeap, h: ModeHeap, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    main: usize, names: usize, render: usize) -> (q: Plain)
    requires root.initial(fs, s, 500_000_000), main_render_code(fs, bytes, main, names, render),
        mode <= 1, loaded(mode, s, table, &r, &h), w[0] == ModeMachine::of(prepared(root, r), h),
        launching(fs, bytes, w, o),
    ensures w.len() > 8, w[8].heap == h, mode_poised(fs, 500_000_000, w[8], q),
        q.id == main, q.pc == 18, q.paid == 19, q.depth == 1, q.rest is Bottom, q.x == Words::Empty,
        q.h.len() == 6, q.h[1] == cells(s), q.h[2] == cells(startup_table(mode, table)),
        q.live() == s.len() + startup_table(mode, table).len(), q.live() <= quota(),
{
    let p = mode_rounds(fs, bytes, s, table, root, mode, r, h, w, o, main, names, render);
    assert(w[8].heap == h);
    launch_at(p, mode, 8)
}
}

verus! {
impl Waiting {
    spec fn launch_frame(self) -> RowFrame {
        RowFrame { id: self.id, vm: self.vm, slots: self.slots }
    }
}

impl ModeMachine {
    spec fn launch_point(self, heaps: Seq<ReplayHeap>) -> RowPoint {
        RowPoint {
            active: RowFrame { id: self.id, vm: self.vm, slots: self.slots },
            callers: Seq::new(self.callers.len(), |i: int| self.callers[i].launch_frame()),
            heaps,
            files: self.files,
        }
    }
}

// Read the actual completion even for read_mode. Its heap witness is used
// only for the non-buffer contract; the projected heap stays on the path.
#[verifier::spinoff_prover]
proof fn launch_data_edge(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    heaps: Seq<ReplayHeap>)
    requires a.heap.kind() == 0, a.id < fs.len(),
        a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        a.segment.shaped(), heaps.len() > 0, heaps.last().valid(),
        mode_turn(fs, bytes, a, b, moved()),
        matches!(a.launch_point(heaps).active.kind(fs), Kind::Local(_) | Kind::Op(0 | 10 | 11 | 27)),
    ensures ({
        let p = a.launch_point(heaps);
        let q = b.launch_point(heaps);
        &&& b.heap == a.heap && b.segment.shaped()
        &&& p.vm_step(fs, bytes, q)
        &&& RowTrace::ordinary_operation(fs, bytes, p, q, a.segment, b.segment)
        &&& b.callers == a.callers && b.slots.len() == a.slots.len()
        &&& q.active.id == p.active.id && q.active.vm.frame.pc == p.active.vm.frame.pc + 1
        &&& if let Kind::Local(l) = p.active.kind(fs) {
            q.active.vm.stack == crate::control::local_stack(l, p.active.vm.stack, p.active.slots)
        } else { true }
        &&& p.active.kind(fs) == Kind::Op(27) ==> q.active.vm.stack == p.active.vm.stack.push(arg(0))
        &&& p.active.kind(fs) == Kind::Op(10) ==> q.active.vm.stack.last().value
            == if p.active.vm.stack[p.active.vm.stack.len()-2].value == p.active.vm.stack.last().value { 1u64 } else { 0u64 }
    }),
{
    let p = a.launch_point(heaps);
    let q = b.launch_point(heaps);
    let k = p.active.kind(fs);
    let len = fs[a.id as int].code@.len() as usize;
    let mode = if k == Kind::Op(27) { 0u64 } else { REPLAY_MODE };
    let h = if k == Kind::Op(27) {
        choose |h: ReplayHeap| h.valid() && h.words() == a.heap.words()
            && #[trigger] mode_read(fs, bytes, 0, a.on(h), b.on(h), Answer::Moved)
    } else {
        choose |h: ReplayHeap| h.valid() && h.words() == a.heap.words()
            && #[trigger] host(fs, bytes, a.on(h), b.on(h), Answer::Moved)
    };
    let u = a.on(h).b;
    let z = b.on(h).b;
    let (op, d) = choose |op: Operation, d: Option<DispatchStatus>| {
        &&& u.applied(k, mode, bytes, z, op)
        &&& #[trigger] u.control(k, len, z, op, d)
        &&& Answer::Moved == match d { Some(s) => answer(s, z.vm), None => failure(op) }
    };
    assert(b.id == a.id && b.callers == a.callers);
    assert(d.is_some()) by {
        if d.is_none() {
            assert(failure(op) != Answer::Moved);
        }
    }
    assert(op.completed());
    let s = a.on(heaps.last()).b;
    let t = b.on(heaps.last()).b;
    assert(s == (DataBoundary { heap: heaps.last(), ..u }));
    assert(t == (DataBoundary { heap: heaps.last(), ..z }));
    assert(!buffer_kind(k));
    assert(s.applied(k, mode, bytes, t, op));
    if k != Kind::Op(27) {
        match k {
            Kind::Local(_) => assert(op is Intrinsic),
            _ => assert(op is Numeric),
        }
    }
    assert(s.applied(k, 0, bytes, t, op));
    assert(s.control(k, len, t, op, d));
    assert(s.matches_point(p, a.segment) && t.matches_point(q, b.segment));
    assert(d.unwrap().0 == Ok(ReplayProgress::Moved));
    let ready = p.dispatch_input(fs, q);
    assert(step_result::<()>(fs, a.id as int, ready, q.active.vm, Ok(ReplayProgress::Moved)));
    if let Kind::Op(n @ (0 | 10 | 11)) = k {
        assert(record_result(k, p.active.vm, ready, &a.segment, &b.segment));
        assert(p.record_step(fs, bytes, q, &a.segment, &b.segment));
        p.record_move(fs, bytes, q, &a.segment, &b.segment);
        record_output(k, p.active.vm, ready, &a.segment, &b.segment);
        crate::audit_rules::numeric_row(n);
    } else if k == Kind::Op(27) {
        crate::audit_rules::mode_row();
        assert(a.vm.stack.take(a.vm.stack.len() as int) =~= a.vm.stack);
        assert(p.data_done(fs, bytes, q, ready));
    } else {
        assert(p.record_step(fs, bytes, q, &a.segment, &b.segment));
        p.record_move(fs, bytes, q, &a.segment, &b.segment);
    }
    assert(p.vm_step(fs, bytes, q));
    assert(RowTrace::ordinary_operation(fs, bytes, p, q, a.segment, b.segment));
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_second_mode_round(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, p: RowPoint, value: u64, fuel: usize)
    -> (out: (RowPoint, Seq<ModeMachine>, Seq<ModeAnswer>))
    requires w.len() == 5, o.len() == 4,
        p.active == (RowFrame { id: w[4].id, vm: w[4].vm, slots: w[4].slots }),
        p.files == w[4].files, p.callers.len() == 0, w[4].callers.len() == 0,
        p.heaps.len() > 0 && p.heaps.last().valid(),
        w[4].heap.kind() == 0 && w[4].heap.words() == p.heaps.last().words(),
        w[4].segment.shaped(), w[4].id < fs.len(),
        9 < fs[w[4].id as int].code@.len() <= usize::MAX,
        fs[w[4].id as int].code@[8].kind == Kind::Op(27),
        fs[w[4].id as int].code@[8].depth == 0,
        w[4].vm.frame.pc == 8 && w[4].vm.frame.base == 0 && w[4].vm.stack.len() == 0,
        value == 0 && fuel + 2 == w[4].vm.fuel,
    ensures ({
        let (q, turns, answers) = out;
        &&& turns.len() == 6 && answers.len() == 5
        &&& ordinary_second_turn(fs, bytes, turns, answers)
        &&& turns.take(5) == w && answers.take(4) == o
        &&& q == (RowPoint { active: RowFrame { vm: turns[5].vm, ..p.active }, ..p })
        &&& turns[5] == (ModeMachine { vm: q.active.vm, ..w[4] })
        &&& q.active.vm.frame == (crate::control::ReplayFrame { pc: 9, ..p.active.vm.frame })
        &&& q.active.vm.stack == seq![ReplayWord { value, origin: None }]
        &&& q.active.vm.fuel == fuel
        &&& p.vm_step(fs, bytes, q)
        &&& RowTrace::ordinary_operation(fs, bytes, p, q, w[4].segment, w[4].segment)
    }),
{
    let a = w[4];
    let k = Kind::Op(27);
    let stack = a.vm.stack.push(ReplayWord { value, origin: None });
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: 9, ..a.vm.frame }, stack, fuel };
    let b = ModeMachine { vm, ..a };
    let h = p.heaps.last();
    let m = a.on(h);
    let n = b.on(h);
    let len = fs[a.id as int].code@.len() as usize;
    let op = Operation::Intrinsic(Ok(()));
    let done = (Ok(ReplayProgress::Moved), None);
    crate::audit_rules::mode_row();
    crate::procedure::value_limit();
    assert(a.vm.stack.take(0) =~= a.vm.stack);
    assert(stack =~= seq![ReplayWord { value, origin: None }]);
    assert(crate::procedure::intrinsic_result(k, value, 0, a.vm.stack, a.slots, a.vm.fuel,
        stack, a.slots, fuel, Ok(())));
    assert(m.b.applied(k, value, bytes, n.b, op));
    assert(m.b.control(k, len, n.b, op, Some(done)));
    assert(answer(done, vm) == Answer::Moved);
    assert(mode_read(fs, bytes, value, m, n, Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, p.heaps);
    let q = b.launch_point(p.heaps);
    assert(a.launch_point(p.heaps).callers =~= p.callers);
    assert(p == a.launch_point(p.heaps));
    assert(q.callers == p.callers);
    let turns = w.push(b);
    let answers = o.push(moved());
    assert(turns.take(5) =~= w && answers.take(4) =~= o);
    assert(turned(fs, bytes, turns, answers, 4));
    (q, turns, answers)
}

#[verifier::spinoff_prover]
proof fn launch_control_edge(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    heaps: Seq<ReplayHeap>)
    requires a.id < fs.len(), a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        a.segment.shaped(), heaps.len() > 0, heaps.last().valid(),
        valid_program(fs, PRIMITIVES@), mode_turn(fs, bytes, a, b, moved()),
        matches!(a.launch_point(heaps).active.kind(fs),
            Kind::Call(_) | Kind::Finish | Kind::If(_) | Kind::Loop | Kind::Break(_)
            | Kind::End(Some(0)) | Kind::End(Some(4))),
        a.launch_point(heaps).active.kind(fs) == Kind::Finish ==> ({
            let p = a.callers.last();
            &&& a.callers.len() > 0 && p.id < fs.len()
            &&& p.vm.frame.pc < fs[p.id as int].code@.len() <= usize::MAX
            &&& fs[p.id as int].code@[p.vm.frame.pc as int].kind == Kind::Call(a.id)
        }),
    ensures ({
        let p = a.launch_point(heaps);
        let q = b.launch_point(heaps);
        &&& b.heap == a.heap && b.segment.shaped()
        &&& p.vm_step(fs, bytes, q)
        &&& RowTrace::ordinary_operation(fs, bytes, p, q, a.segment, b.segment)
        &&& if let Kind::End(Some(head)) = p.active.kind(fs) {
            &&& b.id == a.id && b.callers == a.callers && b.slots == a.slots
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: head, ..a.vm.frame })
            &&& b.vm.stack == a.vm.stack && b.vm.fuel == a.vm.fuel
            &&& b.segment == a.segment && b.files == a.files
        } else { true }
        &&& if let Kind::Call(callee) = p.active.kind(fs) {
            &&& q.active.id == callee && q.active.vm.frame.pc == 0
            &&& b.slots.len() == fs[callee as int].slots
            &&& b.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
        } else if p.active.kind(fs) == Kind::Finish {
            &&& q.active.id == p.callers.last().id && q.active.vm.frame.pc == p.callers.last().vm.frame.pc + 1
            &&& b.callers == a.callers.drop_last() && b.slots == p.callers.last().slots
        } else { true }
        &&& if let Kind::If(dst) = p.active.kind(fs) {
            &&& b.id == a.id && b.callers == a.callers && b.slots == a.slots
            &&& b.vm.stack == a.vm.stack.drop_last()
            &&& b.vm.frame.pc as int == if a.vm.stack.last().value != 0 { a.vm.frame.pc + 1 }
                else { dst as int }
        } else { true }
    }),
{
    let p = a.launch_point(heaps);
    let q = b.launch_point(heaps);
    let k = p.active.kind(fs);
    let len = fs[a.id as int].code@.len() as usize;
    let h = choose |h: ReplayHeap| h.valid() && h.words() == a.heap.words()
        && #[trigger] host(fs, bytes, a.on(h), b.on(h), Answer::Moved);
    let u = a.on(h);
    let z = b.on(h);
    if let Kind::Call(callee) = k {
        let r = choose |r| #[trigger] entering(fs, a.id, callee, u.b, z.b, r)
            && if r == Some(Ok::<(), Fault>(())) {
                z.id == callee && z.callers == u.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
            } else { Answer::Moved == Answer::Stopped };
        assert(r == Some(Ok::<(), Fault>(())));
        assert(crate::procedure::valid_function(fs, PRIMITIVES@, callee as int));
        assert(q.callers =~= p.callers.push(p.active));
        assert(p.call(fs, q));
    } else {
        let (m, r) = choose |m: DataBoundary, r: DispatchStatus|
            #[trigger] controlled(k, len, u.b, m, r)
            && if r.0 == Ok::<_, SealFault>(ReplayProgress::Returned) && u.callers.len() > 0 {
                resumed(fs, u.callers, m, z, Answer::Moved)
            } else { z == (Machine { b: m, ..u }) && Answer::Moved == answer(r, m.vm) };
        if k == Kind::Finish {
            assert(r.0 == Ok::<_, SealFault>(ReplayProgress::Returned));
            assert(m.vm == a.vm);
            let par = a.callers.last();
            let at = DataBoundary { vm: ReplayState { frame: par.vm.frame, ..m.vm }, slots: par.slots, ..m };
            let d = choose |d: DispatchStatus| #[trigger] controlled(Kind::Call(a.id),
                fs[par.id as int].code@.len() as usize, at, z.b, d)
                && Answer::Moved == answer(d, z.b.vm);
            assert(d.0 == Ok(ReplayProgress::Moved));
            assert(q.callers =~= p.callers.drop_last());
            assert(step_result::<()>(fs, a.id as int, a.vm, a.vm, Ok(ReplayProgress::Returned)));
            assert(step_result::<()>(fs, par.id as int, at.vm, b.vm, Ok(ReplayProgress::Moved)));
            assert(p.resume(fs, q));
        } else {
            assert(r.0 != Ok(ReplayProgress::Returned));
            assert(z.b == m && r.0 == Ok(ReplayProgress::Moved));
            assert(z.id == u.id && z.callers == u.callers && q.callers == p.callers);
            assert(q.active.slots == p.active.slots && q.files == p.files);
            if let Kind::If(_) = k {
                assert(p.active.recorded_control(fs, q.active.vm, &a.segment, &b.segment, r));
                assert(p.record_step(fs, bytes, q, &a.segment, &b.segment));
                p.record_move(fs, bytes, q, &a.segment, &b.segment);
            } else {
                assert(a.segment == b.segment);
                assert(step_result::<()>(fs, a.id as int, a.vm, b.vm, Ok(ReplayProgress::Moved)));
            }
        }
    }
    assert(p.vm_step(fs, bytes, q));
}

pub(super) open spec fn projected_buffer_kind(k: Kind, bytes: Seq<u8>) -> bool {
    matches!(k, Kind::Op(12 | 13 | 14 | 16)) || match k {
        Kind::Text { start, end } => start <= end <= bytes.len(),
        _ => false,
    }
}

pub(super) open spec fn projected_buffer_growth(k: Kind) -> nat {
    match k {
        Kind::Text { start, end } => (end - start) as nat,
        Kind::Op(16) => 1,
        _ => 0,
    }
}

proof fn launch_gain(k: Kind, bytes: Seq<u8>, words: Seq<alloc::vec::Vec<u64>>, args: Seq<ReplayWord>)
    requires projected_buffer_kind(k, bytes),
    ensures (HeapOp { kind: k, args }).gain(bytes, words) == projected_buffer_growth(k),
{}

#[verifier::spinoff_prover]
proof fn launch_buffer_edge(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    heaps: Seq<ReplayHeap>) -> (next: ReplayHeap)
    requires a.heap.kind() == 0, a.id < fs.len(),
        a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        a.segment.shaped(), heaps.len() > 0, heaps.last().valid(), a.heap.valid(),
        heaps.last().words() == a.heap.words(), crate::mode_heap::covered(&heaps.last(), &a.heap),
        mode_turn(fs, bytes, a, b, moved()),
        ({
            let k = a.launch_point(heaps).active.kind(fs);
            &&& projected_buffer_kind(k, bytes)
            &&& heaps.last().used() + projected_buffer_growth(k) <= quota()
        }),
    ensures ({
        let p = a.launch_point(heaps);
        let q = b.launch_point(heaps.push(next));
        &&& next.valid() && b.heap.valid() && b.heap.kind() == 0
        &&& next.words() == b.heap.words() && crate::mode_heap::covered(&next, &b.heap)
        &&& next.used() <= heaps.last().used() + projected_buffer_growth(p.active.kind(fs))
        &&& matches!(p.active.kind(fs), Kind::Op(13 | 14)) ==> next == heaps.last()
        &&& b.segment == a.segment && b.id == a.id && b.callers == a.callers && b.slots == a.slots
        &&& p.vm_step(fs, bytes, q)
        &&& RowTrace::ordinary_operation(fs, bytes, p, q, a.segment, b.segment)
        &&& q.active.vm.frame.pc == p.active.vm.frame.pc + 1
    }),
{
    use crate::mode_heap::ModeFault;
    use crate::procedure::{DataFault, buffer_completion, can_invoke, data_cost, output_status};
    let h = heaps.last();
    let p = a.launch_point(heaps);
    let k = p.active.kind(fs);
    let len = fs[a.id as int].code@.len() as usize;
    let g = rebased(&a.heap);
    assert(mode_host(fs, bytes, a, b, moved()));
    let (told, d) = choose |told: Result<(), DataFault<ModeFault>>, d: Option<DispatchStatus>| {
        &&& #[trigger] mode_buffered(k, bytes, a, b, told)
        &&& #[trigger] a.on(g).b.control(k, len, b.on(g).b, finished(told), d)
        &&& moved() == match d {
            Some(r) => ModeAnswer { told: answer(r, b.vm), fault: None },
            None => ModeAnswer { told: Answer::Stopped, fault: match told {
                Err(DataFault::Host(e)) => Some(e), _ => None,
            } },
        }
    };
    assert(d.unwrap().0 == Ok(ReplayProgress::Moved));
    assert(told.is_ok());
    assert(can_invoke(k, PRIMITIVES@, a.heap.size() as usize, a.vm.frame.base, a.vm.stack, a.vm.fuel));
    let result = choose |o| #[trigger] mode_completion(k, bytes, a, b, o, told);
    assert(result.is_ok());
    let cost = data_cost(k, PRIMITIVES@).unwrap();
    let args = a.vm.stack.subrange(a.vm.stack.len()-cost.0, a.vm.stack.len() as int);
    let op = HeapOp { kind: k, args };
    launch_gain(k, bytes, a.heap.words(), args);
    crate::audit_rules::buffer_rows();
    crate::procedure::buffer_arity(k);
    assert(op.ready(a.heap.size()));
    let (z, r) = mirror_step(op, bytes, &a.heap, &b.heap, &h, result);
    crate::mode_heap::mode_step_valid(k, bytes, &a.heap, &b.heap, args, result);
    let q = b.launch_point(heaps.push(z));
    assert(r.is_ok() && result == crate::mode_heap::wrap(r));
    let ok = output_status::<crate::procedure::BufferFault>(k, a.vm.stack, a.vm.fuel, cost, r);
    assert(ok == Ok(()));
    assert(buffer_completion(k, bytes, &h, &z, a.vm.stack, b.vm.stack,
        a.vm.fuel, b.vm.fuel, r, ok));
    if matches!(k, Kind::Op(13 | 14)) {
        assert(buffer_effect(k, bytes, &h, &z, args, r));
        assert(z == h);
    }
    let ready = p.dispatch_input(fs, q);
    assert(ready == (ReplayState { frame: a.vm.frame, ..b.vm }));
    assert(step_result::<()>(fs, a.id as int, ready, b.vm, Ok(ReplayProgress::Moved)));
    assert(p.data_done(fs, bytes, q, ready));
    assert(p.vm_step(fs, bytes, q));
    z
}

// VM indices count both call boundaries. The 103 visits inside op_names
// precede the restored main frame. The parse allocation is edge 119.
spec fn launch_site(i: int, main: usize, names: usize, render: usize, parse: usize) -> (usize, int) {
    if i < 4 { (main, i) }
    else if i < 8 { (main, i+4) }
    else if i <= 10 { (main, i+10) }
    else if i <= 113 { (names, i-11) }
    else if i <= 115 { (main, i-93) }
    else if i <= 118 { (render, i-116) }
    else { (parse, i-119) }
}

spec fn launch_stack(fs: Seq<Function>, m: ModeMachine, i: int, main: usize, names: usize,
    render: usize, parse: usize) -> bool {
    let (id, pc) = launch_site(i, main, names, render, parse);
    &&& m.id == id && m.vm.frame.pc == pc && m.slots.len() == fs[id as int].slots
    &&& if i <= 10 || 114 <= i <= 115 { m.callers.len() == 0 }
        else if i <= 113 {
            &&& m.callers.len() == 1 && m.callers[0].id == main && m.callers[0].vm.frame.pc == 20
            &&& m.callers[0].slots.len() == fs[main as int].slots
        } else {
            &&& m.callers.len() == if i <= 118 { 1int } else { 2int }
            &&& m.callers[0].id == main && m.callers[0].vm.frame.pc == 22
            &&& i >= 119 ==> m.callers[1].id == render && m.callers[1].vm.frame.pc == 2
        }
    &&& i == 1 || i == 5 ==> m.vm.stack == seq![arg(0)]
    &&& i == 0 || i == 4 ==> m.vm.stack.len() == 0
    &&& i == 2 ==> m.vm.stack == seq![arg(0),arg(3)]
    &&& i == 6 ==> m.vm.stack == seq![arg(0),arg(2)]
    &&& i == 3 || i == 7 ==> m.vm.stack.len() == 1 && m.vm.stack.last().value == 0
}

#[verifier::spinoff_prover]
proof fn launch_instruction(fs: Seq<Function>, bytes: Seq<u8>, m: ModeMachine, i: int,
    main: usize, names: usize, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize)
    requires 0 <= i < 120, launch_stack(fs, m, i, main, names, render, parse),
        main_render_code(fs, bytes, main, names, render), render_rows(fs, parse, render, parent, pc),
        field_sites(fs, parse, line, fields, row),
    ensures m.id < fs.len(), m.vm.frame.pc < fs[m.id as int].code@.len(),
        ({
            let k = fs[m.id as int].code@[m.vm.frame.pc as int].kind;
            &&& if i == 0 || i == 4 { k == Kind::Op(27) }
                else if i == 1 { k == Kind::Local(Local::Push(3)) }
                else if i == 5 { k == Kind::Local(Local::Push(2)) }
                else if i == 2 || i == 6 { k == Kind::Op(10) }
                else if i == 3 { k == Kind::If(8) }
                else if i == 7 { k == Kind::If(18) }
                else if i == 10 { k == Kind::Call(names) }
                else if i == 113 { k == Kind::Finish }
                else if i == 115 { k == Kind::Call(render) }
                else if i == 118 { k == Kind::Call(parse) }
                else if i == 9 || (13 < i < 113 && (i-14)%3 == 0) { k is Text }
                else if i == 11 || i == 114 || i == 119 { k == Kind::Op(12) }
                else { matches!(k, Kind::Local(_) | Kind::Op(16)) }
            &&& if let Kind::Text { start, end } = k { start <= end <= bytes.len() && end-start <= 9 }
                else { true }
        }),
{
    reveal(main_render_code);
    reveal(render_rows);
    if 13 <= i < 112 {
        let j = (i-13)/3;
        let c = fs[names as int].code@;
        assert(0 <= j < 33);
        assert(main_name(c, bytes, j));
        crate::business_input::mnemonic_at(j);
        assert(m.vm.frame.pc == 2+3*j || m.vm.frame.pc == 3+3*j || m.vm.frame.pc == 4+3*j)
            by(nonlinear_arith) requires 13 <= i < 112, j == (i-13)/3, m.vm.frame.pc == i-11;
        assert((i-13)%3 == 0 || (i-13)%3 == 1 || (i-13)%3 == 2);
        assert(i-13 == 3*j+(i-13)%3);
        assert((i-13)%3 == 1 <==> 13 < i && (i-14)%3 == 0);
        if let Kind::Text { start, end } = c[m.vm.frame.pc as int].kind {
            assert(m.vm.frame.pc == 3+3*j);
            assert(bytes.subrange(start as int,end as int).len() == end-start);
        }
    } else if i == 9 {
        if let Kind::Text { start, end } = fs[main as int].code@[19].kind {
            assert(bytes.subrange(start as int,end as int).len() == end-start);
        }
    }
    if i == 119 {
        reveal(field_sites);
        reveal(parse_loop_code);
    }
}

pub(super) closed spec fn projected_launch(w: Seq<ModeMachine>, v: Seq<RowPoint>, seg: Seq<ReplaySegment>) -> bool {
    &&& v.len() <= w.len() && seg.len() == v.len()
    &&& forall |j: int| 0 <= j < v.len() ==> ({
        let p = #[trigger] v[j];
        &&& p == w[j].launch_point(p.heaps) && seg[j] == w[j].segment
        &&& p.heaps.len() > 0 && crate::mode_heap::same_contents(&p.heaps.last(), &w[j].heap)
    })
}

// The fixed prefix has at most nine cells of growth on each step. This
// bound is local to launch and does not assume an accounting bound on parse.
#[verifier::spinoff_prover]
proof fn launch_project_prefix(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, h: ModeHeap, r: ReplayHeap, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    main: usize, names: usize, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize, n: nat) -> (out: (Seq<RowPoint>, Seq<ReplaySegment>))
    requires n <= 120, n < w.len(), n <= o.len(),
        root.initial(fs, source, 500_000_000), loaded(0, source, table, &r, &h),
        source.len() <= 524288, table.len() <= 524288,
        main_render_code(fs, bytes, main, names, render), render_rows(fs, parse, render, parent, pc),
        field_sites(fs, parse, line, fields, row),
        w[0] == (ModeMachine { slots: root.slots@.take(fs[main as int].slots as int),
            ..ModeMachine::of(prepared(root, r), h) }),
        forall |j: int| 0 <= j < n ==> #[trigger] turned(fs, bytes, w, o, j) && o[j] == moved(),
    ensures ({
        let (v, seg) = out;
        let m = w[n as int];
        let top = v.last().heaps.last();
        &&& v.len() == n+1 && projected_launch(w, v, seg)
        &&& v[0].heaps == seq![rebased(&h)] && v[0].active.slots.len() == 0
        &&& v[0].heaps.last().valid()
        &&& vm_prefix(fs, bytes, v) && RowTrace::ordinary_edges(fs, bytes, v, seg)
        &&& n >= 8 ==> w[8].id == main && w[8].vm.frame.pc == 18
        &&& launch_stack(fs, m, n as int, main, names, render, parse)
        &&& top.valid() && m.heap.valid() && m.heap.kind() == 0 && m.segment.shaped()
        &&& top.words() == m.heap.words() && crate::mode_heap::covered(&top, &m.heap)
        &&& top.used() <= r.used() + 9*n
    }),
    decreases n,
{
    if n == 0 {
        let m = w[0];
        let start = launch_start(fs, source, table, root, 0, r, h);
        poised_live(fs, 500_000_000, ModeMachine::of(prepared(root, r), h), start);
        let first = rebased(&h);
        assert(first.valid() && first.words() == h.words());
        assert(first.used() == source.len()+table.len());
        let p = m.launch_point(seq![first]);
        reveal(main_render_code);
        assert(m.slots.len() == 0);
        let v = seq![p];
        let seg = seq![m.segment];
        assert(m.heap == h);
        assert(launch_stack(fs, m, 0, main, names, render, parse));
        assert(vm_entry(fs, v)) by {
            assert forall |j: int| 0 <= j < fs.len() implies #[trigger] fs[j].code@.len() <= usize::MAX by {}
        }
        assert forall |j: int| 0 <= j < v.len() implies ({
            let q = #[trigger] v[j];
            &&& q == w[j].launch_point(q.heaps) && seg[j] == w[j].segment
            &&& q.heaps.len() > 0 && crate::mode_heap::same_contents(&q.heaps.last(), &w[j].heap)
        }) by { assert(j == 0 && v[j] == p && seg[j] == m.segment); }
        assert(projected_launch(w, v, seg));
        (v, seg)
    } else {
        let i = n-1;
        let (v, seg) = launch_project_prefix(fs, bytes, source, table, root, h, r, w, o,
            main, names, render, parse, parent, pc, line, fields, row, i as nat);
        let a = w[i];
        let b = w[n as int];
        let p = v.last();
        let heaps = p.heaps;
        assert(v[i] == p && p == a.launch_point(heaps) && seg[i] == a.segment);
        launch_instruction(fs, bytes, a, i, main, names, render, parse, parent, pc, line, fields, row);
        assert(turned(fs, bytes, w, o, i));
        let k = p.active.kind(fs);
        let next = if buffer_kind(k) {
            assert(projected_buffer_kind(k, bytes) && projected_buffer_growth(k) <= 9);
            let z = launch_buffer_edge(fs, bytes, a, b, heaps);
            heaps.push(z)
        } else if matches!(k, Kind::Local(_) | Kind::Op(10 | 27)) {
            launch_data_edge(fs, bytes, a, b, heaps);
            heaps
        } else {
            launch_control_edge(fs, bytes, a, b, heaps);
            heaps
        };
        let q = b.launch_point(next);
        if i == 1 || i == 5 {
            let expected = if i == 1 { arg(3) } else { arg(2) };
            assert(b.vm.stack =~= seq![arg(0), expected]);
        } else if i == 0 || i == 4 {
            assert(b.vm.stack =~= seq![arg(0)]);
        } else if i == 3 {
            assert(b.vm.stack.len() == 0);
        }
        assert(launch_stack(fs, b, n as int, main, names, render, parse));
        if n == 8 { assert(b.id == main && b.vm.frame.pc == 18); }
        let y = v.push(q);
        let ys = seg.push(b.segment);
        assert forall |j: int| 0 <= j < y.len()-1 implies #[trigger] y[j].vm_step(fs, bytes, y[j+1]) by {
            if j < i { assert(v[j].vm_step(fs, bytes, v[j+1])); }
        }
        assert forall |j: int| 0 <= j < y.len()-1 implies
            #[trigger] RowTrace::ordinary_operation(fs, bytes, y[j], y[j+1], ys[j], ys[j+1]) by {
            if j < i { assert(RowTrace::ordinary_operation(fs, bytes, v[j], v[j+1], seg[j], seg[j+1])); }
        }
        assert forall |j: int| 0 <= j < y.len() implies ({
            let z = #[trigger] y[j];
            &&& z == w[j].launch_point(z.heaps) && ys[j] == w[j].segment
            &&& z.heaps.len() > 0 && crate::mode_heap::same_contents(&z.heaps.last(), &w[j].heap)
        }) by { if j <= i { assert(y[j] == v[j]); } }
        assert(vm_entry(fs, y));
        assert(projected_launch(w, y, ys));
        assert(y.last() == q && q.heaps.last().used() <= r.used()+9*n);
        (y, ys)
    }
}

/// Project the first ordinary parse allocation from the original host
/// rounds and keep their actual mode, frames, heap versions and segment.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_entry(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, h: ModeHeap, r: ReplayHeap, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    main: usize, names: usize, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize, files: crate::procedure_render::Output)
    -> (out: (Seq<RowPoint>, RowTrace, ParseLines))
    requires 120 < w.len(), 120 <= o.len(),
        root.initial(fs, source, 500_000_000), loaded(0, source, table, &r, &h),
        crate::procedure_render::indexed(fs, bytes, files),
        source.len() <= 524288, table.len() <= 524288,
        main_render_code(fs, bytes, main, names, render), render_rows(fs, parse, render, parent, pc),
        field_sites(fs, parse, line, fields, row),
        w[0] == (ModeMachine { slots: root.slots@.take(fs[main as int].slots as int),
            ..ModeMachine::of(prepared(root, r), h) }),
        forall |j: int| 0 <= j < 120 ==> #[trigger] turned(fs, bytes, w, o, j) && o[j] == moved(),
    ensures ({
        let (v, trace, scan) = out;
        &&& v.len() == 121 && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& RowTrace::launch_vm_observed(main, v) && trace == vm_trace(fs, v, 120)
        &&& trace.from_entry(fs, bytes)
        &&& exists |seg: Seq<ReplaySegment>| #[trigger] projected_launch(w, v, seg)
            && RowTrace::ordinary_edges(fs, bytes, v, seg)
        &&& w[120].heap.kind() == 0 && w[120].heap.valid() && w[120].segment.shaped()
        &&& v[120].heaps.last().valid() && v[120].heaps.last().words() == w[120].heap.words()
        &&& crate::mode_heap::covered(&v[120].heaps.last(), &w[120].heap)
        &&& v[120].heaps.last().used() <= r.used() + 9*120
        &&& v[8].active.id == main && v[8].active.vm.frame.pc == 18
        &&& scan.ordinary_parse_at(v) && scan.render_input(fs, render, parse, source)
        &&& v[0] == (RowPoint { heaps: seq![rebased(&h)], ..root.first_point(fs) })
        &&& v[115].active.id == main && v[115].active.vm.frame.pc == 22
        &&& v[115].active.kind(fs) == Kind::Call(render)
        &&& v[115].active.vm.stack == seq![arg(1), arg(6), arg(7), arg(41)]
        &&& v[115].call(fs, v[116])
        &&& crate::procedure_render::entry_done(fs, bytes, files, v[115], v[116])
        &&& values(v[116].active.slots).take(4) == seq![1u64, 6u64, 7u64, 41u64]
        &&& RenderParse::ordinary_parse_result(v, parse)
        &&& v[119].active.vm.fuel + 200 == 500_000_000
        &&& v[120].active.vm.fuel + 202 == 500_000_000
        &&& v[120].active.vm.stack == seq![arg(42)]
        &&& v[119].heaps.last().added(&v[120].heaps.last(), seq![])
    }),
{
    let (v, seg) = launch_project_prefix(fs, bytes, source, table, root, h, r, w, o,
        main, names, render, parse, parent, pc, line, fields, row, 120);
    reveal(RowTrace::ordinary_operations);
    assert(RowTrace::ordinary_prefix(fs, bytes, v));
    assert(v[0] == w[0].launch_point(v[0].heaps));
    let entry = root.first_point(fs);
    assert(v[0] == (RowPoint { heaps: seq![rebased(&h)], ..entry })) by {
        reveal(main_render_code);
        assert(main + 1 == fs.len() && root.id + 1 == fs.len());
        assert(main == root.id);
        let start = w[0];
        assert(start.id == entry.active.id && start.vm == entry.active.vm);
        assert(start.slots == entry.active.slots && start.files == entry.files);
        assert(start.callers.len() == 0);
        assert(v[0].active == entry.active && v[0].files == entry.files);
        assert(v[0].callers =~= entry.callers);
        assert(v[0].heaps == seq![rebased(&h)]);
    }
    assert(v[0].active.vm.fuel + 3 == 500_000_000);
    let a = v[0].heaps.last();
    assert(projected_launch(w, v, seg));
    assert(crate::mode_heap::same_contents(&a, &h));
    assert(a.words().len() == 6);
    assert(v[8] == w[8].launch_point(v[8].heaps));
    assert(v[8].active.id == main && v[8].active.vm.frame.pc == 18);
    assert(token_bytes(&a, 1, source)) by {
        assert(a.valid() && a.handle(1));
        assert(r.words()[1]@ == cells(source));
        assert(a.words()[1]@ == h.words()[1]@ && h.words()[1]@ == r.words()[1]@);
        assert(a.words()[1]@.len() == source.len());
        assert forall |j: int| 0 <= j < source.len() implies a.words()[1]@[j] == (#[trigger] source[j]) as u64 by {
            assert(cells(source)[j] == source[j]);
        }
    }
    let scan = RenderParse::ordinary_parse_entry(fs, bytes, v, main, names, render, parse, parent,
        pc, line, fields, row, source);
    reveal(main_render_code);
    assert(values(v[115].active.vm.stack) =~= seq![1u64, 6u64, 7u64, 41u64]);
    crate::procedure_render::indexed_ordinary_main_call(fs, bytes, files, v, main, render);
    assert(v[120].active.vm.stack == seq![arg(42)]);
    vm_project(fs, bytes, v, 120);
    (v, vm_trace(fs, v, 120), scan)
}

// Only the line_end byte loop and the parse line loop need back edges.
pub(super) open spec fn projected_parse_kind(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine) -> bool {
    let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
    &&& if buffer_kind(k) { projected_buffer_kind(k, bytes) }
        else { matches!(k, Kind::Local(_) | Kind::Op(0 | 10 | 11) | Kind::Call(_)
            | Kind::Finish | Kind::If(_) | Kind::Loop | Kind::Break(_)
            | Kind::End(Some(0)) | Kind::End(Some(4))) }
    &&& k == Kind::Finish ==> ({
        let saved = a.callers.last();
        &&& a.callers.len() > 0 && saved.id < fs.len()
        &&& saved.vm.frame.pc < fs[saved.id as int].code@.len()
        &&& fs[saved.id as int].code@[saved.vm.frame.pc as int].kind == Kind::Call(a.id)
    })
}

/// Extend the mode-zero projection by the next successful turn of the
/// same host prefix. The caller supplies the actual answer to that turn.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_project_edge(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, v: Seq<RowPoint>, seg: Seq<ReplaySegment>)
    -> (out: (Seq<RowPoint>, Seq<ReplaySegment>))
    requires 121 <= v.len() < w.len(), v.len()-1 < o.len(),
        projected_launch(w, v, seg), vm_prefix(fs, bytes, v),
        RowTrace::ordinary_edges(fs, bytes, v, seg), ({
            let i = v.len()-1;
            let a = w[i];
            let h = &v.last().heaps.last();
            &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
            &&& a.heap.kind() == 0 && a.heap.valid() && a.segment.shaped()
            &&& v.last().heaps.len() > 0 && h.valid()
            &&& h.words() == a.heap.words() && crate::mode_heap::covered(h, &a.heap)
            &&& turned(fs, bytes, w, o, i) && o[i] == moved()
            &&& projected_parse_kind(fs, bytes, a)
            &&& ({
                let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
                buffer_kind(k) ==> h.used() + projected_buffer_growth(k) <= quota()
            })
        }),
    ensures ({
        let (y, ys) = out;
        let b = w[v.len() as int];
        let h = v.last().heaps.last();
        let z = y.last().heaps.last();
        &&& y == v.push(y.last()) && ys == seg.push(b.segment)
        &&& y.len() == v.len()+1 && y.take(v.len() as int) == v
        &&& ys.take(seg.len() as int) == seg
        &&& projected_launch(w, y, ys)
        &&& RowTrace::ordinary_prefix(fs, bytes, y) && RowTrace::ordinary_edges(fs, bytes, y, ys)
        &&& z.valid() && b.heap.valid() && b.heap.kind() == 0 && b.segment.shaped()
        &&& z.words() == b.heap.words() && crate::mode_heap::covered(&z, &b.heap)
        &&& z.used() <= h.used() + projected_buffer_growth(v.last().active.kind(fs))
        &&& if let Kind::End(Some(head)) = v.last().active.kind(fs) {
            let from = v.last();
            let to = y.last();
            &&& to.active.vm.frame.pc == head && to.active.id == from.active.id
            &&& to.active.vm.frame.base == from.active.vm.frame.base
            &&& to.active.vm.frame.depth == from.active.vm.frame.depth
            &&& to.active.vm.stack == from.active.vm.stack && to.active.vm.fuel == from.active.vm.fuel
            &&& to.active.slots == from.active.slots && to.callers == from.callers
            &&& to.heaps == from.heaps && to.files == from.files && ys.last() == seg.last()
        } else { true }
    }),
{
    reveal(projected_launch);
    let i = v.len()-1;
    let a = w[i];
    let b = w[i+1];
    let p = v[i];
    let heaps = p.heaps;
    assert(p == v.last() && p == a.launch_point(heaps) && seg[i] == a.segment);
    let k = p.active.kind(fs);
    let next = if buffer_kind(k) {
        let z = launch_buffer_edge(fs, bytes, a, b, heaps);
        heaps.push(z)
    } else if matches!(k, Kind::Local(_) | Kind::Op(0 | 10 | 11)) {
        launch_data_edge(fs, bytes, a, b, heaps);
        heaps
    } else {
        launch_control_edge(fs, bytes, a, b, heaps);
        heaps
    };
    let q = b.launch_point(next);
    let y = v.push(q);
    let ys = seg.push(b.segment);
    assert forall |j:int| 0 <= j < y.len()-1 implies #[trigger] y[j].vm_step(fs, bytes, y[j+1]) by {
        if j < i { assert(v[j].vm_step(fs, bytes, v[j+1])); }
    }
    assert forall |j:int| 0 <= j < y.len()-1 implies
        #[trigger] RowTrace::ordinary_operation(fs, bytes, y[j], y[j+1], ys[j], ys[j+1]) by {
        if j < i { assert(RowTrace::ordinary_operation(fs, bytes, v[j], v[j+1], seg[j], seg[j+1])); }
    }
    assert forall |j:int| 0 <= j < y.len() implies ({
        let z = #[trigger] y[j];
        &&& z == w[j].launch_point(z.heaps) && ys[j] == w[j].segment
        &&& z.heaps.len() > 0 && crate::mode_heap::same_contents(&z.heaps.last(), &w[j].heap)
    }) by { if j <= i { assert(y[j] == v[j]); } }
    assert(y.take(v.len() as int) =~= v);
    assert(ys.take(seg.len() as int) =~= seg);
    assert(vm_entry(fs, y));
    assert(projected_launch(w, y, ys));
    assert(RowTrace::ordinary_edges(fs, bytes, y, ys));
    reveal(RowTrace::ordinary_operations);
    assert(RowTrace::ordinary_prefix(fs, bytes, y));
    assert(y.last() == q && q.heaps.len() > 0);
    assert(q.heaps.last().valid() && crate::mode_heap::covered(&q.heaps.last(), &b.heap));
    assert(q.heaps.last().used() <= heaps.last().used() + projected_buffer_growth(k));
    (y, ys)
}

// The loop guard and the final rows test both read a length without
// allocating cells. Keep the same projection available for either test.
pub(super) open spec fn mode_zero_parse_prefix(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, path: DrivePath) -> bool {
    let i = path.v.len()-1;
    let a = w[i];
    let h = &path.v.last().heaps.last();
    &&& 121 <= path.v.len() && projected_launch(w, path.v, path.seg)
    &&& vm_prefix(fs, bytes, path.v) && RowTrace::ordinary_edges(fs, bytes, path.v, path.seg)
    &&& a.heap.kind() == 0 && a.heap.valid() && a.segment.shaped()
    &&& h.valid() && h.words() == a.heap.words() && crate::mode_heap::covered(h, &a.heap)
    &&& h.used() <= quota()
}

pub(super) open spec fn guard_turns(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, first: int, n: nat) -> bool {
    forall |i: int| first <= i < first+n ==> {
        let a = #[trigger] w[i];
        &&& turned(fs, bytes, w, o, i) && o[i] == moved()
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, a)
        &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind) == 0
    }
}

#[verifier::spinoff_prover]
proof fn mode_zero_parse_project_guard(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, n: nat) -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        path.v.len()+n <= w.len(), path.v.len()-1+n <= o.len(),
        guard_turns(fs, bytes, w, o, path.v.len()-1, n),
    ensures out.follows(path), out.v.len() == path.v.len()+n,
        mode_zero_parse_prefix(fs, bytes, w, out),
        out.v.last().heaps.last().used() <= path.v.last().heaps.last().used(),
        n > 0 && path.v.last().active.kind(fs) == Kind::End(Some(4)) ==> ({
            let i = path.v.len()-1;
            let a = path.v[i];
            let b = out.v[i+1];
            &&& b.active.vm.frame.pc == 4 && b.active.id == a.active.id
            &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel == a.active.vm.fuel
            &&& b.active.slots == a.active.slots && b.callers == a.callers
            &&& b.heaps == a.heaps && b.files == a.files && out.seg[i+1] == path.seg[i]
        }),
    decreases n,
{
    if n == 0 {
        assert(path.v.take(path.v.len() as int) =~= path.v);
        assert(path.seg.take(path.seg.len() as int) =~= path.seg);
        return path;
    }
    let i = path.v.len()-1;
    let a = w[i];
    assert(a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len());
    assert(turned(fs, bytes, w, o, i) && o[i] == moved());
    let (v, seg) = mode_zero_parse_project_edge(fs, bytes, w, o, path.v, path.seg);
    let next = DrivePath { v, seg, ..path };
    assert(mode_zero_parse_prefix(fs, bytes, w, next));
    assert(guard_turns(fs, bytes, w, o, i+1, (n-1) as nat));
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, next, (n-1) as nat);
    assert(out.v.take(path.v.len() as int) =~= path.v);
    assert(out.seg.take(path.seg.len() as int) =~= path.seg);
    assert(out.v[i+1] == v.last() && out.seg[i+1] == seg.last());
    out
}

// A witnessed shallower point makes the index used by ParseLineCalls::at
// defined. The recorded index then identifies the first such point.
proof fn observed_first_return(v: Seq<RowPoint>, entry: int, back: int)
    requires 0 <= entry < back < v.len(),
        v[back].callers.len() < v[entry].callers.len(),
        entry + RowTrace::ordinary_shallower(v, entry).index_of_first(true).unwrap() == back,
    ensures RowTrace::ordinary_shallower(v, entry).index_of_first(true) == Some(back-entry),
{
    reveal(RowTrace::ordinary_shallower);
    let depths = RowTrace::ordinary_shallower(v, entry);
    assert(depths[back-entry]);
    depths.index_of_first_ensures(true);
    assert(depths.index_of_first(true) is Some);
}

// Appending turns cannot change an earlier child's first return.
proof fn keep_first_return(v: Seq<RowPoint>, y: Seq<RowPoint>, m: int, back: int)
    requires y.len() >= v.len(), y.take(v.len() as int) == v, 0 <= m < back < v.len(),
        RowTrace::ordinary_shallower(v, m).index_of_first(true) == Some(back-m),
    ensures RowTrace::ordinary_shallower(y, m).index_of_first(true) == Some(back-m),
{
    reveal(RowTrace::ordinary_shallower);
    let a = RowTrace::ordinary_shallower(v, m);
    let b = RowTrace::ordinary_shallower(y, m);
    a.index_of_first_ensures(true);
    assert(a[back-m] && b[back-m]);
    b.index_of_first_ensures(true);
    let j = b.index_of_first(true).unwrap();
    if j > back-m { assert(!b[back-m]); }
    if j < back-m { assert(b[j] && !a[j] && a[j] == b[j]); }
}

// The two completed calls keep their original indices when the guard is appended.
#[verifier::spinoff_prover]
proof fn mode_zero_parse_skip_calls(fs: Seq<Function>, old: Seq<RowPoint>, v: Seq<RowPoint>,
    cut: ParseLineCalls, line: usize, fields: usize)
    requires old.len() <= v.len(), v.take(old.len() as int) == old,
        cut == ParseLineCalls::at(old, cut.line),
        cut.actual(fs, old, line, fields, cut.fields_back),
    ensures cut == ParseLineCalls::at(v, cut.line),
        cut.actual(fs, v, line, fields, cut.fields_back),
{
    reveal(ParseLineCalls::at);
    let line_entry = cut.line+1;
    let fields_entry = cut.fields+1;
    let k = cut.fields_back;
    assert(old[line_entry].callers == old[cut.line].callers.push(old[cut.line].active));
    assert(old[fields_entry].callers == old[cut.fields].callers.push(old[cut.fields].active));
    observed_first_return(old, line_entry, cut.line_back);
    observed_first_return(old, fields_entry, k);
    keep_first_return(old, v, line_entry, cut.line_back);
    keep_first_return(old, v, fields_entry, k);
    assert(cut.field_setup(v).states =~= cut.field_setup(old).states);
}

// Recover the zero-field scan and the next guard from the completed projection.
#[verifier::spinoff_prover]
proof fn mode_zero_parse_skip_line(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    scan: ParseLines, render: usize, parse: usize, row: usize, source: Seq<u8>, cut: ParseLineCalls,
    p: int) -> (out: (RowTrace, ParseLine))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        RowTrace::ordinary_walk_entry(path.v, path.v.take(121), parse),
        scan.ordinary_parse_at(path.v.take(121)), scan.render_input(fs, render, parse, source),
        field_sites(fs, parse, scan.line, scan.fields, row),
        cut == ParseLineCalls::at(path.v, cut.line),
        cut.actual(fs, path.v, scan.line, scan.fields, cut.fields_back),
        126 <= cut.line,
        path.v.len() == cut.fields_back + (if line_limit(source, p)+1 < source.len() { 21int } else { 22int }),
        0 <= p < source.len() <= 524288, p == line_limit(source, p) || source[p] == 35, ({
            let v = path.v;
            let a = v[cut.line-2];
            let t = v[120].active.vm.stack.last().value;
            let l = a.active.slots;
            &&& v[cut.line].active.id == parse && a.active.id == parse
            &&& a.callers == v[120].callers && a.active.vm.frame.pc == 17
            &&& a.active.vm.stack.len() == a.active.vm.frame.base && l.len() == 8
            &&& l[2].value == t && l[3].value == p
            &&& a.heaps.len() > 0 && t < a.heaps.last().words().len()
            &&& token_bytes(&a.heaps.last(), l[0].value, source)
        }),
    ensures ({
        let (trace, line) = out;
        let v = path.v;
        let k = cut.fields_back;
        let lf = line_limit(source, p);
        let more = lf+1 < source.len();
        let t = v[120].active.vm.stack.last().value;
        &&& trace.ordinary_walk_ready(fs, bytes, v, t) && trace.parse_line_scan(fs, scan, line)
        &&& line.store == k-120 && line.advance == line.store+4
        &&& line.run.log.len() == 0 && line.run.stop == lf && parse_skips_line(source, p)
        &&& v[k+4].active.vm.frame.pc == 38 && v[k+4].active.slots[6] == v[k].active.vm.stack.last()
        &&& v[k+9].active.slots[3].value == lf+1
        &&& v.last().active.id == parse && v.last().callers == v[k].callers
        &&& v.last().active.vm.frame.pc == if more { 13usize } else { 43usize }
        &&& v.last().active.vm.stack.len() == v.last().active.vm.frame.base
        &&& v.last().active.slots.len() == 8 && v.last().active.slots[2].value == t
        &&& 0 < t < v.last().heaps.last().words().len()
        &&& v.last().active.slots == v[k+9].active.slots && v.last().active.vm.stack == v[k+9].active.vm.stack
        &&& v.last().heaps.last() == v[k].heaps.last()
        &&& trace.ordinary_walk_guard_events(fs, line.advance+5)
    }),
{
    let v = path.v;
    assert(RowTrace::ordinary_prefix(fs, bytes, v)) by {
        reveal(RowTrace::ordinary_operations);
    }
    let trace = RowTrace::ordinary_walk_project(fs, bytes, v.take(121), v,
        scan, render, parse, row, source, (v.len()-121) as nat);
    assert(trace.points[0] == v[120]) by {
        reveal(RowTrace::ordinary_walk_ready);
    }
    let i = cut.line;
    let k = cut.fields_back;
    assert(v[k].callers == v[i-2].callers) by {
        reveal(field_sites);
        let code = fs[parse as int].code@;
        let slots = values(v[i-2].active.slots);
        assert(dispatch(code, slots, 0, 0, false, scan.line, scan.fields, row));
        RowTrace::launch_vm_step(fs, bytes, v, i-2);
        v[i-2].launch_vm_data(fs, bytes, v[i-1]);
        RowTrace::launch_vm_step(fs, bytes, v, i-1);
        v[i-1].launch_vm_data(fs, bytes, v[i]);
    }
    let t = v[120].active.vm.stack.last().value;
    let line = trace.ordinary_walk_zero_skip(fs, bytes, t, path, scan, row, source, cut, p);
    let end = line.advance+5 + (if line_limit(source, p)+1 < source.len() { 11int } else { 12int });
    assert(end == trace.ready.len() && 120+end == v.len()-1);
    assert(v.last() == v[v.len()-1]);
    (trace, line)
}

// Project the same guard turns, exposing the zero-charge PC42 back edge.
#[verifier::spinoff_prover]
proof fn mode_zero_parse_skip_guard(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    line: usize, fields: usize, row: usize, k: int, n: nat) -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        path.v.len() == k+9 && path.v.last().active.vm.frame.pc == 42,
        field_sites(fs, path.v.last().active.id, line, fields, row),
        n > 0 && path.v.len()+n <= w.len() && path.v.len()-1+n <= o.len(),
        guard_turns(fs, bytes, w, o, path.v.len()-1, n),
    ensures out.follows(path), out.v.len() == path.v.len()+n,
        mode_zero_parse_prefix(fs, bytes, w, out), ({
            let a = out.v[k+8];
            let b = out.v[k+9];
            &&& a.active.vm.frame.pc == 42 && b.active.vm.frame.pc == 4
            &&& b.active.vm.fuel == a.active.vm.fuel && b.active.vm.stack == a.active.vm.stack
            &&& b.active.slots == a.active.slots && b.callers == a.callers
            &&& b.heaps == a.heaps && b.files == a.files && out.seg[k+9] == out.seg[k+8]
        }),
{
    assert(path.v.last().active.kind(fs) == Kind::End(Some(4))) by {
        reveal(field_sites);
        reveal(parse_loop_code);
    }
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, path, n);
    assert(out.v[k+8] == path.v.last());
    out
}

// Only the launch and the already recorded line endpoints are needed here.
#[verifier::spinoff_prover]
proof fn mode_zero_parse_skip_endpoints(old: Seq<RowPoint>, v: Seq<RowPoint>, cut: ParseLineCalls)
    requires 121 <= old.len() <= v.len(), v.take(old.len() as int) == old,
        126 <= cut.line < cut.fields_back < old.len(),
    ensures v.take(121) == old.take(121), v[120] == old[120],
        v[cut.line-2] == old[cut.line-2], v[cut.line] == old[cut.line],
        v[cut.fields_back] == old[cut.fields_back],
{
    assert(v.take(121) =~= old.take(121));
}

// Consume an actual zero-field call on the same mode-zero path. The
// prefix stops at PC42. The next guard takes eleven turns, plus the
// break when the updated cursor has reached or passed EOF.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_zero_skip(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, scan: ParseLines,
    render: usize, parse: usize, row: usize, source: Seq<u8>, cut: ParseLineCalls, p: int)
    -> (out: (DrivePath, RowTrace, ParseLine))
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        RowTrace::ordinary_walk_entry(path.v, path.v.take(121), parse),
        scan.ordinary_parse_at(path.v.take(121)), scan.render_input(fs, render, parse, source),
        field_sites(fs, parse, scan.line, scan.fields, row),
        cut == ParseLineCalls::at(path.v, cut.line),
        cut.actual(fs, path.v, scan.line, scan.fields, cut.fields_back),
        126 <= cut.line && path.v.len() == cut.fields_back+9,
        0 <= p < source.len() <= 524288, p == line_limit(source, p) || source[p] == 35, ({
            let v = path.v;
            let a = v[cut.line-2];
            let t = v[120].active.vm.stack.last().value;
            let l = a.active.slots;
            &&& v[cut.line].active.id == parse && a.active.id == parse
            &&& a.callers == v[120].callers && a.active.vm.frame.pc == 17
            &&& a.active.vm.stack.len() == a.active.vm.frame.base && l.len() == 8
            &&& l[2].value == t && l[3].value == p
            &&& a.heaps.len() > 0 && t < a.heaps.last().words().len()
            &&& token_bytes(&a.heaps.last(), l[0].value, source)
        }), ({
            let i = path.v.len()-1;
            let n = if line_limit(source, p)+1 < source.len() { 12nat } else { 13nat };
            &&& path.v.last().active.id == parse && path.v.last().active.vm.frame.pc == 42
            &&& path.v.len()+n <= w.len() && i+n <= o.len()
            &&& guard_turns(fs, bytes, w, o, i, n)
        }),
    ensures ({
        let (extended, trace, line) = out;
        let v = extended.v;
        let k = cut.fields_back;
        let lf = line_limit(source, p);
        let more = lf+1 < source.len();
        let t = v[120].active.vm.stack.last().value;
        &&& v.take(path.v.len() as int) == path.v
        &&& extended.seg.take(path.seg.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, w, extended)
        &&& trace.ordinary_walk_ready(fs, bytes, v, t) && trace.parse_line_scan(fs, scan, line)
        &&& line.store == k-120 && line.advance == line.store+4
        &&& line.run.log.len() == 0 && line.run.stop == lf && parse_skips_line(source, p)
        &&& v[k].active.vm.frame.pc == 26 && v[k+4].active.vm.frame.pc == 38
        &&& v[k+4].active.slots[6] == v[k].active.vm.stack.last()
        &&& v[k+8].active.vm.frame.pc == 42 && v[k+9].active.vm.frame.pc == 4
        &&& v[k+9].active.slots[3].value == lf+1 && v[k+9].active.vm.fuel == v[k+8].active.vm.fuel
        &&& v[k+9].active.vm.stack == v[k+8].active.vm.stack && v[k+9].active.slots == v[k+8].active.slots
        &&& v[k+9].callers == v[k+8].callers && v[k+9].files == v[k+8].files
        &&& v[k+9].heaps == v[k+8].heaps && extended.seg[k+9] == extended.seg[k+8]
        &&& v.len() == k + (if more { 21int } else { 22int })
        &&& v.last().active.id == parse && v.last().callers == v[k].callers
        &&& v.last().active.vm.frame.pc == if more { 13usize } else { 43usize }
        &&& v.last().active.vm.stack.len() == v.last().active.vm.frame.base
        &&& v.last().active.slots.len() == 8 && v.last().active.slots[2].value == t
        &&& 0 < t < v.last().heaps.last().words().len()
        &&& v.last().active.slots == v[k+9].active.slots && v.last().active.vm.stack == v[k+9].active.vm.stack
        &&& v.last().heaps.last() == v[k].heaps.last()
        &&& trace.ordinary_walk_guard_events(fs, line.advance+5)
    }),
{
    let old = path.v;
    let k = cut.fields_back;
    let n = if line_limit(source, p)+1 < source.len() { 12nat } else { 13nat };
    let extended = mode_zero_parse_skip_guard(fs, bytes, w, o, path, scan.line, scan.fields, row, k, n);
    let v = extended.v;
    mode_zero_parse_skip_calls(fs, old, v, cut, scan.line, scan.fields);
    mode_zero_parse_skip_endpoints(old, v, cut);
    let (trace, line) = mode_zero_parse_skip_line(fs, bytes, extended, scan, render, parse, row, source, cut, p);
    (extended, trace, line)
}

// Consume the PC43 prefix only through the branch on the rows table.
// The following diagnostic or return belongs to the next operation.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_exit(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, scan: ParseLines,
    render: usize, parse: usize, row: usize, source: Seq<u8>) -> (out: (DrivePath, RowTrace))
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        RowTrace::ordinary_walk_entry(path.v, path.v.take(121), parse),
        scan.ordinary_parse_at(path.v.take(121)), scan.render_input(fs, render, parse, source),
        field_sites(fs, parse, scan.line, scan.fields, row),
        path.v.len()+8 <= w.len() && path.v.len()-1+8 <= o.len(),
        guard_turns(fs, bytes, w, o, path.v.len()-1, 8), ({
            let a = path.v.last();
            let t = path.v[120].active.vm.stack.last().value;
            &&& a.active.id == parse && a.active.vm.frame.pc == 43
            &&& a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.active.slots.len() == 8 && a.active.slots[2].value == t
            &&& 0 < t < a.heaps.last().words().len()
        }),
    ensures ({
        let (extended, trace) = out;
        let a = path.v.last();
        let b = extended.v.last();
        let t = path.v[120].active.vm.stack.last().value;
        let rows = a.heaps.last().words()[t as int]@;
        &&& mode_zero_parse_prefix(fs, bytes, w, extended)
        &&& extended.v.len() == path.v.len()+8
        &&& extended.v.take(path.v.len() as int) == path.v
        &&& extended.seg.take(path.seg.len() as int) == path.seg
        &&& RowTrace::ordinary_walk_entry(extended.v, extended.v.take(121), parse)
        &&& trace.ordinary_walk_ready(fs, bytes, extended.v, t) && trace.points.last() == b
        &&& trace.column_add(fs, called_at(fs, parse, 9), trace.ready.len()-3)
        &&& b.active.vm.frame.pc == if rows.len() == 0 { 47usize } else { 50usize }
        &&& b.active.id == parse && b.callers == a.callers && b.active.slots == a.active.slots
        &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.frame.base == a.active.vm.frame.base
        &&& b.active.vm.frame.depth == a.active.vm.frame.depth
        &&& b.heaps == a.heaps.push(a.heaps.last()) && b.heaps.last().words()[t as int]@ == rows
    }),
{
    reveal(field_sites);
    reveal(parse_loop_code);
    reveal(RowTrace::ordinary_operations);
    reveal(RowTrace::ordinary_walk_ready);
    let extended = mode_zero_parse_project_guard(fs, bytes, w, o, path, 8);
    let v = extended.v;
    assert(v.take(121) =~= path.v.take(121));
    let trace = RowTrace::ordinary_walk_project(fs, bytes, v.take(121), v,
        scan, render, parse, row, source, (v.len()-121) as nat);
    let t = v[120].active.vm.stack.last().value;
    let j = path.v.len()-121;
    assert(j+8 == trace.ready.len());
    assert(trace.points[j] == path.v.last() && trace.points[j+8] == v.last());
    trace.parse_line_exit(fs, bytes, t, j, called_at(fs, parse, 9));
    (extended, trace)
}

// The text allocation moves to PC48. The failed turn is an observation
// at that boundary, outside the sequence of successful VM edges.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_empty(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath) -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        path.v.len()+2 <= w.len(), path.v.len()+1 <= o.len(), ({
            let i = path.v.len()-1;
            let a = path.v.last();
            let id = a.active.id;
            let code = fs[id as int].code@;
            let h = a.heaps.last();
            let t = path.v[120].active.vm.stack.last().value;
            &&& RowTrace::ordinary_walk_entry(path.v, path.v.take(121), id)
            &&& a.callers == path.v[119].callers
            &&& id < fs.len() && code.len() == 52 && a.active.vm.frame.pc == 47
            &&& column_text(code[47].kind, bytes, row_code::NO_ROWS@)
            &&& code[48].kind == Kind::Op(23)
            &&& a.active.slots.len() == 8 && a.active.slots[2].value == t
            &&& 0 < t < h.words().len() && h.words()[t as int]@.len() == 0
            &&& a.active.vm.stack.len() == a.active.vm.frame.base && a.active.vm.fuel >= 3
            &&& h.used()+row_code::NO_ROWS@.len() <= quota()
            &&& turned(fs, bytes, w, o, i) && o[i] == moved()
            &&& turned(fs, bytes, w, o, i+1)
        }),
    ensures out.follows(path), out.v.len() == path.v.len()+1,
        mode_zero_parse_prefix(fs, bytes, w, out), ({
            let j = path.v.len() as int;
            let a = path.v.last();
            let q = out.v.last();
            let word = q.active.vm.stack.last();
            let b = w[j+1];
            &&& q.active.id == a.active.id && q.active.vm.frame.pc == 48
            &&& q.callers == a.callers && q.active.slots == a.active.slots
            &&& q.active.vm.stack == a.active.vm.stack.push(word)
            &&& word == arg(a.heaps.last().words().len() as u64)
            &&& token_bytes(&q.heaps.last(), word.value, row_code::NO_ROWS@)
            &&& q.active.vm.fuel+1 == a.active.vm.fuel
            &&& o[j].told == Answer::Failed(word) && o[j].fault is None
            &&& b.id == w[j].id && b.callers == w[j].callers && b.slots == w[j].slots
            &&& b.vm.frame == q.active.vm.frame && b.vm.stack == a.active.vm.stack
            &&& b.heap == w[j].heap && b.files == w[j].files && b.segment == w[j].segment
            &&& b.vm.fuel+2 == q.active.vm.fuel
            &&& b.vm.fuel+2+vm_spent(fs, out.v, j as nat) == out.v[0].active.vm.fuel
            &&& b.vm.fuel+2+vm_spent(fs, out.v, j as nat)+3 == 500_000_000
            &&& forall |next: RowPoint| !(#[trigger] q.vm_step(fs, bytes, next))
        }),
{
    reveal(projected_launch);
    let i = path.v.len()-1;
    let a = path.v.last();
    let id = a.active.id;
    let code = fs[id as int].code@;
    let text = row_code::NO_ROWS@;
    let kind = code[47].kind;
    assert(a == w[i].launch_point(a.heaps));
    if let Kind::Text { start, end } = kind {
        assert(end-start == text.len() && bytes.subrange(start as int, end as int) == text);
    }
    assert(projected_parse_kind(fs, bytes, w[i]));
    assert(projected_buffer_growth(kind) == text.len());
    let (v, seg) = mode_zero_parse_project_edge(fs, bytes, w, o, path.v, path.seg);
    let out = DrivePath { v, seg, ..path };
    let q = v.last();
    let j = i+1;
    assert(out.follows(path));
    assert(q.heaps.last().used() <= a.heaps.last().used() + text.len() <= quota());
    assert(mode_zero_parse_prefix(fs, bytes, w, out));
    assert(v[i] == a && v[j] == q);
    assert(v[0] == path.v[0]);
    RowTrace::launch_vm_step(fs, bytes, v, i);
    a.launch_vm_data(fs, bytes, q);
    assert(a.moved(fs, bytes, q, a.dispatch_input(fs, q)));
    a.allocate_word(fs, bytes, q, a.dispatch_input(fs, q));
    let word = q.active.vm.stack.last();
    let cells = q.heaps.last().words()[word.value as int]@;
    if let Kind::Text { start, end } = code[47].kind {
        assert(cells == Seq::new((end-start) as nat, |k: int| bytes[start+k] as u64));
        assert forall |k: int| 0 <= k < text.len() implies cells[k] == (#[trigger] text[k]) as u64 by {
            assert(text[k] == bytes[start+k]);
        }
    }
    assert(token_bytes(&q.heaps.last(), word.value, text));

    let m = w[j];
    let b = w[j+1];
    let ans = o[j];
    assert(q == m.launch_point(q.heaps));
    assert(mode_host(fs, bytes, w[i], m, moved()));
    assert(code[47].depth == 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id as int, 47, false, 0, 1);
    assert(code[48].depth == 1 && m.vm.stack.len() == m.vm.frame.base+1);
    assert(mode_host(fs, bytes, m, b, ans));
    let h = choose |h: ReplayHeap| h.valid() && h.words() == m.heap.words()
        && #[trigger] host(fs, bytes, m.on(h), b.on(h), ans.told);
    let u = m.on(h).b;
    let z = b.on(h).b;
    let (op, d) = choose |op: Operation, d: Option<DispatchStatus>| {
        &&& u.applied(Kind::Op(23), REPLAY_MODE, bytes, z, op)
        &&& #[trigger] u.control(Kind::Op(23), code.len() as usize, z, op, d)
        &&& ans.told == match d { Some(s) => answer(s, z.vm), None => failure(op) }
    };
    assert(op is Fail && d is None);
    let fault = match op { Operation::Fail(f) => f, _ => crate::procedure::DataFault::Frame };
    assert(op == Operation::Fail(fault));
    vm_failed(fs, bytes, v, b.vm.stack, b.vm.fuel, fault);
    assert(fault == crate::procedure::DataFault::Host(word));
    assert(q.active.vm.stack.drop_last() =~= a.active.vm.stack);
    out
}

// The first shallower point after the call at index 118 must be the
// resume of this saved render frame. Its PC3 instruction is still pending.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_return(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath) -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        path.v.len()+2 <= w.len(), path.v.len()+1 <= o.len(),
        guard_turns(fs, bytes, w, o, path.v.len()-1, 2), ({
            let v = path.v;
            let a = v.last();
            let id = a.active.id;
            let code = fs[id as int].code@;
            let t = v[120].active.vm.stack.last().value;
            let parent = v[118].active;
            &&& RowTrace::ordinary_walk_entry(v, v.take(121), id)
            &&& id < fs.len() && code.len() == 52 && a.active.vm.frame.pc == 50
            &&& code[50].kind == Kind::Local(Local::Get(2)) && code[51].kind == Kind::Finish
            &&& a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.active.slots.len() == 8 && a.active.slots[2].value == t
            &&& 0 < t < a.heaps.last().words().len() && a.heaps.last().words()[t as int]@.len() > 0
            &&& parent.id < fs.len() && parent.vm.frame.pc == 2 && 2 < fs[parent.id as int].code@.len()
            &&& v[118].call(fs, v[119]) && v[119].active.id == id && a.callers == v[119].callers
            &&& v[120].active.vm.fuel < parent.vm.fuel
        }),
    ensures out.follows(path), out.v.len() == path.v.len()+2,
        mode_zero_parse_prefix(fs, bytes, w, out), ({
            let v = out.v;
            let i = path.v.len()-1;
            let a = v[i];
            let b = v[i+1];
            let c = v[i+2];
            let render = v[118];
            &&& RowTrace::ordinary_walk_entry(v, v.take(121), a.active.id)
            &&& render.active.vm.frame.pc == 2
            &&& render.call(fs, v[119]) && v[119].active.id == a.active.id
            &&& a.active.vm.frame.pc == 50 && a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.active.slots.len() == 8 && a.active.slots[2].value == v[120].active.vm.stack.last().value
            &&& 0 < a.active.slots[2].value < a.heaps.last().words().len()
            &&& a.heaps.last().words()[a.active.slots[2].value as int]@.len() > 0
            &&& b.active.id == a.active.id && b.active.vm.frame.pc == 51
            &&& b.callers == render.callers.push(render.active)
            &&& b.active.vm.stack == a.active.vm.stack.push(a.active.slots[2])
            &&& b.active.vm.fuel+1 == a.active.vm.fuel
            &&& b.resume(fs, c) && c.active.id == render.active.id
            &&& c.active.vm.frame == (crate::control::ReplayFrame { pc: 3, ..render.active.vm.frame })
            &&& c.active.slots == render.active.slots && c.callers == render.callers
            &&& c.active.vm.stack == b.active.vm.stack && c.active.vm.fuel == b.active.vm.fuel
            &&& c.heaps == a.heaps && c.files == a.files && out.seg[i+2] == out.seg[i]
            &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i+2-119)
            &&& c.active.vm.fuel+vm_spent(fs, v, (i+2) as nat) == v[0].active.vm.fuel
            &&& c.active.vm.fuel+vm_spent(fs, v, (i+2) as nat)+3 == 500_000_000
        }),
{
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, path, 2);
    let v = out.v;
    let i = path.v.len()-1;
    let a = v[i];
    let b = v[i+1];
    let c = v[i+2];
    let render = v[118];
    assert(v[0] == path.v[0]);
    assert(v.take(121) =~= path.v.take(121));
    assert(a == path.v.last() && v[118] == path.v[118] && v[119] == path.v[119]);
    assert(v[120] == path.v[120] && a.callers == render.callers.push(render.active));
    RowTrace::launch_vm_step(fs, bytes, v, i);
    a.launch_vm_data(fs, bytes, b);
    assert(b.active.vm.stack == a.active.vm.stack.push(a.active.slots[2]));
    assert(b.active.kind(fs) == Kind::Finish);
    RowTrace::launch_vm_step(fs, bytes, v, i+1);
    assert(b.resume(fs, c) && b.callers.last() == render.active);
    assert(b.callers.drop_last() == render.callers);
    assert(c.active.vm.stack == b.active.vm.stack && c.active.vm.fuel == b.active.vm.fuel);
    assert(RowTrace::ordinary_operation(fs, bytes, a, b, out.seg[i], out.seg[i+1]));
    assert(RowTrace::ordinary_operation(fs, bytes, b, c, out.seg[i+1], out.seg[i+2]));

    let back = RowTrace::ordinary_walk_call_return(fs, bytes, v, 118, i+2);
    assert(back == i+2) by {
        if back <= i {
            RowTrace::ordinary_parse_wait(fs, bytes, v, back, i);
            assert(v[back].callers.len() > render.callers.len());
        } else if back == i+1 {
            assert(b.callers.len() > render.callers.len());
        }
    }
    vm_project(fs, bytes, v, (i+2) as nat);
    out
}

// Consume the first return of the parse called by render at index 118.
// The complete word on the returned stack is the input to Set(4).
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_render_store(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, parent: usize, pc: int)
    -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        path.v.len() < w.len(), path.v.len() <= o.len(),
        guard_turns(fs, bytes, w, o, path.v.len()-1, 1), ({
            let v = path.v;
            let i = v.len()-1;
            let a = v[i-2];
            let b = v[i-1];
            let c = v[i];
            let r = v[118];
            let t = v[120].active.vm.stack.last().value;
            &&& 122 <= i && RowTrace::ordinary_walk_entry(v, v.take(121), a.active.id)
            &&& render_rows(fs, a.active.id, r.active.id, parent, pc)
            &&& v[115].call(fs, v[116]) && v[116].active.id == r.active.id
            &&& r.active.vm.frame.pc == 2 && r.call(fs, v[119]) && v[119].active.id == a.active.id
            &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i-119)
            &&& a.active.vm.frame.pc == 50 && a.active.slots.len() == 8 && a.active.slots[2].value == t
            &&& b.active.id == a.active.id && b.active.vm.frame.pc == 51
            &&& b.callers == r.callers.push(r.active) && b.resume(fs, c)
            &&& c.active.id == r.active.id && c.active.vm.frame.pc == 3
            &&& c.active.slots == r.active.slots && c.active.slots.len() == 12
            &&& c.active.vm.stack == a.active.vm.stack.push(a.active.slots[2])
            &&& c.heaps == a.heaps && 0 < t < c.heaps.last().words().len()
            &&& c.heaps.last().words()[t as int]@.len() > 0
        }),
    ensures out.follows(path), out.v.len() == path.v.len()+1,
        mode_zero_parse_prefix(fs, bytes, w, out), ({
            let v = out.v;
            let i = path.v.len()-1;
            let a = v[i-2];
            let c = v[i];
            let h = v[i+1];
            let word = a.active.slots[2];
            let t = word.value as int;
            &&& RowTrace::ordinary_walk_entry(v, v.take(121), a.active.id)
            &&& v[115].call(fs, v[116]) && v[116].active.id == h.active.id
            &&& v[118].call(fs, v[119]) && v[119].active.id == a.active.id
            &&& v[118].callers.len() > 0
            &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i-119)
            &&& a.active.vm.frame.pc == 50 && v[i-1].active.vm.frame.pc == 51
            &&& v[i-1].resume(fs, c) && h.active.id == v[118].active.id && h.callers == v[118].callers
            &&& h.active.vm.frame == (crate::control::ReplayFrame { pc: 4, ..v[118].active.vm.frame })
            &&& h.active.slots == v[118].active.slots.update(4, word) && h.active.slots[4] == word
            &&& h.active.slots.len() == 12 && h.active.slots[9] == arg(0)
            &&& word.value == v[120].active.vm.stack.last().value
            &&& h.active.vm.stack == a.active.vm.stack && h.active.vm.fuel+1 == c.active.vm.fuel
            &&& h.heaps == a.heaps && 0 < t < h.heaps.last().words().len()
            &&& h.heaps.last().words()[t]@.len() > 0
            &&& h.files == c.files && out.seg[i+1] == out.seg[i]
            &&& h.active.vm.fuel+vm_spent(fs, v, (i+1) as nat)+3 == 500_000_000
        }),
{
    reveal(render_rows);
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, path, 1);
    let v = out.v;
    let i = path.v.len()-1;
    let c = v[i];
    let h = v[i+1];
    assert(v.take(121) =~= path.v.take(121));
    assert(v[115] == path.v[115] && v[116] == path.v[116]);
    assert(v[118] == path.v[118] && v[119] == path.v[119]);
    assert(v[i-2] == path.v[i-2] && v[i-1] == path.v[i-1] && c == path.v.last());
    keep_first_return(path.v, v, 119, i);
    assert(v[116].active.slots[9] == arg(0));
    RowTrace::launch_vm_step(fs, bytes, v, 116);
    v[116].launch_vm_data(fs, bytes, v[117]);
    RowTrace::launch_vm_step(fs, bytes, v, 117);
    v[117].launch_vm_data(fs, bytes, v[118]);
    assert(v[118].active.slots == v[116].active.slots);
    assert(v[118].callers == v[115].callers.push(v[115].active));
    assert(c.active.kind(fs) == Kind::Local(Local::Set(4)));
    RowTrace::launch_vm_step(fs, bytes, v, i);
    c.launch_vm_data(fs, bytes, h);
    assert(h.active.vm.stack == c.active.vm.stack.drop_last());
    assert(c.active.vm.stack.drop_last() =~= v[i-2].active.vm.stack);
    assert(h.active.slots == c.active.slots.update(4, c.active.vm.stack.last()));
    assert(RowTrace::ordinary_operation(fs, bytes, c, h, out.seg[i], out.seg[i+1]));
    vm_project(fs, bytes, v, (i+1) as nat);
    out
}

// PC26 allocates; the next three local instructions determine the two
// complete words consumed by cat at PC30.
#[verifier::spinoff_prover]
proof fn render_copy_operands(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, render: usize)
    requires vm_prefix(fs, bytes, v), render_writes(fs, render), render_row_args_code(fs, render),
        5 <= v.len(), ({
            let a = v[v.len()-5];
            let h = a.heaps.last();
            &&& a.active.id == render && a.active.vm.frame.pc == 26
            &&& a.active.slots.len() == 12 && a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.heaps.len() > 0 && h.valid() && 5 < h.words().len()
            &&& 0 < a.active.slots[3].value < h.words().len()
            &&& 0 < a.active.slots[4].value < h.words().len()
        }),
    ensures ({
        let a = v[v.len()-5];
        let p = v.last();
        let dst = a.heaps.last().words().len() as int;
        let src = a.active.slots[3];
        let table = a.active.slots[4];
        let h = p.heaps.last();
        &&& p.active.id == render && p.active.vm.frame.pc == 30
        &&& p.active.vm.frame.base == a.active.vm.frame.base
        &&& p.active.vm.frame.depth == a.active.vm.frame.depth && p.callers == a.callers
        &&& p.active.slots == a.active.slots.update(6, arg(dst as u64))
        &&& p.active.slots[3] == src && p.active.slots[4] == table && p.active.slots[6] == arg(dst as u64)
        &&& p.active.vm.stack == a.active.vm.stack.push(arg(dst as u64)).push(src)
        &&& p.active.vm.fuel + 5 == a.active.vm.fuel
        &&& h.valid() && a.heaps.last().added(&h, seq![])
        &&& 5 < dst < h.words().len() && 0 < src.value < dst && 0 < table.value < dst
        &&& h.words()[dst]@ == seq![]
        &&& h.words()[src.value as int] == a.heaps.last().words()[src.value as int]
        &&& h.words()[table.value as int] == a.heaps.last().words()[table.value as int]
    }),
{
    reveal(render_writes);
    reveal(render_row_args_code);
    reveal(string_local);
    crate::buffer_rules::byte_units();
    let code = fs[render as int].code@;
    assert(render_write_site(code, 30));
    let i = v.len()-5;
    let a = v[i];
    let b = v[i+1];
    let c = v[i+2];
    let d = v[i+3];
    let p = v[i+4];
    assert(p == v.last());
    assert(a.active.kind(fs) == Kind::Op(12));
    RowTrace::launch_vm_step(fs, bytes, v, i);
    a.launch_vm_data(fs, bytes, b);
    let ready = a.dispatch_input(fs, b);
    assert(a.moved(fs, bytes, b, ready));
    a.allocate_word(fs, bytes, b, ready);

    assert(b.active.kind(fs) == Kind::Local(Local::Set(6)));
    RowTrace::launch_vm_step(fs, bytes, v, i+1);
    b.launch_vm_data(fs, bytes, c);
    assert(c.active.vm.stack == a.active.vm.stack);
    assert(c.active.slots == a.active.slots.update(6, b.active.vm.stack.last()));

    assert(c.active.kind(fs) == Kind::Local(Local::Get(6)));
    RowTrace::launch_vm_step(fs, bytes, v, i+2);
    c.launch_vm_data(fs, bytes, d);
    assert(d.active.vm.stack == a.active.vm.stack.push(c.active.slots[6]));

    assert(d.active.kind(fs) == Kind::Local(Local::Get(3)));
    RowTrace::launch_vm_step(fs, bytes, v, i+3);
    d.launch_vm_data(fs, bytes, p);
    assert(p.active.vm.stack == d.active.vm.stack.push(d.active.slots[3]));
}

// Mirror this successful cat using its two actual operands. The launch
// projection's fixed growth bound does not apply to the source length.
#[verifier::spinoff_prover]
proof fn render_copy_edge(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    heaps: Seq<ReplayHeap>, dst: u64, src: u64) -> (next: ReplayHeap)
    requires mode_turn(fs, bytes, a, b, moved()),
        a.id < fs.len(), a.vm.frame.pc+1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Op(17),
        a.heap.kind() == 0 && a.heap.valid() && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid(), heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), ({
            let h = heaps.last();
            let n = a.vm.stack.len();
            &&& n == a.vm.frame.base+2
            &&& a.vm.stack[n-2].value == dst && a.vm.stack[n-1].value == src
            &&& 5 < dst < h.words().len() && 0 < src < dst && h.words()[dst as int]@ == seq![]
            &&& h.used() + h.words()[src as int]@.len() <= quota()
        }),
    ensures ({
        let h = heaps.last();
        let cells = h.words()[src as int]@;
        let p = a.launch_point(heaps);
        let q = b.launch_point(heaps.push(next));
        &&& next.valid() && b.heap.valid() && b.heap.kind() == 0
        &&& next.words() == b.heap.words() && crate::mode_heap::covered(&next, &b.heap)
        &&& h.edited(&next, dst as usize, cells) && h.grew(&next, cells.len() as int)
        &&& b.heap.free() + 8 * cells.len() == a.heap.free()
        &&& p.vm_step(fs, bytes, q) && RowTrace::ordinary_operation(fs, bytes, p, q, a.segment, b.segment)
        &&& b.vm.frame.pc == a.vm.frame.pc+1 && b.vm.frame.base == a.vm.frame.base
        &&& b.vm.frame.depth == a.vm.frame.depth
        &&& b.vm.stack == a.vm.stack.take(a.vm.frame.base as int) && b.vm.fuel+3 == a.vm.fuel
        &&& b.id == a.id && b.callers == a.callers && b.slots == a.slots
        &&& b.files == a.files && b.segment == a.segment
    }),
{
    use crate::mode_heap::{ModeFault, ModeResult};
    use crate::procedure::{DataFault, buffer_completion, buffer_transition, can_invoke, data_cost, output_status};
    let k = Kind::Op(17);
    let h = heaps.last();
    let cells = h.words()[src as int]@;
    let len = fs[a.id as int].code@.len() as usize;
    let g = rebased(&a.heap);
    assert(mode_host(fs, bytes, a, b, moved()));
    let (told, d) = choose |told: Result<(), DataFault<ModeFault>>, d: Option<DispatchStatus>| {
        &&& #[trigger] mode_buffered(k, bytes, a, b, told)
        &&& #[trigger] a.on(g).b.control(k, len, b.on(g).b, finished(told), d)
        &&& moved() == match d {
            Some(r) => ModeAnswer { told: answer(r, b.vm), fault: None },
            None => ModeAnswer { told: Answer::Stopped, fault: match told {
                Err(DataFault::Host(e)) => Some(e), _ => None,
            } },
        }
    };
    assert(d.unwrap().0 == Ok(ReplayProgress::Moved) && told.is_ok());
    assert(can_invoke(k, PRIMITIVES@, a.heap.size() as usize, a.vm.frame.base, a.vm.stack, a.vm.fuel));
    let result = choose |r: ModeResult| #[trigger] mode_completion(k, bytes, a, b, r, told);
    assert(result.is_ok());
    crate::audit_rules::buffer_rows();
    crate::procedure::buffer_arity(k);
    assert(data_cost(k, PRIMITIVES@) == Some((2nat, 0nat, 3nat)));
    let n = a.vm.stack.len();
    let args = a.vm.stack.subrange(n-2, n as int);
    assert(args.len() == 2 && args[0] == a.vm.stack[n-2] && args[1] == a.vm.stack[n-1]);
    let op = HeapOp { kind: k, args };
    assert(op.ready(a.heap.size()) && op.gain(bytes, a.heap.words()) == cells.len());
    let (z, r) = mirror_step(op, bytes, &a.heap, &b.heap, &h, result);
    crate::mode_heap::mode_step_valid(k, bytes, &a.heap, &b.heap, args, result);
    assert(result == crate::mode_heap::wrap(r));
    assert(buffer_effect(k, bytes, &h, &z, args, r) && r == Ok(None));
    assert(h.cat_effect(&z, dst as usize, src as usize, true));
    assert(cells.take(cells.len() as int) =~= cells);
    assert(h.words()[dst as int]@ + cells =~= cells);

    // On the mode heap the same successful append debits eight bytes per
    // copied word. The hypotheses put the fresh handle outside the streams.
    assert(a.heap.handle(dst as int) && !crate::mode_heap::streamed(a.heap.kind(), dst as int));
    assert(!crate::mode_heap::streamed(a.heap.kind(), src as int));
    let append = choose |r: Result<(), ModeFault>|
        #[trigger] a.heap.appended(&b.heap, dst as int, cells, r) && result == crate::mode_heap::done(r);
    assert(append == Ok(()));
    let copied = choose |n: int| #[trigger] a.heap.stopped(dst as int, cells, n, append)
        && a.heap.paid(&b.heap, dst as int, n)
        && a.heap.edited(&b.heap, dst as int, a.heap.words()[dst as int]@ + cells.take(n));
    assert(copied == cells.len());

    let p = a.launch_point(heaps);
    let q = b.launch_point(heaps.push(z));
    let cost = data_cost(k, PRIMITIVES@).unwrap();
    let ok = output_status(k, a.vm.stack, a.vm.fuel, cost, r);
    assert(ok == Ok(()));
    assert(buffer_completion(k, bytes, &h, &z, a.vm.stack, b.vm.stack, a.vm.fuel, b.vm.fuel, r, ok));
    assert(buffer_transition(k, bytes, &h, &z, a.vm.frame.base, a.vm.stack,
        b.vm.stack, a.vm.fuel, b.vm.fuel, ok));
    let ready = p.dispatch_input(fs, q);
    assert(ready == (ReplayState { frame: a.vm.frame, ..b.vm }));
    assert(step_result::<()>(fs, a.id as int, ready, b.vm, Ok(ReplayProgress::Moved)));
    assert(p.data_done(fs, bytes, q, ready));
    assert(p.vm_step(fs, bytes, q));
    assert(RowTrace::ordinary_operation(fs, bytes, p, q, a.segment, b.segment));
    z
}

// The head is one edge beyond the supplied PC30 prefix of this mode-zero
// execution. A caller can pass it to first_read with its earlier interval.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_render_copy(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath) -> (head: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path), ({
        let v = path.v;
        let a = v[v.len()-5];
        let render = v[118].active.id;
        let h = a.heaps.last();
        &&& render_writes(fs, render) && render_row_args_code(fs, render)
        &&& a.active.id == render && a.active.vm.frame.pc == 26
        &&& a.callers == v[118].callers && a.active.vm.frame.base == v[118].active.vm.frame.base
        &&& a.active.vm.frame.depth == v[118].active.vm.frame.depth
        &&& a.active.slots.len() == 12 && a.active.vm.stack.len() == a.active.vm.frame.base
        &&& a.heaps.len() > 0 && h.valid() && 5 < h.words().len()
        &&& 0 < a.active.slots[3].value < h.words().len()
        &&& 0 < a.active.slots[4].value < h.words().len()
        &&& v[120].active.vm.stack.len() > 0 && a.active.slots[4].value == v[120].active.vm.stack.last().value
        &&& v.last().heaps.last().used() + h.words()[a.active.slots[3].value as int]@.len() <= quota()
        &&& turned(fs, bytes, w, o, v.len()-1) && o[v.len()-1] == moved()
    }),
    ensures head.follows(path), head.v.len() == path.v.len()+1,
        mode_zero_parse_prefix(fs, bytes, w, head), ({
            let a = path.v[path.v.len()-5];
            let p = path.v.last();
            let q = head.v.last();
            let h = p.heaps.last();
            let z = q.heaps.last();
            let src = a.active.slots[3];
            let table = a.active.slots[4];
            let dst = a.heaps.last().words().len();
            let cells = a.heaps.last().words()[src.value as int]@;
            let i = path.v.len()-1;
            &&& p.active.vm.frame.pc == 30 && p.active.kind(fs) == Kind::Op(17)
            &&& q.active.vm.frame.pc == 31 && q.active.kind(fs) == Kind::Loop
            &&& q.active.id == head.v[118].active.id && q.callers == head.v[118].callers
            &&& q.active.vm.frame.base == a.active.vm.frame.base
            &&& q.active.vm.frame.depth == a.active.vm.frame.depth
            &&& q.active.vm.stack == a.active.vm.stack && q.active.vm.stack.len() == q.active.vm.frame.base
            &&& q.active.slots == a.active.slots.update(6, arg(dst as u64))
            &&& q.active.slots[6] == arg(dst as u64) && q.active.slots[3] == src && q.active.slots[4] == table
            &&& table.value == head.v[120].active.vm.stack.last().value
            &&& z.words()[dst as int]@ == cells
            &&& z.words()[src.value as int] == a.heaps.last().words()[src.value as int]
            &&& z.words()[table.value as int] == a.heaps.last().words()[table.value as int]
            &&& outside_fields(p.active.kind(fs), p.active.vm.stack, p.active.vm.frame.base,
                table.value, table.value as nat+1)
            &&& q.heaps == p.heaps.push(z) && q.files == p.files && head.seg.last() == path.seg.last()
            &&& p.vm_step(fs, bytes, q)
            &&& q.active.vm.fuel+3 == p.active.vm.fuel && q.active.vm.fuel+8 == a.active.vm.fuel
            &&& h.grew(&z, cells.len() as int) && z.used() == a.heaps.last().used() + cells.len()
            &&& w[i+1].heap.free() + 8 * cells.len() == w[i].heap.free()
        }),
{
    reveal(projected_launch);
    reveal(render_writes);
    reveal(render_row_args_code);
    crate::buffer_rules::byte_units();
    let v = path.v;
    let i = v.len()-1;
    let a = v[i-4];
    let p = v[i];
    render_copy_operands(fs, bytes, v, v[118].active.id);
    assert(p.active.kind(fs) == Kind::Op(17));
    let h = p.heaps.last();
    let dst = p.active.slots[6].value;
    let src = p.active.slots[3].value;
    let table = p.active.slots[4].value;
    assert(p == v.last() && p == w[i].launch_point(p.heaps) && path.seg[i] == w[i].segment);
    assert(p.active.vm.stack.len() == a.active.vm.stack.len()+2);
    assert(p.active.vm.stack.last().value == src && p.active.vm.stack[p.active.vm.stack.len()-2].value == dst);
    assert(outside_fields(p.active.kind(fs), p.active.vm.stack, p.active.vm.frame.base,
        table, table as nat+1));
    let z = render_copy_edge(fs, bytes, w[i], w[i+1], p.heaps, dst, src);
    let q = w[i+1].launch_point(p.heaps.push(z));
    assert(q.active.vm.stack =~= a.active.vm.stack);
    assert(q.active.kind(fs) == Kind::Loop);
    assert(z.words()[table as int] == h.words()[table as int]);
    assert(z.words()[src as int] == h.words()[src as int]);

    let y = v.push(q);
    let ys = path.seg.push(w[i+1].segment);
    assert forall |j: int| 0 <= j < y.len()-1 implies #[trigger] y[j].vm_step(fs, bytes, y[j+1]) by {
        if j < i { assert(v[j].vm_step(fs, bytes, v[j+1])); }
    }
    assert forall |j: int| 0 <= j < y.len()-1 implies
        #[trigger] RowTrace::ordinary_operation(fs, bytes, y[j], y[j+1], ys[j], ys[j+1]) by {
        if j < i { assert(RowTrace::ordinary_operation(fs, bytes, v[j], v[j+1], path.seg[j], path.seg[j+1])); }
    }
    assert forall |j: int| 0 <= j < y.len() implies ({
        let x = #[trigger] y[j];
        &&& x == w[j].launch_point(x.heaps) && ys[j] == w[j].segment
        &&& x.heaps.len() > 0 && crate::mode_heap::same_contents(&x.heaps.last(), &w[j].heap)
    }) by { if j <= i { assert(y[j] == v[j]); } }
    assert(y.take(v.len() as int) =~= v);
    assert(ys.take(path.seg.len() as int) =~= path.seg);
    assert(vm_entry(fs, y));
    assert(projected_launch(w, y, ys));
    assert(vm_prefix(fs, bytes, y));
    assert(RowTrace::ordinary_edges(fs, bytes, y, ys));
    DrivePath { v: y, seg: ys, ..path }
}

// Compare the two render frames against the same saved caller stack.
#[verifier::spinoff_prover]
proof fn render_first_read_frame(fs: Seq<Function>, bytes: Seq<u8>, y: Seq<RowPoint>, i: int, p: int)
    requires vm_prefix(fs, bytes, y), 118 <= i <= p < y.len(),
        y[i].active.id == y[118].active.id && y[i].callers == y[118].callers,
        y[i].callers.len() > 0 && y[p].callers.len() == y[i].callers.len(),
        y[p].active.id == y[i].active.id,
        forall |j: int| i <= j < p ==> y[i].callers.len() <= (#[trigger] y[j]).callers.len(),
    ensures y[p].callers == y[118].callers,
        y[p].active.vm.frame.base == y[118].active.vm.frame.base,
        y[p].active.vm.frame.depth == y[118].active.vm.frame.depth,
{
    let d = y[i].callers.len();
    let r = y[i].active.id;
    assert forall |j: int| i <= j <= p implies d <= (#[trigger] y[j]).callers.len() by {
        if j < p { assert(y[i].callers.len() <= y[j].callers.len()); }
    }
    RowTrace::ordinary_walk_saved_callers(fs, bytes, y, i, p, d);
    assert(y[p].callers.take(d as int) =~= y[p].callers);
    assert(y[i].callers.take(d as int) =~= y[i].callers);
    vm_project(fs, bytes, y, p as nat);
    vm_project(fs, bytes, y, 118);
    let full = vm_trace(fs, y, p as nat);
    full.nested_progress(fs, bytes, 118);
    full.nested_progress(fs, bytes, p as nat);
    assert(y[p].active.vm.frame.base + fs[r as int].args == y[p].callers.last().vm.stack.len());
    assert(y[118].active.vm.frame.base + fs[r as int].args == y[118].callers.last().vm.stack.len());
}

// Only the two live slots and the returned table cross the intervening calls.
#[verifier::spinoff_prover]
proof fn render_first_read_span(fs: Seq<Function>, bytes: Seq<u8>, y: Seq<RowPoint>, i: int, machine: usize)
    requires vm_prefix(fs, bytes, y), declared_slots(fs, y[0].active), 0 <= i < y.len()-1, ({
        let a = y[i];
        let r = a.active.id;
        let d = a.callers.len();
        let t = a.active.slots[4].value;
        &&& a.active.slots.len() == 12 && a.heaps.len() > 0 && a.heaps.last().valid()
        &&& 0 < t < a.heaps.last().words().len()
        &&& render_genesis_code(fs, bytes, r) && render_runtime_code(fs, bytes, r, machine)
        &&& render_writes(fs, r)
        &&& y.last().callers.len() == d
        &&& forall |j: int| i <= j < y.len()-1 ==> ({
            let x = #[trigger] y[j];
            &&& d <= x.callers.len()
            &&& x.callers.len() == d ==> x.active.id == r && 4 <= x.active.vm.frame.pc < 31
            &&& outside_fields(x.active.kind(fs), x.active.vm.stack, x.active.vm.frame.base, t, t as nat+1)
        })
    }),
    ensures ({
        let a = y[i];
        let h = y.last();
        let t = a.active.slots[4].value as int;
        &&& h.active.id == a.active.id && h.active.slots.len() == a.active.slots.len()
        &&& h.active.slots[4] == a.active.slots[4] && h.active.slots[9] == a.active.slots[9]
        &&& h.heaps.len() > 0 && h.heaps.last().valid() && t < h.heaps.last().words().len()
        &&& h.heaps.last().words()[t] == a.heaps.last().words()[t]
    }),
{
    reveal(render_genesis_code);
    reveal(render_runtime_code);
    reveal(render_writes);
    let p = y.len()-1;
    let a = y[i];
    let r = a.active.id;
    let d = a.callers.len();
    let t = a.active.slots[4].value;
    let code = fs[r as int].code@;
    vm_project(fs, bytes, y, p as nat);
    let full = vm_trace(fs, y, p as nat);
    assert(full.points =~= y);
    let n = (p-i) as nat;
    let span = RowTrace {
        points: y.subrange(i, p+1),
        ready: full.ready.subrange(i, p),
    };
    assert(span.points[0] == a && span.points[n as int] == y[p]);
    assert forall |k: int| 0 <= k < n implies ({
        let x = #[trigger] span.points[k];
        &&& span.edge(fs, bytes, k)
        &&& outside_fields(x.active.kind(fs), x.active.vm.stack, x.active.vm.frame.base, t, t as nat+1)
        &&& d <= x.callers.len()
        &&& x.callers.len() == d ==> ({
            let op = x.active.kind(fs);
            &&& !matches!(op, Kind::Finish | Kind::Return)
            &&& !matches!(op, Kind::Local(Local::Get(4) | Local::Set(4) | Local::Set(9)))
            &&& if let Kind::Local(Local::Set(s)) = op { s < x.active.slots.len() } else { true }
        })
    }) by {
        let j = i+k;
        let x = y[j];
        assert(span.points[k] == x && span.points[k+1] == y[j+1]);
        assert(span.ready[k] == full.ready[j] && full.edge(fs, bytes, j));
        if x.callers.len() == d {
            let pc = x.active.vm.frame.pc;
            assert(render_write_site(code, 30));
            if pc < 13 {
                assert(pc == 4 || pc == 5 || pc == 6 || pc == 7 || pc == 8
                    || pc == 9 || pc == 10 || pc == 11 || pc == 12);
            } else if pc < 26 {
                assert(pc == 13 || pc == 14 || pc == 15 || pc == 16 || pc == 17 || pc == 18
                    || pc == 19 || pc == 20 || pc == 21 || pc == 22 || pc == 23 || pc == 24 || pc == 25);
            } else {
                assert(pc == 26 || pc == 27 || pc == 28 || pc == 29 || pc == 30);
                if pc == 27 {
                    assert(code[27].kind == Kind::Local(Local::Set(6)));
                    prefix_slots(fs, bytes, y, j as nat);
                }
            }
        }
    }
    assert(span.kept_path(fs, bytes, t, t as nat+1));
    assert(span.live_slot(fs, 0, n as int, d, 4) && span.live_slot(fs, 0, n as int, d, 9));
    span.saved_slot(fs, bytes, t, 0, n as int, d, 4, n as int);
    span.saved_slot(fs, bytes, t, 0, n as int, d, 9, n as int);
    span.table_prefix(fs, bytes, t, t as nat+1, n);
    assert(span.owner(n as int, d) == y[p].active);
    assert(y[p].heaps.last().words()[t as int] == a.heaps.last().words()[t as int]);
}

// Read the loop index and table handle, then replace the handle with the
// length on the four actual edges. Only Op(13) extends the heap history.
#[verifier::spinoff_prover]
proof fn render_first_read_steps(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    seg: Seq<ReplaySegment>, p: int)
    requires vm_prefix(fs, bytes, v), RowTrace::ordinary_edges(fs, bytes, v, seg),
        0 <= p && p+4 < v.len(), v[p].active.slots.len() == 12, ({
            let h = v[p];
            let t = h.active.slots[4].value;
            &&& render_row_args_code(fs, h.active.id) && h.active.vm.frame.pc == 31
            &&& h.active.slots[9] == arg(0)
            &&& h.heaps.len() > 0 && h.heaps.last().valid() && 0 < t < h.heaps.last().words().len()
        }),
    ensures v[p+2].active.vm.frame.pc == 33,
        v[p+2].active.kind(fs) == Kind::Local(Local::Get(4)),
        v[p+2].active.vm.stack == v[p].active.vm.stack.push(arg(0)),
        v[p+3].active.vm.frame.pc == 34,
        v[p+3].active.vm.stack == v[p+2].active.vm.stack.push(v[p].active.slots[4]),
        v[p+3].active.kind(fs) == Kind::Op(13),
        v[p+3].active.slots[4] == v[p].active.slots[4],
        v[p+3].heaps == v[p].heaps,
        v[p+4].active.vm.frame.pc == 35,
        ({
            let t = v[p].active.slots[4].value as int;
            let cells = v[p].heaps.last().words()[t]@;
            v[p+4].active.vm.stack == v[p+2].active.vm.stack.push(arg(cells.len() as u64))
        }),
        v[p+4].heaps == v[p].heaps.push(v[p].heaps.last()),
        v[p+4].active.slots == v[p].active.slots,
        v[p+4].callers == v[p].callers,
        v[p+4].active.id == v[p].active.id,
        v[p+4].files == v[p].files,
        seg[p+4] == seg[p],
        v[p+2].active.vm.fuel+2 == v[p].active.vm.fuel,
        v[p+3].active.vm.fuel+1 == v[p+2].active.vm.fuel,
        v[p+4].active.vm.fuel+3 == v[p+3].active.vm.fuel,
{
    reveal(render_row_args_code);
    reveal(string_local);
    let r = v[p].active.id;
    let h = v[p];
    let word = h.active.slots[4];
    assert(v[p].active.kind(fs) == Kind::Loop);
    RowTrace::launch_vm_step(fs, bytes, v, p);
    assert(string_dispatch(fs, r, v[p], v[p+1]));
    assert(v[p+1].active.vm.stack =~= h.active.vm.stack);
    assert(v[p+1].active.vm.fuel+1 == h.active.vm.fuel);
    assert(v[p+1].files == h.files);
    assert(v[p+1].active.kind(fs) == Kind::Local(Local::Get(9)));
    RowTrace::launch_vm_step(fs, bytes, v, p+1);
    v[p+1].launch_vm_data(fs, bytes, v[p+2]);
    assert(v[p+2].active.vm.stack == h.active.vm.stack.push(arg(0)));
    assert(v[p+2].active.slots == h.active.slots && v[p+2].heaps == h.heaps);
    assert(v[p+2].active.vm.fuel+1 == v[p+1].active.vm.fuel);
    assert(v[p+2].files == h.files);
    assert(v[p+2].active.kind(fs) == Kind::Local(Local::Get(4)));
    RowTrace::launch_vm_step(fs, bytes, v, p+2);
    v[p+2].launch_vm_data(fs, bytes, v[p+3]);
    assert(v[p+3].active.vm.stack == v[p+2].active.vm.stack.push(word));
    assert(v[p+3].active.slots == h.active.slots && v[p+3].heaps == h.heaps);
    assert(v[p+3].active.vm.fuel+1 == v[p+2].active.vm.fuel);
    assert(v[p+3].files == h.files);
    assert(v[p+3].active.kind(fs) == Kind::Op(13));
    // The length receipt covers the stack and heap. The same VM edge
    // supplies file preservation, since the instruction is not a save.
    RowTrace::launch_vm_step(fs, bytes, v, p+3);
    assert(v[p+4].files == v[p+3].files);
    RowTrace::ordinary_length(fs, bytes, v, p+3);
    v[p+3].rule_guard_length(fs, v[p+4], v[p+3].dispatch_input(fs, v[p+4]));
    assert(v[p+3].active.vm.stack.drop_last() =~= v[p+2].active.vm.stack);
    assert(v[p+3].active.vm.stack.last() == word);
    assert(RowTrace::ordinary_operation(fs, bytes, v[p], v[p+1], seg[p], seg[p+1]));
    assert(RowTrace::ordinary_operation(fs, bytes, v[p+1], v[p+2], seg[p+1], seg[p+2]));
    assert(RowTrace::ordinary_operation(fs, bytes, v[p+2], v[p+3], seg[p+2], seg[p+3]));
    assert(RowTrace::ordinary_operation(fs, bytes, v[p+3], v[p+4], seg[p+3], seg[p+4]));
    assert(seg[p] == seg[p+1] && seg[p+1] == seg[p+2]);
    assert(seg[p+2] == seg[p+3] && seg[p+3] == seg[p+4]);
}

// Join only the two prefix relations and the facts carried by the loop
// head. The intervening quantified trace and mode-machine turns stay in
// the caller, outside the proof of the four edges and the final debit.
#[verifier::spinoff_prover]
proof fn render_first_read_finish(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, head: DrivePath, out: DrivePath)
    requires head.follows(path), path.v.len() < head.v.len(),
        out.follows(head), out.v.len() == head.v.len()+4,
        vm_prefix(fs, bytes, out.v), RowTrace::ordinary_edges(fs, bytes, out.v, out.seg),
        path.v.len() >= 124, head.v.last().active.slots.len() == 12, ({
            let v = path.v;
            let i = v.len()-1;
            let a = v.last();
            let h = head.v.last();
            let t = h.active.slots[4].value as int;
            &&& v[0].active.vm.fuel+3 == 500_000_000
            &&& v[118].call(fs, v[119]) && v[i-2].resume(fs, v[i-1])
            &&& v[119].active.id == v[i-3].active.id && v[i-3].active.vm.frame.pc == 50
            &&& v[i-2].active.vm.frame.pc == 51 && v[i-1].active.vm.frame.pc == 3
            &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i-1-119)
            &&& h.active.id == v[118].active.id && h.callers == v[118].callers
            &&& h.active.vm.frame.base == v[118].active.vm.frame.base
            &&& h.active.vm.frame.depth == v[118].active.vm.frame.depth
            &&& h.active.slots[4] == a.active.slots[4] && a.active.slots[4] == v[i-3].active.slots[2]
            &&& h.active.slots[9] == arg(0) && h.active.vm.frame.pc == 31
            &&& h.heaps.len() > 0 && h.heaps.last().valid() && 0 < t < h.heaps.last().words().len()
            &&& h.heaps.last().words()[t] == a.heaps.last().words()[t]
            &&& render_row_args_code(fs, h.active.id)
        }),
    ensures out.follows(path), ({
            let v = out.v;
            let i = path.v.len()-1;
            let p = head.v.len()-1;
            let a = path.v.last();
            let h = v[p];
            let read = v[p+2];
            let len = v[p+3];
            let next = v[p+4];
            let word = a.active.slots[4];
            let t = word.value as int;
            let cells = a.heaps.last().words()[t]@;
            &&& v[118].call(fs, v[119]) && v[i-2].resume(fs, v[i-1])
            &&& v[119].active.id == v[i-3].active.id && v[i-3].active.vm.frame.pc == 50
            &&& v[i-2].active.vm.frame.pc == 51 && v[i-1].active.vm.frame.pc == 3
            &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i-1-119)
            &&& h.active.id == v[118].active.id && h.callers == v[118].callers
            &&& h.active.vm.frame.base == v[118].active.vm.frame.base
            &&& h.active.vm.frame.depth == v[118].active.vm.frame.depth
            &&& h.active.slots[4] == v[i-3].active.slots[2] && h.active.slots[9] == arg(0)
            &&& h.active.vm.frame.pc == 31 && read.active.vm.frame.pc == 33
            &&& read.active.kind(fs) == Kind::Local(Local::Get(4))
            &&& read.active.vm.stack == h.active.vm.stack.push(arg(0))
            &&& len.active.vm.frame.pc == 34 && len.active.vm.stack == read.active.vm.stack.push(word)
            &&& len.active.kind(fs) == Kind::Op(13) && len.active.slots[4] == word
            &&& len.heaps == h.heaps && len.heaps.last().words()[t]@ == cells
            &&& next.active.vm.frame.pc == 35 && next.active.vm.stack == read.active.vm.stack.push(arg(cells.len() as u64))
            &&& next.heaps == h.heaps.push(h.heaps.last()) && next.active.slots == h.active.slots
            &&& next.callers == h.callers && next.active.id == h.active.id
            &&& next.files == h.files && out.seg[p+4] == out.seg[p]
            &&& read.active.vm.fuel+2 == h.active.vm.fuel && len.active.vm.fuel+1 == read.active.vm.fuel
            &&& next.active.vm.fuel+3 == len.active.vm.fuel
            &&& next.active.vm.fuel+vm_spent(fs, v, (p+4) as nat)+3 == 500_000_000
        }),
{
    let v = out.v;
    let i = path.v.len()-1;
    let p = head.v.len()-1;
    assert(v.take(path.v.len() as int) =~= path.v);
    assert(out.seg.take(path.seg.len() as int) =~= path.seg);
    keep_first_return(path.v, v, 119, i-1);
    assert(v[0] == path.v[0] && v[118] == path.v[118] && v[119] == path.v[119]);
    assert(v[i-3] == path.v[i-3] && v[i-2] == path.v[i-2] && v[i-1] == path.v[i-1]);
    assert(v[p] == head.v.last());
    render_first_read_steps(fs, bytes, v, out.seg, p);
    vm_project(fs, bytes, v, (p+4) as nat);
}

// The caller supplies the intervening projection through the first loop
// head. Track the suspended render slots across nested calls and protect
// just the returned row buffer, even when the runtime and Rust buffers grow.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_render_first_read(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, head: DrivePath, machine: usize)
    -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path), mode_zero_parse_prefix(fs, bytes, w, head),
        head.follows(path), path.v.len() < head.v.len(), declared_slots(fs, path.v[0].active),
        head.v.len()+4 <= w.len(), head.v.len()+3 <= o.len(),
        guard_turns(fs, bytes, w, o, head.v.len()-1, 4), ({
            let v = head.v;
            let i = path.v.len()-1;
            let p = v.len()-1;
            let a = path.v.last();
            let r = a.active.id;
            let d = a.callers.len();
            let t = a.active.slots[4].value;
            &&& 123 <= i && RowTrace::ordinary_walk_entry(path.v, path.v.take(121), path.v[i-3].active.id)
            &&& path.v[118].call(fs, path.v[119]) && path.v[i-2].resume(fs, path.v[i-1])
            &&& path.v[119].active.id == path.v[i-3].active.id && path.v[i-3].active.vm.frame.pc == 50
            &&& path.v[i-2].active.vm.frame.pc == 51 && path.v[i-1].active.vm.frame.pc == 3
            &&& RowTrace::ordinary_shallower(path.v, 119).index_of_first(true) == Some(i-1-119)
            &&& r == path.v[118].active.id && a.callers == path.v[118].callers && d > 0
            &&& a.active.vm.frame.pc == 4 && a.active.slots.len() == 12 && a.active.slots[9] == arg(0)
            &&& a.active.slots[4] == path.v[i-3].active.slots[2] && t == path.v[120].active.vm.stack.last().value
            &&& 0 < t < a.heaps.last().words().len() && a.heaps.last().words()[t as int]@.len() > 0
            &&& render_genesis_code(fs, bytes, r) && render_runtime_code(fs, bytes, r, machine)
            &&& render_writes(fs, r) && render_row_args_code(fs, r)
            &&& v[p].active.vm.frame.pc == 31 && v[p].callers.len() == d
            &&& v[p].active.vm.stack.len() == v[p].active.vm.frame.base
            &&& forall |j: int| i <= j < p ==> #[trigger] turned(fs, bytes, w, o, j) && o[j] == moved()
            &&& forall |j: int| i <= j < p ==> ({
                let x = #[trigger] v[j];
                &&& d <= x.callers.len()
                &&& x.callers.len() == d ==> x.active.id == r && 4 <= x.active.vm.frame.pc < 31
                &&& outside_fields(x.active.kind(fs), x.active.vm.stack, x.active.vm.frame.base, t, t as nat+1)
            })
        }),
    ensures out.follows(head), out.follows(path), out.v.len() == head.v.len()+4,
        mode_zero_parse_prefix(fs, bytes, w, out), ({
            let v = out.v;
            let i = path.v.len()-1;
            let p = head.v.len()-1;
            let a = path.v.last();
            let h = v[p];
            let read = v[p+2];
            let len = v[p+3];
            let next = v[p+4];
            let word = a.active.slots[4];
            let t = word.value as int;
            let cells = a.heaps.last().words()[t]@;
            &&& v[118].call(fs, v[119]) && v[i-2].resume(fs, v[i-1])
            &&& v[119].active.id == v[i-3].active.id && v[i-3].active.vm.frame.pc == 50
            &&& v[i-2].active.vm.frame.pc == 51 && v[i-1].active.vm.frame.pc == 3
            &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i-1-119)
            &&& h.active.id == v[118].active.id && h.callers == v[118].callers
            &&& h.active.vm.frame.base == v[118].active.vm.frame.base
            &&& h.active.vm.frame.depth == v[118].active.vm.frame.depth
            &&& h.active.slots[4] == v[i-3].active.slots[2] && h.active.slots[9] == arg(0)
            &&& h.active.vm.frame.pc == 31 && read.active.vm.frame.pc == 33
            &&& read.active.kind(fs) == Kind::Local(Local::Get(4))
            &&& read.active.vm.stack == h.active.vm.stack.push(arg(0))
            &&& len.active.vm.frame.pc == 34 && len.active.vm.stack == read.active.vm.stack.push(word)
            &&& len.active.kind(fs) == Kind::Op(13) && len.active.slots[4] == word
            &&& len.heaps == h.heaps && len.heaps.last().words()[t]@ == cells
            &&& next.active.vm.frame.pc == 35 && next.active.vm.stack == read.active.vm.stack.push(arg(cells.len() as u64))
            &&& next.heaps == h.heaps.push(h.heaps.last()) && next.active.slots == h.active.slots
            &&& next.callers == h.callers && next.active.id == h.active.id
            &&& next.files == h.files && out.seg[p+4] == out.seg[p]
            &&& read.active.vm.fuel+2 == h.active.vm.fuel && len.active.vm.fuel+1 == read.active.vm.fuel
            &&& next.active.vm.fuel+3 == len.active.vm.fuel
            &&& next.active.vm.fuel+vm_spent(fs, v, (p+4) as nat)+3 == 500_000_000
        }),
{
    let y = head.v;
    let i = path.v.len()-1;
    let p = y.len()-1;
    let a = path.v.last();
    assert(y[0] == path.v[0] && y[118] == path.v[118]);
    assert(y[i] == a && y[p] == head.v.last());
    assert(a.heaps.len() > 0 && a.heaps.last().valid());
    render_first_read_span(fs, bytes, y, i, machine);
    render_first_read_frame(fs, bytes, y, i, p);

    let out = mode_zero_parse_project_guard(fs, bytes, w, o, head, 4);
    assert(path.v.take(121)[0] == path.v[0]);
    assert(path.v[0].active.vm.fuel+3 == 500_000_000);
    render_first_read_finish(fs, bytes, path, head, out);
    out
}
}
