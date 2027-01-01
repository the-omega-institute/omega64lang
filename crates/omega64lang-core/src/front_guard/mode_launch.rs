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

/// The audited root keeps its compiler bytes. The ordinary heap uses the
/// two inputs read by the current launch.
proof fn launch_start(fs: Seq<Function>, compiler_bytes: Seq<u8>, source: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, mode: u64, r: ReplayHeap, h: ModeHeap) -> (p: Plain)
    requires root.initial(fs, compiler_bytes, 500_000_000), loaded(mode, source, table, &r, &h),
    ensures poised(fs, 500_000_000, prepared(root, r), p), p.id == root.id,
        mode_poised(fs, 500_000_000, ModeMachine::of(prepared(root, r), h), p),
        at_start(p, root.id, source, startup_table(mode, table)),
{
    let (m, p) = launched(fs, compiler_bytes, 500_000_000, root);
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
    let p = launch_start(fs, s, s, table, root, mode, r, h);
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
    let p = launch_start(fs, s, s, table, root, mode, r, h);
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
    pub(crate) closed spec fn launch_point(self, heaps: Seq<ReplayHeap>) -> RowPoint {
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
        matches!(a.launch_point(heaps).active.kind(fs), Kind::Local(_) | Kind::Op(0 | 1 | 2 | 5 | 7 | 8 | 10 | 11 | 27)),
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
    if let Kind::Op(n @ (0 | 1 | 2 | 5 | 7 | 8 | 10 | 11)) = k {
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

pub(crate) closed spec fn ordinary_after_second_mode(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    first: int, last: int,
) -> bool {
    forall |i: int| first <= i < last ==> #[trigger] turned(fs, bytes, w, o, i) && o[i] == moved()
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_second_push_round(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>,
    value: u64, fuel: usize,
) -> (out: (RowPoint, Seq<ModeMachine>, Seq<ModeAnswer>))
    requires ordinary_second_turn(fs, bytes, w, o),
        w[5].id < fs.len(), 10 < fs[w[5].id as int].code@.len() <= usize::MAX,
        fs[w[5].id as int].code@[9].kind == Kind::Local(crate::control::Local::Push(2)),
        fs[w[5].id as int].code@[9].depth == 1,
        w[5].vm.frame.pc == 9 && w[5].vm.frame.base == 0,
        w[5].vm.stack == seq![ReplayWord { value: 0, origin: None }], value == 2 && fuel + 1 == w[5].vm.fuel,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == w[5].heap.words(),
        w[5].heap.kind() == 0 && w[5].segment.shaped(),
    ensures ({
        let (q, turns, answers) = out;
        let a = w[5];
        &&& turns.len() == 7 && answers.len() == 6
        &&& turns.take(6) == w && answers.take(5) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 6)
        &&& turns[6] == (ModeMachine { vm: q.active.vm, ..a })
        &&& q.active == (RowFrame { id: a.id, vm: turns[6].vm, slots: a.slots })
        &&& q.heaps == heaps
        &&& q.active.vm.frame == (crate::control::ReplayFrame { pc: 10, ..a.vm.frame })
        &&& q.active.vm.stack == seq![ReplayWord { value: 0, origin: None },
            ReplayWord { value, origin: None }] && q.active.vm.fuel == fuel
    }),
{
    let a = w[5];
    let l = crate::control::Local::Push(value);
    let k = Kind::Local(l);
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 10, ..a.vm.frame },
        stack: a.vm.stack.push(arg(value)), fuel,
    };
    let b = ModeMachine { vm, ..a };
    let h = heaps.last();
    let u = a.on(h).b;
    let v = b.on(h).b;
    let op = Operation::Intrinsic(Ok(()));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(vm.stack =~= seq![arg(0), arg(value)]);
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(u.applied(k, REPLAY_MODE, bytes, v, op));
    assert(u.control(k, len, v, op, Some(done)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);
    let turns = w.push(b);
    let answers = o.push(moved());
    assert(turns.take(6) =~= w && answers.take(5) =~= o);
    assert(turned(fs, bytes, turns, answers, 5));
    (b.launch_point(heaps), turns, answers)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_second_eq_round(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    b: ModeMachine, status: crate::procedure::NumericStatus,
) -> (out: (RowPoint, ModeAnswer))
    requires a.id < fs.len(), 11 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[10].kind == Kind::Op(10),
        fs[a.id as int].code@[10].depth == 2,
        a.vm.frame.pc == 10 && a.vm.frame.base == 0 && a.vm.stack.len() == 2,
        b == (ModeMachine { vm: b.vm, segment: b.segment, ..a }),
        b.vm.frame == (crate::control::ReplayFrame { pc: 11, ..a.vm.frame }),
        a.heap.kind() == 0 && a.segment.shaped() && b.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        status.0.is_ok(), crate::procedure::numeric_instruction(10, &a.segment, &b.segment, 0,
            a.vm.stack, b.vm.stack, a.vm.fuel, b.vm.fuel, status),
    ensures out.0.active == (RowFrame { id: b.id, vm: b.vm, slots: b.slots }), out.0.heaps == heaps,
        ordinary_after_second_mode(fs, bytes, seq![a, b], seq![out.1], 0, 1),
{
    let h = heaps.last();
    let k = Kind::Op(10);
    let len = fs[a.id as int].code@.len() as usize;
    let u = a.on(h).b;
    let v = b.on(h).b;
    let op = Operation::Numeric(status);
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(crate::procedure::recorded_dispatch(b.vm.stack, a.vm.frame, len, b.vm.fuel, k,
        b.vm.stack, b.vm.frame, b.vm.fuel, &b.segment, &b.segment, done));
    assert(u.applied(k, REPLAY_MODE, bytes, v, op));
    assert(u.control(k, len, v, op, Some(done)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);
    (b.launch_point(heaps), moved())
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_second_if_round(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine, heaps: Seq<ReplayHeap>,
    status: DispatchStatus,
) -> (out: (RowPoint, ModeAnswer))
    requires a.id < fs.len(), 18 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[11].kind == Kind::If(18),
        fs[a.id as int].code@[11].depth == 1,
        a.vm.frame.pc == 11 && a.vm.frame.base == 0 && a.vm.stack.len() == 1,
        a.vm.stack[0].value == 0,
        b.vm.frame == (crate::control::ReplayFrame { pc: 18, ..a.vm.frame }),
        b.vm.stack.len() == 0 && b == (ModeMachine { vm: b.vm, segment: b.segment, ..a }),
        a.segment.shaped() && b.segment.shaped(),
        valid_program(fs, PRIMITIVES@),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        status.0 == Ok(ReplayProgress::Moved),
        crate::procedure::recorded_dispatch(a.vm.stack, a.vm.frame,
            fs[a.id as int].code@.len() as usize, a.vm.fuel, Kind::If(18),
            b.vm.stack, b.vm.frame, b.vm.fuel, &a.segment, &b.segment, status),
    ensures out.0.active == (RowFrame { id: b.id, vm: b.vm, slots: b.slots }), out.0.heaps == heaps,
        ordinary_after_second_mode(fs, bytes, seq![a, b], seq![out.1], 0, 1),
{
    let h = heaps.last();
    let k = Kind::If(18);
    crate::procedure::value_limit();
    assert(answer(status, b.vm) == Answer::Moved);
    assert(controlled(k, fs[a.id as int].code@.len() as usize, a.on(h).b, b.on(h).b, status));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_control_edge(fs, bytes, a, b, heaps);
    (b.launch_point(heaps), moved())
}

pub(crate) proof fn ordinary_second_guard_append(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    b: ModeMachine, c: ModeMachine, rb: ModeAnswer, rc: ModeAnswer,
)
    requires w.len() == 7, o.len() == 6,
        ordinary_after_second_mode(fs, bytes, w, o, 5, 6),
        ordinary_after_second_mode(fs, bytes, seq![w[6], b], seq![rb], 0, 1),
        ordinary_after_second_mode(fs, bytes, seq![b, c], seq![rc], 0, 1),
    ensures ordinary_after_second_mode(fs, bytes, w.push(b).push(c), o.push(rb).push(rc), 5, 8),
{
    let turns = w.push(b).push(c);
    let answers = o.push(rb).push(rc);
    assert forall |i: int| 5 <= i < 8 implies #[trigger] turned(fs, bytes, turns, answers, i)
        && answers[i] == moved() by {
        if i == 5 {
            assert(turned(fs, bytes, w, o, i));
        } else if i == 6 {
            assert(turned(fs, bytes, seq![w[6], b], seq![rb], 0));
        } else {
            assert(turned(fs, bytes, seq![b, c], seq![rc], 0));
        }
    }
}

#[verifier::spinoff_prover]
proof fn launch_control_edge(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    heaps: Seq<ReplayHeap>)
    requires a.id < fs.len(), a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        a.segment.shaped(), heaps.len() > 0, heaps.last().valid(),
        valid_program(fs, PRIMITIVES@), mode_turn(fs, bytes, a, b, moved()),
        matches!(a.launch_point(heaps).active.kind(fs),
            Kind::Call(_) | Kind::Finish | Kind::If(_) | Kind::Loop | Kind::Break(_)
            | Kind::Else(_) | Kind::End(None)
            | Kind::End(Some(0)) | Kind::End(Some(2)) | Kind::End(Some(35)) | Kind::End(Some(4))),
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
    matches!(k, Kind::Op(12 | 13 | 14 | 16 | 19)) || match k {
        Kind::Text { start, end } => start <= end <= bytes.len(),
        _ => false,
    }
}

pub(super) open spec fn projected_buffer_growth(k: Kind, stack: Seq<ReplayWord>) -> nat {
    match k {
        Kind::Text { start, end } => (end - start) as nat,
        Kind::Op(16) => 1,
        Kind::Op(19) => stack.last().value as nat,
        _ => 0,
    }
}

proof fn launch_gain(k: Kind, bytes: Seq<u8>, words: Seq<alloc::vec::Vec<u64>>, args: Seq<ReplayWord>)
    requires projected_buffer_kind(k, bytes),
    ensures (HeapOp { kind: k, args }).gain(bytes, words) <= projected_buffer_growth(k, args),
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
            &&& heaps.last().used() + projected_buffer_growth(k, a.vm.stack) <= quota()
        }),
    ensures ({
        let p = a.launch_point(heaps);
        let q = b.launch_point(heaps.push(next));
        &&& next.valid() && b.heap.valid() && b.heap.kind() == 0
        &&& next.words() == b.heap.words() && crate::mode_heap::covered(&next, &b.heap)
        &&& next.used() <= heaps.last().used() + projected_buffer_growth(p.active.kind(fs), p.active.vm.stack)
        &&& p.active.kind(fs) == Kind::Op(12) ==> next.used() == heaps.last().used()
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
    crate::procedure::buffer_arity(k);
    if k == Kind::Op(19) {
        assert(cost.0 == 3 && args.len() == 3);
        assert(args.last() == a.vm.stack.last());
    }
    crate::audit_rules::buffer_rows();
    assert(op.ready(a.heap.size()));
    let (z, r) = mirror_step(op, bytes, &a.heap, &b.heap, &h, result);
    crate::mode_heap::mode_step_valid(k, bytes, &a.heap, &b.heap, args, result);
    let q = b.launch_point(heaps.push(z));
    assert(r.is_ok() && result == crate::mode_heap::wrap(r));
    if k == Kind::Op(12) {
        let made = choose |made: Result<usize, crate::buffer_rules::HeapFault>|
            #[trigger] h.allocate_effect(&z, Seq::empty(), made) && crate::procedure::issued(made) == r;
        assert(made.is_ok());
        assert(h.allocate_effect(&z, Seq::empty(), made));
        assert(z.used() == h.used());
    }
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

// Recover the literal from the audited compiler source, not the input
// stored in the receiver's first buffer.
pub(crate) proof fn ordinary_names_code(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
)
    requires main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
    ensures ({
        let code = fs[main as int].code@;
        &&& main < fs.len() && names < main && code.len() == 24
        &&& fs[names as int].args == 0 && fs[names as int].slots == 1
        &&& code[8].kind == Kind::Op(27)
        &&& code[9].kind == Kind::Local(Local::Push(2)) && code[9].depth == 1
        &&& code[10].kind == Kind::Op(10) && code[11].kind == Kind::If(18)
        &&& code[18].kind == Kind::Local(Local::Push(1)) && code[18].depth == 0
        &&& code[19].depth == 1 && code[20].kind == Kind::Call(names) && code[20].depth == 2
        &&& if let Kind::Text { start, end } = code[19].kind {
            start + 7 == end && end <= bytes.len()
                && bytes.subrange(start as int, end as int) == main_prefix()
        } else { false }
    }),
{
    reveal(main_render_code);
    let code = fs[main as int].code@;
    crate::audit_rules::mode_row();
    crate::audit_rules::numeric_row(10);
    assert(code[8].kind == Kind::Op(27));
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 3, false, 1, 0);
    assert(code[8].depth == 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 8, false, 0, 1);
    assert(code[9].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 9, false, 0, 1);
    assert(code[10].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 10, false, 2, 1);
    assert(code[11].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 11, false, 1, 0);
    assert(code[18].depth == 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 18, false, 0, 1);
    assert(code[19].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 19, false, 0, 1);
    assert(code[20].depth == 2);
    assert(column_text(code[19].kind, bytes, PROGRAM_PREFIX@));
    reveal(main_prefix);
    assert(PROGRAM_PREFIX@.len() == 7);
    match code[19].kind {
        Kind::Text { start, end } => {
            assert(start <= end <= bytes.len());
            assert(bytes.subrange(start as int, end as int) == main_prefix());
        },
        _ => assert(false),
    }
}

// Resume the caller that took the false PC11 branch, using the value
// and remaining fuel of its actual push.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_names_push(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    value: u64, fuel: usize,
) -> (out: (ModeMachine, RowPoint, ModeAnswer))
    requires a.id < fs.len(), 20 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[18].kind == Kind::Local(Local::Push(1)),
        fs[a.id as int].code@[18].depth == 0,
        a.vm.frame.pc == 18 && a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.heap.kind() == 0 && a.segment.shaped(), a.callers.len() == 0,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        value == 1 && fuel + 1 == a.vm.fuel,
    ensures ({
        let (b, q, r) = out;
        &&& b == (ModeMachine { vm: q.active.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 19, ..a.vm.frame })
        &&& b.vm.stack == seq![ReplayWord { value, origin: None }] && b.vm.fuel == fuel
        &&& q == (RowPoint { active: RowFrame { id: b.id, vm: b.vm, slots: b.slots },
            callers: Seq::empty(), heaps, files: a.files })
        &&& ordinary_after_second_mode(fs, bytes, seq![a, b], seq![r], 0, 1)
    }),
{
    let l = Local::Push(value);
    let k = Kind::Local(l);
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 19, ..a.vm.frame },
        stack: a.vm.stack.push(arg(value)), fuel,
    };
    let b = ModeMachine { vm, ..a };
    let h = heaps.last();
    let op = Operation::Intrinsic(Ok(()));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(vm.stack =~= seq![arg(value)]);
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.applied(k, REPLAY_MODE, bytes, b.on(h).b, op));
    assert(a.on(h).b.control(k, len, b.on(h).b, op, Some(done)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);
    let q = b.launch_point(heaps);
    assert(q.callers =~= Seq::<RowFrame>::empty());
    (b, q, moved())
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_names_text(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    start: usize, end: usize, heap: ModeHeap, value: u64, fuel: usize,
) -> (out: (ModeMachine, RowPoint, ModeAnswer))
    requires a.id < fs.len(), 20 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[19].kind == (Kind::Text { start, end }),
        fs[a.id as int].code@[19].depth == 1,
        start + 7 == end && end <= bytes.len(),
        bytes.subrange(start as int, end as int) == main_prefix(),
        a.vm.frame.pc == 19 && a.vm.frame.base == 0 && a.vm.stack.len() == 1,
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 6,
        a.segment.shaped(), a.callers.len() == 0,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() + 7 <= 32_000_000,
        value == 6 && fuel + 1 == a.vm.fuel,
        a.heap.text_effect(&heap, bytes.subrange(start as int, end as int), Ok(6)),
    ensures ({
        let (b, q, r) = out;
        &&& b == (ModeMachine { vm: q.active.vm, heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(ReplayWord { value, origin: None }) && b.vm.fuel == fuel
        &&& q.active == (RowFrame { id: b.id, vm: b.vm, slots: b.slots })
        &&& q.files == a.files && q.callers.len() == 0
        &&& q.callers == Seq::<RowFrame>::empty()
        &&& q.heaps == heaps.push(q.heaps.last()) && q.heaps.last().valid()
        &&& q.heaps.last().words() == heap.words() && crate::mode_heap::covered(&q.heaps.last(), &heap)
        &&& q.heaps.last().used() <= heaps.last().used() + 7
        &&& ordinary_after_second_mode(fs, bytes, seq![a, b], seq![r], 0, 1)
    }),
{
    let k = Kind::Text { start, end };
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 20, ..a.vm.frame },
        stack: a.vm.stack.push(arg(value)), fuel,
    };
    let b = ModeMachine { vm, heap, ..a };
    let result: crate::mode_heap::ModeResult = Ok(Some(arg(value)));
    let told = Ok(());
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let h = rebased(&a.heap);
    crate::procedure::buffer_arity(k);
    crate::procedure::value_limit();
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &heap, Seq::empty(), result));
    assert(a.vm.stack.take(a.vm.stack.len() as int) =~= a.vm.stack);
    assert(mode_completion(k, bytes, a, b, result, told));
    assert(mode_buffered(k, bytes, a, b, told));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.control(k, len, b.on(h).b, finished(told), Some(done)));
    assert(mode_host(fs, bytes, a, b, moved()));
    assert(mode_turn(fs, bytes, a, b, moved()));
    let next = launch_buffer_edge(fs, bytes, a, b, heaps);
    let q = b.launch_point(heaps.push(next));
    assert(q.callers =~= Seq::<RowFrame>::empty());
    (b, q, moved())
}

// op_names has one zeroed slot and no arguments. Its entry therefore
// preserves the receiver, including the caller's two stack words.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_names_call(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, names: usize,
) -> (out: (ModeMachine, RowPoint, ModeAnswer))
    requires a.id < fs.len(), 20 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[20].kind == Kind::Call(names),
        fs[a.id as int].code@[20].depth == 2,
        names < a.id && fs[names as int].args == 0 && fs[names as int].slots == 1,
        valid_program(fs, PRIMITIVES@), a.callers.len() == 0,
        a.vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 1 }),
        a.vm.stack.len() == 2, a.segment.shaped(), a.heap.kind() == 0,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures ({
        let (b, q, r) = out;
        &&& b.id == names && b.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 2, depth: 2 })
        &&& b.vm.stack == a.vm.stack && b.vm.fuel == a.vm.fuel
        &&& b.slots == seq![ReplayWord { value: 0, origin: None }]
        &&& b.heap == a.heap && b.segment == a.segment && b.files == a.files
        &&& b.callers.len() == 1 && b.callers[0].id == a.id && b.callers[0].vm == a.vm
        &&& b.callers[0].slots == a.slots
        &&& q.active == (RowFrame { id: b.id, vm: b.vm, slots: b.slots })
        &&& q.callers == seq![RowFrame { id: a.id, vm: a.vm, slots: a.slots }]
        &&& q.files == a.files && q.heaps == heaps
        &&& (RowPoint { active: RowFrame { id: a.id, vm: a.vm, slots: a.slots },
            callers: Seq::empty(), heaps, files: a.files }).call(fs, q)
        &&& ordinary_after_second_mode(fs, bytes, seq![a, b], seq![r], 0, 1)
    }),
{
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 0, base: 2, depth: 2 }, ..a.vm
    };
    let slots = seq![arg(0)];
    let caller = Waiting { id: a.id, vm: a.vm, slots: a.slots };
    let b = ModeMachine { id: names, vm, slots, callers: a.callers.push(caller), ..a };
    let h = heaps.last();
    assert(a.vm.stack.take(2) =~= a.vm.stack);
    assert(crate::procedure::entered(fs, a.id, names, a.vm, vm, slots));
    assert(entering(fs, a.id, names, a.on(h).b, b.on(h).b, Some(Ok(()))));
    ordinary_names_host(fs, bytes, a.on(h), b.on(h), names);
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_control_edge(fs, bytes, a, b, heaps);
    let q = b.launch_point(heaps);
    assert(a.launch_point(heaps).callers =~= Seq::<RowFrame>::empty());
    assert(q.callers =~= seq![RowFrame { id: a.id, vm: a.vm, slots: a.slots }]);
    (b, q, moved())
}

// The host tests the fetched depth before it can take a call. Keep this
// check separate from the heap and segment obligations on the caller.
proof fn ordinary_names_host(fs: Seq<Function>, bytes: Seq<u8>, m: Machine, n: Machine, names: usize)
    requires m.id < fs.len(), m.b.vm.frame.pc < fs[m.id as int].code@.len(),
        fs[m.id as int].code@[m.b.vm.frame.pc as int].kind == Kind::Call(names),
        m.b.vm.frame.base <= m.b.vm.stack.len(),
        m.b.vm.stack.len() - m.b.vm.frame.base == fs[m.id as int].code@[m.b.vm.frame.pc as int].depth,
        n.id == names && n.callers == m.callers.push(Waiting { id: m.id, vm: m.b.vm, slots: m.b.slots }),
        entering(fs, m.id, names, m.b, n.b, Some(Ok(()))),
    ensures host(fs, bytes, m, n, Answer::Moved),
{
    let a = m.b;
    let code = fs[m.id as int].code@;
    let f = a.vm.frame;
    assert(!(m.id >= fs.len() || f.pc >= code.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != code[f.pc as int].depth));
    if let Kind::Call(callee) = code[f.pc as int].kind {
        assert(callee == names);
        assert(entering(fs, m.id, callee, a, n.b, Some(Ok(()))));
    } else { assert(false); }
}

pub(crate) proof fn ordinary_names_append(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    a: (ModeMachine, ModeAnswer), b: (ModeMachine, ModeAnswer), c: (ModeMachine, ModeAnswer),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires w.len() == 9 && o.len() == 8,
        ordinary_after_second_mode(fs, bytes, w, o, 5, 8),
        ordinary_after_second_mode(fs, bytes, seq![w[8], a.0], seq![a.1], 0, 1),
        ordinary_after_second_mode(fs, bytes, seq![a.0, b.0], seq![b.1], 0, 1),
        ordinary_after_second_mode(fs, bytes, seq![b.0, c.0], seq![c.1], 0, 1),
    ensures out.0.len() == 12 && out.1.len() == 11,
        out.0.take(9) == w && out.1.take(8) == o,
        out.0[9] == a.0 && out.0[10] == b.0 && out.0[11] == c.0,
        out.1[8] == a.1 && out.1[9] == b.1 && out.1[10] == c.1,
        out.1[8].told is Moved && out.1[9].told is Moved && out.1[10].told is Moved,
        out.1[8].fault is None && out.1[9].fault is None && out.1[10].fault is None,
        ordinary_after_second_mode(fs, bytes, out.0, out.1, 5, 11),
{
    let turns = w.push(a.0).push(b.0).push(c.0);
    let answers = o.push(a.1).push(b.1).push(c.1);
    assert(turned(fs, bytes, seq![w[8], a.0], seq![a.1], 0));
    assert(turned(fs, bytes, seq![a.0, b.0], seq![b.1], 0));
    assert(turned(fs, bytes, seq![b.0, c.0], seq![c.1], 0));
    assert(a.1 == moved() && b.1 == moved() && c.1 == moved());
    assert(turns.take(9) =~= w && answers.take(8) =~= o);
    assert forall |i: int| 5 <= i < 11 implies #[trigger] turned(fs, bytes, turns, answers, i)
        && answers[i] == moved() by {
        if i < 8 { assert(turned(fs, bytes, w, o, i)); }
    }
    (turns, answers)
}

pub(crate) proof fn ordinary_table_code(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
)
    requires main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
    ensures ({
        let code = fs[names as int].code@;
        &&& names < fs.len() && code.len() == 103
        &&& code[0].kind == Kind::Op(12) && code[0].depth == 0
        &&& code[1].kind == Kind::Local(Local::Set(0)) && code[1].depth == 1
        &&& code[2].kind == Kind::Local(Local::Get(0)) && code[2].depth == 0
    }),
{
    reveal(main_render_code);
    let code = fs[names as int].code@;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, names as int));
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, names as int, 0, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, names as int, 1, false, 1, 0);
    assert(main_name(code, bytes, 0));
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_table_open(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    heap: ModeHeap, handle: u64, fuel: usize,
) -> (out: (ModeMachine, RowPoint, ModeAnswer))
    requires a.id < fs.len(), 2 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[0].kind == Kind::Op(12), fs[a.id as int].code@[0].depth == 0,
        a.vm.frame.pc == 0 && a.vm.frame.base == 2 && a.vm.stack.len() == 2,
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 7 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() <= quota(),
        handle == 7 && fuel + 2 == a.vm.fuel,
        a.heap.text_effect(&heap, Seq::empty(), Ok(7)),
    ensures ({
        let (b, q, r) = out;
        &&& b == (ModeMachine { vm: q.active.vm, heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 1, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(ReplayWord { value: handle, origin: None })
        &&& b.vm.fuel == fuel
        &&& q.active == (RowFrame { id: b.id, vm: b.vm, slots: b.slots })
        &&& q.heaps == heaps.push(q.heaps.last()) && q.heaps.last().valid()
        &&& q.heaps.last().words() == heap.words() && crate::mode_heap::covered(&q.heaps.last(), &heap)
        &&& q.heaps.last().used() == heaps.last().used()
        &&& ordinary_after_second_mode(fs, bytes, seq![a, b], seq![r], 0, 1)
    }),
{
    let k = Kind::Op(12);
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 1, ..a.vm.frame },
        stack: a.vm.stack.push(arg(handle)), fuel,
    };
    let b = ModeMachine { vm, heap, ..a };
    let result: crate::mode_heap::ModeResult = Ok(Some(arg(handle)));
    let told = Ok(());
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let h = rebased(&a.heap);
    crate::audit_rules::buffer_rows();
    crate::procedure::buffer_arity(k);
    crate::procedure::value_limit();
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &heap, Seq::empty(), result));
    assert(a.vm.stack.take(a.vm.stack.len() as int) =~= a.vm.stack);
    assert(mode_completion(k, bytes, a, b, result, told));
    assert(mode_buffered(k, bytes, a, b, told));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.control(k, len, b.on(h).b, finished(told), Some(done)));
    assert(mode_host(fs, bytes, a, b, moved()));
    assert(mode_turn(fs, bytes, a, b, moved()));
    let next = launch_buffer_edge(fs, bytes, a, b, heaps);
    (b, b.launch_point(heaps.push(next)), moved())
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_table_set(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    handle: u64, fuel: usize,
) -> (out: (ModeMachine, RowPoint, ModeAnswer))
    requires a.id < fs.len(), 2 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[1].kind == Kind::Local(Local::Set(0)),
        fs[a.id as int].code@[1].depth == 1,
        a.vm.frame.pc == 1 && a.vm.frame.base == 2 && a.vm.stack.len() == 3,
        a.slots.len() == 1 && a.vm.stack.last() == (ReplayWord { value: handle, origin: None }),
        a.heap.kind() == 0 && a.segment.shaped(), fuel + 1 == a.vm.fuel,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures ({
        let (b, q, r) = out;
        &&& b == (ModeMachine { vm: q.active.vm, slots: q.active.slots, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 2, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.drop_last() && b.vm.fuel == fuel
        &&& b.slots == seq![ReplayWord { value: handle, origin: None }]
        &&& q.active == (RowFrame { id: b.id, vm: b.vm, slots: b.slots })
        &&& q.heaps == heaps && q.files == a.files
        &&& ordinary_after_second_mode(fs, bytes, seq![a, b], seq![r], 0, 1)
    }),
{
    let l = Local::Set(0);
    let k = Kind::Local(l);
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 2, ..a.vm.frame },
        stack: a.vm.stack.drop_last(), fuel,
    };
    let b = ModeMachine { vm, slots: a.slots.update(0, a.vm.stack.last()), ..a };
    let h = heaps.last();
    let op = Operation::Intrinsic(Ok(()));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(b.slots =~= seq![arg(handle)]);
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.applied(k, REPLAY_MODE, bytes, b.on(h).b, op));
    assert(a.on(h).b.control(k, len, b.on(h).b, op, Some(done)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);
    (b, b.launch_point(heaps), moved())
}

pub(crate) proof fn ordinary_table_append(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    a: (ModeMachine, ModeAnswer), b: (ModeMachine, ModeAnswer),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires w.len() == 12 && o.len() == 11,
        ordinary_after_second_mode(fs, bytes, w, o, 5, 11),
        ordinary_after_second_mode(fs, bytes, seq![w[11], a.0], seq![a.1], 0, 1),
        ordinary_after_second_mode(fs, bytes, seq![a.0, b.0], seq![b.1], 0, 1),
    ensures out.0.len() == 14 && out.1.len() == 13,
        out.0.take(12) == w && out.1.take(11) == o,
        out.0[12] == a.0 && out.0[13] == b.0,
        out.1[11] == a.1 && out.1[12] == b.1,
        out.1[11].told is Moved && out.1[12].told is Moved,
        out.1[11].fault is None && out.1[12].fault is None,
        ordinary_after_second_mode(fs, bytes, out.0, out.1, 5, 13),
{
    let turns = w.push(a.0).push(b.0);
    let answers = o.push(a.1).push(b.1);
    assert(turned(fs, bytes, seq![w[11], a.0], seq![a.1], 0));
    assert(turned(fs, bytes, seq![a.0, b.0], seq![b.1], 0));
    assert(a.1 == moved() && b.1 == moved());
    assert(turns.take(12) =~= w && answers.take(11) =~= o);
    assert forall |i: int| 5 <= i < 13 implies #[trigger] turned(fs, bytes, turns, answers, i)
        && answers[i] == moved() by {
        if i < 11 { assert(turned(fs, bytes, w, o, i)); }
    }
    (turns, answers)
}

pub(crate) proof fn ordinary_name_cell_at(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize, i: int,
)
    requires main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@), 0 <= i < 33,
    ensures ({
        let code = fs[names as int].code@;
        let p = 2 + 3 * i;
        &&& names < fs.len() && code.len() == 103
        &&& code[p].kind == Kind::Local(Local::Get(0)) && code[p].depth == 0
        &&& code[p+1].depth == 1 && code[p+2].kind == Kind::Op(16) && code[p+2].depth == 2
        &&& code[p+3].depth == 0
        &&& if let Kind::Text { start, end } = code[p+1].kind {
            start <= end <= bytes.len() && end - start <= 9
                && bytes.subrange(start as int, end as int)
                    == crate::business_input::NAMES@[i].spec_bytes()
        } else { false }
    }),
    decreases i,
{
    reveal(main_render_code);
    let code = fs[names as int].code@;
    let p = (2 + 3 * i) as usize;
    if i == 0 {
        ordinary_table_code(fs, bytes, main, names, render);
    } else {
        ordinary_name_cell_at(fs, bytes, main, names, render, i-1);
    }
    assert(code[p as int].depth == 0);
    assert(main_name(code, bytes, i));
    crate::business_input::mnemonic_at(i);
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, names as int, p, false, 0, 1);
    assert(code[p as int + 1].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, names as int, (p+1) as usize, false, 0, 1);
    assert(code[p as int + 2].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, names as int, (p+2) as usize, false, 2, 0);
}

// The first name is selected by the compiler's own literal interval.
pub(crate) proof fn ordinary_name_cell_code(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
)
    requires main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
    ensures ({
        let code = fs[names as int].code@;
        &&& names < fs.len() && code.len() == 103
        &&& code[2].kind == Kind::Local(Local::Get(0)) && code[2].depth == 0
        &&& code[3].depth == 1 && code[4].kind == Kind::Op(16) && code[4].depth == 2
        &&& code[5].depth == 0
        &&& if let Kind::Text { start, end } = code[3].kind {
            start <= end <= bytes.len() && end - start <= 9
                && bytes.subrange(start as int, end as int)
                    == crate::business_input::NAMES@[0].spec_bytes()
        } else { false }
    }),
{
    ordinary_name_cell_at(fs, bytes, main, names, render, 0);
}
#[verifier::spinoff_prover]
proof fn ordinary_name_cell_get(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, fuel: usize,
) -> (out: (ModeMachine, ModeAnswer))
    requires a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Local(Local::Get(0)),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 0,
        a.vm.frame.base == 2 && a.vm.stack.len() == 2,
        a.slots.len() == 1 && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        fuel + 1 == a.vm.fuel,
    ensures ({
        let (b, r) = out;
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(a.slots[0]) && b.vm.fuel == fuel
        &&& mode_turn(fs, bytes, a, b, r) && r == moved()
        &&& a.launch_point(heaps).vm_step(fs, bytes, b.launch_point(heaps))
    }),
{
    let l = Local::Get(0);
    let k = Kind::Local(l);
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame },
        stack: a.vm.stack.push(a.slots[0]), fuel,
    };
    let b = ModeMachine { vm, ..a };
    let h = heaps.last();
    let op = Operation::Intrinsic(Ok(()));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.applied(k, REPLAY_MODE, bytes, b.on(h).b, op));
    assert(a.on(h).b.control(k, len, b.on(h).b, op, Some(done)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);
    (b, moved())
}

// The two physical writes already supply their heaps. This step projects
// the checked completion to the replay heap without executing either write.
#[verifier::spinoff_prover]
proof fn ordinary_buffer_finish(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    heaps: Seq<ReplayHeap>, result: crate::mode_heap::ModeResult,
) -> (out: (Seq<ReplayHeap>, ModeAnswer))
    requires a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap),
        b == (ModeMachine { vm: b.vm, heap: b.heap, ..a }),
        b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame }),
        b.vm.frame.base <= b.vm.stack.len() <= b.vm.frame.base + VALUE_LIMIT && b.vm.fuel <= a.vm.fuel,
        a.heap.size() <= usize::MAX,
        ({
            let ins = fs[a.id as int].code@[a.vm.frame.pc as int];
            let k = ins.kind;
            &&& a.vm.stack.len() == a.vm.frame.base + ins.depth
            &&& projected_buffer_kind(k, bytes)
            &&& heaps.last().used() + projected_buffer_growth(k, a.vm.stack) <= quota()
            &&& crate::procedure::can_invoke(k, PRIMITIVES@, a.heap.size() as usize,
                a.vm.frame.base, a.vm.stack, a.vm.fuel)
            &&& mode_completion(k, bytes, a, b, result, Ok(()))
        }),
    ensures ({
        let (next, r) = out;
        let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
        &&& next == heaps.push(next.last()) && next.last().valid()
        &&& next.last().words() == b.heap.words() && crate::mode_heap::covered(&next.last(), &b.heap)
        &&& next.last().used() <= heaps.last().used() + projected_buffer_growth(k, a.vm.stack)
        &&& r == moved() && mode_turn(fs, bytes, a, b, r)
        &&& a.launch_point(heaps).vm_step(fs, bytes, b.launch_point(next))
    }),
{
    let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
    let len = fs[a.id as int].code@.len() as usize;
    let h = rebased(&a.heap);
    let told = Ok(());
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(mode_buffered(k, bytes, a, b, told));
    assert(b.vm.frame.base == a.vm.frame.base && a.vm.frame.base <= b.vm.stack.len());
    assert(crate::procedure::recorded_dispatch(b.vm.stack, a.vm.frame, len, b.vm.fuel, k,
        b.vm.stack, b.vm.frame, b.vm.fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.control(k, len, b.on(h).b, finished(told), Some(done)));
    let frame = a.vm.frame;
    assert(frame.base <= a.vm.stack.len());
    assert(a.vm.stack.len() - frame.base == fs[a.id as int].code@[frame.pc as int].depth);
    assert(buffer_kind(k));
    assert(b.id == a.id && b.callers == a.callers);
    assert(answer(done, b.vm) == Answer::Moved);
    assert(exists |t: Result<(), crate::procedure::DataFault<crate::mode_heap::ModeFault>>,
        d: Option<DispatchStatus>| {
        &&& #[trigger] mode_buffered(k, bytes, a, b, t)
        &&& #[trigger] a.on(h).b.control(k, len, b.on(h).b, finished(t), d)
        &&& d.is_some() && answer(d.unwrap(), b.vm) == Answer::Moved
    });
    assert(mode_host(fs, bytes, a, b, moved()));
    assert(mode_turn(fs, bytes, a, b, moved()));
    let next = launch_buffer_edge(fs, bytes, a, b, heaps);
    (heaps.push(next), moved())
}

// The generated nonempty field visit reads and saves one byte before testing it.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_read_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85 && crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c[9].kind == Kind::Local(Local::Get(0)) && c[9].depth == 0
        &&& c[10].kind == Kind::Local(Local::Get(1)) && c[10].depth == 1
        &&& c[11].kind == Kind::Op(14) && c[11].depth == 2
        &&& c[12].kind == Kind::Local(Local::Set(5)) && c[12].depth == 1
        &&& c[13].kind == Kind::Local(Local::Get(5)) && c[13].depth == 0
        &&& c[14].kind == Kind::Local(Local::Push(35)) && c[14].depth == 1
        &&& c[15].kind == Kind::Op(10) && c[15].depth == 2
        &&& c[16].kind == Kind::Local(Local::Get(3)) && c[16].depth == 1
    }),
{
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::numeric_row(10);
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 6, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 9, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 10, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 11, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 12, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 13, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 14, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 15, false, 2, 1);
}

pub(crate) open spec fn ordinary_field_byte_code_at(c: Seq<crate::procedure::Instruction>, pc: int) -> bool {
    &&& 0 <= pc && pc+4 < c.len()
    &&& c[pc].kind == Kind::Local(Local::Get(0)) && c[pc+1].kind == Kind::Local(Local::Get(1))
    &&& c[pc+2].kind == Kind::Op(14) && c[pc+3].kind == Kind::Local(Local::Set(5))
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_byte_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85 && crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& ordinary_field_byte_code_at(c, 42) && c[42].depth == 0
        &&& c[43].depth == 1 && c[44].depth == 2 && c[45].depth == 1
    }),
{
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 39, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 42, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 43, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 44, false, 2, 1);
}

// The existing field source check fixes the nonempty outer comment test.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_comment_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85 && crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c[17].kind == Kind::Op(7) && c[17].depth == 2
        &&& c[18].kind == Kind::If(21) && c[18].depth == 1
        &&& c[19].kind == Kind::Break(83) && c[19].depth == 0
    }),
{
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::numeric_row(7);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 17, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 18, true, 1, 0);
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_recorded_numeric(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, n: usize,
    steps: (Seq<u64>, u64), next: ReplaySegment, recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (b: ModeMachine)
    requires n == 0 || n == 7 || n == 10 || n == 11,
        a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Op(n),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 2,
        a.vm.frame.base == 0 && a.vm.stack.len() == 2 && steps.1 + 4 == a.vm.fuel,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ({
            let e = crate::procedure::operands(n, a.vm.stack);
            &&& expansion::transition(&a.segment, &next, e, Ok((recorded.0, Some(recorded.1))))
            &&& steps.0.len() == 1
            &&& crate::audit_rules::word_result(n, a.vm.stack[0].value, a.vm.stack[1].value, steps.0[0])
        }),
    ensures ({
        &&& b == (ModeMachine { vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+1) as usize, ..a.vm.frame })
        &&& b.vm.stack == seq![recorded.1.0] && b.vm.fuel == steps.1 && values(b.vm.stack) == steps.0
        &&& b.segment.shaped() && mode_turn(fs, bytes, a, b, moved())
    }),
{
    assert(steps.0.take(0) =~= values(a.vm.stack.take(0)));
    let b = ordinary_parse_recorded_binary(fs, bytes, a, heaps, n, steps, next, recorded);

    assert(a.vm.stack.take(0) =~= Seq::<ReplayWord>::empty());

    b

}

pub(crate) open spec fn ordinary_field_space_id(fs: Seq<Function>, id: usize) -> usize {
    match fs[id as int].code@[22].kind { Kind::Call(child) => child, _ => id }
}

// Take the caller and callee from the original fields source check.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_space_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        let space = ordinary_field_space_id(fs, fields);
        let body = fs[space as int].code@;
        let slots = seq![0usize, 1, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1];
        &&& space < fields < fs.len() && c.len() == 85 && space_code(fs, space)
        &&& crate::procedure::valid_function(fs, PRIMITIVES@, space as int)
        &&& c[21].kind == Kind::Local(Local::Get(5)) && c[21].depth == 0
        &&& c[22].kind == Kind::Call(space) && c[22].depth == 1
        &&& c[23].kind == Kind::Local(Local::Get(5)) && c[23].depth == 1
        &&& forall |i: int| 0 <= i < 16 ==> (#[trigger] body[i]).depth == slots[i]
    }),
{
    reveal(field_sites);
    reveal(scan_steps);
    let f = fields as int;
    let c = fs[f].code@;
    assert(c[22].kind is Call);
    let id = ordinary_field_space_id(fs, fields) as int;
    let body = fs[id].code@;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, id));
    assert(body[0].depth == 0);
    crate::audit_rules::numeric_row(7);
    crate::audit_rules::numeric_row(8);
    crate::audit_rules::numeric_row(10);
    crate::procedure::next_depth(fs, PRIMITIVES@, f, 18, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, f, 21, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, f, 22, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 0, false, 0, 1);
    assert(body[1].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 1, false, 0, 1);
    assert(body[2].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 2, false, 2, 1);
    assert(body[3].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 3, false, 0, 1);
    assert(body[4].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 4, false, 0, 1);
    assert(body[5].depth == 3);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 5, false, 2, 1);
    assert(body[6].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 6, false, 2, 1);
    assert(body[7].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 7, false, 0, 1);
    assert(body[8].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 8, false, 0, 1);
    assert(body[9].depth == 3);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 9, false, 2, 1);
    assert(body[10].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 10, false, 2, 1);
    assert(body[11].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 11, false, 0, 1);
    assert(body[12].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 12, false, 0, 1);
    assert(body[13].depth == 3);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 13, false, 2, 1);
    assert(body[14].depth == 2);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 14, false, 2, 1);
    assert(body[15].depth == 1);
    let body = fs[id].code@;
    let slots = seq![0usize, 1, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1];
    assert forall |i: int| 0 <= i < 16 implies (#[trigger] body[i]).depth == slots[i] by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7
            || i == 8 || i == 9 || i == 10 || i == 11 || i == 12 || i == 13 || i == 14 || i == 15);
    }
}

pub(crate) type OrdinarySpaceReceipt = (Option<crate::scalar_closure::Seal>, expansion::Written, ReplaySegment);

pub(crate) open spec fn ordinary_field_space_start(pc: usize) -> bool {
    pc == 21 || pc == 46
}

// The two Get/Call sites enter the same verified f4 body.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_space_site_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize, pc: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        ordinary_field_space_start(pc),
    ensures ({
        let c = fs[fields as int].code@;
        let space = ordinary_field_space_id(fs, fields);
        let i = pc as int;
        &&& space < fields < fs.len() && c.len() == 85 && space_code(fs, space)
        &&& fs[space as int].code@[15].depth == 1
        &&& c[i].kind == Kind::Local(Local::Get(5)) && c[i].depth == 0
        &&& c[i+1].kind == Kind::Call(space) && c[i+1].depth == 1
        &&& c[i+2].depth == 1
    }),
{
    ordinary_field_space_code(fs, parse, line, fields, row);
    let space = ordinary_field_space_id(fs, fields);
    assert(fs[space as int].code@[15].depth == 1);
    if pc == 46 {
        ordinary_field_inner_byte_code(fs, parse, line, fields, row);
        reveal(field_sites);
        reveal(scan_steps);
        let f = fields as int;
        assert(scan_steps(fs, fields));
        crate::procedure::next_depth(fs, PRIMITIVES@, f, 45, false, 1, 0);
        crate::procedure::next_depth(fs, PRIMITIVES@, f, 46, false, 0, 1);
        crate::procedure::next_depth(fs, PRIMITIVES@, f, 47, false, 1, 1);
    }
}

pub(crate) open spec fn ordinary_space_numeric(
    before: ReplaySegment, op: usize, x: ReplayWord, y: ReplayWord, receipt: OrdinarySpaceReceipt,
) -> bool {
    &&& receipt.2.shaped()
    &&& expansion::transition(&before, &receipt.2, expansion::Expansion::Numeric(op, x, y),
        Ok((receipt.0, Some(receipt.1))))
    &&& expansion::sourced(&receipt.2, receipt.1.0)
}

pub(crate) open spec fn ordinary_space_round_start(pc: usize, literal: u64, fold: bool) -> bool {
    (pc == 0 && literal == 32 && !fold) || (pc == 3 && literal == 9 && fold)
        || (pc == 7 && literal == 10 && fold) || (pc == 11 && literal == 13 && fold)
}

pub(crate) closed spec fn ordinary_space_entered(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, call: ModeMachine, child: ModeMachine,
) -> bool {
    mode_turn(fs, bytes, a, call, moved()) && mode_turn(fs, bytes, call, child, moved())
}

pub(crate) closed spec fn ordinary_space_piece(
    fs: Seq<Function>, bytes: Seq<u8>, visit: Seq<ModeMachine>, start: ModeMachine, n: int,
) -> bool {
    &&& visit.len() == n+1 && visit[0] == start
    &&& forall |i: int| 0 <= i < n ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
    &&& forall |i: int| 0 <= i <= n ==> ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..start })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (start.vm.frame.pc+i) as usize, ..start.vm.frame })
    })
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_space_enter_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, byte: ReplayWord, popped: u64, loaded: u64, entered: u64,
) -> (out: (ModeMachine, ModeMachine))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        a.id == fields && ordinary_field_space_start(a.vm.frame.pc) && a.vm.frame.base == 0 && a.vm.frame.depth == 4,
        a.vm.stack.len() == 0 && a.slots.len() == 7 && a.slots[5] == byte && byte.value == popped,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        loaded + 1 == a.vm.fuel && entered + 1 == loaded,
    ensures ({
        let (call, child) = out;
        &&& call == (ModeMachine { vm: call.vm, ..a })
        &&& call.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+1) as usize, ..a.vm.frame })
        &&& call.vm.stack == seq![byte] && call.vm.fuel == loaded
        &&& child.id == ordinary_field_space_id(fs, fields)
        &&& child.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 5 })
        &&& child.vm.stack.len() == 0 && child.vm.fuel == entered && child.slots == seq![byte]
        &&& child.callers == a.callers.push(Waiting { id: fields, vm: call.vm, slots: call.slots })
        &&& child.heap == a.heap && child.files == a.files && child.segment == a.segment
        &&& ordinary_space_entered(fs, bytes, a, call, child)
    }),
{
    ordinary_field_space_site_code(fs, parse, line, fields, row, a.vm.frame.pc);
    let space = ordinary_field_space_id(fs, fields);
    let (call, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 5, loaded as usize);
    assert(values(call.vm.stack) =~= seq![popped]);
    let observed = crate::procedure_render::entry_slots(fs[space as int], seq![popped], 1);
    let (child, _) = ordinary_launch_tail_call(fs, bytes, call, heaps, space, entered as usize, observed);
    assert(child.slots =~= seq![byte]);
    reveal(ordinary_space_entered);
    (call, child)
}

pub(crate) open spec fn ordinary_space_measured(
    start: Seq<u64>, fuel: int, byte: u64, literal: u64, fold: bool, s: Seq<(Seq<u64>, u64)>,
) -> bool {
    let eq = (byte == literal) as u64;
    &&& s.len() == if fold { 4int } else { 3int }
    &&& s[0].0 == start.push(byte) && s[0].1 + 1 == fuel
    &&& s[1].0 == s[0].0.push(literal) && s[1].1 + 2 == fuel
    &&& s[2].0 == start.push(eq) && s[2].1 + 6 == fuel
    &&& fold ==> s[3].0 == seq![start.last() | eq] && s[3].1 + 10 == fuel
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_space_round_path(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    literal: u64, states: Seq<(Seq<u64>, u64)>,
    eq: OrdinarySpaceReceipt, or: Option<OrdinarySpaceReceipt>,
) -> (visit: Seq<ModeMachine>)
    requires ({
        let fold = or.is_some();
        let i = a.vm.frame.pc as int;
        let code = fs[a.id as int].code@;
        &&& space_code(fs, a.id) && ordinary_space_round_start(a.vm.frame.pc, literal, fold)
        &&& code[i].depth == if fold { 1int } else { 0int }
        &&& code[i+1].depth == code[i].depth+1 && code[i+2].depth == code[i].depth+2
        &&& fold ==> code[i+3].depth == 2
        &&& a.vm.frame.base == 0 && a.vm.stack.len() == code[i].depth && a.slots.len() == 1
        &&& a.heap.kind() == 0 && a.segment.shaped()
        &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
        &&& ordinary_space_measured(values(a.vm.stack), a.vm.fuel as int, a.slots[0].value, literal, fold, states)
        &&& ordinary_space_numeric(a.segment, 10, a.slots[0], expansion::lit(literal), eq)
        &&& fold ==> ordinary_space_numeric(eq.2, 8, a.vm.stack.last(), eq.1.0, or.unwrap())
    }),
    ensures ({
        let fold = or.is_some();
        let last = visit.last();
        let word = if fold { or.unwrap().1.0 } else { eq.1.0 };
        &&& ordinary_space_piece(fs, bytes, visit, a, if fold { 4int } else { 3int })
        &&& visit.len() == if fold { 5int } else { 4int }
        &&& last.vm.stack == seq![word] && last.vm.fuel == states.last().1
        &&& values(last.vm.stack) == states.last().0 && word.value == states.last().0.last()
        &&& last.segment == if fold { or.unwrap().2 } else { eq.2 }
        &&& last.id == a.id && last.heap == a.heap && last.slots == a.slots && last.callers == a.callers && last.files == a.files
        &&& last.vm.frame == (crate::control::ReplayFrame {
            pc: (a.vm.frame.pc + if fold { 4int } else { 3int }) as usize, ..a.vm.frame })
    }),
{
    let fold = or.is_some();
    let pc = a.vm.frame.pc as int;
    assert(pc == 0 || pc == 3 || pc == 7 || pc == 11);
    let (load, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 0, states[0].1 as usize);
    let args = ordinary_parse_push(fs, bytes, load, heaps, literal, states[1].1 as usize);
    assert(args.vm.stack == a.vm.stack.push(a.slots[0]).push(arg(literal)));
    assert(args.vm.stack.take(args.vm.stack.len()-2) =~= a.vm.stack);
    assert(states[2].0.take(args.vm.stack.len()-2) =~= values(a.vm.stack));
    let compared = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 10, states[2], eq.2, (eq.0, eq.1));
    let prefix = seq![a, load, args, compared];
    let visit = if let Some(r) = or {
        assert(compared.vm.stack =~= seq![a.vm.stack.last(), eq.1.0]);
        assert(compared.vm.stack.take(0) =~= Seq::<ReplayWord>::empty());
        assert(states[3].0.take(0) =~= values(compared.vm.stack.take(0)));
        let b = ordinary_parse_recorded_binary(fs, bytes, compared, heaps, 8, states[3], r.2, (r.0, r.1));
        assert(b.vm.stack =~= seq![r.1.0]);
        prefix.push(b)
    } else {
        assert(compared.vm.stack =~= seq![eq.1.0]);
        prefix
    };
    let n = if fold { 4int } else { 3int };
    assert(visit[0] == a && visit[1] == load && visit[2] == args && visit[3] == compared);
    assert(visit.last() == visit[n] && states.last() == states[n-1]);
    reveal(ordinary_space_piece);
    assert forall |i: int| 0 <= i < n implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    assert forall |i: int| 0 <= i <= n implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_space_join(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, x: Seq<ModeMachine>, y: Seq<ModeMachine>,
    n: int, m: int,
) -> (z: Seq<ModeMachine>)
    requires n >= 0 && m >= 0 && a.vm.frame.pc+n+m <= usize::MAX,
        ordinary_space_piece(fs, bytes, x, a, n), ordinary_space_piece(fs, bytes, y, x.last(), m),
    ensures ordinary_space_piece(fs, bytes, z, a, n+m), z.last() == y.last(),
{
    reveal(ordinary_space_piece);
    let z = x + y.skip(1);
    assert(x.last() == x[n] && y[0] == x[n]);
    assert forall |i: int| 0 <= i <= n+m implies ({
        let p = #[trigger] z[i];
        &&& p == (ModeMachine { vm: p.vm, segment: p.segment, ..a })
        &&& p.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
    }) by {
        if i <= n { assert(z[i] == x[i]); }
        else {
            assert(z[i] == y[i-n]);
            assert(x[n].vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+n) as usize, ..a.vm.frame }));
            assert(y[i-n].vm.frame.pc == x[n].vm.frame.pc+(i-n));
        }
    }
    assert forall |i: int| 0 <= i < n+m implies #[trigger] mode_turn(fs, bytes, z[i], z[i+1], moved()) by {
        if i < n { assert(z[i] == x[i] && z[i+1] == x[i+1]); }
        else { assert(z[i] == y[i-n] && z[i+1] == y[i+1-n]); }
    }
    assert(z.last() == z[n+m] && y.last() == y[m]);
    z
}

pub(crate) open spec fn ordinary_space_visit_start(
    fs: Seq<Function>, bytes: Seq<u8>, fields: usize, a: ModeMachine, call: ModeMachine, child: ModeMachine,
    digits: (Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>),
) -> bool {
    let (x, y, z, t) = digits;
    &&& a.id == fields && ordinary_field_space_start(a.vm.frame.pc) && a.vm.frame.base == 0 && a.vm.frame.depth == 4
    &&& a.vm.stack.len() == 0 && a.slots.len() == 7
    &&& call == (ModeMachine { vm: call.vm, ..a })
    &&& call.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+1) as usize, ..a.vm.frame })
    &&& child.id == ordinary_field_space_id(fs, fields)
    &&& child.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 5 })
    &&& child.slots == seq![a.slots[5]] && child.vm.fuel + 2 == a.vm.fuel
    &&& child.callers == call.callers.push(Waiting { id: fields, vm: call.vm, slots: call.slots })
    &&& child.heap == a.heap && child.files == a.files
    &&& ordinary_space_entered(fs, bytes, a, call, child)
    &&& ordinary_space_piece(fs, bytes, x, child, 3)
    &&& ordinary_space_piece(fs, bytes, y, x.last(), 4)
    &&& ordinary_space_piece(fs, bytes, z, y.last(), 4)
    &&& ordinary_space_piece(fs, bytes, t, z.last(), 4)
    &&& t.last().vm.stack.len() == 1 && t.last().segment.shaped()
    &&& t.last().vm.fuel + 36 == child.vm.fuel
}

#[verifier::spinoff_prover]
proof fn ordinary_space_visit(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, call: ModeMachine, child: ModeMachine,
    digits: (Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>), heaps: Seq<ReplayHeap>,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        ordinary_space_visit_start(fs, bytes, fields, a, call, child, digits),
        a.heap.kind() == 0 && heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures ({
        let b = visit[18];
        let exit = visit[17];
        &&& visit.len() == 19 && visit[0] == a && visit[1] == call && visit[2] == child
        &&& call.id == fields && call.vm.frame.pc == a.vm.frame.pc+1
        &&& call.slots == a.slots
        &&& forall |i: int| 2 <= i <= 17 ==> ({
            let p = #[trigger] visit[i];
            p.id == child.id && p.vm.frame.pc == i-2 && p.slots == child.slots
        })
        &&& exit == digits.3.last() && exit.id == child.id && exit.vm.frame.pc == 15
        &&& b == (ModeMachine { vm: b.vm, segment: exit.segment, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+2) as usize, ..a.vm.frame })
        &&& b.vm.stack == exit.vm.stack && b.vm.fuel == exit.vm.fuel && b.vm.fuel + 38 == a.vm.fuel
        &&& b.callers == call.callers
        &&& forall |i: int| 0 <= i < 18 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 2 <= i <= 17 ==> (#[trigger] visit[i]).callers.len() > call.callers.len()
        &&& forall |i: int| 0 <= i < 18 ==> ({
            let x = #[trigger] visit[i];
            &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, x)
            &&& !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind)
            &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
        })
    }),
{
    ordinary_field_space_site_code(fs, parse, line, fields, row, a.vm.frame.pc);
    reveal(ordinary_space_visit_start);
    let (x, y, z, t) = digits;
    let u = ordinary_space_join(fs, bytes, child, x, y, 3, 4);
    let q = ordinary_space_join(fs, bytes, child, u, z, 7, 4);
    let body = ordinary_space_join(fs, bytes, child, q, t, 11, 4);
    reveal(ordinary_space_entered);
    reveal(ordinary_space_piece);
    let exit = body.last();
    assert(exit == body[15]);
    let (b, _) = ordinary_parse_resume(fs, bytes, exit, heaps, call);
    let visit = seq![a, call] + body + seq![b];
    assert(visit[0] == a && visit[1] == call && visit[2] == child && visit[17] == exit && visit[18] == b);
    assert forall |i: int| 0 <= i < 18 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if 2 <= i < 17 {
            assert(visit[i] == body[i-2] && visit[i+1] == body[i-1]);
            let k = i-2;
            ordinary_space_piece_turn(fs, bytes, child, body, 15, k);
            assert(i-1 == k+1);
        }
        else { assert(i == 0 || i == 1 || i == 17); }
    }
    assert forall |i: int| 0 <= i < 18 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        if i >= 2 {
            let pc = i-2;
            assert(visit[i] == body[pc] && visit[i].vm.frame.pc == pc);
            assert(pc == 0 || pc == 1 || pc == 2 || pc == 3 || pc == 4 || pc == 5 || pc == 6 || pc == 7
                || pc == 8 || pc == 9 || pc == 10 || pc == 11 || pc == 12 || pc == 13 || pc == 14 || pc == 15);
        } else {
            assert(visit[0] == a && visit[1] == call);
        }
    }
    assert forall |i: int| 2 <= i <= 17 implies (#[trigger] visit[i]).callers.len() > visit[1].callers.len() by {
        assert(visit[i] == body[i-2] && body[i-2].callers == child.callers);
    }
    assert forall |i: int| 2 <= i <= 17 implies ({
        let p = #[trigger] visit[i];
        p.id == child.id && p.vm.frame.pc == i-2 && p.slots == child.slots
    }) by { assert(visit[i] == body[i-2]); }
    visit
}

pub(crate) proof fn ordinary_space_prefix_state(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), path.v.len() == w.len(),
    ensures w.last().heap.kind() == 0 && w.last().segment.shaped(),
{
    reveal(mode_zero_parse_prefix);
    let i = w.len()-1;
    assert(w.last() == w[i]);
}

proof fn ordinary_space_piece_turn(
    fs: Seq<Function>, bytes: Seq<u8>, child: ModeMachine, path: Seq<ModeMachine>, n: int, i: int,
)
    requires ordinary_space_piece(fs, bytes, path, child, n), 0 <= i < n,
    ensures mode_turn(fs, bytes, path[i], path[i+1], moved()),
{
    reveal(ordinary_space_piece);
}

// Bind the updated segment and returned numeric word to the first f4 return.
#[verifier::spinoff_prover]
proof fn ordinary_space_project_return(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int,
    fields: usize, space: usize, visit: Seq<ModeMachine>,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), path.v.len() == w.len(),
        120 <= j && j+19 == w.len(), visit.len() == 19 && w.subrange(j, w.len() as int) == visit,
        visit[1].id == fields && fields < fs.len(),
        visit[1].vm.frame.pc+1 < fs[fields as int].code@.len() <= usize::MAX,
        fs[fields as int].code@[visit[1].vm.frame.pc as int].kind == Kind::Call(space),
        visit[17].id == space && visit[17].vm.frame.pc == 15,
        visit[18].callers == visit[1].callers,
        forall |i: int| 2 <= i <= 17 ==> (#[trigger] visit[i]).callers.len() > visit[1].callers.len(),
        forall |i: int| 0 <= i < 18 ==> ({
            let a = #[trigger] visit[i];
            &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
            &&& !buffer_kind(fs[a.id as int].code@[a.vm.frame.pc as int].kind)
        }),
    ensures ({
        let v = path.v;
        let last = j+18;
        &&& v[j+1].call(fs, v[j+2]) && v[last-1].resume(fs, v[last])
        &&& v[last-1].callers == v[j+1].callers.push(v[j+1].active)
        &&& v[last].callers == v[j+1].callers && v[last].active.slots == v[j+1].active.slots
        &&& RowTrace::ordinary_shallower(v, j+2).index_of_first(true) == Some(16)
        &&& v.last().heaps == v[j].heaps && v[last-1].heaps == v[j].heaps
        &&& path.seg.last() == visit[18].segment
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let last = j+18;
    assert(v.last() == v[last]);
    assert forall |i: int| j <= i <= last implies (#[trigger] v[i]) == visit[i-j].launch_point(v[i].heaps) by {
        assert(w[i] == visit[i-j]);
    }
    assert(v[j+1].active.kind(fs) == Kind::Call(space));
    assert(v[last].callers =~= v[j+1].callers);
    let back = RowTrace::ordinary_walk_call_return(fs, bytes, v, j+1, last);
    assert(back == last) by {
        if back < last {
            assert(v[back].callers.len() == visit[back-j].callers.len());
            assert(v[j+1].callers.len() == visit[1].callers.len());
        }
    }
    assert forall |i: int| j <= i < last implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(v[i] == visit[i-j].launch_point(v[i].heaps));
    }
    ordinary_parse_count_history(fs, bytes, v, j, last-1);
    ordinary_parse_count_history(fs, bytes, v, j, last);
    ordinary_line_project_record_at(fs, bytes, w, path, last);
    assert(path.seg.last() == path.seg[last]);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_space_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, call: ModeMachine, child: ModeMachine,
    digits: (Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>, Seq<ModeMachine>),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_space_visit_start(fs, bytes, fields, w.last(), call, child, digits),
    ensures ({
        let (turns, answers, ext) = out;
        let j = w.len()-1;
        let v = ext.v;
        let a = w.last();
        let exit = digits.3.last();
        let b = turns.last();
        &&& turns.len() == w.len()+18 && answers.len() == o.len()+18
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, ext)
        &&& ext.start == path.start && ext.budget == path.budget && v.len() == turns.len()
        &&& ext.seg.len() == turns.len() && v.take(w.len() as int) == path.v && ext.seg.take(w.len() as int) == path.seg
        &&& turns[j+1] == call && turns[j+2] == child && turns[j+17] == exit
        &&& turns[j+1].id == fields && turns[j+1].vm.frame.pc == a.vm.frame.pc+1
        &&& turns[j+1].slots == a.slots
        &&& forall |i: int| j+2 <= i <= j+17 ==> ({
            let p = #[trigger] turns[i];
            p.id == child.id && p.vm.frame.pc == i-j-2 && p.slots == child.slots
        })
        &&& v[j+1].call(fs, v[j+2]) && v[j+17].resume(fs, v[j+18])
        &&& v[j+17].callers == v[j+1].callers.push(v[j+1].active)
        &&& RowTrace::ordinary_shallower(v, j+2).index_of_first(true) == Some(16)
        &&& v.last().callers == path.v.last().callers && v.last().heaps == path.v.last().heaps
        &&& v[j+17].heaps == path.v.last().heaps
        &&& b == (ModeMachine { vm: b.vm, segment: exit.segment, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+2) as usize, ..a.vm.frame })
        &&& b.vm.stack == exit.vm.stack && b.vm.fuel == exit.vm.fuel && b.vm.fuel + 38 == a.vm.fuel
        &&& ext.seg.last() == exit.segment
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let visit = ordinary_space_visit(fs, bytes, parse, line, fields, row, w.last(), call, child, digits, path.v.last().heaps);
    let b = visit.last();
    ordinary_field_space_site_code(fs, parse, line, fields, row, w.last().vm.frame.pc);
    assert(visit.last() == visit[18]);
    let j = w.len()-1;
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_line_visit_sites(fs, bytes, turns, answers, visit, j);
    let ext = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, 18);
    assert(ext.v[j] == path.v.last());
    ordinary_space_project_return(fs, bytes, turns, ext, j, fields, child.id, visit);
    assert(turns.last() == b);
    assert forall |i: int| j+2 <= i <= j+17 implies ({
        let p = #[trigger] turns[i];
        p.id == child.id && p.vm.frame.pc == i-j-2 && p.slots == child.slots
    }) by { assert(turns[i] == visit[i-j]); }
    (turns, answers, ext)
}

// Recover the local instruction or arithmetic result using the same path and segment.
proof fn ordinary_field_space_witness_local_at(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, i: int,
)
    requires vm_prefix(fs, bytes, v), 0 <= i && i+1 < v.len(),
        v[i].active.kind(fs) is Local,
    ensures parse_local(fs, v[i].active.id, v[i].active.vm, v[i+1].active.vm,
        v[i].active.slots, v[i+1].active.slots),
        v[i+1].heaps == v[i].heaps && v[i+1].callers == v[i].callers,
{
    ordinary_parse_guard_edge(fs, bytes, v, i);
    v[i].launch_vm_data(fs, bytes, v[i+1]);
    reveal(string_local);
}

#[verifier::spinoff_prover]
proof fn ordinary_field_space_witness_numeric_at(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, i: int, op: usize)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= i && i+1 < path.v.len(), op <= 11, path.v[i].active.kind(fs) == Kind::Op(op),
    ensures blank_op(fs, path.v[i].active.id, path.v[i].active.vm, path.v[i+1].active.vm),
{
    let v = path.v;
    let s = path.seg;
    ordinary_parse_guard_edge(fs, bytes, v, i);
    RowTrace::ordinary_operation_on(fs, bytes, v, s, i);
    assert(exists |before: &ReplaySegment, after: &ReplaySegment| #[trigger]
        record_result(Kind::Op(op), v[i].active.vm, v[i+1].active.vm, before, after)) by {
        assert(record_result(Kind::Op(op), v[i].active.vm, v[i+1].active.vm, &s[i], &s[i+1]));
    }
    RowTrace::launch_vm_numeric(fs, bytes, v[i], v[i+1], op);
}

#[verifier::spinoff_prover]
proof fn ordinary_field_space_witness_piece(
    fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, first: int, space: FieldSpace, pc: int,
)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= first && first+15 < path.v.len(),
        (pc == 0 || pc == 3 || pc == 7 || pc == 11),
        space.entered == path.v[first], space_code(fs, space.entered.active.id),
        space.space == Seq::new(16, |i: int| path.v[first+i].active.vm),
        forall |i: int| first <= i <= first+15 ==> ({
            let r = #[trigger] path.v[i];
            &&& r.active.id == space.entered.active.id && r.active.vm.frame.pc == i-first
            &&& r.active.slots == space.entered.active.slots
        }),
    ensures space.piece(fs, pc),
{
    let v = path.v;
    let i = first+pc;
    assert(v[i].active.vm.frame.pc == pc && v[i+1].active.vm.frame.pc == pc+1
        && v[i+2].active.vm.frame.pc == pc+2);
    ordinary_field_space_witness_local_at(fs, bytes, v, i);
    ordinary_field_space_witness_local_at(fs, bytes, v, i+1);
    ordinary_field_space_witness_numeric_at(fs, bytes, path, i+2, 10);
    if pc != 0 {
        assert(v[i+3].active.vm.frame.pc == pc+3);
        ordinary_field_space_witness_numeric_at(fs, bytes, path, i+3, 8);
    }
    reveal(FieldSpace::piece);
}

proof fn ordinary_field_space_witness_context(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, first: int, last: int,
)
    requires vm_prefix(fs, bytes, v), 0 <= first <= last < v.len(),
        forall |i: int| first <= i < last ==> ({
            let k = (#[trigger] v[i]).active.kind(fs);
            matches!(k, Kind::Local(_) | Kind::Op(8 | 10))
        }),
    ensures v[last].callers == v[first].callers && v[last].heaps == v[first].heaps,
    decreases last-first,
{
    if first < last {
        let i = last-1;
        ordinary_field_space_witness_context(fs, bytes, v, first, i);
        ordinary_parse_guard_edge(fs, bytes, v, i);
        v[i].launch_vm_data(fs, bytes, v[last]);
    }
}

// The body and mask must be the space call and following four instructions on one ordinary path.
#[verifier::spinoff_prover]
proof fn ordinary_field_space_witness(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    fields: usize, child: usize, j: int, pc: int,
) -> (space: FieldSpace)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        0 <= j && j+22 < path.v.len(), 0 <= pc && (pc == 21 || pc == 46),
        ordinary_field_space_witness_sites(fs, path.v, fields, child, j, pc),
    ensures space.steps(fs, fields, path.v[j]), space.test == path.v[j+22].active.vm,
        space.resumed == path.v[j+18], space.exit == path.v[j+17],
{
    reveal(mode_zero_parse_prefix);
    let v = path.v;
    let s = FieldSpace {
        call: v[j+1], entered: v[j+2], space: Seq::new(16, |i: int| v[j+2+i].active.vm),
        exit: v[j+17], resumed: v[j+18], literal: v[j+19].active.vm, equal: v[j+20].active.vm,
        combine: v[j+21].active.vm, test: v[j+22].active.vm,
    };
    assert(v[j].active.id == fields && v[j].active.vm.frame.pc == pc);
    assert(v[j+1].active.kind(fs) == Kind::Call(child));
    assert(v[j+17].active.kind(fs) == Kind::Finish);
    ordinary_field_space_witness_local_at(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_edge(fs, bytes, v, j+17);
    ordinary_field_space_witness_piece(fs, bytes, path, j+2, s, 0);
    ordinary_field_space_witness_piece(fs, bytes, path, j+2, s, 3);
    ordinary_field_space_witness_piece(fs, bytes, path, j+2, s, 7);
    ordinary_field_space_witness_piece(fs, bytes, path, j+2, s, 11);
    ordinary_field_space_witness_local_at(fs, bytes, v, j+18);
    ordinary_field_space_witness_local_at(fs, bytes, v, j+19);
    ordinary_field_space_witness_numeric_at(fs, bytes, path, j+20, 10);
    ordinary_field_space_witness_numeric_at(fs, bytes, path, j+21, 8);
    assert(s.call.call(fs, s.entered) && s.exit.resume(fs, s.resumed));
    assert(s.exit.active.id == s.entered.active.id && s.exit.active.slots == s.entered.active.slots);
    assert(s.call.heaps == v[j].heaps && s.call.callers == v[j].callers);
    assert forall |i: int| j+2 <= i < j+17 implies ({
        let k = (#[trigger] v[i]).active.kind(fs);
        matches!(k, Kind::Local(_) | Kind::Op(8 | 10))
    }) by {
        let k = i-j-2;
        assert(0 <= k && k < 15 && (k < 3 || 3 <= k < 7 || 7 <= k < 11 || 11 <= k < 15));
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6
            || k == 7 || k == 8 || k == 9 || k == 10 || k == 11 || k == 12 || k == 13 || k == 14);
    }
    ordinary_field_space_witness_context(fs, bytes, v, j+2, j+17);
    reveal(FieldSpace::steps);
    s
}

pub(crate) open spec fn ordinary_field_space_witness_sites(
    fs: Seq<Function>, v: Seq<RowPoint>, fields: usize, child: usize, j: int, pc: int,
) -> bool {
    let c = fs[fields as int].code@;
    &&& fields < fs.len() && pc+5 < c.len() && space_code(fs, child)
    &&& c[pc].kind == Kind::Local(Local::Get(5)) && c[pc+1].kind == Kind::Call(child)
    &&& c[pc+2].kind == Kind::Local(Local::Get(5)) && c[pc+3].kind == Kind::Local(Local::Push(12))
    &&& c[pc+4].kind == Kind::Op(10) && c[pc+5].kind == Kind::Op(8)
    &&& forall |i: int| j+2 <= i <= j+17 ==> ({
        let r = #[trigger] v[i];
        &&& r.active.id == child && r.active.vm.frame.pc == i-j-2 && r.active.slots == v[j+2].active.slots
    })
    &&& forall |i: int| (j <= i <= j+1 || j+18 <= i <= j+22) ==> ({
        let r = #[trigger] v[i];
        &&& r.active.id == fields && r.active.vm.frame.pc == pc+(if i < j+2 {i-j} else {i-j-16})
        &&& r.active.slots == v[j].active.slots
    })
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_outer_field_decision_sites(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, j: int,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        mode_zero_parse_prefix(fs, bytes, w, path), 120 <= j && j+22 < w.len() == path.v.len(),
        forall |i: int| j+2 <= i <= j+17 ==> ({
            let p = #[trigger] w[i];
            &&& p.id == ordinary_field_space_id(fs, fields) && p.vm.frame.pc == i-j-2 && p.slots == w[j+2].slots
        }),
        forall |i: int| (j <= i <= j+1 || j+18 <= i <= j+22) ==> ({
            let p = #[trigger] w[i];
            &&& p.id == fields && p.vm.frame.pc == 21+(if i < j+2 {i-j} else {i-j-16})
            &&& p.slots == w[j].slots
        }),
    ensures ordinary_field_space_witness_sites(fs, path.v, fields, ordinary_field_space_id(fs, fields), j, 21),
{
    ordinary_field_space_code(fs, parse, line, fields, row);
    ordinary_field_blank_code(fs, parse, line, fields, row);
    ordinary_parse_row_frame(fs, bytes, w, path, j);
    ordinary_parse_row_frame(fs, bytes, w, path, j+2);
    let v = path.v;
    assert forall |i: int| j+2 <= i <= j+17 implies ({
        let p = #[trigger] v[i];
        &&& p.active.id == ordinary_field_space_id(fs, fields) && p.active.vm.frame.pc == i-j-2
        &&& p.active.slots == v[j+2].active.slots
    }) by {
        ordinary_parse_row_frame(fs, bytes, w, path, i);
        assert(w[i].id == ordinary_field_space_id(fs, fields));
    }
    assert forall |i: int| (j <= i <= j+1 || j+18 <= i <= j+22) implies ({
        let p = #[trigger] v[i];
        &&& p.active.id == fields && p.active.vm.frame.pc == 21+(if i < j+2 {i-j} else {i-j-16})
        &&& p.active.slots == v[j].active.slots
    }) by {
        ordinary_parse_row_frame(fs, bytes, w, path, i);
        assert(w[i].id == fields);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_outer_field_decision(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    fields: usize, child: usize, j: int,
) -> (blank: FieldBlank)
    requires mode_zero_parse_prefix(fs, bytes, w, path), 0 <= j && j+23 < path.v.len(),
        ordinary_field_space_witness_sites(fs, path.v, fields, child, j, 21),
        ordinary_field_blank_edges(fs, fields, path.v, j+18),
    ensures blank.steps(fs, fields), blank.start == path.v[j], blank.next == path.v[j+23],
{
    reveal(mode_zero_parse_prefix);
    let v = path.v;
    let prefix = ordinary_field_space_witness(fs, bytes, w, path, fields, child, j, 21);
    assert forall |k: int| j+18 <= k < j+22 implies ({
        let site = (#[trigger] v[k]).active.kind(fs);
        matches!(site, Kind::Local(_) | Kind::Op(8 | 10))
    }) by {
        assert(k == j+18 || k == j+19 || k == j+20 || k == j+21);
    }
    ordinary_field_space_witness_context(fs, bytes, v, j+18, j+22);
    reveal(FieldBlank::steps);
    FieldBlank { start: v[j], prefix, next: v[j+23] }
}

/// Consume one actual outer visit through the nonblank decision at PC 33.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_outer_field_lead(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, child: usize,
    i: int, start: RowPoint, s: Seq<u8>,
) -> (lead: FieldLead)
    requires
        mode_zero_parse_prefix(fs, bytes, w, path),
        field_sites(fs, parse, line, fields, row),
        ({
            let v = path.v;
            let p = start.active.slots[1].value as int;
            let lf = start.active.slots[2].value as int;
            &&& 0 <= i && i+37 < v.len()
            &&& start == (RowPoint { heaps: start.heaps, ..v[i] })
            &&& v[i].heaps.len() > 0 && start.heaps.last() == v[i].heaps.last()
            &&& start.active.vm.frame.pc == 3 && FieldLead::ready_mode(start, fields, s, p, lf)
            &&& p < lf && !(start.active.slots[3].value == 1 && s[p] == 35)
            &&& ordinary_field_space_witness_sites(fs, v, fields, child, i+14, 21)
            &&& ordinary_field_blank_edges(fs, fields, v, i+32)
            &&& v[i+37].active.vm.frame.pc == 33
        }),
    ensures
        lead.steps(fs, fields, start), lead.visits.len() == 1,
        lead.heads == seq![start, RowPoint { heaps: start.heaps, ..path.v[i+37] }],
        path.v[i+37].heaps == path.v[i].heaps.push(start.heaps.last()),
        lead.heads.last().active.vm.fuel + 75 == start.active.vm.fuel,
{
    reveal(mode_zero_parse_prefix);
    reveal(field_sites);
    let blank = ordinary_outer_field_decision(fs, bytes, w, path, fields, child, i+14);
    let (visit, end) = FieldLead::ordinary_outer_visit(fs, bytes, path, i, start, s, blank, None);
    FieldLead::ordinary_terminal_visit(fs, fields, start, visit, end)
}

// Keep the f4 and mask certificates when the actual blank path adds its back edge.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_outer_field_decision_prefix(
    fs: Seq<Function>, before: Seq<RowPoint>, after: Seq<RowPoint>,
    fields: usize, child: usize, j: int,
)
    requires 0 <= j && j+23 < before.len() <= after.len(),
        after.take(before.len() as int) == before,
        ordinary_field_space_witness_sites(fs, before, fields, child, j, 21),
        ordinary_field_blank_edges(fs, fields, before, j+18),
    ensures ordinary_field_space_witness_sites(fs, after, fields, child, j, 21),
        ordinary_field_blank_edges(fs, fields, after, j+18),
{
    assert(after[j] == before[j] && after[j+2] == before[j+2]);
    assert forall |i: int| j+2 <= i <= j+17 implies ({
        let p = #[trigger] after[i];
        &&& p.active.id == child && p.active.vm.frame.pc == i-j-2 && p.active.slots == after[j+2].active.slots
    }) by {
        assert(after[i] == before[i] && before[i].active.id == child);
    }
    assert forall |i: int| (j <= i <= j+1 || j+18 <= i <= j+22) implies ({
        let p = #[trigger] after[i];
        &&& p.active.id == fields && p.active.vm.frame.pc == 21+(if i < j+2 {i-j} else {i-j-16})
        &&& p.active.slots == after[j].active.slots
    }) by {
        assert(after[i] == before[i] && before[i].active.id == fields);
    }
    assert(after[j+18] == before[j+18] && after[j+19] == before[j+19] && after[j+20] == before[j+20]);
    assert(after[j+21] == before[j+21] && after[j+22] == before[j+22] && after[j+23] == before[j+23]);
}

// Recover the original Add and the three dispatches back to the outer guard.
#[verifier::spinoff_prover]
proof fn ordinary_outer_field_skip(
    fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, j: int,
) -> (skip: FieldSkip)
    requires
        vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        field_sites(fs, parse, line, fields, row), 0 <= j && j+7 < path.v.len(),
        path.v[j].active.id == fields && path.v[j].active.vm.frame.pc == 28,
    ensures
        skip.steps(fs, fields), skip.start == path.v[j], skip.next == path.v[j+7],
        skip.store == path.v[j+3].active.vm, skip.next.active.vm.frame.pc == 3,
        RowTrace::ordinary_operation(fs, bytes, path.v[j+2], path.v[j+3], path.seg[j+2], path.seg[j+3]),
{
    let v = path.v;
    let end = j+7;
    reveal(field_sites);
    reveal(scan_steps);
    reveal(table_sites);
    reveal(string_local);
    RowTrace::ordinary_recover_local_edge(fs, bytes, v, j, end);
    assert(v[j+1].active.vm.frame.pc == 29);
    RowTrace::ordinary_recover_local_edge(fs, bytes, v, j+1, end);
    assert(v[j+2].active.kind(fs) == Kind::Op(0));
    ordinary_parse_guard_edge(fs, bytes, v, j+2);
    v[j+2].launch_vm_data(fs, bytes, v[j+3]);
    RowTrace::ordinary_operation_on(fs, bytes, v, path.seg, j+2);
    ordinary_field_space_witness_numeric_at(fs, bytes, path, j+2, 0);
    assert(v[j+3].active.vm.frame.pc == 31 && !buffer_kind(v[j+2].active.kind(fs)));
    RowTrace::ordinary_recover_local_edge(fs, bytes, v, j+3, end);
    assert(v[j+4].active.vm.frame.pc == 32 && v[j+4].active.kind(fs) == Kind::Else(82));
    ordinary_parse_guard_edge(fs, bytes, v, j+4);
    assert(step_result::<()>(fs, fields as int, v[j+4].active.vm, v[j+5].active.vm, Ok(ReplayProgress::Moved)));
    assert(v[j+5].active.vm.frame.pc == 82);
    RowTrace::ordinary_recover_control_edge(fs, bytes, v, j+5, end);
    assert(v[j+6].active.vm.frame.pc == 2);
    RowTrace::ordinary_recover_control_edge(fs, bytes, v, j+6, end);
    reveal(FieldSkip::steps);
    FieldSkip {
        start: v[j], one: v[j+1].active.vm, add: v[j+2].active.vm, store: v[j+3].active.vm,
        jump: Some(v[j+4].active.vm), back: v[j+5].active.vm, head: v[j+6].active.vm, next: v[end],
    }
}

/// Stop at the actual next PC 3, before charging its guard.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_outer_field_blank_visit(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, child: usize,
    i: int, start: RowPoint, s: Seq<u8>,
) -> (out: (FieldVisit, RowPoint))
    requires
        mode_zero_parse_prefix(fs, bytes, w, path), field_sites(fs, parse, line, fields, row),
        ({
            let v = path.v;
            let p = start.active.slots[1].value as int;
            let lf = start.active.slots[2].value as int;
            &&& 0 <= i && i+44 < v.len()
            &&& start == (RowPoint { heaps: start.heaps, ..v[i] })
            &&& v[i].heaps.len() > 0 && start.heaps.last() == v[i].heaps.last()
            &&& start.active.vm.frame.pc == 3 && FieldLead::ready_mode(start, fields, s, p, lf)
            &&& p < lf && !(start.active.slots[3].value == 1 && s[p] == 35)
            &&& ordinary_field_space_witness_sites(fs, v, fields, child, i+14, 21)
            &&& ordinary_field_blank_edges(fs, fields, v, i+32)
            &&& v[i+37].active.vm.frame.pc == 28
        }),
    ensures ({
        let (visit, end) = out;
        let v = path.v;
        &&& visit.steps(fs, fields, start, end)
        &&& end == (RowPoint { heaps: start.heaps, ..v[i+44] })
        &&& v[i+44].heaps == v[i].heaps.push(start.heaps.last())
        &&& end.active.vm.frame.pc == 3 && end.active.vm.fuel + 83 == start.active.vm.fuel
        &&& FieldLead::ready_mode(end, fields, s, start.active.slots[1].value as int + 1,
            start.active.slots[2].value as int)
        &&& end.active.slots[0] == start.active.slots[0] && end.active.slots[2] == start.active.slots[2]
        &&& end.active.slots[3] == start.active.slots[3]
        &&& end.active.slots[1].value == start.active.slots[1].value + 1
        &&& end.active.slots[1].origin.is_some() && visit.skip is Some
        &&& end.active.slots[1] == v[i+40].active.vm.stack.last()
        &&& visit.skip.unwrap().store == v[i+40].active.vm
        &&& RowTrace::ordinary_operation(fs, bytes, v[i+39], v[i+40], path.seg[i+39], path.seg[i+40])
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(field_sites);
    let blank = ordinary_outer_field_decision(fs, bytes, w, path, fields, child, i+14);
    let skip = ordinary_outer_field_skip(fs, bytes, path, parse, line, fields, row, i+37);
    FieldLead::ordinary_outer_visit(fs, bytes, path, i, start, s, blank, Some(skip))
}

pub(crate) proof fn ordinary_outer_field_limit_lead(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, i: int, start: RowPoint,
) -> (lead: FieldLead)
    requires
        mode_zero_parse_prefix(fs, bytes, w, path), field_sites(fs, parse, line, fields, row),
        0 <= i && i+5 < path.v.len(), start.active.id == fields && start.active.vm.frame.pc == 3,
        start == (RowPoint { heaps: start.heaps, ..path.v[i] }),
        start.heaps.len() > 0 && path.v[i].heaps.len() > 0 && start.heaps.last() == path.v[i].heaps.last(),
        start.active.vm.frame.base == start.active.vm.stack.len(),
        start.active.slots.len() == 7 && start.active.slots[1].value == start.active.slots[2].value,
    ensures
        lead.steps(fs, fields, start), lead.visits.len() == 1,
        lead.heads == seq![start, RowPoint { heaps: start.heaps, ..path.v[i+5] }],
        lead.heads.last().active.vm.frame.pc == 83,
        lead.heads.last().active.vm.fuel + 7 == start.active.vm.fuel,
        path.v[i+5].heaps == path.v[i].heaps,
{
    reveal(mode_zero_parse_prefix);
    reveal(field_sites);
    FieldLead::ordinary_limit_visit(fs, bytes, path, i, start)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_outer_field_comment_lead(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, i: int, start: RowPoint, s: Seq<u8>,
) -> (lead: FieldLead)
    requires
        mode_zero_parse_prefix(fs, bytes, w, path), field_sites(fs, parse, line, fields, row),
        0 <= i && i+15 < path.v.len(), start.active.id == fields && start.active.vm.frame.pc == 3,
        start == (RowPoint { heaps: start.heaps, ..path.v[i] }),
        start.heaps.len() > 0 && path.v[i].heaps.len() > 0 && start.heaps.last() == path.v[i].heaps.last(),
        ({
            let p = start.active.slots[1].value as int;
            let end = line_limit(s, p);
            &&& FieldLead::ready_mode(start, fields, s, p, end)
            &&& p < end && start.active.slots[3].value == 1 && s[p] == 35
        }),
    ensures lead.steps(fs, fields, start), lead.visits.len() == 1,
        lead.heads == seq![start, RowPoint { heaps: start.heaps, ..path.v[i+15] }],
        lead.heads.last().active.vm.frame.pc == 83,
        lead.heads.last().active.vm.fuel + 26 == start.active.vm.fuel,
{
    reveal(mode_zero_parse_prefix);
    reveal(field_sites);
    FieldLead::recover_comment(fs, bytes, path, i, i+15, start, s, start.active.slots[1].value as int)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_outer_field_guard_history(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, i: int, start: RowPoint,
)
    requires
        mode_zero_parse_prefix(fs, bytes, w, path), field_sites(fs, parse, line, fields, row),
        0 <= i < path.v.len(), start.active.id == fields && start.active.vm.frame.pc == 3,
        start == (RowPoint { heaps: start.heaps, ..path.v[i] }),
        start.heaps.len() > 0 && path.v[i].heaps.len() > 0 && start.heaps.last() == path.v[i].heaps.last(),
        start.active.vm.frame.base == start.active.vm.stack.len() && start.active.slots.len() == 7,
        i+(if start.active.slots[1].value == start.active.slots[2].value { 5int } else { 4 }) == path.v.len()-1,
    ensures path.v.last().heaps == path.v[i].heaps,
        path.v.last().active.slots == start.active.slots,
        path.v.last().active.vm.fuel + 7 == start.active.vm.fuel,
{
    reveal(mode_zero_parse_prefix);
    reveal(field_sites);
    let guard = FieldGuard::recover_outer(fs, bytes, path, i, path.v.len()-1, start);
    assert(guard.next == (RowPoint { heaps: start.heaps, ..path.v.last() }));
}

// Join the guard, At, f4, and decision from this visit's contiguous ordinary path.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_visit_witness(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    fields: usize, child: usize, i: int,
    canonical: RowPoint, guard: FieldGuard, read: Seq<ReplayState>, at: Seq<ReplayState>, jump: Option<ReplayState>,
    skip: Option<FieldSkip>,
) -> (visit: FieldInnerVisit)
    requires
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let v = path.v;
            let j = i+8;
            let t = j+22;
            let b = if skip is Some { t+7 } else { t+8 };
            let e = if skip is Some { t+13 } else { b };
            &&& 0 <= i && e < v.len()
            &&& v[i].heaps.len() > 0 && canonical.heaps.len() > 0
            &&& canonical == (RowPoint { heaps: canonical.heaps, ..v[i] })
            &&& canonical.heaps.last() == v[i].heaps.last()
            &&& guard.steps(fs, fields, v[i]) && guard.next == v[i+4]
            &&& guard.next.active.vm.frame.pc == 42
            &&& read == Seq::new(5, |k: int| v[i+4+k].active.vm)
            &&& field_scan::byte_steps(fs, fields, guard.next, read, v[j].active.slots)
            &&& v[j] == (RowPoint {
                active: RowFrame { id: fields, vm: read[4], slots: v[j].active.slots },
                heaps: guard.next.heaps.push(guard.next.heaps.last()), ..guard.next
            })
            &&& ordinary_field_space_witness_sites(fs, v, fields, child, j, 46)
            &&& FieldInnerBlank::suffix_steps(fs, fields, v[t].active.vm, v[t], at, jump, v[b])
            &&& if skip is Some {
                &&& v[b].active.vm.frame.pc == 61 && skip.unwrap().start == v[b]
                &&& skip.unwrap().next == v[e] && skip.unwrap().steps(fs, fields)
            } else { v[b].active.vm.frame.pc == 66 }
        }),
    ensures ({
        let v = path.v;
        let e = if skip is Some { i+43 } else { i+38 };
        &&& visit.steps(fs, fields, canonical, RowPoint { heaps: canonical.heaps, ..v[e] })
        &&& visit.read == read
        &&& v[e].heaps == v[i].heaps.push(v[i].heaps.last())
    }),
{
    reveal(mode_zero_parse_prefix);
    let v = path.v;
    let j = i+8;
    let t = j+22;
    let b = if skip is Some { t+7 } else { t+8 };
    let e = if skip is Some { t+13 } else { b };
    let prefix = ordinary_field_space_witness(fs, bytes, w, path, fields, child, j, 46);
    assert forall |k: int| j+18 <= k < t implies ({
        let site = (#[trigger] v[k]).active.kind(fs);
        matches!(site, Kind::Local(_) | Kind::Op(8 | 10))
    }) by {
        assert(k == j+18 || k == j+19 || k == j+20 || k == j+21);
    }
    ordinary_field_space_witness_context(fs, bytes, v, j+18, t);
    assert(prefix.resumed.active.slots == v[t].active.slots);
    assert(FieldInnerBlank::suffix_steps(fs, fields, prefix.test, prefix.resumed, at, jump, v[b]));
    let blank = FieldInnerBlank { start: v[j], prefix, at, jump, next: v[b] };
    reveal(FieldInnerBlank::steps);
    FieldInnerVisit::ordinary_inner_visit_from_read(fs, fields, v[i], canonical, guard, read, blank, skip, v[e])
}

// Reuse the field scan's decoded code and obtain the five actual depths.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_blank_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85
        &&& crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c[23].kind == Kind::Local(Local::Get(5)) && c[23].depth == 1
        &&& c[24].kind == Kind::Local(Local::Push(12)) && c[24].depth == 2
        &&& c[25].kind == Kind::Op(10) && c[25].depth == 3
        &&& c[26].kind == Kind::Op(8) && c[26].depth == 2
        &&& c[27].kind == Kind::If(33) && c[27].depth == 1
        &&& c[28].depth == 0 && c[33].depth == 0
    }),
{
    ordinary_field_space_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::numeric_row(10);
    crate::audit_rules::numeric_row(8);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 23, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 24, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 25, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 26, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 27, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 27, false, 1, 0);
}

pub(crate) proof fn ordinary_field_blank_advance_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85
        &&& crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c[28].kind == Kind::Local(Local::Get(1)) && c[28].depth == 0
        &&& c[29].kind == Kind::Local(Local::Push(1)) && c[29].depth == 1
        &&& c[30].kind == Kind::Op(0) && c[30].depth == 2
        &&& c[31].kind == Kind::Local(Local::Set(1)) && c[31].depth == 1
        &&& c[32].kind == Kind::Else(82) && c[32].depth == 0
        &&& c[82].kind == Kind::End(Some(2)) && c[82].depth == 0
        &&& c[2].kind == Kind::Loop && c[2].depth == 0
        &&& c[3].kind == Kind::Local(Local::Get(1)) && c[3].depth == 0
        &&& c[4].kind == Kind::Local(Local::Get(2)) && c[4].depth == 1
        &&& c[5].kind == Kind::Op(10) && c[5].depth == 2
        &&& c[6].kind == Kind::If(9) && c[6].depth == 1
        &&& c[7].kind == Kind::Break(83) && c[7].depth == 0
    }),
{
    ordinary_field_blank_code(fs, parse, line, fields, row);
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(scan_steps);
    reveal(table_sites);
    let id = fields as int;
    crate::audit_rules::numeric_row(0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 28, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 29, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 30, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 31, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 32, false, 0, 0);
}

// Else and the loop End preserve the receiver, word origins and budget.
#[verifier::spinoff_prover]
proof fn ordinary_field_zero_jump(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, target: usize,
) -> (b: ModeMachine)
    requires valid_program(fs, PRIMITIVES@), a.id < fs.len(),
        a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        target < fs[a.id as int].code@.len(),
        ({
            let c = fs[a.id as int].code@;
            let pc = a.vm.frame.pc;
            &&& c[pc as int].depth == 0
            &&& ((pc == 32 && target == 82 && c[pc as int].kind == Kind::Else(82))
                || (pc == 82 && target == 2 && c[pc as int].kind == Kind::End(Some(2)))
                || (pc == 81 && target == 82 && c[pc as int].kind == Kind::End(None)))
        }),
        a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures b == (ModeMachine { vm: b.vm, ..a }),
        b.vm.frame == (crate::control::ReplayFrame { pc: target, ..a.vm.frame }),
        b.vm.fuel == a.vm.fuel && b.vm.stack == a.vm.stack,
        mode_turn(fs, bytes, a, b, moved()),
{
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: target, ..a.vm.frame }, ..a.vm };
    let b = ModeMachine { vm, ..a };
    let c = fs[a.id as int].code@;
    let k = c[a.vm.frame.pc as int].kind;
    let r: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    assert(crate::procedure::recorded_dispatch(a.vm.stack, a.vm.frame, c.len() as usize, a.vm.fuel,
        k, vm.stack, vm.frame, vm.fuel, &a.segment, &b.segment, r));
    ordinary_parse_guard_control(fs, bytes, a, b, heaps, r);
    b
}

pub(crate) open spec fn ordinary_field_blank_advance_start(a: ModeMachine, fields: usize) -> bool {
    let source = a.slots[0].value;
    &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 28, base: 0, depth: 4 })
    &&& a.vm.stack.len() == 0 && a.slots.len() == 7 && a.slots[3].value <= 1
    &&& a.heap.kind() == 0 && a.heap.valid() && a.segment.shaped()
    &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
    &&& a.slots[1].value < a.slots[2].value <= a.heap.words()[source as int]@.len() <= 524288
}

spec fn ordinary_field_local_visit(
    fs: Seq<Function>, bytes: Seq<u8>, visit: Seq<ModeMachine>,
) -> bool {
    &&& forall |i: int| 0 <= i < visit.len()-1 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
    &&& forall |i: int| 0 <= i < visit.len()-1 ==> ({
        let point = #[trigger] visit[i];
        &&& point.callers == visit[0].callers
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    })
}

pub(crate) open spec fn ordinary_field_blank_advance_record(
    a: ModeMachine, add: OrdinarySpaceReceipt, eq: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> bool {
    &&& ordinary_space_numeric(a.segment, 0, a.slots[1], expansion::lit(1), add)
    &&& add.1.0.value as int == a.slots[1].value as int + 1
    &&& ordinary_space_numeric(add.2, 10, add.1.0, a.slots[2], eq)
    &&& eq.1.0.value == (add.1.0.value == a.slots[2].value) as u64
    &&& branch.2.shaped()
    &&& expansion::transition(&eq.2, &branch.2, expansion::Expansion::Condition(eq.1.0),
        Ok((branch.0, Some(branch.1))))
}

#[verifier::spinoff_prover]
proof fn ordinary_field_blank_advance_step(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>, add: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX, ordinary_field_blank_advance_start(a, fields),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        steps.len() == 9 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            && steps[2].1 + 6 == a.vm.fuel && steps[3].1 + 7 == a.vm.fuel
            && steps[2].0 == seq![add.1.0.value],
        ordinary_space_numeric(a.segment, 0, a.slots[1], expansion::lit(1), add),
        add.1.0.value as int == a.slots[1].value as int + 1,
    ensures ordinary_field_local_visit(fs, bytes, visit), visit.len() == 7 && visit[0] == a,
        ({
            let b = visit.last();
            &&& b == (ModeMachine { vm: b.vm, segment: add.2, slots: a.slots.update(1, add.1.0), ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 2, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel + 7 == a.vm.fuel
        }),
{
    ordinary_field_blank_advance_code(fs, parse, line, fields, row);
    let (x, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 1, steps[0].1 as usize);
    let y = ordinary_parse_push(fs, bytes, x, heaps, 1, steps[1].1 as usize);
    assert(y.vm.stack =~= seq![a.slots[1], arg(1)]);
    assert((a.slots[1].value as int+1) % 0x10000000000000000 == a.slots[1].value as int + 1);
    let added = ordinary_parse_recorded_numeric(fs, bytes, y, heaps, 0, steps[2], add.2, (add.0, add.1));
    let (stored, _) = ordinary_parse_init_store(fs, bytes, added, heaps, 1, steps[3].1 as usize);
    let tail = ordinary_field_zero_jump(fs, bytes, stored, heaps, 82);
    let head = ordinary_field_zero_jump(fs, bytes, tail, heaps, 2);
    let visit = seq![a, x, y, added, stored, tail, head];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == added);
        assert(visit[4] == stored && visit[5] == tail && visit[6] == head);
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let point = #[trigger] visit[i];
        &&& point.callers == visit[0].callers
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == added);
        assert(visit[4] == stored && visit[5] == tail);
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_field_blank_advance_guard(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>,
    eq: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == fields && a.vm.frame.pc == 2 && a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.slots.len() == 7 && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        steps.len() == 9 && steps[4].1 + 1 == a.vm.fuel && steps[5].1 + 2 == a.vm.fuel
            && steps[6].1 + 3 == a.vm.fuel && steps[7].1 + 7 == a.vm.fuel && steps[8].1 + 8 == a.vm.fuel
            && steps[7].0 == seq![eq.1.0.value],
        ordinary_space_numeric(a.segment, 10, a.slots[1], a.slots[2], eq),
        eq.1.0.value == (a.slots[1].value == a.slots[2].value) as u64,
        branch.2.shaped(),
        expansion::transition(&eq.2, &branch.2, expansion::Expansion::Condition(eq.1.0),
            Ok((branch.0, Some(branch.1)))),
    ensures ordinary_field_local_visit(fs, bytes, visit) && visit[0] == a,
        ({
            let done = a.slots[1].value == a.slots[2].value;
            let b = visit.last();
            &&& visit.len() == if done { 7nat } else { 6nat }
            &&& b == (ModeMachine { vm: b.vm, segment: branch.2, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if done { 83 } else { 9 }, ..a.vm.frame })
            &&& b.vm.stack.len() == 0 && b.vm.fuel + 8 == a.vm.fuel
        }),
{
    ordinary_field_blank_advance_code(fs, parse, line, fields, row);
    let head = ordinary_parse_guard_loop(fs, bytes, a, heaps, steps[4].1 as usize);
    let (x, _) = ordinary_launch_tail_get(fs, bytes, head, heaps, 1, steps[5].1 as usize);
    let (y, _) = ordinary_launch_tail_get(fs, bytes, x, heaps, 2, steps[6].1 as usize);
    assert(y.vm.stack =~= seq![a.slots[1], a.slots[2]]);
    let equal = ordinary_parse_recorded_numeric(fs, bytes, y, heaps, 10, steps[7], eq.2, (eq.0, eq.1));
    let taken = ordinary_parse_recorded_if(fs, bytes, equal, heaps, 9, steps[8].1 as usize,
        branch.2, (branch.0, branch.1));
    let done = a.slots[1].value == a.slots[2].value;
    let last = if done { ordinary_line_break(fs, bytes, taken, heaps, 83) } else { taken };
    let visit = if done { seq![a, head, x, y, equal, taken, last] } else { seq![a, head, x, y, equal, taken] };
    assert forall |i: int| 0 <= i < visit.len()-1 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == head && visit[2] == x && visit[3] == y);
        assert(visit[4] == equal && visit[5] == taken);
        if i == 5 { assert(visit[6] == last); }
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies ({
        let point = #[trigger] visit[i];
        &&& point.callers == visit[0].callers
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == head && visit[2] == x && visit[3] == y);
        assert(visit[4] == equal && visit[5] == taken);
        if i == 5 { assert(done && taken.vm.frame.pc == 7); }
    }
    visit
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_blank_advance_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    add: OrdinarySpaceReceipt, eq: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_field_blank_advance_start(w.last(), fields),
        ordinary_field_blank_advance_record(w.last(), add, eq, branch),
        ({
            let fuel = w.last().vm.fuel;
            &&& steps.len() == 9
            &&& steps[0].1+1 == fuel && steps[1].1+2 == fuel && steps[2].1+6 == fuel && steps[3].1+7 == fuel
            &&& steps[4].1+8 == fuel && steps[5].1+9 == fuel && steps[6].1+10 == fuel
            &&& steps[7].1+14 == fuel && steps[8].1+15 == fuel
            &&& steps[2].0 == seq![add.1.0.value] && steps[7].0 == seq![eq.1.0.value]
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let done = add.1.0.value == a.slots[2].value;
        &&& turns.len() == w.len() + (if done { 12nat } else { 11nat })
        &&& answers.len()+1 == turns.len()
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.seg.last() == branch.2
        &&& forall |i: int| w.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
        &&& b == (ModeMachine { vm: b.vm, segment: branch.2, slots: a.slots.update(1, add.1.0), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if done { 83 } else { 9 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel + 15 == a.vm.fuel
        &&& !done ==> ordinary_field_read_start(b, fields)
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let heaps = path.v.last().heaps;
    let advance = ordinary_field_blank_advance_step(fs, bytes, parse, line, fields, row, a, heaps, steps, add);
    let guard = ordinary_field_blank_advance_guard(fs, bytes, parse, line, fields, row, advance.last(),
        heaps, steps, eq, branch);
    let visit = advance.take(6) + guard;
    let b = guard.last();
    assert(visit.len() == 6 + guard.len());
    assert(visit[6] == advance[6] && visit.last() == b);
    assert forall |i: int| 0 <= i < visit.len()-1 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i < 6 {
            assert(visit[i] == advance[i] && visit[i+1] == advance[i+1]);
            assert(mode_turn(fs, bytes, advance[i], advance[i+1], moved()));
        } else {
            let k = i - 6;
            assert(0 <= k < guard.len()-1);
            assert(visit[i] == guard[k] && visit[i+1] == guard[k+1]);
            assert(mode_turn(fs, bytes, guard[k], guard[k+1], moved()));
        }
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies ({
        let point = #[trigger] visit[i];
        &&& point.callers == visit[0].callers
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        if i < 6 { assert(visit[i] == advance[i]); }
        else { assert(visit[i] == guard[i-6]); }
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].id < fs.len());
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let j = turns.len()-1;
    assert(turns[j] == visit.last() && turns.last() == b);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j);
    assert(extended.seg.last() == extended.seg[j]);
    (turns, answers, extended)
}

pub(crate) open spec fn ordinary_field_blank_prefix_at(c: Seq<crate::procedure::Instruction>, pc: int) -> bool {
    &&& 0 <= pc && pc+4 < c.len()
    &&& c[pc].kind == Kind::Local(Local::Get(5))
    &&& c[pc+1].kind == Kind::Local(Local::Push(12))
    &&& c[pc+2].kind == Kind::Op(10) && c[pc+3].kind == Kind::Op(8)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_mask_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85
        &&& crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& ordinary_field_blank_prefix_at(c, 48)
        &&& c[48].depth == 1 && c[49].depth == 2 && c[50].depth == 3 && c[51].depth == 2
    }),
{
    ordinary_field_space_site_code(fs, parse, line, fields, row, 46);
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::numeric_row(10);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 48, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 49, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 50, false, 2, 1);
}

pub(crate) open spec fn ordinary_field_blank_prefix_record(
    segment: ReplaySegment, byte: ReplayWord, space: ReplayWord,
    eq: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt,
) -> bool {
    &&& ordinary_space_numeric(segment, 10, byte, expansion::lit(12), eq)
    &&& ordinary_space_numeric(eq.2, 8, space, eq.1.0, or)
}

pub(crate) open spec fn ordinary_field_blank_record(
    a: ModeMachine, byte: ReplayWord, space: ReplayWord,
    eq: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt, taken: OrdinarySpaceReceipt,
) -> bool {
    &&& ordinary_field_blank_prefix_record(a.segment, byte, space, eq, or)
    &&& taken.2.shaped()
    &&& expansion::transition(&or.2, &taken.2, expansion::Expansion::Condition(or.1.0),
        Ok((taken.0, Some(taken.1))))
}

pub(crate) proof fn ordinary_field_blank_mask(byte: u64)
    ensures ({
        let space = byte == 32 || byte == 9 || byte == 10 || byte == 13;
        ((space as u64) | (byte == 12) as u64) == ((space || byte == 12) as u64)
    }),
{
    mask_facts(byte);
}

// Both mask sites use the saved byte and the original word returned by f4.
#[verifier::spinoff_prover]
proof fn ordinary_field_blank_prefix_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    byte: ReplayWord, space: ReplayWord, measured: Seq<(Seq<u64>, u64)>,
    eq: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires a.id < fs.len() && a.vm.frame.base == 0 && a.slots.len() == 7,
        ({
            let c = fs[a.id as int].code@;
            let pc = a.vm.frame.pc as int;
            &&& c.len() <= usize::MAX && ordinary_field_blank_prefix_at(c, pc)
            &&& c[pc].depth == 1 && c[pc+1].depth == 2 && c[pc+2].depth == 3 && c[pc+3].depth == 2
        }),
        a.slots[5] == byte && a.vm.stack == seq![space] && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ordinary_space_measured(values(a.vm.stack), a.vm.fuel as int, byte.value, 12, true, measured),
        ordinary_field_blank_prefix_record(a.segment, byte, space, eq, or),
    ensures ({
        let b = visit[4];
        &&& visit.len() == 5 && visit[0] == a
        &&& forall |i: int| 0 <= i < 4 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i <= 4 ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
        })
        &&& visit[1].vm.stack == seq![space, byte] && visit[1].segment == a.segment
        &&& visit[2].vm.stack == seq![space, byte, expansion::lit(12)] && visit[2].segment == a.segment
        &&& visit[3].vm.stack == seq![space, eq.1.0] && visit[3].segment == eq.2
        &&& b.vm.stack == seq![or.1.0] && b.segment == or.2
        &&& b.vm.fuel + 10 == a.vm.fuel && b.vm.fuel == measured[3].1
    }),
{
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 5, measured[0].1 as usize);
    let args = ordinary_parse_push(fs, bytes, loaded, heaps, 12, measured[1].1 as usize);
    assert(args.vm.stack =~= seq![space, byte, arg(12)]);
    assert(args.vm.stack.take(1) =~= seq![space]);
    assert(measured[2].0.take(1) =~= values(args.vm.stack.take(1)));
    let compared = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 10, measured[2], eq.2, (eq.0, eq.1));
    assert(compared.vm.stack =~= seq![space, eq.1.0]);
    assert(measured[3].0.take(0) =~= values(compared.vm.stack.take(0)));
    let test = ordinary_parse_recorded_binary(fs, bytes, compared, heaps, 8, measured[3], or.2, (or.0, or.1));
    assert(test.vm.stack =~= seq![or.1.0]);
    let visit = seq![a, loaded, args, compared, test];
    assert forall |i: int| 0 <= i < 4 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    assert forall |i: int| 0 <= i <= 4 implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    visit
}

// After the shared mask, the outer check also consumes its result in If.
#[verifier::spinoff_prover]
proof fn ordinary_field_blank_turns(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, byte: ReplayWord, space: ReplayWord,
    measured: Seq<(Seq<u64>, u64)>, fuel: u64,
    eq: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt, taken: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 23, base: 0, depth: 4 }),
        a.slots.len() == 7 && a.slots[5] == byte && a.vm.stack == seq![space],
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ordinary_space_measured(values(a.vm.stack), a.vm.fuel as int, byte.value, 12, true, measured),
        fuel + 1 == measured[3].1,
        ordinary_field_blank_record(a, byte, space, eq, or, taken),
    ensures ({
        let b = visit[5];
        &&& visit.len() == 6 && visit[0] == a
        &&& forall |i: int| 0 <= i < 5 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 5 ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (23+i) as usize, ..a.vm.frame })
        })
        &&& visit[1].vm.stack == seq![space, byte]
        &&& visit[2].vm.stack == seq![space, byte, expansion::lit(12)]
        &&& visit[3].vm.stack == seq![space, eq.1.0] && visit[3].segment == eq.2
        &&& visit[4].vm.stack == seq![or.1.0] && visit[4].segment == or.2
        &&& visit[4].vm.fuel + 10 == a.vm.fuel && visit[4].vm.fuel == measured[3].1
        &&& b == (ModeMachine { vm: b.vm, segment: taken.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if or.1.0.value != 0 { 28usize } else { 33usize }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 11 == a.vm.fuel
    }),
{
    ordinary_field_blank_code(fs, parse, line, fields, row);
    let prefix = ordinary_field_blank_prefix_turns(fs, bytes, a, heaps, byte, space, measured, eq, or);
    let test = prefix[4];
    let b = ordinary_parse_recorded_if(fs, bytes, test, heaps, 33, fuel as usize, taken.2, (taken.0, taken.1));
    let visit = prefix.push(b);
    assert forall |i: int| 0 <= i < 5 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i < 4 { assert(visit[i] == prefix[i] && visit[i+1] == prefix[i+1]); }
        else { assert(i == 4 && visit[4] == test && visit[5] == b); }
    }
    assert forall |i: int| 0 <= i < 5 implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (23+i) as usize, ..a.vm.frame })
    }) by {
        assert(visit[i] == prefix[i]);
    }
    visit
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_blank_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, byte: ReplayWord, space: ReplayWord,
    measured: Seq<(Seq<u64>, u64)>, fuel: u64,
    eq: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt, taken: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 23, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[5] == byte && a.vm.stack == seq![space]
            &&& ordinary_space_measured(values(a.vm.stack), a.vm.fuel as int, byte.value, 12, true, measured)
            &&& fuel + 1 == measured[3].1
            &&& ordinary_field_blank_record(a, byte, space, eq, or, taken)
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        let seg = extended.seg;
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && seg.take(w.len() as int) == path.seg
        &&& v.last().callers == path.v.last().callers && v.last().heaps == path.v.last().heaps
        &&& forall |i: int| 0 <= i < 5 ==> ({
            let x = #[trigger] turns[j+i];
            &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (23+i) as usize, ..a.vm.frame })
        })
        &&& b == (ModeMachine { vm: b.vm, segment: taken.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if or.1.0.value != 0 { 28usize } else { 33usize }, ..a.vm.frame })
        &&& turns[j+1].vm.stack == seq![space, byte] && turns[j+2].vm.stack == seq![space, byte, expansion::lit(12)]
        &&& turns[j+3].vm.stack == seq![space, eq.1.0] && seg[j+3] == eq.2
        &&& turns[j+4].vm.stack == seq![or.1.0] && seg[j+4] == or.2
        &&& seg.last() == taken.2 && seg[j+2] == a.segment
        &&& turns[j+4].vm.fuel + 10 == a.vm.fuel && b.vm.fuel + 11 == a.vm.fuel
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], seg[j+2], seg[j+3])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+3], v[j+4], seg[j+3], seg[j+4])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+4], v[j+5], seg[j+4], seg[j+5])
        &&& ordinary_field_blank_edges(fs, fields, v, j)
    }),
{
    ordinary_field_blank_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    let a = w.last();
    let j = w.len()-1;
    let visit = ordinary_field_blank_turns(fs, bytes, parse, line, fields, row, a, path.v.last().heaps,
        byte, space, measured, fuel, eq, or, taken);
    assert forall |i: int| 0 <= i < 5 implies (#[trigger] visit[i]).callers == visit[0].callers by {}
    assert forall |i: int| 0 <= i < 5 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(visit.last() == visit[5]);
    assert forall |i: int| 0 <= i < 5 implies ({
        let x = #[trigger] turns[j+i];
        &&& x.id == fields && x.vm.frame.pc == 23+i
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (23+i) as usize, ..a.vm.frame })
    }) by { assert(turns[j+i] == visit[i]); }
    assert forall |i: int| 0 <= i <= 5 implies (#[trigger] turns[j+i]) == visit[i] by {}
    assert(turns.last() == visit[5]);
    assert(turns.last().callers == turns[j].callers && turns.last().slots == turns[j].slots);
    assert(turns.last().id == fields);
    ordinary_field_blank_projection(fs, bytes, turns, extended, path, j, fields);
    (turns, answers, extended)
}

pub(crate) open spec fn ordinary_field_blank_prefix_edges(
    fs: Seq<Function>, fields: usize, v: Seq<RowPoint>, j: int,
) -> bool {
    &&& parse_local(fs, fields, v[j].active.vm, v[j+1].active.vm, v[j].active.slots, v[j].active.slots)
    &&& parse_local(fs, fields, v[j+1].active.vm, v[j+2].active.vm, v[j].active.slots, v[j].active.slots)
    &&& blank_op(fs, fields, v[j+2].active.vm, v[j+3].active.vm)
    &&& blank_op(fs, fields, v[j+3].active.vm, v[j+4].active.vm)
}

pub(crate) open spec fn ordinary_field_blank_edges(
    fs: Seq<Function>, fields: usize, v: Seq<RowPoint>, j: int,
) -> bool {
    &&& ordinary_field_blank_prefix_edges(fs, fields, v, j)
    &&& step_result::<()>(fs, fields as int, v[j+4].active.vm, v[j+5].active.vm, Ok(ReplayProgress::Moved))
    &&& v[j+5].active.id == fields && v[j+5].active.slots == v[j].active.slots
    &&& v[j+5].heaps == v[j].heaps && v[j+5].callers == v[j].callers
}

proof fn ordinary_field_blank_edge_at(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, s: Seq<ReplaySegment>, i: int,
)
    requires RowTrace::ordinary_edges(fs, bytes, v, s), 0 <= i < v.len()-1,
    ensures RowTrace::ordinary_operation(fs, bytes, v[i], v[i+1], s[i], s[i+1]),
{
}

// Project the two nonrecording loads and the two adjacent numeric records.
#[verifier::spinoff_prover]
proof fn ordinary_field_blank_prefix_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int, fields: usize, pc: int,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        120 <= j && j+4 < w.len() == path.v.len() && fields < fs.len(),
        ordinary_field_blank_prefix_at(fs[fields as int].code@, pc),
        forall |i: int| j <= i < j+4 ==> ({
            let x = #[trigger] w[i];
            &&& x.id == fields && x.vm.frame.pc == pc+i-j && x.slots == w[j].slots
        }),
    ensures ({
        let v = path.v;
        let s = path.seg;
        &&& ordinary_field_blank_prefix_edges(fs, fields, v, j)
        &&& v[j+4].heaps == v[j].heaps
        &&& s.len() == v.len() && s[j+2] == w[j].segment
        &&& s[j+3] == w[j+3].segment && s[j+4] == w[j+4].segment
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+3], v[j+4], s[j+3], s[j+4])
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let s = path.seg;
    assert forall |i: int| j <= i < j+4 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(w[i].id == fields && w[i].vm.frame.pc == pc+i-j);
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(i == j || i == j+1 || i == j+2 || i == j+3);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+4);
    ordinary_line_project_record_at(fs, bytes, w, path, j);
    ordinary_line_project_record_at(fs, bytes, w, path, j+3);
    ordinary_line_project_record_at(fs, bytes, w, path, j+4);
    assert(v[j+1] == w[j+1].launch_point(v[j+1].heaps));
    assert(v[j+2] == w[j+2].launch_point(v[j+2].heaps));
    assert(v[j+1].active.slots == v[j].active.slots && v[j+2].active.slots == v[j].active.slots);
    ordinary_field_blank_edge_at(fs, bytes, v, s, j);
    ordinary_field_blank_edge_at(fs, bytes, v, s, j+1);
    assert(v[j].active.kind(fs) is Local && v[j+1].active.kind(fs) is Local);
    assert(s[j] == s[j+1] && s[j+1] == s[j+2]);
    ordinary_field_blank_edge_at(fs, bytes, v, s, j+2);
    ordinary_field_blank_edge_at(fs, bytes, v, s, j+3);
    ordinary_field_blank_prefix_contract(fs, bytes, path, j, fields);
}

// Recover the exact records for the old FieldSpace numeric and FieldBlank
// dispatch contracts without replaying or allocating another field buffer.
#[verifier::spinoff_prover]
proof fn ordinary_field_blank_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, before: DrivePath,
    j: int, fields: usize,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), path.follows(before),
        120 <= j && j+6 == w.len() == path.v.len() && before.v.len() == j+1,
        w.last().callers == w[j].callers && w.last().slots == w[j].slots && w.last().id == fields,
        fields < fs.len() && 27 < fs[fields as int].code@.len(),
        ({
            let code = fs[fields as int].code@;
            &&& code[23].kind == Kind::Local(Local::Get(5)) && code[24].kind == Kind::Local(Local::Push(12))
            &&& code[25].kind == Kind::Op(10) && code[26].kind == Kind::Op(8) && code[27].kind == Kind::If(33)
        }),
        forall |i: int| 0 <= i < 5 ==> ({
            let x = #[trigger] w[j+i];
            &&& x.id == fields && x.vm.frame.pc == 23+i && x.slots == w[j].slots
        }),
    ensures ({
        let v = path.v;
        let s = path.seg;
        &&& v.last().heaps == before.v.last().heaps && v.last().callers == before.v.last().callers
        &&& s.len() == v.len() && s[j+2] == w[j].segment
        &&& s[j+3] == w[j+3].segment && s[j+4] == w[j+4].segment && s.last() == w.last().segment
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+3], v[j+4], s[j+3], s[j+4])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+4], v[j+5], s[j+4], s[j+5])
        &&& ordinary_field_blank_edges(fs, fields, v, j)
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let s = path.seg;
    assert(v[j] == before.v.last() && v[j+5] == v.last());
    assert(w[j+5] == w.last() && s[j+5] == s.last());
    assert(v[j] == w[j].launch_point(v[j].heaps));
    assert(v[j+5] == w.last().launch_point(v[j+5].heaps));
    assert(v[j].callers =~= v.last().callers);
    assert(v.last().active.id == fields && v.last().active.slots == v[j].active.slots);
    assert forall |i: int| j <= i < j+4 implies ({
        let x = #[trigger] w[i];
        &&& x.id == fields && x.vm.frame.pc == 23+i-j && x.slots == w[j].slots
    }) by {
        assert(w[i] == w[j+(i-j)]);
    }
    ordinary_field_blank_prefix_projection(fs, bytes, w, path, j, fields, 23);
    assert forall |i: int| j+4 <= i < j+5 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(i == j+4);
        assert(w[i].id == fields && w[i].vm.frame.pc == 23+i-j);
        assert(v[i] == w[i].launch_point(v[i].heaps));
    }
    ordinary_parse_count_history(fs, bytes, v, j+4, j+5);
    ordinary_line_project_record_at(fs, bytes, w, path, j+5);
    ordinary_field_blank_edge_at(fs, bytes, v, s, j+4);
    ordinary_parse_guard_edge(fs, bytes, v, j+4);
    assert(step_result::<()>(fs, fields as int, v[j+4].active.vm, v[j+5].active.vm, Ok(ReplayProgress::Moved)));
}

#[verifier::spinoff_prover]
proof fn ordinary_field_blank_prefix_contract(
    fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, j: int, fields: usize,
)
    requires ({
        let v = path.v;
        &&& 0 <= j && j+4 < v.len() && vm_prefix(fs, bytes, v) && RowTrace::ordinary_edges(fs, bytes, v, path.seg)
        &&& v[j].active.id == fields && v[j+1].active.id == fields
        &&& v[j].active.kind(fs) is Local && v[j+1].active.kind(fs) is Local
        &&& v[j+2].active.id == fields && v[j+3].active.id == fields
        &&& v[j+2].active.kind(fs) == Kind::Op(10) && v[j+3].active.kind(fs) == Kind::Op(8)
        &&& v[j+1].active.slots == v[j].active.slots && v[j+2].active.slots == v[j].active.slots
    }),
    ensures ordinary_field_blank_prefix_edges(fs, fields, path.v, j),
{
    let v = path.v;
    let s = path.seg;
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_edge(fs, bytes, v, j+2);
    ordinary_parse_guard_edge(fs, bytes, v, j+3);
    v[j].launch_vm_data(fs, bytes, v[j+1]);
    v[j+1].launch_vm_data(fs, bytes, v[j+2]);
    reveal(string_local);
    RowTrace::ordinary_operation_on(fs, bytes, v, s, j+2);
    RowTrace::ordinary_operation_on(fs, bytes, v, s, j+3);
    assert(exists |a: &ReplaySegment, b: &ReplaySegment| #[trigger]
        record_result(Kind::Op(10), v[j+2].active.vm, v[j+3].active.vm, a, b)) by {
        assert(record_result(Kind::Op(10), v[j+2].active.vm, v[j+3].active.vm, &s[j+2], &s[j+3]));
    }
    assert(exists |a: &ReplaySegment, b: &ReplaySegment| #[trigger]
        record_result(Kind::Op(8), v[j+3].active.vm, v[j+4].active.vm, a, b)) by {
        assert(record_result(Kind::Op(8), v[j+3].active.vm, v[j+4].active.vm, &s[j+3], &s[j+4]));
    }
    RowTrace::launch_vm_numeric(fs, bytes, v[j+2], v[j+3], 10);
    RowTrace::launch_vm_numeric(fs, bytes, v[j+3], v[j+4], 8);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_body_entry_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85
        &&& crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c[33].kind == Kind::Local(Local::Get(1)) && c[33].depth == 0
        &&& c[34].kind == Kind::Local(Local::Set(6)) && c[34].depth == 1
        &&& c[35].kind == Kind::Loop && c[35].depth == 0
    }),
{
    ordinary_field_blank_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 33, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 34, false, 1, 0);
}

// The three entry edges form the store, head and first inner-loop point
// used by FieldBody::steps.
pub(crate) open spec fn ordinary_field_body_entry_edges(
    fs: Seq<Function>, fields: usize, v: Seq<RowPoint>, j: int,
) -> bool {
    let a = v[j].active;
    let store = v[j+1].active;
    let head = v[j+2].active;
    let next = v[j+3].active;
    &&& parse_local(fs, fields, a.vm, store.vm, a.slots, a.slots)
    &&& parse_local(fs, fields, store.vm, head.vm, a.slots, next.slots)
    &&& step_result::<()>(fs, fields as int, head.vm, next.vm, Ok(ReplayProgress::Moved))
    &&& next.id == fields && v[j+3].heaps == v[j].heaps && v[j+3].callers == v[j].callers
}

#[verifier::spinoff_prover]
proof fn ordinary_field_body_entry_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int, fields: usize,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), 120 <= j && j+4 == w.len() == path.v.len(),
        fields < fs.len() && 36 < fs[fields as int].code@.len(),
        ({
            let c = fs[fields as int].code@;
            &&& c[33].kind == Kind::Local(Local::Get(1)) && c[34].kind == Kind::Local(Local::Set(6))
            &&& c[35].kind == Kind::Loop
        }),
        forall |i: int| j <= i <= j+3 ==> ({
            let x = #[trigger] w[i];
            &&& x.id == fields && x.vm.frame.pc == 33+i-j
            &&& x.callers == w[j].callers && x.segment == w[j].segment
        }),
        w[j+1].slots == w[j].slots && w[j+2].slots == w[j+3].slots,
    ensures ordinary_field_body_entry_edges(fs, fields, path.v, j),
        path.seg[j] == w[j].segment && path.seg.last() == w[j].segment,
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    assert forall |i: int| j <= i < j+3 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(w[i].id == fields && w[i].vm.frame.pc == 33+i-j);
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(i-j == 0 || i-j == 1 || i-j == 2);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+3);
    ordinary_line_project_record_at(fs, bytes, w, path, j);
    ordinary_line_project_record_at(fs, bytes, w, path, j+1);
    ordinary_line_project_record_at(fs, bytes, w, path, j+2);
    ordinary_line_project_record_at(fs, bytes, w, path, j+3);
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_edge(fs, bytes, v, j+2);
    assert(v[j].active.kind(fs) is Local && v[j+1].active.kind(fs) is Local);
    assert(v[j+2].active.kind(fs) == Kind::Loop);
    v[j].launch_vm_data(fs, bytes, v[j+1]);
    v[j+1].launch_vm_data(fs, bytes, v[j+2]);
    reveal(string_local);
    assert(v[j+3].callers =~= v[j].callers);
    assert(path.seg.last() == path.seg[j+3]);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_body_entry_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, saved: u64, fuel: (u64, u64, u64),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path), ({
            let a = w.last();
            &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 33, base: 0, depth: 4 })
            &&& a.vm.stack.len() == 0 && a.slots.len() == 7 && saved == a.slots[1].value
            &&& fuel.0 + 1 == a.vm.fuel && fuel.1 + 2 == a.vm.fuel && fuel.2 + 3 == a.vm.fuel
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        &&& turns.len() == w.len()+3 && answers.len() == o.len()+3
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
        &&& ordinary_field_body_entry_edges(fs, fields, v, j) && extended.seg.last() == a.segment
        &&& turns[j+1].vm.frame.pc == 34 && turns[j+1].vm.stack == seq![a.slots[1]]
        &&& turns[j+2].vm.frame.pc == 35 && turns[j+2].vm.stack.len() == 0
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(6, a.slots[1]), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 36, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel.2 && b.vm.fuel + 3 == a.vm.fuel
    }),
{
    ordinary_field_body_entry_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    let a = w.last();
    let h = path.v.last().heaps;
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, a, h, 1, fuel.0 as usize);
    let (stored, _) = ordinary_parse_init_store(fs, bytes, loaded, h, 6, fuel.1 as usize);
    let b = ordinary_parse_guard_loop(fs, bytes, stored, h, fuel.2 as usize);
    let visit = seq![a, loaded, stored, b];
    assert forall |i: int| 0 <= i < 3 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert forall |i: int| 0 <= i < 3 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert forall |i: int| 0 <= i < 3 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    let j = w.len()-1;
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i <= j+3 implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == 33+i-j && x.callers == turns[j].callers
        &&& x.segment == turns[j].segment
    }) by {
        assert(turns[i] == visit[i-j]);
        assert(i == j || i == j+1 || i == j+2 || i == j+3);
    }
    assert(turns[j+1] == loaded && turns[j+2] == stored && turns.last() == b && turns[j+3] == b);
    ordinary_field_body_entry_projection(fs, bytes, turns, extended, j, fields);
    assert(extended.v[j] == path.v.last() && turns[j] == a);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_guard_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85
        &&& crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c[36].kind == Kind::Local(Local::Get(1)) && c[36].depth == 0
        &&& c[37].kind == Kind::Local(Local::Get(2)) && c[37].depth == 1
        &&& c[38].kind == Kind::Op(10) && c[38].depth == 2
        &&& c[39].kind == Kind::If(42) && c[39].depth == 1
        &&& c[40].kind == Kind::Break(66) && c[40].depth == 0
        &&& c[42].depth == 0 && c[66].depth == 0
    }),
{
    ordinary_field_body_entry_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::numeric_row(10);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 35, false, 0, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 36, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 37, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 38, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 39, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 39, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 40, false, 0, 0);
}

pub(crate) open spec fn ordinary_field_inner_guard_measured(
    a: ModeMachine, s: Seq<(Seq<u64>, u64)>, fuel: u64,
) -> bool {
    let cursor = a.slots[1].value;
    let stop = a.slots[2].value;
    &&& s.len() == 3
    &&& s[0].0 == seq![cursor] && s[0].1 + 1 == a.vm.fuel
    &&& s[1].0 == seq![cursor, stop] && s[1].1 + 2 == a.vm.fuel
    &&& s[2].0 == seq![(cursor == stop) as u64] && s[2].1 + 6 == a.vm.fuel
    &&& fuel + 1 == s[2].1
}

pub(crate) open spec fn ordinary_field_inner_guard_record(
    a: ModeMachine, eq: OrdinarySpaceReceipt, condition: OrdinarySpaceReceipt,
) -> bool {
    &&& ordinary_space_numeric(a.segment, 10, a.slots[1], a.slots[2], eq)
    &&& condition.2.shaped()
    &&& expansion::transition(&eq.2, &condition.2, expansion::Expansion::Condition(eq.1.0),
        Ok((condition.0, Some(condition.1))))
}

#[verifier::spinoff_prover]
proof fn ordinary_field_guard_turns(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, s: Seq<(Seq<u64>, u64)>, fuel: u64,
    eq: OrdinarySpaceReceipt, condition: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        a.id == fields && a.vm.frame.base == 0 && a.vm.frame.depth == 4,
        a.vm.frame.pc == 3 || a.vm.frame.pc == 36,
        a.vm.frame.pc == 3 ==> fs[parse as int].code@.len() <= usize::MAX,
        a.slots.len() == 7 && a.vm.stack.len() == 0 && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ordinary_field_inner_guard_measured(a, s, fuel), ordinary_field_inner_guard_record(a, eq, condition),
    ensures ({
        let equal = a.slots[1].value == a.slots[2].value;
        let n = if equal { 5int } else { 4int };
        let b = visit[n];
        &&& visit.len() == n+1 && visit[0] == a
        &&& forall |i: int| 0 <= i < n ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < n ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
        })
        &&& visit[1].vm.stack == seq![a.slots[1]] && visit[2].vm.stack == seq![a.slots[1], a.slots[2]]
        &&& visit[2].segment == a.segment && visit[3].segment == eq.2 && visit[3].vm.stack == seq![eq.1.0]
        &&& eq.1.0.value == equal as u64 && visit[4].segment == condition.2
        &&& b == (ModeMachine { vm: b.vm, segment: condition.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if a.vm.frame.pc == 3 { if equal { 83 } else { 9 } } else { if equal { 66 } else { 42 } },
            ..a.vm.frame
        })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 7 == a.vm.fuel
    }),
{
    let outer = a.vm.frame.pc == 3;
    if outer { ordinary_field_blank_advance_code(fs, parse, line, fields, row); }
    else { ordinary_field_inner_guard_code(fs, parse, line, fields, row); }
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 1, s[0].1 as usize);
    let (args, _) = ordinary_launch_tail_get(fs, bytes, loaded, heaps, 2, s[1].1 as usize);
    assert(args.vm.stack =~= seq![a.slots[1], a.slots[2]]);
    let test = ordinary_parse_recorded_numeric(fs, bytes, args, heaps, 10, s[2], eq.2, (eq.0, eq.1));
    assert(test.vm.stack.last().value == (a.slots[1].value == a.slots[2].value) as u64);
    let next = if outer { 9usize } else { 42 };
    let exit = if outer { 83usize } else { 66 };
    let branch = ordinary_parse_recorded_if(fs, bytes, test, heaps, next, fuel as usize,
        condition.2, (condition.0, condition.1));
    let equal = a.slots[1].value == a.slots[2].value;
    let b = if equal { ordinary_line_break(fs, bytes, branch, heaps, exit) } else { branch };
    let prefix = seq![a, loaded, args, test, branch];
    let visit = if equal { prefix.push(b) } else { prefix };
    assert forall |i: int| 0 <= i < visit.len()-1 implies
        #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        if i == 4 { assert(equal && visit[4] == branch && visit[5] == b); }
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        if i == 4 { assert(equal && visit[4] == branch); }
    }
    visit
}

pub(crate) open spec fn ordinary_field_outer_start(a: ModeMachine, fields: usize) -> bool {
    let source = a.slots[0].value;
    &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 3, base: 0, depth: 4 })
    &&& a.slots.len() == 7 && a.vm.stack.len() == 0 && a.slots[3].value <= 1
    &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
    &&& a.slots[1].value <= a.slots[2].value <= a.heap.words()[source as int]@.len() <= 524288
}

#[verifier::spinoff_prover]
proof fn ordinary_field_outer_guard_history(
    fs: Seq<Function>, bytes: Seq<u8>, turns: Seq<ModeMachine>, path: DrivePath, j: int, fields: usize, end: int,
)
    requires
        mode_zero_parse_prefix(fs, bytes, turns, path), turns.len() == path.v.len(),
        120 <= j < end == path.v.len()-1, end-j == 4 || end-j == 5,
        fields < fs.len(), fs[fields as int].code@.len() == 85,
        ({
            let c = fs[fields as int].code@;
            &&& c[3].kind == Kind::Local(Local::Get(1)) && c[4].kind == Kind::Local(Local::Get(2))
            &&& c[5].kind == Kind::Op(10) && c[6].kind == Kind::If(9) && c[7].kind == Kind::Break(83)
        }),
        forall |i: int| j <= i < end ==> ({
            let a = #[trigger] turns[i];
            a.id == fields && a.vm.frame.pc == 3+i-j
        }),
    ensures path.v.last().heaps == path.v[j].heaps,
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    assert forall |i: int| j <= i < end implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(v[i] == turns[i].launch_point(v[i].heaps));
        assert(turns[i].id == fields && turns[i].vm.frame.pc == 3+i-j);
        assert(i == j || i == j+1 || i == j+2 || i == j+3 || i == j+4);
    }
    ordinary_parse_count_history(fs, bytes, v, j, end);
}

/// The next field starts at the existing PC3, with the original cursor comparison.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_outer_guard_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, measured: Seq<(Seq<u64>, u64)>, fuel: u64,
    eq: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_field_outer_start(w.last(), fields), ordinary_field_inner_guard_measured(w.last(), measured, fuel),
        ordinary_field_inner_guard_record(w.last(), eq, branch),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let done = a.slots[1].value == a.slots[2].value;
        let n = if done { 5int } else { 4int };
        &&& turns.len() == w.len()+n && answers.len() == o.len()+n
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& extended.v.last().heaps == path.v.last().heaps
        &&& b == (ModeMachine { vm: b.vm, segment: branch.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if done { 83 } else { 9 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 7 == a.vm.fuel
        &&& extended.seg.last() == branch.2
        &&& !done ==> ordinary_field_read_start(b, fields)
    }),
{
    ordinary_field_blank_advance_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let done = a.slots[1].value == a.slots[2].value;
    let n = if done { 5int } else { 4int };
    let visit = ordinary_field_guard_turns(fs, bytes, parse, line, fields, row, a, path.v.last().heaps,
        measured, fuel, eq, branch);
    assert forall |i: int| 0 <= i < n implies (#[trigger] visit[i]).callers == a.callers by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 3+i);
    }
    assert forall |i: int| 0 <= i < n implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 3+i);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    let j = w.len()-1;
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i < j+n implies ({
        let x = #[trigger] turns[i];
        x.id == fields && x.vm.frame.pc == 3+i-j
    }) by {
        assert(turns[i] == visit[i-j]);
    }
    ordinary_field_outer_guard_history(fs, bytes, turns, extended, j, fields, j+n);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+n);
    assert(turns.last() == visit[n] && extended.v[j] == path.v.last());
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
proof fn ordinary_field_inner_guard_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    j: int, fields: usize, equal: bool,
) -> (guard: FieldGuard)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let n = if equal { 5int } else { 4int };
            &&& 120 <= j && j+n+1 == w.len() == path.v.len()
            &&& fields < fs.len() && 66 < fs[fields as int].code@.len()
            &&& fs[fields as int].code@[36].kind == Kind::Local(Local::Get(1))
            &&& fs[fields as int].code@[37].kind == Kind::Local(Local::Get(2))
            &&& fs[fields as int].code@[38].kind == Kind::Op(10)
            &&& fs[fields as int].code@[39].kind == Kind::If(42)
            &&& fs[fields as int].code@[40].kind == Kind::Break(66)
            &&& forall |i: int| j <= i < j+n ==> ({
                let x = #[trigger] w[i];
                &&& x.id == fields && x.vm.frame.pc == 36+i-j
                &&& x.slots == w[j].slots && x.callers == w[j].callers
            })
            &&& w.last().id == fields && w.last().slots == w[j].slots && w.last().callers == w[j].callers
            &&& (w[j+3].vm.stack.last().value != 0) == equal
        }),
    ensures ({
        let v = path.v;
        &&& guard.steps(fs, fields, v[j])
        &&& guard.limit == v[j+1].active.vm && guard.compare == v[j+2].active.vm
        &&& guard.test == v[j+3].active.vm
        &&& guard.jump == if equal { Some(v[j+4].active.vm) } else { None }
        &&& guard.next == v.last()
        &&& path.seg[j+2] == w[j+2].segment && path.seg[j+3] == w[j+3].segment
        &&& path.seg[j+4] == w[j+4].segment && path.seg.last() == w.last().segment
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let s = path.seg;
    let n = if equal { 5int } else { 4int };
    assert(v[j+n] == v.last() && w[j+n] == w.last() && s[j+n] == s.last());
    assert forall |i: int| j <= i < j+n implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(w[i].id == fields && w[i].vm.frame.pc == 36+i-j);
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(i == j || i == j+1 || i == j+2 || i == j+3 || i == j+4);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+n);
    ordinary_line_project_record_at(fs, bytes, w, path, j+2);
    ordinary_line_project_record_at(fs, bytes, w, path, j+3);
    ordinary_line_project_record_at(fs, bytes, w, path, j+4);
    ordinary_line_project_record_at(fs, bytes, w, path, j+n);
    assert(v[j] == w[j].launch_point(v[j].heaps));
    assert(v[j+1] == w[j+1].launch_point(v[j+1].heaps));
    assert(v[j+1].active.slots == v[j].active.slots && v[j+2].active.slots == v[j].active.slots);
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_edge(fs, bytes, v, j+2);
    ordinary_parse_guard_edge(fs, bytes, v, j+3);
    v[j].launch_vm_data(fs, bytes, v[j+1]);
    v[j+1].launch_vm_data(fs, bytes, v[j+2]);
    reveal(string_local);
    RowTrace::ordinary_operation_on(fs, bytes, v, s, j+2);
    assert(exists |a: &ReplaySegment, b: &ReplaySegment| #[trigger]
        record_result(Kind::Op(10), v[j+2].active.vm, v[j+3].active.vm, a, b)) by {
        assert(record_result(Kind::Op(10), v[j+2].active.vm, v[j+3].active.vm, &s[j+2], &s[j+3]));
    }
    RowTrace::launch_vm_numeric(fs, bytes, v[j+2], v[j+3], 10);
    assert(step_result::<()>(fs, fields as int, v[j+3].active.vm, v[j+4].active.vm, Ok(ReplayProgress::Moved)));
    if equal {
        ordinary_parse_guard_edge(fs, bytes, v, j+4);
        assert(step_result::<()>(fs, fields as int, v[j+4].active.vm, v[j+5].active.vm, Ok(ReplayProgress::Moved)));
    }
    assert(v.last().active.id == fields && v.last().active.slots == v[j].active.slots);
    assert(v.last().callers == v[j].callers);
    reveal(FieldGuard::steps);
    FieldGuard {
        limit: v[j+1].active.vm, compare: v[j+2].active.vm, test: v[j+3].active.vm,
        jump: if equal { Some(v[j+4].active.vm) } else { None }, next: v.last(),
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_guard_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, s: Seq<(Seq<u64>, u64)>, fuel: u64,
    eq: OrdinarySpaceReceipt, condition: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath, FieldGuard))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 36, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.vm.stack.len() == 0
            &&& ordinary_field_inner_guard_measured(a, s, fuel) && ordinary_field_inner_guard_record(a, eq, condition)
        }),
    ensures ({
        let (turns, answers, extended, guard) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let equal = a.slots[1].value == a.slots[2].value;
        let n = if equal { 5int } else { 4int };
        let v = extended.v;
        &&& turns.len() == w.len()+n && answers.len() == o.len()+n
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& guard.steps(fs, fields, path.v.last()) && guard.next == v.last()
        &&& guard.limit == v[j+1].active.vm && guard.compare == v[j+2].active.vm
        &&& guard.test == v[j+3].active.vm
        &&& guard.limit == turns[j+1].vm && guard.compare == turns[j+2].vm && guard.test == turns[j+3].vm
        &&& guard.jump == if equal { Some(v[j+4].active.vm) } else { None }
        &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
        &&& extended.seg[j+2] == a.segment && extended.seg[j+3] == eq.2
        &&& extended.seg[j+4] == condition.2 && extended.seg.last() == condition.2
        &&& turns[j+1].vm.stack == seq![a.slots[1]]
        &&& turns[j+2].vm.stack == seq![a.slots[1], a.slots[2]]
        &&& turns[j+3].vm.stack == seq![eq.1.0] && eq.1.0.value == equal as u64
        &&& b == (ModeMachine { vm: b.vm, segment: condition.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if equal { 66 } else { 42 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 7 == a.vm.fuel
    }),
{
    ordinary_field_inner_guard_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    let a = w.last();
    let equal = a.slots[1].value == a.slots[2].value;
    let n = if equal { 5int } else { 4int };
    let visit = ordinary_field_guard_turns(fs, bytes, parse, line, fields, row, a, path.v.last().heaps,
        s, fuel, eq, condition);
    assert forall |i: int| 0 <= i < n implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].callers == a.callers);
    }
    assert forall |i: int| 0 <= i < n implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 36+i);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    let j = w.len()-1;
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i < j+n implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == 36+i-j
        &&& x.slots == turns[j].slots && x.callers == turns[j].callers
    }) by {
        assert(turns[i] == visit[i-j]);
    }
    assert(turns[j+1] == visit[1] && turns[j+2] == visit[2] && turns[j+3] == visit[3]);
    assert(turns[j+4] == visit[4] && turns.last() == visit[n]);
    assert(turns[j+3].vm.stack.last() == eq.1.0);
    let guard = ordinary_field_inner_guard_projection(fs, bytes, turns, extended, j, fields, equal);
    reveal(ModeMachine::launch_point);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+1);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+3);
    assert(guard.limit == turns[j+1].vm && guard.compare == turns[j+2].vm && guard.test == turns[j+3].vm);
    assert(extended.v[j] == path.v.last());
    reveal(FieldGuard::steps);
    (turns, answers, extended, guard)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_mask_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, byte: ReplayWord, space: ReplayWord,
    measured: Seq<(Seq<u64>, u64)>, eq: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 48, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.slots[5] == byte && a.vm.stack == seq![space]
            &&& ordinary_space_measured(values(a.vm.stack), a.vm.fuel as int, byte.value, 12, true, measured)
            &&& ordinary_field_blank_prefix_record(a.segment, byte, space, eq, or)
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        let s = extended.seg;
        &&& turns.len() == w.len()+4 && answers.len() == o.len()+4
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && s.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && s.take(path.seg.len() as int) == path.seg
        &&& ordinary_field_blank_prefix_edges(fs, fields, v, j)
        &&& forall |i: int| j <= i <= j+4 ==> ({
            let p = #[trigger] turns[i];
            p.id == fields && p.vm.frame.pc == 48+i-j && p.slots == a.slots
        })
        &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
        &&& turns[j+1].vm.stack == seq![space, byte]
        &&& turns[j+2].vm.stack == seq![space, byte, expansion::lit(12)]
        &&& turns[j+3].vm.stack == seq![space, eq.1.0]
        &&& b == (ModeMachine { vm: b.vm, segment: or.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 52, ..a.vm.frame })
        &&& b.vm.stack == seq![or.1.0] && b.vm.fuel == measured[3].1 && b.vm.fuel + 10 == a.vm.fuel
        &&& s[j+2] == a.segment && s[j+3] == eq.2 && s[j+4] == or.2 && s.last() == or.2
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+3], v[j+4], s[j+3], s[j+4])
    }),
{
    ordinary_field_inner_mask_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    let a = w.last();
    let j = w.len()-1;
    let visit = ordinary_field_blank_prefix_turns(fs, bytes, a, path.v.last().heaps,
        byte, space, measured, eq, or);
    assert forall |i: int| 0 <= i < 4 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].callers == a.callers);
    }
    assert forall |i: int| 0 <= i < 4 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 48+i);
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i <= j+4 implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == 48+i-j && x.slots == a.slots
    }) by {
        assert(turns[i] == visit[i-j] && turns[j] == a);
    }
    assert(turns[j+1] == visit[1] && turns[j+2] == visit[2] && turns[j+3] == visit[3]);
    assert(turns[j+4] == visit[4] && turns.last() == visit[4]);
    ordinary_field_blank_prefix_projection(fs, bytes, turns, extended, j, fields, 48);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+4);
    reveal(ModeMachine::launch_point);
    assert(extended.v[j] == path.v.last() && extended.v[j+4] == extended.v.last());
    assert(extended.v.last().callers == path.v.last().callers);
    (turns, answers, extended)
}

pub(crate) open spec fn ordinary_field_inner_comment_code_at(c: Seq<crate::procedure::Instruction>) -> bool {
    &&& 66 < c.len()
    &&& c[52].kind == Kind::Local(Local::Get(5)) && c[53].kind == Kind::Local(Local::Push(35))
    &&& c[54].kind == Kind::Op(10) && c[55].kind == Kind::Local(Local::Get(3))
    &&& c[56].kind == Kind::Op(7) && c[57].kind == Kind::Op(8)
    &&& c[58].kind == Kind::If(61) && c[59].kind == Kind::Break(66)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_comment_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85 && crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& ordinary_field_inner_comment_code_at(c)
        &&& c[52].depth == 1 && c[53].depth == 2 && c[54].depth == 3 && c[55].depth == 2
        &&& c[56].depth == 3 && c[57].depth == 2 && c[58].depth == 1 && c[59].depth == 0
    }),
{
    ordinary_field_inner_mask_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::numeric_row(10);
    crate::audit_rules::numeric_row(7);
    crate::audit_rules::numeric_row(8);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 51, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 52, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 53, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 54, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 55, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 56, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 57, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 58, true, 1, 0);
}

pub(crate) open spec fn ordinary_field_inner_comment_measured(
    mask: u64, byte: u64, comments: u64, fuel: u64, steps: Seq<(Seq<u64>, u64)>,
) -> bool {
    let equal = (byte == 35) as u64;
    let flagged = equal & comments;
    &&& steps.len() == 6
    &&& steps[0].0 == seq![mask, byte] && steps[0].1 + 1 == fuel
    &&& steps[1].0 == seq![mask, byte, 35u64] && steps[1].1 + 2 == fuel
    &&& steps[2].0 == seq![mask, equal] && steps[2].1 + 6 == fuel
    &&& steps[3].0 == seq![mask, equal, comments] && steps[3].1 + 7 == fuel
    &&& steps[4].0 == seq![mask, flagged] && steps[4].1 + 11 == fuel
    &&& steps[5].0 == seq![mask | flagged] && steps[5].1 + 15 == fuel
}

pub(crate) open spec fn ordinary_field_inner_comment_records(
    start: ReplaySegment, byte: ReplayWord, comments: ReplayWord, mask: ReplayWord,
    eq: OrdinarySpaceReceipt, meet: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> bool {
    &&& ordinary_space_numeric(start, 10, byte, expansion::lit(35), eq)
    &&& ordinary_space_numeric(eq.2, 7, eq.1.0, comments, meet)
    &&& ordinary_space_numeric(meet.2, 8, mask, meet.1.0, or)
    &&& branch.2.shaped()
    &&& expansion::transition(&or.2, &branch.2, expansion::Expansion::Condition(or.1.0),
        Ok((branch.0, Some(branch.1))))
}

#[verifier::spinoff_prover]
proof fn ordinary_field_inner_comment_turns(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>, fuel: u64,
    eq: OrdinarySpaceReceipt, meet: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 52, base: 0, depth: 4 }),
        a.slots.len() == 7 && a.vm.stack.len() == 1 && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ordinary_field_inner_comment_measured(a.vm.stack[0].value, a.slots[5].value, a.slots[3].value,
            a.vm.fuel as u64, steps),
        fuel + 1 == steps[5].1,
        ordinary_field_inner_comment_records(a.segment, a.slots[5], a.slots[3], a.vm.stack[0], eq, meet, or, branch),
    ensures ({
        let taken = or.1.0.value != 0;
        let n = if taken { 8int } else { 7int };
        let b = visit[n];
        &&& visit.len() == n+1 && visit[0] == a
        &&& forall |i: int| 0 <= i < n ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < n ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (52+i) as usize, ..a.vm.frame })
        })
        &&& visit[1].vm.stack == seq![a.vm.stack[0], a.slots[5]]
        &&& visit[2].vm.stack == seq![a.vm.stack[0], a.slots[5], expansion::lit(35)] && visit[2].segment == a.segment
        &&& visit[3].vm.stack == seq![a.vm.stack[0], eq.1.0] && visit[3].segment == eq.2
        &&& visit[4].vm.stack == seq![a.vm.stack[0], eq.1.0, a.slots[3]] && visit[4].segment == eq.2
        &&& visit[5].vm.stack == seq![a.vm.stack[0], meet.1.0] && visit[5].segment == meet.2
        &&& visit[6].vm.stack == seq![or.1.0] && visit[6].segment == or.2
        &&& visit[7].segment == branch.2 && visit[7].vm.fuel == fuel
        &&& or.1.0.value == steps[5].0[0] && visit[6].vm.fuel + 15 == a.vm.fuel
        &&& b == (ModeMachine { vm: b.vm, segment: branch.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 66 } else { 61 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 16 == a.vm.fuel
    }),
{
    ordinary_field_inner_comment_code(fs, parse, line, fields, row);
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 5, steps[0].1 as usize);
    let args = ordinary_parse_push(fs, bytes, loaded, heaps, 35, steps[1].1 as usize);
    assert(args.vm.stack =~= seq![a.vm.stack[0], a.slots[5], arg(35)]);
    assert(args.vm.stack.take(1) =~= a.vm.stack);
    assert(steps[2].0.take(1) =~= values(args.vm.stack.take(1)));
    let hash = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 10, steps[2], eq.2, (eq.0, eq.1));
    assert(hash.vm.stack =~= seq![a.vm.stack[0], eq.1.0]);
    let (flags, _) = ordinary_launch_tail_get(fs, bytes, hash, heaps, 3, steps[3].1 as usize);
    assert(flags.vm.stack =~= seq![a.vm.stack[0], eq.1.0, a.slots[3]]);
    assert(flags.vm.stack.take(1) =~= a.vm.stack);
    assert(steps[4].0.take(1) =~= values(flags.vm.stack.take(1)));
    let matched = ordinary_parse_recorded_binary(fs, bytes, flags, heaps, 7, steps[4], meet.2, (meet.0, meet.1));
    assert(matched.vm.stack =~= seq![a.vm.stack[0], meet.1.0]);
    assert(steps[5].0.take(0) =~= values(matched.vm.stack.take(0)));
    let test = ordinary_parse_recorded_binary(fs, bytes, matched, heaps, 8, steps[5], or.2, (or.0, or.1));
    assert(test.vm.stack =~= seq![or.1.0]);
    let after = ordinary_parse_recorded_if(fs, bytes, test, heaps, 61, fuel as usize, branch.2, (branch.0, branch.1));
    let taken = or.1.0.value != 0;
    let b = if taken { ordinary_line_break(fs, bytes, after, heaps, 66) } else { after };
    let prefix = seq![a, loaded, args, hash, flags, matched, test, after];
    let visit = if taken { prefix.push(b) } else { prefix };
    assert forall |i: int| 0 <= i < visit.len()-1 implies
        #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
        if i == 7 { assert(taken && visit[7] == after && visit[8] == b); }
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (52+i) as usize, ..a.vm.frame })
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
        if i == 7 { assert(taken && visit[7] == after); }
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_field_inner_comment_numeric(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, s: Seq<ReplaySegment>, i: int, op: usize,
)
    requires vm_prefix(fs, bytes, v), RowTrace::ordinary_edges(fs, bytes, v, s),
        0 <= i < v.len()-1 && op <= 11 && v[i].active.kind(fs) == Kind::Op(op),
    ensures blank_op(fs, v[i].active.id, v[i].active.vm, v[i+1].active.vm),
        RowTrace::ordinary_operation(fs, bytes, v[i], v[i+1], s[i], s[i+1]),
{
    ordinary_parse_guard_edge(fs, bytes, v, i);
    RowTrace::ordinary_operation_on(fs, bytes, v, s, i);
    assert(exists |a: &ReplaySegment, b: &ReplaySegment| #[trigger]
        record_result(Kind::Op(op), v[i].active.vm, v[i+1].active.vm, a, b)) by {
        assert(record_result(Kind::Op(op), v[i].active.vm, v[i+1].active.vm, &s[i], &s[i+1]));
    }
    RowTrace::launch_vm_numeric(fs, bytes, v[i], v[i+1], op);
}

#[verifier::spinoff_prover]
proof fn ordinary_field_inner_comment_contract(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, s: Seq<ReplaySegment>, j: int, fields: usize, taken: bool,
) -> (out: (Seq<ReplayState>, Option<ReplayState>))
    requires vm_prefix(fs, bytes, v), RowTrace::ordinary_edges(fs, bytes, v, s),
        ({
            let n = if taken { 8int } else { 7int };
            &&& 0 <= j && j+n+1 == v.len()
            &&& v[j].active.kind(fs) is Local && v[j+1].active.kind(fs) is Local
            &&& v[j+2].active.kind(fs) == Kind::Op(10) && v[j+3].active.kind(fs) is Local
            &&& v[j+4].active.kind(fs) == Kind::Op(7) && v[j+5].active.kind(fs) == Kind::Op(8)
            &&& v[j+6].active.kind(fs) == Kind::If(61) && (taken ==> v[j+7].active.kind(fs) == Kind::Break(66))
            &&& forall |i: int| j <= i < j+n ==> ({
                let p = #[trigger] v[i];
                &&& p.active.id == fields && p.active.slots == v[j].active.slots
            })
            &&& v.last().active.id == fields && v.last().active.slots == v[j].active.slots
            &&& v.last().heaps == v[j].heaps && v.last().callers == v[j].callers
            &&& (v[j+6].active.vm.stack.last().value != 0) == taken
        }),
    ensures ({
        let (at, jump) = out;
        &&& at == Seq::new(7, |i: int| v[j+i].active.vm)
        &&& jump == if taken { Some(v[j+7].active.vm) } else { None }
        &&& FieldInnerBlank::suffix_steps(fs, fields, v[j].active.vm, v[j], at, jump, v.last())
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+4], v[j+5], s[j+4], s[j+5])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+5], v[j+6], s[j+5], s[j+6])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+6], v[j+7], s[j+6], s[j+7])
    }),
{
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_edge(fs, bytes, v, j+3);
    v[j].launch_vm_data(fs, bytes, v[j+1]);
    v[j+1].launch_vm_data(fs, bytes, v[j+2]);
    v[j+3].launch_vm_data(fs, bytes, v[j+4]);
    reveal(string_local);
    ordinary_field_inner_comment_numeric(fs, bytes, v, s, j+2, 10);
    ordinary_field_inner_comment_numeric(fs, bytes, v, s, j+4, 7);
    ordinary_field_inner_comment_numeric(fs, bytes, v, s, j+5, 8);
    ordinary_field_blank_edge_at(fs, bytes, v, s, j+6);
    ordinary_parse_guard_edge(fs, bytes, v, j+6);
    assert(step_result::<()>(fs, fields as int, v[j+6].active.vm, v[j+7].active.vm, Ok(ReplayProgress::Moved)));
    if taken {
        ordinary_parse_guard_edge(fs, bytes, v, j+7);
        assert(v[j+8] == v.last());
        assert(step_result::<()>(fs, fields as int, v[j+7].active.vm, v[j+8].active.vm, Ok(ReplayProgress::Moved)));
    } else {
        assert(v[j+7] == v.last());
    }
    let at = Seq::new(7, |i: int| v[j+i].active.vm);
    reveal(hash_steps);
    (at, if taken { Some(v[j+7].active.vm) } else { None })
}

#[verifier::spinoff_prover]
proof fn ordinary_field_inner_comment_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int, fields: usize, taken: bool,
) -> (out: (Seq<ReplayState>, Option<ReplayState>))
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let n = if taken { 8int } else { 7int };
            &&& 120 <= j && j+n+1 == w.len() == path.v.len() && fields < fs.len()
            &&& ordinary_field_inner_comment_code_at(fs[fields as int].code@)
            &&& forall |i: int| j <= i < j+n ==> ({
                let x = #[trigger] w[i];
                &&& x.id == fields && x.vm.frame.pc == 52+i-j && x.slots == w[j].slots
            })
            &&& w.last().id == fields && w.last().slots == w[j].slots && w.last().callers == w[j].callers
            &&& (w[j+6].vm.stack.last().value != 0) == taken
        }),
    ensures ({
        let (at, jump) = out;
        let v = path.v;
        let s = path.seg;
        let n = if taken { 8int } else { 7int };
        &&& at == Seq::new(7, |i: int| v[j+i].active.vm)
        &&& jump == if taken { Some(v[j+7].active.vm) } else { None }
        &&& FieldInnerBlank::suffix_steps(fs, fields, v[j].active.vm, v[j], at, jump, v.last())
        &&& v.last().heaps == v[j].heaps && v.last().callers == v[j].callers
        &&& forall |i: int| j <= i <= j+n ==> ({
            let point = #[trigger] v[i];
            &&& point.active.vm == w[i].vm && s[i] == w[i].segment
        })
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+4], v[j+5], s[j+4], s[j+5])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+5], v[j+6], s[j+5], s[j+6])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+6], v[j+7], s[j+6], s[j+7])
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let n = if taken { 8int } else { 7int };
    let v = path.v;
    let s = path.seg;
    assert(v[j+n] == v.last() && w[j+n] == w.last());
    assert forall |i: int| j <= i < j+n implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(w[i].id == fields && w[i].vm.frame.pc == 52+i-j);
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(i == j || i == j+1 || i == j+2 || i == j+3 || i == j+4 || i == j+5 || i == j+6 || i == j+7);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+n);
    assert forall |i: int| j <= i <= j+n implies ({
        let p = #[trigger] v[i];
        &&& p.active.vm == w[i].vm && s[i] == w[i].segment
    }) by {
        ordinary_line_project_record_at(fs, bytes, w, path, i);
    }
    assert forall |i: int| j <= i < j+n implies ({
        let p = #[trigger] v[i];
        &&& p.active.id == fields && p.active.slots == v[j].active.slots
    }) by {
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(w[i].id == fields && w[i].slots == w[j].slots);
    }
    assert(v[j+6].active.kind(fs) == Kind::If(61));
    if taken { assert(v[j+7].active.kind(fs) == Kind::Break(66)); }
    ordinary_field_inner_comment_contract(fs, bytes, v, s, j, fields, taken)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_comment_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>, fuel: u64,
    eq: OrdinarySpaceReceipt, meet: OrdinarySpaceReceipt, or: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath, Seq<ReplayState>, Option<ReplayState>))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 52, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.vm.stack.len() == 1
            &&& ordinary_field_inner_comment_measured(a.vm.stack[0].value, a.slots[5].value, a.slots[3].value,
                a.vm.fuel as u64, steps)
            &&& fuel + 1 == steps[5].1
            &&& ordinary_field_inner_comment_records(a.segment, a.slots[5], a.slots[3], a.vm.stack[0], eq, meet, or, branch)
        }),
    ensures ({
        let (turns, answers, extended, at, jump) = out;
        let j = w.len()-1;
        let taken = or.1.0.value != 0;
        let n = if taken { 8int } else { 7int };
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        let s = extended.seg;
        &&& taken == (steps[5].0[0] != 0)
        &&& turns.len() == w.len()+n && answers.len() == o.len()+n
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && s.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && s.take(path.seg.len() as int) == path.seg
        &&& at == Seq::new(7, |i: int| v[j+i].active.vm)
        &&& at[0] == a.vm && at[3].stack == seq![a.vm.stack[0], eq.1.0]
        &&& at[4].stack == seq![a.vm.stack[0], eq.1.0, a.slots[3]]
        &&& at[5].stack == seq![a.vm.stack[0], meet.1.0] && at[6].stack == seq![or.1.0]
        &&& jump == if taken { Some(v[j+7].active.vm) } else { None }
        &&& taken ==> jump.unwrap().frame.pc == 59 && jump.unwrap().fuel == fuel
        &&& FieldInnerBlank::suffix_steps(fs, fields, a.vm, path.v.last(), at, jump, v.last())
        &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
        &&& b == (ModeMachine { vm: b.vm, segment: branch.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 66 } else { 61 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 16 == a.vm.fuel
        &&& s[j+2] == a.segment && s[j+3] == eq.2 && s[j+4] == eq.2
        &&& s[j+5] == meet.2 && s[j+6] == or.2 && s[j+7] == branch.2 && s.last() == branch.2
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+4], v[j+5], s[j+4], s[j+5])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+5], v[j+6], s[j+5], s[j+6])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+6], v[j+7], s[j+6], s[j+7])
    }),
{
    ordinary_field_inner_comment_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    let j = w.len()-1;
    let a = w.last();
    let taken = or.1.0.value != 0;
    let n = if taken { 8int } else { 7int };
    let visit = ordinary_field_inner_comment_turns(fs, bytes, parse, line, fields, row, a,
        path.v.last().heaps, steps, fuel, eq, meet, or, branch);
    assert forall |i: int| 0 <= i < n implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].callers == a.callers);
    }
    assert forall |i: int| 0 <= i < n implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 52+i);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i < j+n implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == 52+i-j && x.slots == turns[j].slots
    }) by {
        assert(turns[i] == visit[i-j] && turns[j] == a);
    }
    assert(turns[j+2] == visit[2] && turns[j+3] == visit[3] && turns[j+4] == visit[4]);
    assert(turns[j+5] == visit[5] && turns[j+6] == visit[6] && turns[j+7] == visit[7]);
    assert(turns[j+n] == turns.last() && turns.last() == visit[n]);
    let (at, jump) = ordinary_field_inner_comment_projection(fs, bytes, turns, extended, j, fields, taken);
    assert(extended.v[j] == path.v.last() && extended.seg[j+n] == extended.seg.last());
    assert(at[0] == a.vm && at[3] == turns[j+3].vm && at[4] == turns[j+4].vm);
    assert(at[5] == turns[j+5].vm && at[6] == turns[j+6].vm);
    if taken { assert(jump.unwrap() == turns[j+7].vm && turns[j+7].vm.frame.pc == 59); }
    (turns, answers, extended, at, jump)
}

pub(crate) open spec fn ordinary_field_inner_skip_code_at(c: Seq<crate::procedure::Instruction>) -> bool {
    &&& 65 < c.len()
    &&& c[61].kind == Kind::Local(Local::Get(1)) && c[62].kind == Kind::Local(Local::Push(1))
    &&& c[63].kind == Kind::Op(0) && c[64].kind == Kind::Local(Local::Set(1))
    &&& c[65].kind == Kind::End(Some(35)) && c[35].kind == Kind::Loop
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_skip_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& fields < fs.len() && c.len() == 85 && crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& ordinary_field_inner_skip_code_at(c)
        &&& c[61].depth == 0 && c[62].depth == 1 && c[63].depth == 2 && c[64].depth == 1
        &&& c[65].depth == 0 && c[35].depth == 0
    }),
{
    ordinary_field_inner_comment_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(scan_steps);
    let id = fields as int;
    crate::audit_rules::numeric_row(0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 58, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 61, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 62, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 63, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 64, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 65, false, 0, 0);
}

pub(crate) open spec fn ordinary_field_inner_skip_measured(cursor: u64, fuel: u64, steps: Seq<(Seq<u64>, u64)>,
    looped: u64) -> bool {
    &&& cursor < u64::MAX && steps.len() == 4
    &&& steps[0].0 == seq![cursor] && steps[0].1 + 1 == fuel
    &&& steps[1].0 == seq![cursor, 1u64] && steps[1].1 + 2 == fuel
    &&& steps[2].0 == seq![(cursor+1) as u64] && steps[2].1 + 6 == fuel
    &&& steps[3].0.len() == 0 && steps[3].1 + 7 == fuel
    &&& looped + 1 == steps[3].1
}

#[verifier::spinoff_prover]
proof fn ordinary_field_inner_skip_turns(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>, fuel: u64,
    after: ReplaySegment, recorded: OrdinaryRecordedWrite,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 61, base: 0, depth: 4 }),
        a.slots.len() == 7 && a.vm.stack.len() == 0 && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ordinary_field_inner_skip_measured(a.slots[1].value, a.vm.fuel as u64, steps, fuel),
        expansion::transition(&a.segment, &after, expansion::Expansion::Numeric(0, a.slots[1], expansion::lit(1)),
            Ok((recorded.0, Some(recorded.1)))),
    ensures ({
        let b = visit[6];
        &&& visit.len() == 7 && visit[0] == a
        &&& forall |i: int| 0 <= i < 6 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 6 ==> ({
            let x = #[trigger] visit[i];
            &&& x.id == fields && x.callers == a.callers
            &&& x.vm.frame.pc == if i == 5 { 35int } else { 61+i }
        })
        &&& visit[1].vm.stack == seq![a.slots[1]] && visit[1].slots == a.slots
        &&& visit[2].vm.stack == seq![a.slots[1], expansion::lit(1)] && visit[2].slots == a.slots
        &&& visit[2].segment == a.segment && visit[3].vm.stack == seq![recorded.1.0]
        &&& visit[3].vm.fuel + 6 == a.vm.fuel && visit[3].slots == a.slots
        &&& visit[3].segment == after && visit[4].segment == after && visit[5].segment == after
        &&& visit[4].slots == b.slots && visit[5].slots == b.slots
        &&& visit[4].vm.fuel == visit[5].vm.fuel && visit[4].vm.fuel + 7 == a.vm.fuel
        &&& b == (ModeMachine { vm: b.vm, segment: after, slots: a.slots.update(1, recorded.1.0), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 36, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 8 == a.vm.fuel
        &&& recorded.1.0.value as int == a.slots[1].value as int + 1
    }),
{
    ordinary_field_inner_skip_code(fs, parse, line, fields, row);
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 1, steps[0].1 as usize);
    let args = ordinary_parse_push(fs, bytes, loaded, heaps, 1, steps[1].1 as usize);
    assert(args.vm.stack =~= seq![a.slots[1], arg(1)]);
    assert((a.slots[1].value as int+1) % 0x10000000000000000 == a.slots[1].value as int+1);
    let added = ordinary_parse_recorded_numeric(fs, bytes, args, heaps, 0, steps[2], after, recorded);
    let (stored, _) = ordinary_parse_init_store(fs, bytes, added, heaps, 1, steps[3].1 as usize);
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: 35, ..stored.vm.frame }, ..stored.vm };
    let head = ModeMachine { vm, ..stored };
    let len = fs[fields as int].code@.len() as usize;
    let status: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    assert(crate::procedure::recorded_dispatch(stored.vm.stack, stored.vm.frame, len, stored.vm.fuel,
        Kind::End(Some(35)), vm.stack, vm.frame, vm.fuel, &stored.segment, &head.segment, status));
    ordinary_parse_guard_control(fs, bytes, stored, head, heaps, status);
    let b = ordinary_parse_guard_loop(fs, bytes, head, heaps, fuel as usize);
    let visit = seq![a, loaded, args, added, stored, head, b];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let x = #[trigger] visit[i];
        &&& x.id == fields && x.callers == a.callers
        &&& x.vm.frame.pc == if i == 5 { 35int } else { 61+i }
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_field_inner_skip_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int, fields: usize,
) -> (skip: FieldSkip)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        120 <= j && j+7 == w.len() == path.v.len() && fields < fs.len(),
        ordinary_field_inner_skip_code_at(fs[fields as int].code@),
        forall |i: int| j <= i < j+6 ==> ({
            let x = #[trigger] w[i];
            &&& x.id == fields && x.vm.frame.pc == if i < j+5 { 61+i-j } else { 35int }
        }),
        w[j+1].slots == w[j].slots && w[j+2].slots == w[j].slots && w[j+3].slots == w[j].slots,
        w[j+4].slots == w.last().slots && w.last().id == fields && w.last().callers == w[j].callers,
    ensures ({
        let v = path.v;
        let s = path.seg;
        &&& skip.steps(fs, fields)
        &&& skip.start == v[j] && skip.next == v.last()
        &&& skip.one == w[j+1].vm && skip.add == w[j+2].vm && skip.store == w[j+3].vm
        &&& skip.jump is None && skip.back == w[j+4].vm && skip.head == w[j+5].vm
        &&& v.last().heaps == v[j].heaps && v.last().callers == v[j].callers
        &&& s[j+2] == w[j+2].segment && s[j+3] == w[j+3].segment && s.last() == w.last().segment
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let s = path.seg;
    assert(v[j+6] == v.last() && w[j+6] == w.last() && s[j+6] == s.last());
    assert forall |i: int| j <= i < j+6 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(i == j || i == j+1 || i == j+2 || i == j+3 || i == j+4 || i == j+5);
        assert(w[i].id == fields && w[i].vm.frame.pc == if i < j+5 { 61+i-j } else { 35int });
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+6);
    ordinary_line_project_record_at(fs, bytes, w, path, j+2);
    ordinary_line_project_record_at(fs, bytes, w, path, j+3);
    ordinary_line_project_record_at(fs, bytes, w, path, j+6);
    assert(v[j+4] == w[j+4].launch_point(v[j+4].heaps) && v[j+4].active.vm.frame.pc == 65);
    assert(v[j+5] == w[j+5].launch_point(v[j+5].heaps) && v[j+5].active.vm.frame.pc == 35);
    assert(v[j] == w[j].launch_point(v[j].heaps) && v[j+1] == w[j+1].launch_point(v[j+1].heaps));
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_edge(fs, bytes, v, j+3);
    v[j].launch_vm_data(fs, bytes, v[j+1]);
    v[j+1].launch_vm_data(fs, bytes, v[j+2]);
    v[j+3].launch_vm_data(fs, bytes, v[j+4]);
    reveal(string_local);
    ordinary_field_inner_comment_numeric(fs, bytes, v, s, j+2, 0);
    ordinary_parse_guard_edge(fs, bytes, v, j+4);
    ordinary_parse_guard_edge(fs, bytes, v, j+5);
    assert(step_result::<()>(fs, fields as int, v[j+4].active.vm, v[j+5].active.vm, Ok(ReplayProgress::Moved)));
    assert(step_result::<()>(fs, fields as int, v[j+5].active.vm, v.last().active.vm, Ok(ReplayProgress::Moved)));
    reveal(FieldSkip::steps);
    FieldSkip {
        start: v[j], one: v[j+1].active.vm, add: v[j+2].active.vm, store: v[j+3].active.vm,
        jump: None, back: v[j+4].active.vm, head: v[j+5].active.vm, next: v.last(),
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_skip_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    steps: Seq<(Seq<u64>, u64)>, fuel: u64, after: ReplaySegment, recorded: OrdinaryRecordedWrite,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath, FieldSkip))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 61, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.vm.stack.len() == 0
            &&& ordinary_field_inner_skip_measured(a.slots[1].value, a.vm.fuel as u64, steps, fuel)
            &&& expansion::transition(&a.segment, &after, expansion::Expansion::Numeric(0, a.slots[1], expansion::lit(1)),
                Ok((recorded.0, Some(recorded.1))))
        }),
    ensures ({
        let (turns, answers, extended, skip) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        let s = extended.seg;
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && s.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && s.take(path.seg.len() as int) == path.seg
        &&& skip.steps(fs, fields) && skip.start == path.v.last() && skip.next == v.last()
        &&& skip.start.active.vm == a.vm && skip.next.active.vm == b.vm
        &&& skip.one.stack == seq![a.slots[1]]
        &&& skip.add.stack == seq![a.slots[1], expansion::lit(1)] && skip.store.stack == seq![recorded.1.0]
        &&& skip.jump is None && skip.back.frame.pc == 65 && skip.head.frame.pc == 35
        &&& skip.back.fuel == skip.head.fuel && skip.head.fuel == fuel+1
        &&& b == (ModeMachine { vm: b.vm, segment: after, slots: a.slots.update(1, recorded.1.0), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 36, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel + 8 == a.vm.fuel
        &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
        &&& s[j+2] == a.segment && s[j+3] == after && s.last() == after
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+2], v[j+3], s[j+2], s[j+3])
        &&& recorded.1.0.value as int == a.slots[1].value as int + 1
    }),
{
    ordinary_field_inner_skip_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    let a = w.last();
    let j = w.len()-1;
    let visit = ordinary_field_inner_skip_turns(fs, bytes, parse, line, fields, row, a,
        path.v.last().heaps, steps, fuel, after, recorded);
    assert forall |i: int| 0 <= i < 6 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].callers == a.callers);
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == if i == 5 { 35int } else { 61+i });
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i < j+6 implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == if i < j+5 { 61+i-j } else { 35int }
    }) by {
        assert(turns[i] == visit[i-j]);
    }
    assert(turns[j+1] == visit[1] && turns[j+2] == visit[2] && turns[j+3] == visit[3]);
    assert(turns[j+4] == visit[4] && turns[j+5] == visit[5] && turns.last() == visit[6]);
    let skip = ordinary_field_inner_skip_projection(fs, bytes, turns, extended, j, fields);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+6);
    reveal(ModeMachine::launch_point);
    assert(extended.v[j+6] == extended.v.last() && turns[j+6] == turns.last());
    assert(extended.v[j] == path.v.last());
    (turns, answers, extended, skip)
}

pub(crate) open spec fn field_slice_argument_instructions(fs: Seq<Function>, fields: usize) -> bool {
    let c = fs[fields as int].code@;
    &&& fields < fs.len() && c.len() == 85
    &&& c[66].kind == Kind::Local(Local::Get(4))
    &&& c[67].kind == Kind::Local(Local::Get(0))
    &&& c[68].kind == Kind::Local(Local::Get(6))
    &&& c[69].kind == Kind::Local(Local::Get(1))
    &&& c[70].kind == Kind::Local(Local::Get(6))
    &&& c[71].kind == Kind::Op(1)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_slice_arguments_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[fields as int].code@;
        &&& field_slice_argument_instructions(fs, fields)
        &&& crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
        &&& c[66].depth == 0 && c[67].depth == 1 && c[68].depth == 2
        &&& c[69].depth == 3 && c[70].depth == 4 && c[71].depth == 5
        &&& c[72].kind == Kind::Op(19) && c[72].depth == 4
        &&& c[73].kind == Kind::Op(16) && c[73].depth == 2
    }),
{
    ordinary_field_inner_guard_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(table_sites);
    let id = fields as int;
    crate::audit_rules::numeric_row(1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 66, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 67, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 68, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 69, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 70, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 71, false, 2, 1);
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 72, false, 3, 1);
}

pub(crate) open spec fn ordinary_field_slice_arguments_start(a: ModeMachine, fields: usize) -> bool {
    &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 66, base: 0, depth: 4 })
    &&& a.slots.len() == 7 && a.vm.stack.len() == 0 && a.slots[6].value <= a.slots[1].value
}

pub(crate) open spec fn ordinary_field_slice_arguments_measured(
    a: ModeMachine, steps: Seq<(Seq<u64>, u64)>,
) -> bool {
    let s = a.slots;
    let amount = (s[1].value as int-s[6].value) as u64;
    &&& steps.len() == 6
    &&& steps[0].1+1 == a.vm.fuel && steps[1].1+2 == a.vm.fuel && steps[2].1+3 == a.vm.fuel
    &&& steps[3].1+4 == a.vm.fuel && steps[4].1+5 == a.vm.fuel && steps[5].1+9 == a.vm.fuel
    &&& steps[5].0 == seq![s[4].value, s[0].value, s[6].value, amount]
}

#[verifier::spinoff_prover]
proof fn ordinary_field_slice_arguments_turns(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>, minus: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        ordinary_field_slice_arguments_start(a, fields), ordinary_field_slice_arguments_measured(a, steps),
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ordinary_space_numeric(a.segment, 1, a.slots[1], a.slots[6], minus),
    ensures ordinary_field_local_visit(fs, bytes, visit), visit.len() == 7 && visit[0] == a,
        forall |i: int| 0 <= i < 7 ==> ({
            let point = #[trigger] visit[i];
            &&& point.id == fields && point.vm.frame.pc == 66+i
            &&& point.slots == a.slots && point.callers == a.callers
        }),
        ({
            let b = visit.last();
            &&& b == (ModeMachine { vm: b.vm, segment: minus.2, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 72, ..a.vm.frame })
            &&& b.vm.stack == seq![a.slots[4], a.slots[0], a.slots[6], minus.1.0]
            &&& values(b.vm.stack) == steps[5].0 && b.vm.fuel == steps[5].1
        }),
{
    ordinary_field_slice_arguments_code(fs, parse, line, fields, row);
    let (table, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 4, steps[0].1 as usize);
    let (source, _) = ordinary_launch_tail_get(fs, bytes, table, heaps, 0, steps[1].1 as usize);
    let (start, _) = ordinary_launch_tail_get(fs, bytes, source, heaps, 6, steps[2].1 as usize);
    let (cursor, _) = ordinary_launch_tail_get(fs, bytes, start, heaps, 1, steps[3].1 as usize);
    let (args, _) = ordinary_launch_tail_get(fs, bytes, cursor, heaps, 6, steps[4].1 as usize);
    let s = a.slots;
    let distance = s[1].value as int-s[6].value;
    assert(args.vm.stack =~= seq![s[4], s[0], s[6], s[1], s[6]]);
    assert(steps[5].0.take(3) =~= values(args.vm.stack.take(3)));
    assert(distance % 0x10000000000000000 == distance);
    let b = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 1, steps[5], minus.2, (minus.0, minus.1));
    assert(b.vm.stack =~= seq![s[4], s[0], s[6], minus.1.0]);
    let visit = seq![a, table, source, start, cursor, args, b];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == table && visit[2] == source && visit[3] == start);
        assert(visit[4] == cursor && visit[5] == args && visit[6] == b);
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let point = #[trigger] visit[i];
        &&& point.callers == visit[0].callers
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == table && visit[2] == source && visit[3] == start);
        assert(visit[4] == cursor && visit[5] == args);
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 66+i);
    }
    assert forall |i: int| 0 <= i < 7 implies ({
        let point = #[trigger] visit[i];
        &&& point.id == fields && point.vm.frame.pc == 66+i
        &&& point.slots == a.slots && point.callers == a.callers
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_field_slice_arguments_history(
    fs: Seq<Function>, bytes: Seq<u8>, fields: usize, turns: Seq<ModeMachine>,
    path: DrivePath, j: int,
)
    requires mode_zero_parse_prefix(fs, bytes, turns, path), 120 <= j,
        j+7 == turns.len() == path.v.len(),
        field_slice_argument_instructions(fs, fields),
        forall |i: int| j <= i <= j+6 ==> ({
            let point = #[trigger] turns[i];
            &&& point.id == fields && point.vm.frame.pc == 66+i-j
            &&& point.slots == turns[j].slots && point.callers == turns[j].callers
        }),
    ensures ordinary_field_write_span(path.v, fields, j, j+6),
        path.v.last().heaps == path.v[j].heaps,
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    assert forall |i: int| j <= i <= j+6 implies ({
        let point = #[trigger] v[i];
        &&& point.active.id == fields && point.active.vm.frame.pc == 66+i-j
        &&& point.active.slots == v[j].active.slots && point.callers == v[j].callers
    }) by {
        assert(v[j] == turns[j].launch_point(v[j].heaps));
        assert(v[i] == turns[i].launch_point(v[i].heaps));
    }
    assert forall |i: int| j <= i < j+6 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(v[i] == turns[i].launch_point(v[i].heaps));
        assert(i == j || i == j+1 || i == j+2 || i == j+3 || i == j+4 || i == j+5);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+6);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_slice_arguments_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    steps: Seq<(Seq<u64>, u64)>, minus: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_field_slice_arguments_start(w.last(), fields), ordinary_field_slice_arguments_measured(w.last(), steps),
        ordinary_space_numeric(w.last().segment, 1, w.last().slots[1], w.last().slots[6], minus),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_field_write_span(extended.v, fields, path.v.len()-1, extended.v.len()-1)
        &&& extended.v.last().heaps == path.v.last().heaps
        &&& extended.seg.last() == minus.2
        &&& b == (ModeMachine { vm: b.vm, segment: minus.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 72, ..a.vm.frame })
        &&& b.vm.stack == seq![a.slots[4], a.slots[0], a.slots[6], minus.1.0]
        &&& values(b.vm.stack) == steps[5].0 && b.vm.fuel == steps[5].1
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let visit = ordinary_field_slice_arguments_turns(fs, bytes, parse, line, fields, row,
        w.last(), path.v.last().heaps, steps, minus);
    assert forall |i: int| 0 <= i < visit.len()-1 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].id < fs.len());
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let j = turns.len()-1;
    assert(turns[j] == visit.last() && turns.last() == turns[j]);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j);
    assert(extended.seg.last() == extended.seg[j]);
    let start = w.len()-1;
    ordinary_field_slice_arguments_code(fs, parse, line, fields, row);
    assert forall |i: int| start <= i <= j implies ({
        let point = #[trigger] turns[i];
        &&& point.id == fields && point.vm.frame.pc == 66+i-start
        &&& point.slots == turns[start].slots && point.callers == turns[start].callers
    }) by {
        assert(0 <= i-start < visit.len() && j == start+6);
        assert(turns.subrange(start, j+1)[i-start] == turns[i]);
        assert(turns.subrange(start, j+1)[0] == turns[start]);
        assert(visit[i-start].id == fields && visit[i-start].vm.frame.pc == 66+i-start);
        assert(visit[i-start].slots == visit[0].slots && visit[i-start].callers == visit[0].callers);
    }
    ordinary_field_slice_arguments_history(fs, bytes, fields, turns, extended, start);
    assert(extended.v[start] == path.v.last());
    (turns, answers, extended)
}

pub(crate) proof fn ordinary_field_slice_edge(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    after: (Seq<u64>, u64), copied: ModeHeap,
) -> (out: (ModeMachine, Seq<ReplayHeap>, ModeAnswer))
    requires a.id < fs.len(), a.vm.frame.pc == 72,
        73 < fs[a.id as int].code@.len() <= usize::MAX,
        ({
            let ins = fs[a.id as int].code@[72];
            let stack = a.vm.stack;
            let source = stack[stack.len()-3].value;
            let start = stack[stack.len()-2].value;
            let count = stack.last().value;
            &&& ins.kind == Kind::Op(19) && 3 <= ins.depth <= VALUE_LIMIT
            &&& stack.len() == a.vm.frame.base + ins.depth && stack.len() <= 16384
            &&& a.vm.fuel >= 5 && after.1 + 5 == a.vm.fuel
            &&& a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped()
            &&& copied.valid() && copied.kind() == 0 && copied.balanced()
            &&& a.heap.handle(source as int)
            &&& a.heap.slice_effect(&copied, source as int, start, count, Ok(a.heap.size() as usize))
            &&& after.0 == values(stack).take(stack.len()-3).push(a.heap.size() as u64)
            &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            &&& crate::mode_heap::covered(&heaps.last(), &a.heap)
            &&& heaps.last().used() + count <= quota()
        }),
    ensures ({
        let (b, next, answer) = out;
        &&& b == (ModeMachine { vm: b.vm, heap: copied, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 73, ..a.vm.frame })
        &&& b.vm.fuel == after.1 && values(b.vm.stack) == after.0
        &&& b.vm.stack == a.vm.stack.take(a.vm.stack.len()-3).push(ReplayWord { value: a.heap.size() as u64, origin: None })
        &&& next == heaps.push(next.last()) && next.last().valid() && next.last().words() == copied.words()
        &&& crate::mode_heap::covered(&next.last(), &copied)
        &&& ordinary_after_second_mode(fs, bytes, seq![a, b], seq![answer], 0, 1)
        &&& a.launch_point(heaps).vm_step(fs, bytes, b.launch_point(next))
    }),
{
    let k = Kind::Op(19);
    let stack = a.vm.stack;
    let n = stack.len()-3;
    let args = stack.subrange(n, stack.len() as int);
    let result: crate::mode_heap::ModeResult = Ok(Some(arg(a.heap.size() as u64)));
    let frame = crate::control::ReplayFrame { pc: 73, ..a.vm.frame };
    let vm = ReplayState { frame, stack: stack.take(n).push(result.unwrap().unwrap()), fuel: after.1 as usize };
    let b = ModeMachine { vm, heap: copied, ..a };
    crate::buffer_rules::byte_units();
    crate::procedure::buffer_arity(k);
    assert(args.len() == 3 && args[0] == stack[n] && args[1] == stack[n+1] && args[2] == stack.last());
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &copied, args, result));
    assert(mode_completion(k, bytes, a, b, result, Ok(())));
    let (projected, answer) = ordinary_buffer_finish(fs, bytes, a, b, heaps, result);
    assert(values(b.vm.stack) =~= after.0);
    (b, projected, answer)
}

// Extend the verified field trace by the actual buffer operation.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_buffer_project(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    next: ModeMachine, answer: ModeAnswer,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let pc = a.vm.frame.pc;
            let kind = fs[a.id as int].code@[pc as int].kind;
            &&& a.id < fs.len() && pc+1 < fs[a.id as int].code@.len()
            &&& (pc == 72 && kind == Kind::Op(19) || pc == 73 && kind == Kind::Op(16))
            &&& path.v.last().heaps.last().used() + (if pc == 72 { a.vm.stack.last().value as nat } else { 1nat }) <= quota()
            &&& ordinary_after_second_mode(fs, bytes, seq![a, next], seq![answer], 0, 1)
        }),
    ensures ({
        let (turns, answers, extended) = out;
        &&& turns == w.push(next) && answers == o.push(answer)
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& extended.v.last() == next.launch_point(extended.v.last().heaps)
        &&& extended.seg.last() == next.segment
        &&& extended.v.last().heaps.last().used() <= path.v.last().heaps.last().used()
            + (if w.last().vm.frame.pc == 72 { w.last().vm.stack.last().value as nat } else { 1nat })
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    reveal(ordinary_after_second_mode);
    let states = seq![a, next];
    let answers = seq![answer];
    assert(turned(fs, bytes, states, answers, 0));
    assert(answer == moved());
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, w, o, next);
    let j = w.len()-1;
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_parse_turn_at(fs, bytes, turns, answers, j, j+1);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let (v, seg) = mode_zero_parse_project_edge(fs, bytes, turns, answers, path.v, path.seg);
    let extended = DrivePath { v, seg, ..path };
    assert(mode_zero_parse_prefix(fs, bytes, turns, extended));
    assert(v.last() == v[j+1] && seg.last() == seg[j+1]);
    assert(path.v.last() == a.launch_point(path.v.last().heaps));
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_append_path(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    next_heap: ModeHeap, fuel: u64,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let table = a.vm.stack[0].value;
            let word = a.vm.stack[1].value;
            &&& a.id < fs.len() && 74 < fs[a.id as int].code@.len() <= usize::MAX
            &&& a.vm.frame.pc == 73 && a.vm.frame.base == 0 && a.vm.stack.len() == 2
            &&& fs[a.id as int].code@[73].kind == Kind::Op(16) && fs[a.id as int].code@[73].depth == 2
            &&& a.heap.handle(table as int) && fuel + 3 == a.vm.fuel
            &&& next_heap.valid() && next_heap.kind() == 0
            &&& a.heap.appended(&next_heap, table as int, seq![word], Ok(()))
            &&& path.v.last().heaps.last().used() + 1 <= quota()
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        &&& turns.len() == w.len()+1 && answers.len() == o.len()+1
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& b == (ModeMachine { vm: b.vm, heap: next_heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 74, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel
        &&& extended.v.last().heaps.last().used() <= path.v.last().heaps.last().used() + 1
        &&& extended.seg.last() == a.segment
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    let a = w.last();
    let k = Kind::Op(16);
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: 74, ..a.vm.frame },
        stack: Seq::empty(), fuel: fuel as usize };
    let b = ModeMachine { vm, heap: next_heap, ..a };
    let result: crate::mode_heap::ModeResult = Ok(None);
    let args = a.vm.stack;
    crate::audit_rules::buffer_rows();
    crate::procedure::buffer_arity(k);
    crate::procedure::value_limit();
    crate::buffer_rules::replay_limits();
    assert(args.subrange(0, 2) =~= args);
    assert(args.take(0) =~= Seq::<ReplayWord>::empty());
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &next_heap, args, result));
    assert(crate::procedure::can_invoke(k, PRIMITIVES@, a.heap.size() as usize, a.vm.frame.base, args, a.vm.fuel));
    assert(mode_completion(k, bytes, a, b, result, Ok(())));
    assert(a.heap.valid() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT + 1 <= usize::MAX);
    let (_, answer) = ordinary_buffer_finish(fs, bytes, a, b, path.v.last().heaps, result);
    reveal(ordinary_after_second_mode);
    assert(ordinary_after_second_mode(fs, bytes, seq![a, b], seq![answer], 0, 1)) by {
        assert(turned(fs, bytes, seq![a, b], seq![answer], 0));
    }
    let (turns, answers, extended) = ordinary_field_buffer_project(fs, bytes, w, o, path, b, answer);
    assert(turns.take(w.len() as int) =~= w && answers.take(o.len() as int) =~= o);
    assert(turns.last() == b && extended.seg.last() == b.segment);
    (turns, answers, extended)
}

pub(crate) open spec fn ordinary_field_count_site(fs: Seq<Function>, fields: usize) -> bool {
    let c = fs[fields as int].code@;
    &&& fields < fs.len() && c.len() == 85
    &&& crate::procedure::valid_function(fs, PRIMITIVES@, fields as int)
    &&& c[74].kind == Kind::Local(Local::Get(4)) && c[74].depth == 0
    &&& c[75].kind == Kind::Op(13) && c[75].depth == 1
    &&& c[76].kind == Kind::Local(Local::Push(5)) && c[76].depth == 1
    &&& c[77].kind == Kind::Op(10) && c[77].depth == 2
    &&& c[78].kind == Kind::If(81) && c[78].depth == 1
    &&& c[79].kind == Kind::Break(83) && c[79].depth == 0
    &&& c[81].kind == Kind::End(None) && c[81].depth == 0
    &&& c[82].kind == Kind::End(Some(2)) && c[82].depth == 0
    &&& c[2].kind == Kind::Loop && c[2].depth == 0 && c[3].depth == 0 && c[83].depth == 0
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_count_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ordinary_field_count_site(fs, fields),
{
    ordinary_field_slice_arguments_code(fs, parse, line, fields, row);
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(table_sites);
    let id = fields as int;
    crate::audit_rules::buffer_rows();
    crate::audit_rules::numeric_row(10);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 73, false, 2, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 74, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 75, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 76, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 77, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 78, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 78, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 81, false, 0, 0);
}

pub(crate) open spec fn ordinary_field_count_measured(
    a: ModeMachine, length: u64, measured: Seq<(Seq<u64>, u64)>,
) -> bool {
    let fuel = a.vm.fuel;
    let full = length == 5;
    &&& measured.len() == 6
    &&& measured[0].0 == seq![a.slots[4].value] && measured[0].1+1 == fuel
    &&& measured[1].0 == seq![length] && measured[1].1+4 == fuel
    &&& measured[2].0 == seq![length, 5u64] && measured[2].1+5 == fuel
    &&& measured[3].0 == seq![full as u64] && measured[3].1+9 == fuel
    &&& measured[4].0.len() == 0 && measured[4].1+10 == fuel
    &&& measured[5].0.len() == 0 && measured[5].1+(if full {10int} else {11int}) == fuel
}

pub(crate) open spec fn ordinary_field_count_records(
    a: ModeMachine, length: u64, eq: OrdinarySpaceReceipt, condition: OrdinarySpaceReceipt,
) -> bool {
    &&& ordinary_space_numeric(a.segment, 10, expansion::lit(length), expansion::lit(5), eq)
    &&& eq.1.0.value == (length == 5) as u64
    &&& condition.2.shaped()
    &&& expansion::transition(&eq.2, &condition.2, expansion::Expansion::Condition(eq.1.0),
        Ok((condition.0, Some(condition.1))))
}

#[verifier::spinoff_prover]
proof fn ordinary_field_count_turns(
    fs: Seq<Function>, bytes: Seq<u8>, fields: usize, a: ModeMachine, heaps: Seq<ReplayHeap>,
    length: u64, measured: Seq<(Seq<u64>, u64)>, eq: OrdinarySpaceReceipt, condition: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires ordinary_field_count_site(fs, fields), valid_program(fs, PRIMITIVES@),
        a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 74, base: 0, depth: 4 }),
        a.slots.len() == 7 && a.vm.stack.len() == 0,
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() <= usize::MAX && a.segment.shaped(),
        a.heap.handle(a.slots[4].value as int) && !crate::buffer_rules::is_stream_spec(0, a.slots[4].value),
        length == a.heap.words()[a.slots[4].value as int]@.len() <= 524288,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() <= quota(),
        ordinary_field_count_measured(a, length, measured), ordinary_field_count_records(a, length, eq, condition),
    ensures ({
        let b = visit.last();
        let full = length == 5;
        &&& ordinary_field_local_visit(fs, bytes, visit)
        &&& visit[0] == a && visit.len() == if full { 7nat } else { 9nat }
        &&& forall |i: int| 0 <= i < visit.len() ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
            &&& x.vm.frame.pc == if i < 5 { 74+i } else if full {
                if i == 5 { 79int } else { 83int }
            } else {
                if i == 5 { 81int } else if i == 6 { 82int } else if i == 7 { 2int } else { 3int }
            }
        })
        &&& visit[4].vm.stack == seq![eq.1.0] && visit[4].segment == eq.2
        &&& b == (ModeMachine { vm: b.vm, segment: condition.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if full { 83 } else { 3 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == measured[5].1
    }),
{
    let (measure, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 4, measured[0].1 as usize);
    let limit = ordinary_parse_read_word(fs, bytes, measure, heaps, 13, length, measured[1].1 as usize);
    let compare = ordinary_parse_push(fs, bytes, limit, heaps, 5, measured[2].1 as usize);
    assert(compare.vm.stack =~= seq![arg(length), arg(5)]);
    let test = ordinary_parse_recorded_numeric(fs, bytes, compare, heaps, 10, measured[3], eq.2, (eq.0, eq.1));
    let branch = ordinary_parse_recorded_if(fs, bytes, test, heaps, 81, measured[4].1 as usize, condition.2,
        (condition.0, condition.1));
    let prefix = seq![a, measure, limit, compare, test, branch];
    let visit;
    if length == 5 {
        let last = ordinary_line_break(fs, bytes, branch, heaps, 83);
        visit = prefix.push(last);
        assert(mode_turn(fs, bytes, visit[5], visit[6], moved()));
    } else {
        let back = ordinary_field_zero_jump(fs, bytes, branch, heaps, 82);
        let head = ordinary_field_zero_jump(fs, bytes, back, heaps, 2);
        let last = ordinary_parse_guard_loop(fs, bytes, head, heaps, measured[5].1 as usize);
        visit = prefix.push(back).push(head).push(last);
        assert(mode_turn(fs, bytes, visit[5], visit[6], moved()));
        assert(mode_turn(fs, bytes, visit[6], visit[7], moved()));
        assert(mode_turn(fs, bytes, visit[7], visit[8], moved()));
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies
        #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i < 5 {
            assert(visit[0] == a && visit[1] == measure && visit[2] == limit && visit[3] == compare);
            assert(visit[4] == test && visit[5] == branch);
        }
    }
    assert forall |i: int| 0 <= i < visit.len() implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, segment: x.segment, ..a })
        &&& x.vm.frame.pc == if i < 5 { 74+i } else if length == 5 {
            if i == 5 { 79int } else { 83int }
        } else {
            if i == 5 { 81int } else if i == 6 { 82int } else if i == 7 { 2int } else { 3int }
        }
    }) by {
        if i < 6 {
            assert(visit[0] == a && visit[1] == measure && visit[2] == limit && visit[3] == compare);
            assert(visit[4] == test && visit[5] == branch);
        }
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies ({
        let point = #[trigger] visit[i];
        &&& point.callers == visit[0].callers
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    }
    visit
}

// FieldCount carries the semantic heap history. Keep the read-only Len
// snapshot in the recorded path and show exactly which snapshot it adds.
#[verifier::spinoff_prover]
proof fn ordinary_field_count_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int,
    fields: usize, full: bool,
) -> (count: FieldCount)
    requires ordinary_field_count_site(fs, fields), mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let n = if full {6int} else {8int};
            &&& 120 <= j && j+n+1 == w.len() == path.v.len()
            &&& forall |i: int| j <= i <= j+n ==> ({
                let x = #[trigger] w[i];
                &&& x.id == fields && x.callers == w[j].callers && x.slots == w[j].slots
                &&& x.vm.frame.pc == if i < j+5 { 74+i-j } else if full {
                    if i == j+5 { 79int } else { 83int }
                } else {
                    if i == j+5 { 81int } else if i == j+6 { 82int } else if i == j+7 { 2int } else { 3int }
                }
            })
            &&& (w[j+4].vm.stack.last().value != 0) == full
        }),
    ensures ({
        let v = path.v;
        let last = v.last();
        &&& count.start == v[j] && count.steps(fs, fields)
        &&& count.measure == v[j+1].active.vm && count.limit == v[j+2].active.vm
        &&& count.compare == v[j+3].active.vm && count.test == v[j+4].active.vm
        &&& count.branch == v[j+5].active.vm
        &&& count.again == if full { None } else { Some((v[j+6].active.vm, v[j+7].active.vm)) }
        &&& count.next == (RowPoint { heaps: v[j].heaps, ..last })
        &&& last.heaps == v[j].heaps.push(v[j].heaps.last())
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let s = path.seg;
    let n = if full {6int} else {8int};
    let start = v[j];
    let measured = v[j+1];
    let read = v[j+2];
    assert(v[j+n] == v.last());
    assert forall |i: int| j <= i <= j+n implies
        (#[trigger] v[i]).active.id == fields
            && v[i].active.vm.frame.pc == w[i].vm.frame.pc
            && v[i].active.slots == start.active.slots && v[i].callers == start.callers by {
        assert(v[i] == w[i].launch_point(v[i].heaps) && v[j] == w[j].launch_point(start.heaps));
    }
    assert(v[j].active.id == fields && v[j].active.vm.frame.pc == 74);
    assert(v[j+1].active.id == fields && v[j+1].active.vm.frame.pc == 75);
    assert(v[j+2].active.id == fields && v[j+2].active.vm.frame.pc == 76);
    assert(v[j+3].active.id == fields && v[j+3].active.vm.frame.pc == 77);
    assert(v[j+4].active.id == fields && v[j+4].active.vm.frame.pc == 78);
    assert(start.active.kind(fs) == Kind::Local(Local::Get(4)) && measured.active.kind(fs) == Kind::Op(13));
    assert(read.active.kind(fs) == Kind::Local(Local::Push(5)) && v[j+3].active.kind(fs) == Kind::Op(10));
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_heap_step(fs, bytes, start, measured);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_heap_step(fs, bytes, measured, read);
    assert(read.heaps == start.heaps.push(start.heaps.last()));
    assert forall |i: int| j+2 <= i < j+n implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        let t = i-j;
        assert(t == 2 || t == 3 || t == 4 || t == 5 || t == 6 || t == 7);
        assert(v[i].active.id == fields && v[i].active.vm.frame.pc == w[i].vm.frame.pc);
    }
    ordinary_parse_count_history(fs, bytes, v, j+2, j+n);
    start.launch_vm_data(fs, bytes, measured);
    measured.launch_vm_data(fs, bytes, read);
    let ready = measured.dispatch_input(fs, read);
    assert(measured.moved(fs, bytes, read, ready));
    measured.launch_vm_buffer(fs, bytes, read, ready);
    assert(ready == (ReplayState { frame: measured.active.vm.frame, ..read.active.vm }));
    ordinary_parse_guard_edge(fs, bytes, v, j+2);
    read.launch_vm_data(fs, bytes, v[j+3]);
    reveal(string_local);
    ordinary_parse_guard_edge(fs, bytes, v, j+3);
    RowTrace::ordinary_operation_on(fs, bytes, v, s, j+3);
    assert(exists |before: &ReplaySegment, after: &ReplaySegment| #[trigger]
        record_result(Kind::Op(10), v[j+3].active.vm, v[j+4].active.vm, before, after)) by {
        assert(record_result(Kind::Op(10), v[j+3].active.vm, v[j+4].active.vm, &s[j+3], &s[j+4]));
    }
    RowTrace::launch_vm_numeric(fs, bytes, v[j+3], v[j+4], 10);
    ordinary_parse_guard_edge(fs, bytes, v, j+4);
    ordinary_parse_guard_edge(fs, bytes, v, j+5);
    if !full {
        ordinary_parse_guard_edge(fs, bytes, v, j+6);
        ordinary_parse_guard_edge(fs, bytes, v, j+7);
    }
    assert(v[j+4].active.vm == w[j+4].vm);
    reveal(FieldCount::steps);
    FieldCount {
        start,
        measure: measured.active.vm,
        limit: read.active.vm,
        compare: v[j+3].active.vm,
        test: v[j+4].active.vm,
        branch: v[j+5].active.vm,
        again: if full { None } else { Some((v[j+6].active.vm, v[j+7].active.vm)) },
        next: RowPoint { heaps: start.heaps, ..v.last() },
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_count_path(
    fs: Seq<Function>, bytes: Seq<u8>, fields: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, length: u64,
    measured: Seq<(Seq<u64>, u64)>, eq: OrdinarySpaceReceipt, condition: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath, FieldCount))
    requires ordinary_field_count_site(fs, fields), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && w.len() == path.v.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let table = a.slots[4].value;
            &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 74, base: 0, depth: 4 })
            &&& a.slots.len() == 7 && a.vm.stack.len() == 0
            &&& a.heap.handle(table as int) && !crate::buffer_rules::is_stream_spec(0, table)
            &&& length == a.heap.words()[table as int]@.len() <= 524288
            &&& ordinary_field_count_measured(a, length, measured)
            &&& ordinary_field_count_records(a, length, eq, condition)
        }),
    ensures ({
        let (turns, answers, extended, count) = out;
        let a = w.last();
        let b = turns.last();
        let full = length == 5;
        let n = if full {6int} else {8int};
        &&& turns.len() == w.len()+n && answers.len() == o.len()+n
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& b == (ModeMachine { vm: b.vm, segment: condition.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if full { 83 } else { 3 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == measured[5].1
        &&& extended.seg.last() == b.segment
        &&& count.start == path.v.last() && count.steps(fs, fields)
        &&& count.next == (RowPoint { heaps: path.v.last().heaps, ..extended.v.last() })
        &&& extended.v.last().heaps == path.v.last().heaps.push(path.v.last().heaps.last())
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_space_prefix_state(fs, bytes, w, path);
    crate::buffer_rules::replay_limits();
    let a = w.last();
    assert(a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT + 1 <= usize::MAX);
    let visit = ordinary_field_count_turns(fs, bytes, fields, a, path.v.last().heaps,
        length, measured, eq, condition);
    let j = w.len()-1;
    let full = length == 5;
    let n = if full {6int} else {8int};
    assert forall |i: int| 0 <= i < visit.len()-1 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].id == a.id);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i <= j+n implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.callers == turns[j].callers && x.slots == turns[j].slots
        &&& x.vm.frame.pc == if i < j+5 { 74+i-j } else if full {
            if i == j+5 { 79int } else { 83int }
        } else {
            if i == j+5 { 81int } else if i == j+6 { 82int } else if i == j+7 { 2int } else { 3int }
        }
    }) by {
        assert(turns[i] == visit[i-j]);
    }
    assert(turns[j+4] == visit[4] && turns.last() == visit.last());
    assert((turns[j+4].vm.stack.last().value != 0) == full);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+n);
    assert(extended.seg.last() == extended.seg[j+n]);
    let count = ordinary_field_count_projection(fs, bytes, turns, extended, j, fields, full);
    assert(extended.v[j] == path.v.last());
    (turns, answers, extended, count)
}

pub(crate) open spec fn ordinary_field_write_span(
    v: Seq<RowPoint>, fields: usize, start: int, last: int,
) -> bool {
    &&& 0 <= start <= last < v.len()
    &&& forall |i: int| start <= i <= last ==> ({
        let p = #[trigger] v[i];
        &&& p.active.id == fields && p.active.vm.frame.pc == 66+i-start
        &&& p.active.slots == v[start].active.slots && p.callers == v[start].callers
    })
}

// A successful Slice or append adds one state in the original field frame.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_write_extend(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    turns: Seq<ModeMachine>, extended: DrivePath, fields: usize, j: int,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        mode_zero_parse_prefix(fs, bytes, turns, extended),
        w.len() == path.v.len() && turns.len() == extended.v.len(),
        ordinary_field_write_span(path.v, fields, j, path.v.len()-1),
        extended.v.len() == path.v.len()+1,
        extended.v.take(path.v.len() as int) == path.v,
        turns.last().id == fields && turns.last().vm.frame.pc == 66+path.v.len()-j,
        turns.last().slots == w.last().slots && turns.last().callers == w.last().callers,
    ensures ordinary_field_write_span(extended.v, fields, j, path.v.len() as int),
{
    let v = path.v;
    let end = extended.v;
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_parse_path_heap(fs, bytes, turns, extended);
    reveal(ModeMachine::launch_point);
    let i = v.len()-1;
    assert(end[i+1].active.slots == v[i].active.slots && end[i+1].callers == v[i].callers);
    assert forall |k: int| j <= k < v.len() implies #[trigger] end[k] == v[k] by {
        assert(end.take(v.len() as int)[k] == end[k]);
    }
}

// Recover the successful buffer transition with the original stack and both heap versions.
#[verifier::spinoff_prover]
proof fn ordinary_field_write_edge(
    fs: Seq<Function>, bytes: Seq<u8>, a: RowPoint, b: RowPoint,
)
    requires a.vm_step(fs, bytes, b), matches!(a.active.kind(fs), Kind::Op(16 | 19)),
    ensures ({
        let x = a.active.vm;
        let y = b.active.vm;
        let k = a.active.kind(fs);
        let after = b.heaps.last();
        &&& b.heaps == a.heaps.push(after) && after.valid()
        &&& buffer_transition(k, seq![], &a.heaps.last(), &after, x.frame.base,
            x.stack, y.stack, x.fuel, y.fuel, Ok(()))
        &&& step_result::<()>(fs, a.active.id as int, ReplayState { frame: x.frame, ..y },
            y, Ok(ReplayProgress::Moved))
    }),
{
    a.launch_vm_data(fs, bytes, b);
    let ready = a.dispatch_input(fs, b);
    assert(ready == (ReplayState { frame: a.active.vm.frame, ..b.active.vm }));
    assert(a.moved(fs, bytes, b, ready));
    a.launch_vm_buffer(fs, bytes, b, ready);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_append_witness(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, fields: usize, start: int,
) -> (append: FieldAppend)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_field_write_span(path.v, fields, start, start+8),
        ({
            let c = fs[fields as int].code@;
            &&& fields < fs.len() && 74 < c.len()
            &&& c[66].kind == Kind::Local(Local::Get(4))
            &&& c[67].kind == Kind::Local(Local::Get(0))
            &&& c[68].kind == Kind::Local(Local::Get(6))
            &&& c[69].kind == Kind::Local(Local::Get(1))
            &&& c[70].kind == Kind::Local(Local::Get(6))
            &&& c[71].kind == Kind::Op(1) && c[72].kind == Kind::Op(19) && c[73].kind == Kind::Op(16)
        }),
    ensures append.steps(fs, fields),
        append.start == path.v[start] && append.next == path.v[start+8],
        append.states.len() == 9 &&
            forall |i: int| 0 <= i < 9 ==> #[trigger] append.states[i] == path.v[start+i].active.vm,
        append.copy == path.v[start+7].heaps.last(),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let v = path.v;
    let seg = path.seg;
    let a = v[start];
    let states = Seq::new(9, |i: int| v[start+i].active.vm);
    assert forall |i: int| start <= i < start+5 implies
        parse_local(fs, fields, (#[trigger] v[i]).active.vm, v[i+1].active.vm, a.active.slots, a.active.slots) by {
        let pc = i-start;
        assert(pc == 0 || pc == 1 || pc == 2 || pc == 3 || pc == 4);
        assert(v[i].active.id == fields && v[i].active.vm.frame.pc == 66+pc);
        ordinary_parse_guard_edge(fs, bytes, v, i);
        v[i].launch_vm_data(fs, bytes, v[i+1]);
        reveal(string_local);
    }
    let sub = start+5;
    assert(v[sub].active.id == fields && v[sub].active.vm.frame.pc == 71);
    ordinary_parse_guard_edge(fs, bytes, v, sub);
    RowTrace::ordinary_operation_on(fs, bytes, v, seg, sub);
    assert(exists |before: &ReplaySegment, after: &ReplaySegment| #[trigger]
        record_result(Kind::Op(1), v[sub].active.vm, v[sub+1].active.vm, before, after)) by {
        assert(record_result(Kind::Op(1), v[sub].active.vm, v[sub+1].active.vm, &seg[sub], &seg[sub+1]));
    }
    RowTrace::launch_vm_numeric(fs, bytes, v[sub], v[sub+1], 1);
    assert(FieldAppend::loads(fs, fields, a, states, 5));
    reveal(FieldAppend::prepare);
    assert(FieldAppend::prepare(fs, fields, a, states));

    let copy = start+6;
    let push = start+7;
    assert forall |i: int| start <= i < copy implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        let pc = i-start;
        assert(pc == 0 || pc == 1 || pc == 2 || pc == 3 || pc == 4 || pc == 5);
        assert(v[i].active.id == fields && v[i].active.vm.frame.pc == 66+pc);
    }
    ordinary_parse_count_history(fs, bytes, v, start, copy);
    assert(v[copy].active.id == fields && v[copy].active.vm.frame.pc == 72);
    assert(v[push].active.id == fields && v[push].active.vm.frame.pc == 73);
    ordinary_parse_guard_edge(fs, bytes, v, copy);
    ordinary_parse_guard_edge(fs, bytes, v, push);
    ordinary_field_write_edge(fs, bytes, v[copy], v[push]);
    ordinary_field_write_edge(fs, bytes, v[push], v[push+1]);
    let next = v[start+8];
    let first_heap = v[push].heaps.last();
    assert(next.heaps == a.heaps.push(first_heap).push(next.heaps.last()));
    assert(next.active.id == fields && next.active.slots == a.active.slots && next.callers == a.callers);
    assert(FieldAppend::sliced(fs, fields, a, states, &first_heap));
    reveal(FieldAppend::steps);
    FieldAppend { start: a, states, copy: first_heap, next }
}

// Bind the three results of the original Get/Text/append to one child
// frame. The receiver has already performed the writes.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_name_cell_iteration(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize, i: int,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>,
    start: usize, end: usize,
    get: (Seq<u64>, u64), text: (Seq<u64>, u64), appended: (Seq<u64>, u64),
    text_heap: ModeHeap, final_heap: ModeHeap,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, Seq<RowPoint>))
    requires 0 <= i < 33 && w.len() == 14 + 3*i && o.len() == 13 + 3*i,
        ordinary_after_second_mode(fs, bytes, w, o, 5, 13 + 3*i),
        main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
        names < fs.len() && 5 + 3*i < fs[names as int].code@.len(),
        fs[names as int].code@[3 + 3*i].kind == (Kind::Text { start, end }),
        start <= end <= bytes.len(),
        ({
            let a = w[13 + 3*i];
            let literal = bytes.subrange(start as int, end as int);
            &&& a.id == names && a.vm.frame == (crate::control::ReplayFrame { pc: (2 + 3*i) as usize, base: 2, depth: 2 })
            &&& a.vm.stack.len() == 2 && values(a.vm.stack) == seq![1u64, 6u64]
            &&& a.vm.fuel + 5*i == 499999976
            &&& a.slots == seq![ReplayWord { value: 7, origin: None }]
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.size() == 8 + i && a.heap.words()[7]@.len() == i
            &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            &&& crate::mode_heap::covered(&heaps.last(), &a.heap)
            &&& heaps.last().used() + literal.len() + 1 <= quota()
            &&& get.0 == values(a.vm.stack).push(7) && get.1 + 1 == a.vm.fuel
            &&& text.0 == get.0.push((8 + i) as u64) && text.1 + 1 == get.1
            &&& appended.0 == values(a.vm.stack) && appended.1 + 3 == text.1
            &&& text_heap.valid() && text_heap.kind() == 0 && text_heap.balanced()
            &&& final_heap.valid() && final_heap.kind() == 0 && final_heap.balanced()
            &&& a.heap.text_effect(&text_heap, literal, Ok((8 + i) as usize))
            &&& text_heap.appended(&final_heap, 7, seq![(8 + i) as u64], Ok(()))
        }),
    ensures ({
        let (turns, answers, rows) = out;
        let row = rows[3];
        let a = w[13 + 3*i];
        let b = turns[14 + 3*i];
        let c = turns[15 + 3*i];
        let d = turns[16 + 3*i];
        let literal = bytes.subrange(start as int, end as int);
        &&& turns.len() == 17 + 3*i && answers.len() == 16 + 3*i
        &&& turns.take(14 + 3*i) == w && answers.take(13 + 3*i) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 16 + 3*i)
        &&& answers[13 + 3*i].told is Moved && answers[13 + 3*i].fault is None
        &&& answers[14 + 3*i].told is Moved && answers[14 + 3*i].fault is None
        &&& answers[15 + 3*i].told is Moved && answers[15 + 3*i].fault is None
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& c == (ModeMachine { vm: c.vm, heap: text_heap, ..a })
        &&& d == (ModeMachine { vm: d.vm, heap: final_heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (3 + 3*i) as usize, ..a.vm.frame })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: (4 + 3*i) as usize, ..a.vm.frame })
        &&& d.vm.frame == (crate::control::ReplayFrame { pc: (5 + 3*i) as usize, ..a.vm.frame })
        &&& values(b.vm.stack) == get.0 && b.vm.fuel == get.1
        &&& values(c.vm.stack) == text.0 && c.vm.fuel == text.1
        &&& d.vm.stack == a.vm.stack && values(d.vm.stack) == appended.0 && d.vm.fuel == appended.1
        &&& d.vm.fuel + 5 == a.vm.fuel
        &&& d.vm.fuel + 5 * (i+1) == 499999976
        &&& final_heap.free() + 8 * (literal.len() + 1) == a.heap.free()
        &&& final_heap.active() == a.heap.active() + literal.len() + 1
        &&& final_heap.words().len() == 9 + i && final_heap.words()[7]@ == a.heap.words()[7]@.push((8 + i) as u64)
        &&& final_heap.words()[8 + i]@ == ascii_column(crate::business_verdict::names()[i])
        &&& (forall |j: int| 0 <= j < 8 + i && j != 7 ==> #[trigger] final_heap.words()[j] == a.heap.words()[j])
        &&& rows.len() == 4 && rows[0] == a.launch_point(heaps)
        &&& rows[1] == b.launch_point(heaps)
        &&& rows[2] == c.launch_point(row.heaps.take(heaps.len() as int + 1))
        &&& rows[3] == d.launch_point(row.heaps)
        &&& rows[0].vm_step(fs, bytes, rows[1]) && rows[1].vm_step(fs, bytes, rows[2])
        &&& rows[2].vm_step(fs, bytes, row)
        &&& row.active == (RowFrame { id: names, vm: d.vm, slots: a.slots })
        &&& row.callers == rows[0].callers
        &&& row.files == a.files && row.heaps.len() == heaps.len() + 2
        &&& row.heaps.take(heaps.len() as int) == heaps
        &&& row.heaps.last().valid() && row.heaps.last().words() == final_heap.words()
        &&& crate::mode_heap::covered(&row.heaps.last(), &final_heap)
        &&& row.heaps.last().used() <= heaps.last().used() + literal.len() + 1
    }),
{
    ordinary_name_cell_at(fs, bytes, main, names, render, i);
    let a = w[13 + 3*i];
    let literal = bytes.subrange(start as int, end as int);
    let (b, got) = ordinary_name_cell_get(fs, bytes, a, heaps, get.1 as usize);
    let k = Kind::Text { start, end };
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: (4 + 3*i) as usize, ..a.vm.frame },
        stack: b.vm.stack.push(arg((8 + i) as u64)), fuel: text.1 as usize,
    };
    let c = ModeMachine { vm, heap: text_heap, ..a };
    let text_result: crate::mode_heap::ModeResult = Ok(Some(arg((8 + i) as u64)));
    crate::procedure::buffer_arity(k);
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &text_heap, Seq::empty(), text_result));
    assert(b.vm.stack.take(3) =~= b.vm.stack);
    assert(mode_completion(k, bytes, b, c, text_result, Ok(())));
    crate::procedure::value_limit();
    let (text_heaps, copied) = ordinary_buffer_finish(fs, bytes, b, c, heaps, text_result);

    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: (5 + 3*i) as usize, ..a.vm.frame },
        stack: a.vm.stack, fuel: appended.1 as usize,
    };
    let d = ModeMachine { vm, heap: final_heap, ..a };
    let k = Kind::Op(16);
    let append_result: crate::mode_heap::ModeResult = Ok(None);
    crate::audit_rules::buffer_rows();
    crate::procedure::buffer_arity(k);
    assert(c.vm.stack.subrange(2, 4) =~= seq![arg(7), arg((8 + i) as u64)]);
    assert(c.vm.stack.take(2) =~= a.vm.stack);
    assert(crate::mode_heap::mode_effect(k, bytes, &text_heap, &final_heap,
        c.vm.stack.subrange(2, 4), append_result));
    assert(mode_completion(k, bytes, c, d, append_result, Ok(())));
    let (tail, written) = ordinary_buffer_finish(fs, bytes, c, d, text_heaps, append_result);
    ordinary_name_cell_words(a.heap, text_heap, final_heap, literal, i);
    assert(values(b.vm.stack) =~= get.0 && values(c.vm.stack) =~= text.0);
    let (turns, answers) = ordinary_name_cell_answers(fs, bytes, w, o, 13 + 3*i, (b, got), (c, copied), (d, written));
    assert(literal == crate::business_verdict::names()[i]);
    let row = d.launch_point(tail);
    assert(tail.take(heaps.len() as int + 1) =~= text_heaps);
    assert(tail.take(heaps.len() as int) =~= heaps);
    (turns, answers, seq![a.launch_point(heaps), b.launch_point(heaps), c.launch_point(text_heaps), row])
}


// Bind the three results of the original Get/Text/append to one child
// frame. The receiver has already performed the writes.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_name_cell_round(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>,
    start: usize, end: usize,
    get: (Seq<u64>, u64), text: (Seq<u64>, u64), appended: (Seq<u64>, u64),
    text_heap: ModeHeap, final_heap: ModeHeap,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, RowPoint))
    requires w.len() == 14 && o.len() == 13,
        ordinary_after_second_mode(fs, bytes, w, o, 5, 13),
        main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
        names < fs.len() && 5 < fs[names as int].code@.len(),
        fs[names as int].code@[3].kind == (Kind::Text { start, end }),
        start <= end <= bytes.len(),
        ({
            let a = w[13];
            let literal = bytes.subrange(start as int, end as int);
            &&& a.id == names && a.vm.frame == (crate::control::ReplayFrame { pc: 2, base: 2, depth: 2 })
            &&& a.vm.stack.len() == 2 && values(a.vm.stack) == seq![1u64, 6u64]
            &&& a.vm.fuel == 499999976
            &&& a.slots == seq![ReplayWord { value: 7, origin: None }]
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.size() == 8 && a.heap.words()[7]@.len() == 0
            &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            &&& crate::mode_heap::covered(&heaps.last(), &a.heap)
            &&& heaps.last().used() + literal.len() + 1 <= quota()
            &&& get.0 == values(a.vm.stack).push(7) && get.1 + 1 == a.vm.fuel
            &&& text.0 == get.0.push(8) && text.1 + 1 == get.1
            &&& appended.0 == values(a.vm.stack) && appended.1 + 3 == text.1
            &&& text_heap.valid() && text_heap.kind() == 0 && text_heap.balanced()
            &&& final_heap.valid() && final_heap.kind() == 0 && final_heap.balanced()
            &&& a.heap.text_effect(&text_heap, literal, Ok(8))
            &&& text_heap.appended(&final_heap, 7, seq![8u64], Ok(()))
        }),
    ensures ({
        let (turns, answers, row) = out;
        let a = w[13];
        let b = turns[14];
        let c = turns[15];
        let d = turns[16];
        let literal = bytes.subrange(start as int, end as int);
        &&& turns.len() == 17 && answers.len() == 16
        &&& turns.take(14) == w && answers.take(13) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 16)
        &&& answers[13].told is Moved && answers[13].fault is None
        &&& answers[14].told is Moved && answers[14].fault is None
        &&& answers[15].told is Moved && answers[15].fault is None
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& c == (ModeMachine { vm: c.vm, heap: text_heap, ..a })
        &&& d == (ModeMachine { vm: d.vm, heap: final_heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 3, ..a.vm.frame })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 4, ..a.vm.frame })
        &&& d.vm.frame == (crate::control::ReplayFrame { pc: 5, ..a.vm.frame })
        &&& values(b.vm.stack) == get.0 && b.vm.fuel == get.1
        &&& values(c.vm.stack) == text.0 && c.vm.fuel == text.1
        &&& d.vm.stack == a.vm.stack && values(d.vm.stack) == appended.0 && d.vm.fuel == appended.1
        &&& d.vm.fuel + 5 == a.vm.fuel
        &&& final_heap.free() + 8 * (literal.len() + 1) == a.heap.free()
        &&& final_heap.active() == a.heap.active() + literal.len() + 1
        &&& final_heap.words().len() == 9 && final_heap.words()[7]@ == seq![8u64]
        &&& final_heap.words()[8]@ == Seq::new(literal.len(), |i: int| literal[i] as u64)
        &&& row.active == (RowFrame { id: names, vm: d.vm, slots: a.slots })
        &&& row == d.launch_point(row.heaps)
        &&& row.files == a.files && row.heaps.len() == heaps.len() + 2
        &&& row.heaps.take(heaps.len() as int) == heaps
        &&& row.heaps.last().valid() && row.heaps.last().words() == final_heap.words()
        &&& crate::mode_heap::covered(&row.heaps.last(), &final_heap)
        &&& row.heaps.last().used() <= heaps.last().used() + literal.len() + 1
    }),
{
    let (turns, answers, rows) = ordinary_name_cell_iteration(
        fs, bytes, main, names, render, 0, w, o, heaps,
        start, end, get, text, appended, text_heap, final_heap,
    );
    let literal = bytes.subrange(start as int, end as int);
    ordinary_name_cell_at(fs, bytes, main, names, render, 0);
    assert(literal == crate::business_verdict::names()[0]);
    assert(w[13].heap.words()[7]@ =~= Seq::<u64>::empty());
    assert(final_heap.words()[7]@ =~= seq![8u64]);
    (turns, answers, rows[3])
}

// The post-heaps are the physical copy and append. Unpack their existing
// effects to keep the single table entry and its target literal together.
proof fn ordinary_name_cell_words(a: ModeHeap, b: ModeHeap, c: ModeHeap, literal: Seq<u8>, i: int)
    requires a.kind() == 0 && 0 <= i < 33 && a.size() == 8 + i,
        a.text_effect(&b, literal, Ok((8 + i) as usize)), b.appended(&c, 7, seq![(8 + i) as u64], Ok(())),
    ensures c.words().len() == 9 + i && c.words()[7]@ == a.words()[7]@.push((8 + i) as u64),
        c.words()[8 + i]@ == Seq::new(literal.len(), |i: int| literal[i] as u64),
        c.free() + 8 * (literal.len() + 1) == a.free(),
        c.active() == a.active() + literal.len() + 1,
        forall |j: int| 0 <= j < 8 + i && j != 7 ==> #[trigger] c.words()[j] == a.words()[j],
{
    let one = seq![(8 + i) as u64];
    let n = choose |n: int| #[trigger] b.stopped(7, one, n, Ok(())) && b.paid(&c, 7, n)
        && b.edited(&c, 7, b.words()[7]@ + one.take(n));
    assert(n == 1);
    assert(one.take(n) =~= one);
    assert(b.words()[7] == a.words()[7] && c.words()[8 + i] == b.words()[8 + i]);
    assert(c.words()[7]@ =~= a.words()[7]@.push((8 + i) as u64));
    assert forall |j: int| 0 <= j < 8 + i && j != 7 implies #[trigger] c.words()[j] == a.words()[j] by {
        assert(c.words()[j] == b.words()[j] && b.words()[j] == a.words()[j]);
    }
}

proof fn ordinary_name_cell_answers(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, n: int,
    b: (ModeMachine, ModeAnswer), c: (ModeMachine, ModeAnswer), d: (ModeMachine, ModeAnswer),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires n >= 13 && w.len() == n + 1 && o.len() == n,
        ordinary_after_second_mode(fs, bytes, w, o, 5, n),
        mode_turn(fs, bytes, w[n], b.0, b.1) && mode_turn(fs, bytes, b.0, c.0, c.1)
            && mode_turn(fs, bytes, c.0, d.0, d.1),
        b.1 == moved() && c.1 == moved() && d.1 == moved(),
    ensures out.0.len() == n + 4 && out.1.len() == n + 3,
        out.0.take(n+1) == w && out.1.take(n) == o,
        out.0[n+1] == b.0 && out.0[n+2] == c.0 && out.0[n+3] == d.0,
        out.1[n] == b.1 && out.1[n+1] == c.1 && out.1[n+2] == d.1,
        ordinary_after_second_mode(fs, bytes, out.0, out.1, 5, n + 3),
{
    let turns = w.push(b.0).push(c.0).push(d.0);
    let answers = o.push(b.1).push(c.1).push(d.1);
    assert(turns.take(n+1) =~= w && answers.take(n) =~= o);
    assert forall |i: int| 5 <= i < n + 3 implies #[trigger] turned(fs, bytes, turns, answers, i)
        && answers[i] == moved() by {
        if i < n { assert(turned(fs, bytes, w, o, i)); }
    }
    (turns, answers)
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

// The final Get reads the slot written at entry. Finish resumes the
// suspended caller in the same round without spending another tick.
pub(crate) proof fn ordinary_names_exit_code(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
)
    requires main_render_code(fs, bytes, main, names, render),
    ensures names < fs.len(),
        fs[names as int].code@.len() == 103,
        fs[names as int].code@[101].kind == Kind::Local(Local::Get(0)),
        fs[names as int].code@[102].kind == Kind::Finish,
{
    reveal(main_render_code);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_names_resume(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, value: u64, fuel: usize,
) -> (out: (ModeMachine, ModeMachine, ModeAnswer, RowPoint))
    requires main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
        a.id == names && a.vm.frame == (crate::control::ReplayFrame { pc: 101, base: 2, depth: 2 }),
        a.vm.stack.len() == 2 && a.slots == seq![ReplayWord { value, origin: None }],
        a.vm.fuel == fuel + 1, a.segment.shaped(), a.heap.kind() == 0,
        a.callers.len() == 1 && a.callers[0].id == main,
        a.callers[0].vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 1 }),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        op_names_table(heaps.last(), value as int),
    ensures ({
        let (b, c, answer, row) = out;
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 102, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(a.slots[0]) && b.vm.fuel == fuel
        &&& c.id == main && c.callers == Seq::<Waiting>::empty() && c.slots == a.callers[0].slots
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 21, ..a.callers[0].vm.frame })
        &&& c.vm.stack == b.vm.stack && c.vm.fuel == fuel
        &&& c.heap == a.heap && c.segment == a.segment && c.files == a.files
        &&& ordinary_after_second_mode(fs, bytes, seq![a, b, c], seq![answer, answer], 0, 2)
        &&& answer.told is Moved && answer.fault is None
        &&& row.active == (RowFrame { id: main, vm: c.vm, slots: c.slots })
        &&& row.callers.len() == 0 && row.heaps == heaps && row.files == a.files
        &&& op_names_table(row.heaps.last(), value as int)
        &&& RowPoint {
            active: RowFrame { id: names, vm: b.vm, slots: b.slots },
            callers: seq![RowFrame { id: main, vm: a.callers[0].vm, slots: a.callers[0].slots }],
            heaps, files: a.files,
        }.resume(fs, row)
    }),
{
    reveal(main_render_code);
    let code = fs[names as int].code@;
    let l = Local::Get(0);
    let k = Kind::Local(l);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, names as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, names as int, 102));
    assert(code[102].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, names as int, 101, false, 0, 1);
    assert(code[101].depth == 0 && code[102].depth == 1);
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 102, ..a.vm.frame },
        stack: a.vm.stack.push(a.slots[0]),
        fuel,
    };
    let b = ModeMachine { vm, ..a };
    let heap = heaps.last();
    let op = Operation::Intrinsic(Ok(()));
    let moved_edge: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let return_edge: DispatchStatus = (Ok(ReplayProgress::Returned), None);
    crate::procedure::value_limit();
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, code.len() as usize, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, moved_edge));
    assert(a.on(heap).b.applied(k, REPLAY_MODE, bytes, b.on(heap).b, op));
    assert(a.on(heap).b.control(k, code.len() as usize, b.on(heap).b, op, Some(moved_edge)));
    assert(host(fs, bytes, a.on(heap), b.on(heap), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);

    let parent = a.callers[0];
    let c = ModeMachine {
        id: parent.id,
        vm: ReplayState { frame: crate::control::ReplayFrame { pc: 21, ..parent.vm.frame }, ..vm },
        slots: parent.slots,
        callers: Seq::empty(),
        ..b
    };
    let mid = b.on(heap).b;
    let at = DataBoundary { vm: ReplayState { frame: parent.vm.frame, ..vm }, slots: parent.slots, ..mid };
    assert(controlled(Kind::Finish, code.len() as usize, mid, mid, return_edge));
    assert(controlled(Kind::Call(names), fs[main as int].code@.len() as usize, at, c.on(heap).b, moved_edge));
    assert(a.callers.last() == parent && a.callers.drop_last() =~= c.callers);
    assert(resumed(fs, b.callers, mid, c.on(heap), Answer::Moved));
    assert(host(fs, bytes, b.on(heap), c.on(heap), Answer::Moved));
    assert(mode_turn(fs, bytes, b, c, moved()));
    launch_control_edge(fs, bytes, b, c, heaps);
    let row = c.launch_point(heaps);
    assert(b.launch_point(heaps).callers =~= seq![RowFrame { id: main, vm: parent.vm, slots: parent.slots }]);
    assert(turned(fs, bytes, seq![a, b, c], seq![moved(), moved()], 0));
    assert(turned(fs, bytes, seq![a, b, c], seq![moved(), moved()], 1));
    (b, c, moved(), row)
}

pub(crate) proof fn ordinary_names_resume_prefix(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    a: ModeMachine, b: ModeMachine, answer: ModeAnswer,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires w.len() == 113 && o.len() == 112,
        ordinary_after_second_mode(fs, bytes, w, o, 5, 112),
        ordinary_after_second_mode(fs, bytes, seq![w[112], a, b], seq![answer, answer], 0, 2),
    ensures out.0.len() == 115 && out.1.len() == 114,
        out.0.take(113) == w && out.1.take(112) == o,
        out.0[113] == a && out.0[114] == b,
        ordinary_after_second_mode(fs, bytes, out.0, out.1, 5, 114),
{
    let turns = w.push(a).push(b);
    let answers = o.push(answer).push(answer);
    assert(turns.take(113) =~= w && answers.take(112) =~= o);
    assert(turned(fs, bytes, seq![w[112], a, b], seq![answer, answer], 0));
    assert(turned(fs, bytes, seq![w[112], a, b], seq![answer, answer], 1));
    assert forall |i: int| 5 <= i < 114 implies #[trigger] turned(fs, bytes, turns, answers, i)
        && answers[i] == moved() by {
        if i < 112 { assert(turned(fs, bytes, w, o, i)); }
    }
    (turns, answers)
}

// The fixed prefix has at most nine cells of growth on each step. This
// bound is local to launch and does not assume an accounting bound on parse.
#[verifier::spinoff_prover]
proof fn launch_project_prefix(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, h: ModeHeap, r: ReplayHeap, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    main: usize, names: usize, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize, n: nat) -> (out: (Seq<RowPoint>, Seq<ReplaySegment>))
    requires n <= 120, n < w.len(), n <= o.len(),
        root.initial(fs, bytes, 500_000_000), loaded(0, source, table, &r, &h),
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
        let start = launch_start(fs, bytes, source, table, root, 0, r, h);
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
            assert(projected_buffer_kind(k, bytes) && projected_buffer_growth(k, a.vm.stack) <= 9);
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

// The return from op_names left the original three words on the main stack.
// Recover both instruction depths from the checked code at the call site.
pub(crate) proof fn ordinary_launch_tail_code(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
)
    requires main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
    ensures ({
        let code = fs[main as int].code@;
        &&& main < fs.len() && render < main && code.len() == 24
        &&& code[21].kind == Kind::Op(12) && code[21].depth == 3
        &&& code[22].kind == Kind::Call(render) && code[22].depth == 4
        &&& fs[render as int].args == 4 && fs[render as int].slots == 12
    }),
{
    reveal(main_render_code);
    ordinary_names_code(fs, bytes, main, names, render);
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 20, false, 0, 1);
    assert(fs[main as int].code@[21].depth == 3);
    crate::procedure::next_depth(fs, PRIMITIVES@, main as int, 21, false, 0, 1);
}

// Use the heap returned by the actual buf, including the empty handle,
// at either the end of main or the beginning of parse.
#[verifier::spinoff_prover]
proof fn ordinary_launch_tail_open(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    heap: ModeHeap, fuel: usize,
) -> (out: (ModeMachine, RowPoint))
    requires a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Op(12),
        a.vm.frame.base == 0 && a.vm.stack.len() <= 3,
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == a.vm.stack.len(),
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
            && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap),
        fuel + 2 == a.vm.fuel,
        a.heap.text_effect(&heap, Seq::empty(), Ok(a.heap.size() as usize)),
    ensures ({
        let (b, q) = out;
        &&& b == (ModeMachine { vm: b.vm, heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(arg(a.heap.size() as u64)) && b.vm.fuel == fuel
        &&& mode_turn(fs, bytes, a, b, moved())
        &&& q == b.launch_point(q.heaps) && q.heaps == heaps.push(q.heaps.last())
        &&& q.heaps.last().valid() && q.heaps.last().words() == heap.words()
        &&& crate::mode_heap::covered(&q.heaps.last(), &heap)
        &&& heaps.last().added(&q.heaps.last(), Seq::empty())
        &&& a.launch_point(heaps).vm_step(fs, bytes, q)
    }),
{
    let k = Kind::Op(12);
    let len = fs[a.id as int].code@.len() as usize;
    let handle = a.heap.size() as u64;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame },
        stack: a.vm.stack.push(arg(handle)), fuel,
    };
    let b = ModeMachine { vm, heap, ..a };
    let result: crate::mode_heap::ModeResult = Ok(Some(arg(handle)));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let h = rebased(&a.heap);
    crate::buffer_rules::replay_limits();
    assert(heaps.last().used() <= quota());
    crate::audit_rules::buffer_rows();
    crate::procedure::buffer_arity(k);
    crate::procedure::value_limit();
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &heap, Seq::empty(), result));
    assert(a.vm.stack.take(a.vm.stack.len() as int) =~= a.vm.stack);
    assert(mode_completion(k, bytes, a, b, result, Ok(())));
    assert(mode_buffered(k, bytes, a, b, Ok(())));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.control(k, len, b.on(h).b, finished(Ok(())), Some(done)));
    assert(mode_host(fs, bytes, a, b, moved()));
    assert(mode_turn(fs, bytes, a, b, moved()));
    let next = launch_buffer_edge(fs, bytes, a, b, heaps);
    let p = a.launch_point(heaps);
    let q = b.launch_point(heaps.push(next));
    p.launch_vm_data(fs, bytes, q);
    p.allocate_word(fs, bytes, q, p.dispatch_input(fs, q));
    (b, q)
}

// The stack is already the whole argument group. The epilogue resumes
// from this exact caller, not a new copy with its arguments removed.
#[verifier::spinoff_prover]
proof fn ordinary_launch_tail_call(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    callee: usize, fuel: usize, observed: Seq<u64>,
) -> (out: (ModeMachine, RowPoint))
    requires valid_program(fs, PRIMITIVES@),
        a.id < fs.len(), callee < a.id, a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Call(callee),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == a.vm.stack.len(),
        a.vm.frame.base == 0 && 1 <= a.vm.frame.depth <= 4,
        a.vm.stack.len() == fs[callee as int].args <= 5 && fuel + fs[callee as int].args == a.vm.fuel,
        a.segment.shaped() && a.heap.kind() == 0,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        observed == crate::procedure_render::entry_slots(fs[callee as int], values(a.vm.stack),
            fs[callee as int].args as nat),
    ensures ({
        let (b, q) = out;
        &&& b.id == callee && b.vm.frame == (crate::control::ReplayFrame {
            pc: 0, base: 0, depth: (a.vm.frame.depth + 1) as usize })
        &&& b.vm.fuel == fuel && b.vm.stack == Seq::<ReplayWord>::empty()
        &&& b.slots.len() == fs[callee as int].slots && values(b.slots) == observed
        &&& b.slots.take(a.vm.stack.len() as int) == a.vm.stack
        &&& b.slots == Seq::new(fs[callee as int].slots as nat,
            |j: int| if j < fs[callee as int].args { a.vm.stack[j] } else { arg(0) })
        &&& b.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
        &&& b.heap == a.heap && b.files == a.files && b.segment == a.segment
        &&& mode_turn(fs, bytes, a, b, moved())
        &&& q == b.launch_point(heaps) && a.launch_point(heaps).call(fs, q)
        &&& a.launch_point(heaps).vm_step(fs, bytes, q)
    }),
{
    let f = fs[callee as int];
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 0, base: 0, depth: (a.vm.frame.depth + 1) as usize },
        stack: Seq::empty(), fuel,
    };
    let slots = Seq::new(f.slots as nat, |j: int| if j < f.args { a.vm.stack[j] } else { arg(0) });
    let caller = Waiting { id: a.id, vm: a.vm, slots: a.slots };
    let b = ModeMachine { id: callee, vm, slots, callers: a.callers.push(caller), ..a };
    let h = heaps.last();
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, callee as int));
    assert(a.vm.stack.take(0) =~= vm.stack);
    assert(slots.take(a.vm.stack.len() as int) =~= a.vm.stack);
    assert(values(slots) =~= observed);
    assert(crate::procedure::entered(fs, a.id, callee, a.vm, vm, slots));
    assert(entering(fs, a.id, callee, a.on(h).b, b.on(h).b, Some(Ok(()))));
    ordinary_names_host(fs, bytes, a.on(h), b.on(h), callee);
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_control_edge(fs, bytes, a, b, heaps);
    (b, b.launch_point(heaps))
}

proof fn ordinary_launch_tail_extend(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, b: ModeMachine,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires w.len() == o.len() + 1 && o.len() >= 114,
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_turn(fs, bytes, w.last(), b, moved()),
    ensures out.0 == w.push(b) && out.1 == o.push(moved()),
        ordinary_after_second_mode(fs, bytes, out.0, out.1, 5, o.len() as int + 1),
{
    let turns = w.push(b);
    let answers = o.push(moved());
    assert forall |j: int| 5 <= j < answers.len() implies #[trigger] turned(fs, bytes, turns, answers, j)
        && answers[j] == moved() by {
        if j < o.len() { assert(turned(fs, bytes, w, o, j)); }
    }
    (turns, answers)
}

// The same physical handle is the fourth word at the saved Call and the
// fourth local of render. The call spends one tick per argument.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_launch_tail_render(
    fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, render: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>,
    opened: (Seq<u64>, u64), entered: (Seq<u64>, u64), slots: Seq<u64>, heap: ModeHeap,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, RowPoint))
    requires main_render_code(fs, bytes, main, names, render), valid_program(fs, PRIMITIVES@),
        w.len() == 115 && o.len() == 114, ordinary_after_second_mode(fs, bytes, w, o, 5, 114),
        ({
            let a = w[114];
            &&& a.id == main && a.vm.frame == (crate::control::ReplayFrame { pc: 21, base: 0, depth: 1 })
            &&& a.vm.stack == seq![ReplayWord { value: 1, origin: None }, ReplayWord { value: 6, origin: None },
                ReplayWord { value: 7, origin: None }]
            &&& a.vm.fuel == 499999810 && a.callers.len() == 0 && a.slots.len() == 0
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.size() == 41 && heaps.len() > 0 && heaps.last().valid()
            &&& heaps.last().words() == a.heap.words() && crate::mode_heap::covered(&heaps.last(), &a.heap)
            &&& op_names_table(heaps.last(), 7)
            &&& opened.0 == values(a.vm.stack).push(41) && opened.1 + 2 == a.vm.fuel
            &&& entered.0.len() == 0 && entered.1 + 4 == opened.1
            &&& slots == seq![1u64, 6u64, 7u64, 41u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64]
            &&& heap.valid() && heap.balanced() && heap.kind() == 0
            &&& a.heap.text_effect(&heap, Seq::empty(), Ok(41))
        }),
    ensures ({
        let (turns, answers, row) = out;
        let a = w[114];
        let b = turns[115];
        let c = turns[116];
        &&& turns.len() == 117 && answers.len() == 116
        &&& turns.take(115) == w && answers.take(114) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 116)
        &&& answers[114].told is Moved && answers[114].fault is None
        &&& answers[115].told is Moved && answers[115].fault is None
        &&& b == (ModeMachine { vm: b.vm, heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 22, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(ReplayWord { value: 41, origin: None })
        &&& values(b.vm.stack) == opened.0 && b.vm.fuel == opened.1 && b.vm.fuel == 499999808
        &&& c.id == render && c.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 2 })
        &&& c.vm.stack.len() == 0 && values(c.vm.stack) == entered.0
        &&& c.vm.fuel == entered.1 && c.vm.fuel == 499999804
        &&& c.slots.len() == 12 && values(c.slots) == slots && c.slots.take(4) == b.vm.stack
        &&& c.callers == seq![Waiting { id: main, vm: b.vm, slots: b.slots }]
        &&& c.heap == heap && c.files == a.files && c.segment == a.segment
        &&& row == c.launch_point(row.heaps) && row.active == (RowFrame { id: render, vm: c.vm, slots: c.slots })
        &&& row.callers == seq![RowFrame { id: main, vm: b.vm, slots: b.slots }]
        &&& row.heaps == heaps.push(row.heaps.last()) && row.heaps.last().valid()
        &&& row.heaps.last().words() == heap.words() && crate::mode_heap::covered(&row.heaps.last(), &heap)
        &&& heaps.last().added(&row.heaps.last(), Seq::empty()) && op_names_table(row.heaps.last(), 7)
        &&& heap.size() == 42 && heap.words()[41]@.len() == 0 && heap.free() == a.heap.free()
        &&& a.launch_point(heaps).vm_step(fs, bytes, b.launch_point(row.heaps))
        &&& b.launch_point(row.heaps).call(fs, row) && b.launch_point(row.heaps).vm_step(fs, bytes, row)
    }),
{
    ordinary_launch_tail_code(fs, bytes, main, names, render);
    let a = w[114];
    let (b, request) = ordinary_launch_tail_open(fs, bytes, a, heaps, heap, opened.1 as usize);
    let before = heaps.last();
    let after = request.heaps.last();
    assert(retains(&before, &after, 7, 41));
    main_names_preserve(before, after, 7);
    assert(values(b.vm.stack) =~= opened.0);
    assert(slots =~= crate::procedure_render::entry_slots(fs[render as int], values(b.vm.stack), 4));
    let (c, row) = ordinary_launch_tail_call(fs, bytes, b, request.heaps, render, entered.1 as usize, slots);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, w, o, b);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, c);
    assert(turns.take(115) =~= w && answers.take(114) =~= o);
    assert(values(c.vm.stack) =~= entered.0);
    assert(c.callers =~= seq![Waiting { id: main, vm: b.vm, slots: b.slots }]);
    assert(row.callers =~= seq![RowFrame { id: main, vm: b.vm, slots: b.slots }]);
    (turns, answers, row)
}

pub(crate) proof fn ordinary_launch_tail_parse_code(
    fs: Seq<Function>, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize,
)
    requires render_rows(fs, parse, render, parent, pc), field_sites(fs, parse, line, fields, row),
        valid_program(fs, PRIMITIVES@),
    ensures ({
        let c = fs[render as int].code@;
        let p = fs[parse as int].code@;
        &&& parse < render < fs.len() && 3 < c.len() && 1 < p.len()
        &&& fs[render as int].args == 4 && fs[render as int].slots == 12
        &&& fs[parse as int].args == 2 && fs[parse as int].slots == 8
        &&& c[0].kind == Kind::Local(Local::Get(0)) && c[0].depth == 0
        &&& c[1].kind == Kind::Local(Local::Get(2)) && c[1].depth == 1
        &&& c[2].kind == Kind::Call(parse) && c[2].depth == 2
        &&& p[0].kind == Kind::Op(12) && p[0].depth == 0
    }),
{
    reveal(render_rows);
    reveal(field_sites);
    reveal(parse_loop_code);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, render as int));
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, parse as int));
    let code = fs[render as int].code@;
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, render as int, 0));
    assert(crate::procedure::successors(code, 0, 1));
    assert(code[1].depth == 1);
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, render as int, 1));
    assert(crate::procedure::successors(code, 1, 2));
}

#[verifier::spinoff_prover]
proof fn ordinary_launch_tail_get(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, slot: usize, fuel: usize,
) -> (out: (ModeMachine, RowPoint))
    requires a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Local(Local::Get(slot)),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == a.vm.stack.len(),
        a.vm.frame.base == 0 && a.vm.stack.len() <= 4,
        slot < a.slots.len() && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        fuel + 1 == a.vm.fuel,
    ensures ({
        let (b, row) = out;
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(a.slots[slot as int]) && b.vm.fuel == fuel
        &&& mode_turn(fs, bytes, a, b, moved()) && row == b.launch_point(heaps)
        &&& a.launch_point(heaps).vm_step(fs, bytes, b.launch_point(heaps))
    }),
{
    let l = Local::Get(slot);
    let k = Kind::Local(l);
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame },
        stack: a.vm.stack.push(a.slots[slot as int]), fuel,
    };
    let b = ModeMachine { vm, ..a };
    let h = heaps.last();
    let op = Operation::Intrinsic(Ok(()));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.applied(k, REPLAY_MODE, bytes, b.on(h).b, op));
    assert(a.on(h).b.control(k, len, b.on(h).b, op, Some(done)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);
    (b, b.launch_point(heaps))
}


// Get the source and table from the actual render slots. The child owns
// that argument pair, and its first Op(12) adds exactly one empty handle.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_launch_tail_parse(
    fs: Seq<Function>, bytes: Seq<u8>, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>,
    one: (Seq<u64>, u64), two: (Seq<u64>, u64), entered: (Seq<u64>, u64),
    opened: (Seq<u64>, u64), slots: Seq<u64>, heap: ModeHeap,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, RowPoint))
    requires render_rows(fs, parse, render, parent, pc), field_sites(fs, parse, line, fields, row),
        valid_program(fs, PRIMITIVES@), parse < render < fs.len(),
        fs[render as int].code@.len() <= usize::MAX && fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 117 && o.len() == 116, ordinary_after_second_mode(fs, bytes, w, o, 5, 116),
        ({
            let a = w[116];
            let caller = w[115];
            &&& a.id == render && a.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 2 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == 499999804
            &&& a.slots.len() == 12 && a.slots.take(4) == caller.vm.stack
            &&& caller.vm.stack == seq![ReplayWord { value: 1, origin: None }, ReplayWord { value: 6, origin: None },
                ReplayWord { value: 7, origin: None }, ReplayWord { value: 41, origin: None }]
            &&& a.callers == seq![Waiting { id: caller.id, vm: caller.vm, slots: caller.slots }]
            &&& a.segment.shaped() && a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced()
            &&& a.heap.size() == 42 && heaps.len() > 0 && heaps.last().valid()
            &&& heaps.last().words() == a.heap.words() && crate::mode_heap::covered(&heaps.last(), &a.heap)
            &&& op_names_table(heaps.last(), 7)
            &&& one.0 == seq![1u64] && one.1 + 1 == a.vm.fuel
            &&& two.0 == seq![1u64, 7u64] && two.1 + 1 == one.1
            &&& entered.0.len() == 0 && entered.1 + 2 == two.1
            &&& opened.0 == seq![42u64] && opened.1 + 2 == entered.1
            &&& slots == seq![1u64, 7u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64]
            &&& heap.valid() && heap.balanced() && heap.kind() == 0
            &&& a.heap.text_effect(&heap, Seq::empty(), Ok(42))
        }),
    ensures ({
        let (turns, answers, point) = out;
        let a = w[116];
        let b = turns[117];
        let c = turns[118];
        let d = turns[119];
        let e = turns[120];
        &&& turns.len() == 121 && answers.len() == 120
        &&& turns.take(117) == w && answers.take(116) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 120)
        &&& b == (ModeMachine { vm: b.vm, ..a }) && c == (ModeMachine { vm: c.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 1, ..a.vm.frame })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 2, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.push(a.slots[0]) && c.vm.stack == b.vm.stack.push(a.slots[2])
        &&& values(b.vm.stack) == one.0 && b.vm.fuel == one.1
        &&& values(c.vm.stack) == two.0 && c.vm.fuel == two.1
        &&& d.id == parse && d.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 3 })
        &&& d.vm.stack.len() == 0 && values(d.vm.stack) == entered.0 && d.vm.fuel == entered.1
        &&& d.vm.fuel + 200 == 500_000_000
        &&& d.slots.len() == 8 && values(d.slots) == slots && d.slots.take(2) == c.vm.stack
        &&& d.slots[0] == w[115].vm.stack[0] && d.slots[1] == w[115].vm.stack[2]
        &&& d.callers == a.callers.push(Waiting { id: render, vm: c.vm, slots: c.slots })
        &&& d.heap == a.heap && d.files == a.files && d.segment == a.segment
        &&& e == (ModeMachine { vm: e.vm, heap, ..d })
        &&& e.vm.frame == (crate::control::ReplayFrame { pc: 1, ..d.vm.frame })
        &&& e.vm.stack == seq![ReplayWord { value: 42, origin: None }]
        &&& e.slots[3] == expansion::lit(0) && e.slots[4] == expansion::lit(0)
        &&& values(e.vm.stack) == opened.0 && e.vm.fuel == opened.1 && e.vm.fuel + 202 == 500_000_000
        &&& point == e.launch_point(point.heaps)
        &&& point.active == (RowFrame { id: parse, vm: e.vm, slots: d.slots })
        &&& point.callers == a.launch_point(heaps).callers.push(RowFrame { id: render, vm: c.vm, slots: c.slots })
        &&& point.heaps == heaps.push(point.heaps.last()) && point.heaps.last().valid()
        &&& point.heaps.last().words() == heap.words() && crate::mode_heap::covered(&point.heaps.last(), &heap)
        &&& heaps.last().added(&point.heaps.last(), Seq::empty()) && op_names_table(point.heaps.last(), 7)
        &&& heap.size() == 43 && heap.words()[42]@.len() == 0 && heap.free() == a.heap.free()
        &&& a.launch_point(heaps).vm_step(fs, bytes, b.launch_point(heaps))
        &&& b.launch_point(heaps).vm_step(fs, bytes, c.launch_point(heaps))
        &&& c.launch_point(heaps).call(fs, d.launch_point(heaps))
        &&& c.launch_point(heaps).vm_step(fs, bytes, d.launch_point(heaps))
        &&& d.launch_point(heaps).vm_step(fs, bytes, point)
    }),
{
    ordinary_launch_tail_parse_code(fs, render, parse, parent, pc, line, fields, row);
    let a = w[116];
    let (b, first) = ordinary_launch_tail_get(fs, bytes, a, heaps, 0, one.1 as usize);
    let (c, request) = ordinary_launch_tail_get(fs, bytes, b, heaps, 2, two.1 as usize);
    assert(values(b.vm.stack) =~= one.0 && values(c.vm.stack) =~= two.0);
    assert(slots =~= crate::procedure_render::entry_slots(fs[parse as int], values(c.vm.stack), 2));
    let (d, entry) = ordinary_launch_tail_call(fs, bytes, c, heaps, parse, entered.1 as usize, slots);
    assert(d.slots[3] == arg(0) && d.slots[4] == arg(0));
    let (e, point) = ordinary_launch_tail_open(fs, bytes, d, heaps, heap, opened.1 as usize);
    assert(values(d.vm.stack) =~= entered.0 && values(e.vm.stack) =~= opened.0);
    assert(e.vm.stack =~= seq![arg(42)]);
    assert(point.callers == entry.callers && entry.callers == request.callers.push(request.active));
    let before = heaps.last();
    let after = point.heaps.last();
    assert(retains(&before, &after, 7, 41));
    main_names_preserve(before, after, 7);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, w, o, b);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, c);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, d);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, e);
    assert(turns.take(117) =~= w && answers.take(116) =~= o);
    (turns, answers, point)
}

/// Project the first ordinary parse allocation from the original host
/// rounds and keep their actual mode, frames, heap versions and segment.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_entry(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, h: ModeHeap, r: ReplayHeap, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    main: usize, names: usize, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize, files: crate::procedure_render::Output)
    -> (out: (DrivePath, RowTrace, ParseLines))
    requires 120 < w.len(), 120 <= o.len(),
        root.initial(fs, bytes, 500_000_000), loaded(0, source, table, &r, &h),
        crate::procedure_render::indexed(fs, bytes, files),
        source.len() <= 524288, table.len() <= 524288,
        main_render_code(fs, bytes, main, names, render), render_rows(fs, parse, render, parent, pc),
        field_sites(fs, parse, line, fields, row),
        w[0] == (ModeMachine { slots: root.slots@.take(fs[main as int].slots as int),
            ..ModeMachine::of(prepared(root, r), h) }),
        forall |j: int| 0 <= j < 120 ==> #[trigger] turned(fs, bytes, w, o, j) && o[j] == moved(),
    ensures ({
        let (path, trace, scan) = out;
        let v = path.v;
        &&& path.start == root && path.budget == 500_000_000
        &&& mode_zero_parse_prefix(fs, bytes, w, path)
        &&& forall |j: int| 0 <= j < path.seg.len() ==> #[trigger] path.seg[j] == w[j].segment
        &&& v.len() == 121 && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& RowTrace::launch_vm_observed(main, v) && trace == vm_trace(fs, v, 120)
        &&& trace.from_entry(fs, bytes)
        &&& path.seg[0] == root.segment
        &&& w[120].heap.kind() == 0 && w[120].heap.valid() && w[120].segment.shaped()
        &&& v[120].heaps.last().valid() && v[120].heaps.last().words() == w[120].heap.words()
        &&& crate::mode_heap::covered(&v[120].heaps.last(), &w[120].heap)
        &&& v[120].heaps.last().used() <= r.used() + 9*120
        &&& v[8].active.id == main && v[8].active.vm.frame.pc == 18
        &&& scan.ordinary_parse_at(v) && scan.render_input(fs, render, parse, source)
        &&& scan.line == line && scan.fields == fields
        &&& v[0] == (RowPoint { heaps: seq![rebased(&h)], ..root.first_point(fs) })
        &&& v[0].active.vm.fuel + 3 == 500_000_000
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
    let path = DrivePath { start: root, budget: 500_000_000, v, seg };
    assert(mode_zero_parse_prefix(fs, bytes, w, path));
    reveal(projected_launch);
    assert forall |j: int| 0 <= j < path.seg.len() implies #[trigger] path.seg[j] == w[j].segment by {
        assert(v[j] == w[j].launch_point(v[j].heaps));
    }
    assert(path.seg[0] == w[0].segment);
    assert(w[0].segment == root.segment);
    (path, vm_trace(fs, v, 120), scan)
}

// Consume the same mode-zero states produced by the native entry model.
// The compiler bytes identify the checked instructions. The source and
// table name the two distinct buffers read by that entry.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_loaded_launch_path(
    fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    main: usize, names: usize, render: usize, parse: usize, parent: usize, pc: int,
    line: usize, fields: usize, row: usize, files: crate::procedure_render::Output,
) -> (out: (DrivePath, RowTrace, ParseLines))
    requires root.initial(fs, bytes, 500_000_000),
        w.len() == 121 && o.len() == 120,
        ordinary_guard_turns(fs, bytes, w.take(5), o.take(4)),
        ordinary_second_turn(fs, bytes, w.take(6), o.take(5)),
        ordinary_after_second_mode(fs, bytes, w, o, 5, 120),
        crate::procedure_render::indexed(fs, bytes, files),
        main_render_code(fs, bytes, main, names, render), render_rows(fs, parse, render, parent, pc),
        field_sites(fs, parse, line, fields, row),
        source.len() <= 524288 && table.len() <= 524288,
        ({
            let a = w[0];
            let f = root.first_point(fs);
            &&& a.id == f.active.id && a.vm == f.active.vm && a.slots == f.active.slots
            &&& a.files == f.files && a.segment == root.segment && a.callers.len() == 0
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 6
            &&& a.heap.active() == source.len() + table.len()
            &&& a.heap.free() + 8 * (source.len() + table.len()) == 256000000
            &&& a.heap.words()[1]@ == Seq::new(source.len(), |i: int| source[i] as u64)
            &&& a.heap.words()[2]@ == Seq::new(table.len(), |i: int| table[i] as u64)
            &&& a.heap.words()[3]@.len() == 0 && a.heap.words()[4]@.len() == 0 && a.heap.words()[5]@.len() == 0
        }),
    ensures ({
        let (path, trace, scan) = out;
        let v = path.v;
        &&& path.start == root && path.budget == 500000000 && v.len() == 121
        &&& mode_zero_parse_prefix(fs, bytes, w, path)
        &&& RenderParse::ordinary_parse_result(v, parse)
        &&& RowTrace::ordinary_walk_entry(v, v, parse)
        &&& v[119].callers == v[120].callers
        &&& vm_prefix(fs, bytes, v) && RowTrace::ordinary_edges(fs, bytes, v, path.seg)
        &&& trace == vm_trace(fs, v, 120) && trace.from_entry(fs, bytes)
        &&& scan.ordinary_parse_at(v) && scan.render_input(fs, render, parse, source)
        &&& fs[parse as int].code@[19].kind == Kind::Call(scan.line)
        &&& fs[parse as int].code@[25].kind == Kind::Call(scan.fields)
        &&& v[120].active.id == parse && v[120].active.vm.frame.pc == 1
        &&& v[120].active.vm.fuel == 499999798
        &&& v[120].active.vm.stack == seq![ReplayWord { value: 42, origin: None }]
        &&& v[120].active.vm == w[120].vm && v[120].active.slots == w[120].slots
        &&& path.seg.len() == v.len() && v[120].heaps.len() > 0 && v[120].heaps.last().valid()
        &&& v[120].heaps.last().words() == w[120].heap.words()
        &&& token_bytes(&v[120].heaps.last(), 1, source)
        &&& w[120].slots[0] == expansion::lit(1) && w[120].slots[1] == expansion::lit(7)
        &&& w[120].heap.words()[42]@.len() == 0
        &&& crate::mode_heap::covered(&v[120].heaps.last(), &w[120].heap)
        &&& v[120].heaps.last().used() <= source.len() + table.len() + 9*120
        &&& v[120].heaps.last().used() + 64 <= quota()
        &&& path.seg[120] == w[120].segment
    }),
{
    reveal(main_render_code);
    reveal(ordinary_guard_turns);
    let h = w[0].heap;
    rebase(&h);
    let r = rebased(&h);
    assert(r.words()[1]@ =~= cells(source));
    assert(r.words()[2]@ =~= cells(table));
    assert(loaded(0, source, table, &r, &h));
    assert(main == root.id);
    assert(w[0].callers =~= Seq::<Waiting>::empty());
    assert(w[0] == (ModeMachine { slots: root.slots@.take(fs[main as int].slots as int),
        ..ModeMachine::of(prepared(root, r), h) }));
    assert forall |i: int| 0 <= i < 120 implies #[trigger] turned(fs, bytes, w, o, i)
        && o[i] == moved() by {
        if i < 4 {
            assert(turned(fs, bytes, w.take(5), o.take(4), i));
        } else if i == 4 {
            assert(turned(fs, bytes, w.take(6), o.take(5), i));
        }
    }
    let out = mode_zero_parse_entry(fs, bytes, source, table, root, h, r, w, o,
        main, names, render, parse, parent, pc, line, fields, row, files);
    assert(out.0.v[120].heaps.last().used() <= source.len() + table.len() + 9*120);
    reveal(projected_launch);
    assert(out.0.v[120] == w[120].launch_point(out.0.v[120].heaps));
    reveal(mode_zero_parse_prefix);
    assert(out.0.v.last() == out.0.v[120]);
    assert(RenderParse::ordinary_parse_result(out.0.v, parse));
    let v = out.0.v;
    assert(v.take(121) =~= v);
    reveal(field_sites);
    reveal(parse_loop_code);
    assert(v[119].active.kind(fs) == Kind::Op(12));
    RowTrace::launch_vm_step(fs, bytes, v, 119);
    assert(v[119].callers == v[120].callers);
    let scan = out.2;
    field_progress::parse_calls(fs, parse, line, fields, row);
    reveal(ParseLines::ordinary_parse_at);
    assert(scan.entry == v[119] && scan.request == v[115]);
    assert(v[115].active.vm.stack == seq![arg(1), arg(6), arg(7), arg(41)]);
    let before = v[119].heaps.last();
    let after = v[120].heaps.last();
    assert(token_bytes(&before, 1, source));
    assert(before.added(&after, seq![]));
    assert(after.words()[1] == before.words()[1]);
    assert(v[0].heaps.last().words().len() == 6);
    out
}

// The checked operation catalogue is the literal called from parse PC2.
// Its length and meaning come from check_operand_graph's lookup_index.
pub(crate) proof fn ordinary_parse_init_code(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, data: usize,
    line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), lookup_index(fs, bytes, parse),
        valid_program(fs, PRIMITIVES@), fs[parse as int].code@[2].kind == Kind::Call(data),
    ensures ({
        let p = fs[parse as int].code@;
        let c = fs[data as int].code@;
        &&& data < parse < fs.len() && 4 < p.len() && c.len() == 2
        &&& fs[parse as int].slots == 8 && fs[data as int].args == 0
        &&& p[1].kind == Kind::Local(Local::Set(2)) && p[1].depth == 1
        &&& p[2].kind == Kind::Call(data) && p[2].depth == 0
        &&& p[3].kind == Kind::Local(Local::Set(7)) && p[3].depth == 1
        &&& p[4].kind == Kind::Loop && p[4].depth == 0
        &&& c[0].depth == 0 && c[1].kind == Kind::Finish && c[1].depth == 1
        &&& if let Kind::Text { start, end } = c[0].kind {
            start + 64 == end && end <= bytes.len()
                && crate::business_input::catalogue_index(bytes.subrange(start as int, end as int),
                    crate::business_verdict::names())
        } else { false }
    }),
{
    reveal(field_sites);
    reveal(parse_loop_code);
    reveal(parse_guard_code);
    reveal(lookup_index);
    let p = fs[parse as int].code@;
    let c = fs[data as int].code@;
    assert(data == called_at(fs, parse, 2));
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, parse as int));
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, data as int));
    crate::audit_rules::buffer_rows();
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, parse as int, 0));
    assert(crate::procedure::successors(p, 0, 1) && p[1].depth == 1);
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, parse as int, 1));
    assert(crate::procedure::successors(p, 1, 0) && p[2].depth == 0);
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, parse as int, 2));
    assert(crate::procedure::successors(p, 2, 1) && p[3].depth == 1);
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, parse as int, 3));
    assert(crate::procedure::successors(p, 3, 0));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, data as int, 0));
    assert(crate::procedure::successors(c, 0, 1));
    if let Kind::Text { start, end } = c[0].kind {
        assert(bytes.subrange(start as int, end as int).len() == end - start);
    }
}

pub(crate) proof fn ordinary_parse_index_call(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires lookup_index(fs, bytes, parse), field_sites(fs, parse, line, fields, row),
    ensures ({ let k = fs[parse as int].code@[2].kind; k is Call }),
        fs[parse as int].code@[0].kind == Kind::Op(12),
{
    reveal(lookup_index);
    reveal(field_sites);
    reveal(parse_loop_code);
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_init_store(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    slot: usize, fuel: usize,
) -> (out: (ModeMachine, RowPoint))
    requires a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Local(Local::Set(slot)),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 1,
        a.vm.frame.base == 0 && a.vm.stack.len() == 1,
        slot < a.slots.len(),
        a.heap.kind() == 0 && a.segment.shaped(), fuel + 1 == a.vm.fuel,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures ({
        let (b, q) = out;
        &&& b == (ModeMachine { vm: q.active.vm, slots: q.active.slots, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.drop_last() && b.vm.fuel == fuel
        &&& b.slots == a.slots.update(slot as int, a.vm.stack.last())
        &&& q == b.launch_point(heaps)
        &&& q.heaps == heaps && q.files == a.files
        &&& mode_turn(fs, bytes, a, b, moved()) && a.launch_point(heaps).vm_step(fs, bytes, q)
    }),
{
    let l = Local::Set(slot);
    let k = Kind::Local(l);
    let len = fs[a.id as int].code@.len() as usize;
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame },
        stack: a.vm.stack.drop_last(), fuel,
    };
    let b = ModeMachine { vm, slots: a.slots.update(slot as int, a.vm.stack.last()), ..a };
    let h = heaps.last();
    let op = Operation::Intrinsic(Ok(()));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.applied(k, REPLAY_MODE, bytes, b.on(h).b, op));
    assert(a.on(h).b.control(k, len, b.on(h).b, op, Some(done)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_data_edge(fs, bytes, a, b, heaps);
    (b, b.launch_point(heaps))
}

// Consume the first native pop and the actual written slot at parse PC1.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_init_set(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>,
    stored: (Seq<u64>, u64), output: u64,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, RowPoint))
    requires w.len() == 121 && o.len() == 120, ordinary_after_second_mode(fs, bytes, w, o, 5, 120),
        parse < fs.len(), 2 < fs[parse as int].code@.len() <= usize::MAX,
        fs[parse as int].code@[1].kind == Kind::Local(Local::Set(2)),
        fs[parse as int].code@[1].depth == 1,
        ({
            let a = w[120];
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 1, base: 0, depth: 3 })
            &&& a.vm.stack == seq![ReplayWord { value: output, origin: None }]
            &&& output == 42 && a.vm.fuel == 499999798
            &&& stored.0.len() == 0 && stored.1 + 1 == a.vm.fuel
            &&& a.slots.len() == 8 && a.heap.kind() == 0 && a.segment.shaped()
            &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
        }),
    ensures ({
        let (turns, answers, q) = out;
        let a = w[120];
        let b = turns[121];
        &&& turns.len() == 122 && answers.len() == 121 && turns.take(121) == w && answers.take(120) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 121)
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(2, a.vm.stack.last()), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 2, ..a.vm.frame })
        &&& b.vm.stack == Seq::<ReplayWord>::empty() && values(b.vm.stack) == stored.0 && b.vm.fuel == stored.1
        &&& q == b.launch_point(heaps) && q.heaps == heaps
        &&& a.launch_point(heaps).vm_step(fs, bytes, q)
    }),
{
    let a = w[120];
    let (b, q) = ordinary_parse_init_store(fs, bytes, a, heaps, 2, stored.1 as usize);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, w, o, b);
    assert(turns.take(121) =~= w && answers.take(120) =~= o);
    assert(b.vm.stack =~= Seq::<ReplayWord>::empty());
    assert(values(b.vm.stack) =~= stored.0);
    (turns, answers, q)
}

// The native Text already made the allocation. Use its heap and stack
// receipt to validate the charged edge and the actual literal's handle.
#[verifier::spinoff_prover]
proof fn ordinary_parse_init_copy(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    start: usize, end: usize, fuel: usize, heap: ModeHeap,
) -> (out: (ModeMachine, RowPoint))
    requires a.id < fs.len(), fs[a.id as int].code@.len() == 2,
        fs[a.id as int].code@[0].kind == (Kind::Text { start, end }),
        fs[a.id as int].code@[0].depth == 0,
        start + 64 == end && end <= bytes.len(),
        a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 43 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() + 64 <= quota(),
        fuel + 1 == a.vm.fuel,
        a.heap.text_effect(&heap, bytes.subrange(start as int, end as int), Ok(43)),
    ensures ({
        let (b, q) = out;
        let literal = bytes.subrange(start as int, end as int);
        &&& b == (ModeMachine { vm: b.vm, heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 1, ..a.vm.frame })
        &&& b.vm.stack == seq![arg(43)] && b.vm.fuel == fuel
        &&& mode_turn(fs, bytes, a, b, moved())
        &&& q == b.launch_point(q.heaps) && q.heaps == heaps.push(q.heaps.last())
        &&& q.heaps.last().valid() && q.heaps.last().words() == heap.words()
        &&& crate::mode_heap::covered(&q.heaps.last(), &heap)
        &&& heaps.last().added(&q.heaps.last(), ascii_column(literal))
        &&& a.launch_point(heaps).vm_step(fs, bytes, q)
    }),
{
    let code = fs[a.id as int].code@;
    let f = a.vm.frame;
    let k = code[f.pc as int].kind;
    let len = code.len() as usize;
    assert(k == (Kind::Text { start, end }));
    assert(!(a.id >= fs.len() || f.pc >= code.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != code[f.pc as int].depth));
    assert(crate::procedure::buffer_kind(k));
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 1, ..a.vm.frame },
        stack: seq![arg(43)], fuel,
    };
    let b = ModeMachine { vm, heap, ..a };
    let result: crate::mode_heap::ModeResult = Ok(Some(arg(43)));
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let h = rebased(&a.heap);
    crate::procedure::buffer_arity(k);
    crate::procedure::value_limit();
    assert(a.vm.stack =~= Seq::<ReplayWord>::empty());
    assert(a.vm.stack.take(0) =~= Seq::<ReplayWord>::empty());
    assert(a.vm.stack.subrange(0, 0) =~= Seq::<ReplayWord>::empty());
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &heap, Seq::empty(), result));
    let told = Ok(());
    assert(crate::procedure::output_status(k, a.vm.stack, a.vm.fuel, (0nat, 1nat, 1nat), result) == told);
    assert(mode_completion(k, bytes, a, b, result, told));
    assert(mode_buffered(k, bytes, a, b, told));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.control(k, len, b.on(h).b, finished(told), Some(done)));
    assert(answer(done, b.vm) == Answer::Moved);
    assert(exists |r: Result<(), crate::procedure::DataFault<crate::mode_heap::ModeFault>>, s: Option<DispatchStatus>|
        #[trigger] mode_buffered(k, bytes, a, b, r)
        && #[trigger] a.on(h).b.control(k, len, b.on(h).b, finished(r), s)
        && moved() == match s {
            Some(status) => ModeAnswer { told: answer(status, b.vm), fault: None },
            None => ModeAnswer { told: Answer::Stopped, fault: match r {
                Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None,
            } },
        }) by {
        assert(mode_buffered(k, bytes, a, b, told)
            && a.on(h).b.control(k, len, b.on(h).b, finished(told), Some(done)));
    }
    assert(mode_host(fs, bytes, a, b, moved()));
    assert(mode_turn(fs, bytes, a, b, moved()));
    let next = launch_buffer_edge(fs, bytes, a, b, heaps);
    let p = a.launch_point(heaps);
    let q = b.launch_point(heaps.push(next));
    p.launch_vm_data(fs, bytes, q);
    p.allocate_word(fs, bytes, q, p.dispatch_input(fs, q));
    (b, q)
}

// Resume the frame saved at Call with the child's observed result.
// The return and the restored Call dispatch preserve its stack and fuel.
#[verifier::spinoff_prover]
proof fn ordinary_parse_resume(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    caller: ModeMachine,
) -> (out: (ModeMachine, RowPoint))
    requires valid_program(fs, PRIMITIVES@), a.id < caller.id < fs.len(),
        a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        ({
            let ins = fs[a.id as int].code@[a.vm.frame.pc as int];
            matches!(ins.kind, Kind::Return | Kind::Finish) && ins.depth == 1
        }),
        a.vm.frame.base == 0 && a.vm.stack.len() == 1 && caller.vm.frame.base == 0,
        caller.vm.frame.pc + 1 < fs[caller.id as int].code@.len() <= usize::MAX,
        fs[caller.id as int].code@[caller.vm.frame.pc as int].kind == Kind::Call(a.id),
        a.callers == caller.callers.push(Waiting { id: caller.id, vm: caller.vm, slots: caller.slots }),
        a.segment.shaped() && a.heap.kind() == 0,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures ({
        let (b, q) = out;
        &&& b == (ModeMachine { id: caller.id, slots: caller.slots, callers: caller.callers, vm: b.vm, ..a })
        &&& b.vm == (ReplayState { frame: crate::control::ReplayFrame {
            pc: (caller.vm.frame.pc + 1) as usize, ..caller.vm.frame }, ..a.vm })
        &&& q == b.launch_point(heaps) && q.heaps == heaps
        &&& mode_turn(fs, bytes, a, b, moved())
        &&& a.launch_point(heaps).resume(fs, q) && a.launch_point(heaps).vm_step(fs, bytes, q)
    }),
{
    let code = fs[a.id as int].code@;
    let f = a.vm.frame;
    let len = code.len() as usize;
    let k = code[f.pc as int].kind;
    assert(!(a.id >= fs.len() || f.pc >= code.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != code[f.pc as int].depth));
    let vm = ReplayState { frame: crate::control::ReplayFrame {
        pc: (caller.vm.frame.pc + 1) as usize, ..caller.vm.frame }, ..a.vm };
    let b = ModeMachine { id: caller.id, vm, slots: caller.slots, callers: caller.callers, ..a };
    let heap = heaps.last();
    let mid = a.on(heap).b;
    let at = DataBoundary { vm: ReplayState { frame: caller.vm.frame, ..a.vm }, slots: caller.slots, ..mid };
    let ret: DispatchStatus = (Ok(ReplayProgress::Returned), None);
    let moved_edge: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::procedure::value_limit();
    assert(controlled(k, len, mid, mid, ret));
    assert(controlled(Kind::Call(a.id), fs[caller.id as int].code@.len() as usize, at, b.on(heap).b, moved_edge));
    assert(a.callers.last() == (Waiting { id: caller.id, vm: caller.vm, slots: caller.slots }));
    assert(a.callers.drop_last() =~= b.callers);
    assert(answer(moved_edge, b.vm) == Answer::Moved);
    assert(exists |r: DispatchStatus| #[trigger] controlled(
        fs[caller.id as int].code@[caller.vm.frame.pc as int].kind,
        fs[caller.id as int].code@.len() as usize, at, b.on(heap).b, r)
        && answer(r, b.vm) == Answer::Moved) by {
        assert(controlled(Kind::Call(a.id), fs[caller.id as int].code@.len() as usize, at, b.on(heap).b, moved_edge));
    }
    assert(resumed(fs, a.callers, mid, b.on(heap), Answer::Moved));
    assert(a.callers.len() > 0);
    assert(exists |x: DataBoundary, r: DispatchStatus| #[trigger] controlled(k, len, a.on(heap).b, x, r)
        && if r.0 == Ok(ReplayProgress::Returned) && a.callers.len() > 0 {
            resumed(fs, a.callers, x, b.on(heap), Answer::Moved)
        } else {
            b.on(heap) == (Machine { b: x, ..a.on(heap) }) && Answer::Moved == answer(r, x.vm)
        }) by {
        assert(controlled(k, len, mid, mid, ret) && resumed(fs, a.callers, mid, b.on(heap), Answer::Moved));
    }
    assert(host(fs, bytes, a.on(heap), b.on(heap), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    let p = a.launch_point(heaps);
    let q = b.launch_point(heaps);
    assert(step_result::<()>(fs, a.id as int, a.vm, a.vm, Ok(ReplayProgress::Returned)));
    assert(step_result::<()>(fs, caller.id as int, at.vm, b.vm, Ok(ReplayProgress::Moved)));
    reveal(ModeMachine::launch_point);
    reveal(Waiting::launch_frame);
    let saved = caller.launch_point(heaps).active;
    assert(p.callers =~= q.callers.push(saved));
    assert(p.callers.len() > 0 && q.callers == p.callers.drop_last());
    assert(p.callers.last() == saved && p.active.kind(fs) == k);
    assert(q.active.id == saved.id && q.active.slots == saved.slots);
    assert(p.active.vm == a.vm && q.active.vm == b.vm);
    assert(at.vm == (ReplayState { frame: saved.vm.frame, ..p.active.vm }));
    assert(p.resume(fs, q));
    (b, q)
}

// The three final points share the allocation history of the Text.
// This is the same five pairs the launch model supplied, with real indices.
spec fn ordinary_parse_init_heaps(i: int, before: Seq<ReplayHeap>, after: Seq<ReplayHeap>)
    -> Seq<ReplayHeap> {
    if i <= 122 { before } else { after }
}

pub(crate) closed spec fn ordinary_parse_init_edges(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>,
    before: Seq<ReplayHeap>, after: Seq<ReplayHeap>,
) -> bool {
    &&& w.len() == 126
    &&& before.len() > 0 && after.len() > 0
    &&& after.last().valid() && w[125].heap.valid() && w[125].heap.kind() == 0
    &&& after.last().words() == w[125].heap.words()
    &&& crate::mode_heap::covered(&after.last(), &w[125].heap)
    &&& w[122].callers == w[121].callers.push(Waiting { id: w[121].id, vm: w[121].vm, slots: w[121].slots })
    &&& w[123].callers == w[122].callers && w[124].callers == w[121].callers
    &&& w[121].launch_point(before).call(fs, w[122].launch_point(before))
    &&& w[123].launch_point(after).resume(fs, w[124].launch_point(after))
    &&& (forall |i: int| 120 <= i <= 125 ==> {
        let a = #[trigger] w[i];
        let h = ordinary_parse_init_heaps(i, before, after).last();
        &&& a.segment == w[120].segment && a.segment.shaped()
        &&& h.words() == a.heap.words()
    })
    &&& (forall |i: int| 120 <= i < 125 ==> {
        let a = #[trigger] w[i];
        let p = a.launch_point(ordinary_parse_init_heaps(i, before, after));
        let q = w[i+1].launch_point(ordinary_parse_init_heaps(i+1, before, after));
        &&& p.vm_step(fs, bytes, q)
        &&& RowTrace::ordinary_operation(fs, bytes, p, q, a.segment, w[i+1].segment)
    })
}
// Join the five same-receiver edges. The two zero-tick frame transitions
// use the caller at PC2, with the new output handle already in slot 2.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_init(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, data: usize,
    line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>, start: usize, end: usize,
    stored: (Seq<u64>, u64), copied: (Seq<u64>, u64), finished: (Seq<u64>, u64),
    output: u64, index: u64, heap: ModeHeap,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, RowPoint))
    requires field_sites(fs, parse, line, fields, row), lookup_index(fs, bytes, parse),
        valid_program(fs, PRIMITIVES@), data < parse < fs.len(),
        fs[parse as int].code@.len() <= usize::MAX,
        fs[parse as int].code@[2].kind == Kind::Call(data),
        fs[data as int].code@[0].kind == (Kind::Text { start, end }),
        w.len() == 121 && o.len() == 120, ordinary_after_second_mode(fs, bytes, w, o, 5, 120),
        ({
            let a = w[120];
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 1, base: 0, depth: 3 })
            &&& output == 42 && a.vm.stack == seq![ReplayWord { value: output, origin: None }]
            &&& a.vm.fuel == 499999798 && a.slots.len() == 8
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.balanced() && a.heap.size() == 43
            &&& a.segment.shaped() && heaps.len() > 0 && heaps.last().valid()
            &&& heaps.last().words() == a.heap.words() && crate::mode_heap::covered(&heaps.last(), &a.heap)
            &&& heaps.last().used() + 64 <= quota()
            &&& stored.0.len() == 0 && stored.1 + 1 == a.vm.fuel
            &&& index == 43 && copied.0 == seq![index] && copied.1 + 1 == stored.1
            &&& finished.0.len() == 0 && finished.1 + 1 == copied.1
            &&& heap.kind() == 0 && heap.valid() && heap.balanced()
            &&& a.heap.text_effect(&heap, bytes.subrange(start as int, end as int), Ok(43))
        }),
    ensures ({
        let (turns, answers, q) = out;
        let a = w[120];
        let b = turns[121];
        let c = turns[122];
        let d = turns[123];
        let e = turns[124];
        let g = turns[125];
        let literal = bytes.subrange(start as int, end as int);
        &&& turns.len() == 126 && answers.len() == 125 && turns.take(121) == w && answers.take(120) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 125)
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(2, a.vm.stack.last()), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 2, ..a.vm.frame })
        &&& values(b.vm.stack) == stored.0 && b.vm.fuel == stored.1
        &&& c.id == data && c.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
        &&& c.vm.stack.len() == 0 && c.vm.fuel == stored.1 && c.heap == a.heap
        &&& c.callers == a.callers.push(Waiting { id: parse, vm: b.vm, slots: b.slots })
        &&& d == (ModeMachine { vm: d.vm, heap, ..c })
        &&& d.vm.frame == (crate::control::ReplayFrame { pc: 1, ..c.vm.frame })
        &&& d.vm.stack == seq![ReplayWord { value: index, origin: None }]
        &&& values(d.vm.stack) == copied.0 && d.vm.fuel == copied.1
        &&& e == (ModeMachine { vm: e.vm, heap, ..b })
        &&& e.vm == (ReplayState { frame: crate::control::ReplayFrame { pc: 3, ..b.vm.frame }, ..d.vm })
        &&& g == (ModeMachine { vm: g.vm, slots: e.slots.update(7, e.vm.stack.last()), ..e })
        &&& g.vm.frame == (crate::control::ReplayFrame { pc: 4, ..a.vm.frame })
        &&& values(g.vm.stack) == finished.0 && g.vm.fuel == finished.1 && g.vm.fuel == 499999795
        &&& g.slots == a.slots.update(2, expansion::lit(output)).update(7, expansion::lit(index))
        &&& g.slots[2].value == output && g.slots[7].value == index
        &&& g.heap == heap && g.callers == a.callers && g.segment == a.segment && g.files == a.files
        &&& q == g.launch_point(q.heaps) && q.heaps == heaps.push(q.heaps.last())
        &&& q.heaps.last().valid() && q.heaps.last().words() == heap.words()
        &&& crate::mode_heap::covered(&q.heaps.last(), &heap) && heap.free() + 512 == a.heap.free()
        &&& heaps.last().added(&q.heaps.last(), ascii_column(literal))
        &&& ordinary_parse_init_edges(fs, bytes, turns, heaps, q.heaps)
    }),
{
    ordinary_parse_init_code(fs, bytes, parse, data, line, fields, row);
    let a = w[120];
    let (turns, answers, _) = ordinary_parse_init_set(fs, bytes, parse, w, o, heaps, stored, output);
    let b = turns[121];
    let f = fs[data as int];
    let args = crate::procedure_render::entry_slots(f, values(b.vm.stack), 0);
    let (c, _) = ordinary_launch_tail_call(fs, bytes, b, heaps, data, b.vm.fuel, args);
    let (d, exit) = ordinary_parse_init_copy(fs, bytes, c, heaps, start, end, copied.1 as usize, heap);
    let (e, _) = ordinary_parse_resume(fs, bytes, d, exit.heaps, b);
    let (g, q) = ordinary_parse_init_store(fs, bytes, e, exit.heaps, 7, finished.1 as usize);
    assert(g.slots =~= a.slots.update(2, expansion::lit(output)).update(7, expansion::lit(index)));
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, c);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, d);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, e);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, g);
    assert(turns.take(121) =~= w && answers.take(120) =~= o);
    assert(values(d.vm.stack) =~= copied.0);
    assert(values(g.vm.stack) =~= finished.0);
    assert(g.slots[2] == b.slots[2] && g.slots[7] == d.vm.stack.last());
    assert forall |i: int| 120 <= i <= 125 implies ({
        let x = #[trigger] turns[i];
        let h = ordinary_parse_init_heaps(i, heaps, q.heaps).last();
        &&& x.segment == a.segment && x.segment.shaped() && h.words() == x.heap.words()
    }) by {
        assert(turns[120] == a && turns[121] == b && turns[122] == c);
        assert(turns[123] == d && turns[124] == e && turns[125] == g);
    }
    assert forall |i: int| 120 <= i < 125 implies ({
        let x = #[trigger] turns[i];
        let p = x.launch_point(ordinary_parse_init_heaps(i, heaps, q.heaps));
        let next = turns[i+1].launch_point(ordinary_parse_init_heaps(i+1, heaps, q.heaps));
        &&& p.vm_step(fs, bytes, next)
        &&& RowTrace::ordinary_operation(fs, bytes, p, next, x.segment, turns[i+1].segment)
    }) by {
        assert(turns[120] == a && turns[121] == b && turns[122] == c);
        assert(turns[123] == d && turns[124] == e && turns[125] == g);
        let p = turns[i].launch_point(ordinary_parse_init_heaps(i, heaps, q.heaps));
        assert(p.active.kind(fs) == if i == 120 { Kind::Local(Local::Set(2)) }
            else if i == 121 { Kind::Call(data) } else if i == 122 { Kind::Text { start, end } }
            else if i == 123 { Kind::Finish } else { Kind::Local(Local::Set(7)) });
    }
    assert(ordinary_parse_init_edges(fs, bytes, turns, heaps, q.heaps));
    (turns, answers, q)
}

// Extend the existing launch projection with the very same five edges.
// The only extra heap version is the one returned by the index literal.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_init_path(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, point: RowPoint,
) -> (out: DrivePath)
    requires path.v.len() == 121, mode_zero_parse_prefix(fs, bytes, w.take(121), path),
        ordinary_parse_init_edges(fs, bytes, w, path.v.last().heaps, point.heaps),
        point == w[125].launch_point(point.heaps),
    ensures ({
        let v = out.v;
        &&& out.start == path.start && out.budget == path.budget
        &&& v.len() == 126 && v.take(121) == path.v && v[125] == point
        &&& out.seg.len() == 126 && out.seg.take(121) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, w, out)
        &&& RowTrace::ordinary_prefix(fs, bytes, v)
        &&& v[121].call(fs, v[122]) && v[123].resume(fs, v[124])
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& forall |i: int| 121 <= i < 126 ==> (#[trigger] out.seg[i]) == path.seg[120]
    }),
{
    reveal(projected_launch);
    let before = path.v.last().heaps;
    let after = point.heaps;
    let more = Seq::new(5, |j: int| w[121+j].launch_point(ordinary_parse_init_heaps(121+j, before, after)));
    let v = path.v + more;
    let seg = path.seg + Seq::new(5, |j: int| w[121+j].segment);
    let out = DrivePath { v, seg, ..path };
    assert(v.take(121) =~= path.v && seg.take(121) =~= path.seg);
    assert(w.take(121)[120] == w[120] && v[120] == w[120].launch_point(before));
    assert forall |i: int| 0 <= i < 126 implies ({
        let p = #[trigger] v[i];
        &&& p == w[i].launch_point(p.heaps) && seg[i] == w[i].segment
        &&& p.heaps.len() > 0 && crate::mode_heap::same_contents(&p.heaps.last(), &w[i].heap)
    }) by {
        let p = v[i];
        if i <= 120 {
            assert(p == path.v[i] && w[i] == w.take(121)[i]);
        } else {
            let h = ordinary_parse_init_heaps(i, before, after);
            assert(p == w[i].launch_point(h));
            assert(h.last().words() == w[i].heap.words());
        }
    }
    assert forall |i: int| 0 <= i < 125 implies #[trigger] v[i].vm_step(fs, bytes, v[i+1]) by {
        if i < 120 {
            assert(path.v[i].vm_step(fs, bytes, path.v[i+1]));
        } else {
            let p = w[i].launch_point(ordinary_parse_init_heaps(i, before, after));
            let q = w[i+1].launch_point(ordinary_parse_init_heaps(i+1, before, after));
            assert(p == v[i] && q == v[i+1] && p.vm_step(fs, bytes, q));
        }
    }
    assert forall |i: int| 0 <= i < 125 implies
        #[trigger] RowTrace::ordinary_operation(fs, bytes, v[i], v[i+1], seg[i], seg[i+1]) by {
        if i < 120 {
            assert(RowTrace::ordinary_operation(fs, bytes, path.v[i], path.v[i+1], path.seg[i], path.seg[i+1]));
        } else {
            let p = w[i].launch_point(ordinary_parse_init_heaps(i, before, after));
            let q = w[i+1].launch_point(ordinary_parse_init_heaps(i+1, before, after));
            assert(p == v[i] && q == v[i+1] && seg[i] == w[i].segment && seg[i+1] == w[i+1].segment);
            assert(RowTrace::ordinary_operation(fs, bytes, p, q, w[i].segment, w[i+1].segment));
        }
    }
    assert(v[125] == point && v.last() == point);
    assert(vm_entry(fs, v) && vm_prefix(fs, bytes, v));
    assert(projected_launch(w, v, seg) && RowTrace::ordinary_edges(fs, bytes, v, seg));
    crate::buffer_rules::replay_limits();
    assert(mode_zero_parse_prefix(fs, bytes, w, out));
    assert(v[122].callers.len() == w[122].callers.len()
        && v[123].callers.len() == w[123].callers.len() && v[124].callers.len() == w[124].callers.len());
    reveal(RowTrace::ordinary_shallower);
    let shallow = RowTrace::ordinary_shallower(v, 122);
    assert(!shallow[0] && !shallow[1] && shallow[2]);
    shallow.index_of_first_ensures(true);
    assert(shallow.index_of_first(true) == Some(2));
    reveal(RowTrace::ordinary_operations);
    assert(RowTrace::ordinary_prefix(fs, bytes, v));
    assert forall |i: int| 121 <= i < 126 implies (#[trigger] seg[i]) == path.seg[120] by {
        assert(w[i].segment == w[120].segment);
    }
    out
}


// Recover these instructions from the checked parse graph and its actual
// negation callee. The caller does not choose a separate branch target.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_guard_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
) -> (neg: usize)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let c = fs[parse as int].code@;
        let d = fs[neg as int].code@;
        &&& neg < parse < fs.len() && neg_code(fs, neg) && 43 < c.len()
        &&& c[4].kind == Kind::Loop && c[4].depth == 0 && c[5].depth == 0
        &&& c[5].kind == Kind::Local(Local::Get(3)) && c[6].depth == 1
        &&& c[6].kind == Kind::Local(Local::Get(0)) && c[7].depth == 2
        &&& c[7].kind == Kind::Op(13) && c[8].depth == 2
        &&& c[8].kind == Kind::Op(11) && c[9].depth == 1
        &&& c[9].kind == Kind::Call(neg) && c[10].depth == 1
        &&& c[10].kind == Kind::If(13) && c[13].depth == 0
        &&& c[11].kind == Kind::Break(43) && c[11].depth == 0
        &&& d[0].depth == 0 && d[1].depth == 1 && d[2].depth == 2 && d[3].depth == 1
    }),
{
    reveal(field_sites);
    reveal(parse_loop_code);
    let neg = called_at(fs, parse, 9);
    reveal(parse_guard_code);
    crate::audit_rules::buffer_rows();
    crate::audit_rules::numeric_row(10);
    crate::audit_rules::numeric_row(11);
    let c = fs[parse as int].code@;
    assert(crate::procedure::effect(c[1].kind, parse as int, 8, fs, PRIMITIVES@) == Some((1, 0)));
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 1, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 2, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 3, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 4, false, 0, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 5, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 6, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 7, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 8, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 9, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 10, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 10, true, 1, 0);
    let d = fs[neg as int].code@;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, neg as int));
    assert(d[0].depth == 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, neg as int, 0, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, neg as int, 1, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, neg as int, 2, false, 2, 1);
    neg
}

// Project a paid control move on the same receiver. The caller of the
// false arm supplies its recorded condition from the original segment.
#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_control(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    heaps: Seq<ReplayHeap>, r: DispatchStatus,
)
    requires a.id < fs.len(), a.vm.frame.pc < fs[a.id as int].code@.len() <= usize::MAX,
        valid_program(fs, PRIMITIVES@),
        ({
            let ins = fs[a.id as int].code@[a.vm.frame.pc as int];
            &&& matches!(ins.kind, Kind::Loop | Kind::If(_) | Kind::Break(_) | Kind::Else(_) | Kind::End(None) | Kind::End(Some(0)) | Kind::End(Some(2)) | Kind::End(Some(35)))
            &&& a.vm.frame.base == 0 && a.vm.stack.len() == ins.depth
            &&& crate::procedure::recorded_dispatch(a.vm.stack, a.vm.frame,
                fs[a.id as int].code@.len() as usize, a.vm.fuel, ins.kind,
                b.vm.stack, b.vm.frame, b.vm.fuel, &a.segment, &b.segment, r)
        }),
        a.heap.kind() == 0 && b == (ModeMachine { vm: b.vm, segment: b.segment, ..a }),
        a.segment.shaped() && b.segment.shaped() && b.vm.stack.len() <= 1,
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        r.0 == Ok(ReplayProgress::Moved),
    ensures mode_turn(fs, bytes, a, b, moved()),
        a.launch_point(heaps).vm_step(fs, bytes, b.launch_point(heaps)),
        RowTrace::ordinary_operation(fs, bytes, a.launch_point(heaps), b.launch_point(heaps),
            a.segment, b.segment),
{
    let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
    let len = fs[a.id as int].code@.len() as usize;
    let h = heaps.last();
    let u = a.on(h);
    let v = b.on(h);
    crate::procedure::value_limit();
    assert(answer(r, b.vm) == Answer::Moved);
    assert(controlled(k, len, u.b, v.b, r));
    assert(exists |mid: DataBoundary, out: DispatchStatus| #[trigger] controlled(k, len, u.b, mid, out)
        && v == (Machine { b: mid, ..u }) && Answer::Moved == answer(out, mid.vm)) by {
        assert(controlled(k, len, u.b, v.b, r));
    }
    assert(host(fs, bytes, u, v, Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    launch_control_edge(fs, bytes, a, b, heaps);
    if matches!(k, Kind::If(_)) {
        let p = a.launch_point(heaps);
        let q = b.launch_point(heaps);
        assert(p.active.recorded_control(fs, q.active.vm, &a.segment, &b.segment, r));
        assert(p.record_step(fs, bytes, q, &a.segment, &b.segment));
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_loop(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, fuel: usize,
) -> (b: ModeMachine)
    requires a.id < fs.len(), a.vm.frame.base == 0,
        a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX && valid_program(fs, PRIMITIVES@),
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Loop,
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 0,
        a.vm.stack.len() == 0 && fuel + 1 == a.vm.fuel,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures b == (ModeMachine { vm: b.vm, ..a }),
        b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame }),
        b.vm.stack == a.vm.stack && b.vm.fuel == fuel && mode_turn(fs, bytes, a, b, moved()),
{
    let vm = ReplayState { frame: crate::control::ReplayFrame {
        pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame }, fuel, ..a.vm };
    let b = ModeMachine { vm, ..a };
    let len = fs[a.id as int].code@.len() as usize;
    let r: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    assert(crate::procedure::recorded_dispatch(a.vm.stack, a.vm.frame, len, a.vm.fuel, Kind::Loop,
        b.vm.stack, b.vm.frame, b.vm.fuel, &a.segment, &b.segment, r));
    ordinary_parse_guard_control(fs, bytes, a, b, heaps, r);
    b
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_read_word(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    op: usize, word: u64, fuel: usize,
) -> (b: ModeMachine)
    requires op == 13 || op == 14,
        a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Op(op),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == a.vm.stack.len(),
        a.vm.frame.base == 0 && op-12 <= a.vm.stack.len() <= if op == 13 { 2int } else { 4int },
        ({
            let handle = a.vm.stack[a.vm.stack.len()-(op-12)].value;
            let cells = a.heap.words()[handle as int]@;
            &&& a.heap.handle(handle as int)
            &&& !crate::buffer_rules::is_stream_spec(0, handle)
            &&& if op == 13 {
                word == cells.len() && fuel + 3 == a.vm.fuel
            } else {
                let index = a.vm.stack.last().value;
                index <= usize::MAX && index < cells.len()
                    && word == cells[index as int] && fuel + 4 == a.vm.fuel
            }
        }),
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() <= usize::MAX && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() <= quota(),
    ensures b == (ModeMachine { vm: b.vm, ..a }),
        b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame }),
        b.vm.stack == a.vm.stack.take(a.vm.stack.len() - (op-12)).push(arg(word)) && b.vm.fuel == fuel,
        mode_turn(fs, bytes, a, b, moved()),
{
    let k = Kind::Op(op);
    let start = a.vm.stack.len() - (op-12);
    let vm = ReplayState { frame: crate::control::ReplayFrame {
        pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame },
        stack: a.vm.stack.take(start).push(arg(word)), fuel };
    let b = ModeMachine { vm, ..a };
    let h = rebased(&a.heap);
    let len = fs[a.id as int].code@.len() as usize;
    let result: crate::mode_heap::ModeResult = Ok(Some(arg(word)));
    let tell: Result<(), crate::procedure::DataFault<crate::mode_heap::ModeFault>> = Ok(());
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    crate::audit_rules::buffer_rows();
    crate::procedure::buffer_arity(k);
    crate::procedure::value_limit();
    let handle = a.vm.stack[start].value;
    assert(a.heap.handle(handle as int));
    let args = a.vm.stack.subrange(start, a.vm.stack.len() as int);
    assert(args.len() == op - 12 && args[0].value == handle);
    assert(crate::mode_heap::mode_effect(k, bytes, &a.heap, &b.heap, args, result));
    assert(mode_completion(k, bytes, a, b, result, tell));
    assert(mode_buffered(k, bytes, a, b, tell));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, done));
    assert(a.on(h).b.control(k, len, b.on(h).b, finished(tell), Some(done)));
    assert(answer(done, b.vm) == Answer::Moved);
    assert(exists |r: Result<(), crate::procedure::DataFault<crate::mode_heap::ModeFault>>,
        d: Option<DispatchStatus>| #[trigger] mode_buffered(k, bytes, a, b, r)
        && #[trigger] a.on(h).b.control(k, len, b.on(h).b, finished(r), d)
        && moved() == match d {
            Some(status) => ModeAnswer { told: answer(status, b.vm), fault: None },
            None => ModeAnswer { told: Answer::Stopped, fault: match r {
                Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None,
            } },
        }) by {
        assert(mode_buffered(k, bytes, a, b, tell)
            && a.on(h).b.control(k, len, b.on(h).b, finished(tell), Some(done)));
    }
    assert(mode_turn(fs, bytes, a, b, moved()));
    b
}


// Use the four stack/fuel snapshots of the original Loop, Get, Get, Len.
// Len records a read of the last replay heap and changes no physical word.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_guard_head(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == o.len()+1 && o.len() >= 125
            && ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        ({
            let a = w.last();
            let length = a.heap.words()[1]@.len() as u64;
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 4, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.slots.len() == 8
            &&& a.slots[0].value == 1
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(1) && a.heap.size() <= usize::MAX
            &&& a.heap.words()[1]@.len() <= 524288 && a.segment.shaped()
            &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            &&& heaps.last().used() <= quota() && crate::mode_heap::covered(&heaps.last(), &a.heap)
            &&& steps.len() == 4
            &&& steps[0].0.len() == 0 && steps[0].1 + 1 == a.vm.fuel
            &&& steps[1].0 == seq![a.slots[3].value] && steps[1].1 + 1 == steps[0].1
            &&& steps[2].0 == seq![a.slots[3].value, 1u64] && steps[2].1 + 1 == steps[1].1
            &&& steps[3].0 == seq![a.slots[3].value, length] && steps[3].1 + 3 == steps[2].1
        }),
    ensures ({
        let (turns, answers) = out;
        let a = w.last();
        &&& turns.len() == w.len()+4 && answers.len() == o.len()+4
            && turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& forall |i: int| w.len() <= i < w.len()+4 ==> ({
            let b = #[trigger] turns[i];
            &&& b == (ModeMachine { vm: b.vm, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: (i-w.len()+5) as usize, ..a.vm.frame })
            &&& values(b.vm.stack) == steps[i-w.len()].0 && b.vm.fuel == steps[i-w.len()].1
        })
        &&& turns[w.len() as int+3].vm.stack == seq![a.slots[3], expansion::lit(a.heap.words()[1]@.len() as u64)]
        &&& turns[w.len() as int+3] == (ModeMachine { vm: turns[w.len() as int+3].vm, ..a })
        &&& turns[w.len() as int+3].vm.frame == (crate::control::ReplayFrame { pc: 8, ..a.vm.frame })
        &&& turns[w.len() as int+3].vm.fuel == steps[3].1
    }),
{
    ordinary_parse_guard_code(fs, parse, line, fields, row);
    let a = w.last();
    let b = ordinary_parse_guard_loop(fs, bytes, a, heaps, steps[0].1 as usize);
    let (c, _) = ordinary_launch_tail_get(fs, bytes, b, heaps, 3, steps[1].1 as usize);
    let (d, _) = ordinary_launch_tail_get(fs, bytes, c, heaps, 0, steps[2].1 as usize);
    let e = ordinary_parse_read_word(fs, bytes, d, heaps, 13, steps[3].0.last(), steps[3].1 as usize);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, w, o, b);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, c);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, d);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, e);
    assert(turns.take(w.len() as int) =~= w && answers.take(o.len() as int) =~= o);
    assert(d.vm.stack =~= seq![a.slots[3], a.slots[0]]);
    assert(e.vm.stack =~= seq![a.slots[3], arg(a.heap.words()[1]@.len() as u64)]);
    assert(values(b.vm.stack) =~= steps[0].0 && values(c.vm.stack) =~= steps[1].0);
    assert(values(d.vm.stack) =~= steps[2].0 && values(e.vm.stack) =~= steps[3].0);
    assert forall |i: int| w.len() <= i < w.len()+4 implies ({
        let x = #[trigger] turns[i];
        &&& x == (ModeMachine { vm: x.vm, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (i-w.len()+5) as usize, ..a.vm.frame })
        &&& values(x.vm.stack) == steps[i-w.len()].0 && x.vm.fuel == steps[i-w.len()].1
    }) by {
        assert(turns[w.len() as int] == b && turns[w.len() as int+1] == c && turns[w.len() as int+2] == d && turns[w.len() as int+3] == e);
    }
    (turns, answers)
}

// The arithmetic result comes from the paid native operation and the
// expansion of its actual replay operands in the incoming segment.
#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_numeric(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, n: usize,
    steps: (Seq<u64>, u64), next: ReplaySegment, word: expansion::Written,
) -> (b: ModeMachine)
    requires n == 0 || n == 10 || n == 11,
        a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Op(n),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 2,
        a.vm.frame.base == 0 && a.vm.stack.len() == 2 && steps.1 + 4 == a.vm.fuel,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ({
            let e = crate::procedure::operands(n, a.vm.stack);
            &&& a.segment.nodes().len() + expansion::cost(e) <= crate::audit_rules::K5_ROWS
            &&& expansion::emitted(&a.segment, &next, e, word)
            &&& steps.0.len() == 1
            &&& crate::audit_rules::word_result(n, a.vm.stack[0].value, a.vm.stack[1].value, steps.0[0])
        }),
    ensures ({
        &&& b == (ModeMachine { vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+1) as usize, ..a.vm.frame })
        &&& b.vm.stack == seq![word.0] && b.vm.fuel == steps.1 && values(b.vm.stack) == steps.0
        &&& b.segment.shaped() && mode_turn(fs, bytes, a, b, moved())
    }),
{
    let e = crate::procedure::operands(n, a.vm.stack);
    assert(expansion::ready(&a.segment, &a.segment, expansion::cost(e), Ok(None)));
    assert(expansion::transition(&a.segment, &next, e, Ok((None, Some(word)))));
    ordinary_parse_recorded_numeric(fs, bytes, a, heaps, n, steps, next, (None, word))
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_recorded_binary(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, n: usize,
    steps: (Seq<u64>, u64), next: ReplaySegment, recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (b: ModeMachine)
    requires matches!(n, 0 | 1 | 2 | 5 | 7 | 8 | 10 | 11),
        a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Op(n),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == a.vm.stack.len(),
        a.vm.frame.base == 0 && 2 <= a.vm.stack.len() <= 5 && steps.1 + 4 == a.vm.fuel,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ({
            let e = crate::procedure::operands(n, a.vm.stack);
            &&& expansion::transition(&a.segment, &next, e, Ok((recorded.0, Some(recorded.1))))
            &&& steps.0.len() == a.vm.stack.len()-1
            &&& steps.0.take(a.vm.stack.len()-2) == values(a.vm.stack.take(a.vm.stack.len()-2))
            &&& crate::audit_rules::word_result(n, a.vm.stack[a.vm.stack.len()-2].value, a.vm.stack.last().value, steps.0.last())
        }),
    ensures ({
        &&& b == (ModeMachine { vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+1) as usize, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack.take(a.vm.stack.len()-2).push(recorded.1.0) && b.vm.fuel == steps.1 && values(b.vm.stack) == steps.0
        &&& b.segment.shaped() && mode_turn(fs, bytes, a, b, moved())
    }),
{
    let (seal, word) = recorded;
    let k = Kind::Op(n);
    let len = fs[a.id as int].code@.len() as usize;
    let fuel = steps.1 as usize;
    let vm = ReplayState { frame: crate::control::ReplayFrame {
        pc: (a.vm.frame.pc+1) as usize, ..a.vm.frame }, stack: a.vm.stack.take(a.vm.stack.len()-2).push(word.0), fuel };
    let b = ModeMachine { vm, segment: next, ..a };
    let e = crate::procedure::operands(n, a.vm.stack);
    let receipt = Ok((seal, Some(word)));
    let status: crate::procedure::NumericStatus = (Ok(()), Some((seal, word.1)));
    let d: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let h = heaps.last();
    crate::audit_rules::numeric_row(n);
    crate::procedure::value_limit();
    assert(expansion::answer(e, word.0.value));
    assert(word.0.value == steps.0.last());
    assert(values(vm.stack).last() == word.0.value);
    let start = choose |s: ReplaySegment| #[trigger] expansion::ready(&a.segment, &s, expansion::cost(e), Ok(seal))
        && s.shaped() && expansion::emitted(&s, &next, e, word);
    assert(expansion::emitted(&start, &next, e, word));
    assert(expansion::transition(&a.segment, &next, e, receipt));
    assert(expansion::sourced(&next, word.0));
    assert(crate::procedure::can_invoke(k, PRIMITIVES@, 0, 0, a.vm.stack, a.vm.fuel));
    assert(crate::procedure::numeric_completion(n, &a.segment, &next, a.vm.stack, vm.stack,
        a.vm.fuel, fuel, receipt, status));
    assert(crate::procedure::numeric_instruction(n, &a.segment, &next, 0, a.vm.stack, vm.stack,
        a.vm.fuel, fuel, status));
    assert(crate::procedure::recorded_dispatch(vm.stack, a.vm.frame, len, fuel, k,
        vm.stack, vm.frame, fuel, &next, &next, d));
    let u = a.on(h).b;
    let v = b.on(h).b;
    let op = Operation::Numeric(status);
    assert(u.applied(k, REPLAY_MODE, bytes, v, op));
    assert(u.control(k, len, v, op, Some(d)));
    assert(host(fs, bytes, a.on(h), b.on(h), Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    let prefix = a.vm.stack.len()-2;
    assert(values(b.vm.stack).take(prefix) =~= values(a.vm.stack.take(prefix)));
    assert(steps.0 =~= steps.0.take(prefix).push(steps.0.last()));
    assert(values(b.vm.stack) =~= steps.0);
    b
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_push(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, value: u64, fuel: usize,
) -> (b: ModeMachine)
    requires a.id < fs.len(), a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Local(Local::Push(value)),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == a.vm.stack.len(),
        a.vm.frame.base == 0 && a.vm.stack.len() <= 3 && fuel + 1 == a.vm.fuel,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures b == (ModeMachine { vm: b.vm, ..a }),
        b.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame }),
        b.vm.stack == a.vm.stack.push(arg(value)) && b.vm.fuel == fuel && mode_turn(fs, bytes, a, b, moved()),
{
    let l = Local::Push(value);
    let k = Kind::Local(l);
    let vm = ReplayState { frame: crate::control::ReplayFrame {
        pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame }, stack: a.vm.stack.push(arg(value)), fuel };
    let b = ModeMachine { vm, ..a };
    let h = heaps.last();
    let code = fs[a.id as int].code@;
    let f = a.vm.frame;
    let len = code.len() as usize;
    let r: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let op = Operation::Intrinsic(Ok(()));
    crate::procedure::value_limit();
    assert(crate::procedure::recorded_dispatch(vm.stack, f, len, fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &b.segment, r));
    let m = a.on(h);
    let n = b.on(h);
    assert(vm.stack == crate::control::local_stack(l, a.vm.stack, a.slots));
    assert(b.slots == crate::control::local_slots(l, a.vm.stack, a.slots));
    assert(m.b.applied(k, REPLAY_MODE, bytes, n.b, op));
    assert(m.b.control(k, len, n.b, op, Some(r)));
    assert(answer(r, n.b.vm) == Answer::Moved);
    assert(exists |o: Operation, d: Option<DispatchStatus>| m.b.applied(k, REPLAY_MODE, bytes, n.b, o)
        && #[trigger] m.b.control(k, len, n.b, o, d)
        && Answer::Moved == match d { Some(d) => answer(d, n.b.vm), None => failure(o) }) by {
        assert(m.b.applied(k, REPLAY_MODE, bytes, n.b, op) && m.b.control(k, len, n.b, op, Some(r)));
    }
    assert(code[f.pc as int].kind == k);
    assert(!(m.id >= fs.len() || f.pc >= code.len() || f.base > m.b.vm.stack.len()
        || m.b.vm.stack.len() - f.base != code[f.pc as int].depth));
    assert(n.id == m.id && n.callers == m.callers);
    assert(host(fs, bytes, m, n, Answer::Moved));
    assert(mode_turn(fs, bytes, a, b, moved()));
    b
}


#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_if(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    target: usize, fuel: usize, next: ReplaySegment, written: expansion::Written,
) -> (b: ModeMachine)
    requires a.id < fs.len(), valid_program(fs, PRIMITIVES@),
        a.vm.frame.pc < target < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::If(target),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 1,
        a.vm.frame.base == 0 && a.vm.stack.len() == 1 && fuel + 1 == a.vm.fuel,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        a.segment.nodes().len() + 3 <= crate::audit_rules::K5_ROWS,
        expansion::emitted(&a.segment, &next, expansion::Expansion::Condition(a.vm.stack.last()), written),
    ensures b == (ModeMachine { vm: b.vm, segment: next, ..a }),
        b.vm.frame == (crate::control::ReplayFrame {
            pc: if a.vm.stack.last().value == 0 { target } else { (a.vm.frame.pc + 1) as usize },
            ..a.vm.frame }),
        b.vm.stack.len() == 0 && b.vm.fuel == fuel, b.segment.shaped(),
        mode_turn(fs, bytes, a, b, moved()),
{
    let cond = expansion::Expansion::Condition(a.vm.stack.last());
    assert(expansion::ready(&a.segment, &a.segment, 3, Ok(None)));
    assert(expansion::transition(&a.segment, &next, cond, Ok((None, Some(written)))));
    ordinary_parse_recorded_if(fs, bytes, a, heaps, target, fuel, next, (None, written))
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_recorded_if(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    target: usize, fuel: usize, next: ReplaySegment, recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (b: ModeMachine)
    requires a.id < fs.len(), valid_program(fs, PRIMITIVES@),
        a.vm.frame.pc < target < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::If(target),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 1,
        a.vm.frame.base == 0 && a.vm.stack.len() == 1 && fuel + 1 == a.vm.fuel,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        next.shaped(),
        expansion::transition(&a.segment, &next,
            expansion::Expansion::Condition(a.vm.stack.last()), Ok((recorded.0, Some(recorded.1)))),
    ensures b == (ModeMachine { vm: b.vm, segment: next, ..a }),
        b.vm.frame == (crate::control::ReplayFrame {
            pc: if a.vm.stack.last().value == 0 { target } else { (a.vm.frame.pc + 1) as usize },
            ..a.vm.frame }),
        b.vm.stack.len() == 0 && b.vm.fuel == fuel, b.segment.shaped(),
        mode_turn(fs, bytes, a, b, moved()),
{
    let pc = if a.vm.stack.last().value == 0 { target } else { (a.vm.frame.pc + 1) as usize };
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc, ..a.vm.frame },
        stack: Seq::empty(), fuel };
    let b = ModeMachine { vm, segment: next, ..a };
    let k = Kind::If(target);
    let len = fs[a.id as int].code@.len() as usize;
    let r: DispatchStatus = (Ok(ReplayProgress::Moved), Some(recorded));
    assert(vm.stack =~= a.vm.stack.drop_last());
    assert(crate::procedure::recorded_dispatch(a.vm.stack, a.vm.frame, len, a.vm.fuel, k,
        vm.stack, vm.frame, fuel, &a.segment, &next, r));
    ordinary_parse_guard_control(fs, bytes, a, b, heaps, r);
    b
}

pub(crate) type OrdinaryRecordedWrite = (Option<crate::scalar_closure::Seal>, expansion::Written);

// The not call pays for one argument, reads the same tagged Lt result and
// comes back without a second pop. Its Finish restores the saved parse frame.
#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_not(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, neg: usize,
    steps: Seq<(Seq<u64>, u64)>, next: ReplaySegment, recorded: OrdinaryRecordedWrite,
) -> (out: Seq<ModeMachine>)
    requires neg < a.id < fs.len(), valid_program(fs, PRIMITIVES@), neg_code(fs, neg),
        a.vm.frame.pc + 1 < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Call(neg)
            && fs[a.id as int].code@[a.vm.frame.pc as int].depth == 1,
        fs[neg as int].code@[0].depth == 0 && fs[neg as int].code@[1].depth == 1
            && fs[neg as int].code@[2].depth == 2 && fs[neg as int].code@[3].depth == 1,
        a.vm.frame.base == 0 && 1 <= a.vm.frame.depth <= 4,
        a.vm.stack == seq![a.vm.stack.last()],
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        ({
            let flag = a.vm.stack.last().value;
            let e = expansion::Expansion::Numeric(10, a.vm.stack.last(), arg(0));
            &&& expansion::transition(&a.segment, &next, e, Ok((recorded.0, Some(recorded.1))))
            &&& steps.len() == 4
            &&& steps[0].0.len() == 0 && steps[0].1 + 1 == a.vm.fuel
            &&& steps[1].0 == seq![flag] && steps[1].1 + 1 == steps[0].1
            &&& steps[2].0 == seq![flag, 0u64] && steps[2].1 + 1 == steps[1].1
            &&& steps[3].0 == seq![(flag == 0) as u64] && steps[3].1 + 4 == steps[2].1
        }),
    ensures ({
        let caller = Waiting { id: a.id, vm: a.vm, slots: a.slots };
        let back = out[4];
        &&& out.len() == 5 && out[4] == out.last()
        &&& mode_turn(fs, bytes, a, out[0], moved())
        &&& forall |i: int| 0 <= i < 4 ==> #[trigger] mode_turn(fs, bytes, out[i], out[i+1], moved())
        &&& forall |i: int| 0 <= i < 4 ==> ({
            let b = #[trigger] out[i];
            &&& b.id == neg && b.vm.frame == (crate::control::ReplayFrame { pc: i as usize, base: 0, depth: (a.vm.frame.depth + 1) as usize })
            &&& b.callers == a.callers.push(caller) && b.slots == seq![a.vm.stack.last()]
            &&& b.heap == a.heap && b.files == a.files
            &&& b.segment == if i < 3 { a.segment } else { next }
            &&& values(b.vm.stack) == steps[i].0 && b.vm.fuel == steps[i].1
        })
        &&& back == (ModeMachine { vm: back.vm, segment: next, ..a })
        &&& back.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc + 1) as usize, ..a.vm.frame })
        &&& back.vm.stack == seq![recorded.1.0] && back.vm.fuel == steps[3].1
        &&& recorded.1.0.value == ((a.vm.stack.last().value == 0) as u64)
        &&& back.segment.shaped()
    }),
{
    let f = fs[neg as int];
    let args = crate::procedure_render::entry_slots(f, values(a.vm.stack), 1);
    let (entry, _) = ordinary_launch_tail_call(fs, bytes, a, heaps, neg, steps[0].1 as usize, args);
    let (read, _) = ordinary_launch_tail_get(fs, bytes, entry, heaps, 0, steps[1].1 as usize);
    assert(entry.slots =~= seq![a.vm.stack.last()]);
    let zero = ordinary_parse_push(fs, bytes, read, heaps, 0, steps[2].1 as usize);
    assert(zero.vm.stack =~= seq![a.vm.stack.last(), arg(0)]);
    let e = crate::procedure::operands(10, zero.vm.stack);
    assert(e == expansion::Expansion::Numeric(10, a.vm.stack.last(), arg(0)));
    crate::audit_rules::numeric_row(10);
    assert(recorded.1.0.value == ((a.vm.stack.last().value == 0) as u64));
    assert(crate::audit_rules::word_result(10, a.vm.stack.last().value, 0, steps[3].0[0]));
    let eq = ordinary_parse_recorded_numeric(fs, bytes, zero, heaps, 10, steps[3], next, recorded);
    let (back, _) = ordinary_parse_resume(fs, bytes, eq, heaps, a);
    let result = seq![entry, read, zero, eq, back];
    assert(values(entry.vm.stack) =~= steps[0].0 && values(read.vm.stack) =~= steps[1].0);
    assert(values(zero.vm.stack) =~= steps[2].0);
    assert forall |i: int| 0 <= i < 4 implies #[trigger] mode_turn(fs, bytes, result[i], result[i+1], moved()) by {
        assert(result[0] == entry && result[1] == read && result[2] == zero && result[3] == eq && result[4] == back);
    }
    assert forall |i: int| 0 <= i < 4 implies ({
        let b = #[trigger] result[i];
        &&& b.id == neg && b.vm.frame == (crate::control::ReplayFrame { pc: i as usize, base: 0, depth: (a.vm.frame.depth + 1) as usize })
        &&& b.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
        &&& b.slots == seq![a.vm.stack.last()] && b.heap == a.heap && b.files == a.files
        &&& b.segment == if i < 3 { a.segment } else { next }
        &&& values(b.vm.stack) == steps[i].0 && b.vm.fuel == steps[i].1
    }) by {
        assert(result[0] == entry && result[1] == read && result[2] == zero && result[3] == eq);
    }
    result
}

// The six native snapshots surround exactly three original expansions.
// The two frame moves share the physical snapshots at the call boundary.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_guard_test(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>,
    segments: (ReplaySegment, ReplaySegment, ReplaySegment),
    written: (OrdinaryRecordedWrite, OrdinaryRecordedWrite, OrdinaryRecordedWrite),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == o.len()+1 && o.len() >= 129
            && ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        ({
            let a = w.last();
            let (lt, eq, branch) = written;
            let length = a.heap.words()[1]@.len() as u64;
            let less = if a.vm.stack[0].value < length { 1u64 } else { 0u64 };
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 8, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 2 && a.vm.stack[1].value == length
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(1)
            &&& a.heap.words()[1]@.len() <= 524288 && a.segment.shaped()
            &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            &&& steps.len() == 6
            &&& steps[0].0 == seq![less] && steps[0].1 + 4 == a.vm.fuel
            &&& steps[1].0.len() == 0 && steps[1].1 + 1 == steps[0].1
            &&& steps[2].0 == seq![less] && steps[2].1 + 1 == steps[1].1
            &&& steps[3].0 == seq![less, 0u64] && steps[3].1 + 1 == steps[2].1
            &&& steps[4].0 == seq![(1-less) as u64] && steps[4].1 + 4 == steps[3].1
            &&& steps[5].0.len() == 0 && steps[5].1 + 1 == steps[4].1
            &&& expansion::transition(&a.segment, &segments.0, crate::procedure::operands(11, a.vm.stack),
                Ok((lt.0, Some(lt.1))))
            &&& expansion::transition(&segments.0, &segments.1, expansion::Expansion::Numeric(10, lt.1.0, expansion::lit(0)),
                Ok((eq.0, Some(eq.1))))
            &&& expansion::transition(&segments.1, &segments.2, expansion::Expansion::Condition(eq.1.0),
                Ok((branch.0, Some(branch.1))))
        }),
    ensures ({
        let (turns, answers) = out;
        let a = w.last();
        let back = turns[w.len() as int+5];
        let more = a.vm.stack[0].value < a.vm.stack[1].value;
        let b = turns[w.len() as int+6];
        &&& turns.len() == w.len()+7 && answers.len() == o.len()+7
            && turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& turns[w.len() as int] == (ModeMachine { vm: turns[w.len() as int].vm, segment: segments.0, ..a })
        &&& turns[w.len() as int].vm.frame == (crate::control::ReplayFrame { pc: 9, ..a.vm.frame })
        &&& turns[w.len() as int].vm.stack == seq![written.0.1.0] && written.0.1.0.value == (if more { 1u64 } else { 0u64 })
        &&& (forall |i: int| w.len()+1 <= i <= w.len()+4 ==> ({
            let child = #[trigger] turns[i];
            &&& fs[parse as int].code@[9].kind == Kind::Call(child.id) && child.vm.frame.pc == i-w.len()-1
            &&& child.callers == a.callers.push(Waiting { id: parse, vm: turns[w.len() as int].vm, slots: a.slots })
            &&& child.slots == seq![written.0.1.0] && child.files == a.files && child.heap == a.heap
            &&& child.segment == if i < w.len()+4 { segments.0 } else { segments.1 }
            &&& values(child.vm.stack) == steps[i-w.len()].0 && child.vm.fuel == steps[i-w.len()].1
        }))
        &&& back == (ModeMachine { vm: back.vm, segment: segments.1, ..a })
        &&& back.vm.frame == (crate::control::ReplayFrame { pc: 10, ..a.vm.frame })
        &&& back.vm.stack == seq![written.1.1.0] && written.1.1.0.value == (if more { 0u64 } else { 1u64 }) && back.vm.fuel == steps[4].1
        &&& b == (ModeMachine { vm: b.vm, segment: segments.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if more { 13usize } else { 11usize }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == steps[5].1
        &&& b.segment.shaped()
    }),
{
    let neg = ordinary_parse_guard_code(fs, parse, line, fields, row);
    let a = w.last();
    let (lt, eq, branch) = written;
    let (compared, negated, last) = segments;
    crate::audit_rules::numeric_row(11);
    assert(crate::audit_rules::word_result(11, a.vm.stack[0].value, a.vm.stack[1].value, steps[0].0[0]));
    let b = ordinary_parse_recorded_numeric(fs, bytes, a, heaps, 11, steps[0], compared, lt);
    assert(expansion::cost(crate::procedure::operands(11, a.vm.stack)) == 8);
    let body = ordinary_parse_guard_not(fs, bytes, b, heaps, neg, steps.subrange(1, 5), negated, eq);
    let ret = body[4];
    let end = ordinary_parse_recorded_if(fs, bytes, ret, heaps, 13, steps[5].1 as usize, last, branch);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, w, o, b);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, body[0]);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, body[1]);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, body[2]);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, body[3]);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, ret);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, turns, answers, end);
    assert(turns.take(w.len() as int) =~= w && answers.take(o.len() as int) =~= o);
    assert forall |i: int| w.len()+1 <= i <= w.len()+4 implies ({
        let child = #[trigger] turns[i];
        &&& child.id == called_at(fs, parse, 9) && child.vm.frame.pc == i-w.len()-1
        &&& child.callers == a.callers.push(Waiting { id: parse, vm: b.vm, slots: a.slots })
        &&& child.slots == seq![lt.1.0] && child.files == a.files && child.heap == a.heap
        &&& child.segment == if i < w.len()+4 { compared } else { negated }
        &&& values(child.vm.stack) == steps[i-w.len()].0 && child.vm.fuel == steps[i-w.len()].1
    }) by {
        assert(turns[i] == body[i-w.len()-1]);
    }
    (turns, answers)
}

// The ordinary projection uses the decoded line, parse and field loop heads.
pub(super) open spec fn projected_parse_kind(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine) -> bool {
    let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
    &&& if buffer_kind(k) { projected_buffer_kind(k, bytes) }
        else { matches!(k, Kind::Local(_) | Kind::Op(0 | 1 | 2 | 5 | 7 | 8 | 10 | 11) | Kind::Call(_)
            | Kind::Finish | Kind::If(_) | Kind::Loop | Kind::Break(_)
            | Kind::Else(_) | Kind::End(None)
            | Kind::End(Some(0)) | Kind::End(Some(2)) | Kind::End(Some(35)) | Kind::End(Some(4))) }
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
                buffer_kind(k) ==> h.used() + projected_buffer_growth(k, a.vm.stack) <= quota()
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
        &&& z.used() <= h.used() + projected_buffer_growth(v.last().active.kind(fs), v.last().active.vm.stack)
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
    } else if matches!(k, Kind::Local(_) | Kind::Op(0 | 1 | 2 | 5 | 7 | 8 | 10 | 11)) {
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
    assert(q.heaps.last().used() <= heaps.last().used() + projected_buffer_growth(k, a.vm.stack));
    (y, ys)
}

// The loop guard and the final rows test both read a length without
// allocating cells. Keep the same projection available for either test.
pub(crate) closed spec fn mode_zero_parse_prefix(fs: Seq<Function>, bytes: Seq<u8>,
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

pub(crate) proof fn ordinary_parse_path_heap(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
    ensures ({
        let i = path.v.len() - 1;
        let row = path.v.last();
        let heap = row.heaps.last();
        &&& path.v.len() <= w.len() && path.seg.len() == path.v.len()
        &&& row == w[i].launch_point(row.heaps) && path.seg.last() == w[i].segment
        &&& w[i].heap.kind() == 0 && w[i].heap.valid()
        &&& row.heaps.len() > 0 && heap.valid()
        &&& heap.words() == w[i].heap.words() && crate::mode_heap::covered(&heap, &w[i].heap)
        &&& heap.used() <= quota()
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let i = path.v.len() - 1;
    assert(path.v.last() == path.v[i] && path.seg.last() == path.seg[i]);
}

pub(crate) proof fn ordinary_parse_path_same_callers(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    turns: Seq<ModeMachine>, extended: DrivePath,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), mode_zero_parse_prefix(fs, bytes, turns, extended),
        path.v.len() == w.len() && extended.v.len() == turns.len(),
        w.last().callers == turns.last().callers,
    ensures path.v.last().callers == extended.v.last().callers,
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_parse_path_heap(fs, bytes, turns, extended);
    reveal(ModeMachine::launch_point);
    assert(path.v.last().callers =~= extended.v.last().callers);
}

/// Recover the field-call preface from the ordinary path before the scan runs.
pub(crate) proof fn ordinary_field_entry_at(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    parse: usize, line: usize, fields: usize, row: usize, j: int, scan: LineScan,
) -> (out: (FieldEntry, ReplayHeap, RowPoint))
    requires mode_zero_parse_prefix(fs, bytes, w, path), field_sites(fs, parse, line, fields, row),
        FieldEntry::ordinary_call_site(path.v, j, parse, scan),
    ensures FieldEntry::ordinary_observation(fs, path.v, j, fields, scan, out.0, out.1, out.2),
{
    reveal(mode_zero_parse_prefix);
    RowTrace::ordinary_field_entry_at(fs, bytes, path, parse, line, fields, row, j, scan)
}

pub(crate) proof fn ordinary_parse_row_frame(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, i: int,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), 0 <= i < path.v.len(),
    ensures path.v[i].active == (RowFrame { id: w[i].id, vm: w[i].vm, slots: w[i].slots }),
        path.seg[i] == w[i].segment, path.v[i].files == w[i].files,
{
    ordinary_line_project_record_at(fs, bytes, w, path, i);
    reveal(ModeMachine::launch_point);
}

pub(crate) proof fn ordinary_parse_keeps_word(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, at: int, word: ReplayWord,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        0 <= at < path.v.len(), expansion::sourced(&path.seg[at], word),
    ensures expansion::sourced(&path.seg.last(), word),
{
    reveal(mode_zero_parse_prefix);
    RowTrace::ordinary_path_keeps_word(fs, bytes, path.v, path.seg, at, path.v.len()-1, word);
}

pub(super) open spec fn guard_turns(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, first: int, n: nat) -> bool {
    forall |i: int| first <= i < first+n ==> {
        let a = #[trigger] w[i];
        &&& turned(fs, bytes, w, o, i) && o[i] == moved()
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, a)
        &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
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


// Len has a replay history entry so its read can be checked. That entry
// is the same heap, and the non-buffer moves preserve the whole history.
proof fn ordinary_parse_guard_heap_step(
    fs: Seq<Function>, bytes: Seq<u8>, a: RowPoint, b: RowPoint,
)
    requires a.heaps.len() > 0, a.vm_step(fs, bytes, b),
        a.active.kind(fs) == Kind::Op(13) || !buffer_kind(a.active.kind(fs)),
    ensures b.heaps == if a.active.kind(fs) == Kind::Op(13) {
        a.heaps.push(a.heaps.last())
    } else { a.heaps },
{
    let k = a.active.kind(fs);
    if k == Kind::Op(13) {
        let ready = choose |r: ReplayState| #[trigger] a.data_done(fs, bytes, b, r)
            && step_result::<()>(fs, a.active.id as int, r, b.active.vm, Ok(ReplayProgress::Moved));
        let p = a.heaps.last();
        let q = b.heaps.last();
        let stack = a.active.vm.stack;
        let fuel = a.active.vm.fuel;
        crate::audit_rules::buffer_rows();
        crate::procedure::buffer_arity(k);
        assert(crate::procedure::buffer_transition(k, bytes, &p, &q, a.active.vm.frame.base,
            stack, ready.stack, fuel, ready.fuel, Ok(())));
        let result = choose |r| #[trigger] crate::procedure::buffer_completion(k, bytes, &p, &q,
            stack, ready.stack, fuel, ready.fuel, r, Ok(()));
        assert(crate::procedure::buffer_effect(k, bytes, &p, &q,
            stack.subrange(stack.len()-1, stack.len() as int), result));
        assert(q == p);
    } else if matches!(k, Kind::Local(_) | Kind::Op(_)) {
        let ready = choose |r: ReplayState| #[trigger] a.data_done(fs, bytes, b, r)
            && step_result::<()>(fs, a.active.id as int, r, b.active.vm, Ok(ReplayProgress::Moved));
        assert(a.data_done(fs, bytes, b, ready));
    }
}

// The field read adds the Op14 observation with the same heap contents.
#[verifier::spinoff_prover]
proof fn ordinary_field_byte_history(fs: Seq<Function>, bytes: Seq<u8>, a: RowPoint, b: RowPoint)
    requires a.vm_step(fs, bytes, b), a.active.kind(fs) == Kind::Op(14),
        a.heaps.len() > 0 && b.heaps.len() > 0, a.active.vm.stack.len() >= 2,
    ensures b.heaps == a.heaps.push(a.heaps.last()),
        a.moved(fs, seq![], b, a.dispatch_input(fs, b)),
        step_result::<()>(fs, a.active.id as int, a.dispatch_input(fs, b), b.active.vm, Ok(ReplayProgress::Moved)),
{
    let h = a.heaps.last();
    let l = a.active.vm.stack;
    let args = l.subrange(l.len()-2, l.len() as int);
    RowTrace::parse_recover_line_value(fs, bytes, a, b, &h, 14, args);
    a.launch_vm_data(fs, bytes, b);
    let ready = a.dispatch_input(fs, b);
    assert(a.moved(fs, bytes, b, ready));
    a.launch_vm_buffer(fs, bytes, b, ready);
}

proof fn ordinary_parse_guard_heap_history(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, end: int,
)
    requires 125 <= end < v.len(), vm_prefix(fs, bytes, v), v[125].heaps.len() > 0,
        forall |i: int| 125 <= i < end ==> ({
            let k = (#[trigger] v[i]).active.kind(fs);
            if i == 128 { k == Kind::Op(13) } else { !buffer_kind(k) }
        }),
    ensures v[end].heaps == if end <= 128 { v[125].heaps } else { v[125].heaps.push(v[125].heaps.last()) },
    decreases end - 125,
{
    if end > 125 {
        let i = end - 1;
        ordinary_parse_guard_heap_history(fs, bytes, v, i);
        assert(i + 1 == end);
        assert(v[i].vm_step(fs, bytes, v[i+1]));
        ordinary_parse_guard_heap_step(fs, bytes, v[i], v[i+1]);
    }
}


// Lift the checked prefix to the longer sequence without changing its state.
proof fn ordinary_parse_keep_prefix(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
)
    requires w.len() >= path.v.len(), mode_zero_parse_prefix(fs, bytes, w.take(path.v.len() as int), path),
    ensures mode_zero_parse_prefix(fs, bytes, w, path),
{
    reveal(projected_launch);
    assert forall |i: int| 0 <= i < path.v.len() implies ({
        let p = #[trigger] path.v[i];
        &&& p == w[i].launch_point(p.heaps) && path.seg[i] == w[i].segment
        &&& p.heaps.len() > 0 && crate::mode_heap::same_contents(&p.heaps.last(), &w[i].heap)
    }) by { assert(w.take(path.v.len() as int)[i] == w[i]); }
    let end = path.v.len() - 1;
    assert(w.take(path.v.len() as int)[end] == w[end]);
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_sites(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
) -> (neg: usize)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 137 && o.len() == 136 && ordinary_after_second_mode(fs, bytes, w, o, 5, 136),
        forall |i: int| 125 <= i <= 130 ==> ({
            let a = #[trigger] w[i];
            a.id == parse && a.vm.frame.pc == i-121 && a.callers == w[125].callers
        }),
        forall |i: int| 131 <= i <= 134 ==> ({
            let a = #[trigger] w[i];
            &&& fs[parse as int].code@[9].kind == Kind::Call(a.id)
            &&& a.vm.frame.pc == i-131
            &&& a.callers == w[130].callers.push(Waiting { id: parse, vm: w[130].vm, slots: w[130].slots })
        }),
        w[135].id == parse && w[135].vm.frame.pc == 10 && w[135].callers == w[125].callers,
        w[136].id == parse && w[136].vm.frame.pc == 13 && w[136].callers == w[125].callers,
    ensures guard_turns(fs, bytes, w, o, 125, 11),
        forall |i: int| 125 <= i < 136 ==> ({
            let a = #[trigger] w[i];
            let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
            &&& if i == 128 { k == Kind::Op(13) } else { !buffer_kind(k) }
            &&& i == 130 ==> k == Kind::Call(neg)
            &&& i == 134 ==> k == Kind::Finish
        }),
{
    let neg = ordinary_parse_guard_code(fs, parse, line, fields, row);
    assert forall |i: int| 125 <= i < 136 implies ({
        let a = #[trigger] w[i];
        &&& turned(fs, bytes, w, o, i) && o[i] == moved()
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, a)
        &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
        &&& ({
            let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
            &&& if i == 128 { k == Kind::Op(13) } else { !buffer_kind(k) }
            &&& i == 130 ==> k == Kind::Call(neg)
            &&& i == 134 ==> k == Kind::Finish
        })
    }) by {
        if i < 131 {
            assert(w[i].id == parse && w[i].vm.frame.pc == i-121);
        } else if i < 135 {
            assert(w[i].id == neg && w[i].vm.frame.pc == i-131);
            if i == 134 {
                assert(w[i].callers.last() == (Waiting { id: parse, vm: w[130].vm, slots: w[130].slots }));
                assert(w[130].vm.frame.pc == 9);
            }
        }
    }
    assert(guard_turns(fs, bytes, w, o, 125, 11));
    neg
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, neg: usize,
) -> (out: DrivePath)
    requires w.len() == 137 && o.len() == 136, guard_turns(fs, bytes, w, o, 125, 11),
        path.v.len() == 126 && mode_zero_parse_prefix(fs, bytes, w, path),
        forall |i: int| 125 <= i < 136 ==> ({
            let a = #[trigger] w[i];
            let k = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
            &&& if i == 128 { k == Kind::Op(13) } else { !buffer_kind(k) }
            &&& i == 130 ==> k == Kind::Call(neg)
            &&& i == 134 ==> k == Kind::Finish
        }),
    ensures out.follows(path), out.v.len() == 137 && out.seg.len() == 137,
        mode_zero_parse_prefix(fs, bytes, w, out),
        ({
            let v = out.v;
            &&& forall |i: int| 125 <= i < 136 ==> ({
                let k = (#[trigger] v[i]).active.kind(fs);
                if i == 128 { k == Kind::Op(13) } else { !buffer_kind(k) }
            })
            &&& v[130].active.kind(fs) is Call && v[134].active.kind(fs) == Kind::Finish
        }),
{
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, path, 11);
    let v = out.v;
    reveal(projected_launch);
    assert forall |i: int| 125 <= i < 136 implies ({
        let k = (#[trigger] v[i]).active.kind(fs);
        if i == 128 { k == Kind::Op(13) } else { !buffer_kind(k) }
    }) by {
        let a = w[i];
        assert(v[i] == a.launch_point(v[i].heaps));
        assert(v[i].active.kind(fs) == fs[a.id as int].code@[a.vm.frame.pc as int].kind);
    }
    assert(v[130].active.kind(fs) == Kind::Call(neg) && v[134].active.kind(fs) == Kind::Finish);
    out
}

proof fn ordinary_parse_guard_edge(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, i: int)
    requires vm_prefix(fs, bytes, v), 0 <= i && i+1 < v.len(),
    ensures v[i].vm_step(fs, bytes, v[i+1]),
{
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_guard_returns(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>)
    requires v.len() == 137, vm_prefix(fs, bytes, v),
        v[130].active.kind(fs) is Call && v[134].active.kind(fs) == Kind::Finish,
        forall |i: int| 131 <= i <= 134 ==> (#[trigger] v[i]).callers.len() == v[131].callers.len(),
        v[135].callers.len() < v[131].callers.len(),
    ensures v[130].call(fs, v[131]) && v[134].resume(fs, v[135]),
        RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4),
{
    ordinary_parse_guard_edge(fs, bytes, v, 130);
    ordinary_parse_guard_edge(fs, bytes, v, 134);
    reveal(RowTrace::ordinary_shallower);
    let depths = RowTrace::ordinary_shallower(v, 131);
    assert forall |j: int| 0 <= j < 4 implies !(#[trigger] depths[j]) by {
        assert(v[131+j].callers.len() == v[131].callers.len());
    }
    assert(depths[4]);
    depths.index_of_first_ensures(true);
    assert(depths.index_of_first(true) == Some(4));
}

// Keep the existing DrivePath and extend it with the paid guard turns.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_guard_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
) -> (out: DrivePath)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 137 && o.len() == 136 && ordinary_after_second_mode(fs, bytes, w, o, 5, 136),
        path.v.len() == 126 && mode_zero_parse_prefix(fs, bytes, w.take(126), path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        forall |i: int| 125 <= i <= 130 ==> ({
            let a = #[trigger] w[i];
            a.id == parse && a.vm.frame.pc == i-121 && a.callers == w[125].callers
        }),
        forall |i: int| 131 <= i <= 134 ==> ({
            let a = #[trigger] w[i];
            &&& fs[parse as int].code@[9].kind == Kind::Call(a.id)
            &&& a.vm.frame.pc == i-131
            &&& a.callers == w[130].callers.push(Waiting { id: parse, vm: w[130].vm, slots: w[130].slots })
        }),
        w[135].id == parse && w[135].vm.frame.pc == 10 && w[135].callers == w[125].callers,
        w[136].id == parse && w[136].vm.frame.pc == 13 && w[136].callers == w[125].callers,
    ensures ({
        let v = out.v;
        let heaps = path.v.last().heaps;
        &&& out.start == path.start && out.budget == path.budget
        &&& v.len() == 137 && out.seg.len() == 137
        &&& v.take(126) == path.v && out.seg.take(126) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, w, out) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& out.seg[136] == w[136].segment
        &&& v[136] == w[136].launch_point(heaps.push(heaps.last())) && v[136] == v.last()
        &&& v.last().heaps.last() == heaps.last()
        &&& v[130].call(fs, v[131]) && v[134].resume(fs, v[135])
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
    }),
{
    ordinary_parse_keep_prefix(fs, bytes, w, path);
    let neg = ordinary_parse_guard_sites(fs, bytes, parse, line, fields, row, w, o);
    let out = ordinary_parse_guard_projection(fs, bytes, w, o, path, neg);
    let v = out.v;
    reveal(projected_launch);
    assert(v[125] == path.v[125] && v[136] == v.last());
    ordinary_parse_guard_heap_history(fs, bytes, v, 136);
    assert forall |i: int| 131 <= i <= 134 implies (#[trigger] v[i]).callers.len() == v[131].callers.len() by {
        assert(v[i].callers.len() == w[i].callers.len());
        assert(w[i].callers.len() == w[130].callers.len() + 1);
        assert(w[131].callers.len() == w[130].callers.len() + 1);
    }
    assert(v[135].callers.len() == w[135].callers.len() && v[131].callers.len() == w[131].callers.len());
    ordinary_parse_guard_returns(fs, bytes, v);
    keep_first_return(path.v, v, 122, 124);
    reveal(RowTrace::ordinary_operations);
    assert(RowTrace::ordinary_prefix(fs, bytes, v));
    out
}

pub(crate) proof fn ordinary_parse_count_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let code = fs[parse as int].code@;
        &&& line < parse < fs.len() && 19 < code.len()
        &&& code[13].kind == Kind::Local(Local::Get(4)) && code[13].depth == 0
        &&& code[14].kind == Kind::Local(Local::Push(1)) && code[14].depth == 1
        &&& code[15].kind == Kind::Op(0) && code[15].depth == 2
        &&& code[16].kind == Kind::Local(Local::Set(4)) && code[16].depth == 1
        &&& code[17].kind == Kind::Local(Local::Get(0)) && code[17].depth == 0
        &&& code[18].kind == Kind::Local(Local::Get(3)) && code[18].depth == 1
        &&& code[19].kind == Kind::Call(line) && code[19].depth == 2
        &&& fs[line as int].args == 2 && fs[line as int].slots == 2
    }),
{
    ordinary_parse_guard_code(fs, parse, line, fields, row);
    field_progress::parse_calls(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(parse_write_dispatch);
    let code = fs[parse as int].code@;
    let slots = Seq::new(8, |i: int| 0u64);
    assert(dispatch(code, slots, 0, 0, false, line, fields, row));
    assert(counter(code, 13, 4, 1));
    crate::audit_rules::numeric_row(0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 13, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 14, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 15, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 16, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 17, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 18, false, 0, 1);
}

// Bind the original counter operations to the current parse activation.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_count_turns(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, heaps: Seq<ReplayHeap>,
    steps: Seq<(Seq<u64>, u64)>, segment: ReplaySegment, recorded: OrdinaryRecordedWrite,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == o.len() + 1 && o.len() >= 136,
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        ({
            let a = w.last();
            let n = a.slots[4].value;
            let f = a.vm.fuel;
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 13, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 0 && a.slots.len() == 8 && n < u64::MAX && f >= 9
            &&& a.heap.kind() == 0 && a.heap.valid() && a.segment.shaped()
            &&& heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            &&& expansion::transition(&a.segment, &segment,
                expansion::Expansion::Numeric(0, a.slots[4], expansion::lit(1)),
                Ok((recorded.0, Some(recorded.1))))
            &&& steps == seq![(seq![n], (f-1) as u64), (seq![n, 1u64], (f-2) as u64),
                (seq![(n+1) as u64], (f-6) as u64), (Seq::<u64>::empty(), (f-7) as u64),
                (seq![a.slots[0].value], (f-8) as u64),
                (seq![a.slots[0].value, a.slots[3].value], (f-9) as u64)]
        }),
    ensures ({
        let (turns, answers) = out;
        let a = w.last();
        let b = turns.last();
        let j = o.len() as int;
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(j) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& forall |i: int| j <= i <= j+6 ==> ({
            let x = #[trigger] turns[i];
            x.id == parse && x.vm.frame.pc == 13+i-j
        })
        &&& b == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 19, ..a.vm.frame },
            stack: seq![a.slots[0], a.slots[3]], fuel: steps[5].1 as usize,
        }, slots: a.slots.update(4, recorded.1.0), segment, ..a })
        &&& b.slots[4].value as int == a.slots[4].value as int + 1 && b.segment.shaped()
    }),
{
    ordinary_parse_count_code(fs, parse, line, fields, row);
    let a = w.last();
    let n = a.slots[4].value;
    let (read, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 4, steps[0].1 as usize);
    let one = ordinary_parse_push(fs, bytes, read, heaps, 1, steps[1].1 as usize);
    assert(one.vm.stack =~= seq![a.slots[4], expansion::lit(1)]);
    assert((n as int + 1) % 0x10000000000000000 == n as int + 1);
    assert(crate::audit_rules::word_result(0, n, 1, steps[2].0[0]));
    let add = ordinary_parse_recorded_numeric(fs, bytes, one, heaps, 0, steps[2], segment, recorded);
    let (count, _) = ordinary_parse_init_store(fs, bytes, add, heaps, 4, steps[3].1 as usize);
    let (input, _) = ordinary_launch_tail_get(fs, bytes, count, heaps, 0, steps[4].1 as usize);
    let (start, _) = ordinary_launch_tail_get(fs, bytes, input, heaps, 3, steps[5].1 as usize);
    assert(values(add.vm.stack) =~= steps[2].0);
    assert(start.vm.stack =~= seq![a.slots[0], a.slots[3]]);
    let visit = seq![a, read, one, add, count, input, start];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    let j = o.len() as int;
    assert forall |i: int| j <= i <= j+6 implies ({
        let x = #[trigger] turns[i];
        x.id == parse && x.vm.frame.pc == 13+i-j
    }) by {
        assert(turns.subrange(j, j+7)[i-j] == visit[i-j] && turns[i] == visit[i-j]);
    }
    assert(turns.last() == start) by {
        assert(turns.subrange(j, j+7)[6] == start);
    }
    (turns, answers)
}

proof fn ordinary_parse_count_history(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, start: int, end: int,
)
    requires 0 <= start <= end < v.len(), vm_prefix(fs, bytes, v), v[start].heaps.len() > 0,
        forall |i: int| start <= i < end ==> !buffer_kind((#[trigger] v[i]).active.kind(fs)),
    ensures v[end].heaps == v[start].heaps,
    decreases end - start,
{
    if end > start {
        let i = end - 1;
        ordinary_parse_count_history(fs, bytes, v, start, i);
        ordinary_parse_guard_edge(fs, bytes, v, i);
        ordinary_parse_guard_heap_step(fs, bytes, v[i], v[end]);
    }
}

proof fn ordinary_parse_turn_at(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, i: int, last: int,
)
    requires 5 <= i < last, ordinary_after_second_mode(fs, bytes, w, o, 5, last),
    ensures turned(fs, bytes, w, o, i) && o[i] == moved(),
{}

#[verifier::spinoff_prover]
proof fn ordinary_parse_count_sites(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, j: int,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        136 <= j && w.len() == j+7 && o.len() == j+6,
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        forall |i: int| j <= i < w.len() ==> ({
            let q = #[trigger] w[i];
            &&& q.id == parse && q.vm.frame.pc == 13+i-j
        }),
    ensures guard_turns(fs, bytes, w, o, j, 6),
{
    ordinary_parse_count_code(fs, parse, line, fields, row);
    let last = w.len()-1;
    assert(guard_turns(fs, bytes, w, o, j, 6)) by {
        assert forall |i: int| j <= i < last implies ({
            let a = #[trigger] w[i];
            &&& turned(fs, bytes, w, o, i) && o[i] == moved()
            &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, a)
            &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
        }) by {
            ordinary_parse_turn_at(fs, bytes, w, o, i, last);
            assert(w[i].id == parse && w[i].vm.frame.pc == 13+i-j);
            let k = fs[parse as int].code@[w[i].vm.frame.pc as int].kind;
            assert(matches!(k, Kind::Local(_) | Kind::Op(0)));
        }
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_count_keeps_heap(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, v: Seq<RowPoint>, j: int,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        136 <= j && v.len() == w.len() == j+7, vm_prefix(fs, bytes, v),
        v[j].heaps.len() > 0,
        forall |i: int| j <= i < w.len() ==> ({
            let q = #[trigger] w[i];
            &&& q.id == parse && q.vm.frame.pc == 13+i-j
            &&& v[i] == q.launch_point(v[i].heaps)
        }),
    ensures v.last().heaps == v[j].heaps,
{
    ordinary_parse_count_code(fs, parse, line, fields, row);
    let last = v.len()-1;
    reveal(projected_launch);
    assert forall |i: int| j <= i < last implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        let a = w[i];
        assert(v[i] == a.launch_point(v[i].heaps) && a.vm.frame.pc == 13+i-j);
        let k = fs[parse as int].code@[a.vm.frame.pc as int].kind;
        assert(matches!(k, Kind::Local(_) | Kind::Op(0)));
    }
    ordinary_parse_count_history(fs, bytes, v, j, last);
    assert(v[last] == v.last());
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_count_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
) -> (out: DrivePath)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        137 <= path.v.len() && w.len() == path.v.len()+6 && o.len()+1 == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w.take(path.v.len() as int), path),
        forall |i: int| path.v.len()-1 <= i < w.len() ==> ({
            let q = #[trigger] w[i];
            &&& q.id == parse && q.vm.frame.pc == 14+i-path.v.len()
        }),
    ensures ({
        let v = out.v;
        &&& out.start == path.start && out.budget == path.budget
        &&& v.len() == w.len() && out.seg.len() == v.len()
        &&& v.take(path.v.len() as int) == path.v && out.seg.take(path.seg.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, w, out) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& v.last() == w.last().launch_point(path.v.last().heaps) && v.last().heaps == path.v.last().heaps
        &&& v.last().active.kind(fs) == Kind::Call(line) && out.seg.last() == w.last().segment
        &&& (RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2)
            && RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4)) ==> {
            &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
            &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
        }
    }),
{
    ordinary_parse_count_code(fs, parse, line, fields, row);
    ordinary_parse_keep_prefix(fs, bytes, w, path);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let j = path.v.len()-1;
    let last = w.len()-1;
    ordinary_parse_count_sites(fs, bytes, parse, line, fields, row, w, o, j);
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, path, 6);
    let v = out.v;
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    assert(v[j] == path.v.last() && v[last] == v.last());
    ordinary_parse_count_keeps_heap(fs, bytes, parse, line, fields, row, w, v, j);
    assert forall |i: int| j <= i < w.len() implies ({
        let q = #[trigger] w[i];
        &&& q.id == parse && q.vm.frame.pc == 13+i-j
        &&& v[i] == q.launch_point(v[i].heaps)
    }) by {
        assert(v[i] == w[i].launch_point(v[i].heaps));
    }
    if RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2)
        && RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4) {
        keep_first_return(path.v, v, 122, 124);
        keep_first_return(path.v, v, 131, 135);
    }
    reveal(RowTrace::ordinary_operations);
    assert(RowTrace::ordinary_prefix(fs, bytes, v));
    out
}

// The original callee receives the two paid argument pops.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_line_enter(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    entered: (Seq<u64>, u64), slots: Seq<u64>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 143 && o.len() == 142 && ordinary_after_second_mode(fs, bytes, w, o, 5, 142),
        path.v.len() == 143 && mode_zero_parse_prefix(fs, bytes, w, path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4),
        ({
            let a = w[142];
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& values(a.vm.stack) == seq![1u64, 0] && a.vm.stack.len() == 2
            &&& a.vm.fuel == 499999768 && entered.0.len() == 0 && entered.1 == 499999766
            &&& slots == values(a.vm.stack)
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w[142];
        let b = turns[143];
        let v = extended.v;
        &&& turns.len() == 144 && answers.len() == 143 && turns.take(143) == w && answers.take(142) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 143)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == 144 && extended.seg.len() == 144
        &&& v.take(143) == path.v && extended.seg.take(143) == path.seg
        &&& b.id == line && b.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
        &&& values(b.vm.stack) == entered.0 && b.vm.fuel == entered.1
        &&& b.slots == a.vm.stack && b.callers == a.callers.push(Waiting { id: parse, vm: a.vm, slots: a.slots })
        &&& b.heap == a.heap && b.segment == a.segment && b.files == a.files
        &&& v[142].call(fs, v[143]) && v[143].heaps == v[142].heaps
        &&& v[143] == b.launch_point(v[143].heaps) && extended.seg[143] == b.segment
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
    }),
{
    reveal(mode_zero_parse_prefix);
    let (turns, answers, extended) = ordinary_parse_line_enter_at(
        fs, bytes, parse, line, fields, row, w, o, path, entered, slots);
    keep_first_return(path.v, extended.v, 122, 124);
    keep_first_return(path.v, extended.v, 131, 135);
    (turns, answers, extended)
}

pub(crate) closed spec fn ordinary_line_waiting_caller(line: ModeMachine, caller: ModeMachine) -> bool {
    line.callers == caller.callers.push(Waiting { id: caller.id, vm: caller.vm, slots: caller.slots })
}

pub(crate) proof fn ordinary_line_keep_waiting(
    before: ModeMachine, after: ModeMachine, caller: ModeMachine,
)
    requires ordinary_line_waiting_caller(before, caller), after.callers == before.callers,
    ensures ordinary_line_waiting_caller(after, caller),
{
    reveal(ordinary_line_waiting_caller);
}

// Consume an ordinary call's actual two pops at any position in the parse.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_line_enter_at(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, entered: (Seq<u64>, u64), slots: Seq<u64>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.vm.stack.len() == 2 && a.segment.shaped() && a.heap.kind() == 0
            &&& entered.0.len() == 0 && entered.1 + 2 == a.vm.fuel
            &&& slots == values(a.vm.stack)
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        &&& turns.len() == w.len()+1 && answers.len() == o.len()+1
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& b.id == line && b.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
        &&& values(b.vm.stack) == entered.0 && b.vm.fuel == entered.1
        &&& b.slots == a.vm.stack && b.callers == a.callers.push(Waiting { id: parse, vm: a.vm, slots: a.slots })
        &&& ordinary_line_waiting_caller(b, a)
        &&& b.heap == a.heap && b.segment == a.segment && b.files == a.files
        &&& v[j].call(fs, v[j+1]) && v[j+1].heaps == v[j].heaps
        &&& v[j+1] == b.launch_point(v[j+1].heaps) && extended.seg[j+1] == b.segment
    }),
{
    reveal(ordinary_line_waiting_caller);
    ordinary_parse_count_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let j = w.len()-1;
    let heaps = path.v.last().heaps;
    let f = fs[line as int];
    assert(slots =~= crate::procedure_render::entry_slots(f, values(a.vm.stack), 2));
    let (b, rowpoint) = ordinary_launch_tail_call(fs, bytes, a, heaps, line, entered.1 as usize, slots);
    let (turns, answers) = ordinary_launch_tail_extend(fs, bytes, w, o, b);
    assert(turns.take(w.len() as int) =~= w && answers.take(o.len() as int) =~= o);
    assert(values(b.vm.stack) =~= entered.0 && b.slots =~= a.vm.stack);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_parse_turn_at(fs, bytes, turns, answers, j, j+1);
    reveal(projected_launch);
    let (v, seg) = mode_zero_parse_project_edge(fs, bytes, turns, answers, path.v, path.seg);
    let extended = DrivePath { v, seg, ..path };
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_heap_step(fs, bytes, v[j], v[j+1]);
    assert(v[j] == a.launch_point(heaps) && v[j+1] == rowpoint);
    assert(mode_zero_parse_prefix(fs, bytes, turns, extended));
    (turns, answers, extended)
}

// The bytes of the program are still the checked program's bytes.
// This extracts only the code for the first line-feed branch.
pub(crate) proof fn ordinary_line_lf_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let c = fs[line as int].code@;
        &&& line < parse < fs.len() && 19 < fs[parse as int].code@.len()
        &&& fs[parse as int].code@[19].kind == Kind::Call(line)
        &&& fs[line as int].args == 2 && fs[line as int].slots == 2
        &&& c.len() == 23 && c[0].kind == Kind::Loop && c[0].depth == 0
        &&& c[1].kind == Kind::Local(Local::Get(1)) && c[1].depth == 0
        &&& c[2].kind == Kind::Local(Local::Get(0)) && c[2].depth == 1
        &&& c[3].kind == Kind::Op(13) && c[3].depth == 2
        &&& c[4].kind == Kind::Op(10) && c[4].depth == 2
        &&& c[5].kind == Kind::If(8) && c[5].depth == 1
        &&& c[6].kind == Kind::Break(21) && c[6].depth == 0
        &&& c[8].kind == Kind::Local(Local::Get(0)) && c[8].depth == 0
        &&& c[9].kind == Kind::Local(Local::Get(1)) && c[9].depth == 1
        &&& c[10].kind == Kind::Op(14) && c[10].depth == 2
        &&& c[11].kind == Kind::Local(Local::Push(10)) && c[11].depth == 1
        &&& c[12].kind == Kind::Op(10) && c[12].depth == 2
        &&& c[13].kind == Kind::If(16) && c[13].depth == 1
        &&& c[14].kind == Kind::Break(21) && c[14].depth == 0
        &&& c[16].kind == Kind::Local(Local::Get(1)) && c[16].depth == 0
        &&& c[17].kind == Kind::Local(Local::Push(1)) && c[17].depth == 1
        &&& c[18].kind == Kind::Op(0) && c[18].depth == 2
        &&& c[19].kind == Kind::Local(Local::Set(1)) && c[19].depth == 1
        &&& c[20].kind == Kind::End(Some(0)) && c[20].depth == 0
        &&& c[21].kind == Kind::Local(Local::Get(1)) && c[21].depth == 0
        &&& c[22].kind == Kind::Finish && c[22].depth == 1
    }),
{
    ordinary_parse_count_code(fs, parse, line, fields, row);
    field_progress::parse_calls(fs, parse, line, fields, row);
    crate::audit_rules::numeric_row(10);
    crate::audit_rules::numeric_row(0);
    crate::audit_rules::buffer_rows();
    let id = line as int;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, id));
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 0, false, 0, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 1, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 2, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 3, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 4, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 5, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 5, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 8, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 9, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 10, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 11, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 12, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 13, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 13, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 14, false, 0, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 16, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 17, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 18, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 19, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 21, false, 0, 1);
}

// The ordered PCs of the decoded first-LF branch after its paid Call.
spec fn ordinary_lf_pc(i: int) -> usize {
    if i <= 148 { (i - 143) as usize }
    else if i <= 155 { (i - 141) as usize }
    else { (i - 135) as usize }
}

// Project one measured loop head. The comparison may have opened another
// segment. Neither operand is re-created from its numeric value.
#[verifier::spinoff_prover]
proof fn ordinary_line_head_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize,
    steps: Seq<(Seq<u64>, u64)>, middle: ReplaySegment, after: ReplaySegment,
    equal: (Option<crate::scalar_closure::Seal>, expansion::Written),
    branch: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == line && a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.slots.len() == 2 && a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap) && heaps.last().used() <= quota(),
        ({
            let source = a.slots[0].value;
            let cursor = a.slots[1];
            let length = a.heap.words()[source as int]@.len() as u64;
            let e = expansion::Expansion::Numeric(10, cursor, arg(length));
            &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
            &&& a.heap.words()[source as int]@.len() <= 524288
            &&& steps.len() == 6 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            &&& steps[2].1 + 3 == a.vm.fuel && steps[3].1 + 6 == a.vm.fuel
            &&& steps[4].1 + 10 == a.vm.fuel && steps[5].1 + 11 == a.vm.fuel
            &&& steps[2].0 == seq![cursor.value, source]
            &&& steps[4].0 == seq![if cursor.value == length { 1u64 } else { 0u64 }]
            &&& expansion::transition(&a.segment, &middle, e, Ok((equal.0, Some(equal.1))))
            &&& after.shaped()
            &&& expansion::transition(&middle, &after, expansion::Expansion::Condition(equal.1.0),
                Ok((branch.0, Some(branch.1))))
        }),
    ensures visit.len() == 7 && visit[0] == a,
        forall |i: int| 0 <= i < 6 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()),
        forall |i: int| 0 <= i < 7 ==> ({
            let b = #[trigger] visit[i];
            &&& b == (ModeMachine { vm: b.vm, segment: b.segment, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame {
                pc: if i < 6 { i as usize } else if equal.1.0.value != 0 { 6 } else { 8 },
                ..a.vm.frame })
            &&& b.segment == if i < 5 { a.segment } else if i == 5 { middle } else { after }
            &&& b.vm.fuel == if i == 0 { a.vm.fuel as u64 } else { steps[i-1].1 }
        }),
        visit[4].vm.stack == seq![a.slots[1], arg(a.heap.words()[a.slots[0].value as int]@.len() as u64)],
        visit[5].vm.stack == seq![equal.1.0], visit[6].vm.stack.len() == 0,
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    let t = ordinary_parse_guard_loop(fs, bytes, a, heaps, steps[0].1 as usize);
    let (x, _) = ordinary_launch_tail_get(fs, bytes, t, heaps, 1, steps[1].1 as usize);
    let (y, _) = ordinary_launch_tail_get(fs, bytes, x, heaps, 0, steps[2].1 as usize);
    let length = a.heap.words()[a.slots[0].value as int]@.len() as u64;
    crate::buffer_rules::byte_units();
    let n = ordinary_parse_read_word(fs, bytes, y, heaps, 13, length, steps[3].1 as usize);
    assert(n.vm.stack =~= seq![a.slots[1], arg(length)]);
    let e = ordinary_parse_recorded_numeric(fs, bytes, n, heaps, 10, steps[4], middle, equal);
    let b = ordinary_parse_recorded_if(fs, bytes, e, heaps, 8, steps[5].1 as usize, after, branch);
    let visit = seq![a, t, x, y, n, e, b];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == t && visit[2] == x && visit[3] == y);
        assert(visit[4] == n && visit[5] == e && visit[6] == b);
    }
    assert forall |i: int| 0 <= i < 7 implies ({
        let q = #[trigger] visit[i];
        &&& q == (ModeMachine { vm: q.vm, segment: q.segment, ..a })
        &&& q.vm.frame == (crate::control::ReplayFrame {
            pc: if i < 6 { i as usize } else if equal.1.0.value != 0 { 6 } else { 8 },
            ..a.vm.frame })
        &&& q.segment == if i < 5 { a.segment } else if i == 5 { middle } else { after }
        &&& q.vm.fuel == if i == 0 { a.vm.fuel as u64 } else { steps[i-1].1 }
    }) by {
        assert(visit[0] == a && visit[1] == t && visit[2] == x && visit[3] == y);
        assert(visit[4] == n && visit[5] == e && visit[6] == b);
    }
    visit
}

// The first comparison uses the measured input length. The first
// condition consumes its actual tagged result.
#[verifier::spinoff_prover]
proof fn ordinary_lf_before_read(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heap: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize,
    steps: Seq<(Seq<u64>, u64)>, segments: Seq<ReplaySegment>, receipt: Seq<expansion::Written>,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == line && a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.vm.fuel == 499999766 && a.slots.len() == 2
            && a.slots[0].value == 1 && a.slots[1] == expansion::lit(0),
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 44 && a.segment.shaped(),
        heap.len() > 0 && heap.last().valid() && heap.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heap.last(), &a.heap) && heap.last().used() <= quota(),
        ({
            let length = a.heap.words()[1]@.len() as u64;
            &&& 0 < a.heap.words()[1]@.len() <= 524288
            &&& steps.len() == 14 && segments.len() == 4 && receipt.len() == 4
            &&& steps[1].1 == 499999765 && steps[2].1 == 499999764 && steps[3].1 == 499999763
            &&& steps[3].0 == seq![0u64, 1u64]
            &&& steps[4].1 == 499999760 && steps[5] == (seq![0u64], 499999756u64)
            &&& steps[6].1 == 499999755 && steps[7].1 == 499999754 && steps[8].1 == 499999753
            &&& a.segment.nodes().len() + 16 <= crate::audit_rules::K5_ROWS
            &&& expansion::emitted(&a.segment, &segments[0],
                expansion::Expansion::Numeric(10, expansion::lit(0), expansion::lit(length)), receipt[0])
            &&& expansion::emitted(&segments[0], &segments[1], expansion::Expansion::Condition(receipt[0].0), receipt[1])
        }),
    ensures visit.len() == 9 && visit[0] == a,
        forall |i: int| 0 <= i < 8 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()),
        forall |i: int| 0 <= i < 9 ==> ({
            let b = #[trigger] visit[i];
            &&& b == (ModeMachine { vm: b.vm, segment: b.segment, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: ordinary_lf_pc(i+143), ..a.vm.frame })
            &&& b.segment == if i < 5 { a.segment } else if i == 5 { segments[0] } else { segments[1] }
            &&& b.vm.fuel == if i == 0 { a.vm.fuel as u64 } else { steps[i].1 }
        }),
        visit[8] == (ModeMachine { vm: visit[8].vm, segment: segments[1], ..a }),
        visit[8].vm.frame == (crate::control::ReplayFrame { pc: 10, ..a.vm.frame }),
        visit[8].vm.fuel == 499999753 && visit[8].vm.stack == a.slots,
        visit[8].segment.shaped() && visit[8].segment.nodes().len() == a.segment.nodes().len() + 8,
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    let length = a.heap.words()[1]@.len() as u64;
    let e = expansion::Expansion::Numeric(10, a.slots[1], arg(length));
    let condition = expansion::Expansion::Condition(receipt[0].0);
    assert(expansion::ready(&a.segment, &a.segment, 5, Ok(None)));
    assert(expansion::transition(&a.segment, &segments[0], e, Ok((None, Some(receipt[0])))));
    assert(expansion::ready(&segments[0], &segments[0], 3, Ok(None)));
    assert(expansion::transition(&segments[0], &segments[1], condition, Ok((None, Some(receipt[1])))));
    let head = ordinary_line_head_turns(fs, bytes, a, heap, parse, line, fields, row,
        steps.subrange(1, 7), segments[0], segments[1], (None, receipt[0]), (None, receipt[1]));
    assert(receipt[0].0.value == 0);
    let b = head[6];
    let (p, _) = ordinary_launch_tail_get(fs, bytes, b, heap, 0, steps[7].1 as usize);
    let (q, _) = ordinary_launch_tail_get(fs, bytes, p, heap, 1, steps[8].1 as usize);
    assert(q.vm.stack =~= a.slots);
    let visit = head.push(p).push(q);
    assert forall |i: int| 0 <= i < 8 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i < 6 {
            assert(visit[i] == head[i] && visit[i+1] == head[i+1]);
            assert(mode_turn(fs, bytes, head[i], head[i+1], moved()));
        } else {
            assert(visit[6] == b && visit[7] == p && visit[8] == q);
        }
    }
    assert forall |i: int| 0 <= i < 9 implies ({
        let c = #[trigger] visit[i];
        &&& c == (ModeMachine { vm: c.vm, segment: c.segment, ..a })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: ordinary_lf_pc(i+143), ..a.vm.frame })
        &&& c.segment == if i < 5 { a.segment } else if i == 5 { segments[0] } else { segments[1] }
        &&& c.vm.fuel == if i == 0 { a.vm.fuel as u64 } else { steps[i].1 }
    }) by {
        if i < 7 {
            assert(visit[i] == head[i]);
            assert(i == 0 || steps.subrange(1, 7)[i-1] == steps[i]);
        } else {
            assert(visit[7] == p && visit[8] == q);
        }
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_line_break(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, target: usize,
) -> (b: ModeMachine)
    requires valid_program(fs, PRIMITIVES@), a.id < fs.len(),
        a.vm.frame.pc < target < fs[a.id as int].code@.len() <= usize::MAX,
        fs[a.id as int].code@[a.vm.frame.pc as int].kind == Kind::Break(target),
        fs[a.id as int].code@[a.vm.frame.pc as int].depth == 0,
        a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures b == (ModeMachine { vm: b.vm, ..a }),
        b.vm == (ReplayState { frame: crate::control::ReplayFrame { pc: target, ..a.vm.frame }, ..a.vm }),
        mode_turn(fs, bytes, a, b, moved()),
{
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: target, ..a.vm.frame }, ..a.vm };
    let b = ModeMachine { vm, ..a };
    let len = fs[a.id as int].code@.len() as usize;
    let r: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    assert(crate::procedure::recorded_dispatch(a.vm.stack, a.vm.frame, len, a.vm.fuel, Kind::Break(target),
        vm.stack, vm.frame, vm.fuel, &a.segment, &b.segment, r));
    ordinary_parse_guard_control(fs, bytes, a, b, heaps, r);
    b
}

#[verifier::spinoff_prover]
proof fn ordinary_lf_after_read(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, caller: ModeMachine,
    parse: usize, line: usize, fields: usize, row: usize,
    steps: Seq<(Seq<u64>, u64)>, segments: Seq<ReplaySegment>, receipt: Seq<expansion::Written>,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == line && a.vm.frame.pc == 10 && a.vm.frame.base == 0,
        a.vm.fuel == 499999753 && a.slots.len() == 2
            && a.slots[0].value == 1 && a.slots[1] == expansion::lit(0)
            && a.vm.stack == a.slots,
        caller.id == parse && caller.vm.frame.pc == 19 && caller.vm.frame.base == 0,
        a.callers == caller.callers.push(Waiting { id: parse, vm: caller.vm, slots: caller.slots }),
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 44 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap) && heaps.last().used() <= quota(),
        0 < a.heap.words()[1]@.len() <= 524288 && a.heap.words()[1]@[0] == 10,
        steps.len() == 14 && segments.len() == 4 && receipt.len() == 4,
        steps[9].1 == 499999749 && steps[10].1 == 499999748
            && steps[11] == (seq![1u64], 499999744u64)
            && steps[12].1 == 499999743 && steps[13].1 == 499999742,
        a.segment == segments[1] && a.segment.nodes().len() + 8 <= crate::audit_rules::K5_ROWS,
        expansion::emitted(&a.segment, &segments[2],
            expansion::Expansion::Numeric(10, expansion::lit(10), expansion::lit(10)), receipt[2]),
        expansion::emitted(&segments[2], &segments[3], expansion::Expansion::Condition(receipt[2].0), receipt[3]),
    ensures visit.len() == 8 && visit[0] == a,
        forall |i: int| 0 <= i < 7 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()),
        forall |i: int| 0 <= i < 7 ==> ({
            let b = #[trigger] visit[i];
            &&& b == (ModeMachine { vm: b.vm, segment: b.segment, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: ordinary_lf_pc(i+151), ..a.vm.frame })
            &&& b.segment == if i < 3 { a.segment } else if i == 3 { segments[2] } else { segments[3] }
        }),
        ({
            let b = visit[7];
            &&& b == (ModeMachine { id: parse, slots: caller.slots, callers: caller.callers, vm: b.vm,
                segment: segments[3], ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..caller.vm.frame })
            &&& b.vm.stack == seq![expansion::lit(0)] && b.vm.fuel == 499999742 && b.segment.shaped()
        }),
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    let c = ordinary_parse_read_word(fs, bytes, a, heaps, 14, 10, steps[9].1 as usize);
    let p = ordinary_parse_push(fs, bytes, c, heaps, 10, steps[10].1 as usize);
    assert(p.vm.stack =~= seq![expansion::lit(10), expansion::lit(10)]);
    let e = ordinary_parse_guard_numeric(fs, bytes, p, heaps, 10, steps[11], segments[2], receipt[2]);
    assert(e.vm.stack.last().value == 1);
    let b = ordinary_parse_guard_if(fs, bytes, e, heaps, 16, steps[12].1 as usize, segments[3], receipt[3]);
    let t = ordinary_line_break(fs, bytes, b, heaps, 21);
    let (r, _) = ordinary_launch_tail_get(fs, bytes, t, heaps, 1, steps[13].1 as usize);
    let (ret, _) = ordinary_parse_resume(fs, bytes, r, heaps, caller);
    assert(ret.vm.stack =~= seq![expansion::lit(0)]);
    let visit = seq![a, c, p, e, b, t, r, ret];
    assert forall |i: int| 0 <= i < 7 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == c && visit[2] == p && visit[3] == e && visit[4] == b);
        assert(visit[5] == t && visit[6] == r && visit[7] == ret);
    }
    assert forall |i: int| 0 <= i < 7 implies ({
        let q = #[trigger] visit[i];
        &&& q == (ModeMachine { vm: q.vm, segment: q.segment, ..a })
        &&& q.vm.frame == (crate::control::ReplayFrame { pc: ordinary_lf_pc(i+151), ..a.vm.frame })
        &&& q.segment == if i < 3 { a.segment } else if i == 3 { segments[2] } else { segments[3] }
    }) by {
        assert(visit[0] == a && visit[1] == c && visit[2] == p && visit[3] == e && visit[4] == b);
        assert(visit[5] == t && visit[6] == r);
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_append_visit(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, visit: Seq<ModeMachine>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires w.len() == o.len() + 1 && o.len() >= 114,
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        visit.len() > 0 && visit[0] == w.last(),
        forall |i: int| 0 <= i < visit.len()-1 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()),
    ensures ({
        let (turns, answers) = out;
        &&& turns.len() == o.len() + visit.len() && answers.len() + 1 == turns.len()
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& turns.subrange(o.len() as int, turns.len() as int) == visit
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
    }),
{
    let turns = w + visit.skip(1);
    let answers = o + Seq::new((visit.len()-1) as nat, |i: int| moved());
    let start = o.len() as int;
    assert(w.last() == w[start]);
    assert(turns.subrange(start, turns.len() as int) =~= visit);
    assert(turns.take(w.len() as int) =~= w && answers.take(start) =~= o);
    assert forall |i: int| 5 <= i < answers.len() implies #[trigger] turned(fs, bytes, turns, answers, i)
        && answers[i] == moved() by {
        if i < start {
            ordinary_parse_turn_at(fs, bytes, w, o, i, start);
            assert(turns[i] == w[i] && turns[i+1] == w[i+1]);
        } else {
            assert(turns[i] == visit[i-start] && turns[i+1] == visit[i-start+1]);
            assert(mode_turn(fs, bytes, visit[i-start], visit[i-start+1], moved()));
        }
    }
    (turns, answers)
}

#[verifier::spinoff_prover]
proof fn ordinary_lf_project_sites(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 159 && o.len() == 158 && ordinary_after_second_mode(fs, bytes, w, o, 5, 158),
        w[142].id == parse && w[142].vm.frame.pc == 19,
        forall |i: int| 143 <= i <= 157 ==> ({
            let q = #[trigger] w[i];
            &&& q.id == line && q.vm.frame.pc == ordinary_lf_pc(i) && q.callers == w[143].callers
        }),
        w[143].callers == w[142].callers.push(Waiting { id: parse, vm: w[142].vm, slots: w[142].slots }),
    ensures guard_turns(fs, bytes, w, o, 143, 15),
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    assert forall |i: int| 143 <= i < 158 implies ({
        let a = #[trigger] w[i];
        &&& turned(fs, bytes, w, o, i) && o[i] == moved()
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, a)
        &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
    }) by {
        ordinary_parse_turn_at(fs, bytes, w, o, i, 158);
        let a = w[i];
        assert(a.id == line && a.vm.frame.pc == ordinary_lf_pc(i));
        if i == 157 {
            assert(a.callers.last() == (Waiting { id: parse, vm: w[142].vm, slots: w[142].slots }));
        }
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_lf_first_return(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
)
    requires v.len() == 159 && vm_prefix(fs, bytes, v), v[157].active.kind(fs) == Kind::Finish,
        forall |i: int| 143 <= i <= 157 ==> (#[trigger] v[i]).callers == v[143].callers,
        v[158].callers.len() < v[143].callers.len(),
    ensures v[157].resume(fs, v[158]),
        RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15),
{
    ordinary_parse_guard_edge(fs, bytes, v, 157);
    reveal(RowTrace::ordinary_shallower);
    let depths = RowTrace::ordinary_shallower(v, 143);
    assert forall |j: int| 0 <= j < 15 implies !(#[trigger] depths[j]) by {
        assert(v[143+j].callers.len() == v[143].callers.len());
    }
    assert(depths[15]);
    depths.index_of_first_ensures(true);
    assert(depths.index_of_first(true) == Some(15));
}

#[verifier::spinoff_prover]
proof fn ordinary_lf_project(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
) -> (out: DrivePath)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 159 && o.len() == 158 && ordinary_after_second_mode(fs, bytes, w, o, 5, 158),
        path.v.len() == 144 && mode_zero_parse_prefix(fs, bytes, w.take(144), path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4),
        w[142].id == parse && w[142].vm.frame.pc == 19,
        forall |i: int| 143 <= i <= 157 ==> ({
            let q = #[trigger] w[i];
            &&& q.id == line && q.vm.frame.pc == ordinary_lf_pc(i) && q.callers == w[143].callers
        }),
        w[143].callers == w[142].callers.push(Waiting { id: parse, vm: w[142].vm, slots: w[142].slots }),
        w[158].callers == w[142].callers,
    ensures ({
        let v = out.v;
        &&& out.start == path.start && out.budget == path.budget
        &&& v.len() == 159 && out.seg.len() == 159
        &&& v.take(144) == path.v && out.seg.take(144) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, w, out) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& v[158] == w[158].launch_point(v[158].heaps) && out.seg[158] == w[158].segment
        &&& v[157].resume(fs, v[158])
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
        &&& RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15)
    }),
{
    ordinary_parse_keep_prefix(fs, bytes, w, path);
    ordinary_lf_project_sites(fs, bytes, parse, line, fields, row, w, o);
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, path, 15);
    let v = out.v;
    reveal(projected_launch);
    assert forall |i: int| 143 <= i <= 157 implies (#[trigger] v[i]).callers == v[143].callers by {
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(v[143] == w[143].launch_point(v[143].heaps));
    }
    assert(v[158].callers.len() < v[143].callers.len());
    ordinary_line_lf_code(fs, parse, line, fields, row);
    assert(v[157].active.kind(fs) == Kind::Finish);
    ordinary_lf_first_return(fs, bytes, v);
    keep_first_return(path.v, v, 122, 124);
    keep_first_return(path.v, v, 131, 135);
    reveal(RowTrace::ordinary_operations);
    assert(RowTrace::ordinary_prefix(fs, bytes, v));
    out
}

#[verifier::spinoff_prover]
proof fn ordinary_line_project_visit(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    visit: Seq<ModeMachine>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires 121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path), visit.len() > 0 && visit[0] == w.last(),
        forall |i: int| 0 <= i < visit.len()-1 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()),
        forall |i: int| 0 <= i < visit.len()-1 ==> (#[trigger] visit[i]).callers == visit[0].callers,
        forall |i: int| 0 <= i < visit.len()-1 ==> ({
            let a = #[trigger] visit[i];
            &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, a)
            &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        &&& turns.len() == j+visit.len() && answers.len()+1 == turns.len()
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& turns.subrange(j, turns.len() as int) == visit
        &&& forall |i: int| j <= i < turns.len()-1 ==> (#[trigger] turns[i]).callers == w.last().callers
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.follows(path) && extended.v.len() == turns.len() && extended.seg.len() == turns.len()
    }),
{
    let j = w.len()-1;
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_line_visit_sites(fs, bytes, turns, answers, visit, j);
    let extended = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, (visit.len()-1) as nat);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j);
    assert forall |i: int| j <= i < turns.len()-1 implies (#[trigger] turns[i]).callers == w.last().callers by {
        assert(turns[i] == visit[i-j]);
    }
    (turns, answers, extended)
}

// Translate the local receipt indexes to their positions in the whole path.
#[verifier::spinoff_prover]
proof fn ordinary_line_visit_sites(
    fs: Seq<Function>, bytes: Seq<u8>, turns: Seq<ModeMachine>, answers: Seq<ModeAnswer>,
    visit: Seq<ModeMachine>, j: int,
)
    requires 120 <= j < turns.len(), turns.len() == answers.len()+1,
        visit.len() > 0 && j+visit.len() == turns.len() && turns.subrange(j, turns.len() as int) == visit,
        ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int),
        forall |i: int| 0 <= i < visit.len()-1 ==> ({
            let a = #[trigger] visit[i];
            &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, a)
            &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
        }),
    ensures guard_turns(fs, bytes, turns, answers, j, (visit.len()-1) as nat),
{
    assert forall |i: int| j <= i < j+visit.len()-1 implies ({
        let a = #[trigger] turns[i];
        &&& turned(fs, bytes, turns, answers, i) && answers[i] == moved()
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, a)
        &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
    }) by {
        assert(turns.subrange(j, turns.len() as int)[i-j] == visit[i-j] && turns[i] == visit[i-j]);
        ordinary_parse_turn_at(fs, bytes, turns, answers, i, answers.len() as int);
    }
}

proof fn ordinary_line_project_record_at(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, i: int,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), 0 <= i < path.v.len(),
    ensures path.seg.len() == path.v.len(), path.seg[i] == w[i].segment,
        path.v[i] == w[i].launch_point(path.v[i].heaps),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    assert(path.v[i] == w[i].launch_point(path.v[i].heaps));
}

pub(crate) open spec fn ordinary_field_read_start(a: ModeMachine, fields: usize) -> bool {
    let source = a.slots[0].value;
    let cells = a.heap.words()[source as int]@;
    &&& a.id == fields && a.vm.frame.pc == 9 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
    &&& a.slots.len() == 7 && a.slots[3].value <= 1
    &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(source as int) && a.segment.shaped()
    &&& !crate::buffer_rules::is_stream_spec(0, source)
    &&& a.slots[1].value < a.slots[2].value <= cells.len() <= 524288
}

pub(crate) open spec fn ordinary_field_read_states(a: ModeMachine, byte: u64, s: Seq<(Seq<u64>, u64)>) -> bool {
    let source = a.slots[0].value;
    let cursor = a.slots[1].value;
    let equal = if byte == 35 { 1u64 } else { 0u64 };
    &&& byte == a.heap.words()[source as int]@[cursor as int]
    &&& s.len() == 8
    &&& s[0].0 == seq![source] && s[0].1 + 1 == a.vm.fuel
    &&& s[1].0 == seq![source, cursor] && s[1].1 + 2 == a.vm.fuel
    &&& s[2].0 == seq![byte] && s[2].1 + 6 == a.vm.fuel
    &&& s[3].0.len() == 0 && s[3].1 + 7 == a.vm.fuel
    &&& s[4].0 == seq![byte] && s[4].1 + 8 == a.vm.fuel
    &&& s[5].0 == seq![byte, 35u64] && s[5].1 + 9 == a.vm.fuel
    &&& s[6].0 == seq![equal] && s[6].1 + 13 == a.vm.fuel
    &&& s[7].0 == seq![equal, a.slots[3].value] && s[7].1 + 14 == a.vm.fuel
}

pub(crate) open spec fn ordinary_field_byte_measured(a: ModeMachine, byte: u64, s: Seq<(Seq<u64>, u64)>) -> bool {
    let source = a.slots[0].value;
    let cursor = a.slots[1].value;
    &&& byte == a.heap.words()[source as int]@[cursor as int]
    &&& s.len() == 4
    &&& s[0].0 == seq![source] && s[0].1 + 1 == a.vm.fuel
    &&& s[1].0 == seq![source, cursor] && s[1].1 + 2 == a.vm.fuel
    &&& s[2].0 == seq![byte] && s[2].1 + 6 == a.vm.fuel
    &&& s[3].0.len() == 0 && s[3].1 + 7 == a.vm.fuel
}

#[verifier::spinoff_prover]
proof fn ordinary_field_byte_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    byte: u64, s: Seq<(Seq<u64>, u64)>,
) -> (visit: Seq<ModeMachine>)
    requires a.id < fs.len(),
        ({
            let c = fs[a.id as int].code@;
            let pc = a.vm.frame.pc as int;
            &&& c.len() <= usize::MAX && ordinary_field_byte_code_at(c, pc)
            &&& c[pc].depth == 0 && c[pc+1].depth == 1 && c[pc+2].depth == 2 && c[pc+3].depth == 1
        }),
        a.vm.frame.base == 0 && a.vm.stack.len() == 0 && a.slots.len() == 7,
        a.heap.kind() == 0 && a.heap.valid() && a.segment.shaped(),
        a.heap.handle(a.slots[0].value as int) && !crate::buffer_rules::is_stream_spec(0, a.slots[0].value),
        a.slots[1].value < a.heap.words()[a.slots[0].value as int]@.len() <= 524288,
        ordinary_field_byte_measured(a, byte, s),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap) && heaps.last().used() <= quota(),
    ensures ({
        let b = visit[4];
        &&& visit.len() == 5 && visit[0] == a
        &&& forall |i: int| 0 <= i < 4 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 5 ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, slots: x.slots, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
            &&& i < 4 ==> x.slots == a.slots
        })
        &&& forall |i: int| 1 <= i < 5 ==> ({
            let x = #[trigger] visit[i];
            &&& values(x.vm.stack) == s[i-1].0 && x.vm.fuel == s[i-1].1
        })
        &&& visit[1].vm.stack == seq![a.slots[0]]
        &&& visit[2].vm.stack == seq![a.slots[0], a.slots[1]]
        &&& visit[3].vm.stack == seq![arg(byte)]
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, arg(byte)), ..a })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == s[3].1
    }),
{
    let (source, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 0, s[0].1 as usize);
    let (args, _) = ordinary_launch_tail_get(fs, bytes, source, heaps, 1, s[1].1 as usize);
    assert(args.vm.stack =~= seq![a.slots[0], a.slots[1]]);
    crate::buffer_rules::byte_units();
    assert(args.heap.size() <= 2_000_001 <= usize::MAX);
    let fetched = ordinary_parse_read_word(fs, bytes, args, heaps, 14, byte, s[2].1 as usize);
    let (saved, _) = ordinary_parse_init_store(fs, bytes, fetched, heaps, 5, s[3].1 as usize);
    let visit = seq![a, source, args, fetched, saved];
    assert forall |i: int| 0 <= i < 4 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    assert forall |i: int| 0 <= i < 5 implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, slots: x.slots, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (a.vm.frame.pc+i) as usize, ..a.vm.frame })
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert forall |i: int| 1 <= i < 5 implies ({
        let x = #[trigger] visit[i];
        &&& values(x.vm.stack) == s[i-1].0 && x.vm.fuel == s[i-1].1
    }) by {
        assert(i == 1 || i == 2 || i == 3 || i == 4);
    }
    visit
}

// Project the stack and slot changes using the original At and scalar rules.
#[verifier::spinoff_prover]
proof fn ordinary_field_read_turns(
    fs: Seq<Function>, bytes: Seq<u8>, fields: usize, a: ModeMachine, heaps: Seq<ReplayHeap>,
    byte: u64, s: Seq<(Seq<u64>, u64)>, after: ReplaySegment,
    eq: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (visit: Seq<ModeMachine>)
    requires ordinary_field_read_start(a, fields), ordinary_field_read_states(a, byte, s),
        fields < fs.len() && fs[fields as int].code@.len() == 85,
        ({
            let c = fs[fields as int].code@;
            &&& c[9].kind == Kind::Local(Local::Get(0)) && c[9].depth == 0
            &&& c[10].kind == Kind::Local(Local::Get(1)) && c[10].depth == 1
            &&& c[11].kind == Kind::Op(14) && c[11].depth == 2
            &&& c[12].kind == Kind::Local(Local::Set(5)) && c[12].depth == 1
            &&& c[13].kind == Kind::Local(Local::Get(5)) && c[13].depth == 0
            &&& c[14].kind == Kind::Local(Local::Push(35)) && c[14].depth == 1
            &&& c[15].kind == Kind::Op(10) && c[15].depth == 2
            &&& c[16].kind == Kind::Local(Local::Get(3)) && c[16].depth == 1
        }),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap) && heaps.last().used() <= quota(),
        expansion::transition(&a.segment, &after, expansion::Expansion::Numeric(10, arg(byte), arg(35)),
            Ok((eq.0, Some(eq.1)))),
    ensures ({
        let b = visit[8];
        &&& visit.len() == 9 && visit[0] == a
        &&& forall |i: int| 0 <= i < 8 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 4 ==> (#[trigger] visit[i]).slots == a.slots
        &&& forall |i: int| 0 <= i < 9 ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, slots: x.slots, segment: x.segment, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (9+i) as usize, ..a.vm.frame })
        })
        &&& forall |i: int| 1 <= i < 9 ==> ({
            let x = #[trigger] visit[i];
            &&& values(x.vm.stack) == s[i-1].0 && x.vm.fuel == s[i-1].1
        })
        &&& visit[2].vm.stack == seq![a.slots[0], a.slots[1]] && visit[3].vm.stack == seq![arg(byte)]
        &&& visit[6].vm.stack == seq![arg(byte), arg(35)] && visit[6].segment == a.segment
        &&& visit[7].vm.stack == seq![eq.1.0] && visit[7].segment == after
        &&& b.segment == after && b.segment.shaped() && b.slots == a.slots.update(5, arg(byte))
        &&& b.vm.stack == seq![eq.1.0, a.slots[3]]
    }),
{
    let prefix = ordinary_field_byte_turns(fs, bytes, a, heaps, byte, s.take(4));
    let store = prefix[4];
    let (load, _) = ordinary_launch_tail_get(fs, bytes, store, heaps, 5, s[4].1 as usize);
    let args = ordinary_parse_push(fs, bytes, load, heaps, 35, s[5].1 as usize);
    assert(args.vm.stack =~= seq![arg(byte), arg(35)]);
    let cmp = ordinary_parse_recorded_numeric(fs, bytes, args, heaps, 10, s[6], after, eq);
    let (b, _) = ordinary_launch_tail_get(fs, bytes, cmp, heaps, 3, s[7].1 as usize);
    let visit = prefix + seq![load, args, cmp, b];
    assert forall |i: int| 0 <= i < 4 implies (#[trigger] visit[i]).slots == a.slots by {
        assert(visit[i] == prefix[i]);
    }
    assert forall |i: int| 0 <= i < 8 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i < 4 {
            assert(visit[i] == prefix[i] && visit[i+1] == prefix[i+1]);
        } else {
            assert(i == 4 || i == 5 || i == 6 || i == 7);
        }
    }
    assert forall |i: int| 0 <= i < 9 implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, slots: x.slots, segment: x.segment, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (9+i) as usize, ..a.vm.frame })
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8);
        if i < 5 { assert(visit[i] == prefix[i]); }
    }
    assert forall |i: int| 1 <= i < 9 implies ({
        let x = #[trigger] visit[i];
        &&& values(x.vm.stack) == s[i-1].0 && x.vm.fuel == s[i-1].1
    }) by {
        assert(i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8);
        if i < 5 { assert(visit[i] == prefix[i] && s.take(4)[i-1] == s[i-1]); }
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_field_byte_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    j: int, fields: usize, pc: int,
) -> (read: Seq<ReplayState>)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        120 <= j && j+4 < path.v.len() == w.len() && fields < fs.len(),
        ordinary_field_byte_code_at(fs[fields as int].code@, pc),
        forall |i: int| j <= i < j+4 ==> ({
            let x = #[trigger] w[i];
            &&& x.id == fields && x.vm.frame.pc == pc+i-j && x.slots == w[j].slots
        }),
        w[j+2].vm.stack.len() == 2,
    ensures ({
        let v = path.v;
        &&& read == Seq::new(5, |i: int| v[j+i].active.vm)
        &&& byte_steps(fs, fields, v[j], read, v[j+4].active.slots)
        &&& v[j+2].heaps == v[j].heaps
        &&& v[j+3].heaps == v[j].heaps.push(v[j].heaps.last())
        &&& v[j+4].heaps == v[j+3].heaps
        &&& v[j+4].callers == v[j].callers
        &&& forall |i: int| j <= i < j+5 ==> (#[trigger] v[i]).active.vm == w[i].vm
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    assert forall |i: int| j <= i < j+5 implies (#[trigger] v[i]).active.vm == w[i].vm by {
        assert(v[i] == w[i].launch_point(v[i].heaps));
    }
    let a = v[j+2];
    let b = v[j+3];
    assert(v[j].active.kind(fs) == Kind::Local(Local::Get(0)));
    assert(v[j+1].active.kind(fs) == Kind::Local(Local::Get(1)));
    assert(a.active.kind(fs) == Kind::Op(14) && a.active.id == fields);
    assert(b.active.kind(fs) == Kind::Local(Local::Set(5)));
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    ordinary_parse_guard_edge(fs, bytes, v, j+2);
    ordinary_parse_guard_edge(fs, bytes, v, j+3);
    v[j].launch_vm_data(fs, bytes, v[j+1]);
    v[j+1].launch_vm_data(fs, bytes, a);
    b.launch_vm_data(fs, bytes, v[j+4]);
    reveal(string_local);
    ordinary_field_byte_history(fs, bytes, a, b);
    assert(v[j].active.slots == v[j+1].active.slots && v[j+1].active.slots == a.active.slots);
    ordinary_field_byte_witness(fs, fields, v, j)
}

// Keep the At history entry and the real Eq expansion at their adjacent positions.
#[verifier::spinoff_prover]
proof fn ordinary_field_read_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int, fields: usize,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        120 <= j && j+9 == path.v.len() == w.len() && fields < fs.len(),
        ({
            let c = fs[fields as int].code@;
            &&& 16 < c.len() && ordinary_field_byte_code_at(c, 9) && c[15].kind == Kind::Op(10)
            &&& c[13].kind is Local && c[14].kind is Local && c[16].kind is Local
        }),
        forall |i: int| j <= i < j+9 ==> ({
            let a = #[trigger] w[i];
            &&& a.id == fields && a.vm.frame.pc == 9+i-j && a.callers == w[j].callers
        }),
        forall |i: int| j <= i < j+4 ==> (#[trigger] w[i]).slots == w[j].slots,
        w[j+2].vm.stack.len() == 2,
    ensures ({
        let v = path.v;
        let s = path.seg;
        let i = j+6;
        &&& v[j+3].heaps == v[j].heaps.push(v[j].heaps.last())
        &&& v.last().heaps == v[j+3].heaps && v.last().callers == v[j].callers
        &&& v[j+2].active.vm == w[j+2].vm && v[j+3].active.vm == w[j+3].vm
        &&& s[i] == w[i].segment && s[i+1] == w[i+1].segment && s.last() == w.last().segment
        &&& RowTrace::ordinary_operation(fs, bytes, v[i], v[i+1], s[i], s[i+1])
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let v = path.v;
    ordinary_field_byte_projection(fs, bytes, w, path, j, fields, 9);
    assert forall |k: int| j+4 <= k < j+8 implies !buffer_kind((#[trigger] v[k]).active.kind(fs)) by {
        assert(v[k] == w[k].launch_point(v[k].heaps));
        assert(w[k].id == fields && w[k].vm.frame.pc == 9+k-j);
        assert(k == j+4 || k == j+5 || k == j+6 || k == j+7);
    }
    ordinary_parse_count_history(fs, bytes, v, j+4, j+8);
    let i = j+6;
    ordinary_line_project_record_at(fs, bytes, w, path, i);
    ordinary_line_project_record_at(fs, bytes, w, path, i+1);
    ordinary_line_project_record_at(fs, bytes, w, path, j+8);
    assert(RowTrace::ordinary_operation(fs, bytes, v[i], v[i+1], path.seg[i], path.seg[i+1]));
}

// The At and Eq observations feed the actual PC17 stack and the same path.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_read_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    byte: u64, s: Seq<(Seq<u64>, u64)>, after: ReplaySegment,
    eq: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_field_read_start(w.last(), fields), ordinary_field_read_states(w.last(), byte, s),
        expansion::transition(&w.last().segment, &after, expansion::Expansion::Numeric(10,
            expansion::lit(byte), expansion::lit(35)), Ok((eq.0, Some(eq.1)))),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        &&& turns.len() == w.len()+8 && answers.len() == o.len()+8
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, expansion::lit(byte)), segment: after, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 17, ..a.vm.frame })
        &&& forall |i: int| j <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
        &&& b.vm.stack == seq![eq.1.0, a.slots[3]] && b.vm.fuel == s[7].1
        &&& forall |i: int| 1 <= i <= 8 ==> ({
            let x = #[trigger] turns[j+i];
            &&& values(x.vm.stack) == s[i-1].0 && x.vm.fuel == s[i-1].1
        })
        &&& v[j+2].active.vm.stack == seq![a.slots[0], a.slots[1]]
        &&& v[j+3].active.vm.stack == seq![expansion::lit(byte)]
        &&& v[j+3].heaps == path.v.last().heaps.push(path.v.last().heaps.last())
        &&& v.last().heaps == v[j+3].heaps && v.last().callers == path.v.last().callers
        &&& extended.seg[j+6] == a.segment && extended.seg[j+7] == after && extended.seg.last() == after
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+6], v[j+7], a.segment, after)
    }),
{
    ordinary_field_read_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let j = w.len()-1;
    let a = w.last();
    let visit = ordinary_field_read_turns(fs, bytes, fields, a, path.v.last().heaps, byte, s, after, eq);
    assert forall |i: int| 0 <= i < 8 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 9+i);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i < j+9 implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == 9+i-j && x.callers == turns[j].callers
    }) by { assert(turns[i] == visit[i-j] && turns[j] == a); }
    assert forall |i: int| 1 <= i <= 8 implies ({
        let x = #[trigger] turns[j+i];
        &&& values(x.vm.stack) == s[i-1].0 && x.vm.fuel == s[i-1].1
    }) by { assert(turns[j+i] == visit[i]); }
    assert(turns[j+2] == visit[2] && turns[j+3] == visit[3]);
    assert(turns[j+6] == visit[6] && turns[j+7] == visit[7] && turns.last() == visit[8]);
    assert forall |i: int| j <= i < j+4 implies (#[trigger] turns[i]).slots == turns[j].slots by {
        assert(turns[i] == visit[i-j] && turns[j] == a);
    }
    ordinary_field_read_projection(fs, bytes, turns, extended, j, fields);
    assert(extended.v[j] == path.v.last());
    (turns, answers, extended)
}

pub(crate) open spec fn ordinary_field_inner_byte_start(a: ModeMachine, fields: usize) -> bool {
    let source = a.slots[0].value;
    let cells = a.heap.words()[source as int]@;
    &&& a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 42, base: 0, depth: 4 })
    &&& a.vm.stack.len() == 0 && a.slots.len() == 7
    &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(source as int) && a.segment.shaped()
    &&& !crate::buffer_rules::is_stream_spec(0, source)
    &&& a.slots[1].value < a.slots[2].value <= cells.len() <= 524288
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_inner_byte_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, byte: u64, s: Seq<(Seq<u64>, u64)>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath, Seq<ReplayState>))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_field_inner_byte_start(w.last(), fields), ordinary_field_byte_measured(w.last(), byte, s),
    ensures ({
        let (turns, answers, extended, read) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        &&& turns.len() == w.len()+4 && answers.len() == o.len()+4
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& read == Seq::new(5, |i: int| v[j+i].active.vm)
        &&& byte_steps(fs, fields, path.v.last(), read, v.last().active.slots)
        &&& read[1].stack == seq![a.slots[0]] && read[2].stack == seq![a.slots[0], a.slots[1]]
        &&& read[3].stack == seq![expansion::lit(byte)] && read[4] == b.vm
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5, expansion::lit(byte)), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 46, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == s[3].1 && b.vm.fuel + 7 == a.vm.fuel
        &&& v[j+2].heaps == path.v.last().heaps
        &&& v[j+3].heaps == v[j+2].heaps.push(v[j+2].heaps.last())
        &&& v.last().heaps == v[j+3].heaps && v.last().callers == path.v.last().callers
        &&& forall |i: int| j <= i < j+5 ==> (#[trigger] extended.seg[i]) == a.segment
    }),
{
    ordinary_field_inner_byte_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let visit = ordinary_field_byte_turns(fs, bytes, a, path.v.last().heaps, byte, s);
    assert forall |i: int| 0 <= i < 4 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[i].id == fields && visit[i].vm.frame.pc == 42+i);
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    let j = w.len()-1;
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert forall |i: int| j <= i < j+4 implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == 42+i-j && x.slots == turns[j].slots
    }) by {
        assert(turns[i] == visit[i-j] && turns[j] == a);
    }
    assert(turns[j+2] == visit[2] && turns.last() == visit[4]);
    let read = ordinary_field_byte_projection(fs, bytes, turns, extended, j, fields, 42);
    assert(extended.v[j] == path.v.last() && extended.v[j+4] == extended.v.last());
    assert forall |i: int| j <= i < j+5 implies #[trigger] extended.seg[i] == a.segment by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j] && turns[i].segment == a.segment);
    }
    assert(turns[j+1] == visit[1] && turns[j+3] == visit[3]);
    assert(read[1] == turns[j+1].vm && read[2] == turns[j+2].vm && read[3] == turns[j+3].vm);
    assert(read[4] == turns.last().vm);
    (turns, answers, extended, read)
}

// Append Op7, the paid If and, on the comment arm, its zero-cost Break.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_field_comment_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    measured: (Seq<u64>, u64), left: u64, middle: ReplaySegment, after: ReplaySegment,
    meet: (Option<crate::scalar_closure::Seal>, expansion::Written),
    test: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == fields && a.vm.frame.pc == 17 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 2 && a.heap.kind() == 0 && a.segment.shaped()
            &&& measured.1 + 4 == a.vm.fuel && left + 1 == measured.1
            &&& measured.0 == seq![a.vm.stack[0].value & a.vm.stack[1].value]
            &&& after.shaped()
            &&& expansion::transition(&a.segment, &middle, crate::procedure::operands(7, a.vm.stack),
                Ok((meet.0, Some(meet.1))))
            &&& expansion::transition(&middle, &after, expansion::Expansion::Condition(meet.1.0),
                Ok((test.0, Some(test.1))))
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        let taken = meet.1.0.value != 0;
        let n = if taken { 3int } else { 2int };
        &&& taken == (measured.0[0] != 0)
        &&& turns.len() == w.len()+n && answers.len() == o.len()+n
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& b == (ModeMachine { vm: b.vm, segment: after, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if taken { 83 } else { 21 }, ..a.vm.frame })
        &&& forall |i: int| j <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
        &&& b.vm.stack.len() == 0 && b.vm.fuel == left
        &&& turns[j+1].vm.frame.pc == 18 && turns[j+1].vm.stack == seq![meet.1.0]
        &&& turns[j+1].vm.fuel == measured.1
        &&& turns[j+2].vm.frame.pc == if taken { 19usize } else { 21usize }
        &&& v.last().callers == path.v.last().callers && v.last().heaps == path.v.last().heaps
        &&& extended.seg[j+1] == middle && extended.seg[j+2] == after && extended.seg.last() == after
        &&& RowTrace::ordinary_operation(fs, bytes, v[j], v[j+1], extended.seg[j], middle)
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+1], v[j+2], middle, after)
    }),
{
    ordinary_field_comment_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let j = w.len()-1;
    let a = w.last();
    let heaps = path.v.last().heaps;
    assert(crate::audit_rules::word_result(7, a.vm.stack[0].value, a.vm.stack[1].value, measured.0[0]));
    let word = ordinary_parse_recorded_numeric(fs, bytes, a, heaps, 7, measured, middle, meet);
    let branch = ordinary_parse_recorded_if(fs, bytes, word, heaps, 21, left as usize, after, test);
    let taken = meet.1.0.value != 0;
    let b = if taken { ordinary_line_break(fs, bytes, branch, heaps, 83) } else { branch };
    let visit = if taken { seq![a, word, branch, b] } else { seq![a, word, branch] };
    assert forall |i: int| 0 <= i < visit.len()-1 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == word && visit[2] == branch);
        if i == 2 { assert(taken && visit[3] == b); }
    }
    assert forall |i: int| 0 <= i < visit.len()-1 implies ({
        let x = #[trigger] visit[i];
        &&& x.callers == a.callers && x.id == fields && x.vm.frame.pc == 17+i
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == word && visit[2] == branch);
        if i == 2 { assert(taken); }
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+1] == word && turns[j+2] == branch && turns.last() == b);
    assert forall |i: int| j <= i < turns.len()-1 implies ({
        let x = #[trigger] turns[i];
        &&& x.id == fields && x.vm.frame.pc == 17+i-j
    }) by {
        assert(turns[i] == visit[i-j]);
    }
    ordinary_field_comment_projection(fs, bytes, turns, extended, path, fields, j, taken);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
proof fn ordinary_field_comment_projection(
    fs: Seq<Function>, bytes: Seq<u8>, turns: Seq<ModeMachine>, extended: DrivePath,
    path: DrivePath, fields: usize, j: int, taken: bool,
)
    requires mode_zero_parse_prefix(fs, bytes, turns, extended),
        120 <= j && path.v.len() == j+1 && extended.follows(path),
        turns.len() == extended.v.len() == j+1+(if taken { 3int } else { 2int }),
        fields < fs.len() && 21 < fs[fields as int].code@.len(),
        fs[fields as int].code@[17].kind == Kind::Op(7)
            && fs[fields as int].code@[18].kind == Kind::If(21)
            && fs[fields as int].code@[19].kind == Kind::Break(83),
        forall |i: int| j <= i < turns.len()-1 ==> ({
            let x = #[trigger] turns[i];
            &&& x.id == fields && x.vm.frame.pc == 17+i-j
        }),
        turns.last().callers == turns[j].callers,
    ensures ({
        let v = extended.v;
        let s = extended.seg;
        &&& v.last().heaps == path.v.last().heaps && v.last().callers == path.v.last().callers
        &&& s[j+1] == turns[j+1].segment && s[j+2] == turns[j+2].segment && s.last() == turns.last().segment
        &&& RowTrace::ordinary_operation(fs, bytes, v[j], v[j+1], s[j], s[j+1])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+1], v[j+2], s[j+1], s[j+2])
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let v = extended.v;
    let n = v.len()-1;
    assert(v[j] == path.v.last());
    assert(v[n] == turns[n].launch_point(v[n].heaps) && turns[n] == turns.last());
    assert(v[j] == turns[j].launch_point(v[j].heaps));
    assert forall |i: int| j <= i < n implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(v[i] == turns[i].launch_point(v[i].heaps));
        assert(turns[i].id == fields && turns[i].vm.frame.pc == 17+i-j);
    }
    ordinary_parse_count_history(fs, bytes, v, j, n);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+1);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    ordinary_line_project_record_at(fs, bytes, turns, extended, n);
    let s = extended.seg;
    assert(s.last() == s[n]);
    assert(RowTrace::ordinary_operation(fs, bytes, v[j], v[j+1], s[j], s[j+1]));
    let k = j+1;
    assert(v[k+1] == v[j+2] && s[k+1] == s[j+2]);
    assert(RowTrace::ordinary_operation(fs, bytes, v[k], v[k+1], s[k], s[k+1]));
}

// Add the actual length guard without replacing the waiting parse frame.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_line_head_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    steps: Seq<(Seq<u64>, u64)>, middle: ReplaySegment, after: ReplaySegment,
    equal: (Option<crate::scalar_closure::Seal>, expansion::Written),
    branch: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let source = a.slots[0].value;
            let cursor = a.slots[1];
            let length = a.heap.words()[source as int]@.len() as u64;
            let e = expansion::Expansion::Numeric(10, cursor, ReplayWord { value: length, origin: None });
            &&& a.id == line && a.vm.frame.pc == 0 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped()
            &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
            &&& a.heap.words()[source as int]@.len() <= 524288
            &&& steps.len() == 6 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            &&& steps[2].1 + 3 == a.vm.fuel && steps[3].1 + 6 == a.vm.fuel
            &&& steps[4].1 + 10 == a.vm.fuel && steps[5].1 + 11 == a.vm.fuel
            &&& steps[2].0 == seq![cursor.value, source]
            &&& steps[4].0 == seq![if cursor.value == length { 1u64 } else { 0u64 }]
            &&& expansion::transition(&a.segment, &middle, e, Ok((equal.0, Some(equal.1))))
            &&& after.shaped()
            &&& expansion::transition(&middle, &after, expansion::Expansion::Condition(equal.1.0),
                Ok((branch.0, Some(branch.1))))
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& forall |i: int| w.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
        &&& b == (ModeMachine { vm: b.vm, segment: after, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if equal.1.0.value != 0 { 6 } else { 8 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel + 11 == a.vm.fuel
        &&& turns[j+4].vm.stack == seq![a.slots[1], ReplayWord {
            value: a.heap.words()[a.slots[0].value as int]@.len() as u64, origin: None }]
        &&& turns[j+5].vm.stack == seq![equal.1.0] && extended.seg[j+5] == middle
        &&& extended.seg.last() == after
    }),
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let j = w.len()-1;
    let visit = ordinary_line_head_turns(fs, bytes, w.last(), path.v.last().heaps,
        parse, line, fields, row, steps, middle, after, equal, branch);
    assert forall |i: int| 0 <= i < 6 implies ({
        let a = #[trigger] visit[i];
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, a)
        &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
    }) by {
        assert(visit[i].id == line && visit[i].vm.frame.pc == i);
    }
    assert forall |i: int| 0 <= i < 6 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[i].callers == w.last().callers);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns.subrange(j, j+7) == visit);
    assert(turns[j+4] == visit[4] && turns[j+5] == visit[5] && turns[j+6] == visit[6]);
    assert(turns.last() == turns[j+6]);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+5);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+6);
    assert(extended.seg.last() == extended.seg[j+6]);
    assert(extended.seg[j+5] == visit[5].segment && extended.seg.last() == visit[6].segment);
    (turns, answers, extended)
}

// Check the actual byte and branch on the recorded Eq result of that byte.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_line_byte_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    steps: Seq<(Seq<u64>, u64)>, middle: ReplaySegment, after: ReplaySegment,
    equal: (Option<crate::scalar_closure::Seal>, expansion::Written),
    branch: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let source = a.slots[0].value;
            let cursor = a.slots[1].value;
            let cells = a.heap.words()[source as int]@;
            let byte = cells[cursor as int];
            let e = expansion::Expansion::Numeric(10, ReplayWord { value: byte, origin: None },
                ReplayWord { value: 10, origin: None });
            &&& a.id == line && a.vm.frame.pc == 8 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped()
            &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
            &&& cursor < cells.len() <= 524288
            &&& steps.len() == 6 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            &&& steps[2].1 + 6 == a.vm.fuel && steps[3].1 + 7 == a.vm.fuel
            &&& steps[4].1 + 11 == a.vm.fuel && steps[5].1 + 12 == a.vm.fuel
            &&& steps[1].0 == seq![source, cursor]
            &&& steps[4].0 == seq![if byte == 10 { 1u64 } else { 0u64 }]
            &&& expansion::transition(&a.segment, &middle, e, Ok((equal.0, Some(equal.1))))
            &&& after.shaped()
            &&& expansion::transition(&middle, &after, expansion::Expansion::Condition(equal.1.0),
                Ok((branch.0, Some(branch.1))))
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& forall |i: int| w.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
        &&& b == (ModeMachine { vm: b.vm, segment: after, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if equal.1.0.value != 0 { 14 } else { 16 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel + 12 == a.vm.fuel
        &&& turns[j+5].vm.stack == seq![equal.1.0]
        &&& extended.seg[j+5] == middle && extended.seg.last() == after
    }),
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::byte_units();
    let a = w.last();
    let heaps = path.v.last().heaps;
    let (x, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 0, steps[0].1 as usize);
    let (y, _) = ordinary_launch_tail_get(fs, bytes, x, heaps, 1, steps[1].1 as usize);
    assert(y.vm.stack =~= a.slots);
    let byte = a.heap.words()[a.slots[0].value as int]@[a.slots[1].value as int];
    let n = ordinary_parse_read_word(fs, bytes, y, heaps, 14, byte, steps[2].1 as usize);
    let p = ordinary_parse_push(fs, bytes, n, heaps, 10, steps[3].1 as usize);
    assert(p.vm.stack =~= seq![arg(byte), arg(10)]);
    let e = ordinary_parse_recorded_numeric(fs, bytes, p, heaps, 10, steps[4], middle, equal);
    let b = ordinary_parse_recorded_if(fs, bytes, e, heaps, 16, steps[5].1 as usize, after, branch);
    let visit = seq![a, x, y, n, p, e, b];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == n);
        assert(visit[4] == p && visit[5] == e && visit[6] == b);
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let point = #[trigger] visit[i];
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == n && visit[4] == p && visit[5] == e);
        assert(visit[i].id == line && visit[i].vm.frame.pc == 8+i);
    }
    let j = w.len()-1;
    assert forall |i: int| 0 <= i < 6 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == n && visit[4] == p && visit[5] == e);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+5] == e && turns[j+6] == b && turns.last() == b);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+5);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+6);
    assert(extended.seg.last() == extended.seg[j+6]);
    (turns, answers, extended)
}

// The cursor written at PC19 carries the actual Add record into the next visit.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_line_advance_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    steps: Seq<(Seq<u64>, u64)>, after: ReplaySegment,
    recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let cursor = a.slots[1];
            let e = expansion::Expansion::Numeric(0, cursor, ReplayWord { value: 1, origin: None });
            &&& a.id == line && a.vm.frame.pc == 16 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& a.slots.len() == 2 && a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped()
            &&& cursor.value < u64::MAX
            &&& steps.len() == 4 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            &&& steps[2].1 + 6 == a.vm.fuel && steps[3].1 + 7 == a.vm.fuel
            &&& steps[1].0 == seq![cursor.value, 1u64]
            &&& steps[2].0 == seq![(cursor.value+1) as u64]
            &&& expansion::transition(&a.segment, &after, e, Ok((recorded.0, Some(recorded.1))))
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& forall |i: int| w.len()-1 <= i < turns.len() ==> (#[trigger] turns[i]).callers == a.callers
        &&& b == (ModeMachine { vm: b.vm, segment: after, slots: a.slots.update(1, recorded.1.0), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 0, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel + 7 == a.vm.fuel && extended.seg.last() == after
    }),
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let heaps = path.v.last().heaps;
    let (x, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 1, steps[0].1 as usize);
    let y = ordinary_parse_push(fs, bytes, x, heaps, 1, steps[1].1 as usize);
    assert(y.vm.stack =~= seq![a.slots[1], arg(1)]);
    assert((a.slots[1].value as int+1) % 0x10000000000000000 == a.slots[1].value as int + 1);
    let added = ordinary_parse_recorded_numeric(fs, bytes, y, heaps, 0, steps[2], after, recorded);
    let (stored, _) = ordinary_parse_init_store(fs, bytes, added, heaps, 1, steps[3].1 as usize);
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: 0, ..stored.vm.frame }, ..stored.vm };
    let back = ModeMachine { vm, ..stored };
    let len = fs[line as int].code@.len() as usize;
    let status: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    assert(crate::procedure::recorded_dispatch(stored.vm.stack, stored.vm.frame, len, stored.vm.fuel,
        Kind::End(Some(0)), vm.stack, vm.frame, vm.fuel, &stored.segment, &back.segment, status));
    ordinary_parse_guard_control(fs, bytes, stored, back, heaps, status);
    let visit = seq![a, x, y, added, stored, back];
    assert forall |i: int| 0 <= i < 5 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == added);
        assert(visit[4] == stored && visit[5] == back);
    }
    assert forall |i: int| 0 <= i < 5 implies ({
        let point = #[trigger] visit[i];
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == added && visit[4] == stored);
        assert(visit[i].id == line && visit[i].vm.frame.pc == 16+i);
    }
    let j = w.len()-1;
    assert forall |i: int| 0 <= i < 5 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[0] == a && visit[1] == x && visit[2] == y && visit[3] == added && visit[4] == stored);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+5] == back && turns.last() == back);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+5);
    assert(extended.seg.last() == extended.seg[j+5]);
    (turns, answers, extended)
}

// The final Get supplies the same tagged cursor to the waiting parse frame.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_line_return_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, call: int, fuel: usize,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path), 120 <= call < w.len()-1,
        ({
            let a = w.last();
            let caller = w[call];
            &&& caller.id == parse && caller.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.id == line && matches!(a.vm.frame.pc, 6 | 14) && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& ordinary_line_waiting_caller(a, caller)
            &&& a.slots.len() == 2 && a.heap.kind() == 0 && a.segment.shaped()
            &&& fuel + 1 == a.vm.fuel
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let caller = w[call];
        let b = turns.last();
        let j = w.len()-1;
        &&& turns.len() == w.len()+3 && answers.len() == o.len()+3
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& forall |i: int| w.len()-1 <= i < turns.len()-1 ==> (#[trigger] turns[i]).callers == a.callers
        &&& b == (ModeMachine { id: parse, vm: b.vm, callers: caller.callers, slots: caller.slots, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..caller.vm.frame })
        &&& b.vm.stack == seq![a.slots[1]] && b.vm.fuel == fuel && extended.seg.last() == a.segment
        &&& extended.v[j+2].resume(fs, extended.v[j+3])
        &&& extended.v[j+1].callers == path.v.last().callers
        &&& extended.v[j+2].callers == path.v.last().callers
        &&& extended.v.last().callers == path.v[call].callers
    }),
{
    ordinary_line_lf_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let caller = w[call];
    reveal(ordinary_line_waiting_caller);
    let heaps = path.v.last().heaps;
    let stopped = ordinary_line_break(fs, bytes, a, heaps, 21);
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, stopped, heaps, 1, fuel);
    let (b, _) = ordinary_parse_resume(fs, bytes, loaded, heaps, caller);
    let visit = seq![a, stopped, loaded, b];
    assert forall |i: int| 0 <= i < 3 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == stopped && visit[2] == loaded && visit[3] == b);
    }
    assert forall |i: int| 0 <= i < 3 implies ({
        let point = #[trigger] visit[i];
        &&& point.id < fs.len() && point.vm.frame.pc < fs[point.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, point)
        &&& projected_buffer_growth(fs[point.id as int].code@[point.vm.frame.pc as int].kind, point.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == stopped && visit[2] == loaded);
    }
    let j = w.len()-1;
    assert forall |i: int| 0 <= i < 3 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[0] == a && visit[1] == stopped && visit[2] == loaded);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+1] == stopped && turns[j+2] == loaded && turns[j+3] == b && turns.last() == b);
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    assert(extended.v[j+2] == loaded.launch_point(extended.v[j+2].heaps));
    assert(extended.v[j+3] == b.launch_point(extended.v[j+3].heaps));
    assert(path.v[call] == caller.launch_point(path.v[call].heaps));
    ordinary_parse_guard_edge(fs, bytes, extended.v, j+2);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+3);
    assert(extended.seg.last() == extended.seg[j+3]);
    (turns, answers, extended)
}

// Project the actual recorded visit, keeping the waiting caller through
// the entire child and resuming it exactly at the first shallower point.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_line_lf_finish(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    steps: Seq<(Seq<u64>, u64)>, segments: Seq<ReplaySegment>, receipt: Seq<expansion::Written>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 144 && o.len() == 143 && ordinary_after_second_mode(fs, bytes, w, o, 5, 143),
        path.v.len() == 144 && mode_zero_parse_prefix(fs, bytes, w, path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4),
        ({
            let a = w[143];
            let caller = w[142];
            let length = a.heap.words()[1]@.len() as u64;
            &&& caller.id == parse && caller.vm.frame == (crate::control::ReplayFrame { pc: 19, base: 0, depth: 3 })
            &&& a.id == line && a.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
            &&& a.vm.stack.len() == 0 && a.vm.fuel == 499999766 && a.slots.len() == 2
            &&& a.slots[0].value == 1 && a.slots[1] == expansion::lit(0)
            &&& a.callers == caller.callers.push(Waiting { id: parse, vm: caller.vm, slots: caller.slots })
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 44 && a.segment.shaped()
            &&& 0 < a.heap.words()[1]@.len() <= 524288 && a.heap.words()[1]@[0] == 10
            &&& steps.len() == 14 && segments.len() == 4 && receipt.len() == 4
            &&& steps[1].1 == 499999765 && steps[2].1 == 499999764 && steps[3].1 == 499999763
            &&& steps[3].0 == seq![0u64, 1u64]
            &&& steps[4].1 == 499999760 && steps[5] == (seq![0u64], 499999756u64)
            &&& steps[6].1 == 499999755 && steps[7].1 == 499999754 && steps[8].1 == 499999753
            &&& steps[9].1 == 499999749 && steps[10].1 == 499999748 && steps[11] == (seq![1u64], 499999744u64)
            &&& steps[12].1 == 499999743 && steps[13].1 == 499999742
            &&& a.segment.nodes().len() + 16 <= crate::audit_rules::K5_ROWS
            &&& expansion::emitted(&a.segment, &segments[0],
                expansion::Expansion::Numeric(10, expansion::lit(0), expansion::lit(length)), receipt[0])
            &&& expansion::emitted(&segments[0], &segments[1], expansion::Expansion::Condition(receipt[0].0), receipt[1])
            &&& expansion::emitted(&segments[1], &segments[2],
                expansion::Expansion::Numeric(10, expansion::lit(10), expansion::lit(10)), receipt[2])
            &&& expansion::emitted(&segments[2], &segments[3], expansion::Expansion::Condition(receipt[2].0), receipt[3])
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let v = extended.v;
        let b = turns[158];
        &&& turns.len() == 159 && answers.len() == 158
        &&& turns.take(144) == w && answers.take(143) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 158)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == 159 && extended.seg.len() == 159
        &&& v.take(144) == path.v && extended.seg.take(144) == path.seg
        &&& b.id == parse && b.vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 3 })
        &&& b.vm.stack == seq![expansion::lit(0)] && b.vm.fuel == 499999742
        &&& b.callers == w[142].callers && b.slots == w[142].slots && b.heap == w[143].heap
        &&& b.segment == segments[3] && b.segment.shaped()
        &&& v[158] == b.launch_point(v[158].heaps) && extended.seg[158] == b.segment && v[157].resume(fs, v[158])
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
        &&& RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15)
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let heap = path.v.last().heaps;
    let a = w[143];
    let head = ordinary_lf_before_read(fs, bytes, a, heap, parse, line, fields, row, steps, segments, receipt);
    let tail = ordinary_lf_after_read(fs, bytes, head[8], heap, w[142], parse, line, fields, row,
        steps, segments, receipt);
    let visit = head + tail.skip(1);
    assert forall |i: int| 0 <= i < 15 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i < 8 {
            assert(visit[i] == head[i] && visit[i+1] == head[i+1]);
            assert(mode_turn(fs, bytes, head[i], head[i+1], moved()));
        } else {
            assert(visit[i] == tail[i-8] && visit[i+1] == tail[i-7]);
            assert(mode_turn(fs, bytes, tail[i-8], tail[i-7], moved()));
        }
    }
    assert(w.last() == w[143]);
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    assert forall |i: int| 143 <= i <= 157 implies ({
        let q = #[trigger] turns[i];
        &&& q.id == line && q.vm.frame.pc == ordinary_lf_pc(i) && q.callers == turns[143].callers
    }) by {
        assert(turns[i] == visit[i-143]);
        if i <= 151 {
            assert(visit[i-143] == head[i-143]);
            assert(head[i-143].vm.frame.pc == ordinary_lf_pc(i));
        } else {
            assert(visit[i-143] == tail[i-151]);
            assert(tail[i-151].vm.frame.pc == ordinary_lf_pc(i));
        }
    }
    assert(turns.take(144)[142] == w[142] && turns.take(144)[143] == w[143]);
    assert(turns.subrange(143, 159)[15] == visit[15]);
    assert(visit[15] == tail.skip(1)[6] && tail.skip(1)[6] == tail[7]);
    assert(turns[142] == w[142] && turns[158] == tail[7]);
    let extended = ordinary_lf_project(fs, bytes, parse, line, fields, row, turns, answers, path);
    (turns, answers, extended)
}

pub(crate) proof fn ordinary_zero_fields_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let p = fs[parse as int].code@;
        let c = fs[fields as int].code@;
        &&& fields < parse < fs.len() && 26 < p.len() && c.len() == 85
        &&& fs[fields as int].args == 4 && fs[fields as int].slots == 7
        &&& p[20].kind == Kind::Local(Local::Set(5)) && p[20].depth == 1
        &&& p[21].kind == Kind::Local(Local::Get(0)) && p[21].depth == 0
        &&& p[22].kind == Kind::Local(Local::Get(3)) && p[22].depth == 1
        &&& p[23].kind == Kind::Local(Local::Get(5)) && p[23].depth == 2
        &&& p[24].kind == Kind::Local(Local::Push(1)) && p[24].depth == 3
        &&& p[25].kind == Kind::Call(fields) && p[25].depth == 4 && p[26].depth == 1
        &&& c[0].kind == Kind::Op(12) && c[0].depth == 0
        &&& c[1].kind == Kind::Local(Local::Set(4)) && c[1].depth == 1
        &&& c[2].kind == Kind::Loop && c[2].depth == 0
        &&& c[3].kind == Kind::Local(Local::Get(1)) && c[3].depth == 0
        &&& c[4].kind == Kind::Local(Local::Get(2)) && c[4].depth == 1
        &&& c[5].kind == Kind::Op(10) && c[5].depth == 2
        &&& c[6].kind == Kind::If(9) && c[6].depth == 1
        &&& c[7].kind == Kind::Break(83) && c[7].depth == 0
        &&& c[83].kind == Kind::Local(Local::Get(4)) && c[83].depth == 0
        &&& c[84].kind == Kind::Finish && c[84].depth == 1
    }),
{
    ordinary_parse_count_code(fs, parse, line, fields, row);
    field_progress::parse_calls(fs, parse, line, fields, row);
    reveal(field_sites);
    reveal(scan_steps);
    reveal(table_sites);
    let p = fs[parse as int].code@;
    let slots = Seq::new(8, |i: int| 0u64);
    assert(dispatch(p, slots, 0, 0, false, line, fields, row));
    crate::audit_rules::buffer_rows();
    crate::audit_rules::numeric_row(10);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 19, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 20, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 21, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 22, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 23, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 24, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 25, false, 4, 1);
    let id = fields as int;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, id));
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 0, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 1, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 2, false, 0, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 3, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 4, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 5, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 6, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 7, false, 0, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 83, false, 0, 1);
}

// The boundary names the already recorded first return of this call.
// The original line limit is unchanged by a successful non-terminating visit.
pub(crate) proof fn ordinary_line_limit_step(source: Seq<u8>, p: int)
    requires 0 <= p <= source.len(),
    ensures ({
        let end = line_limit(source, p);
        &&& p <= end <= source.len()
        &&& end < source.len() ==> source[end] == 10
        &&& (p == source.len() || source[p] == 10) == (p == end)
        &&& p < end ==> line_limit(source, p+1) == end
    }),
{
    reveal(line_limit);
    extent(source, p, source.len() as int, Scan::Line);
    if p < source.len() && source[p] != 10 {
        extent(source, p+1, source.len() as int, Scan::Line);
    }
}

// Bind the first shallow state to the exact source and original parse call.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_line_bind_return(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    call: int, parse: usize, line: usize, source: Seq<u8>,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), 120 <= call && call+2 < path.v.len()-1,
        w.len() == path.v.len(), parse < fs.len() && 19 < fs[parse as int].code@.len() <= usize::MAX,
        fs[parse as int].code@[19].kind == Kind::Call(line),
        w[call].id == parse && w[call].vm.frame.pc == 19 && w[call].vm.stack.len() == 2,
        w[call].vm.stack[1].value <= source.len() <= 524288,
        path.v[call].heaps.len() > 0 && token_bytes(&path.v[call].heaps.last(), w[call].vm.stack[0].value, source),
        w.last().callers == w[call].callers,
        forall |i: int| call+1 <= i < w.len()-1 ==> (#[trigger] w[i]).callers == w[call+1].callers,
    ensures ordinary_fields_return_site(fs, path.v, call, parse, line, source),
        path.v[call].active.vm == w[call].vm,
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let last = v.len()-1;
    let a = v[call];
    assert(a.active.id == parse && a.active.vm == w[call].vm);
    assert(v[last] == v.last() && w[last] == w.last());
    assert(v[last].callers =~= a.callers);
    let back = RowTrace::ordinary_walk_call_return(fs, bytes, v, call, last);
    assert(a.call(fs, v[call+1]));
    assert(v[call+1].callers.len() == a.callers.len()+1);
    assert(back == last) by {
        if back < last {
            assert(w[back].callers == w[call+1].callers);
            assert(v[back].callers =~= v[call+1].callers);
            assert(v[back].callers == a.callers);
        }
    }
    reveal(ParseLineCalls::at);
    assert(ParseLineCalls::at(v, call).line_back == last);
}

pub(crate) open spec fn ordinary_fields_return_site(
    fs: Seq<Function>, v: Seq<RowPoint>, call: int, parse: usize, line: usize, source: Seq<u8>,
) -> bool {
    let a = v[call];
    let b = v.last();
    let stack = a.active.vm.stack;
    &&& 120 <= call && call+2 < v.len()-1
    &&& a.active.id == parse && parse < fs.len() && a.active.vm.frame.pc == 19
    &&& a.active.kind(fs) == Kind::Call(line)
    &&& b.callers.len() <= a.callers.len() && ParseLineCalls::at(v, call).line_back == v.len()-1
    &&& stack.len() == 2 && a.heaps.len() > 0
    &&& token_bytes(&a.heaps.last(), stack[0].value, source)
    &&& stack[1].value <= source.len() <= 524288
}

#[verifier::spinoff_prover]
proof fn ordinary_fields_argument_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, fuel: Seq<u64>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == parse && a.vm.frame.pc == 20 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 1 && a.slots.len() == 8 && a.vm.fuel >= 5
            &&& fuel.len() == 5 && forall |i: int| 0 <= i < 5 ==>
                (#[trigger] fuel[i]) as int + i + 1 == a.vm.fuel
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let stop = a.vm.stack.last();
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns.last() == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 25, ..a.vm.frame },
            stack: seq![a.slots[0], a.slots[3], stop, expansion::lit(1)], fuel: fuel[4] as usize,
        }, slots: a.slots.update(5, stop), ..a })
        &&& extended.v.last().active.kind(fs) == Kind::Call(fields)
        &&& extended.v.last().heaps == path.v.last().heaps && extended.seg.last() == a.segment
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let j = w.len()-1;
    let a = w.last();
    let visit = ordinary_fields_argument_turns(fs, bytes, a, path.v.last().heaps,
        parse, line, fields, row, fuel);
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    assert(guard_turns(fs, bytes, turns, answers, j, 5)) by {
        assert forall |i: int| j <= i < j+5 implies ({
            let x = #[trigger] turns[i];
            &&& turned(fs, bytes, turns, answers, i) && answers[i] == moved()
            &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, x)
            &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
        }) by {
            assert(turns.subrange(j, j+6)[i-j] == visit[i-j] && turns[i] == visit[i-j]);
            ordinary_parse_turn_at(fs, bytes, turns, answers, i, j+5);
            let k = fs[parse as int].code@[turns[i].vm.frame.pc as int].kind;
            assert(k is Local);
        }
    }
    let extended = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, 5);
    let v = extended.v;
    assert(v[j] == path.v.last() && turns.last() == visit[5]) by {
        assert(turns.subrange(j, j+6)[5] == visit[5]);
    }
    assert forall |i: int| j <= i < j+5 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(turns[i] == visit[i-j] && v[i] == turns[i].launch_point(v[i].heaps));
        assert(v[i].active.kind(fs) is Local);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+5);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_observed_fields_path(
    fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>, call: int,
    parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, fuel: Seq<u64>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath, LineScan))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_fields_return_site(fs, path.v, call, parse, line, source),
        ({
            let a = w.last();
            &&& a.id == parse && a.vm.frame.pc == 20 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 1 && a.slots.len() == 8 && a.vm.fuel >= 5
            &&& fuel.len() == 5 && forall |i: int| 0 <= i < 5 ==>
                (#[trigger] fuel[i]) as int + i + 1 == a.vm.fuel
        }),
    ensures ({
        let (turns, answers, extended, scan) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let stop = scan.end.slots[1];
        let from = path.v[call];
        let p = from.active.vm.stack[1].value as int;
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& path.v[j-1].resume(fs, path.v[j]) && a.vm.stack.last() == stop
        &&& scan.start == path.v[call+1].active && scan.end == path.v[j-2].active
        &&& scan.end.slots.len() == 2
        &&& scan.steps(fs, line, &from.heaps.last(), from.active.vm.stack[0].value,
            p, scan.passes.len(), stop.value)
        &&& stop.value == line_limit(source, p) && scan.passes.len() == stop.value - p + 1
        &&& path.v[j].active.vm.fuel + 30*(stop.value-p) + (if stop.value == source.len() {14int} else {26int})
            == path.v[call].active.vm.fuel
        &&& b == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 25, ..a.vm.frame },
            stack: seq![a.slots[0], a.slots[3], stop, expansion::lit(1)], fuel: fuel[4] as usize,
        }, slots: a.slots.update(5, stop), ..a })
        &&& extended.v.last().active.kind(fs) == Kind::Call(fields)
        &&& extended.v.last().heaps == path.v.last().heaps && extended.seg.last() == a.segment
        &&& extended.v.last().heaps.len() > 0 && extended.v.last().heaps.last() == from.heaps.last()
    }),
{
    let (turns, answers, extended) =
        ordinary_fields_argument_path(fs, bytes, parse, line, fields, row, w, o, path, fuel);
    reveal(mode_zero_parse_prefix);
    let j = w.len()-1;
    let scan = RowTrace::ordinary_observed_line_scan(fs, bytes, path.v, call, j, line, fields, row, source);
    assert(path.v[j-1].resume(fs, path.v[j]));
    assert(path.v[j].heaps.last() == path.v[call].heaps.last());
    assert(path.v[j] == path.v.last());
    reveal(projected_launch);
    assert(path.v[j] == w.last().launch_point(path.v[j].heaps));
    assert(w.last().vm.stack.last() == scan.end.slots[1]);
    (turns, answers, extended, scan)
}

// The five caller turns use the actual stop word at the first return.
#[verifier::spinoff_prover]
proof fn ordinary_fields_argument_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize, fuel: Seq<u64>,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == parse && a.vm.frame.pc == 20 && a.vm.frame.base == 0,
        a.vm.stack.len() == 1 && a.slots.len() == 8 && a.vm.fuel >= 5,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        fuel.len() >= 5 && forall |j: int| 0 <= j < 5 ==>
            (#[trigger] fuel[j]) as int + j + 1 == a.vm.fuel,
    ensures ({
        let end = a.vm.stack.last();
        let b = visit[5];
        &&& visit.len() == 6 && visit[0] == a
        &&& forall |j: int| 0 <= j < 5 ==> #[trigger] mode_turn(fs, bytes, visit[j], visit[j+1], moved())
        &&& forall |j: int| 0 <= j <= 5 ==> ({
            let x = #[trigger] visit[j];
            &&& x == (ModeMachine { vm: x.vm, slots: x.slots, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (20+j) as usize, ..a.vm.frame })
            &&& x.slots == if j == 0 { a.slots } else { a.slots.update(5, end) }
        })
        &&& b.vm.stack == seq![a.slots[0], a.slots[3], end, expansion::lit(1)]
        &&& b.vm.fuel == fuel[4]
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let (b, _) = ordinary_parse_init_store(fs, bytes, a, heaps, 5, fuel[0] as usize);
    let (c, _) = ordinary_launch_tail_get(fs, bytes, b, heaps, 0, fuel[1] as usize);
    let (d, _) = ordinary_launch_tail_get(fs, bytes, c, heaps, 3, fuel[2] as usize);
    let (e, _) = ordinary_launch_tail_get(fs, bytes, d, heaps, 5, fuel[3] as usize);
    let f = ordinary_parse_push(fs, bytes, e, heaps, 1, fuel[4] as usize);
    assert(f.vm.stack =~= seq![a.slots[0], a.slots[3], a.vm.stack.last(), expansion::lit(1)]);
    let visit = seq![a, b, c, d, e, f];
    assert forall |j: int| 0 <= j < 5 implies #[trigger] mode_turn(fs, bytes, visit[j], visit[j+1], moved()) by {
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4);
    }
    assert forall |j: int| 0 <= j <= 5 implies ({
        let x = #[trigger] visit[j];
        &&& x == (ModeMachine { vm: x.vm, slots: x.slots, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (20+j) as usize, ..a.vm.frame })
        &&& x.slots == if j == 0 { a.slots } else { a.slots.update(5, a.vm.stack.last()) }
    }) by {
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5);
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_call(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize, steps: Seq<(Seq<u64>, u64)>,
) -> (out: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 3 }),
        a.vm.fuel == 499999742 && a.vm.stack == seq![expansion::lit(0)],
        a.slots.len() == 8 && a.slots[0].value == 1 && a.slots[3] == expansion::lit(0),
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        steps.len() == 15 && steps[0].1 == 499999741 && steps[1].1 == 499999740 && steps[2].1 == 499999739
            && steps[3].1 == 499999738 && steps[4].1 == 499999737 && steps[5].1 == 499999733,
    ensures ({
        let caller = out[5];
        let child = out[6];
        &&& out.len() == 7 && out[0] == a
        &&& forall |i: int| 0 <= i < 6 ==> #[trigger] mode_turn(fs, bytes, out[i], out[i+1], moved())
        &&& forall |i: int| 0 <= i < 6 ==> ({
            let b = #[trigger] out[i];
            &&& b == (ModeMachine { vm: b.vm, slots: b.slots, ..a })
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: (20+i) as usize, ..a.vm.frame })
            &&& b.slots == if i == 0 { a.slots } else { a.slots.update(5, expansion::lit(0)) }
        })
        &&& caller.vm.stack == seq![a.slots[0], expansion::lit(0), expansion::lit(0), expansion::lit(1)]
        &&& child.id == fields && child.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 })
        &&& child.vm.stack.len() == 0 && child.vm.fuel == 499999733
        &&& child.slots.len() == 7 && child.slots[0] == a.slots[0]
        &&& child.slots[1] == expansion::lit(0) && child.slots[2] == expansion::lit(0)
        &&& child.callers == a.callers.push(Waiting { id: parse, vm: caller.vm, slots: caller.slots })
        &&& child.heap == a.heap && child.segment == a.segment && child.files == a.files
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let fuel = Seq::new(5, |i: int| steps[i].1);
    let visit = ordinary_fields_argument_turns(fs, bytes, a, heaps, parse, line, fields, row, fuel);
    let caller = visit[5];
    let slots = crate::procedure_render::entry_slots(fs[fields as int], values(caller.vm.stack), 4);
    let (child, _) = ordinary_launch_tail_call(fs, bytes, caller, heaps, fields, steps[5].1 as usize, slots);
    let out = visit.push(child);
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, out[i], out[i+1], moved()) by {
        assert(out[i] == visit[i]);
        if i < 5 { assert(out[i+1] == visit[i+1]); }
        assert(out[5] == caller && out[6] == child);
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let x = #[trigger] out[i];
        &&& x == (ModeMachine { vm: x.vm, slots: x.slots, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (20+i) as usize, ..a.vm.frame })
        &&& x.slots == if i == 0 { a.slots } else { a.slots.update(5, expansion::lit(0)) }
    }) by {
        assert(out[i] == visit[i]);
    }
    out
}

#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_preface(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize, steps: Seq<(Seq<u64>, u64)>,
    heap: ModeHeap,
) -> (out: (Seq<ModeMachine>, Seq<ReplayHeap>))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 0, base: 0, depth: 4 }),
        a.vm.stack.len() == 0 && a.slots.len() == 7,
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
            && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap),
        heap.valid() && heap.balanced() && heap.kind() == 0,
        a.heap.text_effect(&heap, Seq::empty(), Ok(a.heap.size() as usize)),
        steps.len() >= 4 && steps[1].1 + 2 == a.vm.fuel && steps[2].1 + 3 == a.vm.fuel
            && steps[3].1 + 4 == a.vm.fuel,
    ensures ({
        let (visit, hs) = out;
        let b = visit[3];
        &&& visit.len() == 4 && visit[0] == a && hs.len() == heaps.len()+1 && hs.take(heaps.len() as int) == heaps
        &&& hs.last().valid() && hs.last().words() == heap.words() && crate::mode_heap::covered(&hs.last(), &heap)
        &&& heaps.last().added(&hs.last(), Seq::empty())
        &&& forall |i: int| 0 <= i < 3 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 4 ==> ({
            let p = #[trigger] visit[i];
            &&& p == (ModeMachine { vm: p.vm, heap: p.heap, slots: p.slots, ..a })
            &&& p.vm.frame == (crate::control::ReplayFrame { pc: i as usize, ..a.vm.frame })
            &&& p.heap == if i == 0 { a.heap } else { heap }
            &&& p.slots == if i < 2 { a.slots } else { a.slots.update(4, arg(a.heap.size() as u64)) }
        })
        &&& b.vm.fuel == steps[3].1 && b.vm.stack.len() == 0
        &&& visit[1].vm.stack == seq![arg(a.heap.size() as u64)] && visit[1].vm.fuel == steps[1].1
        &&& visit[2].vm.fuel == steps[2].1
        &&& b.slots[1] == a.slots[1] && b.slots[2] == a.slots[2]
        &&& b.slots[4] == arg(a.heap.size() as u64) && b.slots.len() == 7 && b.segment == a.segment
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let (opened, point) = ordinary_launch_tail_open(fs, bytes, a, heaps, heap, steps[1].1 as usize);
    let hs = point.heaps;
    let (stored, _) = ordinary_parse_init_store(fs, bytes, opened, hs, 4, steps[2].1 as usize);
    let looped = ordinary_parse_guard_loop(fs, bytes, stored, hs, steps[3].1 as usize);
    let visit = seq![a, opened, stored, looped];
    assert(hs.take(heaps.len() as int) =~= heaps);
    assert forall |i: int| 0 <= i < 3 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == opened && visit[2] == stored && visit[3] == looped);
    }
    assert forall |i: int| 0 <= i < 4 implies ({
        let p = #[trigger] visit[i];
        &&& p == (ModeMachine { vm: p.vm, heap: p.heap, slots: p.slots, ..a })
        &&& p.vm.frame == (crate::control::ReplayFrame { pc: i as usize, ..a.vm.frame })
        &&& p.heap == if i == 0 { a.heap } else { heap }
        &&& p.slots == if i < 2 { a.slots } else { a.slots.update(4, arg(a.heap.size() as u64)) }
    }) by {
        assert(visit[0] == a && visit[1] == opened && visit[2] == stored && visit[3] == looped);
    }
    (visit, hs)
}

#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_tail(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, caller: ModeMachine,
    parse: usize, line: usize, fields: usize, row: usize,
    steps: Seq<(Seq<u64>, u64)>, compared: ReplaySegment, next: ReplaySegment,
    equal: (Option<crate::scalar_closure::Seal>, expansion::Written),
    condition: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == fields && a.vm.frame == (crate::control::ReplayFrame { pc: 3, base: 0, depth: 4 }),
        a.vm.stack.len() == 0 && a.slots.len() == 7 && a.slots[1].value == a.slots[2].value,
        caller.id == parse && caller.vm.frame == (crate::control::ReplayFrame { pc: 25, base: 0, depth: 3 }),
        a.callers == caller.callers.push(Waiting { id: parse, vm: caller.vm, slots: caller.slots }),
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        steps.len() == 10 && steps[4].1 + 1 == a.vm.fuel && steps[5].1 + 2 == a.vm.fuel
            && steps[6].1 + 6 == a.vm.fuel && steps[6].0 == seq![1u64]
            && steps[7].1 + 7 == a.vm.fuel && steps[9].1 + 8 == a.vm.fuel,
        next.shaped(),
        expansion::transition(&a.segment, &compared,
            expansion::Expansion::Numeric(10, a.slots[1], a.slots[2]), Ok((equal.0, Some(equal.1)))),
        expansion::transition(&compared, &next, expansion::Expansion::Condition(equal.1.0),
            Ok((condition.0, Some(condition.1)))),
    ensures ({
        let b = out[7];
        &&& out.len() == 8 && out[0] == a
        &&& forall |i: int| 0 <= i < 7 ==> #[trigger] mode_turn(fs, bytes, out[i], out[i+1], moved())
        &&& forall |i: int| 0 <= i < 7 ==> ({
            let q = #[trigger] out[i];
            &&& q == (ModeMachine { vm: q.vm, segment: q.segment, ..a })
            &&& q.vm.frame == (crate::control::ReplayFrame {
                pc: (if i < 5 { 3+i } else { 78+i }) as usize, ..a.vm.frame })
        })
        &&& b == (ModeMachine { id: parse, slots: caller.slots, callers: caller.callers,
            vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..caller.vm.frame })
        &&& out[2].vm.stack == seq![a.slots[1], a.slots[2]]
        &&& out[3].segment == compared && out[4].segment == next
        &&& out[5].vm.fuel + 7 == a.vm.fuel
        &&& b.vm.stack == seq![a.slots[4]] && b.vm.fuel == steps[9].1 && b.segment.shaped()
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let (x, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 1, steps[4].1 as usize);
    let (y, _) = ordinary_launch_tail_get(fs, bytes, x, heaps, 2, steps[5].1 as usize);
    assert(y.vm.stack =~= seq![a.slots[1], a.slots[2]]);
    let e = ordinary_parse_recorded_numeric(fs, bytes, y, heaps, 10, steps[6], compared, equal);
    assert(e.vm.stack.last().value == 1);
    let f = ordinary_parse_recorded_if(fs, bytes, e, heaps, 9, steps[7].1 as usize, next, condition);
    let g = ordinary_line_break(fs, bytes, f, heaps, 83);
    let (h, _) = ordinary_launch_tail_get(fs, bytes, g, heaps, 4, steps[9].1 as usize);
    let (b, _) = ordinary_parse_resume(fs, bytes, h, heaps, caller);
    assert(b.vm.stack =~= seq![a.slots[4]]);
    let out = seq![a, x, y, e, f, g, h, b];
    assert forall |i: int| 0 <= i < 7 implies #[trigger] mode_turn(fs, bytes, out[i], out[i+1], moved()) by {
        assert(out[0] == a && out[1] == x && out[2] == y && out[3] == e && out[4] == f);
        assert(out[5] == g && out[6] == h && out[7] == b);
    }
    assert forall |i: int| 0 <= i < 7 implies ({
        let q = #[trigger] out[i];
        &&& q == (ModeMachine { vm: q.vm, segment: q.segment, ..a })
        &&& q.vm.frame == (crate::control::ReplayFrame {
            pc: (if i < 5 { 3+i } else { 78+i }) as usize, ..a.vm.frame })
    }) by {
        assert(out[0] == a && out[1] == x && out[2] == y && out[3] == e && out[4] == f);
        assert(out[5] == g && out[6] == h);
    }
    out
}

spec fn ordinary_zero_fields_pc(i: int) -> usize {
    if i < 164 { (i-138) as usize }
    else if i <= 171 { (i-164) as usize }
    else { (i-89) as usize }
}

#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_project_sites(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 175 && o.len() == 174 && ordinary_after_second_mode(fs, bytes, w, o, 5, 174),
        forall |i: int| 158 <= i < 174 ==> ({
            let q = #[trigger] w[i];
            &&& q.id == if i < 164 { parse } else { fields }
            &&& q.vm.frame.pc == ordinary_zero_fields_pc(i)
        }),
        forall |i: int| 164 <= i < 174 ==> (#[trigger] w[i]).callers == w[164].callers,
        w[164].callers == w[163].callers.push(Waiting { id: parse, vm: w[163].vm, slots: w[163].slots }),
    ensures guard_turns(fs, bytes, w, o, 158, 16),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    assert forall |i: int| 158 <= i < 174 implies ({
        let a = #[trigger] w[i];
        &&& turned(fs, bytes, w, o, i) && o[i] == moved()
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, a)
        &&& projected_buffer_growth(fs[a.id as int].code@[a.vm.frame.pc as int].kind, a.vm.stack) == 0
    }) by {
        ordinary_parse_turn_at(fs, bytes, w, o, i, 174);
        let a = w[i];
        assert(a.vm.frame.pc == ordinary_zero_fields_pc(i));
        if i == 173 {
            assert(a.callers.last() == (Waiting { id: parse, vm: w[163].vm, slots: w[163].slots }));
            assert(w[163].vm.frame.pc == 25);
        }
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_return(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, j: int,
)
    requires 0 <= j && j+11 < v.len() && vm_prefix(fs, bytes, v),
        v[j].active.kind(fs) is Call && v[j+10].active.kind(fs) == Kind::Finish,
        forall |i: int| j+1 <= i <= j+10 ==> (#[trigger] v[i]).callers == v[j+1].callers,
        v[j+11].callers.len() < v[j+1].callers.len(),
    ensures v[j].call(fs, v[j+1]) && v[j+10].resume(fs, v[j+11]),
        RowTrace::ordinary_shallower(v, j+1).index_of_first(true) == Some(10),
{
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+10);
    reveal(RowTrace::ordinary_shallower);
    let depths = RowTrace::ordinary_shallower(v, j+1);
    assert forall |k: int| 0 <= k < 10 implies !(#[trigger] depths[k]) by {
        assert(v[j+1+k].callers.len() == v[j+1].callers.len());
    }
    assert(depths[10]);
    depths.index_of_first_ensures(true);
    assert(depths.index_of_first(true) == Some(10));
}

#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_project(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
) -> (out: DrivePath)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 175 && o.len() == 174 && ordinary_after_second_mode(fs, bytes, w, o, 5, 174),
        path.v.len() == 159 && mode_zero_parse_prefix(fs, bytes, w.take(159), path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4),
        RowTrace::ordinary_shallower(path.v, 143).index_of_first(true) == Some(15),
        forall |i: int| 158 <= i < 174 ==> ({
            let q = #[trigger] w[i];
            &&& q.id == if i < 164 { parse } else { fields }
            &&& q.vm.frame.pc == ordinary_zero_fields_pc(i)
        }),
        forall |i: int| 164 <= i < 174 ==> (#[trigger] w[i]).callers == w[164].callers,
        w[164].callers == w[163].callers.push(Waiting { id: parse, vm: w[163].vm, slots: w[163].slots }),
        w[174].callers == w[163].callers,
    ensures ({
        let v = out.v;
        &&& out.start == path.start && out.budget == path.budget
        &&& v.len() == 175 && out.seg.len() == 175 && v.take(159) == path.v && out.seg.take(159) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, w, out) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& v[174] == w[174].launch_point(v[174].heaps) && out.seg[174] == w[174].segment
        &&& v[163].call(fs, v[164]) && v[173].resume(fs, v[174])
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
        &&& RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15)
        &&& RowTrace::ordinary_shallower(v, 164).index_of_first(true) == Some(10)
    }),
{
    ordinary_parse_keep_prefix(fs, bytes, w, path);
    ordinary_zero_fields_project_sites(fs, bytes, parse, line, fields, row, w, o);
    let out = mode_zero_parse_project_guard(fs, bytes, w, o, path, 16);
    let v = out.v;
    reveal(projected_launch);
    assert forall |i: int| 164 <= i < 174 implies (#[trigger] v[i]).callers == v[164].callers by {
        assert(v[i] == w[i].launch_point(v[i].heaps));
        assert(v[164] == w[164].launch_point(v[164].heaps));
    }
    assert(v[174].callers.len() < v[164].callers.len());
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    assert(v[163].active.kind(fs) == Kind::Call(fields) && v[173].active.kind(fs) == Kind::Finish);
    ordinary_zero_fields_return(fs, bytes, v, 163);
    keep_first_return(path.v, v, 122, 124);
    keep_first_return(path.v, v, 131, 135);
    keep_first_return(path.v, v, 143, 158);
    reveal(RowTrace::ordinary_operations);
    assert(RowTrace::ordinary_prefix(fs, bytes, v));
    out
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_zero_fields_finish(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    heap: ModeHeap, compared: ReplaySegment, next: ReplaySegment, written: (expansion::Written, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        w.len() == 159 && o.len() == 158 && ordinary_after_second_mode(fs, bytes, w, o, 5, 158),
        path.v.len() == 159 && mode_zero_parse_prefix(fs, bytes, w, path),
        RowTrace::ordinary_shallower(path.v, 122).index_of_first(true) == Some(2),
        RowTrace::ordinary_shallower(path.v, 131).index_of_first(true) == Some(4),
        RowTrace::ordinary_shallower(path.v, 143).index_of_first(true) == Some(15),
        ({
            let a = w[158];
            &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 20, base: 0, depth: 3 })
            &&& a.vm.fuel == 499999742 && a.vm.stack == seq![expansion::lit(0)]
            &&& a.slots.len() == 8 && a.slots[0].value == 1 && a.slots[3] == expansion::lit(0)
            &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.size() == 44 && a.segment.shaped()
            &&& heap.valid() && heap.balanced() && heap.kind() == 0
            &&& a.heap.text_effect(&heap, Seq::empty(), Ok(44))
            &&& a.segment.nodes().len() + 8 <= crate::audit_rules::K5_ROWS
            &&& expansion::emitted(&a.segment, &compared,
                expansion::Expansion::Numeric(10, expansion::lit(0), expansion::lit(0)), written.0)
            &&& expansion::emitted(&compared, &next, expansion::Expansion::Condition(written.0.0), written.1)
        }),
        steps.len() == 15 && steps[0].1 == 499999741 && steps[1].1 == 499999740 && steps[2].1 == 499999739
            && steps[3].1 == 499999738 && steps[4].1 == 499999737 && steps[5].1 == 499999733
            && steps[6].1 == 499999731 && steps[7].1 == 499999730 && steps[8].1 == 499999729
            && steps[9].1 == 499999728 && steps[10].1 == 499999727
            && steps[11] == (seq![1u64], 499999723u64) && steps[12].1 == 499999722 && steps[14].1 == 499999721,
    ensures ({
        let (turns, answers, extended) = out;
        let b = turns[174];
        let v = extended.v;
        &&& turns.len() == 175 && answers.len() == 174 && turns.take(159) == w && answers.take(158) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, 174)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended) && RowTrace::ordinary_prefix(fs, bytes, v)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == 175 && extended.seg.len() == 175 && v.take(159) == path.v && extended.seg.take(159) == path.seg
        &&& b.id == parse && b.vm.frame == (crate::control::ReplayFrame { pc: 26, base: 0, depth: 3 })
        &&& b.vm.stack == seq![expansion::lit(44)] && b.vm.fuel == 499999721
        &&& b.slots == w[158].slots.update(5, expansion::lit(0)) && b.callers == w[158].callers
        &&& b.heap == heap && b.segment == next && b.segment.shaped()
        &&& v[174] == b.launch_point(v[174].heaps) && v[174].heaps.last().words() == heap.words()
        &&& v[163].call(fs, v[164]) && v[173].resume(fs, v[174])
        &&& RowTrace::ordinary_shallower(v, 122).index_of_first(true) == Some(2)
        &&& RowTrace::ordinary_shallower(v, 131).index_of_first(true) == Some(4)
        &&& RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15)
        &&& RowTrace::ordinary_shallower(v, 164).index_of_first(true) == Some(10)
        &&& ParseLineCalls::at(v, 142) == (ParseLineCalls { line: 142, line_back: 158, fields: 163, fields_back: 174 })
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let phase = ordinary_zero_fields_call(fs, bytes, w[158], path.v.last().heaps, parse, line, fields, row, steps);
    let child_steps = steps.skip(5);
    let (preface, hs) = ordinary_zero_fields_preface(fs, bytes, phase[6], path.v.last().heaps,
        parse, line, fields, row, child_steps, heap);
    let start = phase[6].segment;
    let eq = expansion::Expansion::Numeric(10, expansion::lit(0), expansion::lit(0));
    let test = expansion::Expansion::Condition(written.0.0);
    assert(expansion::ready(&start, &start, expansion::cost(eq), Ok(None)));
    assert(expansion::transition(&start, &compared, eq, Ok((None, Some(written.0)))));
    assert(expansion::ready(&compared, &compared, expansion::cost(test), Ok(None)));
    assert(expansion::transition(&compared, &next, test, Ok((None, Some(written.1)))));
    let tail = ordinary_zero_fields_tail(fs, bytes, preface[3], hs, phase[5], parse, line, fields, row,
        child_steps, compared, next, (None, written.0), (None, written.1));
    let visit = phase + preface.skip(1) + tail.skip(1);
    assert forall |i: int| 0 <= i < 16 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i < 6 {
            assert(visit[i] == phase[i] && visit[i+1] == phase[i+1]);
            assert(mode_turn(fs, bytes, phase[i], phase[i+1], moved()));
        } else if i < 9 {
            assert(visit[i] == preface[i-6] && visit[i+1] == preface[i-5]);
            assert(mode_turn(fs, bytes, preface[i-6], preface[i-5], moved()));
        } else {
            assert(visit[i] == tail[i-9] && visit[i+1] == tail[i-8]);
            assert(mode_turn(fs, bytes, tail[i-9], tail[i-8], moved()));
        }
    }
    assert(w.last() == w[158]);
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    assert forall |i: int| 158 <= i < 174 implies ({
        let q = #[trigger] turns[i];
        &&& q.id == if i < 164 { parse } else { fields }
        &&& q.vm.frame.pc == ordinary_zero_fields_pc(i)
    }) by {
        assert(turns[i] == visit[i-158]);
        if i < 164 {
            assert(visit[i-158] == phase[i-158]);
        } else if i <= 167 {
            assert(visit[i-158] == preface[i-164]);
        } else {
            assert(visit[i-158] == tail[i-167]);
        }
    }
    assert(turns.subrange(158, 175)[5] == visit[5] && turns.subrange(158, 175)[6] == visit[6]);
    assert(turns.subrange(158, 175)[16] == visit[16]);
    assert(visit[5] == phase[5] && visit[6] == phase[6] && visit[16] == tail.skip(1)[6]);
    assert(tail.skip(1)[6] == tail[7]);
    assert(turns[163] == phase[5] && turns[164] == phase[6] && turns[174] == tail[7]);
    assert forall |i: int| 164 <= i < 174 implies (#[trigger] turns[i]).callers == turns[164].callers by {
        assert(turns.subrange(158, 175)[i-158] == visit[i-158]);
        assert(turns[i] == visit[i-158]);
        if i <= 167 {
            assert(visit[i-158] == preface[i-164]);
        } else {
            assert(visit[i-158] == tail[i-167]);
        }
    }
    let extended = ordinary_zero_fields_project(fs, bytes, parse, line, fields, row, turns, answers, path);
    ordinary_parse_path_heap(fs, bytes, turns, extended);
    assert(extended.v.last() == extended.v[174]);
    reveal(ParseLineCalls::at);
    (turns, answers, extended)
}

// Compose the actual zero-length fields call from the already loaded PC25.
#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_visit(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>,
    heap: ModeHeap, compared: ReplaySegment, next: ReplaySegment,
    equal: (Option<crate::scalar_closure::Seal>, expansion::Written),
    condition: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        ordinary_zero_fields_machine(a, parse),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            && crate::mode_heap::covered(&heaps.last(), &a.heap),
        ordinary_zero_fields_observation(a, steps, heap, compared, next, equal, condition),
    ensures ({
        let b = visit[11];
        let saved = a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots });
        &&& visit.len() == 12 && visit[0] == a
        &&& forall |i: int| 0 <= i < 11 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 1 <= i <= 10 ==> ({
            let x = #[trigger] visit[i];
            &&& x.id == fields && x.callers == saved
            &&& x.vm.frame.pc == (if i <= 8 { i-1 } else { i+74 })
        })
        &&& forall |i: int| 0 <= i < 11 ==> ({
            let x = #[trigger] visit[i];
            &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, x)
            &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
        })
        &&& visit[1].slots.take(4) == a.vm.stack && visit[1].vm.fuel == steps[0].1
        &&& visit[4].vm.fuel == steps[3].1 && visit[4].slots[4] == arg(a.heap.size() as u64)
        &&& visit[6].vm.stack == seq![a.vm.stack[1], a.vm.stack[2]]
        &&& visit[7].segment == compared && visit[8].segment == next
        &&& visit[9].vm.fuel + 7 == visit[4].vm.fuel
        &&& b == (ModeMachine { vm: b.vm, heap, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame })
        &&& b.vm.stack == seq![arg(a.heap.size() as u64)] && b.vm.fuel == steps[9].1
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let slots = crate::procedure_render::entry_slots(fs[fields as int], values(a.vm.stack), 4);
    let (child, _) = ordinary_launch_tail_call(fs, bytes, a, heaps, fields, steps[0].1 as usize, slots);
    assert(child.slots[1] == a.vm.stack[1] && child.slots[2] == a.vm.stack[2]);
    let (preface, hs) = ordinary_zero_fields_preface(fs, bytes, child, heaps, parse, line, fields, row,
        steps, heap);
    let tail = ordinary_zero_fields_tail(fs, bytes, preface[3], hs, a, parse, line, fields, row,
        steps, compared, next, equal, condition);
    let visit = seq![a] + preface + tail.skip(1);
    assert(visit[4] == preface[3] && visit[4] == tail[0]);
    assert forall |i: int| 0 <= i < 11 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i == 0 {
            assert(visit[0] == a && visit[1] == child);
        } else if i < 4 {
            assert(0 <= i-1 < 3);
            assert(visit[i] == preface[i-1] && visit[i+1] == preface[i]);
            assert(preface[(i-1)+1] == preface[i]);
            assert(mode_turn(fs, bytes, preface[i-1], preface[(i-1)+1], moved()));
        } else {
            assert(0 <= i-4 < 7);
            assert(visit[i] == tail[i-4] && visit[i+1] == tail[i-3]);
            assert(tail[(i-4)+1] == tail[i-3]);
            assert(mode_turn(fs, bytes, tail[i-4], tail[(i-4)+1], moved()));
        }
    }
    assert forall |i: int| 1 <= i <= 10 implies ({
        let x = #[trigger] visit[i];
        &&& x.id == fields
        &&& x.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
        &&& x.vm.frame.pc == (if i <= 8 { i-1 } else { i+74 })
    }) by {
        if i <= 4 {
            assert(visit[i] == preface[i-1]);
        } else {
            assert(visit[i] == tail[i-4]);
        }
    }
    assert forall |i: int| 0 <= i < 11 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        let x = visit[i];
        if i == 0 {
            assert(x == a);
        } else {
            assert(x.id == fields && x.vm.frame.pc == (if i <= 8 { i-1 } else { i+74 }));
            if i == 10 {
                assert(x.callers.last() == (Waiting { id: parse, vm: a.vm, slots: a.slots }));
            }
        }
    }
    assert(visit[1] == preface[0] && visit[4] == preface[3]);
    assert(visit[6] == tail[2] && visit[7] == tail[3] && visit[8] == tail[4]);
    assert(visit[9] == tail[5] && visit[11] == tail[7]);
    visit
}

pub(crate) open spec fn ordinary_fields_call_machine(a: ModeMachine, parse: usize) -> bool {
    &&& a.id == parse && a.vm.frame == (crate::control::ReplayFrame { pc: 25, base: 0, depth: 3 })
    &&& a.slots.len() == 8
    &&& a.vm.stack == seq![a.slots[0], a.slots[3], a.slots[5], expansion::lit(1)]
    &&& a.heap.valid() && a.heap.kind() == 0 && a.heap.size() <= crate::buffer_rules::HANDLE_LIMIT
    &&& a.segment.shaped()
}

pub(crate) open spec fn ordinary_zero_fields_machine(a: ModeMachine, parse: usize) -> bool {
    ordinary_fields_call_machine(a, parse) && a.slots[3].value == a.slots[5].value
}

pub(crate) open spec fn ordinary_nonempty_fields_machine(a: ModeMachine, parse: usize) -> bool {
    let source = a.slots[0].value;
    &&& ordinary_fields_call_machine(a, parse)
    &&& a.heap.handle(source as int) && !crate::buffer_rules::is_stream_spec(0, source)
    &&& a.slots[3].value < a.slots[5].value <= a.heap.words()[source as int]@.len() <= 524288
}

pub(crate) open spec fn ordinary_nonempty_fields_steps(a: ModeMachine, s: Seq<(Seq<u64>, u64)>) -> bool {
    &&& s.len() == 8
    &&& s[0].0.len() == 0 && s[0].1 + 4 == a.vm.fuel
    &&& s[1].0 == seq![a.heap.size() as u64] && s[1].1 + 6 == a.vm.fuel
    &&& s[2].0.len() == 0 && s[2].1 + 7 == a.vm.fuel
    &&& s[3].0.len() == 0 && s[3].1 + 8 == a.vm.fuel
    &&& s[4].0 == seq![a.slots[3].value] && s[4].1 + 9 == a.vm.fuel
    &&& s[5].0 == seq![a.slots[3].value, a.slots[5].value] && s[5].1 + 10 == a.vm.fuel
    &&& s[6].0 == seq![0u64] && s[6].1 + 14 == a.vm.fuel
    &&& s[7].0.len() == 0 && s[7].1 + 15 == a.vm.fuel
}

pub(crate) open spec fn ordinary_fields_head_record(
    a: ModeMachine, compared: ReplaySegment, next: ReplaySegment,
    eq: (Option<crate::scalar_closure::Seal>, expansion::Written),
    branch: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> bool {
    &&& next.shaped()
    &&& expansion::transition(&a.segment, &compared,
        expansion::Expansion::Numeric(10, a.vm.stack[1], a.vm.stack[2]), Ok((eq.0, Some(eq.1))))
    &&& expansion::transition(&compared, &next, expansion::Expansion::Condition(eq.1.0),
        Ok((branch.0, Some(branch.1))))
}

// Build the child on the actual call receipt and the allocated empty table.
#[verifier::spinoff_prover]
proof fn ordinary_nonempty_fields_visit(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, popped: Seq<u64>, steps: Seq<(Seq<u64>, u64)>,
    heap: ModeHeap, compared: ReplaySegment, next: ReplaySegment,
    eq: (Option<crate::scalar_closure::Seal>, expansion::Written),
    branch: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        ordinary_nonempty_fields_machine(a, parse), ordinary_nonempty_fields_steps(a, steps),
        popped == values(a.vm.stack),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            && crate::mode_heap::covered(&heaps.last(), &a.heap),
        heap.valid() && heap.balanced() && heap.kind() == 0,
        a.heap.text_effect(&heap, Seq::empty(), Ok(a.heap.size() as usize)),
        ordinary_fields_head_record(a, compared, next, eq, branch),
    ensures ({
        let b = visit[8];
        let saved = a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots });
        &&& visit.len() == 9 && visit[0] == a
        &&& forall |i: int| 0 <= i < 8 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 1 <= i <= 8 ==> ({
            let x = #[trigger] visit[i];
            &&& x.id == fields && x.callers == saved && x.files == a.files
            &&& x.vm.frame == (crate::control::ReplayFrame {
                pc: (if i == 8 { 9int } else { i-1 }) as usize, base: 0, depth: 4 })
            &&& x.vm.fuel == steps[i-1].1
        })
        &&& visit[1].slots.take(4) == a.vm.stack && visit[1].vm.stack.len() == 0
        &&& visit[2].vm.stack == seq![arg(a.heap.size() as u64)]
        &&& visit[4].slots[4] == arg(a.heap.size() as u64) && visit[4].vm.stack.len() == 0
        &&& visit[6].vm.stack == seq![a.vm.stack[1], a.vm.stack[2]]
        &&& visit[6].segment == a.segment && visit[7].segment == compared && b.segment == next
        &&& b.slots.len() == 7 && b.slots.take(4) == a.vm.stack
        &&& b.slots[4] == arg(a.heap.size() as u64)
        &&& b.vm.stack.len() == 0 && b.heap == heap
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let args = crate::procedure_render::entry_slots(fs[fields as int], popped, 4);
    let (child, _) = ordinary_launch_tail_call(fs, bytes, a, heaps, fields, steps[0].1 as usize, args);
    let (preface, hs) = ordinary_zero_fields_preface(fs, bytes, child, heaps, parse, line, fields, row, steps, heap);
    let head = preface[3];
    let (lhs, _) = ordinary_launch_tail_get(fs, bytes, head, hs, 1, steps[4].1 as usize);
    let (rhs, _) = ordinary_launch_tail_get(fs, bytes, lhs, hs, 2, steps[5].1 as usize);
    assert(rhs.vm.stack =~= seq![a.vm.stack[1], a.vm.stack[2]]);
    let checked = ordinary_parse_recorded_numeric(fs, bytes, rhs, hs, 10, steps[6], compared, eq);
    assert(checked.vm.stack.last().value == 0);
    let next_head = ordinary_parse_recorded_if(fs, bytes, checked, hs, 9, steps[7].1 as usize, next, branch);
    let visit = seq![a] + preface + seq![lhs, rhs, checked, next_head];
    assert(visit[0] == a && visit[1] == child && visit[4] == head);
    assert(visit[5] == lhs && visit[6] == rhs && visit[7] == checked && visit[8] == next_head);
    assert forall |i: int| 0 <= i < 8 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if 1 <= i < 4 {
            assert(0 <= i-1 < 3);
            assert(visit[i] == preface[i-1] && visit[i+1] == preface[(i-1)+1]);
            assert(mode_turn(fs, bytes, preface[i-1], preface[(i-1)+1], moved()));
        } else {
            assert(i == 0 || i == 4 || i == 5 || i == 6 || i == 7);
        }
    }
    assert forall |i: int| 1 <= i <= 8 implies ({
        let x = #[trigger] visit[i];
        &&& x.id == fields && x.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
        &&& x.files == a.files
        &&& x.vm.frame == (crate::control::ReplayFrame {
            pc: (if i == 8 { 9int } else { i-1 }) as usize, base: 0, depth: 4 })
        &&& x.vm.fuel == steps[i-1].1
    }) by {
        if i <= 4 {
            assert(visit[i] == preface[i-1]);
            assert(i == 1 || i == 2 || i == 3 || i == 4);
        } else {
            assert(i == 5 || i == 6 || i == 7 || i == 8);
        }
    }
    assert(next_head.slots.take(4) =~= child.slots.take(4));
    visit
}

pub(crate) open spec fn ordinary_zero_fields_observation(
    a: ModeMachine, steps: Seq<(Seq<u64>, u64)>, heap: ModeHeap,
    compared: ReplaySegment, next: ReplaySegment,
    equal: (Option<crate::scalar_closure::Seal>, expansion::Written),
    condition: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> bool {
    &&& steps.len() == 10 && steps[0].1 + 4 == a.vm.fuel
    &&& steps[1].1 + 6 == a.vm.fuel && steps[2].1 + 7 == a.vm.fuel && steps[3].1 + 8 == a.vm.fuel
    &&& steps[4].1 + 9 == a.vm.fuel && steps[5].1 + 10 == a.vm.fuel
    &&& steps[6].1 + 14 == a.vm.fuel && steps[6].0 == seq![1u64]
    &&& steps[7].1 + 15 == a.vm.fuel && steps[9].1 + 16 == a.vm.fuel
    &&& heap.valid() && heap.balanced() && heap.kind() == 0 && next.shaped()
    &&& a.heap.text_effect(&heap, Seq::empty(), Ok(a.heap.size() as usize))
    &&& expansion::transition(&a.segment, &compared,
        expansion::Expansion::Numeric(10, a.vm.stack[1], a.vm.stack[2]), Ok((equal.0, Some(equal.1))))
    &&& expansion::transition(&compared, &next, expansion::Expansion::Condition(equal.1.0),
        Ok((condition.0, Some(condition.1))))
}

// Read back the first return and exact operands from the projected visit.
#[verifier::spinoff_prover]
proof fn ordinary_zero_fields_project_visit(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, fields: usize,
    turns: Seq<ModeMachine>, path: DrivePath, j: int, visit: Seq<ModeMachine>,
)
    requires mode_zero_parse_prefix(fs, bytes, turns, path),
        120 <= j && j+12 == turns.len() && turns.len() == path.v.len(),
        visit.len() == 12 && turns.subrange(j, turns.len() as int) == visit,
        ({
            let a = visit[0];
            let b = visit[11];
            &&& a.id == parse && a.vm.frame.pc == 25
            &&& b.callers == a.callers
            &&& fields < parse < fs.len() && 25 < fs[parse as int].code@.len()
            &&& fs[parse as int].code@[25].kind == Kind::Call(fields)
            &&& 84 < fs[fields as int].code@.len() && fs[fields as int].code@[84].kind == Kind::Finish
            &&& forall |i: int| 1 <= i <= 10 ==> ({
                let x = #[trigger] visit[i];
                &&& x.id == fields && x.vm.frame.pc == (if i <= 8 { i-1 } else { i+74 })
                &&& x.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
            })
        }),
    ensures ({
        let v = path.v;
        &&& v[j].call(fs, v[j+1]) && v[j+10].resume(fs, v[j+11])
        &&& RowTrace::ordinary_shallower(v, j+1).index_of_first(true) == Some(10)
        &&& v[j+1].active.id == fields && v[j+1].active.slots == visit[1].slots
        &&& v[j+10].callers == v[j].callers.push(v[j].active)
        &&& v[j+11].callers == v[j].callers
        &&& v[j+4].active.vm.frame.pc == 3 && v[j+9].active.vm.frame.pc == 83
        &&& v[j+4].active.vm.fuel == visit[4].vm.fuel && v[j+9].active.vm.fuel == visit[9].vm.fuel
        &&& v[j+6].active.vm.stack == visit[6].vm.stack
        &&& path.seg[j+7] == visit[7].segment && path.seg[j+8] == visit[8].segment
        &&& path.seg.last() == visit[11].segment
    }),
{
    let v = path.v;
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    assert forall |i: int| j <= i <= j+11 implies (#[trigger] v[i]) == visit[i-j].launch_point(v[i].heaps) by {
        assert(turns[i] == visit[i-j]);
    }
    assert forall |i: int| j+1 <= i <= j+10 implies (#[trigger] v[i]).callers == v[j+1].callers by {
        assert(visit[i-j].callers == visit[1].callers);
    }
    assert(v[j].active.kind(fs) == Kind::Call(fields) && v[j+10].active.kind(fs) == Kind::Finish);
    assert(v[j+11].callers == v[j].callers);
    assert(v[j+11].callers.len() < v[j+1].callers.len());
    ordinary_zero_fields_return(fs, bytes, v, j);
    assert(v[j+1].callers == v[j].callers.push(v[j].active));
    assert(v[j+10].callers == v[j+1].callers);
    assert(v[j+1].active.id == fields && v[j+1].active.slots == visit[1].slots);
    assert(v[j+4].active.vm.frame.pc == 3 && v[j+9].active.vm.frame.pc == 83);
    assert(v[j+4].active.vm.fuel == visit[4].vm.fuel && v[j+9].active.vm.fuel == visit[9].vm.fuel);
    assert(v[j+6].active.vm.stack == visit[6].vm.stack);
    assert(turns[j+7] == visit[7] && turns[j+8] == visit[8] && turns[j+11] == visit[11]);
    ordinary_line_project_record_at(fs, bytes, turns, path, j+7);
    ordinary_line_project_record_at(fs, bytes, turns, path, j+8);
    ordinary_line_project_record_at(fs, bytes, turns, path, j+11);
    assert(path.seg.last() == path.seg[j+11]);
}

// Project the fields body without fixing an index in the enclosing ordinary trace.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_zero_fields_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    heap: ModeHeap, compared: ReplaySegment, next: ReplaySegment,
    equal: (Option<crate::scalar_closure::Seal>, expansion::Written),
    condition: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path), ordinary_zero_fields_machine(w.last(), parse),
        ordinary_zero_fields_observation(w.last(), steps, heap, compared, next, equal, condition),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        let j = w.len()-1;
        &&& turns.len() == w.len()+11 && answers.len() == o.len()+11
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& b == (ModeMachine { vm: b.vm, heap, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..a.vm.frame })
        &&& b.vm.stack == seq![expansion::lit(a.heap.size() as u64)] && b.vm.fuel == steps[9].1
        &&& v[j].call(fs, v[j+1]) && v[j+10].resume(fs, v[j+11])
        &&& RowTrace::ordinary_shallower(v, j+1).index_of_first(true) == Some(10)
        &&& v[j+1].active.slots.take(4) == a.vm.stack && v[j+1].active.id == fields
        &&& v[j+10].callers == v[j].callers.push(v[j].active)
        &&& v[j+11].callers == v[j].callers
        &&& v[j+4].active.vm.frame.pc == 3 && v[j+9].active.vm.frame.pc == 83
        &&& v[j+9].active.vm.fuel + 7 == v[j+4].active.vm.fuel
        &&& v[j+6].active.vm.stack == seq![a.vm.stack[1], a.vm.stack[2]]
        &&& extended.seg[j+7] == compared && extended.seg[j+8] == next && extended.seg.last() == next
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let j = w.len()-1;
    let a = w.last();
    let visit = ordinary_zero_fields_visit(fs, bytes, parse, line, fields, row, a, path.v.last().heaps,
        steps, heap, compared, next, equal, condition);
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    ordinary_zero_fields_project_visit(fs, bytes, parse, fields, turns, extended, j, visit);
    assert(turns.last() == visit[11]);
    (turns, answers, extended)
}

// Bind the empty fields scan to the two observed first returns at this line.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_zero_fields_scan_at(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, line: usize, fields: usize, row: usize,
    source: Seq<u8>, cursor: int, line_call: int, line_back: int,
) -> (out: (FieldTrace, FieldScan))
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        0 <= cursor < source.len() <= 524288 && source[cursor] == 10,
        120 <= line_call && line_call+2 < line_back && path.v.len() == line_back+17,
        ({
            let v = path.v;
            let parse = v[line_call].active.id;
            let start = v[line_call-2];
            let j = line_back+5;
            &&& field_sites(fs, parse, line, fields, row) && valid_program(fs, PRIMITIVES@)
            &&& start.active.id == parse && start.active.vm.frame.pc == 17
            &&& start.active.vm.stack.len() == start.active.vm.frame.base && start.active.slots.len() == 8
            &&& start.heaps.len() > 0 && token_bytes(&start.heaps.last(), start.active.slots[0].value, source)
            &&& start.active.slots[3].value == cursor
            &&& v[line_call].active.vm.frame.pc == 19
            &&& RowTrace::ordinary_shallower(v, line_call+1).index_of_first(true) == Some(line_back-line_call-1)
            &&& v[line_back].callers.len() <= v[line_call].callers.len()
            &&& v[j].active.id == parse && v[j].active.vm.frame.pc == 25
            &&& RowTrace::ordinary_shallower(v, j+1).index_of_first(true) == Some(10)
            &&& v[j+11].callers.len() <= v[j].callers.len()
    }),
    ensures ({
        let (run, scan) = out;
        let v = path.v;
        let j = line_back+5;
        let calls = ParseLineCalls::at(v, line_call);
        let start = v[line_call-2];
        let handle = v[j+2].active.vm.stack.last().value;
        &&& calls == (ParseLineCalls { line: line_call, line_back, fields: j, fields_back: j+11 })
        &&& calls.actual(fs, v, line, fields, j+11)
        &&& run.stop == cursor && run.line_visits == 1 && run.field_ticks(cursor) == 7
        &&& run.log == seq![] && run.ids == seq![] && run.outer_visits() == 1
        &&& scan.words == seq![] && scan.tail is Some
        &&& calls.child_scan(fs, v, line, fields, run, scan)
        &&& front_execution(fs, line, fields, source, cursor, start.active.slots[0].value, handle,
            &start.heaps.last(), run)
        &&& v[j+11].active.vm.frame.pc == 26 && v[j+11].active.vm.stack.last().value == handle
        &&& v[j+11].active.vm.fuel + 16 == v[j].active.vm.fuel
        &&& v[j+11].active.vm.fuel + 47 == v[line_call].active.vm.fuel
        &&& field_table(&v[j+11].heaps.last(), start.active.slots[0].value, handle, source, cursor, cursor, 0)
        &&& parse_skips_line(source, cursor)
    }),
{
    reveal(mode_zero_parse_prefix);
    let v = path.v;
    let parse = v[line_call].active.id;
    let j = line_back+5;
    let k = j+11;
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    ordinary_line_lf_code(fs, parse, line, fields, row);
    assert(v[line_call].active.kind(fs) == Kind::Call(line) && v[j].active.kind(fs) == Kind::Call(fields));
    let m = RowTrace::ordinary_walk_call_return(fs, bytes, v, line_call, line_back);
    let back = RowTrace::ordinary_walk_call_return(fs, bytes, v, j, k);
    assert(m == line_back && back == k);
    let exit = v[k-1];
    assert(matches!(exit.active.kind(fs), Kind::Return | Kind::Finish)) by {
        assert(exit.resume(fs, v[k]));
    }
    let calls = ParseLineCalls::at(v, line_call);
    reveal(ParseLineCalls::at);
    assert(calls == (ParseLineCalls { line: line_call, line_back, fields: j, fields_back: k }));
    assert(v[line_call+1].active.id == line && v[j+1].active.id == fields);
    let setup = RowTrace::ordinary_walk_field_setup(fs, bytes, v, line_back, k-1);
    assert(setup == calls.field_setup(v));
    assert(calls.actual(fs, v, line, fields, k));
    extent(source, cursor, source.len() as int, Scan::Line);
    assert(line_limit(source, cursor) == cursor);
    let (run, scan) = calls.ordinary_walk_zero_fields(fs, bytes, path, line, fields, row, source, cursor);
    reveal(line_progress::line_price);
    (run, scan)
}

// Recover the original call and allocation from the appended eight states.
#[verifier::spinoff_prover]
proof fn ordinary_nonempty_fields_project(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, fields: usize,
    turns: Seq<ModeMachine>, path: DrivePath, j: int, visit: Seq<ModeMachine>,
)
    requires mode_zero_parse_prefix(fs, bytes, turns, path),
        120 <= j && j+9 == turns.len() == path.v.len(),
        visit.len() == 9 && turns.subrange(j, turns.len() as int) == visit,
        path.v[j].heaps.len() > 0 && path.v[j].heaps.last().valid(),
        ({
            let a = visit[0];
            &&& a.id == parse && a.vm.frame.pc == 25
            &&& fields < parse < fs.len() && 25 < fs[parse as int].code@.len()
            &&& fs[parse as int].code@[25].kind == Kind::Call(fields)
            &&& ({
                let c = fs[fields as int].code@;
                &&& c.len() == 85 && c[0].kind == Kind::Op(12)
                &&& c[1].kind == Kind::Local(Local::Set(4)) && c[2].kind == Kind::Loop
                &&& c[3].kind == Kind::Local(Local::Get(1)) && c[4].kind == Kind::Local(Local::Get(2))
                &&& c[5].kind == Kind::Op(10) && c[6].kind == Kind::If(9)
            })
            &&& forall |i: int| 1 <= i <= 8 ==> ({
                let x = #[trigger] visit[i];
                &&& x.id == fields && x.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
                &&& x.vm.frame.pc == (if i == 8 { 9int } else { i-1 })
            })
        }),
    ensures ({
        let v = path.v;
        let s = path.seg;
        &&& v[j].call(fs, v[j+1])
        &&& v[j+1].active.slots == visit[1].slots && v[j+1].active.id == fields
        &&& v[j+2].heaps == v[j].heaps.push(v[j+2].heaps.last())
        &&& v[j].heaps.last().added(&v[j+2].heaps.last(), Seq::empty())
        &&& v.last().heaps == v[j+2].heaps
        &&& v.last().callers == v[j].callers.push(v[j].active)
        &&& v[j+4].active.vm == visit[4].vm && v[j+4].active.slots == visit[4].slots
        &&& v[j+6].active.vm.stack == visit[6].vm.stack
        &&& s[j+6] == visit[6].segment && s[j+7] == visit[7].segment && s.last() == visit[8].segment
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+6], v[j+7], s[j+6], s[j+7])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+7], v[j+8], s[j+7], s[j+8])
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let v = path.v;
    let end = j+8;
    assert(v.last() == v[end] && turns.last() == visit[8]);
    assert forall |i: int| j <= i <= end implies (#[trigger] v[i]) == visit[i-j].launch_point(v[i].heaps) by {
        assert(turns[i] == visit[i-j]);
    }
    assert(v[j].active.kind(fs) == Kind::Call(fields));
    ordinary_parse_guard_edge(fs, bytes, v, j);
    ordinary_parse_guard_edge(fs, bytes, v, j+1);
    assert(v[j].call(fs, v[j+1]));
    let child = v[j+1];
    let opened = v[j+2];
    assert(child.heaps == v[j].heaps);
    assert(child.active.kind(fs) == Kind::Op(12));
    child.launch_vm_data(fs, bytes, opened);
    let ready = child.dispatch_input(fs, opened);
    assert(child.moved(fs, bytes, opened, ready));
    child.allocate_word(fs, bytes, opened, ready);
    assert forall |i: int| j+2 <= i < end implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(visit[i-j].id == fields && visit[i-j].vm.frame.pc == i-j-1);
        assert(i-j == 2 || i-j == 3 || i-j == 4 || i-j == 5 || i-j == 6 || i-j == 7);
    }
    ordinary_parse_count_history(fs, bytes, v, j+2, end);
    let k = j+6;
    ordinary_line_project_record_at(fs, bytes, turns, path, k);
    ordinary_line_project_record_at(fs, bytes, turns, path, k+1);
    ordinary_line_project_record_at(fs, bytes, turns, path, end);
    let s = path.seg;
    assert(s.last() == s[end]);
    assert(RowTrace::ordinary_operation(fs, bytes, v[k], v[k+1], s[k], s[k+1]));
    let k = k+1;
    assert(k+1 == end);
    assert(RowTrace::ordinary_operation(fs, bytes, v[k], v[k+1], s[k], s[k+1]));
}

#[verifier::spinoff_prover]
proof fn ordinary_nonempty_fields_callers(
    turns: Seq<ModeMachine>, visit: Seq<ModeMachine>, j: int, saved: Seq<Waiting>,
)
    requires 0 <= j && j+9 == turns.len(), visit.len() == 9,
        turns.subrange(j, turns.len() as int) == visit,
        forall |i: int| 1 <= i <= 8 ==> (#[trigger] visit[i]).callers == saved,
    ensures turns.last().callers == saved,
        forall |i: int| j < i < turns.len() ==> (#[trigger] turns[i]).callers == saved,
{
    assert(turns.last() == turns[j+8] && turns[j+8] == visit[8]);
    assert forall |i: int| j < i < turns.len() implies (#[trigger] turns[i]).callers == saved by {
        assert(turns[i] == visit[i-j]);
    }
}

// Add the fields call and its first nonempty guard to the same ordinary prefix.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_nonempty_fields_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, popped: Seq<u64>, steps: Seq<(Seq<u64>, u64)>,
    heap: ModeHeap, compared: ReplaySegment, next: ReplaySegment,
    eq: (Option<crate::scalar_closure::Seal>, expansion::Written),
    branch: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_nonempty_fields_machine(w.last(), parse), ordinary_nonempty_fields_steps(w.last(), steps),
        popped == values(w.last().vm.stack),
        heap.valid() && heap.balanced() && heap.kind() == 0,
        w.last().heap.text_effect(&heap, Seq::empty(), Ok(w.last().heap.size() as usize)),
        ordinary_fields_head_record(w.last(), compared, next, eq, branch),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        let s = extended.seg;
        &&& turns.len() == w.len()+8 && answers.len() == o.len()+8
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && s.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && s.take(w.len() as int) == path.seg
        &&& v[j].call(fs, v[j+1]) && v[j+1].active.slots.take(4) == a.vm.stack
        &&& v[j+2].heaps == path.v.last().heaps.push(v[j+2].heaps.last())
        &&& path.v.last().heaps.last().added(&v[j+2].heaps.last(), Seq::empty())
        &&& v.last().heaps == v[j+2].heaps && v.last().callers == v[j].callers.push(v[j].active)
        &&& v[j+4].active.vm.frame.pc == 3 && v[j+4].active.slots[4] == expansion::lit(a.heap.size() as u64)
        &&& b.vm.fuel + 7 == v[j+4].active.vm.fuel
        &&& v[j+6].active.vm.stack == seq![a.vm.stack[1], a.vm.stack[2]]
        &&& s[j+6] == a.segment && s[j+7] == compared && s.last() == next
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+6], v[j+7], s[j+6], s[j+7])
        &&& RowTrace::ordinary_operation(fs, bytes, v[j+7], v[j+8], s[j+7], s[j+8])
        &&& b.callers == a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots })
        &&& forall |i: int| j < i < turns.len() ==> (#[trigger] turns[i]).callers == b.callers
        &&& ordinary_field_read_start(b, fields)
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 9, base: 0, depth: 4 })
        &&& b.vm.fuel == steps[7].1 && b.vm.fuel + 15 == a.vm.fuel && b.vm.stack.len() == 0
        &&& b.slots.take(4) == a.vm.stack && b.slots[4] == expansion::lit(a.heap.size() as u64)
        &&& b.heap == heap && b.segment == next && b.files == a.files
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let j = w.len()-1;
    let a = w.last();
    let visit = ordinary_nonempty_fields_visit(fs, bytes, parse, line, fields, row, a, path.v.last().heaps,
        popped, steps, heap, compared, next, eq, branch);
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    assert forall |i: int| 0 <= i < 8 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        if i == 0 { assert(visit[i] == a); }
        else { assert(visit[i].id == fields && visit[i].vm.frame.pc == i-1); }
    }
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_line_visit_sites(fs, bytes, turns, answers, visit, j);
    let extended = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, 8);
    assert(extended.v[j] == path.v.last());
    ordinary_nonempty_fields_project(fs, bytes, parse, fields, turns, extended, j, visit);
    assert(turns.last() == visit[8]);
    let saved = a.callers.push(Waiting { id: a.id, vm: a.vm, slots: a.slots });
    ordinary_nonempty_fields_callers(turns, visit, j, saved);
    let b = turns.last();
    assert(b.slots[0] == a.vm.stack[0] && b.slots[1] == a.vm.stack[1]
        && b.slots[2] == a.vm.stack[2] && b.slots[3] == a.vm.stack[3]);
    let source = b.slots[0].value;
    let empty = Seq::<u8>::empty();
    assert(a.heap.opened(&heap, Seq::new(empty.len(), |i: int| empty[i] as u64)));
    assert(heap.words()[source as int] == a.heap.words()[source as int]);
    assert(ordinary_field_read_start(b, fields));
    (turns, answers, extended)
}

pub(crate) open spec fn ordinary_fields_resume_start(
    w: Seq<ModeMachine>, path: DrivePath, call: int, parse: usize, fields: usize, table: ReplayWord,
) -> bool {
    let a = w.last();
    let caller = w[call];
    &&& 120 <= call && call+4 < w.len() == path.v.len()
    &&& caller.id == parse && caller.vm.frame == (crate::control::ReplayFrame { pc: 25, base: 0, depth: 3 })
    &&& path.v[call+4].active.vm.frame.pc == 3
    &&& path.v[call+4].active.slots[4] == table
    &&& a.id == fields && a.vm.frame.pc == 83 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
    &&& a.slots.len() == 7 && a.slots[4] == table && a.heap.handle(table.value as int)
    &&& a.callers == caller.callers.push(Waiting { id: parse, vm: caller.vm, slots: caller.slots })
    &&& forall |i: int| call+1 <= i < w.len() ==> (#[trigger] w[i]).callers.len() > caller.callers.len()
}

// Prove the depth premise of ordinary_fields_resume_start from the
// original call and its waiting caller at the end of the field visits.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_fields_resume_wait(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    call: int, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        mode_zero_parse_prefix(fs, bytes, w, path), w.len() == path.v.len(),
        120 <= call && call+1 < w.len(),
        w[call].id == parse && w[call].vm.frame.pc == 25,
        w.last().id == fields && w.last().vm.frame.pc == 83,
        w.last().callers == w[call].callers.push(
            Waiting { id: parse, vm: w[call].vm, slots: w[call].slots }),
    ensures forall |j: int| call+1 <= j < w.len() ==>
        (#[trigger] w[j]).callers.len() > w[call].callers.len(),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    reveal(Waiting::launch_frame);
    let v = path.v;
    let end = v.len()-1;
    let caller = v[call];
    assert(caller == w[call].launch_point(caller.heaps));
    assert(v[end] == w.last().launch_point(v[end].heaps));
    assert(v[end].callers =~= caller.callers.push(caller.active));
    assert(caller.active.kind(fs) == Kind::Call(fields));
    RowTrace::launch_vm_step(fs, bytes, v, call);
    assert(caller.call(fs, v[call+1]));
    assert(caller.active.vm_ticks(fs) == 4);
    RowTrace::ordinary_call_wait(fs, bytes, v, call, call+1, end);
    assert forall |j: int| call+1 <= j < w.len() implies
        (#[trigger] w[j]).callers.len() > w[call].callers.len() by {
        assert(v[j] == w[j].launch_point(v[j].heaps));
        assert(v[j].callers.len() > caller.callers.len());
    }
}

// The first return to the original parse frame can follow nested field calls.
#[verifier::spinoff_prover]
proof fn ordinary_fields_resume_first(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    call: int, parse: usize, fields: usize,
)
    requires mode_zero_parse_prefix(fs, bytes, w, path), path.v.len() == w.len(),
        120 <= call && call+4 < w.len()-2,
        parse < fs.len() && 26 < fs[parse as int].code@.len() <= usize::MAX,
        fs[parse as int].code@[25].kind == Kind::Call(fields),
        w[call].id == parse && w[call].vm.frame.pc == 25,
        w.last().callers == w[call].callers,
        forall |i: int| call+1 <= i < w.len()-1 ==> (#[trigger] w[i]).callers.len() > w[call].callers.len(),
    ensures ({
        let v = path.v;
        let last = v.len()-1;
        &&& v[call].call(fs, v[call+1])
        &&& v[last-1].resume(fs, v[last])
        &&& v[last-1].callers == v[call].callers.push(v[call].active)
        &&& v.last().callers == v[call].callers && v.last().active.slots == v[call].active.slots
        &&& RowTrace::ordinary_shallower(v, call+1).index_of_first(true) == Some(last-call-1)
    }),
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = path.v;
    let last = v.len()-1;
    assert(v[call] == w[call].launch_point(v[call].heaps));
    assert(v[call].active.kind(fs) == Kind::Call(fields));
    assert(w[last] == w.last() && v[last] == v.last());
    assert(v[last].callers =~= v[call].callers);
    let back = RowTrace::ordinary_walk_call_return(fs, bytes, v, call, last);
    assert(back == last) by {
        if back < last {
            assert(v[back] == w[back].launch_point(v[back].heaps));
            assert(v[back].callers.len() == w[back].callers.len());
            assert(v[call].callers.len() == w[call].callers.len());
        }
    }
}

// Consume the physical Get4 result. Finish changes the frame at the same fuel.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_fields_resume_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, call: int, table: ReplayWord,
    measured: (Seq<u64>, u64),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_fields_resume_start(w, path, call, parse, fields, table),
        measured.0 == seq![table.value] && measured.1 + 1 == w.last().vm.fuel,
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let caller = w[call];
        let b = turns.last();
        let v = extended.v;
        let s = extended.seg;
        &&& turns.len() == w.len()+2 && answers.len() == o.len()+2
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && s.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && s.take(w.len() as int) == path.seg
        &&& turns[j+1] == (ModeMachine { vm: turns[j+1].vm, ..a })
        &&& turns[j+1].vm.frame == (crate::control::ReplayFrame { pc: 84, ..a.vm.frame })
        &&& turns[j+1].vm.stack == seq![table] && turns[j+1].vm.fuel == measured.1
        &&& b == (ModeMachine { id: parse, slots: caller.slots, callers: caller.callers, vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 26, ..caller.vm.frame })
        &&& b.vm.stack == seq![path.v[call+4].active.slots[4]] && b.vm.stack == seq![table] && b.vm.fuel == measured.1
        &&& v[call].call(fs, v[call+1]) && v[j+1].resume(fs, v[j+2])
        &&& v[j+1].callers == v[call].callers.push(v[call].active)
        &&& v.last().callers == v[call].callers && v.last().active.slots == v[call].active.slots
        &&& RowTrace::ordinary_shallower(v, call+1).index_of_first(true) == Some(j+1-call)
        &&& v[j+1].heaps == path.v.last().heaps && v.last().heaps == path.v.last().heaps
        &&& s[j+1] == a.segment && s.last() == a.segment
    }),
{
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let caller = w[call];
    let heaps = path.v.last().heaps;
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 4, measured.1 as usize);
    let (b, _) = ordinary_parse_resume(fs, bytes, loaded, heaps, caller);
    let visit = seq![a, loaded, b];
    assert forall |i: int| 0 <= i < 2 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == loaded && visit[2] == b);
    }
    assert forall |i: int| 0 <= i < 2 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(visit[0] == a && visit[1] == loaded);
    }
    assert forall |i: int| 0 <= i < 2 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(visit[0] == a && visit[1] == loaded);
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let j = w.len()-1;
    assert(turns[j+1] == loaded && turns[j+2] == b && turns.last() == b);
    assert forall |i: int| call+1 <= i < turns.len()-1 implies
        (#[trigger] turns[i]).callers.len() > turns[call].callers.len() by {
        assert(turns[call] == caller);
        if i < w.len() { assert(turns[i] == w[i]); }
        else { assert(i == j+1 && turns[i] == loaded); }
    }
    ordinary_fields_resume_first(fs, bytes, turns, extended, call, parse, fields);
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let v = extended.v;
    assert(v[j] == path.v.last());
    assert(v[j+1] == loaded.launch_point(v[j+1].heaps));
    assert(v[j].active.kind(fs) == Kind::Local(Local::Get(4)));
    assert(v[j+1].active.kind(fs) == Kind::Finish);
    assert forall |i: int| j <= i < j+2 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(i == j || i == j+1);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+1);
    ordinary_parse_count_history(fs, bytes, extended.v, j, j+2);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+1);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    assert(extended.seg.last() == extended.seg[j+2]);
    (turns, answers, extended)
}

// Consume the original two first returns. The byte sequence is bound
// at the caller before either child, not recovered from a later table.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_zero_fields_scan(
    fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, line: usize, fields: usize, row: usize, source: Seq<u8>,
) -> (out: (FieldTrace, FieldScan))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        path.v.len() == 175 && path.seg.len() == 175, 0 < source.len() <= 524288 && source[0] == 10,
        field_sites(fs, path.v[142].active.id, line, fields, row),
        ({
            let v = path.v;
            let a = v[140];
            &&& a.active.id == v[142].active.id && a.active.vm.frame.pc == 17
            &&& a.active.vm.stack.len() == a.active.vm.frame.base && a.active.slots.len() == 8
            &&& a.active.slots[3].value == 0 && a.heaps.len() > 0
            &&& token_bytes(&a.heaps.last(), a.active.slots[0].value, source)
            &&& RowTrace::ordinary_shallower(v, 143).index_of_first(true) == Some(15)
            &&& RowTrace::ordinary_shallower(v, 164).index_of_first(true) == Some(10)
            &&& v[142].active.vm.frame.pc == 19 && v[158].active.vm.frame.pc == 20
            &&& v[163].active.vm.frame.pc == 25 && v[174].active.vm.frame.pc == 26
            &&& v[142].active.id == v[158].active.id == v[163].active.id == v[174].active.id
            &&& v[142].callers == v[158].callers && v[158].callers == v[163].callers && v[163].callers == v[174].callers
            &&& v[142].call(fs, v[143]) && v[143].active.id == line && v[157].resume(fs, v[158])
            &&& v[157].callers == v[142].callers.push(v[142].active)
            &&& v[163].call(fs, v[164]) && v[164].active.id == fields && v[173].resume(fs, v[174])
            &&& v[173].callers == v[163].callers.push(v[163].active)
        }),
    ensures ({
        let (run, scan) = out;
        let v = path.v;
        let p = ParseLineCalls::at(v, 142);
        let h = v[165].heaps.last();
        let t = v[165].active.vm.stack.last().value;
        &&& p == (ParseLineCalls { line: 142, line_back: 158, fields: 163, fields_back: 174 })
        &&& p.actual(fs, v, line, fields, 174)
        &&& run.entry == p.field_entry(v) && run.stop == 0 && run.line_visits == 1
        &&& run.log == seq![] && run.ids == seq![] && run.outer_visits() == 1
        &&& scan.words == seq![] && scan.tail is Some
        &&& p.child_scan(fs, v, line, fields, run, scan) && p.field_child_scan(fs, v, fields, run, scan)
        &&& front_execution(fs, line, fields, source, 0, v[140].active.slots[0].value, t, &v[140].heaps.last(), run)
        &&& run.field_ticks(0) == 7 && v[174].active.vm.fuel + 9 + 7 == v[163].active.vm.fuel
        &&& v[174].active.vm.fuel + 47 == v[142].active.vm.fuel
        &&& v[174].active.vm.frame.pc == 26 && v[174].active.vm.stack.last().value == t
        &&& v[174].heaps.last() == h && t == v[140].heaps.last().words().len()
        &&& field_table(&h, v[140].active.slots[0].value, t, source, 0, 0, 0)
        &&& parse_skips_line(source, 0)
    }),
{
    let v = path.v;
    let parse = v[142].active.id;
    let calls = ParseLineCalls::at(v, 142);
    reveal(ParseLineCalls::at);
    assert(calls == (ParseLineCalls { line: 142, line_back: 158, fields: 163, fields_back: 174 }));
    ordinary_zero_fields_code(fs, parse, line, fields, row);
    let setup = RowTrace::ordinary_walk_field_setup(fs, bytes, v, 158, 173);
    assert(setup == calls.field_setup(v));
    assert(calls.actual(fs, v, line, fields, 174));
    assert(line_limit(source, 0) == 0);
    let (run, scan) = calls.ordinary_walk_zero_fields(fs, bytes, path, line, fields, row, source, 0);
    reveal(line_progress::line_price);
    (run, scan)
}

pub(crate) proof fn ordinary_empty_skip_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let c = fs[parse as int].code@;
        &&& parse < fs.len() && 38 < c.len()
        &&& c[26].kind == Kind::Local(Local::Set(6)) && c[26].depth == 1
        &&& c[27].kind == Kind::Local(Local::Get(6)) && c[27].depth == 0
        &&& c[28].kind == Kind::Op(13) && c[28].depth == 1
        &&& c[29].kind == Kind::If(38) && c[29].depth == 1 && c[38].depth == 0
    }),
{
    reveal(field_sites);
    let c = fs[parse as int].code@;
    let slots = Seq::new(8, |i: int| 0u64);
    assert(dispatch(c, slots, 0, 44, false, line, fields, row));
    assert(c[29].kind == Kind::If(38));
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 26, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 27, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 28, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 29, false, 1, 0);
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_fields_gate_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize,
    table: ReplayWord, steps: Seq<(Seq<u64>, u64)>, next: ReplaySegment,
    recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == parse && a.vm.frame.pc == 26 && a.vm.frame.base == 0
            && a.vm.stack == seq![table] && a.vm.fuel >= 6 && a.slots.len() == 8,
        a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(table.value as int) && !crate::buffer_rules::is_stream_spec(0, table.value)
            && a.heap.words()[table.value as int]@.len() <= 524288,
        a.segment.shaped() && next.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() <= quota(),
        ({
            let len = a.heap.words()[table.value as int]@.len() as u64;
            &&& steps.len() == 4 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            &&& steps[2].1 + 5 == a.vm.fuel && steps[3].1 + 6 == a.vm.fuel
            &&& steps[1].0 == seq![table.value] && steps[2].0 == seq![len]
            &&& expansion::transition(&a.segment, &next, expansion::Expansion::Condition(expansion::lit(len)),
                Ok((recorded.0, Some(recorded.1))))
        }),
    ensures ({
        let b = out[4];
        &&& out.len() == 5 && out[0] == a
        &&& forall |i: int| 0 <= i < 4 ==> #[trigger] mode_turn(fs, bytes, out[i], out[i+1], moved())
        &&& forall |i: int| 0 <= i < 4 ==> ({
            let x = #[trigger] out[i];
            &&& x.id == parse && x.vm.frame.pc == 26+i
        })
        &&& b == (ModeMachine { slots: a.slots.update(6, table),
            vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if a.heap.words()[table.value as int]@.len() == 0 { 38 } else { 30 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel + 6 == a.vm.fuel && next.shaped()
    }),
{
    ordinary_empty_skip_code(fs, parse, line, fields, row);
    let (store, _) = ordinary_parse_init_store(fs, bytes, a, heaps, 6, steps[0].1 as usize);
    let (read, _) = ordinary_launch_tail_get(fs, bytes, store, heaps, 6, steps[1].1 as usize);
    assert(read.vm.stack =~= seq![table]);
    crate::buffer_rules::byte_units();
    assert(read.heap == a.heap && read.segment == a.segment);
    assert(read.heap.size() <= usize::MAX);
    let len = ordinary_parse_read_word(fs, bytes, read, heaps, 13, steps[2].0.last(), steps[2].1 as usize);
    let skip = ordinary_parse_recorded_if(fs, bytes, len, heaps, 38, steps[3].1 as usize, next, recorded);
    let out = seq![a, store, read, len, skip];
    assert forall |i: int| 0 <= i < 4 implies #[trigger] mode_turn(fs, bytes, out[i], out[i+1], moved()) by {
        assert(out[0] == a && out[1] == store && out[2] == read && out[3] == len && out[4] == skip);
    }
    assert forall |i: int| 0 <= i < 4 implies ({
        let x = #[trigger] out[i];
        &&& x.id == parse && x.vm.frame.pc == 26+i
    }) by {
        assert(out[0] == a && out[1] == store && out[2] == read && out[3] == len);
    }
    out
}

// Len appends a read receipt with the same heap. The write here is to a
// local slot, so it does not change the field table or any other buffer.
#[verifier::spinoff_prover]
proof fn ordinary_parse_fields_gate_history(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath,
    j: int, parse: usize, line: usize, fields: usize, row: usize, table: ReplayWord,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        mode_zero_parse_prefix(fs, bytes, w, path), 0 <= j && j+5 == path.v.len(),
        path.v[j].heaps.len() > 0, expansion::sourced(&w[j].segment, table),
        forall |i:int| j <= i < j+4 ==> ({
            let a = #[trigger] w[i];
            a.id == parse && a.vm.frame.pc == 26+i-j
        }),
    ensures path.v.last().heaps == path.v[j].heaps.push(path.v[j].heaps.last()),
        expansion::sourced(&path.seg.last(), table),
{
    ordinary_empty_skip_code(fs, parse, line, fields, row);
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let v = path.v;
    assert(path.seg[j] == w[j].segment);
    ordinary_parse_keeps_word(fs, bytes, w, path, j, table);
    assert forall |k:int| j <= k < j+4 implies {
        let point = #[trigger] v[k];
        let kind = point.active.kind(fs);
        if k == j+2 { kind == Kind::Op(13) } else { !buffer_kind(kind) }
    } by { assert(v[k] == w[k].launch_point(v[k].heaps)); }
    RowTrace::launch_vm_step(fs, bytes, v, j);
    ordinary_parse_guard_heap_step(fs, bytes, v[j], v[j+1]);
    RowTrace::launch_vm_step(fs, bytes, v, j+1);
    ordinary_parse_guard_heap_step(fs, bytes, v[j+1], v[j+2]);
    RowTrace::launch_vm_step(fs, bytes, v, j+2);
    ordinary_parse_guard_heap_step(fs, bytes, v[j+2], v[j+3]);
    RowTrace::launch_vm_step(fs, bytes, v, j+3);
    ordinary_parse_guard_heap_step(fs, bytes, v[j+3], v[j+4]);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_fields_gate_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    table: ReplayWord, steps: Seq<(Seq<u64>, u64)>, next: ReplaySegment,
    recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let len = a.heap.words()[table.value as int]@.len() as u64;
            &&& a.id == parse && a.vm.frame.pc == 26 && a.vm.frame.base == 0
            &&& a.vm.stack == seq![table] && a.vm.fuel >= 6 && a.slots.len() == 8
            &&& expansion::sourced(&a.segment, table)
            &&& a.heap.handle(table.value as int) && !crate::buffer_rules::is_stream_spec(0, table.value)
            &&& a.heap.words()[table.value as int]@.len() <= 524288
            &&& next.shaped()
            &&& steps.len() == 4 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            &&& steps[2].1 + 5 == a.vm.fuel && steps[3].1 + 6 == a.vm.fuel
            &&& steps[1].0 == seq![table.value] && steps[2].0 == seq![len]
            &&& expansion::transition(&a.segment, &next, expansion::Expansion::Condition(expansion::lit(len)),
            Ok((recorded.0, Some(recorded.1))))
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let b = turns.last();
        &&& turns.len() == w.len()+4 && answers.len()+1 == turns.len()
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& b == (ModeMachine { slots: w.last().slots.update(6, table),
            vm: b.vm, segment: next, ..w.last() })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if w.last().heap.words()[table.value as int]@.len() == 0 { 38 } else { 30 },
            ..w.last().vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel + 6 == w.last().vm.fuel
        &&& extended.v.last() == b.launch_point(extended.v.last().heaps)
        &&& extended.v.last().heaps == path.v.last().heaps.push(path.v.last().heaps.last())
        &&& extended.seg.last() == next && expansion::sourced(&next, table)
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    reveal(mode_zero_parse_prefix);
    let j = w.len()-1;
    let a = w.last();
    let visit = ordinary_parse_fields_gate_turns(fs, bytes, a, path.v.last().heaps, parse, line, fields, row,
        table, steps, next, recorded);
    assert(w.last() == a);
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_empty_skip_code(fs, parse, line, fields, row);
    assert(guard_turns(fs, bytes, turns, answers, j, 4)) by {
        assert forall |i: int| j <= i < j+4 implies {
            let x = #[trigger] turns[i];
            &&& turned(fs, bytes, turns, answers, i) && answers[i] == moved()
            &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, x)
            &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
        } by {
            assert(turns.subrange(j, j+5)[i-j] == visit[i-j] && turns[i] == visit[i-j]);
            ordinary_parse_turn_at(fs, bytes, turns, answers, i, j+4);
        }
    }
    assert(turns[j+4] == visit[4]) by { assert(turns.subrange(j, j+5)[4] == visit[4]); }
    let extended = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, 4);
    reveal(projected_launch);
    assert(extended.v[j] == path.v.last() && turns[j] == a);
    assert forall |k:int| j <= k < j+4 implies ({
        let b = #[trigger] turns[k];
        b.id == parse && b.vm.frame.pc == 26+k-j
    }) by { assert(turns[k] == visit[k-j]); }
    ordinary_parse_fields_gate_history(fs, bytes, turns, extended, j, parse, line, fields, row, table);
    (turns, answers, extended)
}

pub(crate) open spec fn ordinary_row_call_setup_words(slots: Seq<ReplayWord>) -> Seq<ReplayWord> {
    seq![slots[6], slots[2], slots[1], slots[7], slots[4]]
}

// The five Get instructions are the nonempty successor of the same If.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_call_setup_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let c = fs[parse as int].code@;
        &&& row < parse < fs.len() && 38 < c.len() && fs[row as int].args == 5
        &&& c[30].kind == Kind::Local(Local::Get(6)) && c[30].depth == 0
        &&& c[31].kind == Kind::Local(Local::Get(2)) && c[31].depth == 1
        &&& c[32].kind == Kind::Local(Local::Get(1)) && c[32].depth == 2
        &&& c[33].kind == Kind::Local(Local::Get(7)) && c[33].depth == 3
        &&& c[34].kind == Kind::Local(Local::Get(4)) && c[34].depth == 4
        &&& c[35].kind == Kind::Call(row) && c[35].depth == 5
    }),
{
    ordinary_empty_skip_code(fs, parse, line, fields, row);
    reveal(field_sites);
    let c = fs[parse as int].code@;
    assert(parse_write_dispatch(fs, parse, row));
    assert(c[29].depth == 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 29, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 30, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 31, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 32, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 33, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 34, false, 0, 1);
}

#[verifier::spinoff_prover]
proof fn ordinary_row_call_setup_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize, fuel: Seq<u64>, entered: u64,
    observed: Seq<u64>,
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == parse && a.vm.frame.pc == 30 && a.vm.frame.base == 0
            && 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 0 && a.slots.len() == 8,
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        fuel.len() == 5 && fuel[0]+1 == a.vm.fuel && fuel[1]+1 == fuel[0]
            && fuel[2]+1 == fuel[1] && fuel[3]+1 == fuel[2] && fuel[4]+1 == fuel[3]
            && entered+5 == fuel[4],
        observed == crate::procedure_render::entry_slots(fs[row as int],
            values(ordinary_row_call_setup_words(a.slots)),5),
    ensures ({
        let c = visit[5];
        let b = visit[6];
        let words = ordinary_row_call_setup_words(a.slots);
        &&& visit.len() == 7 && visit[0] == a
        &&& forall |i:int| 0 <= i < 6 ==> #[trigger] mode_turn(fs,bytes,visit[i],visit[i+1],moved())
        &&& forall |i:int| 0 <= i <= 5 ==> ({
            let x = #[trigger] visit[i];
            &&& x == (ModeMachine { vm: x.vm, ..a })
            &&& x.vm.frame == (crate::control::ReplayFrame { pc: (30+i) as usize, ..a.vm.frame })
        })
        &&& c.vm.stack == words && c.vm.fuel+5 == a.vm.fuel
        &&& b.id == row && b.vm.frame == (crate::control::ReplayFrame {
            pc: 0, base: 0, depth: (a.vm.frame.depth+1) as usize })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == entered && b.vm.fuel+10 == a.vm.fuel
        &&& b.slots.len() == fs[row as int].slots && 5 <= b.slots.len()
        &&& b.slots.take(5) == words && values(b.slots) == observed
        &&& b.callers == a.callers.push(Waiting { id: parse, vm: c.vm, slots: a.slots })
        &&& b.heap == a.heap && b.segment == a.segment && b.files == a.files
    }),
{
    ordinary_row_call_setup_code(fs, parse, line, fields, row);
    let (x1, _) = ordinary_launch_tail_get(fs,bytes,a,heaps,6,fuel[0] as usize);
    let (x2, _) = ordinary_launch_tail_get(fs,bytes,x1,heaps,2,fuel[1] as usize);
    let (x3, _) = ordinary_launch_tail_get(fs,bytes,x2,heaps,1,fuel[2] as usize);
    let (x4, _) = ordinary_launch_tail_get(fs,bytes,x3,heaps,7,fuel[3] as usize);
    let (c, _) = ordinary_launch_tail_get(fs,bytes,x4,heaps,4,fuel[4] as usize);
    assert(c.vm.stack =~= ordinary_row_call_setup_words(a.slots));
    let (b, _) = ordinary_launch_tail_call(fs,bytes,c,heaps,row,entered as usize,observed);
    assert(crate::procedure::valid_function(fs,PRIMITIVES@,row as int));
    let visit = seq![a,x1,x2,x3,x4,c,b];
    assert forall |i:int| 0 <= i < 6 implies #[trigger] mode_turn(fs,bytes,visit[i],visit[i+1],moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    assert forall |i:int| 0 <= i <= 5 implies ({
        let x = #[trigger] visit[i];
        &&& x == (ModeMachine { vm: x.vm, ..a })
        &&& x.vm.frame == (crate::control::ReplayFrame { pc: (30+i) as usize, ..a.vm.frame })
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    visit
}

// Bind the original RowEntry consumer to the five saved words and the
// actual Call edge. No execution in the row body is used here.
#[verifier::spinoff_prover]
proof fn ordinary_row_call_setup_entry(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, j: int,
    parse: usize, line: usize, fields: usize, row: usize,
) -> (entry: RowEntry)
    requires vm_prefix(fs, bytes, v), field_sites(fs, parse, line, fields, row),
        fs[parse as int].code@.len() <= usize::MAX, 0 <= j && j+6 < v.len(),
        forall |i:int| j <= i <= j+5 ==> ({
            let a = (#[trigger] v[i]).active;
            &&& a.id == parse && a.vm.frame.pc == 30+i-j && a.slots == v[j].active.slots
        }),
        v[j].active.slots.len() == 8,
    ensures entry.states == Seq::new(6, |i:int| v[j+i].active.vm)
        && entry.slots == v[j].active.slots && entry.loads(fs, parse, row, v[j+6].active),
        v[j+5].call(fs,v[j+6]),
{
    ordinary_row_call_setup_code(fs, parse, line, fields, row);
    let entry = RowEntry { states: Seq::new(6, |i:int| v[j+i].active.vm), slots: v[j].active.slots };
    assert forall |i:int| 0 <= i < 5 implies #[trigger] entry.load(fs,parse,i) by {
        let k = j+i;
        RowTrace::launch_vm_step(fs,bytes,v,k);
        assert(v[k].active.kind(fs) is Local) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
        v[k].launch_vm_data(fs,bytes,v[k+1]);
        reveal(string_local);
    }
    RowTrace::launch_vm_step(fs,bytes,v,j+5);
    assert(v[j+5].call(fs,v[j+6]));
    let locals = values(entry.slots);
    assert(locals.update(5, locals[5]).update(6, locals[6]) =~= locals);
    entry.arguments(fs,parse,line,fields,row,locals,locals[5],locals[6],v[j+6].active);
    entry
}

#[verifier::spinoff_prover]
proof fn ordinary_row_call_setup_projection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, path: DrivePath, j: int,
    parse: usize, line: usize, fields: usize, row: usize, visit: Seq<ModeMachine>,
) -> (entry: RowEntry)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        mode_zero_parse_prefix(fs, bytes, w, path), 0 <= j && j+7 == path.v.len(),
        visit.len() == 7 && w.subrange(j,j+7) == visit && j+7 <= w.len(),
        visit[0].slots.len() == 8, path.v[j].heaps.len() > 0,
        forall |i:int| 0 <= i <= 5 ==> ({
            let p = #[trigger] visit[i];
            &&& p.id == parse && p.vm.frame.pc == 30+i && p.slots == visit[0].slots
        }),
    ensures ({
        let v = path.v;
        &&& entry.states == Seq::new(6, |i:int| v[j+i].active.vm)
        &&& entry.slots == visit[0].slots && entry.loads(fs,parse,row,v[j+6].active)
        &&& v[j+5].call(fs,v[j+6])
        &&& v[j+5].heaps == v[j].heaps && v[j+6].heaps == v[j].heaps
        &&& path.seg[j+5] == visit[5].segment && path.seg[j+6] == visit[6].segment
    }),
{
    ordinary_row_call_setup_code(fs, parse, line, fields, row);
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    let v = path.v;
    assert forall |k:int| j <= k <= j+5 implies ({
        let a = (#[trigger] v[k]).active;
        &&& a.id == parse && a.vm.frame.pc == 30+k-j && a.slots == v[j].active.slots
        &&& !buffer_kind(a.kind(fs))
    }) by {
        assert(w[k] == visit[k-j]);
        assert(v[k] == w[k].launch_point(v[k].heaps));
        assert(k-j == 0 || k-j == 1 || k-j == 2 || k-j == 3 || k-j == 4 || k-j == 5);
    }
    ordinary_parse_count_history(fs,bytes,v,j,j+5);
    ordinary_parse_count_history(fs,bytes,v,j,j+6);
    ordinary_row_call_setup_entry(fs,bytes,v,j,parse,line,fields,row)
}

// Continue the nonempty PC30 gate using the five actual Get receipts and
// the parameter intake of parse_row on the same receiver.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_call_setup_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, fuel: Seq<u64>,
    entered: u64, observed: Seq<u64>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath, RowEntry))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let t = a.slots[6].value as int;
            &&& a.id == parse && a.vm.frame.pc == 30 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 0 && a.slots.len() == 8
            &&& a.heap.handle(t) && a.heap.words()[t]@.len() > 0
            &&& fuel.len() == 5 && fuel[0]+1 == a.vm.fuel && fuel[1]+1 == fuel[0]
                && fuel[2]+1 == fuel[1] && fuel[3]+1 == fuel[2] && fuel[4]+1 == fuel[3]
                && entered+5 == fuel[4]
            &&& observed == crate::procedure_render::entry_slots(fs[row as int],
                values(ordinary_row_call_setup_words(a.slots)),5)
        }),
    ensures ({
        let (turns, answers, extended, entry) = out;
        let a = w.last();
        let j = w.len()-1;
        let c = turns[j+5];
        let b = turns.last();
        let args = ordinary_row_call_setup_words(a.slots);
        &&& turns.len() == w.len()+6 && answers.len()+1 == turns.len()
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs,bytes,turns,extended)
        &&& ordinary_after_second_mode(fs,bytes,turns,answers,5,answers.len() as int)
        &&& c == (ModeMachine { vm: c.vm, ..a })
        &&& c.vm.frame == (crate::control::ReplayFrame { pc: 35, ..a.vm.frame })
        &&& c.vm.stack == args && c.vm.fuel+5 == a.vm.fuel
        &&& b.id == row && b.vm.frame == (crate::control::ReplayFrame {
            pc: 0, base: 0, depth: (a.vm.frame.depth+1) as usize })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == entered && b.vm.fuel+10 == a.vm.fuel
        &&& b.slots.len() == fs[row as int].slots && 5 <= b.slots.len()
        &&& b.slots.take(5) == args && values(b.slots) == observed
        &&& b.callers == a.callers.push(Waiting { id: parse, vm: c.vm, slots: a.slots })
        &&& b.heap == a.heap && b.segment == a.segment && b.files == a.files
        &&& extended.v[j+5].call(fs,extended.v[j+6])
        &&& extended.v[j+5].heaps == path.v.last().heaps && extended.v[j+6].heaps == path.v.last().heaps
        &&& extended.seg[j+5] == a.segment && extended.seg[j+6] == a.segment
        &&& entry.states == Seq::new(6, |i:int| extended.v[j+i].active.vm)
        &&& entry.slots == a.slots && entry.loads(fs,parse,row,extended.v[j+6].active)
    }),
{
    let a = w.last();
    let j = w.len()-1;
    ordinary_parse_path_heap(fs,bytes,w,path);
    reveal(mode_zero_parse_prefix);
    let visit = ordinary_row_call_setup_turns(fs,bytes,a,path.v.last().heaps,
        parse,line,fields,row,fuel,entered,observed);
    let (turns, answers) = ordinary_parse_append_visit(fs,bytes,w,o,visit);
    ordinary_parse_keep_prefix(fs,bytes,turns,path);
    ordinary_row_call_setup_code(fs,parse,line,fields,row);
    assert forall |i:int| 0 <= i < 6 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs,bytes,p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind,p.vm.stack) == 0
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5); }
    ordinary_line_visit_sites(fs,bytes,turns,answers,visit,j);
    let extended = mode_zero_parse_project_guard(fs,bytes,turns,answers,path,6);
    assert(extended.v[j] == path.v.last());
    let entry = ordinary_row_call_setup_projection(fs,bytes,turns,extended,j,parse,line,fields,row,visit);
    assert(turns[j+5] == visit[5] && turns.last() == visit[6]);
    (turns,answers,extended,entry)
}

pub(crate) proof fn ordinary_row_length_code(fs: Seq<Function>, row: usize)
    requires parse_write_code(fs,row), valid_program(fs,PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
    ensures row < fs.len(), 3 < fs[row as int].code@.len(),
        fs[row as int].slots == 24,
        crate::procedure::valid_function(fs,PRIMITIVES@,row as int), ({
            let c = fs[row as int].code@;
            &&& c[0].kind == Kind::Local(Local::Get(1)) && c[0].depth == 0
            &&& c[1].kind == Kind::Op(13) && c[1].depth == 1
            &&& c[2].kind == Kind::Local(Local::Set(5)) && c[2].depth == 1
            &&& c[3].depth == 0
        }),
{
    reveal(parse_write_code);
    assert(crate::procedure::valid_function(fs,PRIMITIVES@,row as int));
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,0,false,0,1);
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,1,false,1,1);
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,2,false,1,0);
}

#[verifier::spinoff_prover]
proof fn ordinary_row_length_turns(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, a: ModeMachine, heaps: Seq<ReplayHeap>,
    measured: Seq<(Seq<u64>, u64)>,
) -> (visit: Seq<ModeMachine>)
    requires parse_write_code(fs,row), valid_program(fs,PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
        a.id == row && a.vm.frame.pc == 0 && a.vm.frame.base == 0
            && a.vm.stack.len() == 0 && a.slots.len() == 24,
        a.heap.kind() == 0 && a.heap.valid() && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(),&a.heap), heaps.last().used() <= quota(),
        ({
            let rows = a.slots[1].value;
            let length = a.heap.words()[rows as int]@.len();
            &&& a.heap.handle(rows as int) && !crate::buffer_rules::is_stream_spec(0,rows)
            &&& measured.len() == 3
            &&& measured[0].0 == seq![rows] && measured[0].1+1 == a.vm.fuel
            &&& measured[1].0.len() == 1 && measured[1].0[0] == length
            &&& measured[1].1+4 == a.vm.fuel
            &&& measured[2].0.len() == 0 && measured[2].1+5 == a.vm.fuel
        }),
    ensures ({
        let b = visit[3];
        &&& visit.len() == 4 && visit[0] == a
        &&& forall |i:int| 0 <= i < 3 ==> #[trigger] mode_turn(fs,bytes,visit[i],visit[i+1],moved())
        &&& forall |i:int| 0 <= i <= 3 ==> ({
            let p = #[trigger] visit[i];
            &&& p.id == row && p.vm.frame.pc == i && p.segment == a.segment
        })
        &&& visit[1].vm.stack == seq![a.slots[1]]
        &&& visit[2].vm.stack == seq![arg(measured[1].0[0])]
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5,arg(measured[1].0[0])), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 3, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == measured[2].1
    }),
{
    ordinary_row_length_code(fs,row);
    let (read, _) = ordinary_launch_tail_get(fs,bytes,a,heaps,1,measured[0].1 as usize);
    assert(read.vm.stack =~= seq![a.slots[1]]);
    crate::buffer_rules::byte_units();
    let length = ordinary_parse_read_word(fs,bytes,read,heaps,13,measured[1].0[0],measured[1].1 as usize);
    assert(length.vm.stack =~= seq![arg(measured[1].0[0])]);
    let (stored, _) = ordinary_parse_init_store(fs,bytes,length,heaps,5,measured[2].1 as usize);
    let visit = seq![a,read,length,stored];
    assert forall |i:int| 0 <= i < 3 implies #[trigger] mode_turn(fs,bytes,visit[i],visit[i+1],moved()) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert forall |i:int| 0 <= i <= 3 implies ({
        let p = #[trigger] visit[i];
        p.id == row && p.vm.frame.pc == i && p.segment == a.segment
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3); }
    visit
}

// Extend the original row-entry prefix with the receiver's three observed steps.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_length_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    path: DrivePath, measured: Seq<(Seq<u64>, u64)>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires parse_write_code(fs,row), valid_program(fs,PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs,bytes,w,o,5,o.len() as int),
        mode_zero_parse_prefix(fs,bytes,w,path),
        ({
            let a = w.last();
            let rows = a.slots[1].value;
            let length = a.heap.words()[rows as int]@.len();
            &&& a.id == row && a.vm.frame.pc == 0 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots.len() == 24
            &&& a.heap.handle(rows as int) && !crate::buffer_rules::is_stream_spec(0,rows)
            &&& measured.len() == 3
            &&& measured[0].0 == seq![rows] && measured[0].1+1 == a.vm.fuel
            &&& measured[1].0.len() == 1 && measured[1].0[0] == length
            &&& measured[1].1+4 == a.vm.fuel
            &&& measured[2].0.len() == 0 && measured[2].1+5 == a.vm.fuel
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        let h = path.v.last().heaps;
        &&& turns.len() == w.len()+3 && answers.len()+1 == turns.len()
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs,bytes,turns,extended)
        &&& ordinary_after_second_mode(fs,bytes,turns,answers,5,answers.len() as int)
        &&& v[j+1].active.vm.stack == seq![a.slots[1]] && v[j+1].heaps == h
        &&& v[j+2].active.vm.stack == seq![expansion::lit(measured[1].0[0])] && v[j+2].heaps == h.push(h.last())
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(5,expansion::lit(measured[1].0[0])), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 3, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == measured[2].1 && b.vm.fuel+5 == a.vm.fuel
        &&& v.last() == b.launch_point(h.push(h.last())) && v.last().heaps == h.push(h.last())
        &&& extended.seg[j+1] == a.segment && extended.seg[j+2] == a.segment && extended.seg.last() == a.segment
    }),
{
    ordinary_parse_path_heap(fs,bytes,w,path);
    let j = w.len()-1;
    let a = w.last();
    let visit = ordinary_row_length_turns(fs,bytes,row,a,path.v.last().heaps,measured);
    let (turns, answers) = ordinary_parse_append_visit(fs,bytes,w,o,visit);
    ordinary_parse_keep_prefix(fs,bytes,turns,path);
    ordinary_row_length_code(fs,row);
    assert forall |i:int| 0 <= i < 3 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs,bytes,p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind,p.vm.stack) == 0
    }) by { assert(i == 0 || i == 1 || i == 2); }
    ordinary_line_visit_sites(fs,bytes,turns,answers,visit,j);
    let extended = mode_zero_parse_project_guard(fs,bytes,turns,answers,path,3);
    let v = extended.v;
    assert forall |i:int| 0 <= i <= 3 implies
        (#[trigger] v[j+i]) == visit[i].launch_point(v[j+i].heaps)
            && extended.seg[j+i] == visit[i].segment by {
        ordinary_line_project_record_at(fs,bytes,turns,extended,j+i);
        assert(turns[j+i] == visit[i]);
    }
    assert(v[j] == path.v.last());
    RowTrace::launch_vm_step(fs,bytes,v,j);
    ordinary_parse_guard_heap_step(fs,bytes,v[j],v[j+1]);
    RowTrace::launch_vm_step(fs,bytes,v,j+1);
    ordinary_parse_guard_heap_step(fs,bytes,v[j+1],v[j+2]);
    RowTrace::launch_vm_step(fs,bytes,v,j+2);
    ordinary_parse_guard_heap_step(fs,bytes,v[j+2],v[j+3]);
    (turns,answers,extended)
}

pub(crate) proof fn ordinary_row_limit_code(fs: Seq<Function>, row: usize)
    requires parse_write_code(fs,row), valid_program(fs,PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
    ensures row < fs.len(), 12 < fs[row as int].code@.len(),
        crate::procedure::valid_function(fs,PRIMITIVES@,row as int), ({
            let c = fs[row as int].code@;
            &&& c[3].kind == Kind::Local(Local::Get(5)) && c[3].depth == 0
            &&& c[4].kind == Kind::Local(Local::Push(45056)) && c[4].depth == 1
            &&& c[5].kind == Kind::Op(10) && c[5].depth == 2
            &&& c[6].kind == Kind::If(12) && c[6].depth == 1
            &&& c[7].depth == 0 && c[12].depth == 0
        }),
{
    reveal(parse_write_code);
    ordinary_row_length_code(fs,row);
    crate::audit_rules::numeric_row(10);
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,3,false,0,1);
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,4,false,0,1);
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,5,false,2,1);
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,6,false,1,0);
    crate::procedure::next_depth(fs,PRIMITIVES@,row as int,6,true,1,0);
}

pub(crate) open spec fn ordinary_row_limit_start(a: ModeMachine, row: usize, completed: nat) -> bool {
    let rows = a.slots[1].value;
    &&& a.id == row && a.vm.frame.pc == 3 && a.vm.frame.base == 0
    &&& a.vm.stack.len() == 0 && a.slots.len() == 24
    &&& completed <= 4096 && a.heap.handle(rows as int)
    &&& a.heap.words()[rows as int]@.len() == 11*completed
    &&& a.slots[5] == expansion::lit((11*completed) as u64)
}

pub(crate) open spec fn ordinary_row_limit_measured(
    a: ModeMachine, measured: Seq<(Seq<u64>, u64)>, fuel: u64,
) -> bool {
    let length = a.slots[5].value;
    &&& measured.len() == 3
    &&& measured[0].0 == seq![length] && measured[0].1+1 == a.vm.fuel
    &&& measured[1].0 == seq![length,45056u64] && measured[1].1+2 == a.vm.fuel
    &&& measured[2].0 == seq![(length == 45056) as u64] && measured[2].1+6 == a.vm.fuel
    &&& fuel+7 == a.vm.fuel
}

pub(crate) open spec fn ordinary_row_limit_record(
    a: ModeMachine, eq: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> bool {
    &&& eq.2.shaped() && branch.2.shaped()
    &&& expansion::transition(&a.segment,&eq.2,
        expansion::Expansion::Numeric(10,a.slots[5],expansion::lit(45056)),Ok((eq.0,Some(eq.1))))
    &&& expansion::transition(&eq.2,&branch.2,
        expansion::Expansion::Condition(eq.1.0),Ok((branch.0,Some(branch.1))))
}

#[verifier::spinoff_prover]
proof fn ordinary_row_limit_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>, row: usize, completed: nat,
    measured: Seq<(Seq<u64>, u64)>, fuel: u64, eq: OrdinarySpaceReceipt, branch: OrdinarySpaceReceipt,
) -> (visit: Seq<ModeMachine>)
    requires parse_write_code(fs,row), valid_program(fs,PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
        ordinary_row_limit_start(a,row,completed), ordinary_row_limit_measured(a,measured,fuel),
        ordinary_row_limit_record(a,eq,branch),
        a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
    ensures ({
        let b = visit[4];
        &&& visit.len() == 5 && visit[0] == a
        &&& forall |i:int| 0 <= i < 4 ==> #[trigger] mode_turn(fs,bytes,visit[i],visit[i+1],moved())
        &&& forall |i:int| 0 <= i < 4 ==> ({
            let p = #[trigger] visit[i];
            &&& p.id == row && p.vm.frame.pc == 3+i && p.callers == a.callers
        })
        &&& visit[1].vm.stack == seq![a.slots[5]]
        &&& visit[2].vm.stack == seq![a.slots[5],expansion::lit(45056)]
        &&& visit[3].vm.stack == seq![eq.1.0] && eq.1.0.value == (completed == 4096) as u64
        &&& visit[3].segment == eq.2
        &&& b == (ModeMachine { vm: b.vm, segment: branch.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if completed == 4096 { 7 } else { 12 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel
    }),
{
    ordinary_row_limit_code(fs,row);
    let (loaded, _) = ordinary_launch_tail_get(fs,bytes,a,heaps,5,measured[0].1 as usize);
    assert(loaded.vm.stack =~= seq![a.slots[5]]);
    let args = ordinary_parse_push(fs,bytes,loaded,heaps,45056,measured[1].1 as usize);
    assert(args.vm.stack =~= seq![a.slots[5],expansion::lit(45056)]);
    crate::audit_rules::numeric_row(10);
    let test = ordinary_parse_recorded_numeric(fs,bytes,args,heaps,10,measured[2],eq.2,(eq.0,eq.1));
    assert(test.vm.stack =~= seq![eq.1.0]);
    assert(a.slots[5].value == 45056 <==> completed == 4096);
    assert(eq.1.0.value == (completed == 4096) as u64);
    let b = ordinary_parse_recorded_if(fs,bytes,test,heaps,12,fuel as usize,branch.2,(branch.0,branch.1));
    let visit = seq![a,loaded,args,test,b];
    assert forall |i:int| 0 <= i < 4 implies #[trigger] mode_turn(fs,bytes,visit[i],visit[i+1],moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    assert forall |i:int| 0 <= i < 4 implies ({
        let p = #[trigger] visit[i];
        p.id == row && p.vm.frame.pc == 3+i && p.callers == a.callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3); }
    visit
}

// Complete the capacity comparison on the same frame that read rows.len.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_limit_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, completed: nat, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    path: DrivePath, measured: Seq<(Seq<u64>, u64)>, fuel: u64, eq: OrdinarySpaceReceipt,
    branch: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires parse_write_code(fs,row), valid_program(fs,PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs,bytes,w,o,5,o.len() as int), mode_zero_parse_prefix(fs,bytes,w,path),
        ordinary_row_limit_start(w.last(),row,completed), ordinary_row_limit_measured(w.last(),measured,fuel),
        ordinary_row_limit_record(w.last(),eq,branch),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let v = extended.v;
        &&& turns.len() == w.len()+4 && answers.len() == o.len()+4
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(w.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs,bytes,turns,answers,5,answers.len() as int)
        &&& mode_zero_parse_prefix(fs,bytes,turns,extended)
        &&& v[j+1].active.vm.stack == seq![a.slots[5]]
        &&& v[j+2].active.vm.stack == seq![a.slots[5],expansion::lit(45056)]
        &&& v[j+3].active.vm.stack == seq![eq.1.0] && eq.1.0.value == (completed == 4096) as u64
        &&& extended.seg[j+3] == eq.2 && extended.seg.last() == branch.2
        &&& b == (ModeMachine { vm: b.vm, segment: branch.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if completed == 4096 { 7 } else { 12 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel && b.vm.fuel+7 == a.vm.fuel
        &&& v.last().heaps == path.v.last().heaps
    }),
{
    ordinary_row_limit_code(fs,row);
    ordinary_parse_path_heap(fs,bytes,w,path);
    let a = w.last();
    let j = w.len()-1;
    let visit = ordinary_row_limit_turns(fs,bytes,a,path.v.last().heaps,row,completed,measured,fuel,eq,branch);
    assert forall |i:int| 0 <= i < 4 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs,bytes,p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind,p.vm.stack) == 0
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3); }
    assert forall |i:int| 0 <= i < 4 implies
        (#[trigger] visit[i]).callers == visit[0].callers by {}
    let (turns, answers, extended) = ordinary_line_project_visit(fs,bytes,w,o,path,visit);
    let v = extended.v;
    assert forall |i:int| 0 <= i <= 4 implies
        (#[trigger] v[j+i]) == visit[i].launch_point(v[j+i].heaps)
            && extended.seg[j+i] == visit[i].segment by {
        ordinary_line_project_record_at(fs,bytes,turns,extended,j+i);
        assert(turns[j+i] == visit[i]);
    }
    assert(turns.last() == visit[4]);
    assert(v.last() == v[j+4] && extended.seg.last() == extended.seg[j+4]);
    assert(v[j] == path.v.last());
    RowTrace::launch_vm_step(fs,bytes,v,j);
    ordinary_parse_guard_heap_step(fs,bytes,v[j],v[j+1]);
    RowTrace::launch_vm_step(fs,bytes,v,j+1);
    ordinary_parse_guard_heap_step(fs,bytes,v[j+1],v[j+2]);
    RowTrace::launch_vm_step(fs,bytes,v,j+2);
    ordinary_parse_guard_heap_step(fs,bytes,v[j+2],v[j+3]);
    RowTrace::launch_vm_step(fs,bytes,v,j+3);
    ordinary_parse_guard_heap_step(fs,bytes,v[j+3],v[j+4]);
    (turns,answers,extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_first_field_code(fs: Seq<Function>, row: usize)
    requires parse_write_code(fs, row), operation_site(fs[row as int].code@),
        valid_program(fs, PRIMITIVES@), fs[row as int].code@.len() <= usize::MAX,
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, row as int), ({
        let c = fs[row as int].code@;
        &&& 17 < c.len()
        &&& c[12].kind == Kind::Local(Local::Get(2)) && c[12].depth == 0
        &&& c[13].kind == Kind::Local(Local::Get(3)) && c[13].depth == 1
        &&& c[14].kind == Kind::Local(Local::Get(0)) && c[14].depth == 2
        &&& c[15].kind == Kind::Local(Local::Push(0)) && c[15].depth == 3
        &&& c[16].kind == Kind::Op(14) && c[16].depth == 4
        &&& c[17].kind is Call && c[17].depth == 3
    }),
{
    reveal(operation_site);
    reveal(parse_write_code);
    ordinary_row_limit_code(fs, row);
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 12, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 13, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 14, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 15, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 16, false, 2, 1);
}

pub(crate) open spec fn ordinary_row_first_field_start(a: ModeMachine, row: usize) -> bool {
    let table = a.slots[0].value;
    &&& a.id == row && a.vm.frame.pc == 12 && a.vm.frame.base == 0
    &&& a.vm.stack.len() == 0 && a.slots.len() == 24
    &&& a.heap.handle(table as int) && !crate::buffer_rules::is_stream_spec(0, table)
    &&& 0 < a.heap.words()[table as int]@.len() <= 5
}

pub(crate) open spec fn ordinary_row_first_field_measurement(a: ModeMachine,
    measured: Seq<(Seq<u64>, u64)>) -> bool {
    let table = a.slots[0].value;
    let names = a.slots[2].value;
    let index = a.slots[3].value;
    let field = a.heap.words()[table as int]@[0];
    &&& measured.len() == 5
    &&& measured[0].0 == seq![names] && measured[0].1+1 == a.vm.fuel
    &&& measured[1].0 == seq![names, index] && measured[1].1+2 == a.vm.fuel
    &&& measured[2].0 == seq![names, index, table] && measured[2].1+3 == a.vm.fuel
    &&& measured[3].0 == seq![names, index, table, 0u64] && measured[3].1+4 == a.vm.fuel
    &&& measured[4].0 == seq![names, index, field] && measured[4].1+8 == a.vm.fuel
}

#[verifier::spinoff_prover]
proof fn ordinary_row_first_field_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    row: usize, measured: Seq<(Seq<u64>, u64)>,
) -> (visit: Seq<ModeMachine>)
    requires parse_write_code(fs, row), operation_site(fs[row as int].code@), valid_program(fs, PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
        ordinary_row_first_field_start(a, row), ordinary_row_first_field_measurement(a, measured),
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() <= usize::MAX && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap) && heaps.last().used() <= quota(),
    ensures ({
        let b = visit[5];
        let field = a.heap.words()[a.slots[0].value as int]@[0];
        &&& visit.len() == 6 && visit[0] == a
        &&& forall |i: int| 0 <= i < 5 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 5 ==> ({
            let p = #[trigger] visit[i];
            &&& p.id == row && p.vm.frame.pc == 12+i && p.callers == a.callers
        })
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 17, ..a.vm.frame })
        &&& b.vm.stack == seq![a.slots[2], a.slots[3], expansion::lit(field)]
        &&& b.vm.fuel == measured[4].1 && b.vm.fuel+8 == a.vm.fuel
    }),
{
    ordinary_row_first_field_code(fs, row);
    let (names, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 2, measured[0].1 as usize);
    let (index, _) = ordinary_launch_tail_get(fs, bytes, names, heaps, 3, measured[1].1 as usize);
    let (table, _) = ordinary_launch_tail_get(fs, bytes, index, heaps, 0, measured[2].1 as usize);
    let zero = ordinary_parse_push(fs, bytes, table, heaps, 0, measured[3].1 as usize);
    assert(zero.vm.stack =~= seq![a.slots[2], a.slots[3], a.slots[0], arg(0)]);
    let field = measured[4].0.last();
    assert(field == a.heap.words()[a.slots[0].value as int]@[0]);
    let read = ordinary_parse_read_word(fs, bytes, zero, heaps, 14, field, measured[4].1 as usize);
    assert(read.vm.stack =~= seq![a.slots[2], a.slots[3], expansion::lit(field)]);
    let visit = seq![a, names, index, table, zero, read];
    assert forall |i: int| 0 <= i < 5 implies #[trigger]
        mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert forall |i: int| 0 <= i < 5 implies ({
        let p = #[trigger] visit[i];
        p.id == row && p.vm.frame.pc == 12+i && p.callers == a.callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4); }
    visit
}

// Extend the measured ordinary PC12 entry through the field read.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_first_field_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, field_bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, measured: Seq<(Seq<u64>, u64)>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires parse_write_code(fs, row), operation_site(fs[row as int].code@), valid_program(fs, PRIMITIVES@),
        fs[row as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_row_first_field_start(w.last(), row), ordinary_row_first_field_measurement(w.last(), measured),
        token_bytes(&path.v.last().heaps.last(),
            w.last().heap.words()[w.last().slots[0].value as int]@[0], field_bytes),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let field = a.heap.words()[a.slots[0].value as int]@[0];
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 17, ..a.vm.frame })
        &&& b.vm.stack == seq![a.slots[2], a.slots[3], expansion::lit(field)]
        &&& b.vm.fuel == measured[4].1 && b.vm.fuel+8 == a.vm.fuel
        &&& extended.v.last().heaps == path.v.last().heaps.push(path.v.last().heaps.last())
        &&& extended.seg.last() == path.seg.last()
        &&& token_bytes(&extended.v.last().heaps.last(), b.vm.stack.last().value, field_bytes)
    }),
{
    ordinary_row_first_field_code(fs, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::replay_limits();
    let a = w.last();
    let j = w.len()-1;
    let visit = ordinary_row_first_field_turns(fs, bytes, a, path.v.last().heaps, row, measured);
    assert forall |i: int| 0 <= i < 5 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4); }
    assert forall |i: int| 0 <= i < 5 implies
        (#[trigger] visit[i]).callers == visit[0].callers by {}
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let v = extended.v;
    assert(turns.last() == visit[5]);
    assert(v[j] == path.v.last());
    RowTrace::ordinary_row_first_field(fs, bytes, extended, j);
    (turns, answers, extended)
}

// Use the original setter and reload before the lookup result is tested.
pub(crate) proof fn ordinary_row_name_result_code(fs: Seq<Function>, row: usize)
    requires parse_write_code(fs, row), lookup_body(fs, row), operation_site(fs[row as int].code@),
        valid_program(fs, PRIMITIVES@), 20 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[19].kind == Kind::Local(Local::Get(6)),
    ensures ({
        let c = fs[row as int].code@;
        &&& row < fs.len() && fs[row as int].slots == 24
        &&& c[18].kind == Kind::Local(Local::Set(6)) && c[18].depth == 1
        &&& c[19].kind == Kind::Local(Local::Get(6)) && c[19].depth == 0
    }),
{
    let lookup = ordinary_operation_call_site(fs, row);
    ordinary_row_first_field_code(fs, row);
    reveal(parse_write_code);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 17, false, 3, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 18, false, 1, 0);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_name_result_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, stored: usize, loaded: usize,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires parse_write_code(fs, row), lookup_body(fs, row), operation_site(fs[row as int].code@),
        valid_program(fs, PRIMITIVES@), 20 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[19].kind == Kind::Local(Local::Get(6)),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == row && a.vm.frame.pc == 18 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 1 && a.slots.len() == 24 && a.segment.shaped()
            &&& stored+1 == a.vm.fuel && loaded+1 == stored
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        &&& turns.len() == w.len()+2 && answers.len() == o.len()+2
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v
        &&& extended.seg.take(path.seg.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(6, a.vm.stack.last()), ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 20, ..a.vm.frame })
        &&& b.vm.stack == a.vm.stack && b.vm.fuel == loaded
        &&& extended.v.last().heaps == path.v.last().heaps && extended.seg.last() == path.seg.last()
    }),
{
    ordinary_row_name_result_code(fs, row);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let heaps = path.v.last().heaps;
    let (saved, _) = ordinary_parse_init_store(fs, bytes, a, heaps, 6, stored);
    assert(saved.vm.stack =~= Seq::<ReplayWord>::empty());
    let (reloaded, _) = ordinary_launch_tail_get(fs, bytes, saved, heaps, 6, loaded);
    assert(reloaded.vm.stack =~= a.vm.stack);
    let visit = seq![a, saved, reloaded];
    assert forall |i: int| 0 <= i < 2 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1);
    }
    assert forall |i: int| 0 <= i < 2 implies (#[trigger] visit[i]).callers == visit[0].callers by {
        assert(i == 0 || i == 1);
    }
    assert forall |i: int| 0 <= i < 2 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
    }) by { assert(i == 0 || i == 1); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let j = w.len()-1;
    let v = extended.v;
    assert(v[j] == path.v.last() && turns.last() == reloaded);
    reveal(mode_zero_parse_prefix);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+1);
    RowTrace::launch_vm_step(fs, bytes, v, j);
    ordinary_parse_guard_heap_step(fs, bytes, v[j], v[j+1]);
    RowTrace::launch_vm_step(fs, bytes, v, j+1);
    ordinary_parse_guard_heap_step(fs, bytes, v[j+1], v[j+2]);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    (turns, answers, extended)
}

// Read the result test from the compiler's existing operand-graph check.
pub(crate) proof fn ordinary_row_name_guard_code(fs: Seq<Function>, row: usize, neg: usize)
    requires parse_write_code(fs, row), name_branch(fs, row, neg), neg_code(fs, neg),
        valid_program(fs, PRIMITIVES@), fs[row as int].code@.len() <= usize::MAX,
    ensures ({
        let c = fs[row as int].code@;
        let d = fs[neg as int].code@;
        &&& neg < row < fs.len() && 27 < c.len()
        &&& c[20].kind == Kind::Call(neg) && c[20].depth == 1
        &&& c[21].kind == Kind::If(27) && c[21].depth == 1
        &&& d[0].depth == 0 && d[1].depth == 1 && d[2].depth == 2 && d[3].depth == 1
    }),
{
    reveal(name_branch);
    reveal(parse_write_code);
    let c = fs[row as int].code@;
    let d = fs[neg as int].code@;
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, row as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, row as int, 20));
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 19, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 20, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, row as int, 21, false, 1, 0);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, neg as int));
    assert(d[0].depth == 0);
    crate::audit_rules::numeric_row(10);
    crate::procedure::next_depth(fs, PRIMITIVES@, neg as int, 0, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, neg as int, 1, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, neg as int, 2, false, 2, 1);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_name_guard_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, neg: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    compared: ReplaySegment, next: ReplaySegment, equal: OrdinaryRecordedWrite, condition: OrdinaryRecordedWrite,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires parse_write_code(fs, row), name_branch(fs, row, neg), neg_code(fs, neg),
        valid_program(fs, PRIMITIVES@), fs[row as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            let flag = a.vm.stack.last().value;
            &&& a.id == row && a.vm.frame.pc == 20 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 1 && a.segment.shaped()
            &&& steps.len() == 5
            &&& steps[0].0.len() == 0 && steps[0].1+1 == a.vm.fuel
            &&& steps[1].0 == seq![flag] && steps[1].1+2 == a.vm.fuel
            &&& steps[2].0 == seq![flag, 0u64] && steps[2].1+3 == a.vm.fuel
            &&& steps[3].0 == seq![(flag == 0) as u64] && steps[3].1+7 == a.vm.fuel
            &&& steps[4].0.len() == 0 && steps[4].1+8 == a.vm.fuel
            &&& compared.shaped() && next.shaped()
            &&& expansion::transition(&a.segment, &compared,
                expansion::Expansion::Numeric(10, a.vm.stack.last(), expansion::lit(0)), Ok((equal.0, Some(equal.1))))
            &&& expansion::transition(&compared, &next, expansion::Expansion::Condition(equal.1.0),
                Ok((condition.0, Some(condition.1))))
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v
        &&& extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& b == (ModeMachine { vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame {
            pc: if a.vm.stack.last().value == 0 { 22 } else { 27 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == steps[4].1
        &&& extended.v.last().heaps == path.v.last().heaps && extended.seg.last() == next
    }),
{
    ordinary_row_name_guard_code(fs, row, neg);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let heaps = path.v.last().heaps;
    assert(a.vm.stack =~= seq![a.vm.stack.last()]);
    let body = ordinary_parse_guard_not(fs, bytes, a, heaps, neg, steps.take(4), compared, equal);
    let back = body[4];
    let end = ordinary_parse_recorded_if(fs, bytes, back, heaps, 27, steps[4].1 as usize, next, condition);
    let visit = seq![a, body[0], body[1], body[2], body[3], back, end];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i == 0 {
            assert(visit[i] == a && visit[i+1] == body[0]);
        } else if i == 5 {
            assert(visit[i] == back && visit[i+1] == end);
        } else {
            let k = i-1;
            assert(0 <= k < 4 && i == k+1);
            assert(mode_turn(fs, bytes, body[k], body[k+1], moved()));
            assert(visit[i] == body[k]);
            if k == 3 {
                assert(visit[i+1] == back && back == body[k+1]);
            } else {
                assert(visit[i+1] == body[k+1]);
            }
        }
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
        if 1 <= i <= 4 {
            assert(visit[i] == body[i-1]);
        }
    }
    let j = w.len()-1;
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_line_visit_sites(fs, bytes, turns, answers, visit, j);
    let extended = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, 6);
    let v = extended.v;
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+6);
    assert forall |i: int| j <= i < j+6 implies (#[trigger] v[i+1]).heaps == v[i].heaps by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
        reveal(ModeMachine::launch_point);
        reveal(mode_zero_parse_prefix);
        RowTrace::launch_vm_step(fs, bytes, v, i);
        assert(!buffer_kind(v[i].active.kind(fs)));
        ordinary_parse_guard_heap_step(fs, bytes, v[i], v[i+1]);
    }
    assert(v[j] == path.v.last());
    assert(v[j+1].heaps == heaps && v[j+2].heaps == heaps && v[j+3].heaps == heaps
        && v[j+4].heaps == heaps && v[j+5].heaps == heaps && v[j+6].heaps == heaps);
    (turns, answers, extended)
}

// Extend the original PC17 with the measured argument intake.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_operation_call_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, fuel: usize, observed: Seq<u64>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len(),
        valid_program(fs, PRIMITIVES@), fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[17].kind == Kind::Call(lookup) && fs[row as int].code@[17].depth == 3,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == row && a.vm.frame.pc == 17 && a.vm.frame.base == 0
            &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 3
            &&& fuel+3 == a.vm.fuel
            &&& observed == crate::procedure_render::entry_slots(
                fs[lookup as int], values(a.vm.stack), 3)
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        &&& turns.len() == w.len()+1 && answers.len() == o.len()+1
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& b.id == lookup && b.vm.frame.pc == 0 && b.vm.frame.base == 0
        &&& b.vm.frame.depth == a.vm.frame.depth+1
        &&& b.vm.stack.len() == 0 && b.vm.fuel == fuel
        &&& b.slots == a.vm.stack + seq![expansion::lit(0), expansion::lit(0), expansion::lit(0)]
        &&& b.callers == a.callers.push(Waiting { id: row, vm: a.vm, slots: a.slots })
        &&& b.callers.last().vm.frame.pc+1 == 18
        &&& fs[row as int].code@[18].kind == Kind::Local(Local::Set(6))
        &&& b.heap == a.heap && b.files == a.files && b.segment == a.segment
        &&& path.v.last().call(fs, extended.v.last())
        &&& extended.v.last().heaps == path.v.last().heaps && extended.seg.last() == path.seg.last()
    }),
{
    reveal(lookup_body);
    reveal(operation_site);
    ordinary_parse_path_heap(fs, bytes, w, path);
    assert(lookup == called_at(fs, row, 17));
    let a = w.last();
    let (b, _) = ordinary_launch_tail_call(
        fs, bytes, a, path.v.last().heaps, lookup, fuel, observed);
    let visit = seq![a, b];
    assert(mode_turn(fs, bytes, visit[0], visit[1], moved()));
    assert(projected_parse_kind(fs, bytes, a));
    assert(projected_buffer_growth(Kind::Call(lookup), a.vm.stack) == 0);
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns.last() == b);
    reveal(mode_zero_parse_prefix);
    let i = path.v.len()-1;
    assert(extended.v[i] == path.v.last());
    RowTrace::launch_vm_step(fs, bytes, extended.v, i);
    assert(path.v.last().call(fs, extended.v.last()));
    ordinary_line_project_record_at(fs, bytes, turns, extended, i+1);
    assert(ext_equal(b.slots,
        a.vm.stack + seq![expansion::lit(0), expansion::lit(0), expansion::lit(0)]));
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_first_branch_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int), ({
        let f = fs[lookup as int];
        let c = f.code@;
        &&& f.args == 3 && f.slots == 6 && c.len() == 50
        &&& c[0].kind == Kind::Local(Local::Get(2)) && c[0].depth == 0
        &&& c[1].kind == Kind::Op(13) && c[1].depth == 1
        &&& c[2].kind == Kind::Local(Local::Set(3)) && c[2].depth == 1
        &&& c[3].kind == Kind::Local(Local::Get(3)) && c[3].depth == 0
        &&& c[4].kind == Kind::Local(Local::Push(2)) && c[4].depth == 1
        &&& c[5].kind == Kind::Op(11) && c[5].depth == 2
        &&& c[6].kind == Kind::If(10) && c[6].depth == 1
        &&& c[7].depth == 0 && c[10].depth == 0
    }),
{
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int));
    crate::audit_rules::buffer_rows();
    crate::audit_rules::numeric_row(11);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 0, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 1, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 2, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 3, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 4, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 5, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 6, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 6, true, 1, 0);
}

pub(crate) open spec fn ordinary_lookup_first_branch_start(a: ModeMachine, lookup: usize) -> bool {
    let word = a.slots[2].value;
    &&& a.id == lookup && a.vm.frame.pc == 0 && a.vm.frame.base == 0
    &&& a.vm.stack.len() == 0 && a.slots.len() == 6
    &&& a.heap.handle(word as int) && !crate::buffer_rules::is_stream_spec(0, word)
}

pub(crate) open spec fn ordinary_lookup_first_branch_measured(a: ModeMachine,
    measured: Seq<(Seq<u64>, u64)>) -> bool {
    let word = a.slots[2].value;
    let length = a.heap.words()[word as int]@.len();
    &&& measured.len() == 7
    &&& measured[0].0 == seq![word] && measured[0].1+1 == a.vm.fuel
    &&& measured[1].0.len() == 1 && measured[1].0[0] == length && measured[1].1+4 == a.vm.fuel
    &&& measured[2].0.len() == 0 && measured[2].1+5 == a.vm.fuel
    &&& measured[3].0 == seq![measured[1].0[0]] && measured[3].1+6 == a.vm.fuel
    &&& measured[4].0 == seq![measured[1].0[0], 2u64] && measured[4].1+7 == a.vm.fuel
    &&& measured[5].0 == seq![(length < 2) as u64] && measured[5].1+11 == a.vm.fuel
    &&& measured[6].0.len() == 0 && measured[6].1+12 == a.vm.fuel
}

pub(crate) open spec fn ordinary_lookup_first_branch_record(
    a: ModeMachine, compared: ReplaySegment, next: ReplaySegment,
    lt: OrdinaryRecordedWrite, branch: OrdinaryRecordedWrite,
) -> bool {
    let length = a.heap.words()[a.slots[2].value as int]@.len() as u64;
    &&& compared.shaped() && next.shaped()
    &&& expansion::transition(&a.segment, &compared,
        expansion::Expansion::Numeric(11, expansion::lit(length), expansion::lit(2)), Ok((lt.0, Some(lt.1))))
    &&& expansion::transition(&compared, &next,
        expansion::Expansion::Condition(lt.1.0), Ok((branch.0, Some(branch.1))))
}

#[verifier::spinoff_prover]
proof fn ordinary_lookup_first_branch_turns(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    a: ModeMachine, heaps: Seq<ReplayHeap>, measured: Seq<(Seq<u64>, u64)>,
    compared: ReplaySegment, next: ReplaySegment, lt: OrdinaryRecordedWrite, branch: OrdinaryRecordedWrite,
) -> (visit: Seq<ModeMachine>)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        ordinary_lookup_first_branch_start(a, lookup), ordinary_lookup_first_branch_measured(a, measured),
        ordinary_lookup_first_branch_record(a, compared, next, lt, branch),
        a.heap.kind() == 0 && a.heap.valid() && a.heap.size() <= usize::MAX && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() <= quota(),
    ensures ({
        let b = visit[7];
        let length = a.heap.words()[a.slots[2].value as int]@.len() as u64;
        &&& visit.len() == 8 && visit[0] == a
        &&& forall |i: int| 0 <= i < 7 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 7 ==> ({
            let p = #[trigger] visit[i];
            p.id == lookup && p.vm.frame.pc == i && p.callers == a.callers
        })
        &&& visit[2].vm.stack == seq![expansion::lit(length)]
        &&& visit[6].vm.stack == seq![lt.1.0] && visit[6].segment == compared
        &&& lt.1.0.value == (length < 2) as u64
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(3, expansion::lit(length)), segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if length < 2 { 7 } else { 10 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == measured[6].1 && b.vm.fuel+12 == a.vm.fuel
    }),
{
    ordinary_lookup_first_branch_code(fs, row, lookup);
    let (word, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 2, measured[0].1 as usize);
    assert(word.vm.stack =~= seq![a.slots[2]]);
    crate::buffer_rules::byte_units();
    let length = measured[1].0[0];
    let read = ordinary_parse_read_word(fs, bytes, word, heaps, 13, length, measured[1].1 as usize);
    let (stored, _) = ordinary_parse_init_store(fs, bytes, read, heaps, 3, measured[2].1 as usize);
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, stored, heaps, 3, measured[3].1 as usize);
    let args = ordinary_parse_push(fs, bytes, loaded, heaps, 2, measured[4].1 as usize);
    assert(args.vm.stack =~= seq![expansion::lit(length), expansion::lit(2)]);
    crate::audit_rules::numeric_row(11);
    let test = ordinary_parse_recorded_numeric(fs, bytes, args, heaps, 11, measured[5], compared, lt);
    assert(test.vm.stack =~= seq![lt.1.0]);
    let b = ordinary_parse_recorded_if(fs, bytes, test, heaps, 10, measured[6].1 as usize, next, branch);
    let visit = seq![a, word, read, stored, loaded, args, test, b];
    assert forall |i: int| 0 <= i < 7 implies #[trigger]
        mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
    }
    assert forall |i: int| 0 <= i < 7 implies ({
        let p = #[trigger] visit[i];
        p.id == lookup && p.vm.frame.pc == i && p.callers == a.callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6); }
    visit
}

// The first lookup branch retains the same child and consumes the recorded Lt word.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_first_branch_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, measured: Seq<(Seq<u64>, u64)>,
    compared: ReplaySegment, next: ReplaySegment, lt: OrdinaryRecordedWrite, branch: OrdinaryRecordedWrite,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_first_branch_start(w.last(), lookup),
        ordinary_lookup_first_branch_measured(w.last(), measured),
        ordinary_lookup_first_branch_record(w.last(), compared, next, lt, branch),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let j = w.len()-1;
        let length = a.heap.words()[a.slots[2].value as int]@.len() as u64;
        &&& turns.len() == w.len()+7 && answers.len() == o.len()+7
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(3, expansion::lit(length)), segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if length < 2 { 7 } else { 10 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == measured[6].1 && b.vm.fuel+12 == a.vm.fuel
        &&& extended.v[j+6].active.vm.stack == seq![lt.1.0] && lt.1.0.value == (length < 2) as u64
        &&& extended.seg[j+6] == compared && extended.seg.last() == next
        &&& extended.v.last().heaps == path.v.last().heaps.push(path.v.last().heaps.last())
    }),
{
    ordinary_lookup_first_branch_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::replay_limits();
    let j = w.len()-1;
    let visit = ordinary_lookup_first_branch_turns(fs, bytes, row, lookup, w.last(), path.v.last().heaps,
        measured, compared, next, lt, branch);
    assert forall |i: int| 0 <= i < 7 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6); }
    assert forall |i: int| 0 <= i < 7 implies
        (#[trigger] visit[i]).callers == visit[0].callers by {}
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let v = extended.v;
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    assert forall |i: int| 0 <= i <= 7 implies
        (#[trigger] v[j+i]) == visit[i].launch_point(v[j+i].heaps)
            && extended.seg[j+i] == visit[i].segment by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, j+i);
        assert(turns[j+i] == visit[i]);
    }
    assert(v[j] == path.v.last());
    assert forall |i: int| 0 <= i < 7 implies ({
        let p = #[trigger] v[j+i];
        let q = v[j+i+1];
        q.heaps == if i == 1 { p.heaps.push(p.heaps.last()) } else { p.heaps }
    }) by {
        RowTrace::launch_vm_step(fs, bytes, v, j+i);
        ordinary_parse_guard_heap_step(fs, bytes, v[j+i], v[j+i+1]);
    }
    assert(v[j+7] == v.last() && turns[j+7] == turns.last());
    assert(v[j+1].heaps == v[j].heaps);
    assert(v[j+2].heaps == v[j+1].heaps.push(v[j+1].heaps.last()));
    assert(v[j+3].heaps == v[j+2].heaps);
    assert(v[j+4].heaps == v[j+3].heaps);
    assert(v[j+5].heaps == v[j+4].heaps);
    assert(v[j+6].heaps == v[j+5].heaps);
    assert(v[j+7].heaps == v[j+6].heaps);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_short_return_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        crate::procedure::valid_function(fs, PRIMITIVES@, row as int),
        fs[row as int].code@[18].kind == Kind::Local(Local::Set(6)),
        fs[lookup as int].args == 3 && fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[7].kind == Kind::Local(Local::Push(0)) && c[7].depth == 0
            &&& c[8].kind == Kind::Return && c[8].depth == 1
        }),
{
    ordinary_lookup_first_branch_code(fs, row, lookup);
    reveal(lookup_body);
    reveal(operation_site);
    assert(lookup == called_at(fs, row, 17));
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, row as int));
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 7, false, 0, 1);
}

pub(crate) open spec fn ordinary_lookup_short_start(w: Seq<ModeMachine>, row: usize, lookup: usize) -> bool {
    let call = w.len()-9;
    let caller = w[call];
    let a = w.last();
    &&& 0 <= call && caller.id == row && caller.vm.frame.pc == 17 && caller.vm.frame.base == 0
    &&& a.id == lookup && a.vm.frame.pc == 7 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
    &&& a.slots.len() == 6 && a.slots[3].value < 2
    &&& a.callers == caller.callers.push(Waiting { id: row, vm: caller.vm, slots: caller.slots })
    &&& a.vm.fuel + 15 == caller.vm.fuel
}

// Complete the short result on the original path. PC18 is still pending.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_short_return_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, fuel: usize,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_short_start(w, row, lookup), fuel + 1 == w.last().vm.fuel,
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let call = j-8;
        let a = w.last();
        let caller = w[call];
        let b = turns[j+1];
        let back = turns.last();
        let v = extended.v;
        &&& turns.len() == w.len()+2 && answers.len() == o.len()+2
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 8, ..a.vm.frame })
        &&& b.vm.stack == seq![expansion::lit(0)] && b.vm.fuel == fuel
        &&& back == (ModeMachine { id: row, vm: back.vm, slots: caller.slots, callers: caller.callers, ..a })
        &&& back.vm.frame == (crate::control::ReplayFrame { pc: 18, ..caller.vm.frame })
        &&& back.vm.stack == b.vm.stack && back.vm.fuel == fuel && back.vm.fuel+16 == caller.vm.fuel
        &&& v[call].call(fs, v[call+1]) && v[j+1].resume(fs, v[j+2])
        &&& v[j+1].callers == v[call].callers.push(v[call].active)
        &&& RowTrace::ordinary_shallower(v, call+1).index_of_first(true) == Some(j+1-call)
        &&& v[j+1].heaps == path.v.last().heaps && v.last().heaps == path.v.last().heaps
        &&& extended.seg[j+1] == a.segment && extended.seg.last() == a.segment
    }),
{
    ordinary_lookup_short_return_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let j = w.len()-1;
    let call = j-8;
    let a = w.last();
    let caller = w[call];
    let p = path.v.last();
    let heaps = p.heaps;
    let b = ordinary_parse_push(fs, bytes, a, heaps, 0, fuel);
    launch_data_edge(fs, bytes, a, b, heaps);
    let (back, resumed) = ordinary_parse_resume(fs, bytes, b, heaps, caller);
    let q = b.launch_point(heaps);
    assert(q.active.kind(fs) == Kind::Return);
    assert(RowTrace::ordinary_operation(fs, bytes, q, resumed, b.segment, back.segment));
    let visit = seq![a, b, back];
    assert forall |i: int| 0 <= i < 2 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(visit[0] == a && visit[1] == b && visit[2] == back);
    }
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    assert(turns[j+1] == b && turns[j+2] == back && turns.last() == back);
    let v = path.v.push(q).push(resumed);
    let seg = path.seg.push(b.segment).push(back.segment);
    assert(v.take(path.v.len() as int) =~= path.v && seg.take(path.seg.len() as int) =~= path.seg);
    assert forall |i: int| 0 <= i < v.len()-1 implies
        #[trigger] v[i].vm_step(fs, bytes, v[i+1])
        && RowTrace::ordinary_operation(fs, bytes, v[i], v[i+1], seg[i], seg[i+1]) by {
        if i < j {
            assert(path.v[i].vm_step(fs, bytes, path.v[i+1]));
            assert(RowTrace::ordinary_operation(fs, bytes, path.v[i], path.v[i+1], path.seg[i], path.seg[i+1]));
        } else {
            assert(v[j] == p && v[j+1] == q && v[j+2] == resumed);
            assert(seg[j] == a.segment && seg[j+1] == b.segment && seg[j+2] == back.segment);
        }
    }
    assert forall |i: int| 0 <= i < v.len() implies ({
        let x = #[trigger] v[i];
        &&& x == turns[i].launch_point(x.heaps) && seg[i] == turns[i].segment
        &&& x.heaps.len() > 0 && crate::mode_heap::same_contents(&x.heaps.last(), &turns[i].heap)
    }) by {
        if i <= j { assert(v[i] == path.v[i] && turns[i] == w[i]); }
    }
    assert(vm_entry(fs, v));
    assert(vm_prefix(fs, bytes, v) && RowTrace::ordinary_edges(fs, bytes, v, seg));
    let extended = DrivePath { v, seg, ..path };
    assert(mode_zero_parse_prefix(fs, bytes, turns, extended));
    let saved = v[call];
    assert(saved == caller.launch_point(saved.heaps));
    assert(saved.active.kind(fs) == Kind::Call(lookup) && saved.active.vm_ticks(fs) == 3);
    RowTrace::launch_vm_step(fs, bytes, v, call);
    assert(saved.call(fs, v[call+1]));
    assert(resumed.callers == saved.callers && resumed.active.slots == saved.active.slots);
    assert(q.callers =~= saved.callers.push(saved.active));
    RowTrace::ordinary_call_wait(fs, bytes, v, call, call+1, j+1);
    let first = RowTrace::ordinary_walk_call_return(fs, bytes, v, call, j+2);
    assert(first == j+2);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_long_first_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[10].kind == Kind::Local(Local::Get(2)) && c[10].depth == 0
            &&& c[11].kind == Kind::Local(Local::Push(0)) && c[11].depth == 1
            &&& c[12].kind == Kind::Op(14) && c[12].depth == 2
            &&& c[13].kind == Kind::Local(Local::Get(3)) && c[13].depth == 1
        }),
{
    ordinary_lookup_first_branch_code(fs, row, lookup);
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 10, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 11, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 12, false, 2, 1);
}

pub(crate) open spec fn ordinary_lookup_long_first_start(a: ModeMachine, lookup: usize) -> bool {
    let word = a.slots[2].value;
    let cells = a.heap.words()[word as int]@;
    &&& a.id == lookup && a.vm.frame.pc == 10 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
    &&& a.slots.len() == 6 && a.slots[3] == expansion::lit(cells.len() as u64)
    &&& a.heap.handle(word as int) && !crate::buffer_rules::is_stream_spec(0, word)
    &&& 2 <= cells.len() <= u64::MAX
}

pub(crate) open spec fn ordinary_lookup_long_first_measured(
    a: ModeMachine, measures: Seq<(Seq<u64>, u64)>,
) -> bool {
    let word = a.slots[2].value;
    let first = a.heap.words()[word as int]@[0];
    &&& measures.len() == 3
    &&& measures[0].0 == seq![word] && measures[0].1+1 == a.vm.fuel
    &&& measures[1].0 == seq![word, 0u64] && measures[1].1+2 == a.vm.fuel
    &&& measures[2].0 == seq![first] && measures[2].1+6 == a.vm.fuel
}

// Read the first word cell used by the original slot calculation.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_long_first_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, measures: Seq<(Seq<u64>, u64)>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_long_first_start(w.last(), lookup),
        ordinary_lookup_long_first_measured(w.last(), measures),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let first = a.heap.words()[a.slots[2].value as int]@[0];
        let v = extended.v;
        &&& turns.len() == w.len()+3 && answers.len() == o.len()+3
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns[j+2].vm.stack == seq![a.slots[2], expansion::lit(0)]
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 13, ..a.vm.frame })
        &&& b.vm.stack == seq![expansion::lit(first)] && b.vm.fuel == measures[2].1
        &&& b.vm.fuel+6 == a.vm.fuel
        &&& v[j+2].heaps == path.v.last().heaps && v.last().heaps == v[j+2].heaps.push(v[j+2].heaps.last())
        &&& extended.seg.last() == path.seg.last()
    }),
{
    ordinary_lookup_long_first_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::replay_limits();
    let j = w.len()-1;
    let a = w.last();
    let heaps = path.v.last().heaps;
    let (got, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 2, measures[0].1 as usize);
    let zero = ordinary_parse_push(fs, bytes, got, heaps, 0, measures[1].1 as usize);
    assert(zero.vm.stack =~= seq![a.slots[2], expansion::lit(0)]);
    let first = measures[2].0[0];
    let read = ordinary_parse_read_word(fs, bytes, zero, heaps, 14, first, measures[2].1 as usize);
    assert(read.vm.stack =~= seq![expansion::lit(first)]);
    let visit = seq![a, got, zero, read];
    assert forall |i: int| 0 <= i < 3 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert forall |i: int| 0 <= i < 3 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
        &&& p.callers == visit[0].callers
    }) by { assert(i == 0 || i == 1 || i == 2); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+2] == zero && turns[j+3] == read && turns.last() == read);
    let v = extended.v;
    reveal(mode_zero_parse_prefix);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+3);
    assert(v[j] == path.v.last());
    assert(v[j+2].active.kind(fs) == Kind::Op(14));
    assert forall |i: int| j <= i < j+2 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(i == j || i == j+1);
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+2);
    RowTrace::launch_vm_step(fs, bytes, v, j+2);
    ordinary_field_byte_history(fs, bytes, v[j+2], v[j+3]);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_slot_prefix_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[13].kind == Kind::Local(Local::Get(3)) && c[13].depth == 1
            &&& c[14].kind == Kind::Local(Local::Push(12)) && c[14].depth == 2
            &&& c[15].kind == Kind::Op(2) && c[15].depth == 3
            &&& c[16].kind == Kind::Op(0) && c[16].depth == 2
            &&& c[17].kind == Kind::Local(Local::Get(2)) && c[17].depth == 1
        }),
{
    ordinary_lookup_long_first_code(fs, row, lookup);
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    crate::audit_rules::numeric_row(2);
    crate::audit_rules::numeric_row(0);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 13, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 14, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 15, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 16, false, 2, 1);
}

pub(crate) open spec fn ordinary_lookup_slot_prefix_start(a: ModeMachine, lookup: usize) -> bool {
    let word = a.slots[2].value;
    let cells = a.heap.words()[word as int]@;
    &&& a.id == lookup && a.vm.frame.pc == 13 && a.vm.frame.base == 0
    &&& a.slots.len() == 6 && a.slots[3] == expansion::lit(cells.len() as u64)
    &&& a.heap.handle(word as int) && !crate::buffer_rules::is_stream_spec(0, word)
    &&& 2 <= cells.len() <= u64::MAX
    &&& a.vm.stack == seq![expansion::lit(cells[0])]
}

pub(crate) open spec fn ordinary_lookup_slot_prefix_measured(
    a: ModeMachine, steps: Seq<(Seq<u64>, u64)>,
) -> bool {
    let first = a.vm.stack[0].value;
    let length = a.slots[3].value;
    &&& steps.len() == 4
    &&& steps[0].0 == seq![first, length] && steps[0].1+1 == a.vm.fuel
    &&& steps[1].0 == seq![first, length, 12u64] && steps[1].1+2 == a.vm.fuel
    &&& steps[2].0.len() == 2 && steps[2].0[0] == first && steps[2].1+6 == a.vm.fuel
    &&& crate::audit_rules::word_result(2, length, 12, steps[2].0[1])
    &&& steps[3].0.len() == 1 && steps[3].1+10 == a.vm.fuel
    &&& crate::audit_rules::word_result(0, first, steps[2].0[1], steps[3].0[0])
}

// The first cell stays on the stack through multiplication. The following
// addition consumes that same cell and the exact word written by the multiply.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_slot_prefix_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    mul: OrdinarySpaceReceipt, add: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_slot_prefix_start(w.last(), lookup),
        ordinary_lookup_slot_prefix_measured(w.last(), steps),
        ordinary_space_numeric(w.last().segment, 2, w.last().slots[3], expansion::lit(12), mul),
        ordinary_space_numeric(mul.2, 0, w.last().vm.stack[0], mul.1.0, add),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        let seg = extended.seg;
        &&& turns.len() == w.len()+4 && answers.len() == o.len()+4
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns[j+2].vm.stack == seq![a.vm.stack[0], a.slots[3], expansion::lit(12)]
        &&& turns[j+3].vm.stack == seq![a.vm.stack[0], mul.1.0]
        &&& b == (ModeMachine { vm: b.vm, segment: add.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 17, ..a.vm.frame })
        &&& b.vm.stack == seq![add.1.0] && b.vm.fuel == steps[3].1 && b.vm.fuel+10 == a.vm.fuel
        &&& v.last().heaps == path.v.last().heaps
        &&& seg[j+2] == a.segment && seg[j+3] == mul.2 && seg.last() == add.2
        &&& record_result(Kind::Op(2), v[j+2].active.vm, v[j+3].active.vm, &seg[j+2], &seg[j+3])
        &&& record_result(Kind::Op(0), v[j+3].active.vm, v[j+4].active.vm, &seg[j+3], &seg[j+4])
    }),
{
    ordinary_lookup_slot_prefix_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let j = w.len()-1;
    let heaps = path.v.last().heaps;
    let (length, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 3, steps[0].1 as usize);
    let args = ordinary_parse_push(fs, bytes, length, heaps, 12, steps[1].1 as usize);
    assert(args.vm.stack =~= seq![a.vm.stack[0], a.slots[3], expansion::lit(12)]);
    assert(steps[2].0.take(1) =~= values(args.vm.stack.take(1)));
    let product = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 2, steps[2], mul.2, (mul.0, mul.1));
    assert(product.vm.stack =~= seq![a.vm.stack[0], mul.1.0]);
    assert(steps[3].0.take(0) =~= values(product.vm.stack.take(0)));
    let sum = ordinary_parse_recorded_binary(fs, bytes, product, heaps, 0, steps[3], add.2, (add.0, add.1));
    assert(sum.vm.stack =~= seq![add.1.0]);
    let visit = seq![a, length, args, product, sum];
    assert forall |i: int| 0 <= i < 4 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    assert forall |i: int| 0 <= i < 4 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
        &&& p.callers == visit[0].callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let v = extended.v;
    assert(turns[j+2] == args && turns[j+3] == product && turns[j+4] == sum && turns.last() == sum);
    reveal(mode_zero_parse_prefix);
    assert forall |i: int| j <= i < j+4 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(i == j || i == j+1 || i == j+2 || i == j+3);
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+4);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+3);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+4);
    assert(v[j+2].active.kind(fs) == Kind::Op(2) && v[j+3].active.kind(fs) == Kind::Op(0));
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+2);
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+3);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_tail_cell_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[17].kind == Kind::Local(Local::Get(2)) && c[17].depth == 1
            &&& c[18].kind == Kind::Local(Local::Get(3)) && c[18].depth == 2
            &&& c[19].kind == Kind::Local(Local::Push(1)) && c[19].depth == 3
            &&& c[20].kind == Kind::Op(1) && c[20].depth == 4
            &&& c[21].kind == Kind::Op(14) && c[21].depth == 3
            &&& c[22].kind == Kind::Local(Local::Push(4)) && c[22].depth == 2
        }),
{
    ordinary_lookup_slot_prefix_code(fs, row, lookup);
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    crate::audit_rules::numeric_row(1);
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 17, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 18, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 19, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 20, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 21, false, 2, 1);
}

pub(crate) open spec fn ordinary_lookup_tail_cell_start(a: ModeMachine, lookup: usize) -> bool {
    let word = a.slots[2].value;
    let cells = a.heap.words()[word as int]@;
    &&& a.id == lookup && a.vm.frame.pc == 17 && a.vm.frame.base == 0 && a.vm.stack.len() == 1
    &&& a.slots.len() == 6 && a.slots[3] == expansion::lit(cells.len() as u64)
    &&& a.heap.handle(word as int) && !crate::buffer_rules::is_stream_spec(0, word)
    &&& 2 <= cells.len() <= usize::MAX
}

pub(crate) open spec fn ordinary_lookup_tail_cell_measured(
    a: ModeMachine, steps: Seq<(Seq<u64>, u64)>,
) -> bool {
    let sum = a.vm.stack[0].value;
    let word = a.slots[2].value;
    let size = a.slots[3].value;
    let cells = a.heap.words()[word as int]@;
    let index = (size-1) as u64;
    &&& steps.len() == 5
    &&& steps[0].0 == seq![sum, word] && steps[0].1+1 == a.vm.fuel
    &&& steps[1].0 == seq![sum, word, size] && steps[1].1+2 == a.vm.fuel
    &&& steps[2].0 == seq![sum, word, size, 1u64] && steps[2].1+3 == a.vm.fuel
    &&& steps[3].0 == seq![sum, word, index] && steps[3].1+7 == a.vm.fuel
    &&& steps[4].0 == seq![sum, cells[index as int]] && steps[4].1+11 == a.vm.fuel
}

// Consume the last index produced by the original subtract, with the
// partial sum saved below the two operands of At.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_tail_cell_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    minus: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_tail_cell_start(w.last(), lookup), ordinary_lookup_tail_cell_measured(w.last(), steps),
        ordinary_space_numeric(w.last().segment, 1, w.last().slots[3], expansion::lit(1), minus),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let cells = a.heap.words()[a.slots[2].value as int]@;
        let v = extended.v;
        let seg = extended.seg;
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns[j+3].vm.stack == seq![a.vm.stack[0], a.slots[2], a.slots[3], expansion::lit(1)]
        &&& turns[j+4].vm.stack == seq![a.vm.stack[0], a.slots[2], minus.1.0]
        &&& minus.1.0.value+1 == cells.len() && expansion::sourced(&seg[j+4], minus.1.0)
        &&& record_result(Kind::Op(1), v[j+3].active.vm, v[j+4].active.vm, &seg[j+3], &seg[j+4])
        &&& b == (ModeMachine { vm: b.vm, segment: minus.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 22, ..a.vm.frame })
        &&& b.vm.stack == seq![a.vm.stack[0], expansion::lit(cells.last())]
        &&& b.vm.fuel == steps[4].1 && b.vm.fuel+11 == a.vm.fuel
        &&& v[j+4].heaps == path.v.last().heaps && v.last().heaps == v[j+4].heaps.push(v[j+4].heaps.last())
        &&& seg[j+3] == a.segment && seg[j+4] == minus.2 && seg.last() == minus.2
    }),
{
    ordinary_lookup_tail_cell_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::replay_limits();
    let a = w.last();
    let j = w.len()-1;
    let heaps = path.v.last().heaps;
    let (word, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 2, steps[0].1 as usize);
    let (size, _) = ordinary_launch_tail_get(fs, bytes, word, heaps, 3, steps[1].1 as usize);
    let args = ordinary_parse_push(fs, bytes, size, heaps, 1, steps[2].1 as usize);
    let cells = a.heap.words()[a.slots[2].value as int]@;
    assert(args.vm.stack =~= seq![a.vm.stack[0], a.slots[2], a.slots[3], expansion::lit(1)]);
    let last = cells.len() - 1;
    assert(last % 0x10000000000000000 == last);
    assert(steps[3].0.take(2) =~= values(args.vm.stack.take(2)));
    let index = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 1, steps[3], minus.2, (minus.0, minus.1));
    assert(index.vm.stack =~= seq![a.vm.stack[0], a.slots[2], minus.1.0]);
    assert(values(index.vm.stack)[2] == minus.1.0.value && minus.1.0.value == last);
    let tail = steps[4].0[1];
    let read = ordinary_parse_read_word(fs, bytes, index, heaps, 14, tail, steps[4].1 as usize);
    assert(read.vm.stack =~= seq![a.vm.stack[0], expansion::lit(cells.last())]);
    let visit = seq![a, word, size, args, index, read];
    assert forall |i: int| 0 <= i < 5 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert forall |i: int| 0 <= i < 5 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
        &&& p.callers == visit[0].callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+3] == args && turns[j+4] == index && turns[j+5] == read && turns.last() == read);
    let v = extended.v;
    reveal(mode_zero_parse_prefix);
    assert forall |i: int| j <= i < j+4 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
        assert(i == j || i == j+1 || i == j+2 || i == j+3);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+4);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+3);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+4);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+5);
    assert(v[j+3].active.kind(fs) == Kind::Op(1) && v[j+4].active.kind(fs) == Kind::Op(14));
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+3);
    RowTrace::launch_vm_step(fs, bytes, v, j+4);
    ordinary_field_byte_history(fs, bytes, v[j+4], v[j+5]);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_slot_store_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[22].kind == Kind::Local(Local::Push(4)) && c[22].depth == 2
            &&& c[23].kind == Kind::Op(5) && c[23].depth == 3
            &&& c[24].kind == Kind::Op(1) && c[24].depth == 2
            &&& c[25].kind == Kind::Local(Local::Push(63)) && c[25].depth == 1
            &&& c[26].kind == Kind::Op(7) && c[26].depth == 2
            &&& c[27].kind == Kind::Local(Local::Set(4)) && c[27].depth == 1
            &&& c[28].kind == Kind::Local(Local::Get(1)) && c[28].depth == 0
        }),
{
    ordinary_lookup_tail_cell_code(fs, row, lookup);
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    crate::audit_rules::numeric_row(5);
    crate::audit_rules::numeric_row(1);
    crate::audit_rules::numeric_row(7);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 22, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 23, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 24, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 25, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 26, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 27, false, 1, 0);
}

pub(crate) open spec fn ordinary_lookup_slot_store_start(a: ModeMachine, lookup: usize) -> bool {
    let word = a.slots[2].value;
    let cells = a.heap.words()[word as int]@;
    &&& a.id == lookup && a.vm.frame.pc == 22 && a.vm.frame.base == 0 && a.slots.len() == 6
    &&& a.heap.handle(word as int) && 2 <= cells.len() <= usize::MAX
    &&& a.slots[3] == expansion::lit(cells.len() as u64)
    &&& a.vm.stack.len() == 2 && a.vm.stack[1] == expansion::lit(cells.last())
}

pub(crate) open spec fn ordinary_lookup_slot_store_measured(
    a: ModeMachine, steps: Seq<(Seq<u64>, u64)>,
) -> bool {
    let sum = a.vm.stack[0].value;
    let tail = a.vm.stack[1].value;
    let shifted = tail << 4u64;
    &&& steps.len() == 6
    &&& steps[0].0 == seq![sum, tail, 4u64] && steps[0].1+1 == a.vm.fuel
    &&& steps[1].0 == seq![sum, shifted] && steps[1].1+5 == a.vm.fuel
    &&& steps[2].0.len() == 1 && steps[2].1+9 == a.vm.fuel
    &&& crate::audit_rules::word_result(1, sum, shifted, steps[2].0[0])
    &&& steps[3].0 == seq![steps[2].0[0], 63u64] && steps[3].1+10 == a.vm.fuel
    &&& steps[4].0 == seq![steps[2].0[0] & 63u64] && steps[4].1+14 == a.vm.fuel
    &&& steps[5].0.len() == 0 && steps[5].1+15 == a.vm.fuel
}

// Store the word written by Meet, with all three numeric receipts tied to
// their actual positions in the original lookup.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_slot_store_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    shift: OrdinarySpaceReceipt, minus: OrdinarySpaceReceipt, mask: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_slot_store_start(w.last(), lookup), ordinary_lookup_slot_store_measured(w.last(), steps),
        ordinary_space_numeric(w.last().segment, 5, w.last().vm.stack[1], expansion::lit(4), shift),
        ordinary_space_numeric(shift.2, 1, w.last().vm.stack[0], shift.1.0, minus),
        ordinary_space_numeric(minus.2, 7, minus.1.0, expansion::lit(63), mask),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let v = extended.v;
        let seg = extended.seg;
        &&& turns.len() == w.len()+6 && answers.len() == o.len()+6
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns[j+1].vm.stack == seq![a.vm.stack[0], a.vm.stack[1], expansion::lit(4)]
        &&& turns[j+2].vm.stack == seq![a.vm.stack[0], shift.1.0]
        &&& turns[j+3].vm.stack == seq![minus.1.0]
        &&& turns[j+4].vm.stack == seq![minus.1.0, expansion::lit(63)]
        &&& turns[j+5].vm.stack == seq![mask.1.0]
        &&& record_result(Kind::Op(5), v[j+1].active.vm, v[j+2].active.vm, &seg[j+1], &seg[j+2])
        &&& record_result(Kind::Op(1), v[j+2].active.vm, v[j+3].active.vm, &seg[j+2], &seg[j+3])
        &&& record_result(Kind::Op(7), v[j+4].active.vm, v[j+5].active.vm, &seg[j+4], &seg[j+5])
        &&& b == (ModeMachine { vm: b.vm, slots: a.slots.update(4, mask.1.0), segment: mask.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 28, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == steps[5].1 && b.vm.fuel+15 == a.vm.fuel
        &&& mask.1.0.value < 64 && expansion::sourced(&seg.last(), mask.1.0)
        &&& v.last().heaps == path.v.last().heaps
        &&& seg[j+1] == a.segment && seg[j+2] == shift.2 && seg[j+3] == minus.2
        &&& seg[j+4] == minus.2 && seg[j+5] == mask.2 && seg.last() == mask.2
    }),
{
    ordinary_lookup_slot_store_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let j = w.len()-1;
    let heaps = path.v.last().heaps;
    let shift_args = ordinary_parse_push(fs, bytes, a, heaps, 4, steps[0].1 as usize);
    assert(shift_args.vm.stack =~= seq![a.vm.stack[0], a.vm.stack[1], expansion::lit(4)]);
    assert(steps[1].0.take(1) =~= values(shift_args.vm.stack.take(1)));
    let shifted = ordinary_parse_recorded_binary(fs, bytes, shift_args, heaps, 5, steps[1], shift.2, (shift.0, shift.1));
    assert(shifted.vm.stack =~= seq![a.vm.stack[0], shift.1.0]);
    assert(steps[2].0.take(0) =~= values(shifted.vm.stack.take(0)));
    let difference = ordinary_parse_recorded_binary(fs, bytes, shifted, heaps, 1, steps[2], minus.2, (minus.0, minus.1));
    assert(difference.vm.stack =~= seq![minus.1.0]);
    let mask_args = ordinary_parse_push(fs, bytes, difference, heaps, 63, steps[3].1 as usize);
    assert(mask_args.vm.stack =~= seq![minus.1.0, expansion::lit(63)]);
    assert(steps[4].0.take(0) =~= values(mask_args.vm.stack.take(0)));
    let masked = ordinary_parse_recorded_binary(fs, bytes, mask_args, heaps, 7, steps[4], mask.2, (mask.0, mask.1));
    assert(masked.vm.stack =~= seq![mask.1.0]);
    let (stored, _) = ordinary_parse_init_store(fs, bytes, masked, heaps, 4, steps[5].1 as usize);
    let value = steps[2].0[0];
    assert(value & 63u64 < 64u64) by (bit_vector);
    let visit = seq![a, shift_args, shifted, difference, mask_args, masked, stored];
    assert forall |i: int| 0 <= i < 6 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    assert forall |i: int| 0 <= i < 6 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
        &&& p.callers == visit[0].callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let v = extended.v;
    reveal(mode_zero_parse_prefix);
    assert forall |i: int| j <= i <= j+6 implies ({
        let k = (#[trigger] v[i]).active.kind(fs);
        &&& i < j+6 ==> !buffer_kind(k)
        &&& v[i].active.id == visit[i-j].id && v[i].active.vm == visit[i-j].vm
        &&& extended.seg[i] == visit[i-j].segment
    }) by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        ordinary_parse_row_frame(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
        assert(i == j || i == j+1 || i == j+2 || i == j+3 || i == j+4 || i == j+5 || i == j+6);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+6);
    assert(v[j+1].active.kind(fs) == Kind::Op(5) && v[j+2].active.kind(fs) == Kind::Op(1));
    assert(v[j+4].active.kind(fs) == Kind::Op(7));
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+1);
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+2);
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+4);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_index_read_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[28].kind == Kind::Local(Local::Get(1)) && c[28].depth == 0
            &&& c[29].kind == Kind::Local(Local::Get(4)) && c[29].depth == 1
            &&& c[30].kind == Kind::Op(14) && c[30].depth == 2
            &&& c[31].kind == Kind::Local(Local::Push(48)) && c[31].depth == 1
        }),
{
    ordinary_lookup_slot_store_code(fs, row, lookup);
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 28, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 29, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 30, false, 2, 1);
}

pub(crate) open spec fn ordinary_lookup_index_read_start(a: ModeMachine, lookup: usize) -> bool {
    let table = a.slots[1].value;
    let cells = a.heap.words()[table as int]@;
    &&& a.id == lookup && a.vm.frame.pc == 28 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
    &&& a.slots.len() == 6 && a.slots[4].value < 64 && expansion::sourced(&a.segment, a.slots[4])
    &&& a.heap.handle(table as int) && !crate::buffer_rules::is_stream_spec(0, table)
    &&& cells.len() == 64
}

pub(crate) open spec fn ordinary_lookup_index_read_measured(
    a: ModeMachine, measures: Seq<(Seq<u64>, u64)>,
) -> bool {
    let table = a.slots[1].value;
    let candidate = a.heap.words()[table as int]@[a.slots[4].value as int];
    &&& measures.len() == 3
    &&& measures[0].0 == seq![table] && measures[0].1+1 == a.vm.fuel
    &&& measures[1].0 == seq![table, a.slots[4].value] && measures[1].1+2 == a.vm.fuel
    &&& measures[2].0 == seq![candidate] && measures[2].1+6 == a.vm.fuel
}

// Read the encoded candidate from the original lookup's index table.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_index_read_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, measures: Seq<(Seq<u64>, u64)>,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_index_read_start(w.last(), lookup),
        ordinary_lookup_index_read_measured(w.last(), measures),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let candidate = a.heap.words()[a.slots[1].value as int]@[a.slots[4].value as int];
        let v = extended.v;
        &&& turns.len() == w.len()+3 && answers.len() == o.len()+3
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns[j+1].vm.stack == seq![a.slots[1]]
        &&& turns[j+2].vm.stack == seq![a.slots[1], a.slots[4]]
        &&& v[j+2].active.vm.stack == seq![a.slots[1], a.slots[4]]
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 31, ..a.vm.frame })
        &&& b.vm.stack == seq![expansion::lit(candidate)] && b.vm.fuel == measures[2].1
        &&& b.vm.fuel+6 == a.vm.fuel
        &&& expansion::sourced(&extended.seg.last(), b.slots[4])
        &&& v[j+2].heaps == path.v.last().heaps && v.last().heaps == v[j+2].heaps.push(v[j+2].heaps.last())
        &&& extended.seg[j+1] == a.segment && extended.seg[j+2] == a.segment
        &&& extended.seg.last() == path.seg.last()
    }),
{
    ordinary_lookup_index_read_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::replay_limits();
    let j = w.len()-1;
    let a = w.last();
    let heaps = path.v.last().heaps;
    let (got, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 1, measures[0].1 as usize);
    let (positioned, _) = ordinary_launch_tail_get(fs, bytes, got, heaps, 4, measures[1].1 as usize);
    assert(positioned.vm.stack =~= seq![a.slots[1], a.slots[4]]);
    let candidate = measures[2].0[0];
    let read = ordinary_parse_read_word(fs, bytes, positioned, heaps, 14, candidate, measures[2].1 as usize);
    assert(read.vm.stack =~= seq![expansion::lit(candidate)]);
    let visit = seq![a, got, positioned, read];
    assert forall |i: int| 0 <= i < 3 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert forall |i: int| 0 <= i < 3 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
        &&& p.callers == visit[0].callers
    }) by { assert(i == 0 || i == 1 || i == 2); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+1] == got && turns[j+2] == positioned && turns[j+3] == read && turns.last() == read);
    let v = extended.v;
    reveal(mode_zero_parse_prefix);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+1);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+3);
    ordinary_parse_row_frame(fs, bytes, turns, extended, j+2);
    assert(v[j+2].active.vm.stack == positioned.vm.stack);
    assert(v[j] == path.v.last());
    assert(v[j+2].active.kind(fs) == Kind::Op(14));
    assert forall |i: int| j <= i < j+2 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(i == j || i == j+1);
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+2);
    RowTrace::launch_vm_step(fs, bytes, v, j+2);
    ordinary_field_byte_history(fs, bytes, v[j+2], v[j+3]);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_hit_branch_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[31].kind == Kind::Local(Local::Push(48)) && c[31].depth == 1
            &&& c[32].kind == Kind::Op(1) && c[32].depth == 2
            &&& c[33].kind == Kind::Local(Local::Set(5)) && c[33].depth == 1
            &&& c[34].kind == Kind::Local(Local::Get(5)) && c[34].depth == 0
            &&& c[35].kind == Kind::If(48) && c[35].depth == 1
            &&& c[36].kind == Kind::Local(Local::Get(0)) && c[36].depth == 0
            &&& c[48].kind == Kind::Local(Local::Push(0)) && c[48].depth == 0
        }),
{
    ordinary_lookup_index_read_code(fs, row, lookup);
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    crate::audit_rules::numeric_row(1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 31, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 32, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 33, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 34, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 35, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 35, false, 1, 0);
}

pub(crate) open spec fn ordinary_lookup_hit_branch_start(a: ModeMachine, lookup: usize) -> bool {
    &&& a.id == lookup && a.vm.frame.pc == 31 && a.vm.frame.base == 0
    &&& a.vm.stack.len() == 1 && a.slots.len() == 6
}

pub(crate) open spec fn ordinary_lookup_hit_branch_measured(
    a: ModeMachine, steps: Seq<(Seq<u64>, u64)>,
) -> bool {
    let raw = a.vm.stack[0].value;
    &&& steps.len() == 5
    &&& steps[0].0 == seq![raw, 48u64] && steps[0].1+1 == a.vm.fuel
    &&& steps[1].0.len() == 1 && steps[1].1+5 == a.vm.fuel
    &&& crate::audit_rules::word_result(1, raw, 48, steps[1].0[0])
    &&& steps[2].0.len() == 0 && steps[2].1+6 == a.vm.fuel
    &&& steps[3].0 == steps[1].0 && steps[3].1+7 == a.vm.fuel
    &&& steps[4].0.len() == 0 && steps[4].1+8 == a.vm.fuel
}

// Store and reload the same subtraction word before recording the branch.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_hit_branch_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    minus: OrdinarySpaceReceipt, next: ReplaySegment, branch: OrdinaryRecordedWrite,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_hit_branch_start(w.last(), lookup), ordinary_lookup_hit_branch_measured(w.last(), steps),
        ordinary_space_numeric(w.last().segment, 1, w.last().vm.stack[0], expansion::lit(48), minus),
        next.shaped(), expansion::sourced(&next, minus.1.0),
        expansion::transition(&minus.2, &next, expansion::Expansion::Condition(minus.1.0), Ok((branch.0, Some(branch.1)))),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let hit = minus.1.0;
        let locals = a.slots.update(5, hit);
        let v = extended.v;
        let seg = extended.seg;
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns[j+1].vm.stack == seq![a.vm.stack[0], expansion::lit(48)]
        &&& turns[j+2].vm.stack == seq![hit]
        &&& turns[j+3].slots == locals && turns[j+3].vm.stack.len() == 0
        &&& v[j+4].active.vm.stack == seq![hit]
        &&& turns[j+4] == (ModeMachine { vm: turns[j+4].vm, slots: locals, segment: minus.2, ..a })
        &&& turns[j+4].vm.frame == (crate::control::ReplayFrame { pc: 35, ..a.vm.frame })
        &&& turns[j+4].vm.stack == seq![hit] && turns[j+4].vm.fuel == b.vm.fuel+1
        &&& hit.value == steps[1].0[0] && hit.value == a.vm.stack[0].value.wrapping_sub(48)
        &&& record_result(Kind::Op(1), v[j+1].active.vm, v[j+2].active.vm, &seg[j+1], &seg[j+2])
        &&& expansion::transition(&seg[j+4], &seg[j+5], expansion::Expansion::Condition(hit),
            Ok((branch.0, Some(branch.1))))
        &&& b == (ModeMachine { vm: b.vm, slots: locals, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: if hit.value == 0 { 48 } else { 36 }, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == steps[4].1 && b.vm.fuel+8 == a.vm.fuel
        &&& v.last().heaps == path.v.last().heaps
        &&& seg[j+1] == a.segment && seg[j+2] == minus.2 && seg[j+4] == minus.2 && seg.last() == next
    }),
{
    ordinary_lookup_hit_branch_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let a = w.last();
    let j = w.len()-1;
    let heaps = path.v.last().heaps;
    let args = ordinary_parse_push(fs, bytes, a, heaps, 48, steps[0].1 as usize);
    assert(args.vm.stack =~= seq![a.vm.stack[0], expansion::lit(48)]);
    assert(steps[1].0.take(0) =~= values(args.vm.stack.take(0)));
    let difference = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 1, steps[1], minus.2, (minus.0, minus.1));
    assert(difference.vm.stack =~= seq![minus.1.0]);
    let (stored, _) = ordinary_parse_init_store(fs, bytes, difference, heaps, 5, steps[2].1 as usize);
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, stored, heaps, 5, steps[3].1 as usize);
    assert(loaded.vm.stack =~= seq![minus.1.0]);
    let decided = ordinary_parse_recorded_if(fs, bytes, loaded, heaps, 48, steps[4].1 as usize, next, branch);
    let visit = seq![a, args, difference, stored, loaded, decided];
    assert forall |i: int| 0 <= i < 5 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert forall |i: int| 0 <= i < 5 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
        &&& p.callers == visit[0].callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let v = extended.v;
    reveal(mode_zero_parse_prefix);
    assert forall |i: int| j <= i <= j+5 implies ({
        let k = (#[trigger] v[i]).active.kind(fs);
        &&& i < j+5 ==> !buffer_kind(k)
        &&& v[i].active.id == visit[i-j].id && v[i].active.vm == visit[i-j].vm
        &&& extended.seg[i] == visit[i-j].segment
    }) by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        ordinary_parse_row_frame(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
        assert(i == j || i == j+1 || i == j+2 || i == j+3 || i == j+4 || i == j+5);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+5);
    assert(v[j+1].active.kind(fs) == Kind::Op(1));
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+1);
    assert(turns[j+4] == loaded && turns[j+5] == decided);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_zero_return_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        crate::procedure::valid_function(fs, PRIMITIVES@, row as int),
        fs[row as int].code@[18].kind == Kind::Local(Local::Set(6)),
        fs[lookup as int].args == 3 && fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[35].kind == Kind::If(48)
            &&& c[48].kind == Kind::Local(Local::Push(0)) && c[48].depth == 0
            &&& c[49].kind == Kind::Finish && c[49].depth == 1
        }),
{
    ordinary_lookup_hit_branch_code(fs, row, lookup);
    reveal(lookup_body);
    reveal(operation_site);
    assert(lookup == called_at(fs, row, 17));
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, row as int));
    let code = fs[lookup as int].code@;
    assert(code[48].depth == 0 && code[49].kind == Kind::Finish);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 48, false, 0, 1);
    assert(code[49].depth == 1);
}

// PC48 is also a target of the later name comparison. Require the actual
// preceding PC35 and its stored subtraction word for this return.
pub(crate) open spec fn ordinary_lookup_zero_return_start(
    w: Seq<ModeMachine>, row: usize, lookup: usize,
) -> bool {
    let j = w.len()-1;
    let call = j-34;
    let a = w.last();
    let tested = w[j-1];
    let caller = w[call];
    &&& 0 <= call && caller.id == row && caller.vm.frame.pc == 17 && caller.vm.frame.base == 0
    &&& a.id == lookup && a.vm.frame.pc == 48 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
    &&& a.slots.len() == 6 && a.slots[5].value == 0
    &&& a == (ModeMachine { vm: a.vm, segment: a.segment, ..tested })
    &&& tested.vm.frame == (crate::control::ReplayFrame { pc: 35, ..a.vm.frame })
    &&& tested.vm.stack == seq![a.slots[5]] && tested.vm.fuel == a.vm.fuel+1
    &&& a.callers == caller.callers.push(Waiting { id: row, vm: caller.vm, slots: caller.slots })
    &&& a.vm.fuel + 71 == caller.vm.fuel
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_zero_return_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, fuel: usize,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), operation_site(fs[row as int].code@),
        18 < fs[row as int].code@.len() <= usize::MAX,
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_zero_return_start(w, row, lookup), fuel + 1 == w.last().vm.fuel,
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let call = j-34;
        let a = w.last();
        let caller = w[call];
        let b = turns[j+1];
        let back = turns.last();
        let v = extended.v;
        &&& turns.len() == w.len()+2 && answers.len() == o.len()+2
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& b == (ModeMachine { vm: b.vm, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 49, ..a.vm.frame })
        &&& b.vm.stack == seq![expansion::lit(0)] && b.vm.fuel == fuel
        &&& back == (ModeMachine { id: row, vm: back.vm, slots: caller.slots, callers: caller.callers, ..a })
        &&& back.vm.frame == (crate::control::ReplayFrame { pc: 18, ..caller.vm.frame })
        &&& back.vm.stack == b.vm.stack && back.vm.fuel == fuel && back.vm.fuel+72 == caller.vm.fuel
        &&& v[call].call(fs, v[call+1]) && v[j+1].resume(fs, v[j+2])
        &&& v[j+1].callers == v[call].callers.push(v[call].active)
        &&& RowTrace::ordinary_shallower(v, call+1).index_of_first(true) == Some(35)
        &&& v[j+1].heaps == path.v.last().heaps && v.last().heaps == path.v.last().heaps
        &&& extended.seg[j+1] == a.segment && extended.seg.last() == a.segment
    }),
{
    ordinary_lookup_zero_return_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let j = w.len()-1;
    let call = j-34;
    let a = w.last();
    let caller = w[call];
    let heaps = path.v.last().heaps;
    let b = ordinary_parse_push(fs, bytes, a, heaps, 0, fuel);
    let (back, _) = ordinary_parse_resume(fs, bytes, b, heaps, caller);
    let visit = seq![a, b, back];
    assert forall |i: int| 0 <= i < 2 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1);
    }
    assert forall |i: int| 0 <= i < 2 implies ({
        let q = #[trigger] visit[i];
        &&& q.id < fs.len() && q.vm.frame.pc < fs[q.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, q)
        &&& projected_buffer_growth(fs[q.id as int].code@[q.vm.frame.pc as int].kind, q.vm.stack) == 0
        &&& q.callers == visit[0].callers
    }) by {
        assert(i == 0 || i == 1);
        if i == 1 {
            assert(b.callers.last() == (Waiting { id: row, vm: caller.vm, slots: caller.slots }));
        }
    }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    let v = extended.v;
    assert(turns[call] == caller && v[j] == path.v.last());
    assert(turns[j+1] == b && turns[j+2] == back && turns.last() == back);
    reveal(mode_zero_parse_prefix);
    reveal(ModeMachine::launch_point);
    ordinary_line_project_record_at(fs, bytes, turns, extended, call);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+1);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+2);
    assert forall |i: int| j <= i < j+2 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(i == j || i == j+1);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+1);
    ordinary_parse_count_history(fs, bytes, v, j, j+2);
    let saved = v[call];
    assert(saved.active.kind(fs) == Kind::Call(lookup) && saved.active.vm_ticks(fs) == 3);
    RowTrace::launch_vm_step(fs, bytes, v, call);
    assert(saved.call(fs, v[call+1]));
    assert(v[j+1].callers =~= saved.callers.push(saved.active));
    assert(v[j+2].callers == saved.callers);
    RowTrace::ordinary_call_wait(fs, bytes, v, call, call+1, j+1);
    let first = RowTrace::ordinary_walk_call_return(fs, bytes, v, call, j+2);
    assert(first == j+2) by {
        if first < j+2 {
            assert(saved.callers.len() < v[first].callers.len());
        }
    }
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_name_read_code(fs: Seq<Function>, row: usize, lookup: usize)
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
    ensures crate::procedure::valid_function(fs, PRIMITIVES@, lookup as int),
        fs[lookup as int].code@.len() == 50, ({
            let c = fs[lookup as int].code@;
            &&& c[36].kind == Kind::Local(Local::Get(0)) && c[36].depth == 0
            &&& c[37].kind == Kind::Local(Local::Get(5)) && c[37].depth == 1
            &&& c[38].kind == Kind::Local(Local::Push(1)) && c[38].depth == 2
            &&& c[39].kind == Kind::Op(1) && c[39].depth == 3
            &&& c[40].kind == Kind::Op(14) && c[40].depth == 2
            &&& c[41].kind == Kind::Local(Local::Get(2)) && c[41].depth == 1
        }),
{
    ordinary_lookup_hit_branch_code(fs, row, lookup);
    reveal(lookup_body);
    assert(lookup == called_at(fs, row, 17));
    crate::audit_rules::numeric_row(1);
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 36, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 37, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 38, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 39, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, lookup as int, 40, false, 2, 1);
}

pub(crate) open spec fn ordinary_lookup_name_read_start(a: ModeMachine, lookup: usize) -> bool {
    let names = a.slots[0].value;
    let hit = a.slots[5];
    &&& a.id == lookup && a.vm.frame.pc == 36 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
    &&& a.slots.len() == 6 && 1 <= hit.value <= 33 && expansion::sourced(&a.segment, hit)
    &&& !crate::buffer_rules::is_stream_spec(0, names)
}

pub(crate) open spec fn ordinary_lookup_name_read_measured(a: ModeMachine, steps: Seq<(Seq<u64>, u64)>) -> bool {
    let names = a.slots[0].value;
    let hit = a.slots[5].value;
    let index = (hit-1) as u64;
    let selected = a.heap.words()[names as int]@[index as int];
    &&& steps.len() == 5
    &&& steps[0].0 == seq![names] && steps[0].1+1 == a.vm.fuel
    &&& steps[1].0 == seq![names, hit] && steps[1].1+2 == a.vm.fuel
    &&& steps[2].0 == seq![names, hit, 1u64] && steps[2].1+3 == a.vm.fuel
    &&& steps[3].0 == seq![names, index] && steps[3].1+7 == a.vm.fuel
    &&& steps[4].0 == seq![selected] && steps[4].1+11 == a.vm.fuel
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_lookup_name_read_path(
    fs: Seq<Function>, bytes: Seq<u8>, row: usize, lookup: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    minus: OrdinarySpaceReceipt,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires lookup < row < fs.len(), lookup_body(fs, row), 17 < fs[row as int].code@.len(),
        fs[row as int].code@[17].kind == Kind::Call(lookup), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int), mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_lookup_name_read_start(w.last(), lookup), ordinary_lookup_name_read_measured(w.last(), steps),
        op_names_table(path.v.last().heaps.last(), w.last().slots[0].value as int),
        ordinary_space_numeric(w.last().segment, 1, w.last().slots[5], expansion::lit(1), minus),
    ensures ({
        let (turns, answers, extended) = out;
        let j = w.len()-1;
        let a = w.last();
        let b = turns.last();
        let names = a.slots[0];
        let hit = a.slots[5];
        let index = minus.1.0;
        let selected = a.heap.words()[names.value as int]@[index.value as int];
        let v = extended.v;
        let seg = extended.seg;
        &&& turns.len() == w.len()+5 && answers.len() == o.len()+5
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.start == path.start && extended.budget == path.budget
        &&& v.len() == turns.len() && seg.len() == turns.len()
        &&& v.take(path.v.len() as int) == path.v && seg.take(path.seg.len() as int) == path.seg
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& turns[j+3].vm.stack == seq![names, hit, expansion::lit(1)]
        &&& v[j+4].active.vm.stack == seq![names, index] && turns[j+4].vm.stack == seq![names, index]
        &&& index.value+1 == hit.value && expansion::sourced(&seg[j+4], index)
        &&& record_result(Kind::Op(1), v[j+3].active.vm, v[j+4].active.vm, &seg[j+3], &seg[j+4])
        &&& b == (ModeMachine { vm: b.vm, segment: minus.2, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 41, ..a.vm.frame })
        &&& b.vm.stack == seq![expansion::lit(selected)] && b.vm.fuel == steps[4].1 && b.vm.fuel+11 == a.vm.fuel
        &&& token_bytes(&v.last().heaps.last(), selected, crate::business_verdict::names()[index.value as int])
        &&& v[j+4].heaps == path.v.last().heaps && v.last().heaps == v[j+4].heaps.push(v[j+4].heaps.last())
        &&& seg[j+3] == a.segment && seg[j+4] == minus.2 && seg.last() == minus.2
    }),
{
    ordinary_lookup_name_read_code(fs, row, lookup);
    ordinary_parse_path_heap(fs, bytes, w, path);
    crate::buffer_rules::replay_limits();
    let a = w.last();
    let j = w.len()-1;
    let heaps = path.v.last().heaps;
    let names = a.slots[0];
    let hit = a.slots[5];
    let (table, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 0, steps[0].1 as usize);
    let (candidate, _) = ordinary_launch_tail_get(fs, bytes, table, heaps, 5, steps[1].1 as usize);
    let args = ordinary_parse_push(fs, bytes, candidate, heaps, 1, steps[2].1 as usize);
    assert(args.vm.stack =~= seq![names, hit, expansion::lit(1)]);
    assert((hit.value as int-1) % 0x10000000000000000 == hit.value as int-1);
    assert(steps[3].0.take(1) =~= values(args.vm.stack.take(1)));
    let index = ordinary_parse_recorded_binary(fs, bytes, args, heaps, 1, steps[3], minus.2, (minus.0, minus.1));
    assert(index.vm.stack =~= seq![names, minus.1.0]);
    let offset = minus.1.0.value as int;
    assert(values(index.vm.stack)[1] == minus.1.0.value && offset+1 == hit.value);
    let cells = heaps.last().words()[names.value as int]@;
    assert(0 <= offset < cells.len() && cells.len() == 33);
    let selected = steps[4].0[0];
    assert(selected == cells[offset] && selected as int == names.value as int+1+offset);
    let read = ordinary_parse_read_word(fs, bytes, index, heaps, 14, selected, steps[4].1 as usize);
    let visit = seq![a, table, candidate, args, index, read];
    assert forall |i: int| 0 <= i < 5 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert forall |i: int| 0 <= i < 5 implies ({
        let p = #[trigger] visit[i];
        &&& p.id < fs.len() && p.vm.frame.pc < fs[p.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, p)
        &&& projected_buffer_growth(fs[p.id as int].code@[p.vm.frame.pc as int].kind, p.vm.stack) == 0
        &&& p.callers == visit[0].callers
    }) by { assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4); }
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+3] == args && turns[j+4] == index && turns[j+5] == read && turns.last() == read);
    let v = extended.v;
    reveal(mode_zero_parse_prefix);
    assert forall |i: int| j <= i < j+4 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, i);
        assert(turns[i] == visit[i-j]);
        assert(i == j || i == j+1 || i == j+2 || i == j+3);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+4);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+3);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+4);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+5);
    ordinary_parse_row_frame(fs, bytes, turns, extended, j+4);
    assert(v[j+3].active.kind(fs) == Kind::Op(1) && v[j+4].active.kind(fs) == Kind::Op(14));
    RowTrace::ordinary_operation_on(fs, bytes, v, extended.seg, j+3);
    RowTrace::launch_vm_step(fs, bytes, v, j+4);
    ordinary_field_byte_history(fs, bytes, v[j+4], v[j+5]);
    assert(token_bytes(&v.last().heaps.last(), selected, crate::business_verdict::names()[offset]));
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
proof fn ordinary_row_write_resume_segment(
    fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, seg: Seq<ReplaySegment>, i: int,
)
    requires RowTrace::ordinary_edges(fs,bytes,v,seg), 0 <= i < v.len()-1,
        matches!(v.index(i).active.kind(fs), Kind::Return | Kind::Finish | Kind::Op(22)),
    ensures seg[i] == seg[i+1],
{
    assert(RowTrace::ordinary_operation(fs,bytes,v[i],v[i+1],seg[i],seg[i+1]));
}

// Use the continuation of the same PC35 call. A nested return does not
// count as the row writer returning to the parser.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_row_write_first_return(
    fs: Seq<Function>, bytes: Seq<u8>, prefix: DrivePath, path: DrivePath,
    entry: RowEntry, parse: usize, line: usize, fields: usize, row: usize, limit: int,
) -> (back: int)
    requires
        field_sites(fs,parse,line,fields,row),
        vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        7 <= prefix.v.len() && prefix.v.len() == prefix.seg.len(),
        path.start == prefix.start && path.budget == prefix.budget,
        path.v.take(prefix.v.len() as int) == prefix.v,
        path.seg.take(prefix.seg.len() as int) == prefix.seg,
        prefix.v.len()-1 < limit && limit+1 < path.v.len(),
        ({
            let j = prefix.v.len()-7;
            let a = prefix.v[j+5];
            let c = prefix.v[j+6];
            &&& a.active.id == parse && a.active.vm.frame.pc == 35
            &&& c.active.vm.frame.pc == 0 && a.call(fs,c)
            &&& entry.states == Seq::new(6, |i:int| prefix.v[j+i].active.vm)
            &&& entry.slots == a.active.slots && entry.loads(fs,parse,row,c.active)
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let call = prefix.v.len()-2;
        let v = path.v;
        let a = v[call];
        let c = v[call+1];
        let end = v[back-1];
        let resumed = v[back];
        let next = v[back+1];
        &&& call+1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& a == prefix.v[call] && c == prefix.v[call+1]
        &&& path.seg[call+1] == prefix.seg[call+1]
        &&& entry.loads(fs,parse,row,c.active) && a.call(fs,c)
        &&& forall |i:int| call+1 <= i < back
            ==> (#[trigger] v[i]).callers.len() > a.callers.len()
        &&& end.active.id == row && end.callers == c.callers
        &&& end.resume(fs,resumed)
        &&& resumed.active.id == parse && resumed.active.vm.frame.pc == 36
        &&& resumed.active.kind(fs) == Kind::Op(22)
        &&& resumed.moved(fs,seq![],next,resumed.dispatch_input(fs,next))
        &&& next.active.id == parse && next.active.vm.frame.pc == 37
        &&& next.active.slots == a.active.slots && next.callers == a.callers
        &&& next.active.vm.stack == end.active.vm.stack.drop_last()
        &&& next.active.vm.fuel+2 == end.active.vm.fuel && next.heaps == end.heaps
        &&& path.seg[back-1] == path.seg[back] && path.seg[back] == path.seg[back+1]
    }),
{
    reveal(field_sites);
    reveal(parse_write_dispatch);
    reveal(parse_loop_code);
    let call = prefix.v.len()-2;
    let v = path.v;
    assert(v[call] == prefix.v[call] && v[call+1] == prefix.v[call+1]);
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    assert(v[back-1].callers == v[call+1].callers);
    ordinary_column_loop_actor(fs,bytes,v,call,back-1,row);
    ordinary_column_loop_drop(fs,bytes,v,back);
    ordinary_row_write_resume_segment(fs,bytes,v,path.seg,back-1);
    ordinary_row_write_resume_segment(fs,bytes,v,path.seg,back);
    back
}

// The decoded loop advances from the line_end result in slot 5.
pub(crate) proof fn ordinary_parse_advance_code(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ({
        let c = fs[parse as int].code@;
        &&& parse < fs.len() && 42 < c.len()
        &&& c[38].kind == Kind::Local(Local::Get(5)) && c[38].depth == 0
        &&& c[39].kind == Kind::Local(Local::Push(1)) && c[39].depth == 1
        &&& c[40].kind == Kind::Op(0) && c[40].depth == 2
        &&& c[41].kind == Kind::Local(Local::Set(3)) && c[41].depth == 1
        &&& c[42].kind == Kind::End(Some(4)) && c[42].depth == 0
    }),
{
    reveal(field_sites);
    reveal(parse_loop_code);
    reveal(parse_guard_code);
    let c = fs[parse as int].code@;
    let slots = Seq::new(8, |i: int| 0u64);
    assert(dispatch(c, slots, 0, 44, false, line, fields, row));
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 29, false, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 38, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 39, false, 0, 1);
    crate::audit_rules::numeric_row(0);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 40, false, 2, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, parse as int, 41, false, 1, 0);
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_advance_back(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
) -> (b: ModeMachine)
    requires a.id < fs.len(), 42 < fs[a.id as int].code@.len() <= usize::MAX,
        valid_program(fs, PRIMITIVES@),
        a.vm.frame.pc == 42 && a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        fs[a.id as int].code@[42].kind == Kind::End(Some(4)) && fs[a.id as int].code@[42].depth == 0,
        a.segment.shaped(), heaps.len() > 0 && heaps.last().valid(),
        heaps.last().words() == a.heap.words(),
    ensures b == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 4, ..a.vm.frame }, ..a.vm
        }, ..a }),
        mode_turn(fs, bytes, a, b, moved()),
{
    let vm = ReplayState { frame: crate::control::ReplayFrame { pc: 4, ..a.vm.frame }, ..a.vm };
    let b = ModeMachine { vm, ..a };
    let len = fs[a.id as int].code@.len() as usize;
    let kind = Kind::End(Some(4));
    let status: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    let before = a.on(heaps.last());
    let after = b.on(heaps.last());
    assert(crate::procedure::recorded_dispatch(a.vm.stack, a.vm.frame, len, a.vm.fuel, kind,
        b.vm.stack, b.vm.frame, b.vm.fuel, &a.segment, &b.segment, status));
    crate::procedure::value_limit();
    assert(controlled(kind, len, before.b, after.b, status));
    assert(exists |mid: DataBoundary, r: DispatchStatus| #[trigger] controlled(kind, len, before.b, mid, r)
        && after == (Machine { b: mid, ..before }) && Answer::Moved == answer(r, mid.vm)) by {
        assert(controlled(kind, len, before.b, after.b, status));
    }
    assert(host(fs, bytes, before, after, Answer::Moved));
    b
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_advance_turns(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    parse: usize, line: usize, fields: usize, row: usize,
    steps: Seq<(Seq<u64>, u64)>, next: ReplaySegment,
    recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (visit: Seq<ModeMachine>)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        a.id == parse && a.vm.frame.pc == 38 && a.vm.frame.base == 0
            && a.vm.stack.len() == 0 && a.slots.len() == 8 && a.slots[5].value < u64::MAX,
        a.heap.kind() == 0 && a.segment.shaped() && heaps.len() > 0 && heaps.last().valid()
            && heaps.last().words() == a.heap.words(),
        expansion::transition(&a.segment, &next,
            expansion::Expansion::Numeric(0, a.slots[5], expansion::lit(1)), Ok((recorded.0, Some(recorded.1)))),
        steps.len() == 4 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            && steps[2].1 + 6 == a.vm.fuel && steps[3].1 + 7 == a.vm.fuel,
        steps[2].0.len() == 1 && steps[2].0[0] as int == a.slots[5].value as int + 1,
    ensures visit.len() == 6 && visit[0] == a,
        forall |i: int| 0 <= i < 5 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()),
        forall |i: int| 0 <= i < 5 ==> (#[trigger] visit[i]).callers == a.callers,
        forall |i: int| 0 <= i < 5 ==> ({
            let q = #[trigger] visit[i];
            q.id == parse && q.vm.frame.pc == 38 + i
        }),
        visit[4] == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 42, ..a.vm.frame },
            fuel: steps[3].1 as usize, ..a.vm
        }, slots: a.slots.update(3, recorded.1.0), segment: next, ..a }),
        visit[5] == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 4, ..visit[4].vm.frame }, ..visit[4].vm
        }, ..visit[4] }),
        next.shaped() && recorded.1.0.value as int == a.slots[5].value as int + 1,
{
    ordinary_parse_advance_code(fs, parse, line, fields, row);
    let (stop, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 5, steps[0].1 as usize);
    let one = ordinary_parse_push(fs, bytes, stop, heaps, 1, steps[1].1 as usize);
    assert(one.vm.stack =~= seq![a.slots[5], expansion::lit(1)]);
    assert((a.slots[5].value as int + 1) % 0x10000000000000000 == a.slots[5].value as int + 1);
    assert(crate::audit_rules::word_result(0, a.slots[5].value, 1, steps[2].0[0]));
    let add = ordinary_parse_recorded_numeric(fs, bytes, one, heaps, 0, steps[2], next, recorded);
    let (stored, _) = ordinary_parse_init_store(fs, bytes, add, heaps, 3, steps[3].1 as usize);
    assert(stored.vm.stack =~= a.vm.stack);
    let head = ordinary_parse_advance_back(fs, bytes, stored, heaps);
    assert(values(add.vm.stack) =~= steps[2].0);
    let visit = seq![a, stop, one, add, stored, head];
    assert forall |i: int| 0 <= i < 5 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert forall |i: int| 0 <= i < 5 implies (#[trigger] visit[i]).callers == a.callers by {
        assert(visit[0] == a && visit[1] == stop && visit[2] == one && visit[3] == add && visit[4] == stored);
    }
    visit
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_advance_history(
    fs: Seq<Function>, bytes: Seq<u8>, turns: Seq<ModeMachine>, extended: DrivePath, j: int,
)
    requires mode_zero_parse_prefix(fs, bytes, turns, extended), 120 <= j, j+5 < extended.v.len(),
        extended.v[j].heaps.len() > 0,
        forall |i: int| j <= i < j+5 ==> ({
            let x = #[trigger] turns[i];
            &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
            &&& !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind)
        }),
    ensures extended.v[j+4].heaps == extended.v[j].heaps && extended.v[j+5].heaps == extended.v[j].heaps,
{
    reveal(mode_zero_parse_prefix);
    reveal(projected_launch);
    reveal(ModeMachine::launch_point);
    let v = extended.v;
    assert forall |i: int| j <= i < j+5 implies !buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        assert(v[i] == turns[i].launch_point(v[i].heaps));
        assert(v[i].active.vm == turns[i].vm && v[i].active.id == turns[i].id);
    }
    ordinary_parse_count_history(fs, bytes, v, j, j+4);
    ordinary_parse_count_history(fs, bytes, v, j, j+5);
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_advance_sites(
    fs: Seq<Function>, bytes: Seq<u8>, visit: Seq<ModeMachine>,
    parse: usize, line: usize, fields: usize, row: usize,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX, visit.len() == 6,
        forall |i: int| 0 <= i < 5 ==> ({
            let x = #[trigger] visit[i];
            x.id == parse && x.vm.frame.pc == 38+i
        }),
    ensures forall |i: int| 0 <= i < visit.len()-1 ==> ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
        &&& !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind)
    }),
{
    ordinary_parse_advance_code(fs, parse, line, fields, row);
    assert forall |i: int| 0 <= i < 5 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
        &&& !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind)
    }) by {
        let x = visit[i];
        assert(x.id == parse && x.vm.frame.pc == 38+i);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
}

// Append the actual four observations and the closing brace to the same prefix.
#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_advance_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath,
    steps: Seq<(Seq<u64>, u64)>, next: ReplaySegment,
    recorded: (Option<crate::scalar_closure::Seal>, expansion::Written),
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ({
            let a = w.last();
            &&& a.id == parse && a.vm.frame.pc == 38 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.slots.len() == 8 && a.slots[5].value < u64::MAX
            &&& expansion::transition(&a.segment, &next,
                expansion::Expansion::Numeric(0, a.slots[5], expansion::lit(1)), Ok((recorded.0, Some(recorded.1))))
            &&& steps.len() == 4 && steps[0].1 + 1 == a.vm.fuel && steps[1].1 + 2 == a.vm.fuel
            &&& steps[2].1 + 6 == a.vm.fuel && steps[3].1 + 7 == a.vm.fuel
            &&& steps[2].0.len() == 1 && steps[2].0[0] as int == a.slots[5].value as int + 1
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns[w.len() as int+3];
        let c = turns.last();
        let j = w.len()-1;
        &&& turns.len() == w.len()+5 && answers.len()+1 == turns.len()
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.take(w.len() as int) == path.v && extended.seg.take(w.len() as int) == path.seg
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& b == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 42, ..a.vm.frame },
            fuel: steps[3].1 as usize, ..a.vm
        }, slots: a.slots.update(3, recorded.1.0), segment: next, ..a })
        &&& c == (ModeMachine { vm: ReplayState {
            frame: crate::control::ReplayFrame { pc: 4, ..b.vm.frame }, ..b.vm
        }, ..b })
        &&& recorded.1.0.value as int == a.slots[5].value as int + 1
        &&& extended.v[j+4] == b.launch_point(path.v.last().heaps)
        &&& extended.v[j+5] == c.launch_point(path.v.last().heaps)
        &&& extended.v[j+4].heaps == path.v.last().heaps && extended.v[j+5].heaps == path.v.last().heaps
        &&& extended.seg[j+4] == next && extended.seg[j+5] == next
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let j = w.len()-1;
    let visit = ordinary_parse_advance_turns(fs, bytes, w.last(), path.v.last().heaps,
        parse, line, fields, row, steps, next, recorded);
    ordinary_parse_advance_sites(fs, bytes, visit, parse, line, fields, row);
    let (turns, answers, extended) = ordinary_line_project_visit(fs, bytes, w, o, path, visit);
    assert(turns[j+4] == visit[4] && turns.last() == visit[5]) by {
        assert(turns.subrange(j, turns.len() as int)[4] == visit[4]);
        assert(turns.subrange(j, turns.len() as int)[5] == visit[5]);
    }
    assert forall |i: int| j <= i < j+5 implies ({
        let x = #[trigger] turns[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind)
    }) by {
        assert(turns[i] == visit[i-j]);
    }
    assert(extended.v[j] == path.v.last());
    ordinary_parse_advance_history(fs, bytes, turns, extended, j);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+4);
    ordinary_line_project_record_at(fs, bytes, turns, extended, j+5);
    (turns, answers, extended)
}

#[verifier::spinoff_prover]
proof fn ordinary_repeat_guard_sites(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, turns: Seq<ModeMachine>, answers: Seq<ModeAnswer>, j: int, at_end: bool,
)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX, 125 <= j,
        w.len() == j+12 && turns.len() == w.len() + (if at_end { 1nat } else { 0nat }),
        turns.take(w.len() as int) == w && answers.len()+1 == turns.len(),
        ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int),
        forall |i: int| j <= i <= j+5 ==> ({
            let x = #[trigger] w[i];
            x.id == parse && x.vm.frame.pc == i-j+4
        }),
        forall |i: int| j+6 <= i <= j+9 ==> ({
            let x = #[trigger] w[i];
            &&& fs[parse as int].code@[9].kind == Kind::Call(x.id) && x.vm.frame.pc == i-(j+6)
            &&& x.callers == w[j+5].callers.push(Waiting { id: parse, vm: w[j+5].vm, slots: w[j+5].slots })
        }),
        w[j+10].id == parse && w[j+10].vm.frame.pc == 10,
        at_end ==> w[j+11].id == parse && w[j+11].vm.frame.pc == 11,
    ensures guard_turns(fs, bytes, turns, answers, j, if at_end { 12nat } else { 11nat }),
{
    let neg = ordinary_parse_guard_code(fs, parse, line, fields, row);
    let n = if at_end { 12nat } else { 11nat };
    assert forall |i: int| j <= i < j+n implies {
        let x = #[trigger] turns[i];
        &&& turned(fs, bytes, turns, answers, i) && answers[i] == moved()
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    } by {
        ordinary_parse_turn_at(fs, bytes, turns, answers, i, answers.len() as int);
        assert(turns[i] == w[i]);
        if i == j+9 {
            assert(turns[i].callers == w[j+5].callers.push(Waiting {
                id: parse, vm: w[j+5].vm, slots: w[j+5].slots }));
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_repeat_guard_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, line: usize, fields: usize, row: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, at_end: bool,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
        126 <= path.v.len() && w.len() == path.v.len()+11 && o.len()+1 == w.len(),
        mode_zero_parse_prefix(fs, bytes, w.take(path.v.len() as int), path),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        ({
            let j = path.v.len()-1;
            let a = w[j];
            let b = w[j+11];
            &&& a.id == parse && a.vm.frame.pc == 4 && a.vm.frame.base == 0
            &&& a.vm.stack.len() == 0 && a.vm.fuel >= 18
            &&& a.heap.handle(1) && a.slots.len() == 8 && a.slots[0].value == 1
            &&& at_end == (a.slots[3].value >= a.heap.words()[1]@.len())
            &&& b == (ModeMachine { vm: b.vm, segment: b.segment, ..a })
            &&& b.segment.shaped() && b.vm.stack.len() == 0
            &&& b.vm.fuel + 18 == a.vm.fuel
            &&& b.vm.frame == (crate::control::ReplayFrame { pc: if at_end { 11usize } else { 13usize }, ..a.vm.frame })
            &&& forall |i: int| j <= i <= j+5 ==> ({
                let x = #[trigger] w[i];
                x.id == parse && x.vm.frame.pc == i-j+4
            })
            &&& forall |i: int| j+6 <= i <= j+9 ==> ({
                let x = #[trigger] w[i];
                &&& fs[parse as int].code@[9].kind == Kind::Call(x.id) && x.vm.frame.pc == i-(j+6)
                &&& x.callers == w[j+5].callers.push(Waiting { id: parse, vm: w[j+5].vm, slots: w[j+5].slots })
            })
            &&& w[j+10].id == parse && w[j+10].vm.frame.pc == 10
        }),
    ensures ({
        let (turns, answers, extended) = out;
        let b = extended.v.last();
        let t = turns.last();
        let j = path.v.len()-1;
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.v.len() as int) == path.seg
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& turns.len() == if at_end { w.len()+1 } else { w.len() }
        &&& answers.len() + 1 == turns.len() && extended.v.len() == turns.len()
        &&& extended.seg.len() == extended.v.len()
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& b.active.id == parse && b.active.vm.frame.pc == (if at_end { 43usize } else { 13usize })
        &&& b.active.vm.fuel + 18 == w[j].vm.fuel && b.active.vm.stack.len() == 0
        &&& b.active.slots == w[j].slots && b.heaps.last().words() == w[j].heap.words()
        &&& b.heaps.last().used() <= path.v.last().heaps.last().used()
        &&& extended.seg.last() == w[j+11].segment
        &&& t == (ModeMachine { vm: t.vm, segment: w[j+11].segment, ..w[j] })
        &&& t.vm.frame == (crate::control::ReplayFrame { pc: if at_end {43} else {13}, ..w[j].vm.frame })
        &&& t.vm.stack.len() == 0 && t.vm.fuel == b.active.vm.fuel
    }),
{
    let neg = ordinary_parse_guard_code(fs, parse, line, fields, row);
    let j = path.v.len()-1;
    let a = w[j];
    let b = w[j+11];
    let h = path.v.last().heaps;
    reveal(mode_zero_parse_prefix);
    ordinary_parse_keep_prefix(fs, bytes, w, path);
    ordinary_parse_path_heap(fs, bytes, w, path);
    let (turns, answers) = if at_end {
        let c = ordinary_line_break(fs, bytes, b, h, 43);
        ordinary_launch_tail_extend(fs, bytes, w, o, c)
    } else { (w, o) };
    assert(turns.take(w.len() as int) =~= w && answers.take(o.len() as int) =~= o);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    let n = if at_end { 12nat } else { 11nat };
    ordinary_repeat_guard_sites(fs, bytes, parse, line, fields, row, w, turns, answers, j, at_end);
    let extended = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, n);
    ordinary_parse_path_heap(fs, bytes, turns, extended);
    assert(turns.last() == if at_end { turns[j+12] } else { w[j+11] });
    (turns, answers, extended)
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

// The checked parser uses the same not for its loop guard and Rows exit.
pub(crate) open spec fn ordinary_parse_exit_site(fs: Seq<Function>, parse: usize, neg: usize) -> bool {
    let c = fs[parse as int].code@;
    let d = fs[neg as int].code@;
    &&& neg < parse < fs.len() && neg_code(fs, neg) && c.len() == 52
    &&& c[43].kind == Kind::Local(Local::Get(2)) && c[43].depth == 0
    &&& c[44].kind == Kind::Op(13) && c[44].depth == 1
    &&& c[45].kind == Kind::Call(neg) && c[45].depth == 1
    &&& c[46].kind == Kind::If(50) && c[46].depth == 1
    &&& d[0].depth == 0 && d[1].depth == 1 && d[2].depth == 2 && d[3].depth == 1
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_exit_site_checked(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize,
) -> (neg: usize)
    requires field_sites(fs, parse, line, fields, row), valid_program(fs, PRIMITIVES@),
        fs[parse as int].code@.len() <= usize::MAX,
    ensures ordinary_parse_exit_site(fs, parse, neg),
{
    reveal(field_sites);
    reveal(parse_loop_code);
    reveal(parse_guard_code);
    reveal(parse_exit_code);
    let neg = ordinary_parse_guard_code(fs, parse, line, fields, row);
    assert(fs[parse as int].code@[9].kind == Kind::Call(called_at(fs, parse, 9)));
    let id = parse as int;
    crate::audit_rules::buffer_rows();
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 11, false, 0, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 43, false, 0, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 44, false, 1, 1);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 45, false, 1, 1);
    neg
}

pub(crate) open spec fn ordinary_empty_rows_measured(
    rows: u64, fuel: usize, steps: Seq<(Seq<u64>, u64)>,
) -> bool {
    &&& steps.len() == 7
    &&& steps[0].0 == seq![rows] && steps[0].1 + 1 == fuel
    &&& steps[1].0 == seq![0u64] && steps[1].1 + 4 == fuel
    &&& steps[2].0.len() == 0 && steps[2].1 + 5 == fuel
    &&& steps[3].0 == seq![0u64] && steps[3].1 + 6 == fuel
    &&& steps[4].0 == seq![0u64, 0u64] && steps[4].1 + 7 == fuel
    &&& steps[5].0 == seq![1u64] && steps[5].1 + 11 == fuel
    &&& steps[6].0.len() == 0 && steps[6].1 + 12 == fuel
}

pub(crate) open spec fn ordinary_empty_rows_start(a: ModeMachine, parse: usize) -> bool {
    let rows = a.slots[2].value;
    &&& a.id == parse && a.vm.frame.pc == 43 && a.vm.frame.base == 0
    &&& 1 <= a.vm.frame.depth <= 4 && a.vm.stack.len() == 0 && a.slots.len() == 8
    &&& a.heap.kind() == 0 && a.heap.valid() && a.heap.handle(rows as int)
    &&& !crate::buffer_rules::is_stream_spec(0, rows) && a.heap.words()[rows as int]@.len() == 0
    &&& a.segment.shaped()
}

#[verifier::spinoff_prover]
proof fn ordinary_parse_empty_rows_visit(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, neg: usize, a: ModeMachine,
    heaps: Seq<ReplayHeap>, steps: Seq<(Seq<u64>, u64)>, compared: ReplaySegment, next: ReplaySegment,
    equal: OrdinaryRecordedWrite, condition: OrdinaryRecordedWrite,
) -> (visit: Seq<ModeMachine>)
    requires ordinary_parse_exit_site(fs, parse, neg), valid_program(fs, PRIMITIVES@),
        ordinary_empty_rows_start(a, parse), ordinary_empty_rows_measured(a.slots[2].value, a.vm.fuel, steps),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words(),
        crate::mode_heap::covered(&heaps.last(), &a.heap), heaps.last().used() <= quota(),
        compared.shaped() && next.shaped(),
        expansion::transition(&a.segment, &compared, expansion::Expansion::Numeric(10, arg(0), arg(0)),
            Ok((equal.0, Some(equal.1)))),
        expansion::transition(&compared, &next, expansion::Expansion::Condition(equal.1.0),
            Ok((condition.0, Some(condition.1)))),
    ensures ({
        let b = visit[8];
        &&& visit.len() == 9 && visit[0] == a
        &&& forall |i: int| 0 <= i < 8 ==> #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved())
        &&& forall |i: int| 0 <= i < 8 ==> ({
            let x = #[trigger] visit[i];
            &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
            &&& projected_parse_kind(fs, bytes, x)
            &&& if i == 1 { fs[x.id as int].code@[x.vm.frame.pc as int].kind == Kind::Op(13) }
                else { !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind) }
            &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
        })
        &&& visit[1].vm.stack == seq![a.slots[2]] && visit[2].vm.stack == seq![arg(0)]
        &&& visit[7].vm.stack == seq![equal.1.0] && visit[7].vm.fuel == visit[6].vm.fuel
        &&& b == (ModeMachine { vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 47, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == steps[6].1 && b.vm.fuel+12 == a.vm.fuel
    }),
{
    let (loaded, _) = ordinary_launch_tail_get(fs, bytes, a, heaps, 2, steps[0].1 as usize);
    crate::buffer_rules::replay_limits();
    let len = ordinary_parse_read_word(fs, bytes, loaded, heaps, 13, steps[1].0[0], steps[1].1 as usize);
    assert(len.vm.stack =~= seq![arg(0)]);
    let body = ordinary_parse_guard_not(fs, bytes, len, heaps, neg, steps.subrange(2, 6), compared, equal);
    let back = body[4];
    let end = ordinary_parse_recorded_if(fs, bytes, back, heaps, 50, steps[6].1 as usize, next, condition);
    let visit = seq![a, loaded, len, body[0], body[1], body[2], body[3], back, end];
    assert forall |i: int| 0 <= i < 8 implies #[trigger] mode_turn(fs, bytes, visit[i], visit[i+1], moved()) by {
        if i == 0 {
            assert(visit[i] == a && visit[i+1] == loaded);
        } else if i == 1 {
            assert(visit[i] == loaded && visit[i+1] == len);
        } else if i == 2 {
            assert(visit[i] == len && visit[i+1] == body[0]);
        } else if i == 7 {
            assert(visit[i] == back && visit[i+1] == end);
        } else {
            let j = i-3;
            assert(0 <= j < 4 && i+1 == j+4);
            assert(mode_turn(fs, bytes, body[j], body[j+1], moved()));
            assert(visit[i] == body[j]);
            if j < 3 {
                assert(visit[i+1] == body[j+1]);
            } else {
                assert(visit[i+1] == back && back == body[j+1]);
            }
        }
    }
    assert forall |i: int| 0 <= i < 8 implies ({
        let x = #[trigger] visit[i];
        &&& x.id < fs.len() && x.vm.frame.pc < fs[x.id as int].code@.len()
        &&& projected_parse_kind(fs, bytes, x)
            &&& if i == 1 { fs[x.id as int].code@[x.vm.frame.pc as int].kind == Kind::Op(13) }
                else { !buffer_kind(fs[x.id as int].code@[x.vm.frame.pc as int].kind) }
        &&& projected_buffer_growth(fs[x.id as int].code@[x.vm.frame.pc as int].kind, x.vm.stack) == 0
    }) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
        if 3 <= i <= 6 {
            assert(visit[i] == body[i-3]);
            assert(body[i-3].id == neg);
        }
    }
    visit
}

pub(crate) closed spec fn ordinary_empty_rows_guard_receipts(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, i: int,
) -> bool {
    guard_turns(fs, bytes, w, o, i, 8)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_parse_empty_rows_guard_path(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, neg: usize,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, steps: Seq<(Seq<u64>, u64)>,
    compared: ReplaySegment, next: ReplaySegment, equal: OrdinaryRecordedWrite, condition: OrdinaryRecordedWrite,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires ordinary_parse_exit_site(fs, parse, neg), valid_program(fs, PRIMITIVES@),
        121 <= w.len() && w.len() == o.len()+1 && path.v.len() == w.len(),
        ordinary_after_second_mode(fs, bytes, w, o, 5, o.len() as int),
        mode_zero_parse_prefix(fs, bytes, w, path),
        ordinary_empty_rows_start(w.last(), parse),
        ordinary_empty_rows_measured(w.last().slots[2].value, w.last().vm.fuel, steps),
        compared.shaped() && next.shaped(),
        expansion::transition(&w.last().segment, &compared, expansion::Expansion::Numeric(10, expansion::lit(0), expansion::lit(0)),
            Ok((equal.0, Some(equal.1)))),
        expansion::transition(&compared, &next, expansion::Expansion::Condition(equal.1.0),
            Ok((condition.0, Some(condition.1)))),
    ensures ({
        let (turns, answers, extended) = out;
        let a = w.last();
        let b = turns.last();
        let i = path.v.len()-1;
        let heaps = path.v.last().heaps;
        &&& turns.len() == w.len()+8 && answers.len() == o.len()+8
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& ordinary_empty_rows_guard_receipts(fs, bytes, turns, answers, i)
        &&& ordinary_after_second_mode(fs, bytes, turns, answers, 5, answers.len() as int)
        &&& mode_zero_parse_prefix(fs, bytes, turns, extended)
        &&& extended.start == path.start && extended.budget == path.budget
        &&& extended.v.take(path.v.len() as int) == path.v && extended.seg.take(path.seg.len() as int) == path.seg
        &&& extended.v.len() == turns.len() && extended.seg.len() == turns.len()
        &&& b == (ModeMachine { vm: b.vm, segment: next, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 47, ..a.vm.frame })
        &&& b.vm.stack.len() == 0 && b.vm.fuel == steps[6].1 && b.vm.fuel+12 == a.vm.fuel
        &&& extended.v.last() == b.launch_point(heaps.push(heaps.last()))
        &&& extended.v.last().heaps == heaps.push(heaps.last()) && extended.seg.last() == next
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, path);
    let i = path.v.len()-1;
    let heaps = path.v.last().heaps;
    let visit = ordinary_parse_empty_rows_visit(fs, bytes, parse, neg, w.last(), heaps,
        steps, compared, next, equal, condition);
    let (turns, answers) = ordinary_parse_append_visit(fs, bytes, w, o, visit);
    ordinary_parse_keep_prefix(fs, bytes, turns, path);
    ordinary_line_visit_sites(fs, bytes, turns, answers, visit, i);
    reveal(ordinary_empty_rows_guard_receipts);
    let extended = mode_zero_parse_project_guard(fs, bytes, turns, answers, path, 8);
    let v = extended.v;
    ordinary_line_project_record_at(fs, bytes, turns, extended, i+8);
    assert forall |j: int| i <= j < i+8 implies
        (#[trigger] v[j+1]).heaps == if j == i+1 { v[j].heaps.push(v[j].heaps.last()) } else { v[j].heaps } by {
        ordinary_line_project_record_at(fs, bytes, turns, extended, j);
        assert(turns[j] == visit[j-i]);
        assert(visit[j-i].id < fs.len() && visit[j-i].vm.frame.pc < fs[visit[j-i].id as int].code@.len());
        reveal(ModeMachine::launch_point);
        reveal(mode_zero_parse_prefix);
        RowTrace::launch_vm_step(fs, bytes, v, j);
        assert(v[j].active.kind(fs) == Kind::Op(13) || !buffer_kind(v[j].active.kind(fs)));
        ordinary_parse_guard_heap_step(fs, bytes, v[j], v[j+1]);
    }
    assert(v[i] == path.v.last());
    assert(v[i+1].heaps == heaps && v[i+2].heaps == heaps.push(heaps.last()));
    assert(v[i+3].heaps == v[i+2].heaps && v[i+4].heaps == v[i+3].heaps
        && v[i+5].heaps == v[i+4].heaps && v[i+6].heaps == v[i+5].heaps
        && v[i+7].heaps == v[i+6].heaps && v[i+8].heaps == v[i+7].heaps);
    (turns, answers, extended)
}

// Account for Get, Len, the not argument and its three instructions, and If.
// The not Finish is free.
#[verifier::spinoff_prover]
proof fn mode_zero_parse_exit_fuel(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    i: int, parse: usize, neg: usize)
    requires vm_prefix(fs, bytes, v), 0 <= i && i+8 < v.len(),
        parse_exit_code(fs, parse, neg),
        v[i].active.id == parse && v[i].active.vm.frame.pc == 43,
    ensures v[i+8].active.vm.fuel+12 == v[i].active.vm.fuel,
{
    reveal(string_local);
    let a = v[i];
    let b = v[i+1];
    let call = v[i+2];
    let e = v[i+3];
    let f = v[i+4];
    let op = v[i+5];
    let ret = v[i+6];
    let test = v[i+7];
    let dst = v[i+8];
    RowTrace::launch_vm_step(fs, bytes, v, i);
    a.launch_vm_data(fs, bytes, b);
    RowTrace::launch_vm_step(fs, bytes, v, i+1);
    b.launch_vm_data(fs, bytes, call);
    crate::audit_rules::buffer_rows();
    assert(call.active.vm.fuel+3 == b.active.vm.fuel);
    RowTrace::launch_vm_step(fs, bytes, v, i+2);
    assert(call.call(fs, e));
    RowTrace::launch_vm_step(fs, bytes, v, i+3);
    e.launch_vm_data(fs, bytes, f);
    RowTrace::launch_vm_step(fs, bytes, v, i+4);
    f.launch_vm_data(fs, bytes, op);
    RowTrace::launch_vm_step(fs, bytes, v, i+5);
    op.launch_vm_data(fs, bytes, ret);
    crate::audit_rules::numeric_row(10);
    assert(ret.active.vm.fuel+4 == op.active.vm.fuel);
    RowTrace::launch_vm_step(fs, bytes, v, i+6);
    assert(ret.resume(fs, test) && test.active.vm.frame.pc == 46);
    assert(test.active.vm.fuel == ret.active.vm.fuel);
    RowTrace::launch_vm_step(fs, bytes, v, i+7);
    assert(dst.active.vm.fuel+1 == test.active.vm.fuel);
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
        &&& extended.follows(path)
        &&& extended.v.len() == path.v.len()+8
        &&& extended.v.take(path.v.len() as int) == path.v
        &&& extended.seg.take(path.seg.len() as int) == path.seg
        &&& RowTrace::ordinary_walk_entry(extended.v, extended.v.take(121), parse)
        &&& trace.ordinary_walk_ready(fs, bytes, extended.v, t) && trace.points.last() == b
        &&& parse_exit_code(fs, parse, called_at(fs, parse, 9))
        &&& trace.column_add(fs, called_at(fs, parse, 9), trace.ready.len()-3)
        &&& b.active.vm.frame.pc == if rows.len() == 0 { 47usize } else { 50usize }
        &&& b.active.id == parse && b.callers == a.callers && b.active.slots == a.active.slots
        &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.frame.base == a.active.vm.frame.base
        &&& b.active.vm.frame.depth == a.active.vm.frame.depth
        &&& b.heaps == a.heaps.push(a.heaps.last()) && b.heaps.last().words()[t as int]@ == rows
        &&& b.active.vm.fuel+12 == a.active.vm.fuel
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
    mode_zero_parse_exit_fuel(fs, bytes, v, path.v.len()-1, parse, called_at(fs, parse, 9));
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
            let t = a.active.slots[2].value as int;
            let b = w[j+1];
            &&& q.active.id == a.active.id && q.active.vm.frame.pc == 48
            &&& q.callers == a.callers && q.active.slots == a.active.slots
            &&& q.active.vm.stack == a.active.vm.stack.push(word)
            &&& word == arg(a.heaps.last().words().len() as u64)
            &&& token_bytes(&q.heaps.last(), word.value, row_code::NO_ROWS@)
            &&& q.heaps.last().words()[t as int] == a.heaps.last().words()[t as int]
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
    assert(projected_buffer_growth(kind, a.active.vm.stack) == text.len());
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
    let t = a.active.slots[2].value as int;
    assert(q.heaps.last().words()[t] == a.heaps.last().words()[t]);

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

// Recover both calls and the four complete render words from the
// original launch before composing the return and store.
#[verifier::spinoff_prover]
proof fn mode_zero_parse_table_inputs(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    scan: ParseLines, render: usize, parse: usize, parent: usize, pc: int, source: Seq<u8>)
    requires vm_prefix(fs, bytes, v), 121 <= v.len(), scan.ordinary_parse_at(v.take(121)),
        RowTrace::ordinary_walk_entry(v, v.take(121), parse),
        scan.render_input(fs, render, parse, source), render_rows(fs, parse, render, parent, pc),
    ensures ({
        let request = v[115].active.vm.stack;
        let l = v[118].active.slots;
        &&& v[115].call(fs, v[116]) && v[116].active.id == render
        &&& v[118].active.id == render && v[118].active.vm.frame.pc == 2
        &&& v[118].call(fs, v[119]) && v[119].active.id == parse
        &&& request.len() >= 4 && l.len() == 12
        &&& l[0] == request[request.len()-4] && l[1] == request[request.len()-3]
        &&& l[2] == request[request.len()-2] && l[3] == request.last()
        &&& v[119].active.slots[0] == l[0] && v[119].active.slots[1] == l[2]
    }),
{
    reveal(ParseLines::ordinary_parse_at);
    reveal(render_rows);
    let launch = v.take(121);
    assert(launch[115] == v[115] && launch[116] == v[116]
        && launch[118] == v[118] && launch[119] == v[119]);
    assert(scan.ordinary_parse_at(v));
    scan.ordinary_parse_calls(fs, bytes, v, parse, render, parent, pc);
    RowTrace::launch_vm_step(fs, bytes, v, 115);
    assert(v[115].call(fs, v[116]));
}

#[verifier::spinoff_prover]
proof fn mode_zero_parse_table_finish(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, parse: usize, render: usize,
    parent: usize, pc: int) -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        RowTrace::ordinary_walk_entry(path.v, path.v.take(121), parse),
        render_rows(fs, parse, render, parent, pc),
        parse_exit_code(fs, parse, called_at(fs, parse, 9)),
        path.v.len()+3 <= w.len() && path.v.len()+2 <= o.len(),
        guard_turns(fs, bytes, w, o, path.v.len()-1, 2),
        guard_turns(fs, bytes, w, o, path.v.len() as int+1, 1), ({
            let v = path.v;
            let a = v.last();
            let t = a.active.slots[2].value;
            &&& v[115].call(fs, v[116]) && v[116].active.id == render
            &&& v[118].active.id == render && v[118].active.vm.frame.pc == 2
            &&& v[118].active.slots.len() == 12
            &&& v[118].call(fs, v[119]) && v[119].active.id == parse
            &&& a.active.id == parse && a.active.vm.frame.pc == 50 && a.callers == v[119].callers
            &&& a.active.vm.stack.len() == a.active.vm.frame.base && a.active.slots.len() == 8
            &&& t == v[120].active.vm.stack.last().value && 0 < t < a.heaps.last().words().len()
            &&& a.heaps.last().words()[t as int]@.len() > 0
        }),
    ensures out.follows(path), out.v.len() == path.v.len()+3,
        mode_zero_parse_prefix(fs, bytes, w, out), ({
            let v = out.v;
            let i = path.v.len()-1;
            let a = path.v.last();
            let b = v.last();
            let t = a.active.slots[2];
            &&& v[i+1].active.id == parse && v[i+1].active.vm.frame.pc == 51
            &&& v[i+1].active.kind(fs) == Kind::Finish && v[i+1].resume(fs, v[i+2])
            &&& v[i+1].active.vm.stack == a.active.vm.stack.push(t)
            &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i+2-119)
            &&& v[i+2].active.id == render && v[i+2].active.vm.frame.pc == 3
            &&& b.active.id == render && b.active.vm.frame.pc == 4 && b.callers == path.v[118].callers
            &&& b.active.slots == path.v[118].active.slots.update(4, t) && b.active.slots[4] == t
            &&& b.active.slots.len() == 12 && b.active.slots[9] == arg(0)
            &&& v[118].callers.len() > 0
            &&& b.heaps == a.heaps && b.active.vm.stack == a.active.vm.stack
            &&& b.active.vm.fuel+2 == a.active.vm.fuel
        }),
{
    reveal(render_rows);
    let v = path.v;
    assert(v[120].active.vm.fuel < v[118].active.vm.fuel) by {
        assert(v[119].active.vm.fuel+2 == v[118].active.vm.fuel);
    }
    let ret = mode_zero_parse_return(fs, bytes, w, o, path);
    let j = path.v.len()-1;
    assert(ret.v[j] == v.last());
    assert(ret.v[118] == v[118] && ret.v[119] == v[119]);
    assert(ret.v[115] == v[115] && ret.v[116] == v[116]);
    assert(ret.v[j+2].active.slots.len() == 12);
    let end = mode_zero_render_store(fs, bytes, w, o, ret, parent, pc);
    assert(end.follows(path)) by {
        assert(end.v.take(v.len() as int) =~= v);
        assert(end.seg.take(path.seg.len() as int) =~= path.seg);
    }
    end
}

/// Consume the same PC47 path and the two terminal answers. The failed
/// answer belongs to the last point and supplies no further drive edge.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_table_rejected(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, test: DrivePath, scan: ParseLines,
    render: usize, parse: usize, row: usize, source: Seq<u8>) -> (out: DrivePath)
    requires ordinary_rows_rejection_start(fs, path, scan, render, parse, row, source),
        mode_zero_parse_prefix(fs, bytes, w, test), test.follows(path),
        121 <= path.v.len() && test.v.len() == path.v.len()+8,
        ordinary_rows_rejection_boundary(path, test),
        column_text(fs[parse as int].code@[47].kind, bytes, row_code::NO_ROWS@),
        parse < fs.len() && fs[parse as int].code@.len() == 52
            && fs[parse as int].code@[48].kind == Kind::Op(23),
        ({
            let i = test.v.len()-1;
            &&& i+2 < w.len() && i+1 < o.len()
            &&& turned(fs, bytes, w, o, i) && o[i] == moved()
            &&& turned(fs, bytes, w, o, i+1)
        }),
    ensures out.follows(path), out.follows(test), mode_zero_parse_prefix(fs, bytes, w, out), ({
        let v = out.v;
        let a = path.v.last();
        let t = a.active.slots[2].value as int;
        let b = v.last();
        let word = b.active.vm.stack.last();
        let last = v.len()-1;
        &&& v.len() == path.v.len()+9 && v[test.v.len()-1] == test.v.last()
        &&& b.active.id == parse && b.active.vm.frame.pc == 48 && b.callers == a.callers
        &&& b.heaps.last().words()[t] == a.heaps.last().words()[t]
        &&& token_bytes(&b.heaps.last(), word.value, row_code::NO_ROWS@)
        &&& o[last].told == Answer::Failed(word) && o[last].fault is None
        &&& b.active.vm.fuel+13 == a.active.vm.fuel
        &&& w[last+1].vm.fuel+15 == a.active.vm.fuel
        &&& forall |next: RowPoint| !(#[trigger] b.vm_step(fs, bytes, next))
    }),
{
    reveal(ordinary_rows_rejection_start);
    let a = path.v.last();
    let b = test.v.last();
    assert(test.v.take(121) =~= path.v.take(121));
    assert(test.v[119] == path.v[119] && test.v[120] == path.v[120]);
    assert(b.heaps.last() == a.heaps.last());
    let end = mode_zero_parse_empty(fs, bytes, w, o, test);
    assert(end.v[test.v.len()-1] == b);
    assert(end.follows(path)) by {
        assert(end.v.take(path.v.len() as int) =~= path.v);
        assert(end.seg.take(path.seg.len() as int) =~= path.seg);
    }
    end
}

// The consumed literal is the original Text instruction of the caller.
pub(crate) proof fn ordinary_rows_diagnostic_range(
    fs: Seq<Function>, bytes: Seq<u8>, parser: Parser,
) -> (range: (usize, usize))
    requires row_code::parser_code(fs, bytes, parser), valid_program(fs, PRIMITIVES@),
        field_sites(fs, parser.parse, parser.line, parser.fields, parser.row),
        fs[parser.parse as int].code@.len() <= usize::MAX,
    ensures ordinary_rows_diagnostic_site(fs, bytes, parser.parse, range.0, range.1),
        fs[parser.parse as int].code@[19].kind == Kind::Call(parser.line),
        fs[parser.parse as int].code@[25].kind == Kind::Call(parser.fields),
{
    row_code::parser_facts(fs, bytes, parser);
    ordinary_parse_exit_site_checked(fs, parser.parse, parser.line, parser.fields, parser.row);
    field_progress::parse_calls(fs, parser.parse, parser.line, parser.fields, parser.row);
    let c = fs[parser.parse as int].code@;
    assert(row_code::parse_tail(c, bytes, parser));
    assert(row_code::NO_ROWS@.len() == 13);
    match c[47].kind {
        Kind::Text { start, end } => {
            assert(start <= end <= bytes.len());
            assert(bytes.subrange(start as int, end as int) == row_code::NO_ROWS@);
            assert(start + 13 == end);
            (start, end)
        },
        _ => arbitrary(),
    }
}

pub(crate) open spec fn ordinary_rows_diagnostic_site(
    fs: Seq<Function>, bytes: Seq<u8>, parse: usize, start: usize, end: usize,
) -> bool {
    let code = fs[parse as int].code@;
    &&& parse < fs.len() && code.len() == 52
    &&& code[46].kind == Kind::If(50)
    &&& code[47].kind == (Kind::Text { start, end }) && code[48].kind == Kind::Op(23)
    &&& start + 13 == end && end <= bytes.len()
    &&& bytes.subrange(start as int, end as int) == row_code::NO_ROWS@
}

#[verifier::opaque]
pub(crate) open spec fn ordinary_rows_rejection_start(
    fs: Seq<Function>, origin: DrivePath, scan: ParseLines,
    render: usize, parse: usize, row: usize, source: Seq<u8>,
) -> bool {
    let v = origin.v;
    let a = v.last();
    let t = v[120].active.vm.stack.last().value;
    let h = a.heaps.last();
    &&& RowTrace::ordinary_walk_entry(v, v.take(121), parse)
    &&& scan.ordinary_parse_at(v.take(121)) && scan.render_input(fs, render, parse, source)
    &&& field_sites(fs, parse, scan.line, scan.fields, row)
    &&& a.active.id == parse && a.active.vm.frame.pc == 43 && a.callers == v[119].callers
    &&& a.active.vm.stack.len() == a.active.vm.frame.base
    &&& a.active.slots.len() == 8 && a.active.slots[2].value == t
    &&& 0 < t < h.words().len() && h.words()[t as int]@.len() == 0
    &&& a.active.vm.fuel >= 15 && h.used()+13 <= quota()
}

// The eight receipts have already established this boundary on the same
// drive. Keeping it explicit lets the terminal consumer retain that drive.
pub(crate) open spec fn ordinary_rows_rejection_boundary(origin: DrivePath, guard: DrivePath) -> bool {
    let a = origin.v.last();
    let b = guard.v.last();
    &&& b.active.id == a.active.id && b.active.slots == a.active.slots && b.callers == a.callers
    &&& b.active.vm.frame == (crate::control::ReplayFrame { pc: 47, ..a.active.vm.frame })
    &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel+12 == a.active.vm.fuel
    &&& b.heaps == a.heaps.push(a.heaps.last())
}

pub(crate) proof fn ordinary_rows_rejection_budget(
    fs: Seq<Function>, origin: DrivePath, guard: DrivePath, scan: ParseLines,
    render: usize, parse: usize, row: usize, source: Seq<u8>,
)
    requires ordinary_rows_rejection_start(fs, origin, scan, render, parse, row, source),
        ordinary_rows_rejection_boundary(origin, guard),
    ensures guard.v.last().heaps.last().used()+13 <= quota(),
{
    reveal(ordinary_rows_rejection_start);
}

// Describe the native success and terminal observation without treating Fail
// as a successful VM move or advancing its PC.
pub(crate) open spec fn ordinary_rows_diagnostic_receipt(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, guard: DrivePath,
    result: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath), handle: u64,
    opened: u64, stopped: u64, heap: ModeHeap,
) -> bool {
    let (turns, answers, out) = result;
    let a = w.last();
    let i = guard.v.len()-1;
    let b = turns[i+1];
    let c = turns[i+2];
    let word = expansion::lit(handle);
    &&& turns.len() == w.len()+2 && answers.len() == o.len()+2
    &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
    &&& answers[i] == (ModeAnswer { told: Answer::Moved, fault: None })
    &&& answers[i+1] == (ModeAnswer { told: Answer::Failed(word), fault: None })
    &&& out.start == guard.start && out.budget == guard.budget
    &&& out.v.len() == guard.v.len()+1 && out.seg.len() == out.v.len()
    &&& out.v.take(guard.v.len() as int) == guard.v
    &&& out.seg.take(guard.seg.len() as int) == guard.seg
    &&& mode_zero_parse_prefix(fs, bytes, turns, out)
    &&& b == (ModeMachine { vm: b.vm, heap, ..a })
    &&& b.vm.frame == (crate::control::ReplayFrame { pc: 48, ..a.vm.frame })
    &&& b.vm.stack == seq![word] && b.vm.fuel == opened
    &&& c == (ModeMachine { vm: ReplayState { stack: Seq::empty(), fuel: stopped as usize, ..b.vm }, ..b })
    &&& opened+1 == a.vm.fuel && stopped+2 == opened
    &&& out.v.last().active.vm == b.vm && out.seg.last() == a.segment
    &&& token_bytes(&out.v.last().heaps.last(), handle, row_code::NO_ROWS@)
    &&& forall |next: RowPoint| !(#[trigger] out.v.last().vm_step(fs, bytes, next))
}

#[verifier::spinoff_prover]
proof fn ordinary_rows_diagnostic_turn_text(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, heaps: Seq<ReplayHeap>,
    start: usize, end: usize, heap: ModeHeap, value: u64, opened: usize,
) -> (out: ModeMachine)
    requires ordinary_rows_diagnostic_site(fs, bytes, a.id, start, end),
        valid_program(fs, PRIMITIVES@),
        a.vm.frame.pc == 47 && a.vm.frame.base == 0 && a.vm.stack.len() == 0,
        a.heap.valid() && a.heap.kind() == 0 && a.segment.shaped(),
        heaps.len() > 0 && heaps.last().valid() && heaps.last().words() == a.heap.words()
            && crate::mode_heap::covered(&heaps.last(), &a.heap) && heaps.last().used()+13 <= quota(),
        value == a.heap.size() && opened+1 == a.vm.fuel,
        a.heap.text_effect(&heap, bytes.subrange(start as int, end as int), Ok(value as usize)),
    ensures out == (ModeMachine { vm: out.vm, heap, ..a }),
        out.vm.frame == (crate::control::ReplayFrame { pc: 48, ..a.vm.frame }),
        out.vm.stack == seq![arg(value)] && out.vm.fuel == opened,
        mode_turn(fs, bytes, a, out, moved()),
{
    let kind = Kind::Text { start, end };
    let vm = ReplayState {
        frame: crate::control::ReplayFrame { pc: 48, ..a.vm.frame },
        stack: seq![arg(value)], fuel: opened,
    };
    let b = ModeMachine { vm, heap, ..a };
    let result: crate::mode_heap::ModeResult = Ok(Some(arg(value)));
    crate::procedure::next_depth(fs, PRIMITIVES@, a.id as int, 46, true, 1, 0);
    crate::buffer_rules::replay_limits();
    crate::procedure::value_limit();
    assert(mode_completion(kind, bytes, a, b, result, Ok(()))) by {
        assert(a.vm.stack.subrange(0, 0) =~= Seq::<ReplayWord>::empty());
        assert(a.vm.stack.take(0) =~= Seq::<ReplayWord>::empty());
    }
    let (_, r) = ordinary_buffer_finish(fs, bytes, a, b, heaps, result);
    b
}

#[verifier::spinoff_prover]
proof fn ordinary_rows_diagnostic_turn_fail(
    fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, value: u64, stopped: usize,
) -> (out: (ModeMachine, ModeAnswer))
    requires a.id < fs.len(), fs[a.id as int].code@.len() == 52,
        valid_program(fs, PRIMITIVES@), fs[a.id as int].code@[46].kind == Kind::If(50) && fs[a.id as int].code@[47].kind is Text,
        fs[a.id as int].code@[48].kind == Kind::Op(23),
        a.vm.frame.pc == 48 && a.vm.frame.base == 0 && a.vm.stack == seq![arg(value)],
        a.heap.valid() && a.heap.active() <= quota() && a.segment.shaped(),
        stopped+2 == a.vm.fuel,
    ensures ({
        let (b, r) = out;
        &&& b == (ModeMachine { vm: ReplayState { stack: Seq::empty(), fuel: stopped, ..a.vm }, ..a })
        &&& r == (ModeAnswer { told: Answer::Failed(arg(value)), fault: None })
        &&& mode_turn(fs, bytes, a, b, r)
    }),
{
    let id = a.id as int;
    let kind = Kind::Op(23);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 46, true, 1, 0);
    crate::procedure::next_depth(fs, PRIMITIVES@, id, 47, false, 0, 1);
    let b = ModeMachine { vm: ReplayState { stack: Seq::empty(), fuel: stopped, ..a.vm }, ..a };
    let fault = crate::procedure::DataFault::Host(arg(value));
    let op = Operation::Fail(fault);
    let answer = ModeAnswer { told: failure(op), fault: None };
    rebase(&a.heap);
    let h = rebased(&a.heap);
    let m = a.on(h);
    let n = b.on(h);
    assert(a.vm.stack.take(0) =~= b.vm.stack);
    assert(crate::procedure::fail_transition(0, a.vm.stack, a.vm.fuel, b.vm.stack, stopped, fault));
    assert(m.b.applied(kind, REPLAY_MODE, bytes, n.b, op));
    assert(m.b.control(kind, 52, n.b, op, None));
    assert(fs[a.id as int].code@[48].depth == 1);
    assert(exists |r: Operation, d: Option<DispatchStatus>|
        m.b.applied(kind, REPLAY_MODE, bytes, n.b, r)
        && #[trigger] m.b.control(kind, 52, n.b, r, d)
        && answer.told == match d { Some(s) => super::replay_link::answer(s, n.b.vm), None => failure(r) }) by {
        assert(m.b.applied(kind, REPLAY_MODE, bytes, n.b, op)
            && m.b.control(kind, 52, n.b, op, None) && answer.told == failure(op));
    }
    assert(host(fs, bytes, m, n, answer.told));
    assert(mode_host(fs, bytes, a, b, answer));
    (b, answer)
}

#[verifier::spinoff_prover]
proof fn ordinary_rows_rejection_append(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>, guard: DrivePath,
    parse: usize, start: usize, end: usize, heap: ModeHeap, handle: u64, opened: u64, stopped: u64,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>))
    requires valid_program(fs, PRIMITIVES@), ordinary_rows_diagnostic_site(fs, bytes, parse, start, end),
        mode_zero_parse_prefix(fs, bytes, w, guard), 121 <= guard.v.len() == w.len() == o.len()+1,
        ({
            let a = w.last();
            &&& a.id == parse && a.vm.frame.pc == 47 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& guard.v.last().heaps.last().used()+13 <= quota()
            &&& heap.valid() && heap.kind() == 0 && heap.active() <= quota()
            &&& handle == a.heap.size() && opened+1 == a.vm.fuel && stopped+2 == opened
            &&& a.heap.text_effect(&heap, bytes.subrange(start as int, end as int), Ok(handle as usize))
        }),
    ensures ({
        let (turns, answers) = out;
        let i = guard.v.len()-1;
        let a = w.last();
        let b = turns[i+1];
        let c = turns[i+2];
        &&& turns.len() == w.len()+2 && answers.len() == o.len()+2
        &&& turns.take(w.len() as int) == w && answers.take(o.len() as int) == o
        &&& answers[i] == moved() && answers[i+1] == (ModeAnswer { told: Answer::Failed(arg(handle)), fault: None })
        &&& b == (ModeMachine { vm: b.vm, heap, ..a })
        &&& b.vm.frame == (crate::control::ReplayFrame { pc: 48, ..a.vm.frame })
        &&& b.vm.stack == seq![arg(handle)] && b.vm.fuel == opened
        &&& c == (ModeMachine { vm: ReplayState { stack: Seq::empty(), fuel: stopped as usize, ..b.vm }, ..b })
        &&& turned(fs, bytes, turns, answers, i) && turned(fs, bytes, turns, answers, i+1)
        &&& mode_zero_parse_prefix(fs, bytes, turns, guard)
    }),
{
    ordinary_parse_path_heap(fs, bytes, w, guard);
    let a = w.last();
    let b = ordinary_rows_diagnostic_turn_text(fs, bytes, a, guard.v.last().heaps, start, end, heap,
        handle, opened as usize);
    let (c, failed) = ordinary_rows_diagnostic_turn_fail(fs, bytes, b, handle, stopped as usize);
    let turns = w.push(b).push(c);
    let answers = o.push(moved()).push(failed);
    assert(turns.take(w.len() as int) =~= w && answers.take(o.len() as int) =~= o);
    ordinary_parse_keep_prefix(fs, bytes, turns, guard);
    let i = guard.v.len()-1;
    assert(turns[i] == a && turns[i+1] == b && turns[i+2] == c);
    assert(answers[i] == moved() && answers[i+1] == failed);
    (turns, answers)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ordinary_finish_rows_rejection(
    fs: Seq<Function>, bytes: Seq<u8>, w: Seq<ModeMachine>, o: Seq<ModeAnswer>,
    origin: DrivePath, guard: DrivePath, scan: ParseLines,
    render: usize, parse: usize, row: usize, source: Seq<u8>, start: usize, end: usize,
    heap: ModeHeap, handle: u64, opened: u64, stopped: u64,
) -> (out: (Seq<ModeMachine>, Seq<ModeAnswer>, DrivePath))
    requires valid_program(fs, PRIMITIVES@), ordinary_rows_diagnostic_site(fs, bytes, parse, start, end),
        ordinary_rows_rejection_start(fs, origin, scan, render, parse, row, source),
        origin.start == guard.start && origin.budget == guard.budget,
        guard.v.take(origin.v.len() as int) == origin.v && guard.seg.take(origin.seg.len() as int) == origin.seg,
        ordinary_rows_rejection_boundary(origin, guard),
        mode_zero_parse_prefix(fs, bytes, w, guard),
        121 <= origin.v.len() && origin.seg.len() == origin.v.len() && origin.v.len()+8 == guard.v.len()
            && guard.v.len() == w.len() && w.len() == o.len()+1,
        ordinary_empty_rows_guard_receipts(fs, bytes, w, o, origin.v.len()-1),
        ({
            let a = w.last();
            &&& a.id == parse && a.vm.frame.pc == 47 && a.vm.frame.base == 0 && a.vm.stack.len() == 0
            &&& guard.v.last().heaps.last().used()+13 <= quota()
            &&& heap.valid() && heap.kind() == 0 && heap.active() <= quota()
            &&& handle == a.heap.size() && opened+1 == a.vm.fuel && stopped+2 == opened
            &&& a.heap.text_effect(&heap, bytes.subrange(start as int, end as int), Ok(handle as usize))
        }),
    ensures ordinary_rows_diagnostic_receipt(fs, bytes, w, o, guard, out, handle, opened, stopped, heap),
        out.0.last().vm.fuel+15 == origin.v.last().active.vm.fuel,
        out.2.v.take(origin.v.len() as int) == origin.v && out.2.seg.take(origin.seg.len() as int) == origin.seg,
{
    let (turns, answers) = ordinary_rows_rejection_append(fs, bytes, w, o, guard, parse, start, end,
        heap, handle, opened, stopped);
    assert(guard.follows(origin)) by {
        ordinary_parse_path_heap(fs, bytes, w, guard);
        assert(guard.seg.len() == guard.v.len());
    }
    assert(column_text(fs[parse as int].code@[47].kind, bytes, row_code::NO_ROWS@)) by {
        assert(fs[parse as int].code@[47].kind == (Kind::Text { start, end }));
        assert(bytes.subrange(start as int, end as int) == row_code::NO_ROWS@);
    }
    let out = mode_zero_parse_table_rejected(fs, bytes, turns, answers, origin, guard, scan, render, parse, row, source);
    ordinary_parse_path_heap(fs, bytes, turns, out);
    let i = guard.v.len()-1;
    let b = turns[i+1];
    assert(out.v.len() == i+2 && turns.last() == turns[i+2]);
    assert(out.v.last() == b.launch_point(out.v.last().heaps));
    assert(out.v.last().active.vm == b.vm) by { reveal(ModeMachine::launch_point); }
    assert(out.seg.last() == b.segment);
    assert(b.vm.stack.last() == arg(handle));
    assert(token_bytes(&out.v.last().heaps.last(), handle, row_code::NO_ROWS@));
    (turns, answers, out)
}

/// Return the nonempty table to the original render instance and store
/// the full handle at PC3 before rendering can consume it.
#[verifier::spinoff_prover]
pub(super) proof fn mode_zero_parse_table_handoff(fs: Seq<Function>, bytes: Seq<u8>,
    w: Seq<ModeMachine>, o: Seq<ModeAnswer>, path: DrivePath, scan: ParseLines,
    render: usize, parse: usize, row: usize, parent: usize, pc: int, source: Seq<u8>)
    -> (out: DrivePath)
    requires mode_zero_parse_prefix(fs, bytes, w, path),
        RowTrace::ordinary_walk_entry(path.v, path.v.take(121), parse),
        scan.ordinary_parse_at(path.v.take(121)), scan.render_input(fs, render, parse, source),
        field_sites(fs, parse, scan.line, scan.fields, row), render_rows(fs, parse, render, parent, pc),
        ({
            let v = path.v;
            let a = v.last();
            let t = v[120].active.vm.stack.last().value;
            let h = a.heaps.last();
            let i = v.len()-1;
            &&& 0 < t < h.words().len() && h.words()[t as int]@.len() > 0
            &&& a.active.id == parse && a.active.vm.frame.pc == 43 && a.callers == v[119].callers
            &&& a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.active.slots.len() == 8 && a.active.slots[2].value == t
            &&& guard_turns(fs, bytes, w, o, i, 8)
            &&& v.len()+11 <= w.len() && v.len()+10 <= o.len()
            &&& guard_turns(fs, bytes, w, o, i+8, 2)
            &&& guard_turns(fs, bytes, w, o, i+10, 1)
        }),
    ensures out.follows(path), mode_zero_parse_prefix(fs, bytes, w, out), ({
        let v = out.v;
        let i = path.v.len()-1;
        let a = path.v.last();
        let h = a.heaps.last();
        let t = a.active.slots[2];
        let b = v.last();
        let ret = v[i+9];
        let resume = v[i+10];
        let request = v[115].active.vm.stack;
        &&& v.len() == path.v.len()+11
        &&& v[i] == a && 0 < t.value < b.heaps.last().words().len()
        &&& b.heaps.last().words()[t.value as int] == h.words()[t.value as int]
        &&& v[i+8].active.vm.frame.pc == 50 && v[i+8].active.slots[2] == t
        &&& RowTrace::ordinary_walk_entry(v, v.take(121), parse)
        &&& v[118].call(fs, v[119]) && v[118].callers.len() > 0
        &&& ret.active.id == parse && ret.active.vm.frame.pc == 51
        &&& ret.active.kind(fs) == Kind::Finish && ret.resume(fs, resume)
        &&& ret.active.vm.stack == a.active.vm.stack.push(t)
        &&& RowTrace::ordinary_shallower(v, 119).index_of_first(true) == Some(i+10-119)
        &&& resume.active.id == render && resume.active.vm.frame.pc == 3
        &&& b.active.id == render && b.active.vm.frame.pc == 4 && b.callers == v[118].callers
        &&& b.active.slots == v[118].active.slots.update(4, t) && b.active.slots[4] == t
        &&& b.active.slots.len() == 12 && b.active.slots[9] == arg(0)
        &&& request.len() >= 4
        &&& b.active.slots[0] == request[request.len()-4]
        &&& b.active.slots[1] == request[request.len()-3]
        &&& b.active.slots[2] == request[request.len()-2]
        &&& b.active.slots[3] == request.last()
        &&& v[119].active.slots[0] == b.active.slots[0]
        &&& v[119].active.slots[1] == b.active.slots[2]
        &&& b.active.vm.stack == a.active.vm.stack
        &&& b.active.vm.fuel+14 == a.active.vm.fuel
    }),
{
    let v = path.v;
    let a = v.last();
    let i = v.len()-1;
    let (test, _) = mode_zero_parse_exit(fs, bytes, w, o, path, scan, render, parse, row, source);
    let q = test.v.last();
    assert(q == test.v[i+8]);
    assert(q.heaps.last() == a.heaps.last());
    assert(vm_prefix(fs, bytes, v)) by { reveal(mode_zero_parse_prefix); }
    mode_zero_parse_table_inputs(fs, bytes, v, scan, render, parse, parent, pc, source);
    let end = mode_zero_parse_table_finish(fs, bytes, w, o, test, parse, render, parent, pc);
    assert(end.follows(path)) by {
        assert(end.v.take(v.len() as int) =~= v);
        assert(end.seg.take(path.seg.len() as int) =~= path.seg);
        assert(end.v.take(121) =~= v.take(121));
    }
    end
}

// Read the actual five render arguments before entering sel_column_proofs.
#[verifier::spinoff_prover]
proof fn ordinary_render_selector_args(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    start: int, parse: usize, render: usize, selector: usize, pc: int)
    requires vm_prefix(fs, bytes, v), 0 <= start && start+6 < v.len(),
        render_rows(fs, parse, render, selector, pc), v[start].active.id == render,
        v[start].active.vm.frame.pc == pc-5, v[start].active.slots.len() == 12,
    ensures ({
        let a = v[start];
        let c = v[start+5];
        let b = v[start+6];
        let l = a.active.slots;
        &&& c.active.id == render && c.active.vm.frame.pc == pc && c.callers == a.callers
        &&& c.call(fs,b) && b.active.id == selector && b.active.vm.frame.pc == 0
        &&& b.active.vm.stack == a.active.vm.stack && b.active.slots.len() == 36
        &&& b.active.slots[0] == l[4] && b.active.slots[1] == l[7] && b.active.slots[2] == l[8]
        &&& b.active.slots[3] == l[5] && b.active.slots[4] == l[2]
        &&& b.active.slots[5] == arg(0) && b.active.slots[6] == arg(0)
        &&& b.active.vm.fuel+10 == a.active.vm.fuel
    }),
{
    reveal(render_rows);
    reveal(string_local);
    RowTrace::launch_vm_step(fs, bytes, v, start);
    v[start].launch_vm_data(fs, bytes, v[start+1]);
    RowTrace::launch_vm_step(fs, bytes, v, start+1);
    v[start+1].launch_vm_data(fs, bytes, v[start+2]);
    RowTrace::launch_vm_step(fs, bytes, v, start+2);
    v[start+2].launch_vm_data(fs, bytes, v[start+3]);
    RowTrace::launch_vm_step(fs, bytes, v, start+3);
    v[start+3].launch_vm_data(fs, bytes, v[start+4]);
    RowTrace::launch_vm_step(fs, bytes, v, start+4);
    v[start+4].launch_vm_data(fs, bytes, v[start+5]);
    RowTrace::launch_vm_step(fs, bytes, v, start+5);
}

// The observed interval keeps just the row table and the render slot
// carrying its handle. Other buffers can be written by either frame.
#[verifier::opaque]
pub(super) open spec fn ordinary_render_selector_span(fs: Seq<Function>, v: Seq<RowPoint>,
    at: int, args: int) -> bool {
    let b = v[at];
    let d = b.callers.len();
    let t = b.active.slots[4].value;
    &&& forall |j: int| at <= j < args ==> ({
        let x = #[trigger] v[j];
        &&& d <= x.callers.len()
        &&& x.callers.len() == d ==> ({
            let kind = x.active.kind(fs);
            &&& !matches!(kind, Kind::Return | Kind::Finish)
            &&& match kind {
                Kind::Local(Local::Set(k)) => k != 4 && k < x.active.slots.len(),
                _ => true,
            }
        })
    })
    &&& forall |j: int| at-3 <= j < args+6 ==> ({
        let x = #[trigger] v[j];
        outside_fields(x.active.kind(fs), x.active.vm.stack, x.active.vm.frame.base, t, t as nat+1)
    })
}

#[verifier::spinoff_prover]
proof fn ordinary_render_selector_edges(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, at: int, args: int, trace: RowTrace)
    requires vm_prefix(fs, bytes, v), 3 <= at <= args && args+6 < v.len(),
        ordinary_render_selector_span(fs, v, at, args),
        trace.points == v.subrange(at-3,args+7),
        trace.ready == vm_trace(fs,v,(args+6) as nat).ready.subrange(at-3,args+6),
        ({
            let t = v[at].active.slots[4].value;
            0 < t < v[at-3].heaps.last().words().len()
        }),
    ensures trace.kept_path(fs,bytes,v[at].active.slots[4].value,v[at].active.slots[4].value as nat+1),
{
    reveal(ordinary_render_selector_span);
    let start = at-3;
    let t = v[at].active.slots[4].value;
    let entry = args+6;
    let n = (entry-start) as nat;
    vm_project(fs, bytes, v, entry as nat);
    let full = vm_trace(fs, v, entry as nat);
    assert forall |k: int| 0 <= k < n implies ({
        let x = #[trigger] trace.points[k];
        &&& trace.edge(fs, bytes, k)
        &&& outside_fields(x.active.kind(fs), x.active.vm.stack, x.active.vm.frame.base, t, t as nat+1)
    }) by {
        assert(trace.points[k+1] == full.points[start+k+1]);
        assert(trace.ready[k] == full.ready[start+k] && full.edge(fs,bytes,start+k));
        assert(outside_fields(v[start+k].active.kind(fs), v[start+k].active.vm.stack,
            v[start+k].active.vm.frame.base, t, t as nat+1));
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_render_selector_live(fs: Seq<Function>, v: Seq<RowPoint>,
    at: int, args: int, trace: RowTrace)
    requires 3 <= at <= args && args+6 < v.len(),
        ordinary_render_selector_span(fs, v, at, args),
        trace.points == v.subrange(at-3,args+7), trace.points.len() == trace.ready.len()+1,
    ensures trace.live_slot(fs,3,args-(at-3),v[at].callers.len(),4),
{
    reveal(ordinary_render_selector_span);
    let start = at-3;
    let d = v[at].callers.len();
    assert forall |k: int| 3 <= k < args-start implies ({
        let x = #[trigger] trace.points[k];
        &&& d <= x.callers.len()
        &&& x.callers.len() == d ==> ({
            let op = x.active.kind(fs);
            &&& !matches!(op,Kind::Return | Kind::Finish)
            &&& if let Kind::Local(Local::Set(s)) = op { s != 4 && s < x.active.slots.len() } else { true }
        })
    }) by {
        assert(trace.points[k] == v[start+k]);
    }
}

/// Build the original table-transfer receipt on the observed drive. It
/// ends at selector entry, where the row counters still start at zero.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_render_selector_handoff(fs: Seq<Function>, bytes: Seq<u8>,
    stored: DrivePath, drive: DrivePath, args: int, parse: usize, render: usize, selector: usize,
    pc: int, advances: Seq<int>) -> (out: ParsedColumns)
    requires drive.follows(stored), vm_prefix(fs, bytes, drive.v),
        render_rows(fs, parse, render, selector, pc), ({
            let v = drive.v;
            let at = stored.v.len()-1;
            let a = v[at-3];
            let b = stored.v.last();
            let t = b.active.slots[4].value;
            &&& 121 <= at && at <= args && args+6 < v.len()
            &&& a.active.id == parse && a.active.slots.len() == 8
            &&& a.active.vm.frame.pc+2 == fs[parse as int].code@.len()
            &&& a.callers == b.callers.push(v[118].active)
            &&& v[118].active.id == render && v[118].active.vm.frame.pc == 2
            &&& v[118].active.slots.len() == 12
            &&& v[at-2].resume(fs,v[at-1])
            &&& a.active.slots[2] == b.active.slots[4]
            &&& a.heaps.len() > 0 && a.heaps.last().valid() && 0 < t < a.heaps.last().words().len()
            &&& b.active.id == render && b.active.vm.frame.pc == 4 && b.active.slots.len() == 12
            &&& v[args].active.id == render && v[args].active.vm.frame.pc == pc-5
            &&& v[args].callers.len() == b.callers.len() && v[args].active.slots.len() == 12
            &&& ordinary_render_selector_span(fs, v, at, args)
        }),
    ensures ({
        let v = drive.v;
        let start = stored.v.len()-4;
        let entry = v[args+6];
        let word = stored.v.last().active.slots[4];
        &&& out.transfer(fs,bytes,selector,entry)
        &&& out.trace.points == v.subrange(start,args+7)
        &&& out.trace.points[0] == v[start] && out.trace.points.last() == entry
        &&& out.parse == parse && out.render == render && out.advances == advances
        &&& out.call+start == args+5 && out.rows() == word.value
        &&& out.call+1 == out.trace.ready.len()
        &&& out.cells() == stored.v.last().heaps.last().words()[out.rows() as int]@
        &&& entry.active.slots[0] == word && entry.active.slots[5] == arg(0)
        &&& entry.active.slots[6] == arg(0)
        &&& entry.heaps.last().words()[out.rows() as int]@ == out.cells()
    }),
{
    reveal(ParsedColumns::transfer);
    let v = drive.v;
    let at = stored.v.len()-1;
    let start = at-3;
    let a = v[start];
    let b = v[at];
    let d = b.callers.len();
    let word = b.active.slots[4];
    let t = word.value;
    let entry = args+6;
    assert(b == stored.v.last());
    let full = vm_trace(fs, v, entry as nat);
    let trace = RowTrace { points: v.subrange(start,entry+1), ready: full.ready.subrange(start,entry) };
    ordinary_render_selector_edges(fs, bytes, v, at, args, trace);
    ordinary_render_selector_live(fs, v, at, args, trace);
    assert(trace.points[0] == a && trace.points[3] == b);
    assert(trace.points.last() == v[entry]);
    let out = ParsedColumns { trace, parse, render, call: args+5-start, advances };
    ordinary_render_selector_args(fs, bytes, v, args, parse, render, selector, pc);
    assert(v[entry].callers.len() == d+1);
    trace.saved_slot(fs, bytes, t, 3, args-start, d, 4, args-start);
    assert(out.transfer(fs,bytes,selector,v[entry]));
    trace.table_prefix(fs, bytes, t, t as nat+1, 3);
    out.delivered(fs, bytes, selector, v[entry]);
    out
}

// The three zero-argument helpers in the decoded selector prologue.
// ColumnBuffers starts with the allocation immediately after these pairs.
pub(super) open spec fn ordinary_selector_prefix_code(fs: Seq<Function>, selector: usize,
    views: usize, defs: usize, hyp: usize) -> bool {
    let c = fs[selector as int].code@;
    &&& column_buffers_code(fs, selector)
    &&& views < selector && defs < selector && hyp < selector
    &&& fs[views as int].args == 0 && fs[defs as int].args == 0 && fs[hyp as int].args == 0
    &&& c[0].kind == Kind::Call(views) && c[1].kind == Kind::Local(Local::Set(35))
    &&& c[2].kind == Kind::Call(defs) && c[3].kind == Kind::Local(Local::Set(34))
    &&& c[4].kind == Kind::Call(hyp) && c[5].kind == Kind::Local(Local::Set(22))
}

// Recover the first return on this drive and its actual word at Set.
#[verifier::spinoff_prover]
proof fn ordinary_selector_prefix_pair(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    call: int, limit: int, selector: usize, child: usize, slot: usize) -> (back: int)
    requires vm_prefix(fs, bytes, v), 0 <= call < limit < v.len(), selector < fs.len(),
        child < selector && fs[child as int].args == 0, ({
            let a = v[call].active;
            let c = fs[selector as int].code@;
            let pc = a.vm.frame.pc;
            &&& a.id == selector && pc+2 < c.len() && slot < a.slots.len()
            &&& c[pc as int].kind == Kind::Call(child)
            &&& c[pc+1].kind == Kind::Local(Local::Set(slot))
            &&& v[limit].callers.len() <= v[call].callers.len()
            &&& v[limit].callers.len() == v[call].callers.len() ==>
                v[limit].active.id == selector && pc+1 < v[limit].active.vm.frame.pc
        }),
    ensures call+1 < back < limit, ({
        let a = v[call];
        let b = v[back];
        let z = v[back+1];
        &&& a.call(fs,v[call+1]) && v[call+1].active.id == child
        &&& v[back-1].resume(fs,b) && b.callers == a.callers
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& b.active.vm.stack == v[back-1].active.vm.stack
        &&& b.active.vm.fuel == v[back-1].active.vm.fuel
        &&& forall |j: int| call+1 <= j < back ==> (#[trigger] v[j]).callers.len() > a.callers.len()
        &&& b.active.vm.stack.len() > 0
        &&& b.active.kind(fs) == Kind::Local(Local::Set(slot)) && b.active.slots == a.active.slots
        &&& z.active.id == selector && z.active.vm.frame.pc == a.active.vm.frame.pc+2
        &&& z.callers == a.callers && z.heaps == b.heaps
        &&& z.active.slots == a.active.slots.update(slot as int,b.active.vm.stack.last())
        &&& z.active.vm.fuel+1 == b.active.vm.fuel
    }),
{
    let back = RowTrace::ordinary_walk_call_return(fs, bytes, v, call, limit);
    assert(back < limit);
    let b = v[back];
    let z = v[back+1];
    RowTrace::launch_vm_step(fs, bytes, v, back);
    b.launch_vm_data(fs, bytes, z);
    reveal(string_local);
    back
}

// Project only the observed selector tail. The kept-path relation
// already defines how the table is protected across nested calls.
#[verifier::spinoff_prover]
proof fn ordinary_selector_prefix_slice(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, end: int, table: u64) -> (trace: RowTrace)
    requires vm_prefix(fs, bytes, v), 0 <= first <= end < v.len(),
        v[first].heaps.len() > 0 && v[first].heaps.last().valid(),
        0 < table < v[first].heaps.last().words().len(),
        forall |i: int| first <= i < end ==> ({
            let a = #[trigger] v[i];
            outside_fields(a.active.kind(fs),a.active.vm.stack,a.active.vm.frame.base,table,table as nat+1)
        }),
    ensures trace.points == v.subrange(first,end+1), trace.points[0] == v[first],
        trace.points.last() == v[end], trace.kept_path(fs,bytes,table,table as nat+1),
        v[end].heaps.len() > 0 && v[end].heaps.last().valid(),
        retains(&v[first].heaps.last(),&v[end].heaps.last(),table,table as nat+1),
{
    vm_project(fs, bytes, v, end as nat);
    let full = vm_trace(fs, v, end as nat);
    let trace = RowTrace {
        points: v.subrange(first,end+1),
        ready: full.ready.subrange(first,end),
    };
    assert forall |i: int| 0 <= i < end-first implies ({
        let a = #[trigger] trace.points[i];
        &&& trace.edge(fs,bytes,i)
        &&& outside_fields(a.active.kind(fs),a.active.vm.stack,a.active.vm.frame.base,table,table as nat+1)
    }) by {
        let j = first+i;
        assert(trace.points[i] == full.points[j] && trace.points[i+1] == full.points[j+1]);
        assert(full.edge(fs,bytes,j) && trace.ready[i] == full.ready[j]);
    }
    trace.table_prefix(fs, bytes, table, table as nat+1, (end-first) as nat);
    trace
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_prefix_kept_join(fs: Seq<Function>, bytes: Seq<u8>, t: u64,
    p: RowTrace, suffix: RowTrace, trace: RowTrace)
    requires p.kept_path(fs,bytes,t,t as nat+1), suffix.kept_path(fs,bytes,t,t as nat+1),
        p.points.last() == suffix.points[0],
        trace.points == p.points.drop_last()+suffix.points, trace.ready == p.ready+suffix.ready,
    ensures trace.kept_path(fs,bytes,t,t as nat+1),
{
    let n = p.ready.len();
    assert forall |i: int| 0 <= i < trace.ready.len() implies ({
        let a = #[trigger] trace.points[i];
        &&& trace.edge(fs,bytes,i)
        &&& outside_fields(a.active.kind(fs),a.active.vm.stack,a.active.vm.frame.base,t,t as nat+1)
    }) by {
        if i < n {
            if i+1 == n { assert(trace.points[i+1] == p.points[i+1]); }
            assert(p.edge(fs,bytes,i));
        } else {
            assert(suffix.edge(fs,bytes,i-n));
        }
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_prefix_live_join(fs: Seq<Function>, p: RowTrace, suffix: RowTrace,
    trace: RowTrace, d: nat, k: usize)
    requires p.points.len() == p.ready.len()+1, suffix.points.len() == suffix.ready.len()+1,
        trace.points == p.points.drop_last()+suffix.points, trace.ready == p.ready+suffix.ready,
        suffix.live_slot(fs,0,suffix.ready.len() as int,d,k),
    ensures trace.live_slot(fs,p.ready.len() as int,trace.ready.len() as int,d,k),
{
    let n = p.ready.len();
    assert forall |i: int| n <= i < trace.ready.len() implies ({
        let a = #[trigger] trace.points[i];
        &&& d <= a.callers.len()
        &&& a.callers.len() == d ==> ({
            let op = a.active.kind(fs);
            &&& !matches!(op, Kind::Return | Kind::Finish)
            &&& if let Kind::Local(Local::Set(s)) = op { s != k && s < a.active.slots.len() } else { true }
        })
    }) by {
        assert(trace.points[i] == suffix.points[i-n]);
    }
}

// Extend the original receipt from exactly the selector entry.
#[verifier::spinoff_prover]
proof fn ordinary_selector_prefix_transfer(fs: Seq<Function>, bytes: Seq<u8>, selector: usize,
    parsed: ParsedColumns, suffix: RowTrace) -> (out: ParsedColumns)
    requires parsed.transfer(fs,bytes,selector,suffix.points[0]),
        parsed.call+1 == parsed.trace.ready.len(),
        suffix.kept_path(fs,bytes,parsed.rows(),parsed.rows() as nat+1),
        suffix.points.last().callers.len() == suffix.points[0].callers.len(),
        suffix.live_slot(fs,0,suffix.ready.len() as int,suffix.points[0].callers.len(),0),
        suffix.live_slot(fs,0,suffix.ready.len() as int,suffix.points[0].callers.len(),5),
        suffix.live_slot(fs,0,suffix.ready.len() as int,suffix.points[0].callers.len(),6),
    ensures out.transfer(fs,bytes,selector,suffix.points.last()),
        out.trace.points == parsed.trace.points.drop_last()+suffix.points,
        out.trace.ready == parsed.trace.ready+suffix.ready,
        out.trace.points[0] == parsed.trace.points[0] && out.trace.points.last() == suffix.points.last(),
        out.rows() == parsed.rows() && out.cells() == parsed.cells(),
        out.parse == parsed.parse && out.render == parsed.render && out.call == parsed.call
            && out.advances == parsed.advances,
{
    reveal(ParsedColumns::transfer);
    let p = parsed.trace;
    let trace = RowTrace { points: p.points.drop_last()+suffix.points, ready: p.ready+suffix.ready };
    let d = suffix.points[0].callers.len();
    ordinary_selector_prefix_kept_join(fs,bytes,parsed.rows(),p,suffix,trace);
    ordinary_selector_prefix_live_join(fs,p,suffix,trace,d,0);
    ordinary_selector_prefix_live_join(fs,p,suffix,trace,d,5);
    ordinary_selector_prefix_live_join(fs,p,suffix,trace,d,6);
    assert(trace.points[parsed.call+1] == p.points[parsed.call+1]);
    ParsedColumns { trace, ..parsed }
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_prefix_height(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    end: int, selector: usize, views: usize, defs: usize, hyp: usize)
    requires vm_prefix(fs,bytes,v), 0 <= end < v.len(),
        ordinary_selector_prefix_code(fs,selector,views,defs,hyp),
        v[end].active.id == selector && v[end].active.vm.frame.pc == 6,
    ensures v[end].active.vm.stack.len() == v[end].active.vm.frame.base,
{
    use crate::procedure::next_depth;
    let code = fs[selector as int].code@;
    assert(crate::procedure::valid_function(fs,PRIMITIVES@,selector as int));
    assert(code[0].depth == 0);
    next_depth(fs,PRIMITIVES@,selector as int,0,false,0,1);
    next_depth(fs,PRIMITIVES@,selector as int,1,false,1,0);
    next_depth(fs,PRIMITIVES@,selector as int,2,false,0,1);
    next_depth(fs,PRIMITIVES@,selector as int,3,false,1,0);
    next_depth(fs,PRIMITIVES@,selector as int,4,false,0,1);
    next_depth(fs,PRIMITIVES@,selector as int,5,false,1,0);
    assert(code[6].depth == 0);
    vm_project(fs,bytes,v,end as nat);
    let full = vm_trace(fs,v,end as nat);
    full.nested_progress(fs,bytes,end as nat);
    assert(full.points[end] == v[end]);
    let a = v[end];
    assert(a.active.linked(fs,a.callers,v[0].active));
    assert(crate::procedure::arrived(fs,PRIMITIVES@,selector as int,point(a.active.vm)));
    assert(a.active.vm.frame.base <= a.active.vm.stack.len());
}

/// Extend the render handoff to the real ColumnBuffers start at PC6.
/// The outer row counters stay at zero. Selection happens after this cut.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_selector_prefix_handoff(fs: Seq<Function>, bytes: Seq<u8>,
    drive: DrivePath, entry: int, limit: int, parsed: ParsedColumns, selector: usize,
    views: usize, defs: usize, hyp: usize) -> (out: (int, ParsedColumns))
    requires vm_prefix(fs,bytes,drive.v), ordinary_selector_prefix_code(fs,selector,views,defs,hyp),
        0 <= entry < limit < drive.v.len(), ({
            let v = drive.v;
            let a = v[entry];
            let z = v[limit];
            let t = parsed.rows();
            &&& parsed.transfer(fs,bytes,selector,a) && parsed.call+1 == parsed.trace.ready.len()
            &&& parsed.trace.ready.len() <= entry
            &&& parsed.trace.points == v.subrange(entry-parsed.trace.ready.len(),entry+1)
            &&& a.active.id == selector && a.active.vm.frame.pc == 0 && a.active.slots.len() == 36
            &&& a.active.slots[0].value == t && a.active.slots[5] == arg(0) && a.active.slots[6] == arg(0)
            &&& a.heaps.len() > 0 && a.heaps.last().valid() && 0 < t < a.heaps.last().words().len()
            &&& z.active.id == selector && 6 <= z.active.vm.frame.pc && z.callers.len() == a.callers.len()
            &&& forall |i: int| entry <= i < limit ==> ({
                let b = #[trigger] v[i];
                outside_fields(b.active.kind(fs),b.active.vm.stack,b.active.vm.frame.base,t,t as nat+1)
            })
        }),
    ensures ({
        let (end, cols) = out;
        let v = drive.v;
        let a = v[entry];
        let z = v[end];
        &&& entry < end <= limit && z.active.id == selector && z.active.vm.frame.pc == 6
        &&& z.callers == a.callers && z.active.slots.len() == 36
        &&& z.active.vm.stack.len() == z.active.vm.frame.base
        &&& cols.transfer(fs,bytes,selector,z) && cols.trace.points.last() == z
        &&& cols.trace.points[0] == parsed.trace.points[0]
        &&& cols.trace.points == v.subrange(entry-parsed.trace.ready.len(),end+1)
        &&& cols.rows() == parsed.rows() && cols.cells() == parsed.cells() && cols.advances == parsed.advances
        &&& z.active.slots[0] == a.active.slots[0] && z.active.slots[5] == arg(0) && z.active.slots[6] == arg(0)
        &&& z.heaps.len() > 0 && z.heaps.last().valid()
        &&& z.heaps.last().words()[cols.rows() as int]@ == cols.cells()
    }),
{
    let v = drive.v;
    let a = v[entry];
    let r1 = ordinary_selector_prefix_pair(fs,bytes,v,entry,limit,selector,views,35);
    let r2 = ordinary_selector_prefix_pair(fs,bytes,v,r1+1,limit,selector,defs,34);
    let r3 = ordinary_selector_prefix_pair(fs,bytes,v,r2+1,limit,selector,hyp,22);
    let end = r3+1;
    let trace = ordinary_selector_prefix_slice(fs,bytes,v,entry,end,parsed.rows());
    let d = a.callers.len();
    assert forall |i: int| 0 <= i < trace.ready.len() implies ({
        let b = #[trigger] trace.points[i];
        &&& d <= b.callers.len()
        &&& b.callers.len() == d ==> ({
            let op = b.active.kind(fs);
            &&& !matches!(op, Kind::Return | Kind::Finish)
            &&& if let Kind::Local(Local::Set(k)) = op {
                k != 0 && k != 5 && k != 6 && k < b.active.slots.len()
            } else { true }
        })
    }) by {
        let j = entry+i;
        assert(trace.points[i] == v[j]);
        if entry < j < r1 { assert(d < v[j].callers.len()); }
        else if r1+1 < j < r2 { assert(d < v[j].callers.len()); }
        else if r2+1 < j < r3 { assert(d < v[j].callers.len()); }
        else { assert(j == entry || j == r1 || j == r1+1 || j == r2 || j == r2+1 || j == r3); }
    }
    assert(trace.live_slot(fs,0,trace.ready.len() as int,d,0));
    assert(trace.live_slot(fs,0,trace.ready.len() as int,d,5));
    assert(trace.live_slot(fs,0,trace.ready.len() as int,d,6));
    let cols = ordinary_selector_prefix_transfer(fs,bytes,selector,parsed,trace);
    trace.saved_slot(fs,bytes,parsed.rows(),0,trace.ready.len() as int,d,0,trace.ready.len() as int);
    cols.delivered(fs,bytes,selector,v[end]);
    ordinary_selector_prefix_height(fs,bytes,v,end,selector,views,defs,hyp);
    assert(cols.trace.points =~= v.subrange(entry-parsed.trace.ready.len(),end+1)) by {
        let n = parsed.trace.ready.len();
        assert(parsed.trace.points.len() == n+1);
        assert forall |k: int| 0 <= k < cols.trace.points.len() implies
            (#[trigger] cols.trace.points[k]) == v[entry-n+k] by {
            if k < n { assert(cols.trace.points[k] == parsed.trace.points[k]); }
            else { assert(cols.trace.points[k] == trace.points[k-n]); }
        }
    }
    (end,cols)
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_init_buffer_pair(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, first: int, id: usize, i: int, buffers: ColumnBuffers)
    requires vm_prefix(fs,bytes,v), column_buffers_code(fs,id), 0 <= i < 6,
        0 <= first && first+12 < v.len(),
        buffers.points == Seq::new(7,|j:int| v[first+2*j]),
        buffers.store == Seq::new(6,|j:int| v[first+2*j+1]),
        buffers.ready == Seq::new(6,|j:int| v[first+2*j].dispatch_input(fs,v[first+2*j+1])),
        v[first+2*i].active.id == id && v[first+2*i].active.vm.frame.pc == 6+2*i,
    ensures buffers.pair(fs,id,i),
        v[first+2*i+2].active.id == id && v[first+2*i+2].active.vm.frame.pc == 8+2*i,
{
    let p = first+2*i;
    let a = v[p];
    let b = v[p+1];
    let c = v[p+2];
    let full = vm_trace(fs,v,(p+2) as nat);
    vm_project(fs,bytes,v,(p+2) as nat);
    assert(column_alloc(fs[id as int].code@,i));
    assert(a.active.kind(fs) == Kind::Op(12));
    assert(full.edge(fs,bytes,p));
    a.launch_vm_data(fs,bytes,b);
    assert(b.active.kind(fs) == Kind::Local(Local::Set(if i == 0 {20usize} else {(22+i) as usize})));
    assert(full.edge(fs,bytes,p+1));
    b.launch_vm_data(fs,bytes,c);
    a.launch_vm_buffer(fs,bytes,b,a.dispatch_input(fs,b));
    reveal(string_local);
    reveal(ColumnBuffers::pair);
    assert(buffers.points[i] == a && buffers.store[i] == b && buffers.points[i+1] == c);
    assert(buffers.ready[i] == a.dispatch_input(fs,b));
}

// Recover the six allocation/set pairs from adjacent snapshots of the
// selector. The original allocation contract determines their handles.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_selector_init_buffers(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, first: int, id: usize) -> (buffers: ColumnBuffers)
    requires vm_prefix(fs,bytes,v), column_buffers_code(fs,id), 0 <= first && first+12 < v.len(),
        v[first].active.id == id && v[first].active.vm.frame.pc == 6,
        v[first].heaps.len() > 0 && v[first].heaps.last().valid(),
    ensures buffers.steps(fs,id), buffers.start == v[first], buffers.next == v[first+12],
        buffers.points == Seq::new(7,|j:int| v[first+2*j]),
        buffers.store == Seq::new(6,|j:int| v[first+2*j+1]),
{
    let buffers = ColumnBuffers {
        start: v[first],
        points: Seq::new(7,|j:int| v[first+2*j]),
        store: Seq::new(6,|j:int| v[first+2*j+1]),
        ready: Seq::new(6,|j:int| v[first+2*j].dispatch_input(fs,v[first+2*j+1])),
        next: v[first+12],
    };
    ordinary_selector_init_buffer_pair(fs,bytes,v,first,id,0,buffers);
    ordinary_selector_init_buffer_pair(fs,bytes,v,first,id,1,buffers);
    ordinary_selector_init_buffer_pair(fs,bytes,v,first,id,2,buffers);
    ordinary_selector_init_buffer_pair(fs,bytes,v,first,id,3,buffers);
    ordinary_selector_init_buffer_pair(fs,bytes,v,first,id,4,buffers);
    ordinary_selector_init_buffer_pair(fs,bytes,v,first,id,5,buffers);
    assert forall |i:int| 0 <= i < 6 implies #[trigger] buffers.pair(fs,id,i) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    buffers
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_init_get(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, i: int, slot: usize)
    requires vm_prefix(fs,bytes,v), 0 <= i < v.len()-1,
        v[i].active.kind(fs) == Kind::Local(Local::Get(slot)),
    ensures ({
        let a = v[i];
        let b = v[i+1];
        &&& b.active.id == a.active.id && b.callers == a.callers && b.heaps == a.heaps
        &&& b.active.slots == a.active.slots
        &&& b.active.vm.stack == a.active.vm.stack.push(a.active.slots[slot as int])
        &&& b.active.vm.frame.pc == a.active.vm.frame.pc+1
        &&& b.active.vm.fuel+1 == a.active.vm.fuel
    }),
{
    RowTrace::launch_vm_step(fs,bytes,v,i);
    v[i].launch_vm_data(fs,bytes,v[i+1]);
    reveal(string_local);
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_init_call(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, i: int, parent: usize, id: usize)
    requires vm_prefix(fs,bytes,v), column_call_code(fs,parent,id,bytes), 0 <= i && i+4 < v.len(),
        v[i].active.id == parent && v[i].active.vm.frame.pc == 18,
    ensures ({
        let a = v[i];
        let c = v[i+3];
        let b = v[i+4];
        &&& c.active.id == parent && c.active.vm.frame.pc == 21 && c.active.slots == a.active.slots
        &&& c.call(fs,b) && b.active.id == id && b.active.vm.frame.pc == 0
        &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.frame.base == a.active.vm.stack.len()
        &&& b.active.slots.len() == 15 && b.active.slots[3] == arg(0)
        &&& b.active.slots[0] == a.active.slots[25]
        &&& b.active.slots[1] == a.active.slots[26]
        &&& b.active.slots[2] == a.active.slots[27]
        &&& b.heaps == a.heaps && b.active.vm.fuel+6 == a.active.vm.fuel
    }),
{
    reveal(column_call_code);
    reveal(column_math_code);
    ordinary_selector_init_get(fs,bytes,v,i,25);
    ordinary_selector_init_get(fs,bytes,v,i+1,26);
    ordinary_selector_init_get(fs,bytes,v,i+2,27);
    RowTrace::launch_vm_step(fs,bytes,v,i+3);
    let a = v[i];
    let c = v[i+3];
    let b = v[i+4];
    assert(c.call(fs,b));
    assert(c.active.vm.stack == a.active.vm.stack.push(a.active.slots[25])
        .push(a.active.slots[26]).push(a.active.slots[27]));
    assert(b.active.vm.stack =~= a.active.vm.stack);
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_init_table_edge(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, first: int, parent: usize, id: usize, p: int, init: ColumnInit)
    requires vm_prefix(fs,bytes,v), column_call_code(fs,parent,id,bytes),
        0 <= first && first+16 < v.len(), 0 <= p < 16,
        v[first+p].active.id == id && v[first+p].active.vm.frame.pc == p,
        init.at == v.subrange(first,first+17),
        init.ready == Seq::new(16,|j:int| v[first+j].dispatch_input(fs,v[first+j+1])),
    ensures init.edge(fs,id,bytes,p),
        v[first+p+1].active.id == id && v[first+p+1].active.vm.frame.pc == p+1,
{
    reveal(column_call_code);
    reveal(column_math_code);
    let a = v[first+p];
    let b = v[first+p+1];
    let r = a.dispatch_input(fs,b);
    let code = fs[id as int].code@;
    let k = a.active.kind(fs);
    if 2 <= p <= 13 {
        let j = (p-2)/3;
        assert(column_arg(code,bytes,j));
        assert(p == 2+3*j || p == 3+3*j || p == 4+3*j);
    }
    let full = vm_trace(fs,v,(first+p+1) as nat);
    vm_project(fs,bytes,v,(first+p+1) as nat);
    assert(full.edge(fs,bytes,first+p));
    a.launch_vm_data(fs,bytes,b);
    reveal(string_local);
    reveal(ColumnInit::edge);
    assert(init.at[p] == a && init.at[p+1] == b && init.ready[p] == r);
    if p == 0 || p == 14 || p == 4 || p == 7 || p == 10 || p == 13 {
        assert(matches!(k,Kind::Op(12 | 16)));
        a.launch_vm_buffer(fs,bytes,b,r);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_init_table_prefix(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, first: int, parent: usize, id: usize, n: nat, init: ColumnInit)
    requires vm_prefix(fs,bytes,v), column_call_code(fs,parent,id,bytes),
        0 <= first && first+16 < v.len(), n <= 16,
        v[first].active.id == id && v[first].active.vm.frame.pc == 0,
        init.at == v.subrange(first,first+17),
        init.ready == Seq::new(16,|j:int| v[first+j].dispatch_input(fs,v[first+j+1])),
    ensures v[first+n].active.id == id && v[first+n].active.vm.frame.pc == n,
        forall |p:int| 0 <= p < n ==> #[trigger] init.edge(fs,id,bytes,p),
    decreases n,
{
    if n > 0 {
        ordinary_selector_init_table_prefix(fs,bytes,v,first,parent,id,(n-1) as nat,init);
        ordinary_selector_init_table_edge(fs,bytes,v,first,parent,id,n-1,init);
    }
}

// From the six physical allocations to the first loop of sel_column_tables.
// The helper's input and output are both on the original selector trace.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_selector_init_tables(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, first: int, parent: usize, id: usize, buffers: ColumnBuffers)
    -> (init: ColumnInit)
    requires vm_prefix(fs,bytes,v), column_call_code(fs,parent,id,bytes), 0 <= first && first+20 < v.len(),
        buffers.steps(fs,parent), buffers.next == v[first],
        buffers.start.active.slots.len() == 36,
        buffers.start.active.vm.stack.len() == buffers.start.active.vm.frame.base,
    ensures init.at == v.subrange(first+4,first+21), init.steps(fs,id,bytes), ({
        let a = init.at[0];
        let b = init.at[16];
        let h = a.heaps.last();
        let z = b.heaps.last();
        let n = h.words().len() as int;
        &&& v[first+3].call(fs,a) && a.active.id == id
        &&& a.heaps == buffers.next.heaps && a.active.vm.fuel+6 == buffers.next.active.vm.fuel
        &&& a.active.slots[0] == buffers.next.active.slots[25]
        &&& a.active.slots[1] == buffers.next.active.slots[26]
        &&& a.active.slots[2] == buffers.next.active.slots[27]
        &&& a.active.slots[3] == arg(0)
        &&& init_frame(a,b,16,26)
        &&& b.active.slots == a.active.slots.update(14,arg(n as u64)).update(11,arg((n+5) as u64))
        &&& b.active.vm.fuel+50 == buffers.start.active.vm.fuel
        &&& column_tables(b) && b.active.slots[3] == arg(0)
        &&& column_words(b,0).len() == 0 && column_words(b,1).len() == 0 && column_words(b,2).len() == 0
        &&& z.used() == h.used()+72 && z.active() == h.active()+72
        &&& z.words().len() == n+6 && z.words()[n+5]@.len() == 0
        &&& forall |j:int| 0 <= j < n ==> #[trigger] z.words()[j] == h.words()[j]
        &&& z.words()[n]@.len() == 4
        &&& forall |j:int| 0 <= j < 4 ==> (#[trigger] z.words()[n+1+j])@ == arg_bytes(j)
            && z.words()[n]@[j] == n+1+j
    }),
{
    reveal(column_call_code);
    buffers.advance(fs,parent);
    ordinary_selector_init_call(fs,bytes,v,first,parent,id);
    let entry = first+4;
    let init = ColumnInit {
        at: v.subrange(entry,entry+17),
        ready: Seq::new(16,|j:int| v[entry+j].dispatch_input(fs,v[entry+j+1])),
    };
    ordinary_selector_init_table_prefix(fs,bytes,v,entry,parent,id,16,init);
    reveal(ColumnInit::steps);
    assert(init.at[0] == v[entry]);
    init.finish(fs,parent,id,bytes);
    let a = init.at[0];
    let b = init.at[16];
    let h = a.heaps.last();
    let z = b.heaps.last();
    let n = h.words().len() as int;
    crate::buffer_rules::replay_limits();
    assert(n+6 <= u64::MAX);
    assert forall |j:int| 0 <= j < 4 implies #[trigger] ColumnInit::argument(z,n,j) by {
        assert(z.words()[n+1+j]@ == arg_bytes(j));
    }
    assert(column_tables(b));
    assert forall |j:int| 0 <= j < 3 implies (#[trigger] column_words(b,j)).len() == 0 by {
        assert(j == 0 || j == 1 || j == 2);
        let t = b.active.slots[j].value as int;
        assert(t == buffers.next.active.slots[25+j].value);
        assert(z.words()[t] == h.words()[t]);
    }
    init
}

// Skip a child only at its first actual return to the selector. Before
// the first loop, each selector instruction advances its PC by one.
#[verifier::spinoff_prover]
proof fn ordinary_selector_init_walk(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    i: int, limit: int, id: usize, head: int, read: int, call: int, end: int, clock: usize)
    -> (at: int)
    requires vm_prefix(fs,bytes,v), clock_dispatch(fs,id,clock,head,end,read,call),
        0 <= i <= limit < v.len(), v[i].active.id == id,
        18 <= v[i].active.vm.frame.pc <= head,
        v[limit].active.id == id && head <= v[limit].active.vm.frame.pc,
        v[limit].callers == v[i].callers,
    ensures i <= at <= limit, v[at].active.id == id && v[at].active.vm.frame.pc == head,
        v[at].callers == v[i].callers, ({
            let d = v[i].callers.len();
            forall |j:int| i <= j < at ==> ({
                let p = #[trigger] v[j];
                &&& p.callers.len() >= d
                &&& p.callers.len() == d ==> p.active.id == id
                    && v[i].active.vm.frame.pc <= p.active.vm.frame.pc < head
            })
        }),
    decreases head-v[i].active.vm.frame.pc,
{
    let a = v[i];
    let pc = a.active.vm.frame.pc as int;
    if pc == head { return i; }
    assert(i < limit && pc < fs[id as int].code@.len());
    let kind = a.active.kind(fs);
    assert(clock_live(kind,pc,head,read,call,end));
    let next = if kind is Call {
        RowTrace::ordinary_walk_call_return(fs,bytes,v,i,limit)
    } else {
        RowTrace::launch_vm_step(fs,bytes,v,i);
        a.launch_vm_data(fs,bytes,v[i+1]);
        i+1
    };
    let at = ordinary_selector_init_walk(fs,bytes,v,next,limit,id,head,read,call,end,clock);
    assert forall |j:int| i <= j < at implies ({
        let b = #[trigger] v[j];
        &&& b.callers.len() >= a.callers.len()
        &&& b.callers.len() == a.callers.len() ==> b.active.id == id
            && pc <= b.active.vm.frame.pc < head
    }) by {
        if i < j < next {
            assert(kind is Call && v[j].callers.len() > a.callers.len());
        } else if j >= next {
            assert(v[next].active.vm.frame.pc == pc+1);
        }
    }
    at
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_init_loop_stack(fs: Seq<Function>, bytes: Seq<u8>,
    v: Seq<RowPoint>, i: int, id: usize)
    requires vm_prefix(fs,bytes,v), 0 <= i < v.len(), v[i].active.id == id,
        id < fs.len(), v[i].active.vm.frame.pc < fs[id as int].code@.len(),
        v[i].active.kind(fs) == Kind::Loop,
    ensures v[i].active.vm.stack.len() == v[i].active.vm.frame.base,
{
    vm_project(fs,bytes,v,i as nat);
    let r = vm_trace(fs,v,i as nat);
    r.nested_progress(fs,bytes,i as nat);
    let a = v[i].active;
    let pc = a.vm.frame.pc as int;
    assert(crate::procedure::valid_function(fs,PRIMITIVES@,id as int));
    assert(crate::procedure::valid_row(fs,PRIMITIVES@,id as int,pc));
    assert(fs[id as int].code@[pc].depth == 0);
}

#[verifier::spinoff_prover]
proof fn ordinary_selector_init_keep_slots(fs: Seq<Function>, v: Seq<RowPoint>, first: int,
    at: int, id: usize, clock: usize, head: int, end: int, read: int, call: int,
    trace: RowTrace, slot: usize)
    requires clock_dispatch(fs,id,clock,head,end,read,call), 0 <= first <= at < v.len(),
        valid_program(fs,PRIMITIVES@),
        trace.points == v.subrange(first,at+1), trace.ready.len() == at-first,
        slot == 0 || slot == 5 || slot == 6, ({
            let d = v[first].callers.len();
            forall |j:int| first <= j < at ==> ({
                let p = #[trigger] v[j];
                &&& p.callers.len() >= d
                &&& p.callers.len() == d ==> p.active.id == id && 6 <= p.active.vm.frame.pc < head
                    && p.active.slots.len() == 36
            })
        }),
    ensures trace.live_slot(fs,0,trace.ready.len() as int,v[first].callers.len(),slot),
{
    let d = v[first].callers.len();
    assert forall |j:int| 0 <= j < trace.ready.len() implies ({
        let p = #[trigger] trace.points[j];
        &&& d <= p.callers.len()
        &&& p.callers.len() == d ==> ({
            let kind = p.active.kind(fs);
            &&& !matches!(kind,Kind::Return | Kind::Finish)
            &&& if let Kind::Local(Local::Set(s)) = kind { s != slot && s < p.active.slots.len() }
                else { true }
        })
    }) by {
        let p = trace.points[j];
        let pc = p.active.vm.frame.pc as int;
        assert(p == v[first+j]);
        if p.callers.len() == d {
            assert(crate::procedure::valid_function(fs,PRIMITIVES@,id as int));
            assert(clock_live(p.active.kind(fs),pc,head,read,call,end));
            assert(crate::procedure::valid_row(fs,PRIMITIVES@,id as int,pc));
        }
    }
}

// The protected row table and both cursors reach the first selector loop
// on the same trace. Keep the existing clock-scope consumer downstream.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_selector_init_head(fs: Seq<Function>, bytes: Seq<u8>, drive: DrivePath,
    first: int, limit: int, id: usize, clock: usize, head: int, end: int, read: int, call: int,
    parsed: ParsedColumns, buffers: ColumnBuffers) -> (out: (int, RowTrace))
    requires vm_prefix(fs,bytes,drive.v), declared_slots(fs,drive.v[0].active),
        clock_dispatch(fs,id,clock,head,end,read,call),
        0 <= first && first+12 <= limit < drive.v.len(), ({
            let v = drive.v;
            let t = parsed.rows();
            let a = v[first];
            let z = v[limit];
            &&& parsed.transfer(fs,bytes,id,a)
            &&& buffers.steps(fs,id) && buffers.start == a && buffers.next == v[first+12]
            &&& buffers.points == Seq::new(7,|j:int| v[first+2*j])
            &&& buffers.store == Seq::new(6,|j:int| v[first+2*j+1])
            &&& a.active.slots.len() == 36 && a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.active.slots[5] == arg(0) && a.active.slots[6] == arg(0)
            &&& z.active.id == id && head <= z.active.vm.frame.pc && z.callers == a.callers
            &&& forall |j:int| first <= j < limit ==> ({
                let p = #[trigger] v[j];
                outside_fields(p.active.kind(fs),p.active.vm.stack,p.active.vm.frame.base,t,t as nat+1)
            })
        }),
    ensures ({
        let (at,trace) = out;
        let v = drive.v;
        let a = v[first];
        let b = v[at];
        let t = parsed.rows();
        let d = a.callers.len();
        &&& first+12 <= at <= limit && b.active.id == id && b.active.vm.frame.pc == head
        &&& b.callers == a.callers && b.active.slots.len() == 36
        &&& b.active.vm.stack.len() == b.active.vm.frame.base
        &&& trace.points == v.subrange(first,at+1) && trace.points[0] == a && trace.points.last() == b
        &&& trace.kept_path(fs,bytes,t,t as nat+1)
        &&& trace.live_slot(fs,0,trace.ready.len() as int,d,0)
        &&& trace.live_slot(fs,0,trace.ready.len() as int,d,5)
        &&& trace.live_slot(fs,0,trace.ready.len() as int,d,6)
        &&& b.active.slots[0] == a.active.slots[0] && b.active.slots[0].value == t
        &&& b.active.slots[5] == arg(0) && b.active.slots[6] == arg(0)
        &&& b.heaps.len() > 0 && b.heaps.last().valid()
        &&& 0 < t < b.heaps.last().words().len() && b.heaps.last().words()[t as int]@ == parsed.cells()
    }),
{
    let v = drive.v;
    let a = v[first];
    let t = parsed.rows();
    buffers.advance(fs,id);
    parsed.delivered(fs,bytes,id,a);
    let at = ordinary_selector_init_walk(fs,bytes,v,first+12,limit,id,head,read,call,end,clock);
    let trace = ordinary_selector_prefix_slice(fs,bytes,v,first,at,t);
    let d = a.callers.len();
    assert forall |j:int| first <= j < at implies ({
        let p = #[trigger] v[j];
        &&& p.callers.len() >= d
        &&& p.callers.len() == d ==> p.active.id == id && 6 <= p.active.vm.frame.pc < head
            && p.active.slots.len() == 36
    }) by {
        if j < first+12 {
            let k = (j-first)/2;
            buffers.prefix(fs,id,k as nat);
            let p = first+2*k;
            assert(buffers.points[k] == v[p]);
            if j != p {
                assert(j == p+1 && buffers.store[k] == v[j]);
                reveal(ColumnBuffers::pair);
                assert(buffers.pair(fs,id,k));
                assert(column_alloc(fs[id as int].code@,k));
                assert(v[p].active.kind(fs) == Kind::Op(12));
                v[p].allocate_word(fs,seq![],v[j],buffers.ready[k]);
            }
        }
        prefix_slots(fs,bytes,v,j as nat);
    }
    ordinary_selector_init_keep_slots(fs,v,first,at,id,clock,head,end,read,call,trace,0);
    ordinary_selector_init_keep_slots(fs,v,first,at,id,clock,head,end,read,call,trace,5);
    ordinary_selector_init_keep_slots(fs,v,first,at,id,clock,head,end,read,call,trace,6);
    trace.saved_slot(fs,bytes,t,0,trace.ready.len() as int,d,0,trace.ready.len() as int);
    trace.saved_slot(fs,bytes,t,0,trace.ready.len() as int,d,5,trace.ready.len() as int);
    trace.saved_slot(fs,bytes,t,0,trace.ready.len() as int,d,6,trace.ready.len() as int);
    assert(length_loop_code(fs[id as int].code@,head,5,0,end+1));
    ordinary_selector_init_loop_stack(fs,bytes,v,at,id);
    assert(v[at] == trace.points[trace.ready.len() as int]);
    assert(v[at].active.slots[0] == a.active.slots[0]);
    assert(v[at].active.slots[5] == arg(0) && v[at].active.slots[6] == arg(0));
    assert(v[at].heaps.last().words()[t as int] == a.heaps.last().words()[t as int]);
    (at,trace)
}

// Consume the original length guard at the head, including its actual
// comparison receipt. Equality keeps the original loop exit.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_selector_init_guard(fs: Seq<Function>, bytes: Seq<u8>, drive: DrivePath,
    p: int, id: usize, head: int, exit: int) -> (next: int)
    requires vm_prefix(fs,bytes,drive.v), RowTrace::ordinary_edges(fs,bytes,drive.v,drive.seg),
        0 <= p && p+6 < drive.v.len(), id < fs.len(),
        length_loop_code(fs[id as int].code@,head,5,0,exit), ({
            let a = drive.v[p];
            let t = a.active.slots[0].value;
            &&& a.active.id == id && a.active.vm.frame.pc == head && a.active.slots.len() == 36
            &&& a.active.slots[5] == arg(0) && a.active.slots[6] == arg(0)
            &&& a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.heaps.len() > 0 && a.heaps.last().valid()
            &&& 0 < t < a.heaps.last().words().len()
            &&& a.heaps.last().words()[t as int]@.len() == 0 ==> p+7 < drive.v.len()
        }),
    ensures ({
        let a = drive.v[p];
        let b = drive.v[next];
        let t = a.active.slots[0].value as int;
        let h = a.heaps.last();
        let empty = h.words()[t]@.len() == 0;
        &&& next == if empty { p+7 } else { p+6 }
        &&& init_frame(a,b,if empty { exit } else { head+8 },11)
        &&& b.active.slots == a.active.slots && b.heaps.last() == h
    }),

{
    let v = drive.v;
    let r = RowTrace {
        points: v.subrange(p,p+7),
        ready: Seq::new(6,|j:int| v[p+j].dispatch_input(fs,v[p+j+1])),
    };
    let a = v[p];
    RowTrace::launch_vm_step(fs,bytes,v,p);
    assert(string_dispatch(fs,id,a,v[p+1]));
    assert(v[p+1].active.vm.frame.pc == head+1);
    RowTrace::launch_vm_step(fs,bytes,v,p+1);
    v[p+1].launch_vm_data(fs,bytes,v[p+2]);
    RowTrace::launch_vm_step(fs,bytes,v,p+2);
    v[p+2].launch_vm_data(fs,bytes,v[p+3]);
    RowTrace::ordinary_length(fs,bytes,v,p+3);
    RowTrace::launch_vm_step(fs,bytes,v,p+4);
    RowTrace::ordinary_operation_on(fs,bytes,v,drive.seg,p+4);
    RowTrace::launch_vm_numeric(fs,bytes,v[p+4],v[p+5],10);
    v[p+4].launch_vm_data(fs,bytes,v[p+5]);
    RowTrace::launch_vm_step(fs,bytes,v,p+5);
    assert(string_dispatch(fs,id,v[p+5],v[p+6]));
    assert(r.points[0] == a && r.points[6] == v[p+6]);
    let x = a.active.vm.stack;
    let h = a.heaps.last();
    let t = a.active.slots[0].value as int;
    let n = h.words()[t]@.len();
    reveal(string_local);
    assert(v[p+3].active.vm.stack == x.push(arg(0)).push(a.active.slots[0]));
    let ready = r.ready[3];
    v[p+3].rule_guard_length(fs,v[p+4],ready);
    assert(v[p+4].active.vm.stack =~= x.push(arg(0)).push(arg(n as u64)));
    blank_binary(fs,id,v[p+4].active.vm,v[p+5].active.vm,x,arg(0),arg(n as u64),10);
    if v[p+5].active.vm.stack.last().value == 0 {
        assert(r.length_test_steps(fs,id,v[p+6]));
        r.length_test_branch(fs,id,head,5,0,exit,v[p+6]);
        p+6
    } else {
        assert(n == 0);
        assert(v[p+6].active.vm.frame.pc == head+6);
        RowTrace::launch_vm_step(fs,bytes,v,p+6);
        assert(string_dispatch(fs,id,v[p+6],v[p+7]));
        assert(r.length_test_steps(fs,id,v[p+7]));
        r.length_test_branch(fs,id,head,5,0,exit,v[p+7]);
        p+7
    }
}

// Bind both initialization cuts and the first row guard to the selector
// invocation that received the original parse table.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_selector_init_first_row(fs: Seq<Function>, bytes: Seq<u8>,
    drive: DrivePath, first: int, limit: int, id: usize, tables: usize, clock: usize,
    head: int, end: int, read: int, call: int, parsed: ParsedColumns)
    -> (out: (ColumnBuffers, ColumnInit, RowTrace, int, int))
    requires vm_prefix(fs,bytes,drive.v), declared_slots(fs,drive.v[0].active),
        RowTrace::ordinary_edges(fs,bytes,drive.v,drive.seg),
        clock_dispatch(fs,id,clock,head,end,read,call), column_call_code(fs,id,tables,bytes),
        0 <= first && first+32 < drive.v.len() && first+12 <= limit && limit+7 < drive.v.len(),
        ({
            let v = drive.v;
            let t = parsed.rows();
            let a = v[first];
            &&& parsed.transfer(fs,bytes,id,a)
            &&& a.active.id == id && a.active.vm.frame.pc == 6 && a.active.slots.len() == 36
            &&& a.active.vm.stack.len() == a.active.vm.frame.base
            &&& a.active.slots[5] == arg(0) && a.active.slots[6] == arg(0)
            &&& a.heaps.len() > 0 && a.heaps.last().valid()
            &&& v[limit].active.id == id && head <= v[limit].active.vm.frame.pc
            &&& v[limit].callers == a.callers
            &&& forall |j:int| first <= j < limit ==> ({
                let p = #[trigger] v[j];
                outside_fields(p.active.kind(fs),p.active.vm.stack,p.active.vm.frame.base,t,t as nat+1)
            })
        }),
    ensures ({
        let (buffers,init,trace,at,next) = out;
        let v = drive.v;
        let a = v[first];
        let b = v[next];
        let t = parsed.rows();
        let empty = parsed.cells().len() == 0;
        &&& buffers.steps(fs,id) && buffers.start == a && buffers.next == v[first+12]
        &&& init.steps(fs,tables,bytes) && init.at == v.subrange(first+16,first+33)
        &&& init.at[16].active.id == tables && init.at[16].active.vm.frame.pc == 16
        &&& init.at[16].active.vm.fuel+50 == a.active.vm.fuel
        &&& column_tables(init.at[16]) && init.at[16].active.slots[3] == arg(0)
        &&& column_words(init.at[16],0).len() == 0 && column_words(init.at[16],1).len() == 0
        &&& column_words(init.at[16],2).len() == 0
        &&& first+12 <= at <= limit && trace.points == v.subrange(first,at+1)
        &&& trace.kept_path(fs,bytes,t,t as nat+1)
        &&& v[at].active.id == id && v[at].active.vm.frame.pc == head
        &&& at < next < v.len() && next == if empty { at+7 } else { at+6 }
        &&& init_frame(v[at],b,if empty { end+1 } else { head+8 },11)
        &&& b.callers == a.callers && b.active.slots.len() == 36
        &&& b.active.slots[0] == a.active.slots[0] && b.active.slots[0].value == t
        &&& b.active.slots[5] == arg(0) && b.active.slots[6] == arg(0)
        &&& 0 < t < b.heaps.last().words().len() && b.heaps.last().words()[t as int]@ == parsed.cells()
    }),
{
    reveal(column_call_code);
    let v = drive.v;
    let buffers = ordinary_selector_init_buffers(fs,bytes,v,first,id);
    let init = ordinary_selector_init_tables(fs,bytes,v,first+12,id,tables,buffers);
    let (at,trace) = ordinary_selector_init_head(fs,bytes,drive,first,limit,id,clock,head,end,read,call,
        parsed,buffers);
    let next = ordinary_selector_init_guard(fs,bytes,drive,at,id,head,end+1);
    (buffers,init,trace,at,next)
}

// Select guard snapshots at the depth of this invocation. A nested call
// can have a PC16 of its own, so its snapshots do not enter this sequence.
pub(super) open spec fn ordinary_column_loop_head(v: Seq<RowPoint>, i: int, entry: int) -> bool {
    &&& v[i].callers.len() == v[entry].callers.len()
    &&& v[i].active.id == v[entry].active.id && v[i].active.vm.frame.pc == 16
}

pub(super) closed spec fn ordinary_column_loop_heads(v: Seq<RowPoint>, entry: int, end: int) -> Seq<int>
    decreases (end-entry+1) as nat,
{
    if end < entry {
        seq![]
    } else {
        let earlier = ordinary_column_loop_heads(v,entry,end-1);
        if ordinary_column_loop_head(v,end,entry) { earlier.push(end) } else { earlier }
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_column_loop_heads_order(v: Seq<RowPoint>, entry: int, end: int)
    requires 0 <= entry <= end < v.len(), ordinary_column_loop_head(v,entry,entry),
    ensures ({
        let heads = ordinary_column_loop_heads(v,entry,end);
        &&& heads.len() > 0 && heads[0] == entry
        &&& forall |k:int| 0 <= k < heads.len() ==> ({
            let j = #[trigger] heads[k];
            &&& entry <= j <= end && ordinary_column_loop_head(v,j,entry)
            &&& k > 0 ==> heads[k-1] < j
        })
        &&& forall |j:int| entry <= j <= end && #[trigger] ordinary_column_loop_head(v,j,entry)
            ==> heads.contains(j)
    }),
    decreases end-entry,
{
    reveal_with_fuel(ordinary_column_loop_heads,2);
    if entry < end {
        ordinary_column_loop_heads_order(v,entry,end-1);
        let earlier = ordinary_column_loop_heads(v,entry,end-1);
        let heads = ordinary_column_loop_heads(v,entry,end);
        assert forall |j:int| entry <= j <= end && #[trigger] ordinary_column_loop_head(v,j,entry)
            implies heads.contains(j) by {
            if j < end {
                assert(earlier.contains(j));
                let k = choose |k:int| 0 <= k < earlier.len() && earlier[k] == j;
                assert(heads[k] == j);
            } else {
                assert(heads.last() == j);
            }
        }
    }
}

// The audited child has a single terminal PC. Reuse the decoded arithmetic
// and string regions, including the two alternatives of the conditional.
spec fn ordinary_column_loop_no_terminal(code: Seq<Kind>, n: nat) -> bool
    decreases n,
{
    n == 0 || {
        let k = code[n-1];
        !matches!(k,Kind::Return | Kind::Finish) && ordinary_column_loop_no_terminal(code,(n-1) as nat)
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_column_loop_no_terminal_at(code: Seq<Kind>, n: nat, i: int)
    requires 0 <= i < n <= code.len(), ordinary_column_loop_no_terminal(code,n),
    ensures ({
        let k = code[i];
        !matches!(k,Kind::Return | Kind::Finish)
    }),
    decreases n,
{
    if i < n-1 {
        ordinary_column_loop_no_terminal_at(code,(n-1) as nat,i);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_column_loop_finish_pc(fs: Seq<Function>, bytes: Seq<u8>, parent: usize,
    id: usize, p: int)
    requires column_call_code(fs,parent,id,bytes), 0 <= p < fs[id as int].code@.len(),
        ({
            let k = fs[id as int].code@[p].kind;
            matches!(k,Kind::Return | Kind::Finish)
        }),
    ensures p == 125 && fs[id as int].code@[p].kind == Kind::Finish,
{
    reveal(column_call_code);
    reveal(column_math_code);
    reveal(column_strings);
    let code = fs[id as int].code@;
    let k = code[p].kind;
    if 2 <= p < 14 {
        let i = (p-2)/3;
        assert(column_arg(code,bytes,i));
        assert(p == 2+3*i || p == 3+3*i || p == 4+3*i);
    } else if 23 <= p <= 60 || 64 <= p <= 71 || 88 <= p <= 89 || 97 <= p <= 118 {
        let i = if p <= 60 {p-23} else if p <= 71 {p-26} else if p <= 89 {p-42} else {p-49};
        assert(0 <= i < 70 && column_pc(i) == p);
        assert(k == COLUMN_OPS@[i]);
        assert(ordinary_column_loop_no_terminal(COLUMN_OPS@,70)) by (compute_only);
        ordinary_column_loop_no_terminal_at(COLUMN_OPS@,70,i);
    } else if 62 <= p <= 63 || 73 <= p <= 82 || 84 <= p <= 87 || 92 <= p <= 96 {
        let i = if p <= 63 {p-62} else if p <= 82 {p-71} else if p <= 87 {p-72} else {p-76};
        assert(0 <= i < 21 && string_pc(i) == p);
        assert(k == COLUMN_STRINGS@[i]);
        assert(ordinary_column_loop_no_terminal(COLUMN_STRINGS@,21)) by (compute_only);
        ordinary_column_loop_no_terminal_at(COLUMN_STRINGS@,21,i);
    } else if 119 <= p < 124 {
        assert(counter_back(fs,id,16,119,3));
    } else {
        assert(p == 0 || p == 1 || 14 <= p <= 22 || p == 61 || p == 72 || p == 83
            || p == 90 || p == 91 || p == 124 || p == 125);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_column_loop_actor(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    call: int, j: int, id: usize)
    requires vm_prefix(fs,bytes,v), 0 <= call < j < v.len(),
        v[call].active.kind(fs) == Kind::Call(id),
        v[j].callers == v[call].callers.push(v[call].active),
    ensures v[j].active.id == id && id < fs.len(),
        v[j].active.vm.frame.pc < fs[id as int].code@.len(),
{
    vm_project(fs,bytes,v,j as nat);
    let r = vm_trace(fs,v,j as nat);
    r.nested_progress(fs,bytes,j as nat);
    assert(v[j].callers.last() == v[call].active);
}

#[verifier::spinoff_prover]
proof fn ordinary_column_loop_drop(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>, back: int)
    requires vm_prefix(fs,bytes,v), 0 < back && back+1 < v.len(),
        v[back-1].resume(fs,v[back]), v[back].active.kind(fs) == Kind::Op(22),
    ensures ({
        let a = v[back];
        let b = v[back+1];
        let r = a.dispatch_input(fs,b);
        &&& a.moved(fs,seq![],b,r)
        &&& crate::procedure::data_effect(a.active.kind(fs),PRIMITIVES@,a.active.vm.frame.base,
            a.active.vm.stack,a.active.vm.fuel,r.stack,r.fuel)
        &&& b.active.id == a.active.id && b.active.vm.frame.pc == a.active.vm.frame.pc+1
        &&& b.active.slots == a.active.slots && b.callers == a.callers && b.heaps == a.heaps
        &&& b.active.vm.stack == v[back-1].active.vm.stack.drop_last()
        &&& b.active.vm.fuel+2 == v[back-1].active.vm.fuel
    }),
{
    let e = v[back-1];
    let a = v[back];
    let b = v[back+1];
    let r = a.dispatch_input(fs,b);
    vm_project(fs,bytes,v,(back-1) as nat);
    let before = vm_trace(fs,v,(back-1) as nat);
    before.nested_progress(fs,bytes,(back-1) as nat);
    let p = e.callers.last();
    assert(p.kind(fs) == Kind::Call(e.active.id));
    assert(a.active.vm.stack == e.active.vm.stack && a.active.vm.fuel == e.active.vm.fuel);
    vm_project(fs,bytes,v,(back+1) as nat);
    let trace = vm_trace(fs,v,(back+1) as nat);
    assert(trace.edge(fs,bytes,back));
    a.launch_vm_data(fs,bytes,b);
    crate::audit_rules::drop_row();
    assert(a.moved(fs,seq![],b,r));
    assert(b.active.vm.stack =~= a.active.vm.stack.drop_last());
    assert(b.active.vm.fuel+2 == a.active.vm.fuel);
}

// The first return is determined by the saved caller depth. No return
// index or successful execution of a later selector invocation is assumed.
#[verifier::spinoff_prover]
proof fn ordinary_column_loop_init_frame(fs: Seq<Function>, bytes: Seq<u8>,
    init: ColumnInit, id: usize, i: nat)
    requires init.steps(fs,id,bytes), i <= 16,
    ensures init.at[i as int].callers == init.at[0].callers,
    decreases i,
{
    if i > 0 {
        ordinary_column_loop_init_frame(fs,bytes,init,id,(i-1) as nat);
        reveal(ColumnInit::steps);
        reveal(ColumnInit::edge);
        assert(init.edge(fs,id,bytes,i-1));
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_column_loop_return_window(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    call: int, limit: int, parent: usize, id: usize, init: ColumnInit) -> (back: int)
    requires vm_prefix(fs,bytes,v), column_call_code(fs,parent,id,bytes),
        0 <= call && call+17 <= limit && limit+1 < v.len(),
        v[call].active.id == parent && v[call].active.vm.frame.pc == 21,
        init.steps(fs,id,bytes) && init.at == v.subrange(call+1,call+18),
        v[call+17].active.id == id && v[call+17].active.vm.frame.pc == 16,
        v[limit].callers.len() <= v[call].callers.len(),
    ensures ({
        let entry = call+17;
        let a = v[call];
        let e = v[back-1];
        let r = v[back];
        let b = v[back+1];
        let c = v[call+1];
        &&& entry < back-1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& a.call(fs,c) && c.active.id == id
        &&& v[entry].callers == c.callers && e.callers == c.callers
        &&& e.active.id == id && e.active.vm.frame.pc == 125 && e.active.kind(fs) == Kind::Finish
        &&& e.resume(fs,r) && r.active.id == parent && r.active.vm.frame.pc == 22
        &&& r.active.slots == a.active.slots && r.callers == a.callers
        &&& r.moved(fs,seq![],b,r.dispatch_input(fs,b))
        &&& crate::procedure::data_effect(r.active.kind(fs),PRIMITIVES@,r.active.vm.frame.base,
            r.active.vm.stack,r.active.vm.fuel,b.active.vm.stack,b.active.vm.fuel)
        &&& b.active.id == parent && b.active.vm.frame.pc == 23
        &&& b.active.slots == a.active.slots && b.callers == a.callers && b.heaps == e.heaps
        &&& b.active.vm.stack == e.active.vm.stack.drop_last() && b.active.vm.fuel+2 == e.active.vm.fuel
        &&& forall |j:int| call+1 <= j < back ==> (#[trigger] v[j]).callers.len() >= c.callers.len()
    }),
{
    reveal(column_call_code);
    reveal(column_math_code);
    let a = v[call];
    let c = v[call+1];
    let entry = call+17;
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    let e = v[back-1];
    ordinary_column_loop_init_frame(fs,bytes,init,id,16);
    assert(v[entry].callers == c.callers);
    assert(entry < back) by {
        if back <= entry {
            let i = back-call-1;
            ordinary_column_loop_init_frame(fs,bytes,init,id,i as nat);
            assert(v[back] == init.at[i]);
        }
    }
    ordinary_column_loop_actor(fs,bytes,v,call,back-1,id);
    ordinary_column_loop_finish_pc(fs,bytes,parent,id,e.active.vm.frame.pc as int);
    assert(entry < back-1);
    ordinary_column_loop_drop(fs,bytes,v,back);
    back
}

// Recover the first return and all intervening loop head indices from
// the same trace used for ColumnInit. Retain the original parse table up
// to and including the caller's drop.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_column_loop_return(fs: Seq<Function>, bytes: Seq<u8>, drive: DrivePath,
    first: int, limit: int, parent: usize, id: usize, parsed: ParsedColumns,
    buffers: ColumnBuffers, init: ColumnInit)
    -> (out: (int, Seq<int>, RowTrace))
    requires vm_prefix(fs,bytes,drive.v), column_call_code(fs,parent,id,bytes),
        0 <= first && first+32 <= limit && limit+1 < drive.v.len(), ({
            let v = drive.v;
            let a = v[first];
            let t = parsed.rows();
            &&& parsed.transfer(fs,bytes,parent,a)
            &&& a.heaps.len() > 0 && a.heaps.last().valid()
            &&& buffers.steps(fs,parent) && buffers.start == a && buffers.next == v[first+12]
            &&& a.active.slots.len() == 36 && a.active.vm.stack.len() == a.active.vm.frame.base
            &&& init.steps(fs,id,bytes) && init.at == v.subrange(first+16,first+33)
            &&& init.at[16].active.id == id && init.at[16].active.vm.frame.pc == 16
            &&& v[first+15].active.id == parent && v[first+15].active.vm.frame.pc == 21
            &&& v[limit].callers.len() <= v[first+15].callers.len()
            &&& forall |j:int| first <= j <= limit ==> ({
                let p = #[trigger] v[j];
                outside_fields(p.active.kind(fs),p.active.vm.stack,p.active.vm.frame.base,t,t as nat+1)
            })
        }),
    ensures ({
        let (back,heads,trace) = out;
        let v = drive.v;
        let e = v[back-1];
        let b = v[back+1];
        let t = parsed.rows();
        &&& first+32 < back-1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,first+16).index_of_first(true) == Some(back-first-16)
        &&& e.active.id == id && e.active.vm.frame.pc == 125 && e.active.kind(fs) == Kind::Finish
        &&& e.resume(fs,v[back]) && v[back].active.vm.frame.pc == 22
        &&& v[back].moved(fs,seq![],b,v[back].dispatch_input(fs,b))
        &&& b.active.id == parent && b.active.vm.frame.pc == 23
        &&& b.callers == v[first+15].callers && b.active.slots == v[first+15].active.slots
        &&& b.active.slots == buffers.next.active.slots && b.active.slots[0].value == t
        &&& b.active.slots[5] == v[first].active.slots[5] && b.active.slots[6] == v[first].active.slots[6]
        &&& b.active.vm.stack == e.active.vm.stack.drop_last() && b.active.vm.fuel+2 == e.active.vm.fuel
        &&& heads == ordinary_column_loop_heads(v,first+32,back-1)
        &&& heads.len() > 0 && heads[0] == first+32
        &&& forall |k:int| 0 <= k < heads.len() ==> ({
            let j = #[trigger] heads[k];
            &&& first+32 <= j < back-1 && ordinary_column_loop_head(v,j,first+32)
            &&& k > 0 ==> heads[k-1] < j
        })
        &&& forall |j:int| first+32 <= j < back-1 && #[trigger] ordinary_column_loop_head(v,j,first+32)
            ==> heads.contains(j)
        &&& trace.points == v.subrange(first,back+2) && trace.kept_path(fs,bytes,t,t as nat+1)
        &&& b.heaps.len() > 0 && b.heaps.last().valid()
        &&& 0 < t < b.heaps.last().words().len() && b.heaps.last().words()[t as int]@ == parsed.cells()
    }),
{
    let v = drive.v;
    let entry = first+32;
    let t = parsed.rows();
    parsed.delivered(fs,bytes,parent,v[first]);
    reveal(column_call_code);
    buffers.advance(fs,parent);
    ordinary_selector_init_call(fs,bytes,v,first+12,parent,id);
    let back = ordinary_column_loop_return_window(fs,bytes,v,first+15,limit,parent,id,init);
    ordinary_column_loop_heads_order(v,entry,back-1);
    let heads = ordinary_column_loop_heads(v,entry,back-1);
    assert forall |k:int| 0 <= k < heads.len() implies ({
        let j = #[trigger] heads[k];
        &&& entry <= j < back-1 && ordinary_column_loop_head(v,j,entry)
        &&& k > 0 ==> heads[k-1] < j
    }) by {
        assert(heads[k] != back-1);
    }
    let trace = ordinary_selector_prefix_slice(fs,bytes,v,first,back+1,t);
    assert(v[back+1].heaps.last().words()[t as int] == v[first].heaps.last().words()[t as int]);
    (back,heads,trace)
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
