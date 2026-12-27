//! The first eight rounds of a compile on the heap of the runtime. The main
//! function reads the mode twice and tests it for 3 and for 2. In modes 0
//! and 1 both tests fail and it goes on at instruction 18. These rounds use
//! no buffer. mode_entry covers them together with the state they lead to.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::replay_link::*;
use crate::mode_heap::ModeHeap;
use crate::mode_transfer::{quota, rebase, rebased};
use crate::procedure::{Operation, ReplayStart, REPLAY_MODE};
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
