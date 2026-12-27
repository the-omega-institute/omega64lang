//! The production driver takes the steps of host. Each edge of the path that
//! drive_replay records is one of them, and each fault it reports is one of
//! their stops. So surely speaks about the production loop itself.
use super::*;
use super::plain::*;
use super::replay_link::*;
use crate::procedure::{DataFault, ReplayStart};
use crate::scalar_closure::{expansion::sourced, ReplaySegment, Seal};

verus! {
/// The machine at one recorded position.
pub(super) open spec fn spot(q: RowPoint, s: ReplaySegment) -> Machine {
    Machine {
        id: q.active.id,
        b: DataBoundary { vm: q.active.vm, slots: q.active.slots, heap: q.heaps.last(), segment: s, files: q.files },
        callers: Seq::new(q.callers.len(), |i: int| Waiting {
            id: q.callers[i].id, vm: q.callers[i].vm, slots: q.callers[i].slots }),
    }
}

/// The driver ran along this path and then gave this answer.
pub(super) open spec fn drove(path: DrivePath, fs: Seq<Function>, bytes: Seq<u8>, end: &ReplayStart,
    out: Result<Option<Seal>, DriveFault>) -> bool {
    let q = path.v.last();
    let state = Stopped { stack: end.stack@, fuel: end.fuel, heap: end.heap, segment: end.segment,
        files: end.files.view() };
    &&& path.start.initial(fs, bytes, path.budget) && path.start.starts(fs, path.v, path.seg)
    &&& record_run(fs, bytes, path.v, path.seg)
    &&& match out {
        Ok(_) | Err(DriveFault::Finish(_)) => q.callers.len() == 0
            && matches!(q.active.kind(fs), Kind::Return | Kind::Finish),
        Err(e) => path.failed(fs, bytes, state, e),
    }
}

/// Every result of drive_replay comes with such a path.
pub(super) proof fn driven(start: &ReplayStart, end: &ReplayStart, fs: Seq<Function>, bytes: Seq<u8>,
    budget: usize, out: Result<Option<Seal>, DriveFault>) -> (path: DrivePath)
    requires match out {
        Ok(s) => drive_success(start, end, fs, bytes, budget, s),
        Err(e) => drive_failed(start, end, fs, bytes, budget, e),
    },
    ensures drove(path, fs, bytes, end, out), path.start == *start, path.budget == budget,
{
    let state = Stopped { stack: end.stack@, fuel: end.fuel, heap: end.heap, segment: end.segment,
        files: end.files.view() };
    match out {
        Ok(s) => choose |p: DrivePath| #[trigger] drive_delivered(p, end, fs, bytes, s)
            && p.start == *start && p.budget == budget,
        Err(DriveFault::Finish(f)) => choose |p: DrivePath| {
            &&& p.start == *start && p.budget == budget && start.starts(fs, p.v, p.seg)
            &&& #[trigger] record_run(fs, bytes, p.v, p.seg)
            &&& p.v.last().callers.len() == 0
            &&& matches!(p.v.last().active.kind(fs), Kind::Return | Kind::Finish)
        },
        Err(e) => choose |p: DrivePath| #[trigger] p.failed(fs, bytes, state, e)
            && p.start == *start && p.budget == budget,
    }
}

/// Every recorded position stands at an instruction of a checked program.
proof fn placed_at(path: DrivePath, fs: Seq<Function>, bytes: Seq<u8>, k: int)
    requires path.start.initial(fs, bytes, path.budget), path.start.starts(fs, path.v, path.seg),
        record_run(fs, bytes, path.v, path.seg), 0 <= k < path.v.len(),
    ensures ({
        let a = path.v[k].active;
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& a.vm.frame.base <= a.vm.stack.len()
        &&& arrived(fs, PRIMITIVES@, a.id as int, point(a.vm))
        &&& path.v[k].heaps.len() > 0 && path.v[k].heaps.last().valid()
        &&& path.seg[k].shaped()
        &&& a.linked(fs, path.v[k].callers, path.v[0].active)
    }),
    decreases k,
{
    record_prefix(fs, bytes, path.v, path.seg);
    let t = vm_trace(fs, path.v, (path.v.len() - 1) as nat);
    t.nested_progress(fs, bytes, k as nat);
    assert(t.points[k] == path.v[k]);
    if k > 0 {
        placed_at(path, fs, bytes, k - 1);
        assert(path.v[k - 1].vm_step(fs, bytes, path.v[k - 1 + 1]));
        assert(path.seg[k].shaped());
    }
}

/// What the driver says after a step: only a frame that is too tall stops.
spec fn onward(q: RowPoint) -> Answer {
    if 0 <= q.active.vm.stack.len() - q.active.vm.frame.base <= VALUE_LIMIT { Answer::Moved }
    else { Answer::Stopped }
}

spec fn at_code(fs: Seq<Function>, p: RowPoint) -> bool {
    let a = p.active;
    &&& valid_program(fs, PRIMITIVES@) && a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
    &&& fs[a.id as int].code@.len() <= usize::MAX
    &&& a.vm.frame.base <= a.vm.stack.len() && arrived(fs, PRIMITIVES@, a.id as int, point(a.vm))
    &&& p.heaps.len() > 0 && p.heaps.last().valid()
}

proof fn data_edge(fs: Seq<Function>, bytes: Seq<u8>, p: RowPoint, q: RowPoint, s: ReplaySegment,
    t: ReplaySegment)
    requires at_code(fs, p), q.heaps.len() > 0, q.heaps.last().valid(), t.shaped(),
        p.record_step(fs, bytes, q, &s, &t),
        matches!(p.active.kind(fs), Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)),
    ensures host(fs, bytes, spot(p, s), spot(q, t), onward(q)),
{
    let k = p.active.kind(fs);
    let m = spot(p, s);
    let n = spot(q, t);
    let a = p.active.vm;
    let r = p.dispatch_input(fs, q);
    let len = fs[p.active.id as int].code@.len() as usize;
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, p.active.id as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, p.active.id as int, a.frame.pc as int));
    let op = match k {
        Kind::Op(i) if i <= 11 => Operation::Numeric(choose |o: crate::procedure::NumericStatus|
            #[trigger] crate::procedure::numeric_instruction(i, &s, &t, a.frame.base, a.stack, r.stack, a.fuel,
                r.fuel, o) && o.0.is_ok()),
        Kind::Op(25 | 26) => Operation::Raw(choose |o: crate::procedure::RawStatus|
            #[trigger] crate::procedure::raw_instruction(k, &s, &t, a.frame.base, a.stack, r.stack, a.fuel,
                r.fuel, o) && o.0.is_ok()),
        Kind::Op(24) => Operation::Save(Ok(())),
        Kind::Local(_) | Kind::Op(22 | 27) => Operation::Intrinsic(Ok(())),
        _ => Operation::Buffer(Ok(())),
    };
    assert(n.callers =~= m.callers);
    assert(op.completed());
    assert(m.b.applied(k, crate::procedure::REPLAY_MODE, bytes, n.b, op));
    assert(m.b.control(k, len, n.b, op, Some(done)));
}

proof fn call_edge(fs: Seq<Function>, bytes: Seq<u8>, p: RowPoint, q: RowPoint, s: ReplaySegment,
    t: ReplaySegment)
    requires at_code(fs, p), t.shaped(), p.record_step(fs, bytes, q, &s, &t), p.active.kind(fs) is Call,
    ensures host(fs, bytes, spot(p, s), spot(q, t), onward(q)), onward(q) == Answer::Moved,
{
    let m = spot(p, s);
    let n = spot(q, t);
    assert(n.callers =~= m.callers.push(Waiting { id: m.id, vm: m.b.vm, slots: m.b.slots }));
    assert(entering(fs, m.id, q.active.id, m.b, n.b, Some(Ok(()))));
}

proof fn control_edge(fs: Seq<Function>, bytes: Seq<u8>, p: RowPoint, q: RowPoint, start: RowFrame, s: ReplaySegment,
    t: ReplaySegment)
    requires at_code(fs, p), t.shaped(), p.record_step(fs, bytes, q, &s, &t),
        !matches!(p.active.kind(fs), Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) | Kind::Call(_)),
        p.active.linked(fs, p.callers, start),
    ensures host(fs, bytes, spot(p, s), spot(q, t), onward(q)),
{
    let k = p.active.kind(fs);
    let m = spot(p, s);
    let n = spot(q, t);
    let len = fs[p.active.id as int].code@.len() as usize;
    let done: DispatchStatus = (Ok(ReplayProgress::Moved), None);
    match k {
        Kind::Return | Kind::Finish => {
            let c = p.callers.last();
            let w = m.callers.last();
            assert(w == Waiting { id: c.id, vm: c.vm, slots: c.slots });
            assert(n.callers =~= m.callers.drop_last());
            let at = DataBoundary { vm: ReplayState { frame: c.vm.frame, ..m.b.vm }, slots: c.slots, ..m.b };
            assert(c.linked(fs, p.callers.drop_last(), start));
            assert(c.kind(fs) == Kind::Call(p.active.id));
            assert(controlled(fs[c.id as int].code@[c.vm.frame.pc as int].kind,
                fs[c.id as int].code@.len() as usize, at, n.b, done));
            assert(controlled(k, len, m.b, m.b, (Ok(ReplayProgress::Returned), None)));
        },
        Kind::If(_) => {
            let o = choose |o: DispatchStatus| #[trigger] p.active.recorded_control(fs, q.active.vm, &s, &t, o)
                && o.0 == Ok::<_, crate::scalar_closure::SealFault>(ReplayProgress::Moved);
            assert(n.callers =~= m.callers);
            assert(controlled(k, len, m.b, n.b, o));
        },
        _ => {
            assert(n.callers =~= m.callers);
            assert(controlled(k, len, m.b, n.b, done));
        },
    }
}

/// One edge of the production path is one step of host.
pub(super) proof fn edge_hosted(path: DrivePath, fs: Seq<Function>, bytes: Seq<u8>, k: int)
    requires path.start.initial(fs, bytes, path.budget), path.start.starts(fs, path.v, path.seg),
        record_run(fs, bytes, path.v, path.seg), 0 <= k < path.v.len() - 1,
    ensures host(fs, bytes, spot(path.v[k], path.seg[k]), spot(path.v[k + 1], path.seg[k + 1]), Answer::Moved),
{
    placed_at(path, fs, bytes, k);
    placed_at(path, fs, bytes, k + 1);
    let p = path.v[k];
    let q = path.v[k + 1];
    assert(p.record_step(fs, bytes, q, &path.seg[k], &path.seg[k + 1]));
    crate::procedure::arrived_height(fs, PRIMITIVES@, q.active.id as int, point(q.active.vm));
    assert(onward(q) == Answer::Moved);
    match p.active.kind(fs) {
        Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) =>
            data_edge(fs, bytes, p, q, path.seg[k], path.seg[k + 1]),
        Kind::Call(_) => call_edge(fs, bytes, p, q, path.seg[k], path.seg[k + 1]),
        _ => control_edge(fs, bytes, p, q, path.v[0].active, path.seg[k], path.seg[k + 1]),
    }
}

/// What the driver's own answer means for the host relation.
pub(super) open spec fn ending(out: Result<Option<Seal>, DriveFault>) -> Answer {
    match out {
        Ok(_) | Err(DriveFault::Finish(_)) => Answer::Returned,
        Err(DriveFault::Data(_, _, op)) => failure(op),
        _ => Answer::Stopped,
    }
}

/// The last position has no edge. The answer is a stop of host there.
pub(super) proof fn end_hosted(path: DrivePath, fs: Seq<Function>, bytes: Seq<u8>, end: &ReplayStart,
    out: Result<Option<Seal>, DriveFault>) -> (n: Machine)
    requires drove(path, fs, bytes, end, out),
    ensures host(fs, bytes, spot(path.v.last(), path.seg.last()), n, ending(out)),
        out matches Err(DriveFault::Data(..)) ==> n.b.vm.fuel == end.fuel && n.b.heap == end.heap,
{
    let k = path.v.len() - 1;
    placed_at(path, fs, bytes, k);
    let p = path.v[k];
    let m = spot(p, path.seg[k]);
    let kind = p.active.kind(fs);
    let len = fs[m.id as int].code@.len() as usize;
    let b = DataBoundary { vm: ReplayState { frame: m.b.vm.frame, stack: end.stack@, fuel: end.fuel },
        heap: end.heap, segment: end.segment, files: end.files.view(), slots: m.b.slots };
    let n = Machine { b, ..m };
    match out {
        Ok(_) | Err(DriveFault::Finish(_)) => {
            assert(controlled(kind, len, m.b, m.b, (Ok(ReplayProgress::Returned), None)));
            m
        },
        Err(DriveFault::Enter(_, _, Some(e))) => {
            if let Kind::Call(callee) = kind { assert(entering(fs, m.id, callee, m.b, n.b, Some(Err(e)))); }
            n
        },
        Err(DriveFault::Data(_, _, op)) => {
            assert(m.b.applied(kind, crate::procedure::REPLAY_MODE, bytes, n.b, op));
            assert(m.b.control(kind, len, n.b, op, None));
            n
        },
        Err(DriveFault::Control(_, _, _, _, r)) => {
            assert(controlled(kind, len, m.b, n.b, (r, None)));
            n
        },
        _ => n,
    }
}

/// The production driver does what surely promises from any position on its
/// path: it comes to q, or it reports the host fault with the given text.
pub(super) open spec fn meets(path: DrivePath, fs: Seq<Function>, total: int, i: int, end: &ReplayStart,
    out: Result<Option<Seal>, DriveFault>, o: Turn) -> bool {
    match o {
        Turn::Go(q) => exists |j: int| i <= j < path.v.len()
            && agrees(fs, total, #[trigger] spot(path.v[j], path.seg[j]), q),
        Turn::Fail(v, q) => match out {
            Err(DriveFault::Data(_, _, Operation::Fail(DataFault::Host(w)))) => w.value == v
                && end.fuel + q.paid == total && end.heap.valid() && end.heap.words().len() == q.h.len()
                && forall |i: int| 0 <= i < q.h.len() ==> (#[trigger] end.heap.words()[i])@ == q.h[i],
            _ => false,
        },
        Turn::Stuck => false,
    }
}

pub(super) proof fn drive_meets(path: DrivePath, fs: Seq<Function>, bytes: Seq<u8>, total: int, i: int,
    end: &ReplayStart, out: Result<Option<Seal>, DriveFault>, n: nat, o: Turn)
    requires drove(path, fs, bytes, end, out), 0 <= i < path.v.len(),
        surely(fs, bytes, total, spot(path.v[i], path.seg[i]), n, o),
    ensures meets(path, fs, total, i, end, out, o),
    decreases n,
{
    if n > 0 {
        let m = spot(path.v[i], path.seg[i]);
        if i + 1 < path.v.len() {
            edge_hosted(path, fs, bytes, i);
            let k = spot(path.v[i + 1], path.seg[i + 1]);
            assert(host(fs, bytes, m, k, Answer::Moved));
            drive_meets(path, fs, bytes, total, i + 1, end, out, (n - 1) as nat, o);
        } else {
            let k = end_hosted(path, fs, bytes, end, out);
            assert(host(fs, bytes, m, k, ending(out)));
        }
    }
}

/// A plain run from any position on the path decides what the driver does
/// next. This is how every parse theorem reaches the production loop.
pub(super) proof fn drive_carried(path: DrivePath, fs: Seq<Function>, bytes: Seq<u8>, total: int, i: int,
    end: &ReplayStart, out: Result<Option<Seal>, DriveFault>, p: Plain, o: Turn)
    requires drove(path, fs, bytes, end, out), 0 <= i < path.v.len(),
        poised(fs, total, spot(path.v[i], path.seg[i]), p), p.leads(fs, bytes, o),
        match o { Turn::Go(q) => within(total, q), Turn::Fail(_, q) => within(total, q), Turn::Stuck => false },
    ensures meets(path, fs, total, i, end, out, o),
{
    let n = carried(fs, bytes, total, spot(path.v[i], path.seg[i]), p, o);
    drive_meets(path, fs, bytes, total, i, end, out, n, o);
}

/// The plain state in which every replay starts.
pub(super) open spec fn launched_plain(fs: Seq<Function>, root: ReplayStart, bytes: Seq<u8>) -> Plain {
    Plain { id: root.id, pc: 0, x: Words::Empty, l: Seq::new(fs[root.id as int].slots as nat, |i: int| 0u64),
        rest: Frames::Bottom, depth: 1, h: Seq::new(4, |i: int| root.heap.words()[i]@), used: bytes.len() as int,
        paid: 3 }
}

/// The recorded path keeps only the slots that main declares. This is launched
/// for such a state, so the premise on the run state is not empty here either.
/// carried keeps it at every later position that the plain run reaches.
pub(super) proof fn launched_on_path(fs: Seq<Function>, bytes: Seq<u8>, budget: usize, root: ReplayStart)
    -> (r: (Machine, Plain))
    requires root.initial(fs, bytes, budget),
    ensures poised(fs, budget as int, r.0, r.1), ({
        let (m, p) = r;
        &&& m.id == root.id && m.callers.len() == 0 && m.b.slots == root.slots@.take(fs[root.id as int].slots as int)
        &&& m.b.vm == (ReplayState { frame: root.frame, stack: root.stack@, fuel: root.fuel })
        &&& m.b.heap == root.heap && m.b.segment == root.segment && m.b.files == root.files.view()
        &&& p.id + 1 == fs.len() && p.pc == 0 && p.x == Words::Empty && p.rest is Bottom
        &&& p.depth == 1 && p.paid == 3 && p.used == bytes.len()
        &&& p == launched_plain(fs, root, bytes)
        &&& p.h.len() == 4 && p.h[1] == cells(bytes) && p.h[2].len() == 0 && p.h[3].len() == 0
    }),
{
    let vm = ReplayState { frame: root.frame, stack: root.stack@, fuel: root.fuel };
    let m = Machine { id: root.id, callers: Seq::empty(), b: DataBoundary { vm, slots: root.slots@.take(fs[root.id as int].slots as int),
        heap: root.heap, segment: root.segment, files: root.files.view() } };
    let p = launched_plain(fs, root, bytes);
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, root.id as int));
    crate::procedure::destination_arrived(fs, PRIMITIVES@, root.id as int, point(vm));
    assert(p.h[1] =~= cells(bytes));
    assert forall |i: int| 0 <= i < m.b.slots.len() implies sourced(&root.segment, #[trigger] m.b.slots[i]) by {
        assert(root.slots@[i] == (ReplayWord { value: 0, origin: None }));
    }
    (m, p)
}

/// The production entry itself. Its caller supplies only the plain run from
/// the start state. The answer and the path come from drive_replay.
fn drive_checked<O: ReplayObserver>(fs: &[Function], bytes: &[u8], budget: usize, root: &mut ReplayStart,
    observe: &mut O, Ghost(o): Ghost<Turn>) -> (r: (Result<Option<Seal>, DriveFault>, Ghost<DrivePath>))
    requires old(root).initial(fs@, bytes@, budget),
        launched_plain(fs@, *old(root), bytes@).leads(fs@, bytes@, o),
        match o { Turn::Go(q) => within(budget as int, q), Turn::Fail(_, q) => within(budget as int, q),
            Turn::Stuck => false },
    ensures drove(r.1@, fs@, bytes@, final(root), r.0), r.1@.start == *old(root),
        meets(r.1@, fs@, budget as int, 0, final(root), r.0, o),
{
    let ghost start = *root;
    let out = drive_replay(fs, bytes, budget, root, observe);
    let ghost path = driven(&start, root, fs@, bytes@, budget, out);
    proof {
        let (m, p) = launched_on_path(fs@, bytes@, budget, start);
        let k = spot(path.v[0], path.seg[0]);
        assert(k.callers =~= m.callers);
        assert(k.b.vm == m.b.vm && k.b.heap == m.b.heap && k.b.segment == m.b.segment);
        assert(k.b.files == m.b.files && k.b.slots == m.b.slots);
        assert(k == m);
        drive_carried(path, fs@, bytes@, budget as int, 0, root, out, p, o);
    }
    (out, Ghost(path))
}
}
