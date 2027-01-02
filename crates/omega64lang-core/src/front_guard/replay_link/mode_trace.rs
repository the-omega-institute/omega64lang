// A plain run read on the runtime heap. The heap of the replay never gives
// cells back, so its total grows over the whole compile. Before each step
// that total is restarted at the live size. What must fit is then the
// largest live size of the run, as in the runtime itself.
use crate::mode_heap::{ModeFault, ModeResult};
use crate::mode_transfer::{mirror_step, mode_step, quota, rebase, rebased, stream_refusal, HeapOp};

verus! {
/// The replay state with the runtime heap in place of the replay heap.
pub struct ModeMachine {
    pub id: usize,
    pub vm: ReplayState,
    pub slots: Seq<ReplayWord>,
    pub heap: ModeHeap,
    pub segment: ReplaySegment,
    pub files: ReplayFiles,
    pub callers: Seq<Waiting>,
}

/// The replay round, with the reason if the heap refused the instruction.
pub struct ModeAnswer { pub told: Answer, pub fault: Option<ModeFault> }

impl ModeMachine {
    pub open spec fn on(self, h: ReplayHeap) -> Machine {
        Machine { id: self.id, callers: self.callers, b: DataBoundary { vm: self.vm, slots: self.slots,
            heap: h, segment: self.segment, files: self.files } }
    }

    pub open spec fn of(m: Machine, h: ModeHeap) -> ModeMachine {
        ModeMachine { id: m.id, vm: m.b.vm, slots: m.b.slots, heap: h, segment: m.b.segment,
            files: m.b.files, callers: m.callers }
    }
}

/// buffer_completion with mode_effect in place of buffer_effect.
pub(super) open spec fn mode_completion(kind: Kind, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    r: ModeResult, told: Result<(), crate::procedure::DataFault<ModeFault>>) -> bool {
    let (stack, fuel) = (a.vm.stack, a.vm.fuel);
    let cost = crate::procedure::data_cost(kind, PRIMITIVES@).unwrap();
    let n = stack.len() - cost.0;
    &&& crate::mode_heap::mode_effect(kind, bytes, &a.heap, &b.heap, stack.subrange(n, stack.len() as int), r)
    &&& told == crate::procedure::output_status(kind, stack, fuel, cost, r)
    &&& b.vm.fuel + (cost.2 - cost.1) + (if told.is_ok() { cost.1 as int }
        else if told == Err::<(), _>(crate::procedure::DataFault::Output(Fault::Stack)) { 1int } else { 0int }) == fuel
    &&& b.vm.stack == if told.is_ok() && cost.1 == 1 { stack.take(n).push(r.unwrap().unwrap()) }
        else { stack.take(n) }
}

/// buffer_transition on the runtime heap. The rest of the state is kept.
pub(super) open spec fn mode_buffered(kind: Kind, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    told: Result<(), crate::procedure::DataFault<ModeFault>>) -> bool {
    let (stack, base, fuel) = (a.vm.stack, a.vm.frame.base, a.vm.fuel);
    let count = a.heap.size() as usize;
    &&& b.segment == a.segment && b.files == a.files && b.slots == a.slots && b.vm.fuel <= fuel
    &&& if crate::procedure::can_invoke(kind, PRIMITIVES@, count, base, stack, fuel) {
        exists |r: ModeResult| #[trigger] mode_completion(kind, bytes, a, b, r, told)
    } else {
        b.heap == a.heap && told.is_err()
            && crate::procedure::rejected(kind, PRIMITIVES@, count, base, stack, fuel, told, b.vm.stack, b.vm.fuel)
    }
}

pub(super) open spec fn finished(told: Result<(), crate::procedure::DataFault<ModeFault>>) -> Operation {
    Operation::Buffer(if told.is_ok() { Ok(()) } else { Err(crate::procedure::DataFault::Arity) })
}

/// One round of the host loop on the runtime heap. Only the buffer
/// instructions differ from host. All others see the contents at most, so
/// any replay heap with the same buffers describes them.
pub(super) open spec fn mode_host(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    out: ModeAnswer) -> bool {
    let code = fs[a.id as int].code@;
    let f = a.vm.frame;
    if a.id >= fs.len() || f.pc >= code.len() || f.base > a.vm.stack.len()
        || a.vm.stack.len() - f.base != code[f.pc as int].depth {
        out == (ModeAnswer { told: Answer::Stopped, fault: None })
    } else if crate::procedure::buffer_kind(code[f.pc as int].kind) {
        let kind = code[f.pc as int].kind;
        let h = rebased(&a.heap);
        &&& b.id == a.id && b.callers == a.callers
        &&& exists |told: Result<(), crate::procedure::DataFault<ModeFault>>, r: Option<DispatchStatus>| {
            &&& #[trigger] mode_buffered(kind, bytes, a, b, told)
            &&& #[trigger] a.on(h).b.control(kind, code.len() as usize, b.on(h).b, finished(told), r)
            &&& out == match r {
                Some(s) => ModeAnswer { told: answer(s, b.vm), fault: None },
                None => ModeAnswer { told: Answer::Stopped, fault: match told {
                    Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None } },
            }
        }
    } else {
        &&& b.heap == a.heap && out.fault is None
        &&& exists |h: ReplayHeap| h.valid() && h.words() == a.heap.words()
            && #[trigger] host(fs, bytes, a.on(h), b.on(h), out.told)
    }
}

/// Cells in all buffers.
pub open spec fn live(h: Seq<Seq<u64>>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { live(h, (n - 1) as nat) + h[n - 1].len() }
}

impl Plain {
    pub open spec fn live(self) -> nat { live(self.h, self.h.len()) }

    /// The same state under another running total.
    pub open spec fn counted(self, n: int) -> Plain { Plain { used: n, ..self } }

    pub open spec fn shifted(self, d: int) -> Plain { self.counted(self.used + d) }

    /// The first n states hold at most the cells that the runtime can hold.
    pub open spec fn fits(self, fs: Seq<Function>, bytes: Seq<u8>, n: nat) -> bool
        decreases n,
    {
        self.live() <= quota() && (n > 0 ==> match self.turn(fs, bytes) {
            Turn::Go(q) => q.fits(fs, bytes, (n - 1) as nat),
            _ => true,
        })
    }

    /// No instruction of the first n breaks the rules of a stream.
    pub(super) open spec fn safe(self, fs: Seq<Function>, bytes: Seq<u8>, n: nat) -> bool
        decreases n,
    {
        n > 0 ==> !spills(fs, self) && match self.turn(fs, bytes) {
            Turn::Go(q) => q.safe(fs, bytes, (n - 1) as nat),
            _ => true,
        }
    }
}

impl Turn {
    pub open spec fn shifted(self, d: int) -> Turn {
        match self {
            Turn::Go(q) => Turn::Go(q.shifted(d)),
            Turn::Fail(v, q) => Turn::Fail(v, q.shifted(d)),
            Turn::Stuck => Turn::Stuck,
        }
    }
}

/// No instruction reads the running total. Both signs of d are allowed.
pub(super) proof fn turn_shift(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, d: int)
    ensures p.shifted(d).turn(fs, bytes) == p.turn(fs, bytes).shifted(d),
{}

/// A whole run from a smaller or larger total ends in the same result, and
/// the totals differ by the same constant.
pub(super) proof fn run_shift(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, d: int, n: nat)
    ensures p.shifted(d).run(fs, bytes, n) == p.run(fs, bytes, n).shifted(d),
    decreases n,
{
    if n > 0 {
        turn_shift(fs, bytes, p, d);
        if let Turn::Go(q) = p.turn(fs, bytes) { run_shift(fs, bytes, q, d, (n - 1) as nat); }
    }
}

proof fn live_moved(a: Seq<Seq<u64>>, b: Seq<Seq<u64>>, i: int, n: nat)
    requires n <= a.len(), n <= b.len(), forall |j: int| 0 <= j < n && j != i ==> #[trigger] b[j] == a[j],
    ensures 0 <= i < n ==> live(b, n) + a[i].len() == live(a, n) + b[i].len(),
        !(0 <= i < n) ==> live(b, n) == live(a, n),
    decreases n,
{
    if n > 0 { live_moved(a, b, i, (n - 1) as nat); }
}

proof fn live_words(a: Seq<Seq<u64>>, w: Seq<alloc::vec::Vec<u64>>, n: nat)
    requires n <= a.len(), n <= w.len(), forall |j: int| 0 <= j < n ==> (#[trigger] w[j])@ == a[j],
    ensures live(a, n) == crate::buffer_rules::cell_sum(w, n),
    decreases n,
{
    if n > 0 { live_words(a, w, (n - 1) as nat); }
}

/// What a step adds to the total it also adds to the contents, unless it
/// adds nothing. Only a cut makes the contents smaller.
proof fn turn_live(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain)
    requires p.turn(fs, bytes) == Turn::Go(q),
    ensures p.used <= q.used, p.paid <= q.paid, p.h.len() <= q.h.len(),
        q.live() <= p.live() + (q.used - p.used),
        q.used > p.used ==> q.live() == p.live() + (q.used - p.used),
        !crate::procedure::buffer_kind(kind_at(fs, p)) ==> q.h == p.h && q.used == p.used,
{
    if q.h.len() > p.h.len() {
        live_moved(p.h, q.h, -1, p.h.len());
    } else if q.h != p.h {
        let a = match p.x {
            Words::Put(y, r) => match *r {
                Words::Put(x, r) => match kind_at(fs, p) {
                    Kind::Op(15) => match *r { Words::Put(x, _) => x, _ => 0 },
                    _ => x,
                },
                _ => 0,
            },
            _ => 0,
        };
        live_moved(p.h, q.h, a as int, p.h.len());
    }
}

/// The state on the runtime heap. The replay relation holds at the live
/// size, so an earlier segment leaves no trace in the total.
pub(super) open spec fn mode_poised(fs: Seq<Function>, total: int, a: ModeMachine, p: Plain) -> bool {
    &&& a.heap.valid() && a.heap.balanced() && a.heap.active() <= quota()
    &&& poised(fs, total, a.on(rebased(&a.heap)), p.counted(a.heap.active() as int))
}

pub(super) open spec fn stream(h: u64) -> bool { h == 4 || h == 5 }

/// The instruction at p gives a stream a value above 255, or appends a
/// stream to a word buffer. This is a fact about the contents alone.
/// Decimal digits always fit, so instruction 21 never does it.
pub(super) open spec fn spills(fs: Seq<Function>, p: Plain) -> bool {
    match (fs[p.id as int].code@[p.pc as int].kind, p.x) {
        (Kind::Op(15), Words::Put(v, r)) => match *r {
            Words::Put(_, r) => match *r { Words::Put(x, _) => stream(x) && v > 255, _ => false },
            _ => false,
        },
        (Kind::Op(16), Words::Put(v, r)) => match *r {
            Words::Put(x, _) => stream(x) && v > 255,
            _ => false,
        },
        (Kind::Op(17), Words::Put(y, r)) => match *r {
            Words::Put(x, _) => if stream(x) {
                !stream(y) && exists |i: int| 0 <= i < p.h[y as int].len() && #[trigger] p.h[y as int][i] > 255
            } else { stream(y) },
            _ => false,
        },
        _ => false,
    }
}

/// The two refusals of a stream. The runtime names them, the replay heap
/// does not know them.
pub(super) open spec fn stream_stop(fs: Seq<Function>, p: Plain, out: ModeAnswer) -> bool {
    spills(fs, p) && out.told == Answer::Stopped
        && (out.fault == Some(ModeFault::Byte) || out.fault == Some(ModeFault::Source))
}

pub(super) proof fn same_heap(fs: Seq<Function>, total: int, a: ModeMachine, h: ReplayHeap, k: ReplayHeap, p: Plain)
    requires poised(fs, total, a.on(h), p), k.valid(), k.words().len() == h.words().len(),
        forall |i: int| 0 <= i < h.words().len() ==> (#[trigger] k.words()[i])@ == h.words()[i]@,
    ensures poised(fs, total, a.on(k), p.counted(k.used() as int)),
{
    let q = p.counted(k.used() as int);
    assert forall |i: int| 0 <= i < q.h.len() implies (#[trigger] k.words()[i])@ == q.h[i] by {
        assert(h.words()[i]@ == p.h[i]);
    }
}

pub(super) proof fn poised_live(fs: Seq<Function>, total: int, a: ModeMachine, p: Plain)
    requires mode_poised(fs, total, a, p),
    ensures p.live() == a.heap.active(), a.heap.size() == p.h.len(), rebased(&a.heap).valid(),
        rebased(&a.heap).words() == a.heap.words(), rebased(&a.heap).used() == a.heap.active(),
        crate::mode_heap::covered(&rebased(&a.heap), &a.heap),
        forall |i: int| 0 <= i < p.h.len() ==> (#[trigger] a.heap.words()[i])@ == p.h[i],
{
    rebase(&a.heap);
    live_words(p.h, a.heap.words(), p.h.len());
}

/// Enter from the replay relation, for instance after launch.
pub(super) proof fn mode_enter(fs: Seq<Function>, total: int, m: Machine, p: Plain, h: ModeHeap)
    requires poised(fs, total, m, p), h.valid(), h.balanced(), p.live() <= quota(),
        crate::mode_heap::same_contents(&m.b.heap, &h),
    ensures mode_poised(fs, total, ModeMachine::of(m, h), p),
{
    let a = ModeMachine::of(m, h);
    assert forall |i: int| 0 <= i < p.h.len() implies (#[trigger] h.words()[i])@ == p.h[i] by {
        assert(m.b.heap.words()[i]@ == p.h[i]);
    }
    live_words(p.h, h.words(), p.h.len());
    rebase(&h);
    assert(a.on(m.b.heap) == m);
    same_heap(fs, total, a, m.b.heap, rebased(&h), p);
}

/// spills speaks about the plain state only. On a state that both heaps
/// share it is exactly the opposite of stream_safe.
proof fn spills_op(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, p: Plain, k: nat)
    requires mode_poised(fs, total, a, p), crate::procedure::buffer_kind(kind_at(fs, p)),
        k == crate::procedure::data_cost(kind_at(fs, p), PRIMITIVES@).unwrap().0,
        a.vm.frame.base + k <= a.vm.stack.len(),
        p.turn(fs, bytes) is Go,
    ensures ({
        let s = a.vm.stack;
        let op = HeapOp { kind: kind_at(fs, p), args: s.subrange(s.len() - k, s.len() as int) };
        spills(fs, p) <==> !crate::mode_transfer::stream_safe(op, &a.heap)
    }),
{
    let kind = kind_at(fs, p);
    let s = a.vm.stack;
    let args = s.subrange(s.len() - k, s.len() as int);
    poised_live(fs, total, a, p);
    buffer_arity(kind);
    reveal_with_fuel(stands, 4);
    if k >= 1 { assert(args[k - 1] == s[s.len() - 1]); }
    if k >= 2 { assert(args[k - 2] == s[s.len() - 2]); }
    if k >= 3 { assert(args[k - 3] == s[s.len() - 3]); }
    if kind == Kind::Op(17) {
        let y = args[1].value as int;
        assert(a.heap.words()[y]@ == p.h[y]);
        if a.heap.kind() != 3 && stream(y as u64) {
            assert forall |j: int| 0 <= j < p.h[y].len() implies #[trigger] a.heap.words()[y]@[j] <= 255 by {}
        }
    }
}

spec fn taken(fs: Seq<Function>, a: ModeMachine, p: Plain) -> HeapOp {
    let s = a.vm.stack;
    let kind = kind_at(fs, p);
    let k = crate::procedure::data_cost(kind, PRIMITIVES@).unwrap().0;
    HeapOp { kind, args: s.subrange(s.len() - k, s.len() as int) }
}

/// The operands are there and the plain step adds what the heap adds.
proof fn mode_taken(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, p: Plain, q: Plain)
    requires mode_poised(fs, total, a, p), crate::procedure::buffer_kind(kind_at(fs, p)),
        p.turn(fs, bytes) == Turn::Go(q), q.paid <= total,
    ensures taken(fs, a, p).ready(a.heap.size()),
        taken(fs, a, p).gain(bytes, a.heap.words()) == q.used - p.used,
        crate::procedure::can_invoke(kind_at(fs, p), PRIMITIVES@, a.heap.size() as usize, a.vm.frame.base,
            a.vm.stack, a.vm.fuel),
        ({
            let len = fs[p.id as int].code@.len();
            &&& a.id == p.id && p.id < fs.len() && a.vm.frame.pc == p.pc && p.pc < len && len <= usize::MAX
            &&& a.vm.frame.base <= a.vm.stack.len()
            &&& a.vm.stack.len() - a.vm.frame.base == fs[p.id as int].code@[p.pc as int].depth
        }),
{
    let kind = kind_at(fs, p);
    let s = a.vm.stack;
    let k = crate::procedure::data_cost(kind, PRIMITIVES@).unwrap().0;
    let op = taken(fs, a, p);
    poised_live(fs, total, a, p);
    crate::buffer_rules::byte_units();
    crate::audit_rules::buffer_rows();
    buffer_arity(kind);
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(a.vm));
    reveal_with_fuel(stands, 4);
    if k >= 1 { assert(op.args[k - 1] == s[s.len() - 1]); }
    if k >= 2 { assert(op.args[k - 2] == s[s.len() - 2]); }
    if k >= 3 { assert(op.args[k - 3] == s[s.len() - 3]); }
}

/// A result that both heaps share makes the two rounds the same.
proof fn mode_replayed(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, b: ModeMachine,
    p: Plain, h: ReplayHeap, next: ReplayHeap, v: crate::procedure::BufferResult,
    told: Result<(), crate::procedure::DataFault<ModeFault>>, r: Option<DispatchStatus>)
    requires mode_poised(fs, total, a, p), crate::procedure::buffer_kind(kind_at(fs, p)),
        b.id == a.id, b.callers == a.callers, b.segment == a.segment, b.files == a.files, b.slots == a.slots,
        b.vm.fuel <= a.vm.fuel, next.valid(), h.words() == a.heap.words(),
        crate::mode_transfer::replay_step(taken(fs, a, p), bytes, &h, &next, v),
        mode_completion(kind_at(fs, p), bytes, a, b, crate::mode_heap::wrap(v), told),
        crate::procedure::can_invoke(kind_at(fs, p), PRIMITIVES@, a.heap.size() as usize, a.vm.frame.base,
            a.vm.stack, a.vm.fuel),
        a.id == p.id, p.id < fs.len(), a.vm.frame.pc == p.pc, p.pc < fs[p.id as int].code@.len(),
        a.vm.frame.base <= a.vm.stack.len(),
        a.vm.stack.len() - a.vm.frame.base == fs[p.id as int].code@[p.pc as int].depth,
        a.on(h).b.control(kind_at(fs, p), fs[p.id as int].code@.len() as usize, b.on(h).b, finished(told), r),
    ensures host(fs, bytes, a.on(h), b.on(next), match r { Some(s) => answer(s, b.vm), None => Answer::Stopped }),
{
    let kind = kind_at(fs, p);
    let s = a.vm.stack;
    crate::audit_rules::buffer_rows();
    buffer_arity(kind);
    let cost = crate::procedure::data_cost(kind, PRIMITIVES@).unwrap();
    let done = crate::procedure::output_status(kind, s, a.vm.fuel, cost, v);
    assert(buffer_completion(kind, bytes, &h, &next, s, b.vm.stack, a.vm.fuel, b.vm.fuel, v, done));
    let e = Operation::Buffer(done);
    assert(a.on(h).b.applied(kind, REPLAY_MODE, bytes, b.on(next).b, e));
    assert(a.on(h).b.control(kind, fs[p.id as int].code@.len() as usize, b.on(next).b, e, r));
}

/// A buffer instruction of the runtime heap is also one of the replay heap
/// restarted at the live size, unless a stream refuses it.
proof fn mode_buffer(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, b: ModeMachine,
    p: Plain, q: Plain, out: ModeAnswer)
    requires mode_poised(fs, total, a, p), mode_host(fs, bytes, a, b, out),
        crate::procedure::buffer_kind(kind_at(fs, p)), p.turn(fs, bytes) == Turn::Go(q),
        q.paid <= total, q.h.len() <= 2_000_001, q.live() <= quota(),
    ensures b.heap.valid() && b.heap.balanced() && (stream_stop(fs, p, out) || {
        out == (ModeAnswer { told: Answer::Moved, fault: None }) && mode_poised(fs, total, b, q)
    }),
{
    let kind = kind_at(fs, p);
    let len = fs[p.id as int].code@.len() as usize;
    let h = rebased(&a.heap);
    mode_taken(fs, bytes, total, a, p, q);
    let (told, r) = choose |told: Result<(), crate::procedure::DataFault<ModeFault>>, r: Option<DispatchStatus>| {
        &&& #[trigger] mode_buffered(kind, bytes, a, b, told)
        &&& #[trigger] a.on(h).b.control(kind, len, b.on(h).b, finished(told), r)
        &&& out == match r {
            Some(s) => ModeAnswer { told: answer(s, b.vm), fault: None },
            None => ModeAnswer { told: Answer::Stopped, fault: match told {
                Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None } },
        }
    };
    let w = choose |w: ModeResult| #[trigger] mode_completion(kind, bytes, a, b, w, told);
    mode_landed(fs, bytes, total, a, b, p, q, w, told, r);
}

proof fn mode_landed(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, b: ModeMachine,
    p: Plain, q: Plain, w: ModeResult, told: Result<(), crate::procedure::DataFault<ModeFault>>,
    r: Option<DispatchStatus>)
    requires mode_poised(fs, total, a, p), crate::procedure::buffer_kind(kind_at(fs, p)),
        p.turn(fs, bytes) == Turn::Go(q), q.paid <= total, q.h.len() <= 2_000_001, q.live() <= quota(),
        b.id == a.id, b.callers == a.callers, mode_buffered(kind_at(fs, p), bytes, a, b, told),
        mode_completion(kind_at(fs, p), bytes, a, b, w, told),
        a.on(rebased(&a.heap)).b.control(kind_at(fs, p), fs[p.id as int].code@.len() as usize,
            b.on(rebased(&a.heap)).b, finished(told), r),
    ensures b.heap.valid() && b.heap.balanced() && (stream_stop(fs, p, match r {
        Some(s) => ModeAnswer { told: answer(s, b.vm), fault: None },
        None => ModeAnswer { told: Answer::Stopped, fault: match told {
            Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None } },
    }) || r is Some && answer(r.unwrap(), b.vm) == Answer::Moved && mode_poised(fs, total, b, q)),
{
    let kind = kind_at(fs, p);
    let h = rebased(&a.heap);
    let d = h.used() - p.used;
    let op = taken(fs, a, p);
    poised_live(fs, total, a, p);
    turn_live(fs, bytes, p, q);
    turn_shift(fs, bytes, p, d);
    mode_taken(fs, bytes, total, a, p, q);
    assert(mode_step(op, bytes, &a.heap, &b.heap, w));
    let (next, v) = mirror_step(op, bytes, &a.heap, &b.heap, &h, w);
    crate::mode_heap::mode_step_valid(kind, bytes, &a.heap, &b.heap, op.args, w);
    if stream_refusal(w) {
        crate::mode_transfer::stream_exact(op, bytes, &a.heap, &b.heap, w);
        spills_op(fs, bytes, total, a, p, op.args.len());
        buffer_arity(kind);
    } else {
        mode_replayed(fs, bytes, total, a, b, p, h, next, v, told, r);
        buffer_mirrored(fs, bytes, total, a.on(h), b.on(next), p.shifted(d), q.shifted(d),
            match r { Some(s) => answer(s, b.vm), None => Answer::Stopped });
        live_words(q.h, b.heap.words(), q.h.len());
        rebase(&b.heap);
        same_heap(fs, total, b, next, rebased(&b.heap), q.shifted(d));
    }
}

/// One step on the runtime heap agrees with the plain step. The only budget
/// is on the cells held after the step.
pub(super) proof fn mode_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine,
    b: ModeMachine, p: Plain, q: Plain, out: ModeAnswer)
    requires mode_poised(fs, total, a, p), mode_host(fs, bytes, a, b, out), p.turn(fs, bytes) == Turn::Go(q),
        q.paid <= total, q.h.len() <= 2_000_001, q.live() <= quota(),
    ensures b.heap.valid() && b.heap.balanced() && (stream_stop(fs, p, out) || {
        out == (ModeAnswer { told: Answer::Moved, fault: None }) && mode_poised(fs, total, b, q)
    }),
{
    if crate::procedure::buffer_kind(kind_at(fs, p)) {
        mode_buffer(fs, bytes, total, a, b, p, q, out);
    } else {
        let h = other(fs, bytes, total, a, b, p, out);
        turn_live(fs, bytes, p, q);
        turn_shift(fs, bytes, p, h.used() - p.used);
        let from = p.shifted(h.used() - p.used);
        let to = q.shifted(h.used() - p.used);
        sized(fs, total, a.on(h), from);
        mirrored(fs, bytes, total, a.on(h), b.on(h), from, to, out.told);
        rebase(&b.heap);
        same_heap(fs, total, b, h, rebased(&b.heap), to);
    }
}

proof fn other(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, b: ModeMachine, p: Plain,
    out: ModeAnswer) -> (h: ReplayHeap)
    requires mode_poised(fs, total, a, p), mode_host(fs, bytes, a, b, out),
        !crate::procedure::buffer_kind(kind_at(fs, p)),
    ensures host(fs, bytes, a.on(h), b.on(h), out.told), b.heap == a.heap, out.fault is None,
        poised(fs, total, a.on(h), p.shifted(h.used() - p.used)),
{
    poised_live(fs, total, a, p);
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(a.vm));
    let h = choose |h: ReplayHeap| h.valid() && h.words() == a.heap.words()
        && #[trigger] host(fs, bytes, a.on(h), b.on(h), out.told);
    same_heap(fs, total, a, rebased(&a.heap), h, p.counted(a.heap.active() as int));
    h
}

/// Every run from a follows the plain run for n steps with the same
/// contents after each, on a valid and balanced heap. It can stop early
/// only at a stream, which then also leaves a valid and balanced heap.
pub(super) open spec fn mode_surely(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine,
    p: Plain, n: nat) -> bool
    decreases n,
{
    &&& mode_poised(fs, total, a, p)
    &&& n > 0 ==> forall |b: ModeMachine, out: ModeAnswer| #[trigger] mode_host(fs, bytes, a, b, out) ==>
        b.heap.valid() && b.heap.balanced() && (stream_stop(fs, p, out) || match p.turn(fs, bytes) {
            Turn::Go(q) => out == (ModeAnswer { told: Answer::Moved, fault: None })
                && mode_surely(fs, bytes, total, b, q, (n - 1) as nat),
            Turn::Fail(v, q) => match out.told {
                Answer::Failed(w) => w.value == v && b.heap == a.heap && b.vm.fuel + q.paid == total,
                _ => false,
            },
            Turn::Stuck => false,
        })
}

proof fn totals(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat)
    ensures match p.run(fs, bytes, n) {
        Turn::Go(q) | Turn::Fail(_, q) => p.used <= q.used && p.paid <= q.paid && p.h.len() <= q.h.len(),
        Turn::Stuck => true,
    },
    decreases n,
{
    if n > 0 {
        if let Turn::Go(q) = p.turn(fs, bytes) {
            turn_live(fs, bytes, p, q);
            totals(fs, bytes, q, (n - 1) as nat);
        }
    }
}

/// The first instruction whose charge does not fit the remaining fuel.
#[verifier::spinoff_prover]
pub(super) proof fn first_unaffordable(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    n: nat, final_state: Plain, total: int) -> (out: (nat, Plain, Plain))
    requires p.run(fs, bytes, n) == Turn::Go(final_state), p.paid <= total < final_state.paid,
    ensures ({
        let (k, before, after) = out;
        &&& k < n
        &&& p.run(fs, bytes, k) == Turn::Go(before)
        &&& before.turn(fs, bytes) == Turn::Go(after)
        &&& before.paid <= total < after.paid
        &&& forall |i: nat| i <= k ==> {
            let step = #[trigger] p.run(fs, bytes, i);
            &&& step is Go && step->Go_0.paid <= total
        }
    }),
    decreases n,
{
    reveal_with_fuel(Plain::run, 2);
    assert(n > 0);
    let next = p.turn(fs, bytes)->Go_0;
    assert(p.turn(fs, bytes) == Turn::Go(next));
    if next.paid > total { return (0, p, next); }

    let rest = (n - 1) as nat;
    let (k, before, after) = first_unaffordable(fs, bytes, next, rest, final_state, total);
    assert forall |i: nat| i <= k + 1 implies {
        let step = #[trigger] p.run(fs, bytes, i);
        &&& step is Go && step->Go_0.paid <= total
    } by {
        if i > 0 {
            assert(p.run(fs, bytes, i) == next.run(fs, bytes, (i - 1) as nat));
        }
    }
    (k + 1, before, after)
}

pub(super) open spec fn scalar_fuel_edge(kind: Kind) -> bool {
    matches!(kind, Kind::Local(_) | Kind::Op(0..=11 | 22) | Kind::Call(_) | Kind::If(_) | Kind::Loop)
}

/// An unfunded scalar instruction stops at the same host instruction.
#[verifier::spinoff_prover]
pub(super) proof fn mode_unfunded_scalar(fs: Seq<Function>, bytes: Seq<u8>, total: int,
    a: ModeMachine, b: ModeMachine, p: Plain, q: Plain, out: ModeAnswer)
    requires mode_poised(fs, total, a, p), mode_host(fs, bytes, a, b, out),
        p.turn(fs, bytes) == Turn::Go(q), p.paid <= total < q.paid,
        scalar_fuel_edge(super::leaf_scalars::at(fs, p, 0)),
    ensures out == (ModeAnswer { told: Answer::Stopped, fault: None }),
{
    let kind = kind_at(fs, p);
    let h = other(fs, bytes, total, a, b, p, out);
    let m = a.on(h);
    let n = b.on(h);
    let p0 = p.shifted(h.used() - p.used);
    let vm = m.b.vm;
    let len = fs[p.id as int].code@.len() as usize;
    assert(vm.fuel + p.paid == total);

    match kind {
        Kind::Local(_) | Kind::Op(_) => {
            let (op, r) = data_entry(fs, bytes, total, m, n, p0, out.told);
            match kind {
                Kind::Op(i) if i <= 11 => {
                    crate::audit_rules::numeric_row(i);
                    assert(q.paid == p.paid + 4 && vm.fuel < 4);
                    let actual = match op { Operation::Numeric(r) => r, _ => (Ok(()), None) };
                    assert(op == Operation::Numeric(actual));
                    if actual.0.is_ok() {
                        let receipt = choose |receipt: Receipt| #[trigger] crate::procedure::numeric_completion(
                            i, &m.b.segment, &n.b.segment, vm.stack, n.b.vm.stack, vm.fuel, n.b.vm.fuel, receipt, actual);
                        assert(n.b.vm.fuel + 4 == vm.fuel);
                        assert(false);
                    }
                },
                Kind::Op(22) => {
                    crate::audit_rules::drop_row();
                    assert(q.paid == p.paid + 2 && vm.fuel < 2);
                    assert(op is Intrinsic && !op.completed());
                },
                Kind::Local(_) => {
                    assert(q.paid == p.paid + 1 && vm.fuel == 0);
                    assert(op is Intrinsic && !op.completed());
                },
                _ => { assert(false); },
            }
            assert(r.is_none() && failure(op) == Answer::Stopped);
        },
        Kind::Call(callee) => {
            assert(q.paid == p.paid + fs[callee as int].args);
            assert(vm.fuel < fs[callee as int].args);
            if out.told != Answer::Stopped {
                let e = choose |e: Option<Result<(), Fault>>|
                    #[trigger] entering(fs, p.id, callee, m.b, n.b, e) && e == Some(Ok::<(), Fault>(()));
                assert(callee < fs.len());
                assert(crate::procedure::valid_function(fs, PRIMITIVES@, callee as int));
                assert(fs[callee as int].slots <= 64);
                assert(crate::procedure::entered(fs, p.id, callee, vm, n.b.vm, n.b.slots));
                assert(n.b.vm.fuel + fs[callee as int].args == vm.fuel);
                assert(false);
            }
        },
        Kind::If(_) | Kind::Loop => {
            assert(q.paid == p.paid + 1 && vm.fuel == 0);
            if out.told != Answer::Stopped {
                let (mid, receipt) = choose |mid: DataBoundary, receipt: DispatchStatus|
                    #[trigger] controlled(kind, len, m.b, mid, receipt)
                    && out.told == answer(receipt, mid.vm);
                assert(crate::control::replay_control_outcome(vm.stack, vm.frame, len, 0,
                    crate::procedure::decoded(kind)) == ReplayProgress::Fuel);
                assert(out.told == Answer::Stopped);
            }
        },
        _ => { assert(false); },
    }
}

/// Streams 4 and 5 account for the difference between cell and byte totals.
proof fn mode_live_bytes(h: Seq<alloc::vec::Vec<u64>>, mode: u64, n: nat)
    requires mode != 3, n <= h.len(),
    ensures crate::mode_heap::held(mode, h, n)
        + (if n > 4 { 7 * h[4]@.len() as int } else { 0 })
        + (if n > 5 { 7 * h[5]@.len() as int } else { 0 })
        == 8 * crate::buffer_rules::cell_sum(h, n),
    decreases n,
{
    if n > 0 {
        mode_live_bytes(h, mode, (n - 1) as nat);
    }
}

/// Compute the space debited between two balanced runtime states whose
/// stream contents were preserved. Ordinary cells count eight bytes.
pub(super) proof fn mode_free_delta(a: &ModeHeap, b: &ModeHeap)
    requires a.valid(), b.valid(), a.balanced(), b.balanced(),
        a.words()[4]@ == b.words()[4]@, a.words()[5]@ == b.words()[5]@,
    ensures b.free() + 8 * (b.active() - a.active()) == a.free(),
{
    mode_live_bytes(a.words(), a.kind(), a.size());
    mode_live_bytes(b.words(), b.kind(), b.size());
}

/// Settle an ordinary cat at its last-cell boundary after the operand
/// and fuel checks. The host keeps the cells it has already appended.
#[verifier::spinoff_prover]
pub(super) proof fn mode_cat_capacity_edge(fs: Seq<Function>, bytes: Seq<u8>, total: int,
    a: ModeMachine, b: ModeMachine, p: Plain, q: Plain, out: ModeAnswer,
    dst: u64, src: u64, rest: Words)
    requires mode_poised(fs, total, a, p), mode_host(fs, bytes, a, b, out),
        super::leaf_scalars::at(fs, p, 0) == Kind::Op(17),
        p.turn(fs, bytes) == Turn::Go(q), q.paid <= total,
        p.pc + 1 < fs[p.id as int].code@.len(),
        p.x == Words::Put(src, Box::new(Words::Put(dst, Box::new(rest)))),
        5 < dst < p.h.len(), 5 < src < p.h.len(), src != dst,
        p.h[src as int].len() > 0,
        8 * (p.h[src as int].len() - 1) <= a.heap.free(),
    ensures ({
        let text = p.h[src as int];
        if a.heap.free() >= 8 * text.len() {
            &&& out == (ModeAnswer { told: Answer::Moved, fault: None })
            &&& a.heap.appended(&b.heap, dst as int, text, Ok::<(), ModeFault>(()))
            &&& b.heap.words()[dst as int]@ == p.h[dst as int] + text
            &&& b.heap.free() + 8 * text.len() == a.heap.free()
            &&& b.vm.frame.pc == a.vm.frame.pc + 1
        } else {
            &&& out == (ModeAnswer { told: Answer::Stopped, fault: Some(crate::mode_heap::MEMORY) })
            &&& a.heap.appended(&b.heap, dst as int, text, Err::<(), ModeFault>(crate::mode_heap::MEMORY))
            &&& b.heap.words()[dst as int]@ == p.h[dst as int] + text.drop_last()
            &&& b.heap.active() + 1 == a.heap.active() + text.len()
            &&& b.vm.frame == a.vm.frame
        }
    }),
        b.vm.fuel + 3 == a.vm.fuel,
        b.heap.valid() && b.heap.balanced(),
{
    let kind = Kind::Op(17);
    let len = fs[p.id as int].code@.len() as usize;
    let h = rebased(&a.heap);
    let error = crate::mode_heap::MEMORY;
    let cells = p.h[src as int];
    let s = a.vm.stack;
    crate::audit_rules::buffer_rows();
    crate::buffer_rules::byte_units();
    crate::mode_heap::memory_is_cells();
    mode_taken(fs, bytes, total, a, p, q);
    let (told, r) = choose |told: Result<(), crate::procedure::DataFault<ModeFault>>, r: Option<DispatchStatus>| {
        &&& #[trigger] mode_buffered(kind, bytes, a, b, told)
        &&& #[trigger] a.on(h).b.control(kind, len, b.on(h).b, finished(told), r)
        &&& out == match r {
            Some(v) => ModeAnswer { told: answer(v, b.vm), fault: None },
            None => ModeAnswer { told: Answer::Stopped, fault: match told {
                Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None } },
        }
    };
    let w = choose |w: ModeResult| #[trigger] mode_completion(kind, bytes, a, b, w, told);
    let args = s.subrange(s.len() - 2, s.len() as int);
    assert(crate::mode_heap::mode_effect(kind, bytes, &a.heap, &b.heap, args, w));
    reveal_with_fuel(stands, 3);
    assert(args[0].value == dst && args[1].value == src);
    poised_live(fs, total, a, p);
    assert(a.heap.words()[src as int]@ == cells);
    assert(a.heap.words()[dst as int]@ == p.h[dst as int]);
    assert(!crate::mode_heap::streamed(a.heap.kind(), src as int));
    assert(!crate::mode_heap::streamed(a.heap.kind(), dst as int));
    let result = choose |result: Result<(), ModeFault>|
        #[trigger] a.heap.appended(&b.heap, dst as int, cells, result) && w == crate::mode_heap::done(result);
    let k = choose |k: int| #[trigger] a.heap.stopped(dst as int, cells, k, result)
        && a.heap.paid(&b.heap, dst as int, k)
        && a.heap.edited(&b.heap, dst as int, p.h[dst as int] + cells.take(k));
    if a.heap.free() >= 8 * cells.len() {
        assert(k == cells.len() && result == Ok::<(), ModeFault>(()));
        assert(cells.take(k) =~= cells);
        assert(told == Ok::<(), _>(()));
        assert(r.is_some() && r.unwrap().0 == Ok(ReplayProgress::Moved));
    } else {
        assert(k == cells.len() - 1 && result == Err::<(), ModeFault>(error));
        assert(cells.take(k) =~= cells.drop_last());
        assert(told == Err::<(), _>(crate::procedure::DataFault::Host(error)));
    }
    assert(w != Err::<Option<ReplayWord>, ModeFault>(ModeFault::Buffer(
        crate::procedure::BufferFault::Heap(crate::buffer_rules::HeapFault::Handles))));
    crate::mode_heap::mode_step_valid(kind, bytes, &a.heap, &b.heap, args, w);
}

/// The transfer. Nothing is assumed about the outcome on the runtime heap.
pub(super) proof fn mode_carry(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, p: Plain, n: nat)
    requires mode_poised(fs, total, a, p), p.fits(fs, bytes, n), match p.run(fs, bytes, n) {
        Turn::Go(q) | Turn::Fail(_, q) => q.paid <= total && q.h.len() <= 2_000_001,
        Turn::Stuck => false,
    },
    ensures mode_surely(fs, bytes, total, a, p, n),
    decreases n,
{
    if n > 0 {
        assert forall |b: ModeMachine, out: ModeAnswer| #[trigger] mode_host(fs, bytes, a, b, out) implies
            b.heap.valid() && b.heap.balanced() && (stream_stop(fs, p, out) || match p.turn(fs, bytes) {
                Turn::Go(q) => out == (ModeAnswer { told: Answer::Moved, fault: None })
                    && mode_surely(fs, bytes, total, b, q, (n - 1) as nat),
                Turn::Fail(v, q) => match out.told {
                    Answer::Failed(w) => w.value == v && b.heap == a.heap && b.vm.fuel + q.paid == total,
                    _ => false,
                },
                Turn::Stuck => false,
            }) by {
            match p.turn(fs, bytes) {
                Turn::Go(q) => {
                    assert(q.fits(fs, bytes, (n - 1) as nat));
                    totals(fs, bytes, q, (n - 1) as nat);
                    mode_mirrored(fs, bytes, total, a, b, p, q, out);
                    if !stream_stop(fs, p, out) { mode_carry(fs, bytes, total, b, q, (n - 1) as nat); }
                },
                Turn::Fail(v, q) => {
                    let h = other(fs, bytes, total, a, b, p, out);
                    let d = h.used() - p.used;
                    turn_shift(fs, bytes, p, d);
                    sized(fs, total, a.on(h), p.shifted(d));
                    fail_mirrored(fs, bytes, total, a.on(h), b.on(h), p.shifted(d), q.shifted(d), v, out.told);
                },
                Turn::Stuck => {},
            }
        }
    }
}

/// A segment fits if its additions fit on top of the live size at its
/// start. Cells that it cuts are not counted, so this asks for more.
pub(super) proof fn segment_fits(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat)
    requires match p.run(fs, bytes, n) {
        Turn::Go(q) | Turn::Fail(_, q) => p.live() + (q.used - p.used) <= quota(),
        Turn::Stuck => false,
    },
    ensures p.fits(fs, bytes, n),
    decreases n,
{
    totals(fs, bytes, p, n);
    if n > 0 {
        if let Turn::Go(q) = p.turn(fs, bytes) {
            turn_live(fs, bytes, p, q);
            segment_fits(fs, bytes, q, (n - 1) as nat);
        }
    }
}

/// A call that preserves the heap and its charge reaches the last funded
/// state on the actual mode heap without needing an extra buffer allowance.
#[verifier::spinoff_prover]
pub(super) proof fn mode_funded_call(fs: Seq<Function>, bytes: Seq<u8>, total: int,
    m: ModeMachine, p: Plain, n: nat, q: Plain) -> (out: Option<(nat, Plain, Plain)>)
    requires mode_poised(fs, total, m, p), p.run(fs, bytes, n) == Turn::Go(q),
        q.h == p.h && q.used == p.used,
    ensures match out {
        None => q.paid <= total && mode_surely(fs, bytes, total, m, p, n),
        Some((k, before, after)) => {
            &&& total < q.paid && k < n
            &&& p.run(fs, bytes, k) == Turn::Go(before) && before.turn(fs, bytes) == Turn::Go(after)
            &&& before.paid <= total < after.paid
            &&& mode_surely(fs, bytes, total, m, p, k)
            &&& forall |i: nat| i <= k ==> {
                let step = #[trigger] p.run(fs, bytes, i);
                &&& step is Go && step->Go_0.paid <= total
            }
        },
    },
{
    poised_live(fs, total, m, p);
    let h = rebased(&m.heap);
    sized(fs, total, m.on(h), p.counted(m.heap.active() as int));
    if q.paid <= total {
        segment_fits(fs, bytes, p, n);
        mode_carry(fs, bytes, total, m, p, n);
        return None;
    }

    let (k, before, after) = first_unaffordable(fs, bytes, p, n, q, total);
    p.chain(fs, bytes, k, before, (n - k) as nat);
    totals(fs, bytes, p, k);
    totals(fs, bytes, before, (n - k) as nat);
    assert(before.used == p.used && before.h.len() == p.h.len());
    segment_fits(fs, bytes, p, k);
    mode_carry(fs, bytes, total, m, p, k);
    Some((k, before, after))
}

/// carried on the runtime heap. Theorems that lift a phase with carried and
/// ask for p.used + bound <= 32,000,000 lift the same way with this one and
/// ask for live size + bound instead.
pub(super) proof fn mode_carried(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, p: Plain,
    o: Turn) -> (n: nat)
    requires mode_poised(fs, total, a, p), p.leads(fs, bytes, o), match o {
        Turn::Go(q) | Turn::Fail(_, q) => q.paid <= total && q.h.len() <= 2_000_001
            && p.live() + (q.used - p.used) <= quota(),
        Turn::Stuck => false,
    },
    ensures mode_surely(fs, bytes, total, a, p, n), p.run(fs, bytes, n) == o,
{
    let n = choose |n: nat| #[trigger] p.run(fs, bytes, n) == o;
    segment_fits(fs, bytes, p, n);
    mode_carry(fs, bytes, total, a, p, n);
    n
}

/// Segments in a row fit if each one does. Their additions are not summed.
pub(super) proof fn fits_chain(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, k: nat)
    requires p.fits(fs, bytes, n), p.run(fs, bytes, n) == Turn::Go(q), q.fits(fs, bytes, k),
    ensures p.fits(fs, bytes, n + k),
    decreases n,
{
    if n > 0 {
        if let Turn::Go(r) = p.turn(fs, bytes) { fits_chain(fs, bytes, r, (n - 1) as nat, q, k); }
    }
}

/// If the run also keeps the rules of the streams, the runtime heap refuses
/// nothing. A real run cannot leave the plain run at any step.
pub(super) proof fn mode_exact(fs: Seq<Function>, bytes: Seq<u8>, total: int, p: Plain, n: nat, q: Plain,
    v: Seq<ModeMachine>, out: Seq<ModeAnswer>, k: nat)
    requires mode_surely(fs, bytes, total, v[0], p, n), p.safe(fs, bytes, n),
        p.run(fs, bytes, n) == Turn::Go(q), k <= n, v.len() == k + 1, out.len() == k,
        forall |i: int| 0 <= i < k ==> #[trigger] mode_host(fs, bytes, v[i], v[i + 1], out[i]),
    ensures forall |i: int| 0 <= i < k ==> #[trigger] out[i] == (ModeAnswer { told: Answer::Moved, fault: None }),
        p.run(fs, bytes, k) is Go, mode_poised(fs, total, v[k as int], p.run(fs, bytes, k)->Go_0),
        v[k as int].heap.valid() && v[k as int].heap.balanced(),
        v[k as int].heap.active() == p.run(fs, bytes, k)->Go_0.live(), ({
            let h = p.run(fs, bytes, k)->Go_0.h;
            v[k as int].heap.size() == h.len()
                && forall |i: int| 0 <= i < h.len() ==> (#[trigger] v[k as int].heap.words()[i])@ == h[i]
        }),
    decreases k,
{
    if k == 0 { poised_live(fs, total, v[0], p); } else {
        assert(mode_host(fs, bytes, v[0], v[0int + 1], out[0]));
        if let Turn::Go(r) = p.turn(fs, bytes) {
            let w = v.skip(1);
            let o = out.skip(1);
            assert forall |i: int| 0 <= i < k - 1 implies #[trigger] mode_host(fs, bytes, w[i], w[i + 1], o[i]) by {
                assert(mode_host(fs, bytes, v[i + 1], v[i + 1 + 1], out[i + 1]));
            }
            mode_exact(fs, bytes, total, r, (n - 1) as nat, q, w, o, (k - 1) as nat);
            assert forall |i: int| 0 <= i < k implies
                #[trigger] out[i] == (ModeAnswer { told: Answer::Moved, fault: None }) by {
                if i > 0 { assert(o[i - 1] == out[i]); }
            }
        }
    }
}

pub(super) proof fn safe_chain(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, k: nat)
    requires p.safe(fs, bytes, n), p.run(fs, bytes, n) == Turn::Go(q), q.safe(fs, bytes, k),
    ensures p.safe(fs, bytes, n + k),
    decreases n,
{
    if n > 0 {
        if let Turn::Go(r) = p.turn(fs, bytes) { safe_chain(fs, bytes, r, (n - 1) as nat, q, k); }
    }
}

proof fn safe_prefix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, k: nat)
    requires k <= n, p.safe(fs, bytes, n),
    ensures p.safe(fs, bytes, k),
    decreases k,
{
    if k > 0 {
        if let Turn::Go(q) = p.turn(fs, bytes) {
            safe_prefix(fs, bytes, q, (n - 1) as nat, (k - 1) as nat);
        }
    }
}

/// Compare the observed funded prefix of a longer plain run. The planned
/// remainder may have a resource refusal outside this prefix.
pub(super) proof fn mode_exact_paid_prefix(fs: Seq<Function>, bytes: Seq<u8>, total: int,
    p: Plain, n: nat, k: nat, q: Plain, v: Seq<ModeMachine>, out: Seq<ModeAnswer>)
    requires k <= n, p.safe(fs, bytes, n), p.run(fs, bytes, k) == Turn::Go(q),
        mode_poised(fs, total, v[0], p), p.live() + (q.used - p.used) <= quota(),
        q.paid <= total && q.h.len() <= 2_000_001, v.len() == k + 1, out.len() == k,
        forall |i: int| 0 <= i < k ==> #[trigger] mode_host(fs, bytes, v[i], v[i + 1], out[i]),
    ensures forall |i: int| 0 <= i < k ==> #[trigger] out[i] == (ModeAnswer { told: Answer::Moved, fault: None }),
        mode_poised(fs, total, v[k as int], q),
        v[k as int].heap.active() == q.live(),
        forall |i: int| 0 <= i < q.h.len() ==> (#[trigger] v[k as int].heap.words()[i])@ == q.h[i],
{
    safe_prefix(fs, bytes, p, n, k);
    segment_fits(fs, bytes, p, k);
    mode_carry(fs, bytes, total, v[0], p, k);
    mode_exact(fs, bytes, total, p, k, q, v, out, k);
}

/// The closing end of a block (issue 302) on the runtime heap. The segment
/// theorem end_body is used as it stands. It takes one cell away and adds
/// three. The replay total grows by three, the live size by two.
pub(super) proof fn end_on_mode(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, p: Plain)
    -> (q: Plain)
    requires super::names_progress::body_scan_code(fs), super::names_progress::end_code(fs, bytes),
        super::neg_code(fs, 0), super::names_progress::nt_helpers(fs),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[1] == 41, p.l[18] == 0, p.l[19] == 3, 41 < p.h.len() < u64::MAX,
        held(p.h, p.l[27]), p.l[27] != 41, 0 < p.h[p.l[27] as int].len() <= 64,
        mode_poised(fs, total, a, p), p.live() + 3 <= quota(),
        p.paid + 154 <= total, p.h.len() + 1 <= 2_000_001,
    ensures p.run(fs, bytes, 93) == Turn::Go(q), mode_surely(fs, bytes, total, a, p, 93),
        p.safe(fs, bytes, 93),
        q.used == p.used + 3, q.live() == p.live() + 2, ({
            let n = p.l[27] as int;
            let h = p.h.update(n, p.h[n].take(p.h[n].len() - 1));
            q.h == h.push(seq![125u64]).update(41, p.h[41].push(125).push(10))
        }),
{
    let q = super::names_progress::end_body(fs, bytes, p);
    let n = p.l[27] as int;
    let h = p.h.update(n, p.h[n].take(p.h[n].len() - 1));
    let k = h.push(seq![125u64]);
    live_moved(p.h, h, n, p.h.len());
    live_moved(h, k, -1, p.h.len());
    live_moved(k, q.h, 41, k.len());
    segment_fits(fs, bytes, p, 93);
    super::names_progress::end_body_safe(fs, bytes, p);
    mode_carry(fs, bytes, total, a, p, 93);
    q
}

/// names_always_return on the runtime heap. Its budget p.used + 330 becomes
/// live size + 330. The plain theorem below it is the same.
pub(super) proof fn names_on_mode(fs: Seq<Function>, bytes: Seq<u8>, total: int, a: ModeMachine, id: usize,
    p: Plain) -> (r: (nat, Plain))
    requires super::names_progress::names_code(fs, bytes, id), mode_poised(fs, total, a, p),
        super::helper_progress::calls(fs, p, id),
        0 < p.h.len(), p.paid + 169 <= total, p.h.len() + 34 <= 2_000_001, p.live() + 330 <= quota(),
    ensures mode_surely(fs, bytes, total, a, p, r.0), p.run(fs, bytes, r.0) == Turn::Go(r.1),
        super::names_progress::names_built(p, r.1),
{
    let q = super::names_progress::names_call(fs, bytes, id, p);
    (mode_carried(fs, bytes, total, a, p, Turn::Go(q)), q)
}
}

verus! {
proof fn round_told(fs: Seq<Function>, bytes: Seq<u8>, a: ModeMachine, b: ModeMachine,
    told: Result<(), crate::procedure::DataFault<ModeFault>>, r: Option<DispatchStatus>)
    requires a.id < fs.len(), a.vm.frame.pc < fs[a.id as int].code@.len(), a.vm.frame.base <= a.vm.stack.len(),
        a.vm.stack.len() - a.vm.frame.base == fs[a.id as int].code@[a.vm.frame.pc as int].depth,
        b.id == a.id, b.callers == a.callers, ({
            let kind = fs[a.id as int].code@[a.vm.frame.pc as int].kind;
            let h = rebased(&a.heap);
            &&& crate::procedure::buffer_kind(kind) && mode_buffered(kind, bytes, a, b, told)
            &&& a.on(h).b.control(kind, fs[a.id as int].code@.len() as usize, b.on(h).b, finished(told), r)
        }),
    ensures mode_host(fs, bytes, a, b, match r {
        Some(s) => ModeAnswer { told: answer(s, b.vm), fault: None },
        None => ModeAnswer { told: Answer::Stopped, fault: match told {
            Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None } },
    }),
{}

/// Such a round exists. This checked body calls ModeHeap::apply and shows
/// that mode_host leaves out none of its results once the operands are
/// there. It is proof data and never ships.
fn mode_round(fs: &[Function], bytes: &[u8], heap: &mut ModeHeap, stack: &mut Vec<ReplayWord>,
    frame: &mut ReplayFrame, fuel: &mut usize, id: usize, Ghost(a): Ghost<ModeMachine>)
    -> (out: (Ghost<ModeMachine>, Ghost<ModeAnswer>))
    requires a.heap == *old(heap), a.id == id, a.id < fs@.len(),
        a.vm == (ReplayState { frame: *old(frame), stack: old(stack)@, fuel: *old(fuel) }),
        old(heap).valid(), a.vm.frame.pc < fs@[id as int].code@.len(),
        a.vm.frame.base <= a.vm.stack.len(),
        a.vm.stack.len() - a.vm.frame.base == fs@[id as int].code@[a.vm.frame.pc as int].depth,
        crate::procedure::buffer_kind(fs@[id as int].code@[a.vm.frame.pc as int].kind),
        crate::procedure::can_invoke(fs@[id as int].code@[a.vm.frame.pc as int].kind, PRIMITIVES@,
            a.heap.size() as usize, a.vm.frame.base, a.vm.stack, a.vm.fuel),
    ensures mode_host(fs@, bytes@, a, out.0@, out.1@), out.0@.heap == *final(heap), final(heap).valid(),
        out.0@.vm == (ReplayState { frame: *final(frame), stack: final(stack)@, fuel: *final(fuel) }),
{
    let kind = fs[id].code[frame.pc].kind;
    let len = fs[id].code.len();
    let ghost s = stack@;
    let ghost initial = *fuel;
    proof {
        crate::buffer_rules::byte_units();
        crate::audit_rules::buffer_rows();
        buffer_arity(kind);
    }
    let take = if let Kind::Op(i) = kind { PRIMITIVES[i].1 } else { 0 };
    let top = stack.len() - take;
    let mut args: Vec<ReplayWord> = Vec::new();
    let mut i = 0;
    while i < take
        invariant take <= 4, top + take == s.len() <= usize::MAX, stack@ == s, i <= take, args@.len() == i,
            forall |j: int| 0 <= j < i ==> #[trigger] args@[j] == s[top + j],
        decreases take - i,
    {
        args.push(stack[top + i]);
        i += 1;
    }
    stack.truncate(top);
    if let Kind::Op(_) = kind { *fuel = *fuel - (take + 1); }
    proof {
        assert(args@ =~= s.subrange(top as int, s.len() as int));
        assert(stack@ =~= s.take(top as int));
    }
    let r = heap.apply(kind, bytes, args.as_slice());
    let ghost cost = crate::procedure::data_cost(kind, PRIMITIVES@).unwrap();
    let ghost told = crate::procedure::output_status(kind, s, initial, cost, r);
    let moved = match r {
        Err(_) => false,
        Ok(w) => {
            let (spent, status) = crate::control::commit_output(stack, frame.base, w, *fuel);
            *fuel = *fuel - spent;
            status.is_ok()
        },
    };
    assert(moved == told.is_ok());
    let ghost at = rebased(&a.heap);
    if moved {
        let step = crate::control::replay_control_step(stack, frame, len, fuel,
            crate::control::ReplayControl::Move(crate::control::PcMove::Next));
        let ghost b = ModeMachine { heap: *heap, vm: ReplayState { frame: *frame, stack: stack@, fuel: *fuel }, ..a };
        let ghost c: DispatchStatus = (Ok(step), None);
        proof {
            assert(mode_completion(kind, bytes@, a, b, r, told));
            assert(mode_buffered(kind, bytes@, a, b, told));
            assert(a.on(at).b.control(kind, len, b.on(at).b, finished(told), Some(c)));
            round_told(fs@, bytes@, a, b, told, Some(c));
        }
        (Ghost(b), Ghost(ModeAnswer { told: answer(c, b.vm), fault: None }))
    } else {
        let ghost b = ModeMachine { heap: *heap, vm: ReplayState { frame: *frame, stack: stack@, fuel: *fuel }, ..a };
        proof {
            assert(mode_completion(kind, bytes@, a, b, r, told));
            assert(mode_buffered(kind, bytes@, a, b, told));
            assert(a.on(at).b.control(kind, len, b.on(at).b, finished(told), None));
            round_told(fs@, bytes@, a, b, told, None);
        }
        (Ghost(b), Ghost(ModeAnswer { told: Answer::Stopped, fault: match told {
            Err(crate::procedure::DataFault::Host(e)) => Some(e), _ => None } }))
    }
}
}

verus! {
/// The transfer starts where the launch of issue 282 ends. The two mode
/// reads and their tests touch no buffer, so the heap from load_inputs is
/// still the heap of this state. Nothing is asked beyond the premises of
/// business_branch: the balance in loaded already bounds the live cells.
pub(super) proof fn mode_launched(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: ReplayStart, mode: u64, r: ReplayHeap, h: ModeHeap, v: Seq<Machine>, out: Seq<Answer>,
    main: usize, names: usize, render: usize) -> (q: Plain)
    requires root.initial(fs, s, 500_000_000), main_render_code(fs, bytes, main, names, render),
        mode <= 1, loaded(mode, s, table, &r, &h), mode_block(fs, bytes, mode, v, out, 0),
        v[0] == prepared(root, r),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, mode, v, out, 4),
    ensures v.len() > 8, mode_poised(fs, 500_000_000, ModeMachine::of(v[8], h), q),
        q.id == main, q.pc == 18, q.paid == 19, q.depth == 1, q.rest is Bottom, q.x == Words::Empty,
        q.h.len() == 6, q.h[1] == cells(s), q.h[2] == cells(startup_table(mode, table)),
        q.live() == s.len() + startup_table(mode, table).len(), q.live() <= quota(),
{
    let q = business_branch(fs, bytes, s, table, root, mode, r, h, v, out, main, names, render);
    let m = v[8];
    assert(q.h[0].len() == 0) by { assert(q.h[0] == r.words()[0]@); }
    assert(q.h[1] == r.words()[1]@ && q.h[2] == r.words()[2]@);
    assert(q.h[3] == r.words()[3]@ && q.h[4] == r.words()[4]@ && q.h[5] == r.words()[5]@);
    reveal_with_fuel(live, 7);
    assert forall |i: int| 0 <= i < h.size() implies (#[trigger] h.words()[i])@ == m.b.heap.words()[i]@ by {
        assert(h.words()[i]@ == r.words()[i]@ && q.h[i] == r.words()[i]@);
    }
    mode_enter(fs, 500_000_000, m, q, h);
    q
}
}

verus! {
/// One replay round that leaves the buffers alone, with the mode that the
/// host gives to instruction 27. The mode reads of the launch need it.
pub(super) proof fn round_moves(fs: Seq<Function>, bytes: Seq<u8>, mode: u64, total: int, m: Machine,
    n: Machine, p: Plain, q: Plain, out: Answer)
    requires poised(fs, total, m, p), q.paid <= total, q.h == p.h, q.used == p.used,
        if fs[p.id as int].code@[p.pc as int].kind == Kind::Op(27) {
            &&& mode_read(fs, bytes, mode, m, n, out) && p.x == Words::Empty && p.depth == 1
            &&& q == Plain { pc: (p.pc + 1) as usize, x: Words::Put(mode, Box::new(p.x)), paid: p.paid + 2, ..p }
        } else { host(fs, bytes, m, n, out) && p.turn(fs, bytes) == Turn::Go(q) },
    ensures out == Answer::Moved, poised(fs, total, n, q),
{
    if kind_at(fs, p) == Kind::Op(27) { read_value(fs, bytes, mode, total, m, n, p, out); } else {
        sized(fs, total, m, p);
        mirrored(fs, bytes, total, m, n, p, q, out);
    }
}
}
