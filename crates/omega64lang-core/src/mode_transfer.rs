//! Read a segment proved on ReplayHeap again under runtime accounting.
//!
//! ReplayHeap never refunds, so its total grows over a whole compile. A
//! segment only needs its own total. Restart the count at the live size,
//! run the segment, then restart again from the balanced ModeHeap.

#[cfg(verus_keep_ghost)]
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use crate::buffer_rules::{buffer_bound, byte_units, cell_sum, recount, recounted, HeapFault, ReplayHeap,
    HANDLE_LIMIT, MEMORY_BYTES, WORD_BYTES};
#[cfg(verus_keep_ghost)]
use crate::control::ReplayWord;
#[cfg(verus_keep_ghost)]
use crate::mode_heap::{cost, covered, covered_step, digits, done, held, mode_effect,
    memory_is_cells, mode_step_valid, refused, same_contents, streamed, wrap, ModeFault, ModeHeap, ModeResult};
#[cfg(verus_keep_ghost)]
use crate::procedure::{appended, buffer_arity, buffer_effect, buffer_kind, data_cost,
    issued as named, BufferFault, BufferResult, Kind, PRIMITIVES};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
/// 256,000,000 bytes in words.
pub open spec fn quota() -> int { 32_000_000 }

/// One buffer instruction with the operands taken from the stack.
pub struct HeapOp {
    pub kind: Kind,
    pub args: Seq<ReplayWord>,
}

impl HeapOp {
    /// Argument collection has checked the right handle of cat and same.
    pub open spec fn ready(self, handles: nat) -> bool {
        &&& buffer_kind(self.kind) && self.args.len() == data_cost(self.kind, PRIMITIVES@).unwrap().0
        &&& matches!(self.kind, Kind::Op(17 | 20)) ==> 0 < self.args[1].value < handles
    }

    /// Cells that this instruction adds when it completes.
    pub open spec fn gain(self, bytes: Seq<u8>, words: Seq<Vec<u64>>) -> nat {
        match self.kind {
            Kind::Text { start, end } => if start <= end <= bytes.len() { (end - start) as nat } else { 0 },
            Kind::Op(16) => 1,
            Kind::Op(17) => words[self.args[1].value as int]@.len(),
            Kind::Op(19) => {
                let x = self.args[0].value as int;
                if 0 < x < words.len() && self.args[1].value + self.args[2].value <= words[x]@.len() {
                    self.args[2].value as nat
                } else { 0 }
            },
            Kind::Op(21) => digits(self.args[1].value).len(),
            _ => 0,
        }
    }
}

/// The two refusals ReplayHeap does not have. Both name a stream.
pub open spec fn stream_refusal(r: ModeResult) -> bool {
    r == Err::<Option<ReplayWord>, ModeFault>(ModeFault::Byte)
        || r == Err::<Option<ReplayWord>, ModeFault>(ModeFault::Source)
}

pub open spec fn out_of_cells(r: BufferResult) -> bool {
    r == Err::<Option<ReplayWord>, BufferFault>(BufferFault::Heap(HeapFault::Cells))
}

pub open spec fn replay_step(op: HeapOp, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
    r: BufferResult) -> bool {
    next.valid() && op.ready(h.words().len()) && buffer_effect(op.kind, bytes, h, next, op.args, r)
}

pub open spec fn mode_step(op: HeapOp, bytes: Seq<u8>, h: &ModeHeap, next: &ModeHeap,
    r: ModeResult) -> bool {
    op.ready(h.size()) && mode_effect(op.kind, bytes, h, next, op.args, r)
}

/// Count again from the live size.
pub open spec fn rebased(m: &ModeHeap) -> ReplayHeap {
    recounted(m.store(), m.active(), m.active(), m.active())
}

proof fn held_words(mode: u64, h: Seq<Vec<u64>>, n: nat)
    ensures held(mode, h, n) <= 8 * cell_sum(h, n),
    decreases n,
{
    if n > 0 { held_words(mode, h, (n - 1) as nat); }
}

/// Any legal contents have a valid ReplayHeap whose total, peak and live
/// size agree. Without this, the total of the whole past counts.
pub proof fn rebase_cells(cells: Vec<Vec<u64>>)
    requires 1 <= cells@.len() <= HANDLE_LIMIT + 1, cells@[0]@.len() == 0,
        cell_sum(cells@, cells@.len()) <= quota(),
    ensures ({
        let n = cell_sum(cells@, cells@.len()) as usize;
        let h = recounted(cells, n, n, n);
        h.valid() && h.words() == cells@ && h.used() == n && h.active() == n && h.high() == n
    }),
{
    byte_units();
    let n = cell_sum(cells@, cells@.len()) as usize;
    recount(cells, n, n, n);
}

pub proof fn rebase(m: &ModeHeap)
    requires m.valid(), m.active() <= quota(),
    ensures rebased(m).valid(), rebased(m).words() == m.words(),
        rebased(m).used() == m.active(), rebased(m).active() == m.active(),
        rebased(m).high() == m.active(),
        same_contents(&rebased(m), m), m.balanced() ==> covered(&rebased(m), m),
{
    byte_units();
    m.stored();
    recount(m.store(), m.active(), m.active(), m.active());
    held_words(m.kind(), m.words(), m.size());
}
}

#[cfg(verus_keep_ghost)]
verus! {
// Cells after one more instruction, under the running total of `from`.
spec fn follow(from: &ReplayHeap, cells: Vec<Vec<u64>>, live: usize, used: int) -> ReplayHeap {
    recounted(cells, live, used as usize, if live > from.high() { live } else { from.high() })
}

/// What the runtime does, ReplayHeap does as well while the cells last.
/// Nothing is assumed about the runtime's own result.
pub proof fn mirror_step(op: HeapOp, bytes: Seq<u8>, m: &ModeHeap, m2: &ModeHeap,
    r: &ReplayHeap, q: ModeResult) -> (out: (ReplayHeap, BufferResult))
    requires m.valid(), r.valid(), r.words() == m.words(), covered(r, m), mode_step(op, bytes, m, m2, q),
        r.used() + op.gain(bytes, m.words()) <= quota(),
    ensures m.kind() != 3 && stream_refusal(q) || {
        &&& q == wrap(out.1) && replay_step(op, bytes, r, &out.0, out.1)
        &&& out.0.words() == m2.words() && covered(&out.0, m2)
        &&& out.0.used() <= r.used() + op.gain(bytes, m.words()) && !out_of_cells(out.1)
    },
{
    byte_units();
    buffer_arity(op.kind);
    mode_step_valid(op.kind, bytes, m, m2, op.args, q);
    let a: BufferResult = match q {
        Ok(v) => Ok(v),
        Err(ModeFault::Buffer(e)) => Err(e),
        Err(_) => Err(BufferFault::Text),
    };
    if stream_refusal(q) { (*r, a) } else {
        let gained = if op.kind == Kind::Op(18) { 0 } else if q.is_ok() { m2.active() - m.active() }
            else { op.gain(bytes, m.words()) as int };
        let used = r.used() + gained;
        let r2 = if *m2 == *m { *r } else { follow(r, m2.store(), m2.active(), used) };
        m2.stored();
        recount(m2.store(), m2.active(), used as usize,
            if m2.active() > r.high() { m2.active() } else { r.high() });
        match op.kind {
            Kind::Text { start, end } if start <= end <= bytes.len() => {
                let s = bytes.subrange(start as int, end as int);
                let z: Result<usize, HeapFault> = if q.is_ok() { Ok(m.size() as usize) } else { Err(HeapFault::Handles) };
                assert(named(z) == a && r.allocate_effect(&r2, s, z));
            },
            Kind::Op(12) => {
                let z: Result<usize, HeapFault> = if q.is_ok() { Ok(m.size() as usize) } else { Err(HeapFault::Handles) };
                assert(named(z) == a && r.allocate_effect(&r2, Seq::empty(), z));
            },
            Kind::Op(_) if m.handle(op.args[0].value as int) => {
                let x = op.args[0].value;
                let y = op.args[1].value;
                let old = m.words()[x as int]@;
                if op.kind == Kind::Op(16) {
                    let one = seq![y];
                    assert(one.take(1) == one && old + one == old.push(y));
                } else if op.kind == Kind::Op(17) {
                    let more = m.words()[y as int]@;
                    assert(more.take(more.len() as int) == more);
                } else if op.kind == Kind::Op(19) {
                    let part = old.subrange(y as int, y + op.args[2].value);
                    assert(part.take(part.len() as int) == part);
                    let z: Result<usize, HeapFault> = match a {
                        Err(BufferFault::Heap(e)) => Err(e),
                        _ => Ok(m.size() as usize),
                    };
                    assert(named(z) == a && r.slice_effect(&r2, x as usize, y, op.args[2].value, z));
                } else if op.kind == Kind::Op(21) {
                    let more = digits(y);
                    assert(more.take(more.len() as int) == more);
                }
            },
            _ => {},
        }
        (r2, a)
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// A balanced runtime heap has debited no more than eight bytes per live
/// cell. Any ReplayHeap with these contents has debited at least that.
pub proof fn balanced_covers(r: &ReplayHeap, m: &ModeHeap)
    requires r.valid(), m.valid(), m.balanced(), same_contents(r, m),
    ensures covered(r, m),
{
    byte_units();
    held_words(m.kind(), m.words(), m.size());
    same_cells_sum(r.words(), m.words(), m.size());
}

proof fn same_cells_sum(a: Seq<Vec<u64>>, b: Seq<Vec<u64>>, n: nat)
    requires n <= a.len(), n <= b.len(), forall |i: int| 0 <= i < n ==> (#[trigger] b[i])@ == a[i]@,
    ensures cell_sum(a, n) == cell_sum(b, n),
    decreases n,
{
    if n > 0 { same_cells_sum(a, b, (n - 1) as nat); assert(b[n - 1]@ == a[n - 1]@); }
}

/// One proved step, read under runtime accounting. The caller supplies a
/// successful ReplayHeap step from any valid heap with the same contents,
/// for instance rebased(m), and what the runtime did.
pub proof fn transfer_step(op: HeapOp, bytes: Seq<u8>, r: &ReplayHeap, r2: &ReplayHeap,
    m: &ModeHeap, m2: &ModeHeap, a: BufferResult, q: ModeResult)
    requires r.valid(), m.valid(), m.balanced(), same_contents(r, m), a.is_ok(),
        replay_step(op, bytes, r, r2, a), mode_step(op, bytes, m, m2, q),
    ensures m2.valid(), m2.balanced(), m2.kind() == m.kind(),
        stream_refusal(q) || q == wrap(a) && same_contents(r2, m2) && covered(r2, m2),
{
    balanced_covers(r, m);
    covered_step(op.kind, bytes, r, r2, m, m2, op.args, a, q);
    mode_step_valid(op.kind, bytes, m, m2, op.args, q);
}

/// The runtime executes ops in order and stops after its first failure.
pub open spec fn mode_run(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>,
    qs: Seq<ModeResult>) -> bool {
    &&& ms.len() == qs.len() + 1 && qs.len() <= ops.len()
    &&& forall |i: int| 0 <= i < qs.len() ==> #[trigger] mode_step(ops[i], bytes, &ms[i], &ms[i + 1], qs[i])
    &&& forall |i: int| 0 <= i < qs.len() - 1 ==> (#[trigger] qs[i]).is_ok()
    &&& qs.len() < ops.len() ==> qs.len() > 0 && qs.last().is_err()
}

pub open spec fn same_cells_as(a: &ReplayHeap, b: &ReplayHeap) -> bool {
    a.words().len() == b.words().len()
        && forall |i: int| 0 <= i < a.words().len() ==> (#[trigger] a.words()[i])@ == b.words()[i]@
}

/// Successful ReplayHeap steps from[i] -> to[i]. Only the contents pass to
/// the next step, so the count may restart at every boundary. A continuous
/// trace is the case to[i] == from[i + 1].
pub open spec fn restarted_run(bytes: Seq<u8>, ops: Seq<HeapOp>, from: Seq<ReplayHeap>,
    to: Seq<ReplayHeap>, rs: Seq<BufferResult>) -> bool {
    &&& from.len() == ops.len() && to.len() == ops.len() && rs.len() == ops.len()
    &&& forall |i: int| 0 <= i < ops.len() ==> (#[trigger] from[i]).valid() && rs[i].is_ok()
        && replay_step(ops[i], bytes, &from[i], &to[i], rs[i])
    &&& forall |i: int| 0 <= i < ops.len() - 1 ==> #[trigger] same_cells_as(&to[i], &from[i + 1])
}

/// The proved run is also the runtime's run, up to a stream refusal. The
/// caller supplies the ReplayHeap steps. Memory never appears as a failure.
pub proof fn transfer_run(bytes: Seq<u8>, ops: Seq<HeapOp>, from: Seq<ReplayHeap>,
    to: Seq<ReplayHeap>, rs: Seq<BufferResult>, ms: Seq<ModeHeap>, qs: Seq<ModeResult>)
    requires restarted_run(bytes, ops, from, to, rs), mode_run(bytes, ops, ms, qs),
        ms[0].valid(), ms[0].balanced(), ops.len() > 0 ==> same_contents(&from[0], &ms[0]),
    ensures ms.last().valid(), ms.last().balanced(), ms.last().kind() == ms[0].kind(),
        forall |i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).valid() && ms[i].balanced(),
        forall |i: int| 0 <= i < qs.len() ==> stream_refusal(#[trigger] qs[i]) && i == qs.len() - 1
            || qs[i] == wrap(rs[i]) && same_contents(&to[i], &ms[i + 1]),
        qs.len() == ops.len() || stream_refusal(qs.last()),
{
    transfer_prefix(bytes, ops, from, to, rs, ms, qs, qs.len());
    let n = qs.len() as int;
    assert(ms[n].valid());
    assert forall |i: int| 0 <= i < n implies stream_refusal(#[trigger] qs[i]) && i == n - 1
        || qs[i] == wrap(rs[i]) && same_contents(&to[i], &ms[i + 1]) by {
        if i < n - 1 { assert(qs[i].is_ok()); }
    }
    if n < ops.len() {
        assert(from[n - 1].valid());
        assert(qs[n - 1].is_err());
    }
}

proof fn transfer_prefix(bytes: Seq<u8>, ops: Seq<HeapOp>, from: Seq<ReplayHeap>,
    to: Seq<ReplayHeap>, rs: Seq<BufferResult>, ms: Seq<ModeHeap>, qs: Seq<ModeResult>, n: nat)
    requires restarted_run(bytes, ops, from, to, rs), mode_run(bytes, ops, ms, qs), n <= qs.len(),
        ms[0].valid(), ms[0].balanced(), ops.len() > 0 ==> same_contents(&from[0], &ms[0]),
    ensures
        forall |i: int| 0 <= i <= n ==> (#[trigger] ms[i]).valid() && ms[i].balanced()
            && ms[i].kind() == ms[0].kind(),
        forall |i: int| 0 <= i < n ==> stream_refusal(#[trigger] qs[i])
            || qs[i] == wrap(rs[i]) && same_contents(&to[i], &ms[i + 1]),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        transfer_prefix(bytes, ops, from, to, rs, ms, qs, k as nat);
        assert(ms[k].valid());
        assert(from[k].valid());
        assert(mode_step(ops[k], bytes, &ms[k], &ms[k + 1], qs[k]));
        if k > 0 {
            assert(qs[k - 1].is_ok());
            let j = k - 1;
            assert(same_cells_as(&to[j], &from[j + 1]));
        }
        transfer_step(ops[k], bytes, &from[k], &to[k], &ms[k], &ms[k + 1], rs[k], qs[k]);
    }
}

/// The live cells after each instruction, before any refund it makes.
pub open spec fn within_live(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, n: nat) -> bool {
    forall |i: int| 0 <= i < n ==>
        (#[trigger] ms[i]).active() + ops[i].gain(bytes, ms[i].words()) <= quota()
}

/// Restart before every instruction. The only budget is the live size that
/// each step reaches. No total over the run and no runtime success is
/// assumed, and the runtime is shown never to run out of memory.
pub proof fn live_run(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, qs: Seq<ModeResult>)
    requires mode_run(bytes, ops, ms, qs), ms[0].valid(), ms[0].balanced(),
        within_live(bytes, ops, ms, qs.len()),
    ensures
        forall |i: int| 0 <= i < qs.len() ==> (#[trigger] ms[i]).valid() && ms[i].balanced(),
        forall |i: int| 0 <= i < qs.len() ==> #[trigger] qs[i] != Err::<Option<ReplayWord>, ModeFault>(refused(HeapFault::Cells))
            && (stream_refusal(qs[i]) || exists |r2: ReplayHeap, a: BufferResult|
                #[trigger] replay_step(ops[i], bytes, &rebased(&ms[i]), &r2, a)
                    && qs[i] == wrap(a) && r2.words() == ms[i + 1].words()),
        ms.last().valid(), qs.len() == 0 || qs.last().is_ok() || stream_refusal(qs.last())
            ==> ms.last().balanced(),
{
    live_prefix(bytes, ops, ms, qs, qs.len());
    assert forall |i: int| 0 <= i < qs.len() implies #[trigger] qs[i] != Err::<Option<ReplayWord>, ModeFault>(refused(HeapFault::Cells))
        && (stream_refusal(qs[i]) || exists |r2: ReplayHeap, a: BufferResult|
            #[trigger] replay_step(ops[i], bytes, &rebased(&ms[i]), &r2, a)
                && qs[i] == wrap(a) && r2.words() == ms[i + 1].words()) by {
        assert(ms[i].valid());
        rebase(&ms[i]);
        assert(mode_step(ops[i], bytes, &ms[i], &ms[i + 1], qs[i]));
        let (r2, a) = mirror_step(ops[i], bytes, &ms[i], &ms[i + 1], &rebased(&ms[i]), qs[i]);
        if !stream_refusal(qs[i]) { assert(replay_step(ops[i], bytes, &rebased(&ms[i]), &r2, a)); }
    }
}

proof fn live_prefix(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, qs: Seq<ModeResult>, n: nat)
    requires mode_run(bytes, ops, ms, qs), ms[0].valid(), ms[0].balanced(), n <= qs.len(),
    ensures
        forall |i: int| 0 <= i <= n ==> (#[trigger] ms[i]).valid() && ms[i].kind() == ms[0].kind()
            && (i == 0 || qs[i - 1] != Err::<Option<ReplayWord>, ModeFault>(refused(HeapFault::Handles))
                ==> ms[i].balanced()),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        live_prefix(bytes, ops, ms, qs, k as nat);
        assert(ms[k].valid());
        if k > 0 { assert(qs[k - 1].is_ok()); }
        assert(ms[k].balanced());
        assert(mode_step(ops[k], bytes, &ms[k], &ms[k + 1], qs[k]));
        mode_step_valid(ops[k].kind, bytes, &ms[k], &ms[k + 1], ops[k].args, qs[k]);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Cells added by the first n instructions. Cuts are not subtracted.
pub open spec fn added_cells(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        added_cells(bytes, ops, ms, (n - 1) as nat) + ops[n - 1].gain(bytes, ms[n - 1].words())
    }
}

/// A segment that fits when only its own additions count needs no restart
/// inside. This is the coarser budget, taken once at the start.
pub proof fn segment_fits(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, qs: Seq<ModeResult>)
    requires mode_run(bytes, ops, ms, qs), ms[0].valid(),
        ms[0].active() + added_cells(bytes, ops, ms, qs.len()) <= quota(),
    ensures within_live(bytes, ops, ms, qs.len()),
{
    assert forall |i: int| 0 <= i < qs.len() implies
        (#[trigger] ms[i]).active() + ops[i].gain(bytes, ms[i].words()) <= quota() by {
        live_growth(bytes, ops, ms, qs, i as nat);
        added_later(bytes, ops, ms, (i + 1) as nat, qs.len());
    }
}

proof fn added_later(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, i: nat, n: nat)
    requires i <= n,
    ensures added_cells(bytes, ops, ms, i) <= added_cells(bytes, ops, ms, n),
    decreases n,
{
    if i < n { added_later(bytes, ops, ms, i, (n - 1) as nat); }
}

proof fn live_growth(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, qs: Seq<ModeResult>, n: nat)
    requires mode_run(bytes, ops, ms, qs), ms[0].valid(), n <= qs.len(),
    ensures ms[n as int].active() <= ms[0].active() + added_cells(bytes, ops, ms, n),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        live_growth(bytes, ops, ms, qs, k as nat);
        assert(mode_step(ops[k], bytes, &ms[k], &ms[k + 1], qs[k]));
        buffer_arity(ops[k].kind);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Exactly what the runtime checks on a stream. Put and push write one
/// value of at most 255. Cat into a stream copies only such cells, and a
/// stream is never the source of a cat into a word buffer. Slices and
/// literals open a word buffer, and decimal digits always fit.
pub open spec fn stream_safe(op: HeapOp, m: &ModeHeap) -> bool {
    match op.kind {
        Kind::Op(i) if i == 15 || i == 16 || i == 17 => {
            let x = op.args[0].value as int;
            let y = op.args[1].value;
            m.handle(x) ==> {
                &&& i == 15 && y < m.words()[x]@.len() && streamed(m.kind(), x) ==> op.args[2].value <= 255
                &&& i == 16 && streamed(m.kind(), x) ==> y <= 255
                &&& i == 17 ==> if streamed(m.kind(), x) {
                    forall |j: int| 0 <= j < m.words()[y as int]@.len()
                        ==> #[trigger] m.words()[y as int]@[j] <= 255
                } else { !streamed(m.kind(), y as int) }
            }
        },
        _ => true,
    }
}

/// While memory lasts, a stream refuses a step exactly when it is unsafe.
/// Safety alone rules the refusal out. Only the converse needs the budget,
/// because an append can run out before it reaches the bad cell.
pub proof fn stream_exact(op: HeapOp, bytes: Seq<u8>, m: &ModeHeap, m2: &ModeHeap, q: ModeResult)
    requires m.valid(), mode_step(op, bytes, m, m2, q),
    ensures stream_safe(op, m) ==> !stream_refusal(q),
        m.balanced() && m.active() + op.gain(bytes, m.words()) <= quota() && !stream_safe(op, m)
            ==> stream_refusal(q),
{
    byte_units();
    memory_is_cells();
    buffer_arity(op.kind);
    held_words(m.kind(), m.words(), m.size());
    if !(op.kind is Op) { return; }
    let i = if let Kind::Op(k) = op.kind { k as int } else { 0 };
    let x = op.args[0].value as int;
    if !m.handle(x) { return; }
    // An index inside a buffer always fits the host.
    buffer_bound(m.words(), x, m.size());
    if i == 16 || i == 21 || i == 17 && !(streamed(m.kind(), op.args[1].value as int) && !streamed(m.kind(), x)) {
        let y = op.args[1].value;
        let cells = if i == 16 { seq![y] } else if i == 21 { digits(y) } else { m.words()[y as int]@ };
        let r = choose |r| #[trigger] m.appended(m2, x, cells, r) && q == done(r);
        let n = choose |n: int| #[trigger] m.stopped(x, cells, n, r) && m.paid(m2, x, n)
            && m.edited(m2, x, m.words()[x]@ + cells.take(n));
        assert(r == Err::<(), ModeFault>(ModeFault::Byte) ==> m.unsuitable(x, cells[n]));
        if i == 16 { assert(cells[0] == y); }
        if i == 17 && !stream_safe(op, m) {
            let j = choose |j: int| 0 <= j < cells.len() && #[trigger] cells[j] > 255;
            assert(j < n ==> !m.unsuitable(x, cells[j]));
        }
        assert(op.gain(bytes, m.words()) == cells.len());
    }
}

/// With every write safe the runtime can only stop where ReplayHeap stops
/// too. The caller supplies the live size and the safety of each step.
pub proof fn safe_run(bytes: Seq<u8>, ops: Seq<HeapOp>, ms: Seq<ModeHeap>, qs: Seq<ModeResult>)
    requires mode_run(bytes, ops, ms, qs), ms[0].valid(), ms[0].balanced(),
        within_live(bytes, ops, ms, qs.len()),
        forall |i: int| 0 <= i < qs.len() ==> stream_safe(ops[i], #[trigger] &ms[i]),
    ensures
        forall |i: int| 0 <= i < qs.len() ==> (#[trigger] ms[i]).valid() && ms[i].balanced(),
        forall |i: int| 0 <= i < qs.len() ==> !stream_refusal(#[trigger] qs[i])
            && qs[i] != Err::<Option<ReplayWord>, ModeFault>(refused(HeapFault::Cells))
            && exists |r2: ReplayHeap, a: BufferResult|
                #[trigger] replay_step(ops[i], bytes, &rebased(&ms[i]), &r2, a)
                    && qs[i] == wrap(a) && r2.words() == ms[i + 1].words(),
        ms.last().valid(), qs.len() == 0 || qs.last().is_ok() ==> ms.last().balanced(),
{
    live_run(bytes, ops, ms, qs);
    assert forall |i: int| 0 <= i < qs.len() implies !stream_refusal(#[trigger] qs[i]) by {
        assert(ms[i].valid());
        assert(mode_step(ops[i], bytes, &ms[i], &ms[i + 1], qs[i]));
        stream_exact(ops[i], bytes, &ms[i], &ms[i + 1], qs[i]);
    }
}
}
