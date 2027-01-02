//! Metering and state effects of procedure buffers.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const HANDLE_LIMIT: usize = 2_000_000;
pub const MEMORY_BYTES: usize = 256_000_000;
pub const WORD_BYTES: usize = 8;

/// Stream representation is selected by the runtime mode and handle.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (mode != 3 && (handle == 4 || handle == 5)),
))]
pub fn is_stream(mode: u64, handle: u64) -> bool {
    mode != 3 && (handle == 4 || handle == 5)
}

/// All offsets travel through the VM as words. A successful range also
/// justifies the conversion to host indices and the final addition.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_some() <==> start as int + count as int <= len,
        result.is_some() ==> result.unwrap() as int == start as int + count as int,
))]
pub fn slice_end(len: usize, start: u64, count: u64) -> Option<usize> {
    if start > len as u64 || count > len as u64 - start {
        return None;
    }
    Some(start as usize + count as usize)
}

/// The heap includes its reserved index zero. The maximum handle is usable.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (1 <= heap_len <= HANDLE_LIMIT),
))]
pub fn room_for_handle(heap_len: usize) -> bool {
    heap_len != 0 && heap_len <= HANDLE_LIMIT
}

/// Number of cells that the generated per-cell append can commit before
/// its first quota failure. Word replay expresses the quota in word cells.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result <= requested,
        result <= left,
        result == requested || result == left,
))]
pub fn append_prefix(left: usize, requested: usize) -> usize {
    requested.min(left)
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn cat_ready(heap: Seq<Vec<u64>>, dst: usize, src: usize,
    charged: usize, live: usize) -> bool {
    &&& 0 < dst < heap.len() && 0 < src < heap.len()
    &&& heap[dst as int]@.len() <= live <= charged <= MEMORY_BYTES / WORD_BYTES
}
}

/// Copy exactly the affordable prefix of the original source in self mode.
/// Quota exhaustion keeps the writes and charges that precede it.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        final(heap)@.len() == old(heap)@.len(),
        forall |i:int| 0 <= i < old(heap)@.len() && i != dst ==>
            #[trigger] final(heap)@[i] == old(heap)@[i],
        if cat_ready(old(heap)@, dst, src, *old(charged), *old(live)) {
            let before = old(heap)@[dst as int]@;
            let source = old(heap)@[src as int]@;
            let free = MEMORY_BYTES / WORD_BYTES - *old(charged);
            let copied = if source.len() <= free { source.len() as int } else { free };
            &&& ok == (source.len() <= free)
            &&& final(heap)@[dst as int]@ == before + source.take(copied)
            &&& *final(charged) == *old(charged) + copied
            &&& *final(live) == *old(live) + copied
            &&& *final(peak) == if *old(peak) < *final(live) { *final(live) } else { *old(peak) }
        } else {
            &&& !ok && final(heap)@ == old(heap)@
            &&& *final(charged) == *old(charged) && *final(live) == *old(live)
            &&& *final(peak) == *old(peak)
        },
))]
pub fn replay_cat(heap: &mut [Vec<u64>], dst: usize, src: usize,
    charged: &mut usize, live: &mut usize, peak: &mut usize) -> bool {
    let limit = MEMORY_BYTES / WORD_BYTES;
    if !crate::audit_rules::valid_handle(src, heap.len())
        || !crate::audit_rules::valid_handle(dst, heap.len())
        || heap[dst].len() > *live || *live > *charged || *charged > limit {
        return false;
    }
    let requested = heap[src].len();
    let copied = append_prefix(limit - *charged, requested);
    *charged += copied;
    *live += copied;
    *peak = (*peak).max(*live);
    if dst == src {
        let buffer = &mut heap[dst];
        buffer.resize(requested + copied, 0);
        let (original, suffix) = buffer.split_at_mut(requested);
        suffix.copy_from_slice(&original[..copied]);
    } else if dst < src {
        let (left, right) = heap.split_at_mut(src);
        left[dst].extend_from_slice(&right[0][..copied]);
    } else {
        let (left, right) = heap.split_at_mut(dst);
        right[0].extend_from_slice(&left[src][..copied]);
    }
    copied == requested
}

/// Word buffers for self replay. No writer outside this module can change
/// the storage independently of its counters. Slot zero is always empty.
pub struct ReplayHeap {
    buffers: Vec<Vec<u64>>,
    charged: usize,
    live: usize,
    peak: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapFault {
    Handles,
    Cells,
    Range,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn cell_sum(h: Seq<Vec<u64>>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        cell_sum(h, (n - 1) as nat) + h[n - 1]@.len()
    }
}

pub proof fn replay_limits()
    ensures MEMORY_BYTES / WORD_BYTES == 32_000_000, HANDLE_LIMIT == 2_000_000,
{}

/// Other modules see these constants only through a lemma.
pub proof fn byte_units()
    ensures MEMORY_BYTES == 256_000_000, WORD_BYTES == 8, HANDLE_LIMIT == 2_000_000,
{}

pub(crate) proof fn buffer_bound(h: Seq<Vec<u64>>, i: int, n: nat)
    requires 0 <= i < n <= h.len(),
    ensures h[i]@.len() <= cell_sum(h, n),
    decreases n,
{
    if i < n - 1 { buffer_bound(h, i, (n - 1) as nat); }
}

// Induct over the actual storage. The suffix after a changed slot can
// have arbitrary lengths, including other buffers with identical values.
proof fn changed_sum(a: Seq<Vec<u64>>, b: Seq<Vec<u64>>, i: int, n: nat)
    requires
        0 <= i < n <= a.len(), n <= b.len(),
        forall |j: int| 0 <= j < n && j != i ==> #[trigger] b[j] == a[j],
    ensures cell_sum(b, n) + a[i]@.len() == cell_sum(a, n) + b[i]@.len(),
    decreases n,
{
    if i < n - 1 {
        changed_sum(a, b, i, (n - 1) as nat);
        assert(b[n - 1] == a[n - 1]);
    } else {
        same_sum(a, b, (n - 1) as nat);
    }
}

proof fn same_sum(a: Seq<Vec<u64>>, b: Seq<Vec<u64>>, n: nat)
    requires
        n <= a.len(), n <= b.len(),
        forall |j: int| 0 <= j < n ==> #[trigger] b[j] == a[j],
    ensures cell_sum(b, n) == cell_sum(a, n),
    decreases n,
{
    if n > 0 {
        same_sum(a, b, (n - 1) as nat);
        assert(b[n - 1] == a[n - 1]);
    }
}

impl ReplayHeap {
    pub closed spec fn words(&self) -> Seq<Vec<u64>> { self.buffers@ }
    pub closed spec fn used(&self) -> usize { self.charged }
    pub closed spec fn active(&self) -> usize { self.live }
    pub closed spec fn high(&self) -> usize { self.peak }

    pub open spec fn valid(&self) -> bool {
        &&& 1 <= self.words().len() <= HANDLE_LIMIT + 1
        &&& self.words()[0]@.len() == 0
        &&& self.active() == cell_sum(self.words(), self.words().len())
        &&& self.active() <= self.high() <= self.used() <= MEMORY_BYTES / WORD_BYTES
    }

    pub open spec fn handle(&self, i: usize) -> bool {
        0 < i < self.words().len()
    }

    pub open spec fn edited(&self, other: &Self, i: usize, contents: Seq<u64>) -> bool {
        &&& other.words().len() == self.words().len()
        &&& other.words()[i as int]@ == contents
        &&& forall |j: int| 0 <= j < self.words().len() && j != i ==>
            #[trigger] other.words()[j] == self.words()[j]
    }

    pub open spec fn grew(&self, other: &Self, n: int) -> bool {
        &&& other.used() == self.used() + n
        &&& other.active() == self.active() + n
        &&& other.high() == if other.active() > self.high() { other.active() } else { self.high() }
    }

    pub open spec fn added(&self, other: &Self, cells: Seq<u64>) -> bool {
        &&& other.words().len() == self.words().len() + 1
        &&& other.words()[self.words().len() as int]@ == cells
        &&& forall |j: int| 0 <= j < self.words().len() ==> #[trigger] other.words()[j] == self.words()[j]
        &&& self.grew(other, cells.len() as int)
    }

    pub open spec fn allocate_effect(&self, other: &Self, bytes: Seq<u8>, result: Result<usize, HeapFault>) -> bool {
        &&& result == Err(HeapFault::Cells) <==> self.used() + bytes.len() > MEMORY_BYTES / WORD_BYTES
        &&& result == Err(HeapFault::Cells) ==> *other == *self
        &&& result == Err(HeapFault::Handles) <==> self.words().len() > HANDLE_LIMIT
            && self.used() + bytes.len() <= MEMORY_BYTES / WORD_BYTES
        &&& result == Err(HeapFault::Handles) ==> other.words() == self.words()
            && other.active() == self.active() && other.high() == self.high()
            && other.used() == self.used() + bytes.len()
        &&& result != Err(HeapFault::Range)
        &&& result.is_ok() ==> result.unwrap() == self.words().len()
        &&& result.is_ok() ==> self.added(other,
            Seq::new(bytes.len(), |i: int| bytes[i] as u64))
    }

    pub open spec fn slice_effect(&self, other: &Self, src: usize, start: u64, count: u64, result: Result<usize, HeapFault>) -> bool {
        let source = self.words()[src as int]@;
        let free = MEMORY_BYTES / WORD_BYTES - self.used();
        let n = if count <= free { count as int } else { free };
        if start + count > source.len() {
            result == Err(HeapFault::Range) && *other == *self
        } else if self.words().len() > HANDLE_LIMIT {
            result == Err(HeapFault::Handles) && *other == *self
        } else {
            &&& self.added(other, source.subrange(start as int, start + n))
            &&& result == if count <= free { Ok(self.words().len() as usize) }
                else { Err(HeapFault::Cells) }
        }
    }

    pub open spec fn cat_effect(&self, other: &Self, dst: usize, src: usize, ok: bool) -> bool {
        let source = self.words()[src as int]@;
        let free = MEMORY_BYTES / WORD_BYTES - self.used();
        let n = if source.len() <= free { source.len() as int } else { free };
        &&& ok == (n == source.len())
        &&& self.grew(other, n)
        &&& self.edited(other, dst, self.words()[dst as int]@ + source.take(n))
    }

    pub open spec fn decimal_effect(&self, other: &Self, dst: usize, value: u64, ok: bool) -> bool {
        let digits = crate::business_render::decimal(value);
        let free = MEMORY_BYTES / WORD_BYTES - self.used();
        let n = if digits.len() <= free { digits.len() as int } else { free };
        &&& ok == (n == digits.len())
        &&& self.grew(other, n)
        &&& self.edited(other, dst, self.words()[dst as int]@
            + Seq::new(n as nat, |i: int| digits[i] as u64))
    }

    proof fn preserve_edit(&self, other: &Self, i: usize)
        requires
            self.valid(), self.handle(i),
            self.edited(other, i, other.words()[i as int]@),
            other.active() + self.words()[i as int]@.len()
                == self.active() + other.words()[i as int]@.len(),
            other.active() <= other.high() <= other.used() <= MEMORY_BYTES / WORD_BYTES,
        ensures other.valid(),
    {
        changed_sum(self.words(), other.words(), i as int, self.words().len());
        assert(other.words()[0] == self.words()[0]);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(h =>
    ensures h.valid(), h.words().len() == 1, h.used() == 0,
))]
pub fn empty_replay_heap() -> ReplayHeap {
    let mut buffers = Vec::new();
    buffers.push(Vec::new());
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(cell_sum, 2); }
    ReplayHeap { buffers, live: 0, charged: 0, peak: 0 }
}

impl ReplayHeap {
    #[cfg_attr(verus_keep_ghost, verus_spec(index =>
        requires old(self).valid(), old(self).words().len() <= HANDLE_LIMIT,
            old(self).used() + cells@.len() <= MEMORY_BYTES / WORD_BYTES,
        ensures index == old(self).words().len(), final(self).valid(),
            old(self).added(final(self), cells@),
    ))]
    fn insert(&mut self, cells: Vec<u64>) -> usize {
        let index = self.buffers.len();
        self.live += cells.len();
        self.charged += cells.len();
        self.peak = self.peak.max(self.live);
        self.buffers.push(cells);
        #[cfg(verus_keep_ghost)]
        proof! {
            same_sum(old(self).words(), self.words(), index as nat);
            assert(self.words()[0] == old(self).words()[0]);
        }
        index
    }

    /// Text pays before fresh checks the handle limit. Failed fresh keeps
    /// the debit but cannot increase the live size or its peak.
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires old(self).valid(),
        ensures final(self).valid(),
            old(self).allocate_effect(final(self), bytes@, result),
    ))]
    pub fn allocate(&mut self, bytes: &[u8]) -> Result<usize, HeapFault> {
        let limit = MEMORY_BYTES / WORD_BYTES;
        let Some(paid) = crate::audit_rules::charge_used(limit, self.charged, bytes.len()) else {
            return Err(HeapFault::Cells);
        };
        if !room_for_handle(self.buffers.len()) {
            self.charged = paid;
            return Err(HeapFault::Handles);
        }
        let mut cells = Vec::with_capacity(bytes.len());
        append_bytes(&mut cells, bytes);
        Ok(self.insert(cells))
    }

    /// A valid range creates the destination before the first word is charged.
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires old(self).valid(), old(self).handle(src),
        ensures final(self).valid(),
            old(self).slice_effect(final(self), src, start, count, result),
    ))]
    pub fn slice(&mut self, src: usize, start: u64, count: u64) -> Result<usize, HeapFault> {
        if src == 0 || src >= self.buffers.len() {
            return Err(HeapFault::Range);
        }
        let Some(end) = slice_end(self.buffers[src].len(), start, count) else {
            return Err(HeapFault::Range);
        };
        if !room_for_handle(self.buffers.len()) {
            return Err(HeapFault::Handles);
        }
        let first = start as usize;
        let copied = append_prefix(MEMORY_BYTES / WORD_BYTES - self.charged, end - first);
        let mut cells = Vec::with_capacity(copied);
        cells.extend_from_slice(&self.buffers[src][first..first + copied]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(cells@, self.words()[src as int]@.subrange(first as int, first + copied)));
        }
        let index = self.insert(cells);
        if copied < end - first { Err(HeapFault::Cells) } else { Ok(index) }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(b => ensures b@ == self.words()))]
    pub fn buffers(&self) -> &[Vec<u64>] {
        &self.buffers
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(c =>
        ensures c == (self.active(), self.high(), self.used()),
    ))]
    pub fn counters(&self) -> (usize, usize, usize) {
        (self.live, self.peak, self.charged)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(), old(self).handle(dst), old(self).handle(src),
        ensures
            final(self).valid(),
            old(self).cat_effect(final(self), dst, src, ok),
    ))]
    pub fn cat(&mut self, dst: usize, src: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! { buffer_bound(self.buffers@, dst as int, self.buffers@.len()); }
        let ok = replay_cat(&mut self.buffers, dst, src, &mut self.charged,
            &mut self.live, &mut self.peak);
        #[cfg(verus_keep_ghost)]
        proof! { old(self).preserve_edit(self, dst); }
        ok
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(), old(self).handle(dst),
        ensures final(self).valid(),
            ok == (pos < old(self).words()[dst as int]@.len()),
            !ok ==> *final(self) == *old(self),
            ok ==> old(self).grew(final(self), 0),
            ok ==> old(self).edited(final(self), dst,
                old(self).words()[dst as int]@.update(pos as int, value)),
    ))]
    pub fn put(&mut self, dst: usize, pos: usize, value: u64) -> bool {
        if dst == 0 || dst >= self.buffers.len() || pos >= self.buffers[dst].len() {
            return false;
        }
        self.buffers[dst][pos] = value;
        #[cfg(verus_keep_ghost)]
        proof! { old(self).preserve_edit(self, dst); }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(), old(self).handle(dst),
        ensures final(self).valid(),
            ok == (keep <= old(self).words()[dst as int]@.len()),
            !ok ==> *final(self) == *old(self),
            ok ==> old(self).edited(final(self), dst, old(self).words()[dst as int]@.take(keep as int)),
            final(self).used() == old(self).used(),
            final(self).high() == old(self).high(),
            ok ==> final(self).active() + old(self).words()[dst as int]@.len() == old(self).active() + keep,
    ))]
    pub fn cut(&mut self, dst: usize, keep: usize) -> bool {
        if dst == 0 || dst >= self.buffers.len() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { buffer_bound(self.buffers@, dst as int, self.buffers@.len()); }
        let n = self.buffers[dst].len();
        let Some((removed, _)) = cut_cells(3, dst as u64, n, keep) else {
            return false;
        };
        self.buffers[dst].truncate(keep);
        self.live -= removed;
        #[cfg(verus_keep_ghost)]
        proof! { old(self).preserve_edit(self, dst); }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(), old(self).handle(dst),
        ensures final(self).valid(),
            ok == (old(self).used() < MEMORY_BYTES / WORD_BYTES),
            !ok ==> *final(self) == *old(self),
            ok ==> old(self).edited(final(self), dst, old(self).words()[dst as int]@.push(value)),
            ok ==> old(self).grew(final(self), 1),
    ))]
    pub fn push(&mut self, dst: usize, value: u64) -> bool {
        if dst == 0 || dst >= self.buffers.len() || self.charged >= MEMORY_BYTES / WORD_BYTES {
            return false;
        }
        self.buffers[dst].push(value);
        self.charged += 1;
        self.live += 1;
        self.peak = self.peak.max(self.live);
        #[cfg(verus_keep_ghost)]
        proof! { old(self).preserve_edit(self, dst); }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(), old(self).handle(dst),
        ensures final(self).valid(),
            old(self).decimal_effect(final(self), dst, value, ok),
    ))]
    pub fn decimal(&mut self, dst: usize, value: u64) -> bool {
        if dst == 0 || dst >= self.buffers.len() {
            return false;
        }
        let mut digits = Vec::new();
        crate::business_render::write_decimal(&mut digits, value);
        let copied = append_prefix(MEMORY_BYTES / WORD_BYTES - self.charged, digits.len());
        append_bytes(&mut self.buffers[dst], &digits[..copied]);
        self.charged += copied;
        self.live += copied;
        self.peak = self.peak.max(self.live);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.words()[dst as int]@, old(self).words()[dst as int]@
                + Seq::new(copied as nat, |i: int| digits@[i] as u64)));
            old(self).preserve_edit(self, dst);
        }
        copied == digits.len()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(out)@ == old(out)@ + Seq::new(bytes@.len(), |i: int| bytes@[i] as u64),
))]
pub(crate) fn append_bytes(out: &mut Vec<u64>, bytes: &[u8]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            out@ == old(out)@ + Seq::new(i as nat, |j: int| bytes@[j] as u64),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        out.push(bytes[i] as u64);
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(out@, old(out)@ + Seq::new(i as nat, |j: int| bytes@[j] as u64))); }
    }
}

/// A cut in self mode releases logical cells while retaining their charge.
/// The native business runtime refunds the representation's bytes.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old <= MEMORY_BYTES / WORD_BYTES || is_stream_spec(mode, handle) && old <= MEMORY_BYTES,
    ensures result.is_some() <==> new <= old,
        result.is_some() ==> result.unwrap().0 as int == old as int - new,
        result.is_some() ==> result.unwrap().1 as int == if mode == 3 {
            0
        } else if is_stream_spec(mode, handle) {
            old as int - new
        } else {
            WORD_BYTES * (old as int - new)
        },
))]
pub fn cut_cells(mode: u64, handle: u64, old: usize, new: usize) -> Option<(usize, usize)> {
    let removed = crate::charge(old, new)?;
    let refund = if mode == 3 { 0 } else if is_stream(mode, handle) { removed } else { removed * WORD_BYTES };
    Some((removed, refund))
}

/// Dispatch consumes one tick, then each attempted pop consumes one tick.
/// The caller applies this before running the buffer operation. A separate
/// push tick is attempted only after the operation succeeds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PopMeter {
    Ready,
    Underflow,
    Fuel,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires take <= 3,
    ensures
        result.0 <= fuel,
        result.1 == if (fuel as int) < pop_cost(depth,take) { PopMeter::Fuel }
            else if depth < take { PopMeter::Underflow } else { PopMeter::Ready },
        result.0 as int == if (fuel as int) < pop_cost(depth,take) { fuel as int } else { pop_cost(depth,take) },
))]
pub fn buffer_pop_meter(fuel: usize, depth: usize, take: usize) -> (usize, PopMeter) {
    let cost = if depth < take { 2 + depth } else { 1 + take };
    if fuel < cost {
        (fuel, PopMeter::Fuel)
    } else if depth < take {
        (cost, PopMeter::Underflow)
    } else {
        (cost, PopMeter::Ready)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn is_stream_spec(mode: u64, handle: u64) -> bool {
    mode != 3 && (handle == 4 || handle == 5)
}

pub open spec fn pop_cost(depth: usize, take: usize) -> int {
    if depth < take { 2 + depth } else { 1 + take }
}

/// Show that bulk replay consumes the same bytes as the native per-cell
/// loop, including failure after a committed prefix.
pub proof fn meter_word_prefix(left: usize, count: usize, copied: usize)
    requires copied <= left, copied <= count, copied == left || copied == count,
    ensures
        8 * (left as int - copied) >= 0,
        copied < count ==> 8 * (left as int - copied) < 8,
        copied > 0 ==> 8 * (left as int - (copied as int - 1)) >= 8,
{
}

/// Applying a valid word cut relates live cells and quota. The self-mode
/// counters keep all historical charges. Business memory tracks live bytes.
pub proof fn cut_word_relation(mode: u64, left: int, live: int, cumulative: int, len: int, keep: int)
    requires
        0 <= keep <= len <= live <= cumulative,
        if mode == 3 {
            left + 8 * cumulative == MEMORY_BYTES
        } else {
            left + 8 * live == MEMORY_BYTES
        },
    ensures
        live - (len - keep) <= cumulative,
        mode == 3 ==> left + 8 * cumulative == MEMORY_BYTES,
        mode != 3 ==> left + 8 * (len - keep) + 8 * (live - (len - keep)) == MEMORY_BYTES,
{
}

/// The mode-0 refund in runtime.o64::shorten is measured in bytes.
/// Its credited prefix and the remaining live contents partition the
/// original debit, including when the prefix is empty or the whole buffer.
pub proof fn ordinary_cut_preserves_memory(
    handle: u64, left: int, other: int, old: int, keep: int,
)
    requires
        0 <= left, 0 <= other, 0 <= keep <= old,
        left + other + (if is_stream_spec(0, handle) { old } else { 8 * old }) == MEMORY_BYTES,
    ensures
        0 <= left + (if is_stream_spec(0, handle) { old - keep } else { 8 * (old - keep) })
            <= MEMORY_BYTES,
        left + (if is_stream_spec(0, handle) { old - keep } else { 8 * (old - keep) })
            + other + (if is_stream_spec(0, handle) { keep } else { 8 * keep }) == MEMORY_BYTES,
{
}

pub open spec fn logical_buffer(mode: u64, words: Seq<Seq<u64>>, streams: Seq<Seq<u8>>, h: int) -> Seq<u64> {
    if mode != 3 && (h == 4 || h == 5) {
        Seq::new(streams[h - 4].len(), |i: int| streams[h - 4][i] as u64)
    } else {
        words[h]
    }
}

pub open spec fn logical_heap(mode: u64, words: Seq<Seq<u64>>, streams: Seq<Seq<u8>>, heap: Seq<Seq<u64>>) -> bool {
    streams.len() == 2 && heap.len() == words.len()
    && forall |h: int| 0 <= h < heap.len() ==> #[trigger] heap[h] == logical_buffer(mode, words, streams, h)
}

/// Prefix copy used by aliasing cat. The written suffix never changes an
/// unread source cell, since source indices stay below the old length.
pub proof fn cat_alias_read(old: Seq<u64>, appended: Seq<u64>, i: int)
    requires 0 <= i < old.len(),
    ensures (old + appended)[i] == old[i],
{
}

/// The first word copied when an in-bounds slice is nonempty comes from
/// the original source, independently of its destination's new handle.
pub proof fn slice_copy_index(old: Seq<u64>, start: int, count: int, i: int)
    requires 0 <= start, 0 <= i < count, start + count <= old.len(),
    ensures old.subrange(start, start + count)[i] == old[start + i],
{
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Ghost only. The same storage under another running total, so a segment
/// can be read again from its live size. No executable code builds one.
pub closed spec fn recounted(cells: Vec<Vec<u64>>, live: usize, used: usize, high: usize) -> ReplayHeap {
    ReplayHeap { buffers: cells, live, charged: used, peak: high }
}

pub proof fn recount(cells: Vec<Vec<u64>>, live: usize, used: usize, high: usize)
    ensures ({
        let h = recounted(cells, live, used, high);
        &&& h.words() == cells@ && h.active() == live && h.used() == used && h.high() == high
        &&& h.valid() <==> {
            &&& 1 <= cells@.len() <= HANDLE_LIMIT + 1 && cells@[0]@.len() == 0
            &&& live == cell_sum(cells@, cells@.len())
            &&& live <= high <= used <= MEMORY_BYTES / WORD_BYTES
        }
    }),
{}

impl ReplayHeap {
    pub closed spec fn store(&self) -> Vec<Vec<u64>> { self.buffers }

    pub proof fn stored(&self)
        ensures self.store()@ == self.words(),
    {}
}
}
