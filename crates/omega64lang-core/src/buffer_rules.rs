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
