//! Buffer storage metered like runtime.o64 in every compiler mode.
//!
//! The runtime keeps one memory word in bytes. A word cell costs eight and
//! a cell of the output streams 4 and 5 costs one outside mode 3. A cut
//! refunds what it removes outside mode 3. ReplayHeap remains the rule for
//! self replay, and self_step equates the two in mode 3.

use alloc::vec::Vec;
use crate::buffer_rules::{
    cut_cells, is_stream, room_for_handle, slice_end, HeapFault, MEMORY_BYTES, WORD_BYTES,
};
#[cfg(verus_keep_ghost)]
use crate::buffer_rules::{byte_units, cell_sum, is_stream_spec, ReplayHeap, HANDLE_LIMIT};
use crate::control::{literal, ReplayWord};
use crate::procedure::{same_cells, BufferFault, Kind};
#[cfg(verus_keep_ghost)]
use crate::procedure::{buffer_arity, buffer_effect, buffer_kind, data_cost, returned, BufferResult, PRIMITIVES};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// No writer outside this module can separate the cells from the memory
/// word. Cells are kept as words in both representations.
pub struct ModeHeap {
    mode: u64,
    buffers: Vec<Vec<u64>>,
    left: usize,
    live: usize,
    peak: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModeFault {
    Buffer(BufferFault),
    /// A stream holds bytes. The runtime names the larger value invalid.
    Byte,
    /// Only a stream can receive the contents of a stream by cat.
    Source,
}

pub type ModeResult = Result<Option<ReplayWord>, ModeFault>;

/// The runtime's memory limit in either representation.
pub const MEMORY: ModeFault = ModeFault::Buffer(BufferFault::Heap(HeapFault::Cells));

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn streamed(mode: u64, h: int) -> bool {
    mode != 3 && (h == 4 || h == 5)
}

/// Bytes charged for n cells behind handle h.
pub open spec fn cost(mode: u64, h: int, n: int) -> int {
    if streamed(mode, h) { n } else { 8 * n }
}

/// Bytes charged for the current contents of the first n handles.
pub open spec fn held(mode: u64, h: Seq<Vec<u64>>, n: nat) -> int
    decreases n,
{
    if n == 0 { 0 } else {
        held(mode, h, (n - 1) as nat) + cost(mode, n - 1, h[n - 1]@.len() as int)
    }
}

// Only slot i differs. Both sums move by exactly that slot.
proof fn moved(mode: u64, a: Seq<Vec<u64>>, b: Seq<Vec<u64>>, i: int, n: nat)
    requires n <= a.len(), n <= b.len(),
        forall |j: int| 0 <= j < n && j != i ==> #[trigger] b[j] == a[j],
    ensures
        0 <= i < n ==> held(mode, b, n) + cost(mode, i, a[i]@.len() as int)
            == held(mode, a, n) + cost(mode, i, b[i]@.len() as int),
        0 <= i < n ==> cell_sum(b, n) + a[i]@.len() == cell_sum(a, n) + b[i]@.len(),
        !(0 <= i < n) ==> held(mode, b, n) == held(mode, a, n) && cell_sum(b, n) == cell_sum(a, n),
    decreases n,
{
    if n > 0 { moved(mode, a, b, i, (n - 1) as nat); }
}

proof fn held_bounds(mode: u64, h: Seq<Vec<u64>>, i: int, n: nat)
    requires n <= h.len(),
    ensures 0 <= cell_sum(h, n) <= held(mode, h, n),
        0 <= i < n ==> cost(mode, i, h[i]@.len() as int) <= held(mode, h, n),
        0 <= i < n ==> h[i]@.len() <= cell_sum(h, n),
    decreases n,
{
    if n > 0 { held_bounds(mode, h, i, (n - 1) as nat); }
}

impl ModeHeap {
    pub closed spec fn words(&self) -> Seq<Vec<u64>> { self.buffers@ }
    pub closed spec fn kind(&self) -> u64 { self.mode }
    pub closed spec fn free(&self) -> usize { self.left }
    pub closed spec fn active(&self) -> usize { self.live }
    pub closed spec fn high(&self) -> usize { self.peak }

    pub open spec fn size(&self) -> nat { self.words().len() }

    /// launch opens three handles for the compiler and five otherwise, so
    /// no later allocation can land on a stream.
    pub open spec fn valid(&self) -> bool {
        &&& (if self.kind() == 3 { 4int } else { 6int }) <= self.size() <= HANDLE_LIMIT + 1
        &&& self.words()[0]@.len() == 0
        &&& self.active() == cell_sum(self.words(), self.size())
        &&& self.free() + held(self.kind(), self.words(), self.size()) <= MEMORY_BYTES
        &&& self.active() <= self.high() <= MEMORY_BYTES
        &&& forall |h: int, i: int| 0 <= h < self.size() && streamed(self.kind(), h)
            && 0 <= i < self.words()[h]@.len() ==> #[trigger] self.words()[h]@[i] <= 255
    }

    /// Nothing but the live contents is charged. Self mode never has this.
    pub open spec fn balanced(&self) -> bool {
        self.kind() != 3
            && self.free() + held(self.kind(), self.words(), self.size()) == MEMORY_BYTES
    }

    pub open spec fn handle(&self, i: int) -> bool { 0 < i < self.size() }

    pub open spec fn edited(&self, next: &Self, i: int, contents: Seq<u64>) -> bool {
        &&& next.kind() == self.kind() && next.size() == self.size()
        &&& next.words()[i]@ == contents
        &&& forall |j: int| 0 <= j < self.size() && j != i ==>
            #[trigger] next.words()[j] == self.words()[j]
    }

    pub open spec fn opened(&self, next: &Self, contents: Seq<u64>) -> bool {
        &&& next.kind() == self.kind() && next.size() == self.size() + 1
        &&& next.words()[self.size() as int]@ == contents
        &&& forall |j: int| 0 <= j < self.size() ==> #[trigger] next.words()[j] == self.words()[j]
    }

    /// Charge n new cells behind h.
    pub open spec fn paid(&self, next: &Self, h: int, n: int) -> bool {
        &&& next.free() + cost(self.kind(), h, n) == self.free()
        &&& next.active() == self.active() + n
        &&& next.high() == if next.active() > self.high() { next.active() } else { self.high() }
    }

    pub open spec fn unsuitable(&self, h: int, x: u64) -> bool {
        streamed(self.kind(), h) && x > 255
    }

    /// runtime.o64 append, repeated. Each cell is checked, then charged,
    /// then written. The first n cells survive the first failure.
    pub open spec fn stopped(&self, h: int, cells: Seq<u64>, n: int, r: Result<(), ModeFault>) -> bool {
        &&& 0 <= n <= cells.len() && cost(self.kind(), h, n) <= self.free()
        &&& forall |i: int| 0 <= i < n ==> !self.unsuitable(h, #[trigger] cells[i])
        &&& if n == cells.len() { r == Ok::<(), ModeFault>(()) }
            else if self.unsuitable(h, cells[n]) { r == Err::<(), ModeFault>(ModeFault::Byte) }
            else { r == Err::<(), ModeFault>(MEMORY) && self.free() < cost(self.kind(), h, n + 1) }
    }

    pub open spec fn appended(&self, next: &Self, h: int, cells: Seq<u64>, r: Result<(), ModeFault>) -> bool {
        exists |n: int| #[trigger] self.stopped(h, cells, n, r) && self.paid(next, h, n)
            && self.edited(next, h, self.words()[h]@ + cells.take(n))
    }

    /// runtime.o64 shorten with refund_cut. The refund is zero in mode 3,
    /// one byte per stream cell and eight per word cell elsewhere.
    pub open spec fn cut_effect(&self, next: &Self, h: int, keep: int, ok: bool) -> bool {
        let len = self.words()[h]@.len();
        &&& ok == (keep <= len)
        &&& !ok ==> *next == *self
        &&& ok ==> {
            &&& self.edited(next, h, self.words()[h]@.take(keep))
            &&& next.free() == self.free()
                + (if self.kind() == 3 { 0 } else { cost(self.kind(), h, len - keep) })
            &&& next.active() + len == self.active() + keep
            &&& next.high() == self.high()
        }
    }

    pub open spec fn text_effect(&self, next: &Self, bytes: Seq<u8>, r: Result<usize, HeapFault>) -> bool {
        if 8 * bytes.len() > self.free() {
            r == Err::<usize, HeapFault>(HeapFault::Cells) && *next == *self
        } else if self.size() > HANDLE_LIMIT {
            &&& r == Err::<usize, HeapFault>(HeapFault::Handles)
            &&& next.words() == self.words() && next.kind() == self.kind()
            &&& next.free() + 8 * bytes.len() == self.free()
            &&& next.active() == self.active() && next.high() == self.high()
        } else {
            &&& r == Ok::<usize, HeapFault>(self.size() as usize)
            &&& self.opened(next, Seq::new(bytes.len(), |i: int| bytes[i] as u64))
            &&& self.paid(next, self.size() as int, bytes.len() as int)
        }
    }

    pub open spec fn slice_effect(&self, next: &Self, src: int, start: u64, count: u64, r: Result<usize, ModeFault>) -> bool {
        let source = self.words()[src]@;
        let cells = source.subrange(start as int, start + count);
        if start + count > source.len() {
            r == Err::<usize, ModeFault>(ModeFault::Buffer(BufferFault::Heap(HeapFault::Range))) && *next == *self
        } else if self.size() > HANDLE_LIMIT {
            r == Err::<usize, ModeFault>(ModeFault::Buffer(BufferFault::Heap(HeapFault::Handles))) && *next == *self
        } else {
            exists |n: int, q: Result<(), ModeFault>| #[trigger] self.stopped(self.size() as int, cells, n, q)
                && self.opened(next, cells.take(n)) && self.paid(next, self.size() as int, n)
                && r == match q { Ok(()) => Ok(self.size() as usize), Err(e) => Err(e) }
        }
    }

    proof fn preserve(&self, next: &Self, i: int)
        requires self.valid(), self.handle(i),
            self.edited(next, i, next.words()[i]@),
            next.active() + self.words()[i]@.len() == self.active() + next.words()[i]@.len(),
            next.free() + cost(self.kind(), i, next.words()[i]@.len() as int)
                <= self.free() + cost(self.kind(), i, self.words()[i]@.len() as int),
            next.active() <= next.high() <= MEMORY_BYTES || next.high() == next.active(),
            streamed(self.kind(), i) ==> forall |j: int| 0 <= j < next.words()[i]@.len()
                ==> #[trigger] next.words()[i]@[j] <= 255,
        ensures next.valid(),
            self.balanced() && next.free() + cost(self.kind(), i, next.words()[i]@.len() as int)
                == self.free() + cost(self.kind(), i, self.words()[i]@.len() as int) ==> next.balanced(),
    {
        moved(self.kind(), self.words(), next.words(), i, self.size());
        held_bounds(self.kind(), next.words(), 0, next.size());
        assert(next.words()[0] == self.words()[0]);
        assert forall |h: int, j: int| 0 <= h < next.size() && streamed(next.kind(), h)
            && 0 <= j < next.words()[h]@.len() implies #[trigger] next.words()[h]@[j] <= 255 by {
            if h != i { assert(next.words()[h] == self.words()[h]); }
        }
    }
}

pub open spec fn refused(e: HeapFault) -> ModeFault { ModeFault::Buffer(BufferFault::Heap(e)) }

pub open spec fn issued(r: Result<usize, ModeFault>) -> ModeResult {
    match r {
        Ok(i) => Ok(Some(ReplayWord { value: i as u64, origin: None })),
        Err(e) => Err(e),
    }
}

pub open spec fn done(r: Result<(), ModeFault>) -> ModeResult {
    match r { Ok(()) => Ok(None), Err(e) => Err(e) }
}

pub open spec fn wrap(r: BufferResult) -> ModeResult {
    match r { Ok(v) => Ok(v), Err(e) => Err(ModeFault::Buffer(e)) }
}

/// The counterpart of buffer_effect after the same argument collection.
pub open spec fn mode_effect(kind: Kind, bytes: Seq<u8>, h: &ModeHeap, next: &ModeHeap,
    args: Seq<ReplayWord>, r: ModeResult) -> bool {
    match kind {
        Kind::Text { start, end } => if start <= end <= bytes.len() {
            exists |a: Result<usize, HeapFault>| #[trigger] h.text_effect(next, bytes.subrange(start as int, end as int), a)
                && r == issued(match a { Ok(i) => Ok(i), Err(e) => Err(refused(e)) })
        } else { *next == *h && r == Err::<Option<ReplayWord>, ModeFault>(ModeFault::Buffer(BufferFault::Text)) },
        Kind::Op(12) => exists |a: Result<usize, HeapFault>| #[trigger] h.text_effect(next, Seq::empty(), a)
            && r == issued(match a { Ok(i) => Ok(i), Err(e) => Err(refused(e)) }),
        Kind::Op(op) => op_effect(op, h, next, args[0].value,
            if args.len() > 1 { args[1].value } else { 0 },
            if args.len() > 2 { args[2].value } else { 0 }, r),
        _ => false,
    }
}

/// Handle first, then the operand that must fit a host index, then the
/// operation. Each runtime check refuses before anything is charged.
pub open spec fn op_effect(op: usize, h: &ModeHeap, next: &ModeHeap, x: u64, y: u64, value: u64,
    r: ModeResult) -> bool {
    let failed = |e: ModeFault| *next == *h && r == Err::<Option<ReplayWord>, ModeFault>(e);
    let dst = x as int;
    let cells = h.words()[dst]@;
    if x > usize::MAX {
        failed(ModeFault::Buffer(BufferFault::Index))
    } else if !h.handle(dst) {
        failed(ModeFault::Buffer(BufferFault::Handle(x)))
    } else if matches!(op, 14 | 15 | 18) && y > usize::MAX {
        failed(ModeFault::Buffer(BufferFault::Index))
    } else {
        match op {
            13 => *next == *h && r == wrap(returned(cells.len() as u64)),
            14 => if y < cells.len() { *next == *h && r == wrap(returned(cells[y as int])) }
                else { failed(ModeFault::Buffer(BufferFault::Get)) },
            15 => if y >= cells.len() { failed(ModeFault::Buffer(BufferFault::Put)) }
                else if h.unsuitable(dst, value) { failed(ModeFault::Byte) }
                else {
                    &&& h.edited(next, dst, cells.update(y as int, value))
                    &&& h.paid(next, dst, 0) && r == done(Ok(()))
                },
            16 => exists |q| #[trigger] h.appended(next, dst, seq![y], q) && r == done(q),
            17 => if streamed(h.kind(), y as int) && !streamed(h.kind(), dst) { failed(ModeFault::Source) }
                else {
                    exists |q| #[trigger] h.appended(next, dst, h.words()[y as int]@, q) && r == done(q)
                },
            18 => {
                &&& h.cut_effect(next, dst, y as int, r.is_ok())
                &&& r == if r.is_ok() { done(Ok(())) } else { Err(ModeFault::Buffer(BufferFault::Cut)) }
            },
            19 => exists |a| #[trigger] h.slice_effect(next, dst, y, value, a) && r == issued(a),
            20 => *next == *h && r == wrap(returned(if cells == h.words()[y as int]@ { 1 } else { 0 })),
            21 => exists |q| #[trigger] h.appended(next, dst, digits(y), q) && r == done(q),
            _ => false,
        }
    }
}

pub open spec fn digits(n: u64) -> Seq<u64> {
    let d = crate::business_render::decimal(n);
    Seq::new(d.len(), |i: int| d[i] as u64)
}
}

/// State of runtime.o64 launch before either input is read.
#[cfg_attr(verus_keep_ghost, verus_spec(h =>
    ensures h.valid(), h.kind() == mode, h.free() == MEMORY_BYTES,
        h.active() == 0, h.high() == 0, mode != 3 ==> h.balanced(),
        h.size() == if mode == 3 { 4nat } else { 6nat },
        forall |i: int| 0 <= i < h.size() ==> #[trigger] h.words()[i]@ == Seq::<u64>::empty(),
))]
pub fn launch_heap(mode: u64) -> ModeHeap {
    #[cfg(verus_keep_ghost)]
    proof! { byte_units(); reveal_with_fuel(held, 1); reveal_with_fuel(cell_sum, 1); }
    let count: usize = if mode == 3 { 4 } else { 6 };
    let mut buffers: Vec<Vec<u64>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant buffers.len() <= count <= 6,
            forall |i: int| 0 <= i < buffers.len() ==> #[trigger] buffers@[i]@ == Seq::<u64>::empty(),
            held(mode, buffers@, buffers@.len()) == 0, cell_sum(buffers@, buffers@.len()) == 0,
        decreases count - buffers.len(),
    ))]
    while buffers.len() < count {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = buffers@; }
        buffers.push(Vec::new());
        #[cfg(verus_keep_ghost)]
        proof! { moved(mode, before, buffers@, -1, before.len()); }
    }
    ModeHeap { mode, buffers, left: MEMORY_BYTES, live: 0, peak: 0 }
}

impl ModeHeap {
    #[cfg_attr(verus_keep_ghost, verus_spec(b => ensures b@ == self.words()))]
    pub fn buffers(&self) -> &[Vec<u64>] {
        &self.buffers
    }

    /// Live cells, their peak and the bytes debited so far.
    #[cfg_attr(verus_keep_ghost, verus_spec(c =>
        requires self.valid(),
        ensures c == (self.active(), self.high(), (MEMORY_BYTES - self.free()) as usize),
    ))]
    pub fn counters(&self) -> (usize, usize, usize) {
        #[cfg(verus_keep_ghost)]
        proof! { held_bounds(self.mode, self.buffers@, 0, self.buffers@.len()); }
        (self.live, self.peak, MEMORY_BYTES - self.left)
    }

    /// One iteration of runtime.o64 append on a handle checked by the caller.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).handle(dst as int),
        ensures final(self).valid(), old(self).balanced() ==> final(self).balanced(),
            old(self).unsuitable(dst as int, x) ==> r == Err::<(), ModeFault>(ModeFault::Byte),
            !old(self).unsuitable(dst as int, x) ==> r.is_ok() == (cost(old(self).kind(), dst as int, 1) <= old(self).free()),
            !old(self).unsuitable(dst as int, x) && r.is_err() ==> r == Err::<(), ModeFault>(MEMORY),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> old(self).paid(final(self), dst as int, 1)
                && old(self).edited(final(self), dst as int, old(self).words()[dst as int]@.push(x)),
    ))]
    fn append(&mut self, dst: usize, x: u64) -> Result<(), ModeFault> {
        #[cfg(verus_keep_ghost)]
        proof! { byte_units(); }
        let stream = is_stream(self.mode, dst as u64);
        if stream && x > 255 { return Err(ModeFault::Byte); }
        let price = if stream { 1 } else { WORD_BYTES };
        if self.left < price { return Err(MEMORY); }
        #[cfg(verus_keep_ghost)]
        proof! { held_bounds(self.mode, self.buffers@, 0, self.buffers@.len()); }
        self.left -= price;
        self.buffers[dst].push(x);
        self.live += 1;
        self.peak = self.peak.max(self.live);
        #[cfg(verus_keep_ghost)]
        proof! { old(self).preserve(self, dst as int); }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).handle(dst as int),
        ensures final(self).valid(), old(self).balanced() ==> final(self).balanced(),
            old(self).appended(final(self), dst as int, cells@, r),
    ))]
    fn append_cells(&mut self, dst: usize, cells: &[u64]) -> Result<(), ModeFault> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(self.words()[dst as int]@, self.words()[dst as int]@ + cells@.take(0))); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= cells.len(), old(self).valid(), old(self).handle(dst as int),
                self.valid(), old(self).balanced() ==> self.balanced(),
                forall |j: int| 0 <= j < i ==> !old(self).unsuitable(dst as int, #[trigger] cells@[j]),
                old(self).paid(self, dst as int, i as int),
                old(self).edited(self, dst as int, old(self).words()[dst as int]@ + cells@.take(i as int)),
            decreases cells.len() - i,
        ))]
        while i < cells.len() {
            if let Err(e) = self.append(dst, cells[i]) {
                #[cfg(verus_keep_ghost)]
                proof! { assert(old(self).stopped(dst as int, cells@, i as int, Err(e))); }
                return Err(e);
            }
            i += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(self.words()[dst as int]@,
                    old(self).words()[dst as int]@ + cells@.take(i as int)));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(old(self).stopped(dst as int, cells@, i as int, Ok(()))); }
        Ok(())
    }

    /// The caller has already checked the handle limit.
    #[cfg_attr(verus_keep_ghost, verus_spec(index =>
        requires old(self).valid(), old(self).size() <= HANDLE_LIMIT,
        ensures index == old(self).size(), final(self).valid(),
            old(self).balanced() ==> final(self).balanced(),
            old(self).opened(final(self), Seq::empty()),
            old(self).paid(final(self), index as int, 0),
    ))]
    fn fresh(&mut self) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! { byte_units(); }
        let index = self.buffers.len();
        self.buffers.push(Vec::new());
        #[cfg(verus_keep_ghost)]
        proof! {
            moved(self.mode, old(self).words(), self.words(), -1, index as nat);
            assert(self.words()[0] == old(self).words()[0]);
            assert forall |h: int, j: int| 0 <= h < self.size() && streamed(self.kind(), h)
                && 0 <= j < self.words()[h]@.len() implies #[trigger] self.words()[h]@[j] <= 255 by {
                assert(self.words()[h] == old(self).words()[h]);
            }
        }
        index
    }

    /// read_into for the source or the pinned table. The whole input is
    /// charged before it is copied into its empty word buffer.
    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(),
        ensures final(self).valid(), old(self).balanced() ==> final(self).balanced(),
            ok == ((dst == 1 || dst == 2) && old(self).words()[dst as int]@.len() == 0
                && 8 * bytes@.len() <= old(self).free()),
            !ok ==> *final(self) == *old(self),
            ok ==> old(self).paid(final(self), dst as int, bytes@.len() as int)
                && old(self).edited(final(self), dst as int,
                    Seq::new(bytes@.len(), |i: int| bytes@[i] as u64)),
    ))]
    pub fn load(&mut self, dst: usize, bytes: &[u8]) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! { byte_units(); }
        if !matches!(dst, 1 | 2) || self.buffers[dst].len() != 0
            || self.left / WORD_BYTES < bytes.len() { return false; }
        let cells = widen(bytes);
        let r = self.append_cells(dst, &cells);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = choose |n: int| #[trigger] old(self).stopped(dst as int, cells@, n, r)
                && old(self).paid(self, dst as int, n)
                && old(self).edited(self, dst as int, old(self).words()[dst as int]@ + cells@.take(n));
            assert(n == cells@.len());
            assert(ext_equal(old(self).words()[dst as int]@ + cells@.take(n), cells@));
        }
        r.is_ok()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), old(self).text_effect(final(self), bytes@, r),
            old(self).balanced() && r != Err::<usize, HeapFault>(HeapFault::Handles) ==> final(self).balanced(),
    ))]
    fn text(&mut self, bytes: &[u8]) -> Result<usize, HeapFault> {
        #[cfg(verus_keep_ghost)]
        proof! { byte_units(); }
        if self.left / WORD_BYTES < bytes.len() { return Err(HeapFault::Cells); }
        if !room_for_handle(self.buffers.len()) {
            self.left -= bytes.len() * WORD_BYTES;
            return Err(HeapFault::Handles);
        }
        let cells = widen(bytes);
        let index = self.fresh();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost middle = *self; }
        let _r = self.append_cells(index, &cells);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = choose |n: int| #[trigger] middle.stopped(index as int, cells@, n, _r)
                && middle.paid(self, index as int, n)
                && middle.edited(self, index as int, middle.words()[index as int]@ + cells@.take(n));
            assert(n == cells@.len());
            assert(ext_equal(middle.words()[index as int]@ + cells@.take(n), cells@));
            assert forall |j: int| 0 <= j < old(self).size() implies
                #[trigger] self.words()[j] == old(self).words()[j] by {
                assert(middle.words()[j] == old(self).words()[j]);
            }
        }
        Ok(index)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).handle(src as int),
        ensures final(self).valid(), old(self).balanced() ==> final(self).balanced(),
            old(self).slice_effect(final(self), src as int, start, count, r),
    ))]
    fn slice(&mut self, src: usize, start: u64, count: u64) -> Result<usize, ModeFault> {
        #[cfg(verus_keep_ghost)]
        proof! { byte_units(); }
        let Some(end) = slice_end(self.buffers[src].len(), start, count) else {
            return Err(ModeFault::Buffer(BufferFault::Heap(HeapFault::Range)));
        };
        if !room_for_handle(self.buffers.len()) {
            return Err(ModeFault::Buffer(BufferFault::Heap(HeapFault::Handles)));
        }
        let mut cells = Vec::new();
        cells.extend_from_slice(&self.buffers[src][start as usize..end]);
        let index = self.fresh();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost middle = *self; }
        let r = self.append_cells(index, &cells);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(cells@, old(self).words()[src as int]@.subrange(start as int, start + count)));
            let n = choose |n: int| #[trigger] middle.stopped(index as int, cells@, n, r)
                && middle.paid(self, index as int, n)
                && middle.edited(self, index as int, middle.words()[index as int]@ + cells@.take(n));
            assert(ext_equal(middle.words()[index as int]@ + cells@.take(n), cells@.take(n)));
            assert(old(self).stopped(index as int, cells@, n, r));
            assert forall |j: int| 0 <= j < old(self).size() implies
                #[trigger] self.words()[j] == old(self).words()[j] by {
                assert(middle.words()[j] == old(self).words()[j]);
            }
        }
        match r { Ok(()) => Ok(index), Err(e) => Err(e) }
    }

    /// The mode-aware counterpart of ReplayHeap::cut.
    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(), old(self).handle(dst as int),
        ensures final(self).valid(), old(self).balanced() ==> final(self).balanced(),
            old(self).cut_effect(final(self), dst as int, keep as int, ok),
    ))]
    pub fn cut(&mut self, dst: usize, keep: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! { byte_units(); }
        #[cfg(verus_keep_ghost)]
        proof! { held_bounds(self.mode, self.buffers@, dst as int, self.buffers@.len()); }
        let n = self.buffers[dst].len();
        let Some((removed, refund)) = cut_cells(self.mode, dst as u64, n, keep) else {
            return false;
        };
        self.buffers[dst].truncate(keep);
        self.live -= removed;
        self.left += refund;
        #[cfg(verus_keep_ghost)]
        proof! { old(self).preserve(self, dst as int); }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).handle(dst as int), pos < old(self).words()[dst as int]@.len(),
        ensures final(self).valid(), old(self).balanced() ==> final(self).balanced(),
            r.is_ok() == !old(self).unsuitable(dst as int, x),
            r.is_err() ==> *final(self) == *old(self) && r == Err::<(), ModeFault>(ModeFault::Byte),
            r.is_ok() ==> old(self).paid(final(self), dst as int, 0)
                && old(self).edited(final(self), dst as int, old(self).words()[dst as int]@.update(pos as int, x)),
    ))]
    fn put(&mut self, dst: usize, pos: usize, x: u64) -> Result<(), ModeFault> {
        if is_stream(self.mode, dst as u64) && x > 255 { return Err(ModeFault::Byte); }
        self.buffers[dst][pos] = x;
        #[cfg(verus_keep_ghost)]
        proof! { old(self).preserve(self, dst as int); }
        Ok(())
    }

    /// Run a buffer instruction on operands collected by data_step.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), buffer_kind(kind), args.len() <= 4,
            args.len() == data_cost(kind, PRIMITIVES@).unwrap().0,
            matches!(kind, Kind::Op(17 | 20)) ==> old(self).handle(args@[1].value as int),
        ensures final(self).valid(), mode_effect(kind, bytes@, old(self), final(self), args@, r),
            old(self).balanced() && r != Err::<Option<ReplayWord>, ModeFault>(refused(HeapFault::Handles))
                ==> final(self).balanced(),
    ))]
    pub fn apply(&mut self, kind: Kind, bytes: &[u8], args: &[ReplayWord]) -> ModeResult {
        #[cfg(verus_keep_ghost)]
        proof! { byte_units(); }
        #[cfg(verus_keep_ghost)]
        proof! { buffer_arity(kind); }
        let op = match kind {
            Kind::Text { start, end } => {
                if start > end || end > bytes.len() { return Err(ModeFault::Buffer(BufferFault::Text)); }
                return issue(match self.text(&bytes[start..end]) {
                    Ok(i) => Ok(i),
                    Err(e) => Err(ModeFault::Buffer(BufferFault::Heap(e))),
                });
            }
            Kind::Op(12) => {
                let empty: &[u8] = &[];
                #[cfg(verus_keep_ghost)]
                proof! { assert(ext_equal(empty@, Seq::empty())); }
                return issue(match self.text(empty) {
                    Ok(i) => Ok(i),
                    Err(e) => Err(ModeFault::Buffer(BufferFault::Heap(e))),
                });
            }
            Kind::Op(op) => op,
            _ => return Err(ModeFault::Buffer(BufferFault::Text)),
        };
        let x = args[0].value;
        if x > usize::MAX as u64 { return Err(ModeFault::Buffer(BufferFault::Index)); }
        let dst = x as usize;
        if !crate::audit_rules::valid_handle(dst, self.buffers.len()) {
            return Err(ModeFault::Buffer(BufferFault::Handle(x)));
        }
        if op == 13 { return Ok(Some(literal(self.buffers[dst].len() as u64))); }
        let y = args[1].value;
        if matches!(op, 14 | 15 | 18) && y > usize::MAX as u64 {
            return Err(ModeFault::Buffer(BufferFault::Index));
        }
        let r = match op {
            14 => {
                let pos = y as usize;
                if pos >= self.buffers[dst].len() { return Err(ModeFault::Buffer(BufferFault::Get)); }
                return Ok(Some(literal(self.buffers[dst][pos])));
            }
            15 => {
                if y as usize >= self.buffers[dst].len() { return Err(ModeFault::Buffer(BufferFault::Put)); }
                self.put(dst, y as usize, args[2].value)
            }
            16 => {
                let one = [y];
                #[cfg(verus_keep_ghost)]
                proof! { assert(ext_equal(one@, seq![y])); }
                self.append_cells(dst, &one)
            }
            17 => {
                if is_stream(self.mode, y) && !is_stream(self.mode, x) { return Err(ModeFault::Source); }
                let mut cells = Vec::new();
                cells.extend_from_slice(&self.buffers[y as usize]);
                #[cfg(verus_keep_ghost)]
                proof! { assert(ext_equal(cells@, self.words()[y as int]@)); }
                self.append_cells(dst, &cells)
            }
            18 => if self.cut(dst, y as usize) { Ok(()) } else { Err(ModeFault::Buffer(BufferFault::Cut)) },
            19 => return issue(self.slice(dst, y, args[2].value)),
            20 => {
                let same = same_cells(&self.buffers[dst], &self.buffers[y as usize]);
                return Ok(Some(literal(if same { 1 } else { 0 })));
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(op == 21); }
                let mut text = Vec::new();
                crate::business_render::write_decimal(&mut text, y);
                let cells = widen(&text);
                #[cfg(verus_keep_ghost)]
                proof! { assert(ext_equal(cells@, digits(y))); }
                self.append_cells(dst, &cells)
            }
        };
        match r { Ok(()) => Ok(None), Err(e) => Err(e) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == issued(a)))]
fn issue(a: Result<usize, ModeFault>) -> ModeResult {
    match a {
        Ok(i) => Ok(Some(literal(i as u64))),
        Err(e) => Err(e),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(cells =>
    ensures cells@ == Seq::new(bytes@.len(), |i: int| bytes@[i] as u64),
))]
fn widen(bytes: &[u8]) -> Vec<u64> {
    let mut cells = Vec::with_capacity(bytes.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant cells.len() <= bytes.len(),
            forall |j: int| 0 <= j < cells.len() ==> #[trigger] cells@[j] == bytes@[j] as u64,
        decreases bytes.len() - cells.len(),
    ))]
    while cells.len() < bytes.len() {
        cells.push(bytes[cells.len()] as u64);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(cells@, Seq::new(bytes@.len(), |i: int| bytes@[i] as u64))); }
    cells
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn same_contents(r: &ReplayHeap, m: &ModeHeap) -> bool {
    r.words().len() == m.size()
        && forall |i: int| 0 <= i < m.size() ==> (#[trigger] m.words()[i])@ == r.words()[i]@
}

/// Same contents and the same value in every counter. ReplayHeap counts
/// used cells upwards and the runtime counts free bytes downwards.
pub open spec fn self_match(r: &ReplayHeap, m: &ModeHeap) -> bool {
    &&& m.kind() == 3 && same_contents(r, m)
    &&& 8 * r.used() + m.free() == MEMORY_BYTES
    &&& m.active() == r.active() && m.high() == r.high()
}

/// The runtime has debited at most what ReplayHeap has.
pub open spec fn covered(r: &ReplayHeap, m: &ModeHeap) -> bool {
    same_contents(r, m) && MEMORY_BYTES - m.free() <= 8 * r.used()
}

// A prefix has one normal form on both sides of the comparison.
proof fn prefixes(kind: Kind, cells: Seq<u64>, args: Seq<ReplayWord>)
    requires buffer_kind(kind), args.len() == data_cost(kind, PRIMITIVES@).unwrap().0,
    ensures
        kind == Kind::Op(16) ==> cells + seq![args[1].value].take(1) == cells.push(args[1].value)
            && cells + seq![args[1].value].take(0) == cells,
        kind == Kind::Op(19) ==> forall |n: int| 0 <= n <= args[2].value
            && args[1].value + args[2].value <= cells.len() ==>
            #[trigger] cells.subrange(args[1].value as int, args[1].value + args[2].value).take(n)
                == cells.subrange(args[1].value as int, args[1].value + n),
        kind == Kind::Op(21) ==> forall |n: int| 0 <= n <= digits(args[1].value).len() ==>
            #[trigger] digits(args[1].value).take(n)
                == Seq::new(n as nat, |i: int| crate::business_render::decimal(args[1].value)[i] as u64),
{
    buffer_arity(kind);
    match kind {
        Kind::Op(16) => {
            let one = seq![args[1].value];
            assert(ext_equal(cells + one.take(1), cells.push(args[1].value)));
            assert(ext_equal(cells + one.take(0), cells));
        },
        Kind::Op(19) => {
            let (y, count) = (args[1].value as int, args[2].value as int);
            assert forall |n: int| 0 <= n <= count && y + count <= cells.len() implies
                #[trigger] cells.subrange(y, y + count).take(n) == cells.subrange(y, y + n) by {
                assert(ext_equal(cells.subrange(y, y + count).take(n), cells.subrange(y, y + n)));
            }
        },
        Kind::Op(21) => {
            let y = args[1].value;
            let text = crate::business_render::decimal(y);
            assert forall |n: int| 0 <= n <= digits(y).len() implies
                #[trigger] digits(y).take(n) == Seq::new(n as nat, |i: int| text[i] as u64) by {
                assert(ext_equal(digits(y).take(n), Seq::new(n as nat, |i: int| text[i] as u64)));
            }
        },
        _ => {},
    }
}

/// In mode 3 a buffer instruction cannot tell the two heaps apart, on
/// success and on every failure including a partly written append.
pub proof fn self_step(kind: Kind, bytes: Seq<u8>, r: &ReplayHeap, r2: &ReplayHeap,
    m: &ModeHeap, m2: &ModeHeap, args: Seq<ReplayWord>, a: BufferResult, b: ModeResult)
    requires r.valid(), m.valid(), self_match(r, m), buffer_kind(kind),
        args.len() == data_cost(kind, PRIMITIVES@).unwrap().0,
        matches!(kind, Kind::Op(17 | 20)) ==> m.handle(args[1].value as int),
        buffer_effect(kind, bytes, r, r2, args, a), mode_effect(kind, bytes, m, m2, args, b),
    ensures b == wrap(a), self_match(r2, m2),
{
    byte_units();
    buffer_arity(kind);
    if args.len() > 0 && args[0].value <= usize::MAX && m.handle(args[0].value as int) {
        prefixes(kind, m.words()[args[0].value as int]@, args);
    }
}

/// In every mode, what ReplayHeap affords the runtime affords as well. The
/// result and the contents agree unless a stream refuses the value itself.
pub proof fn covered_step(kind: Kind, bytes: Seq<u8>, r: &ReplayHeap, r2: &ReplayHeap,
    m: &ModeHeap, m2: &ModeHeap, args: Seq<ReplayWord>, a: BufferResult, b: ModeResult)
    requires r.valid(), m.valid(), covered(r, m), buffer_kind(kind), a.is_ok(),
        args.len() == data_cost(kind, PRIMITIVES@).unwrap().0,
        matches!(kind, Kind::Op(17 | 20)) ==> m.handle(args[1].value as int),
        buffer_effect(kind, bytes, r, r2, args, a), mode_effect(kind, bytes, m, m2, args, b),
    ensures b == wrap(a) && covered(r2, m2)
        || m.kind() != 3 && (b == Err::<Option<ReplayWord>, ModeFault>(ModeFault::Byte)
            || b == Err::<Option<ReplayWord>, ModeFault>(ModeFault::Source)),
{
    byte_units();
    buffer_arity(kind);
    if args.len() > 0 && args[0].value <= usize::MAX && m.handle(args[0].value as int) {
        prefixes(kind, m.words()[args[0].value as int]@, args);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// The native ordinary entry already has these six buffers. Give those
/// same words their initial proof counters.
pub(crate) proof fn ordinary_entry_heap(buffers: Vec<Vec<u64>>, free: usize) -> (h: ModeHeap)
    requires buffers@.len() == 6,
        buffers@[0]@.len() == 0 && buffers@[3]@.len() == 0
            && buffers@[4]@.len() == 0 && buffers@[5]@.len() == 0,
        free + 8 * (buffers@[1]@.len() + buffers@[2]@.len()) == 256_000_000,
    ensures h.kind() == 0 && h.valid() && h.balanced(),
        h.words() == buffers@ && h.free() == free,
        h.active() == buffers@[1]@.len() + buffers@[2]@.len() <= 32_000_000,
{
    byte_units();
    let n = buffers@[1]@.len() + buffers@[2]@.len();
    assert(cell_sum(buffers@, 6) == n) by { reveal_with_fuel(cell_sum, 7); }
    assert(held(0, buffers@, 6) == 8 * n) by { reveal_with_fuel(held, 7); }
    assert forall |k: int, i: int| 0 <= k < 6 && streamed(0, k) && 0 <= i < buffers@[k]@.len()
        implies #[trigger] buffers@[k]@[i] <= 255 by {
        assert(k == 4 || k == 5);
    }
    ModeHeap { mode: 0, buffers, left: free, live: n as usize, peak: n as usize }
}

impl ModeHeap {
    pub closed spec fn store(&self) -> Vec<Vec<u64>> { self.buffers }

    // Reconstruct counters for the ordinary receiver's completed allocation.
    proof fn ordinary_open_words(&self, buffers: Vec<Vec<u64>>, free: usize,
        cells: Seq<u64>) -> (next: ModeHeap)
        requires self.valid(), self.balanced(), self.kind() == 0, 6 <= self.size() <= HANDLE_LIMIT,
            self.active() + cells.len() <= 32_000_000,
            free + 8 * cells.len() == self.free(), buffers@.len() == self.size() + 1,
            buffers@[self.size() as int]@ == cells,
            forall |i: int| 0 <= i < self.size() ==> #[trigger] buffers@[i] == self.words()[i],
        ensures next.valid(), next.balanced(), next.kind() == 0,
            next.words() == buffers@ && next.free() == free,
            self.opened(&next, cells) && self.paid(&next, self.size() as int, cells.len() as int),
    {
        byte_units();
        let live = (self.active() + cells.len()) as usize;
        let peak = if live > self.high() { live } else { self.high() };
        let next = ModeHeap { mode: 0, buffers, left: free, live, peak };
        assert(self.opened(&next, cells));
        assert(self.paid(&next, self.size() as int, cells.len() as int));
        self.preserve_open(&next, cells);
        next
    }

    // The source range is the one consumed by the native receiver.
    pub(crate) proof fn ordinary_slice_heap(&self, buffers: Vec<Vec<u64>>, free: usize,
        src: usize, start: u64, count: u64) -> (next: ModeHeap)
        requires self.valid(), self.balanced(), self.kind() == 0, 6 <= self.size() <= HANDLE_LIMIT,
            self.handle(src as int), start + count <= self.words()[src as int]@.len(),
            self.active() + count <= 32_000_000,
            free + 8 * count == self.free(), buffers@.len() == self.size() + 1,
            buffers@[self.size() as int]@ == self.words()[src as int]@.subrange(start as int, start + count),
            forall |i: int| 0 <= i < self.size() ==> #[trigger] buffers@[i] == self.words()[i],
        ensures next.valid(), next.balanced(), next.kind() == 0,
            next.words() == buffers@ && next.free() == free,
            next.active() == self.active() + count,
            self.slice_effect(&next, src as int, start, count, Ok(self.size() as usize)),
    {
        byte_units();
        let cells = self.words()[src as int]@.subrange(start as int, start + count);
        let next = self.ordinary_open_words(buffers, free, cells);
        assert(cells.take(count as int) =~= cells);
        assert(self.stopped(self.size() as int, cells, count as int, Ok(())));
        assert(self.slice_effect(&next, src as int, start, count, Ok(self.size() as usize)));
        next
    }

    // Only the proof counters are reconstructed. The new words are the
    // receiver's own allocation, after the successful literal write.
    pub(crate) proof fn ordinary_text_heap(&self, buffers: Vec<Vec<u64>>, free: usize,
        bytes: Seq<u8>) -> (next: ModeHeap)
        requires self.valid(), self.balanced(), self.kind() == 0, 6 <= self.size() <= HANDLE_LIMIT,
            self.active() + bytes.len() <= 32_000_000,
            free + 8 * bytes.len() == self.free(), buffers@.len() == self.size() + 1,
            buffers@[self.size() as int]@ == Seq::new(bytes.len(), |i: int| bytes[i] as u64),
            forall |i: int| 0 <= i < self.size() ==> #[trigger] buffers@[i] == self.words()[i],
        ensures next.valid(), next.balanced(), next.kind() == 0,
            next.words() == buffers@ && next.free() == free,
            next.active() == self.active() + bytes.len(),
            self.text_effect(&next, bytes, Ok(self.size() as usize)),
    {
        let cells = Seq::new(bytes.len(), |i: int| bytes[i] as u64);
        self.ordinary_open_words(buffers, free, cells)
    }

    pub proof fn stored(&self)
        ensures self.store()@ == self.words(),
    {}

    // Reconstruct the counters from the receiver after a successful append.
    pub(crate) proof fn ordinary_append_heap(&self, buffers: Vec<Vec<u64>>,
        free: usize, destination: int, cells: Seq<u64>) -> (next: ModeHeap)
        requires self.valid(), self.balanced(), self.kind() == 0, self.handle(destination),
            !streamed(self.kind(), destination),
            self.active() + cells.len() <= 32_000_000,
            buffers@.len() == self.size(), free + 8*cells.len() == self.free(),
            buffers@[destination]@ == self.words()[destination]@ + cells,
            forall |i: int| 0 <= i < self.size() && i != destination ==> #[trigger] buffers@[i] == self.words()[i],
        ensures next.valid(), next.balanced(), next.kind() == 0,
            next.words() == buffers@ && next.free() == free,
            next.active() == self.active() + cells.len(),
            self.appended(&next, destination, cells, Ok(())),
    {
        byte_units();
        let live = (self.active() + cells.len()) as usize;
        let peak = if live > self.high() { live } else { self.high() };
        let next = ModeHeap { mode: 0, buffers, left: free, live, peak };
        let n = cells.len() as int;
        assert(self.stopped(destination, cells, n, Ok(())));
        assert(self.paid(&next, destination, n));
        assert(cells.take(n) =~= cells);
        assert(self.edited(&next, destination, self.words()[destination]@ + cells.take(n)));
        assert(self.appended(&next, destination, cells, Ok(())));
        self.preserve_append(&next, destination, cells, Ok(()));
        next
    }

    pub(crate) proof fn ordinary_word_append_heap(&self, buffers: Vec<Vec<u64>>,
        free: usize, destination: int, word: u64) -> (next: ModeHeap)
        requires self.valid(), self.balanced(), self.kind() == 0, self.handle(destination),
            !streamed(self.kind(), destination),
            self.active() + 1 <= 32_000_000,
            buffers@.len() == self.size(), free + 8 == self.free(),
            buffers@[destination]@ == self.words()[destination]@.push(word),
            forall |i: int| 0 <= i < self.size() && i != destination ==> #[trigger] buffers@[i] == self.words()[i],
        ensures next.valid(), next.balanced(), next.kind() == 0,
            next.words() == buffers@ && next.free() == free,
            next.active() == self.active() + 1,
            self.appended(&next, destination, seq![word], Ok(())),
    {
        assert(self.words()[destination]@ + seq![word] =~= self.words()[destination]@.push(word));
        self.ordinary_append_heap(buffers, free, destination, seq![word])
    }

    // A new buffer lies above both streams.
    proof fn preserve_open(&self, next: &Self, cells: Seq<u64>)
        requires self.valid(), self.size() <= HANDLE_LIMIT, self.opened(next, cells),
            self.paid(next, self.size() as int, cells.len() as int),
        ensures next.valid(), self.balanced() ==> next.balanced(),
    {
        byte_units();
        moved(self.kind(), self.words(), next.words(), -1, self.size());
        held_bounds(self.kind(), next.words(), 0, next.size());
        assert(next.words()[0] == self.words()[0]);
        assert forall |h: int, j: int| 0 <= h < next.size() && streamed(next.kind(), h)
            && 0 <= j < next.words()[h]@.len() implies #[trigger] next.words()[h]@[j] <= 255 by {
            assert(next.words()[h] == self.words()[h]);
        }
    }

    // The memory word cannot exceed the total, so neither can the live size.
    proof fn preserve_append(&self, next: &Self, i: int, cells: Seq<u64>, r: Result<(), ModeFault>)
        requires self.valid(), self.handle(i), self.appended(next, i, cells, r),
        ensures next.valid(), self.balanced() ==> next.balanced(),
    {
        byte_units();
        let n = choose |n: int| #[trigger] self.stopped(i, cells, n, r) && self.paid(next, i, n)
            && self.edited(next, i, self.words()[i]@ + cells.take(n));
        held_bounds(self.kind(), self.words(), i, self.size());
        assert forall |j: int| 0 <= j < next.words()[i]@.len() && streamed(self.kind(), i)
            implies #[trigger] next.words()[i]@[j] <= 255 by {
            if j < self.words()[i]@.len() {
                assert(next.words()[i]@[j] == self.words()[i]@[j]);
            } else {
                assert(!self.unsuitable(i, cells[j - self.words()[i]@.len()]));
            }
        }
        self.preserve(next, i);
    }
}

/// The relation alone keeps the runtime invariant. Only a literal that has
/// paid and then finds no handle leaves the balance short.
pub proof fn mode_step_valid(kind: Kind, bytes: Seq<u8>, h: &ModeHeap, next: &ModeHeap,
    args: Seq<ReplayWord>, r: ModeResult)
    requires h.valid(), buffer_kind(kind), args.len() == data_cost(kind, PRIMITIVES@).unwrap().0,
        mode_effect(kind, bytes, h, next, args, r),
    ensures next.valid(), next.kind() == h.kind(),
        h.balanced() && r != Err::<Option<ReplayWord>, ModeFault>(refused(HeapFault::Handles))
            ==> next.balanced(),
{
    byte_units();
    buffer_arity(kind);
    match kind {
        Kind::Text { start, end } => {
            if start <= end <= bytes.len() {
                let s = bytes.subrange(start as int, end as int);
                if 8 * s.len() <= h.free() && h.size() <= HANDLE_LIMIT {
                    h.preserve_open(next, Seq::new(s.len(), |i: int| s[i] as u64));
                }
            }
        },
        Kind::Op(12) => {
            if h.size() <= HANDLE_LIMIT { h.preserve_open(next, Seq::new(0, |i: int| Seq::<u8>::empty()[i] as u64)); }
        },
        Kind::Op(op) => {
            let x = args[0].value;
            let d = x as int;
            let y = if args.len() > 1 { args[1].value } else { 0 };
            let value = if args.len() > 2 { args[2].value } else { 0 };
            if x <= usize::MAX && h.handle(d) {
                let cells = h.words()[d]@;
                if op == 15 && y < cells.len() && !h.unsuitable(d, value) {
                    h.preserve(next, d);
                } else if op == 16 {
                    let q = choose |q| #[trigger] h.appended(next, d, seq![y], q) && r == done(q);
                    h.preserve_append(next, d, seq![y], q);
                } else if op == 17 && !(streamed(h.kind(), y as int) && !streamed(h.kind(), d)) {
                    let more = h.words()[y as int]@;
                    let q = choose |q| #[trigger] h.appended(next, d, more, q) && r == done(q);
                    h.preserve_append(next, d, more, q);
                } else if op == 18 && y <= cells.len() {
                    h.preserve(next, d);
                } else if op == 19 && y + value <= cells.len() && h.size() <= HANDLE_LIMIT {
                    let part = cells.subrange(y as int, y + value);
                    let a = choose |a| #[trigger] h.slice_effect(next, d, y, value, a) && r == issued(a);
                    let (n, q) = choose |n: int, q: Result<(), ModeFault>| #[trigger] h.stopped(h.size() as int, part, n, q)
                        && h.opened(next, part.take(n)) && h.paid(next, h.size() as int, n)
                        && a == match q { Ok(()) => Ok(h.size() as usize), Err(e) => Err(e) };
                    h.preserve_open(next, part.take(n));
                } else if op == 21 {
                    let q = choose |q| #[trigger] h.appended(next, d, digits(y), q) && r == done(q);
                    h.preserve_append(next, d, digits(y), q);
                }
            }
        },
        _ => {},
    }
}

/// The constant is opaque outside this module.
pub proof fn memory_is_cells()
    ensures MEMORY == refused(HeapFault::Cells),
{
}
}
