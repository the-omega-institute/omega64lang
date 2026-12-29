//! Five selector functions around a counted loop return for every argument
//! that meets the stated condition. Three of them read handles from a table
//! and append those buffers to a target. The condition is about the state at
//! the call and names exactly the entries that the run reads.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{bit, calls, gave};
use super::leaf_loops_code::{board_code, group_code, plane_code, sum_word_code, sums_code};
use super::leaf_scalars::{at, binary_by, binary_of, bit_call, bit_value, branch, close, combine, enter, goes,
    inner, last, load, moved, neg_goes, one, result, right, store};
use super::leaf_walks::{counted, goes_walks, grown, grown_live, head_literal, head_local, joins_buffer, literal,
    read_cell, repeat, segment, stores, stores_walks, sum, sum_same, walks, walks_back, walks_goes, walks_on,
    walks_run, write_buffer, writes, written, yields_walks};
use super::replay_link::live;

verus! {
// Appending a list of buffers to one target.

/// The contents after the buffers s are appended to a in order. Each one is
/// read at its turn, so a source that is the target counts what it has
/// received by then.
pub(super) open spec fn poured(h: Seq<Seq<u64>>, a: u64, s: Seq<u64>) -> Seq<Seq<u64>>
    decreases s.len(),
{
    if s.len() == 0 { h } else {
        let g = poured(h, a, s.drop_last());
        g.update(a as int, g[a as int] + g[s.last() as int])
    }
}

/// The exact number of cells that this appends.
pub(super) open spec fn poured_cells(h: Seq<Seq<u64>>, a: u64, s: Seq<u64>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else {
        poured_cells(h, a, s.drop_last()) + poured(h, a, s.drop_last())[s.last() as int].len()
    }
}

/// The cells that source i adds at its turn.
pub(super) open spec fn poured_by(h: Seq<Seq<u64>>, a: u64, s: Seq<u64>) -> spec_fn(nat) -> nat {
    |i: nat| poured(h, a, s.take(i as int))[s[i as int] as int].len()
}

pub(super) proof fn poured_sum(h: Seq<Seq<u64>>, a: u64, s: Seq<u64>, n: nat)
    requires n <= s.len(),
    ensures sum(poured_by(h, a, s), n) == poured_cells(h, a, s.take(n as int)),
    decreases n,
{
    if n > 0 {
        poured_sum(h, a, s, (n - 1) as nat);
        assert(s.take(n as int).drop_last() =~= s.take(n - 1));
    }
}

/// The buffers s one after another, as they are in h.
pub(super) open spec fn joined_text(h: Seq<Seq<u64>>, s: Seq<u64>) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 { seq![] } else { joined_text(h, s.drop_last()) + h[s.last() as int] }
}

/// If the target is not among the sources, the appended text is the
/// sources joined, and its length is the sum of their lengths.
pub(super) proof fn poured_apart(h: Seq<Seq<u64>>, a: u64, s: Seq<u64>)
    requires held(h, a), forall |i: int| 0 <= i < s.len() ==> held(h, #[trigger] s[i]) && s[i] != a,
    ensures poured(h, a, s) == h.update(a as int, h[a as int] + joined_text(h, s)),
        poured_cells(h, a, s) == joined_text(h, s).len(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(h[a as int] + joined_text(h, s) =~= h[a as int]);
        assert(h.update(a as int, h[a as int]) =~= h);
    } else {
        let r = s.drop_last();
        assert forall |i: int| 0 <= i < r.len() implies held(h, #[trigger] r[i]) && r[i] != a by { assert(r[i] == s[i]); }
        poured_apart(h, a, r);
        assert(held(h, s[s.len() - 1]) && s[s.len() - 1] != a);
        let g = poured(h, a, r);
        assert(g[s.last() as int] == h[s.last() as int]);
        assert(g[a as int] + h[s.last() as int] =~= h[a as int] + joined_text(h, s));
        assert(poured(h, a, s) =~= h.update(a as int, h[a as int] + joined_text(h, s)));
    }
}

/// Appending leaves every other buffer alone and keeps what the target had.
pub(super) proof fn poured_keeps(h: Seq<Seq<u64>>, a: u64, s: Seq<u64>)
    requires s.len() > 0 ==> held(h, a),
    ensures ({
        let g = poured(h, a, s);
        &&& g.len() == h.len() && h[a as int].len() <= g[a as int].len()
        &&& forall |b: int| 0 <= b < h.len() && b != a ==> #[trigger] g[b] == h[b]
        &&& forall |k: int| 0 <= k < h[a as int].len() ==> #[trigger] g[a as int][k] == h[a as int][k]
    }),
    decreases s.len(),
{
    if s.len() > 0 { poured_keeps(h, a, s.drop_last()); }
}

/// p after the buffers s are appended to a.
spec fn filled(p: Plain, a: u64, s: Seq<u64>) -> Plain {
    Plain { h: poured(p.h, a, s), used: p.used + poured_cells(p.h, a, s), ..p }
}

proof fn filled_live(p: Plain, a: u64, s: Seq<u64>)
    requires s.len() > 0 ==> held(p.h, a),
    ensures filled(p, a, s).live() == p.live() + poured_cells(p.h, a, s),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = filled(p, a, s.drop_last());
        filled_live(p, a, s.drop_last());
        poured_keeps(p.h, a, s.drop_last());
        grown_live(r, a, r.h[s.last() as int]);
    }
}

/// The handles that a run reads from the table t at these positions.
pub(super) open spec fn sources(h: Seq<Seq<u64>>, t: u64, slots: Seq<u64>) -> Seq<u64> {
    Seq::new(slots.len(), |i: int| h[t as int][slots[i] as int])
}

/// What such a run needs at the call. The table has every position that is
/// read, and cat accepts the buffer found there. Nothing is asked of other
/// entries. Appending cannot break it: a buffer other than the target does
/// not change, the target keeps its old cells, and a stream that is its own
/// source is allowed. So the target may also be the table or a source.
pub(super) open spec fn supplied(h: Seq<Seq<u64>>, a: u64, t: u64, slots: Seq<u64>) -> bool {
    forall |i: int| 0 <= i < slots.len() ==> held(h, t) && (#[trigger] slots[i]) < h[t as int].len()
        && joins_buffer(h, a, h[t as int][slots[i] as int])
}

proof fn supplied_held(h: Seq<Seq<u64>>, a: u64, t: u64, slots: Seq<u64>)
    requires supplied(h, a, t, slots),
    ensures slots.len() > 0 ==> held(h, a),
{
    if slots.len() > 0 { assert(slots[0] < h[t as int].len()); }
}

/// get cat, with the target, the table and position i of the list on the
/// stack. b has the contents of the call. The first i buffers are appended.
proof fn pour(fs: Seq<Function>, bytes: Seq<u8>, b: Plain, a: u64, t: u64, slots: Seq<u64>, i: nat) -> (q: Plain)
    requires b.pc < 900, at(fs, b, 0) == Kind::Op(14), at(fs, b, 1) == Kind::Op(17), i < slots.len(),
        b.x == Words::Put(slots[i as int], Box::new(Words::Put(t, Box::new(one(a))))), supplied(b.h, a, t, slots),
    ensures ({
        let s = sources(b.h, t, slots);
        &&& walks(fs, bytes, filled(b, a, s.take(i as int)), 2, q)
        &&& q == filled(moved(b, 2, Words::Empty, b.l, 7), a, s.take(i as int + 1))
    }),
{
    let s = sources(b.h, t, slots);
    let r = s.take(i as int);
    let p = filled(b, a, r);
    let k = slots[i as int];
    poured_keeps(b.h, a, r);
    assert(p.h[t as int][k as int] == b.h[t as int][k as int]);
    let c = read_cell(fs, bytes, p, t, k, one(a));
    let y = s[i as int];
    assert(joins_buffer(b.h, a, y));
    assert(joins_buffer(c.h, a, y));
    let q = write_buffer(fs, bytes, c, a, y, Words::Empty);
    walks_on(fs, bytes, p, 1, c, 1, q);
    assert(s.take(i as int + 1).drop_last() =~= r);
    assert(s.take(i as int + 1).last() == y);
    q
}

/// The end of one branch of an if with else.
proof fn skip(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, to: usize) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Else(to) || at(fs, p, 0) == Kind::End(None) && to == p.pc + 1,
    ensures goes(fs, bytes, p, 1, q), q == (Plain { pc: to, ..p }),
{
    reveal_with_fuel(goes, 2);
    Plain { pc: to, ..p }
}

/// word j sel_bit if
proof fn asked(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, i: usize, j: usize, to: usize) -> (q: Plain)
    requires sel_bit_code(fs, id), p.pc < 900, i < p.l.len(), j < p.l.len(), p.x == Words::Empty,
        id < p.id, 0 <= p.depth, p.depth + p.id < 128,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Call(id), at(fs, p, 3) == Kind::If(to),
    ensures walks(fs, bytes, p, 10, q), q == (Plain {
        pc: if bit_value(p.l[i as int], p.l[j as int]) != 0 { (p.pc + 4) as usize } else { to },
        paid: p.paid + 16, ..p }),
{
    let e = Words::Empty;
    let (w, k) = (p.l[i as int], p.l[j as int]);
    let a1 = load(fs, bytes, p, i);
    let a2 = load(fs, bytes, a1, j);
    bit_call(fs, bytes, id, a2, e, w, k);
    yields_walks(fs, bytes, a2, e, bit_value(w, k), 7, 13);
    let a3 = gave(a2, bit_value(w, k), e, a2.paid + 13);
    let q = branch(fs, bytes, a3, to, bit_value(w, k), e);
    goes_walks(fs, bytes, p, 1, a1);
    walks_goes(fs, bytes, p, 1, a1, 1, a2);
    walks_on(fs, bytes, p, 2, a2, 7, a3);
    walks_goes(fs, bytes, p, 9, a3, 1, q);
    q
}

// 69 write_group: for each of 16 columns the entry of the column if its bit
// is set and entry 16 if not, and then entry 17

pub(super) open spec fn group_slot(sel: u64, j: int) -> u64 {
    if j == 16 { 17 } else if bit_value(sel, j as u64) != 0 { j as u64 } else { 16 }
}

/// The table positions in the order of their reads.
pub(super) open spec fn group_slots(sel: u64) -> Seq<u64> { Seq::new(17, |j: int| group_slot(sel, j)) }

spec fn group_head(p: Plain, id: usize, x: Words, dst: u64, sel: u64, defs: u64, i: nat) -> Plain {
    filled(inner(p, id, x, 0, Words::Empty, seq![dst, sel, defs, i as u64], 3 + 41 * i as int), dst,
        sources(p.h, defs, group_slots(sel)).take(i as int))
}

proof fn group_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, bit: usize, x: Words, dst: u64,
    sel: u64, defs: u64, i: nat)
    requires group_code(fs, id, bit), supplied(p.h, dst, defs, group_slots(sel)), i < 16, 0 <= p.depth,
        p.depth + 1 + id < 128,
    ensures walks(fs, bytes, group_head(p, id, x, dst, sel, defs, i), 26,
        group_head(p, id, x, dst, sel, defs, i + 1)),
{
    let slots = group_slots(sel);
    let s = sources(p.h, defs, slots);
    let r = group_head(p, id, x, dst, sel, defs, i);
    let q = group_head(p, id, x, dst, sel, defs, i + 1);
    let set = bit_value(sel, i as u64) != 0;
    let a1 = head_literal(fs, bytes, r, 3, 16, 28);
    let a2 = asked(fs, bytes, bit, a1, 1, 3, 17);
    let a3 = load(fs, bytes, a2, 0);
    let a4 = load(fs, bytes, a3, 2);
    let a5 = if set { load(fs, bytes, a4, 3) } else { literal(fs, bytes, a4, 16) };
    let b = Plain { h: p.h, used: p.used, ..a5 };
    assert(slots[i as int] == group_slot(sel, i as int));
    assert(filled(b, dst, s.take(i as int)) == a5);
    let a6 = pour(fs, bytes, b, dst, defs, slots, i);
    let a7 = skip(fs, bytes, a6, 23);
    let a8 = binary_by(fs, bytes, a7, 3, 1, 0);
    let a9 = store(fs, bytes, a8, 3, (i + 1) as u64, Words::Empty);
    let c = repeat(fs, bytes, a9, 0);
    goes_walks(fs, bytes, r, 5, a1);
    walks_on(fs, bytes, r, 5, a1, 10, a2);
    walks_goes(fs, bytes, r, 15, a2, 1, a3);
    walks_goes(fs, bytes, r, 16, a3, 1, a4);
    walks_goes(fs, bytes, r, 17, a4, 1, a5);
    walks_on(fs, bytes, r, 18, a5, 2, a6);
    walks_goes(fs, bytes, r, 20, a6, 1, a7);
    walks_goes(fs, bytes, r, 21, a7, 3, a8);
    walks_goes(fs, bytes, r, 24, a8, 1, a9);
    walks_goes(fs, bytes, r, 25, a9, 1, c);
    assert(c.l =~= q.l);
}

pub(super) proof fn group_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, bit: usize, p: Plain, x: Words,
    dst: u64, sel: u64, defs: u64)
    requires group_code(fs, id, bit), calls(fs, p, id),
        p.x == Words::Put(defs, Box::new(Words::Put(sel, Box::new(Words::Put(dst, Box::new(x)))))),
        supplied(p.h, dst, defs, group_slots(sel)),
    ensures ({
        let s = sources(p.h, defs, group_slots(sel));
        stores(fs, bytes, p, x, 0, 430, 678, poured(p.h, dst, s), poured_cells(p.h, dst, s))
    }),
{
    let e = Words::Empty;
    let l = seq![dst, sel, defs];
    assert(top(p.x, 3) == Some((l, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= l);
    }
    let slots = group_slots(sel);
    let s = sources(p.h, defs, slots);
    let head = group_head(p, id, x, dst, sel, defs, 0);
    let a = enter(fs, bytes, p, x, id, l, seq![dst, sel, defs, 0]);
    assert(s.take(0) =~= seq![]);
    assert(a == head);
    goes_walks(fs, bytes, p, 1, a);
    let inv = |i: nat, r: Plain| r == group_head(p, id, x, dst, sel, defs, i);
    let (steps, ticks, more) = (|i: nat| 26nat, |i: nat| 41nat, poured_by(p.h, dst, s));
    assert forall |i: nat, r: Plain| i < 16 && #[trigger] inv(i, r) implies
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |t: Plain| inv(i + 1, t)) by {
        group_round(fs, bytes, p, id, bit, x, dst, sel, defs, i);
        assert(s.take(i as int + 1).drop_last() =~= s.take(i as int));
        assert(inv(i + 1, group_head(p, id, x, dst, sel, defs, i + 1)));
    }
    let h = poured(p.h, dst, s);
    let k = poured_cells(p.h, dst, s);
    let q = Plain { h, used: p.used + k, ..gave(p, 0, x, p.paid + 678) };
    let end = |t: Plain| t == q;
    assert(s.take(17) =~= s);
    assert(s.drop_last() =~= s.take(16));
    assert forall |r: Plain| #[trigger] inv(16, r) implies segment(fs, bytes, r, 13, 19, more(16), end) by {
        let b1 = head_literal(fs, bytes, r, 3, 16, 28);
        let b2 = load(fs, bytes, b1, 0);
        let b3 = load(fs, bytes, b2, 2);
        let b4 = literal(fs, bytes, b3, 17);
        let b = Plain { h: p.h, used: p.used, ..b4 };
        assert(slots[16] == 17);
        assert(filled(b, dst, s.take(16)) == b4);
        let b5 = pour(fs, bytes, b, dst, defs, slots, 16);
        let b6 = literal(fs, bytes, b5, 0);
        let b7 = result(fs, bytes, b6, 0);
        goes_walks(fs, bytes, r, 6, b1);
        walks_goes(fs, bytes, r, 6, b1, 1, b2);
        walks_goes(fs, bytes, r, 7, b2, 1, b3);
        walks_goes(fs, bytes, r, 8, b3, 1, b4);
        walks_on(fs, bytes, r, 9, b4, 2, b5);
        walks_goes(fs, bytes, r, 11, b5, 1, b6);
        walks_goes(fs, bytes, r, 12, b6, 1, b7);
        assert(end(b7));
    }
    let z = counted(fs, bytes, inv, steps, ticks, more, 16, 13, 19, more(16), end, head);
    sum_same(26, 16);
    walks_on(fs, bytes, p, 1, head, 429, z);
    assert(supplied(p.h, dst, defs, slots) && 0 <= 16 < slots.len() && slots[16] == 17);
    filled_live(p, dst, s);
    walks_back(fs, bytes, p, x, 0, 430, 678, h, k);
}

// 75 sum_digits: for every second column the entry of a digit that two bits
// of each word make

/// Two bits from each word at column i, after the text digit 0.
pub(super) open spec fn sum_slot(a: u64, b: u64, c: u64, i: u64) -> u64 {
    ((((right(a, i) & 3) << 4) | ((right(b, i) & 3) << 2) | (right(c, i) & 3)) + 48) as u64
}

pub(super) open spec fn sum_slots(a: u64, b: u64, c: u64, width: u64) -> Seq<u64> {
    Seq::new((width / 2) as nat, |j: int| sum_slot(a, b, c, (2 * j) as u64))
}

/// v i shr 3 meet, on top of e.
proof fn column(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), 6 < p.l.len(),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(6)),
        at(fs, p, 2) == Kind::Op(6), at(fs, p, 3) == Kind::Local(Local::Push(3)), at(fs, p, 4) == Kind::Op(7),
    ensures goes(fs, bytes, p, 5, q),
        q == moved(p, 5, Words::Put(right(p.l[i as int], p.l[6]) & 3, Box::new(p.x)), p.l, 11),
{
    let a = binary_of(fs, bytes, p, i, 6, 6);
    let b = literal(fs, bytes, a, 3);
    let q = combine(fs, bytes, b, 7, right(p.l[i as int], p.l[6]), 3, p.x);
    super::leaf_scalars::goes_on(fs, bytes, p, 3, a, 1, b);
    super::leaf_scalars::goes_on(fs, bytes, p, 4, b, 1, q);
    q
}

spec fn sums_locals(goal: u64, sums: u64, a: u64, b: u64, c: u64, width: u64, i: u64) -> Seq<u64> {
    seq![goal, sums, a, b, c, width, i]
}

#[verifier::opaque]
spec fn sums_head(p: Plain, id: usize, x: Words, goal: u64, sums: u64, a: u64, b: u64, c: u64, width: u64, i: nat)
    -> Plain {
    filled(inner(p, id, x, 0, Words::Empty, sums_locals(goal, sums, a, b, c, width, (2 * i) as u64), 6 + 80 * i as int),
        goal, sources(p.h, sums, sum_slots(a, b, c, width)).take(i as int))
}

/// The position of the table entry, from the head of the round to get.
proof fn sums_index(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, id: usize, goal: u64, sums: u64, a: u64, b: u64,
    c: u64, width: u64, i: u64) -> (q: Plain)
    requires sums_code(fs, id), r.id == id, r.pc == 0, r.x == Words::Empty,
        r.l == sums_locals(goal, sums, a, b, c, width, i), i != width,
    ensures walks(fs, bytes, r, 30, q), q == moved(r, 32, Words::Put(sum_slot(a, b, c, i),
        Box::new(Words::Put(sums, Box::new(one(goal))))), r.l, 66),
{
    let e = Words::Put(sums, Box::new(one(goal)));
    let (u, v, w) = (right(a, i) & 3, right(b, i) & 3, right(c, i) & 3);
    let a1 = head_local(fs, bytes, r, 6, 5, 39);
    let a2 = load(fs, bytes, a1, 0);
    let a3 = load(fs, bytes, a2, 1);
    let a4 = column(fs, bytes, a3, 2);
    let a5 = literal(fs, bytes, a4, 4);
    let a6 = combine(fs, bytes, a5, 5, u, 4, e);
    let e1 = Words::Put(u << 4, Box::new(e));
    let a7 = column(fs, bytes, a6, 3);
    let a8 = literal(fs, bytes, a7, 2);
    let a9 = combine(fs, bytes, a8, 5, v, 2, e1);
    let b1 = combine(fs, bytes, a9, 8, u << 4, v << 2, e);
    let m = (u << 4) | (v << 2);
    let b2 = column(fs, bytes, b1, 4);
    let b3 = combine(fs, bytes, b2, 8, m, w, e);
    let b4 = literal(fs, bytes, b3, 48);
    let b5 = combine(fs, bytes, b4, 0, m | w, 48, e);
    three_bits(right(a, i));
    three_bits(right(b, i));
    three_bits(right(c, i));
    assert((((u << 4) | (v << 2)) | w) <= 63) by (bit_vector) requires u <= 3, v <= 3, w <= 3;
    goes_walks(fs, bytes, r, 5, a1);
    walks_goes(fs, bytes, r, 5, a1, 1, a2);
    walks_goes(fs, bytes, r, 6, a2, 1, a3);
    walks_goes(fs, bytes, r, 7, a3, 5, a4);
    walks_goes(fs, bytes, r, 12, a4, 1, a5);
    walks_goes(fs, bytes, r, 13, a5, 1, a6);
    walks_goes(fs, bytes, r, 14, a6, 5, a7);
    walks_goes(fs, bytes, r, 19, a7, 1, a8);
    walks_goes(fs, bytes, r, 20, a8, 1, a9);
    walks_goes(fs, bytes, r, 21, a9, 1, b1);
    walks_goes(fs, bytes, r, 22, b1, 5, b2);
    walks_goes(fs, bytes, r, 27, b2, 1, b3);
    walks_goes(fs, bytes, r, 28, b3, 1, b4);
    walks_goes(fs, bytes, r, 29, b4, 1, b5);
    b5
}

proof fn three_bits(v: u64)
    ensures v & 3 <= 3,
{
    assert(v & 3 <= 3) by (bit_vector);
}

proof fn sums_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, goal: u64, sums: u64, a: u64,
    b: u64, c: u64, width: u64, i: nat)
    requires sums_code(fs, id), supplied(p.h, goal, sums, sum_slots(a, b, c, width)), i < width / 2,
    ensures walks(fs, bytes, sums_head(p, id, x, goal, sums, a, b, c, width, i), 37,
        sums_head(p, id, x, goal, sums, a, b, c, width, i + 1)),
        ({
            let r = sums_head(p, id, x, goal, sums, a, b, c, width, i);
            let q = sums_head(p, id, x, goal, sums, a, b, c, width, i + 1);
            &&& q.paid == r.paid + 80
            &&& q.used == r.used + poured_by(p.h, goal, sources(p.h, sums, sum_slots(a, b, c, width)))(i)
        }),
{
    reveal(sums_head);
    let slots = sum_slots(a, b, c, width);
    let s = sources(p.h, sums, slots);
    let r = sums_head(p, id, x, goal, sums, a, b, c, width, i);
    let q = sums_head(p, id, x, goal, sums, a, b, c, width, i + 1);
    let j = (2 * i) as u64;
    let a1 = sums_index(fs, bytes, r, id, goal, sums, a, b, c, width, j);
    let t = Plain { h: p.h, used: p.used, ..a1 };
    assert(slots[i as int] == sum_slot(a, b, c, j));
    assert(filled(t, goal, s.take(i as int)) == a1);
    let a2 = pour(fs, bytes, t, goal, sums, slots, i);
    let a3 = binary_by(fs, bytes, a2, 6, 2, 0);
    let a4 = store(fs, bytes, a3, 6, (j + 2) as u64, Words::Empty);
    let z = repeat(fs, bytes, a4, 0);
    walks_on(fs, bytes, r, 30, a1, 2, a2);
    walks_goes(fs, bytes, r, 32, a2, 3, a3);
    walks_goes(fs, bytes, r, 35, a3, 1, a4);
    walks_goes(fs, bytes, r, 36, a4, 1, z);
    assert(z.l =~= q.l);
    assert(s.take(i as int + 1).drop_last() =~= s.take(i as int));
}

proof fn sums_exit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, goal: u64, sums: u64, a: u64,
    b: u64, c: u64, width: u64, n: nat) -> (q: Plain)
    requires sums_code(fs, id), 2 * n == width,
    ensures walks(fs, bytes, sums_head(p, id, x, goal, sums, a, b, c, width, n), 8, q), ({
            let s = sources(p.h, sums, sum_slots(a, b, c, width));
            let r = sums_head(p, id, x, goal, sums, a, b, c, width, n);
            &&& q == filled(gave(p, 0, x, p.paid + 15 + 80 * n), goal, s)
            &&& q.paid == r.paid + 9 && q.used == r.used
        }),
{
    reveal(sums_head);
    let s = sources(p.h, sums, sum_slots(a, b, c, width));
    assert(s.take(n as int) =~= s);
    let r = sums_head(p, id, x, goal, sums, a, b, c, width, n);
    let b1 = head_local(fs, bytes, r, 6, 5, 39);
    let b2 = literal(fs, bytes, b1, 0);
    let b3 = result(fs, bytes, b2, 0);
    goes_walks(fs, bytes, r, 6, b1);
    walks_goes(fs, bytes, r, 6, b1, 1, b2);
    walks_goes(fs, bytes, r, 7, b2, 1, b3);
    b3
}

proof fn sums_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, goal: u64, sums: u64, a: u64,
    b: u64, c: u64, width: u64)
    requires sums_code(fs, id), calls(fs, p, id),
        p.x == Words::Put(width, Box::new(Words::Put(c, Box::new(Words::Put(b, Box::new(Words::Put(a,
            Box::new(Words::Put(sums, Box::new(Words::Put(goal, Box::new(x)))))))))))),
    ensures walks(fs, bytes, p, 1, sums_head(p, id, x, goal, sums, a, b, c, width, 0)),
{
    reveal(sums_head);
    let l = seq![goal, sums, a, b, c, width];
    assert(top(p.x, 6) == Some((l, x))) by {
        reveal_with_fuel(top, 7);
        assert(top(p.x, 6)->Some_0.0 =~= l);
    }
    let q = enter(fs, bytes, p, x, id, l, sums_locals(goal, sums, a, b, c, width, 0));
    assert(sources(p.h, sums, sum_slots(a, b, c, width)).take(0) =~= seq![]);
    assert(q == sums_head(p, id, x, goal, sums, a, b, c, width, 0));
    goes_walks(fs, bytes, p, 1, q);
}

/// The loop alone, seen only through its head states.
proof fn sums_loop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, goal: u64, sums: u64, a: u64,
    b: u64, c: u64, width: u64, n: nat)
    requires sums_code(fs, id), 2 * n == width, supplied(p.h, goal, sums, sum_slots(a, b, c, width)),
    ensures ({
        let s = sources(p.h, sums, sum_slots(a, b, c, width));
        walks(fs, bytes, sums_head(p, id, x, goal, sums, a, b, c, width, 0), 37 * n + 8,
            filled(gave(p, 0, x, p.paid + 15 + 80 * n), goal, s))
    }),
{
    let more = poured_by(p.h, goal, sources(p.h, sums, sum_slots(a, b, c, width)));
    let inv = |i: nat, r: Plain| r == sums_head(p, id, x, goal, sums, a, b, c, width, i);
    let (steps, ticks) = (|i: nat| 37nat, |i: nat| 80nat);
    assert forall |i: nat, r: Plain| i < n && #[trigger] inv(i, r) implies
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |t: Plain| inv(i + 1, t)) by {
        sums_round(fs, bytes, p, id, x, goal, sums, a, b, c, width, i);
        assert(inv(i + 1, sums_head(p, id, x, goal, sums, a, b, c, width, i + 1)));
    }
    let head = sums_head(p, id, x, goal, sums, a, b, c, width, 0);
    let q = sums_exit(fs, bytes, p, id, x, goal, sums, a, b, c, width, n);
    let end = |t: Plain| t == q;
    assert forall |r: Plain| #[trigger] inv(n, r) implies segment(fs, bytes, r, 8, 9, 0, end) by { assert(end(q)); }
    let z = counted(fs, bytes, inv, steps, ticks, more, n, 8, 9, 0, end, head);
    sum_same(37, n);
}

/// The counter grows by two and leaves the loop only when it equals width.
/// It stays even, also after a wrap, so an odd width is never met.
pub(super) proof fn sums_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, goal: u64, sums: u64,
    a: u64, b: u64, c: u64, width: u64)
    requires sums_code(fs, id), calls(fs, p, id), width % 2 == 0,
        p.x == Words::Put(width, Box::new(Words::Put(c, Box::new(Words::Put(b, Box::new(Words::Put(a,
            Box::new(Words::Put(sums, Box::new(Words::Put(goal, Box::new(x)))))))))))),
        supplied(p.h, goal, sums, sum_slots(a, b, c, width)),
    ensures ({
        let s = sources(p.h, sums, sum_slots(a, b, c, width));
        stores(fs, bytes, p, x, 0, (9 + 37 * (width / 2)) as nat, 15 + 80 * (width / 2), poured(p.h, goal, s),
            poured_cells(p.h, goal, s))
    }),
{
    let n = (width / 2) as nat;
    let slots = sum_slots(a, b, c, width);
    let s = sources(p.h, sums, slots);
    sums_enter(fs, bytes, p, id, x, goal, sums, a, b, c, width);
    sums_loop(fs, bytes, p, id, x, goal, sums, a, b, c, width, n);
    walks_on(fs, bytes, p, 1, sums_head(p, id, x, goal, sums, a, b, c, width, 0), 37 * n + 8,
        filled(gave(p, 0, x, p.paid + 15 + 80 * n), goal, s));
    supplied_held(p.h, goal, sums, slots);
    filled_live(p, goal, s);
    walks_back(fs, bytes, p, x, 0, (9 + 37 * n) as nat, 15 + 80 * n as int, poured(p.h, goal, s),
        poured_cells(p.h, goal, s));
}

// 76 sum_word: sum_digits for all 64 columns

pub(super) proof fn word_sum_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, digits: usize, p: Plain, x: Words,
    goal: u64, sums: u64, a: u64, b: u64, c: u64)
    requires sum_word_code(fs, id, digits), calls(fs, p, id),
        p.x == Words::Put(c, Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(sums,
            Box::new(Words::Put(goal, Box::new(x)))))))))),
        supplied(p.h, goal, sums, sum_slots(a, b, c, 64)),
    ensures ({
        let s = sources(p.h, sums, sum_slots(a, b, c, 64));
        stores(fs, bytes, p, x, 0, 1201, 2586, poured(p.h, goal, s), poured_cells(p.h, goal, s))
    }),
{
    let e = Words::Empty;
    let l = seq![goal, sums, a, b, c];
    assert(top(p.x, 5) == Some((l, x))) by {
        reveal_with_fuel(top, 6);
        assert(top(p.x, 5)->Some_0.0 =~= l);
    }
    let s = sources(p.h, sums, sum_slots(a, b, c, 64));
    let h = poured(p.h, goal, s);
    let k = poured_cells(p.h, goal, s);
    let a0 = enter(fs, bytes, p, x, id, l, l);
    let a1 = load(fs, bytes, a0, 0);
    let a2 = load(fs, bytes, a1, 1);
    let a3 = load(fs, bytes, a2, 2);
    let a4 = load(fs, bytes, a3, 3);
    let a5 = load(fs, bytes, a4, 4);
    let a6 = literal(fs, bytes, a5, 64);
    sums_call(fs, bytes, digits, a6, e, goal, sums, a, b, c, 64);
    stores_walks(fs, bytes, a6, e, 0, 1193, 2575, h, k);
    let a7 = Plain { h, used: a6.used + k, ..gave(a6, 0, e, a6.paid + 2575) };
    let q = result(fs, bytes, a7, 0);
    goes_walks(fs, bytes, p, 1, a0);
    walks_goes(fs, bytes, p, 1, a0, 1, a1);
    walks_goes(fs, bytes, p, 2, a1, 1, a2);
    walks_goes(fs, bytes, p, 3, a2, 1, a3);
    walks_goes(fs, bytes, p, 4, a3, 1, a4);
    walks_goes(fs, bytes, p, 5, a4, 1, a5);
    walks_goes(fs, bytes, p, 6, a5, 1, a6);
    walks_on(fs, bytes, p, 7, a6, 1193, a7);
    walks_goes(fs, bytes, p, 1200, a7, 1, q);
    supplied_held(p.h, goal, sums, sum_slots(a, b, c, 64));
    filled_live(p, goal, s);
    walks_back(fs, bytes, p, x, 0, 1201, 2586, h, k);
}

// 77 div_board: for each of 20 columns an entry of its own if the bit is
// set and entry 40 if not, and then entry 41

pub(super) open spec fn board_slot(sel: u64, j: int) -> u64 {
    if j == 20 { 41 } else if bit_value(sel, j as u64) == 0 { 40 }
    else if j < 16 { j as u64 } else { (24 + 2 * (j - 16)) as u64 }
}

pub(super) open spec fn board_slots(sel: u64) -> Seq<u64> { Seq::new(21, |j: int| board_slot(sel, j)) }

/// The steps and ticks of round i depend on the bit and on the column.
pub(super) open spec fn board_steps(sel: u64) -> spec_fn(nat) -> nat {
    |i: nat| if bit_value(sel, i as u64) == 0 { 26 } else if i < 16 { 31 } else { 37 }
}

pub(super) open spec fn board_ticks(sel: u64) -> spec_fn(nat) -> nat {
    |i: nat| if bit_value(sel, i as u64) == 0 { 41 } else if i < 16 { 48 } else { 63 }
}

spec fn board_head(p: Plain, id: usize, x: Words, dst: u64, sel: u64, pairs: u64, i: nat) -> Plain {
    filled(inner(p, id, x, 0, Words::Empty, seq![dst, sel, pairs, i as u64], 3 + sum(board_ticks(sel), i) as int), dst,
        sources(p.h, pairs, board_slots(sel)).take(i as int))
}

/// From the head of a round to get. Every branch leaves the position there.
proof fn board_index(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, id: usize, bit: usize, dst: u64, sel: u64, pairs: u64,
    i: u64) -> (q: Plain)
    requires board_code(fs, id, bit), r.id == id, r.pc == 0, r.x == Words::Empty, r.l == seq![dst, sel, pairs, i],
        i < 20, 0 <= r.depth, r.depth + id < 128,
    ensures ({
        let set = bit_value(sel, i) != 0;
        &&& walks(fs, bytes, r, if !set { 18 } else if i < 16 { 22 } else { 28 }, q)
        &&& q == (Plain { pc: if !set { 37 } else if i < 16 { 18 } else { 30 },
            x: Words::Put(board_slot(sel, i as int), Box::new(Words::Put(pairs, Box::new(one(dst))))),
            paid: r.paid + if !set { 27int } else if i < 16 { 34 } else { 49 }, ..r })
    }),
{
    let e = Words::Put(pairs, Box::new(one(dst)));
    let a1 = head_literal(fs, bytes, r, 3, 20, 45);
    let a2 = asked(fs, bytes, bit, a1, 1, 3, 34);
    goes_walks(fs, bytes, r, 5, a1);
    walks_on(fs, bytes, r, 5, a1, 10, a2);
    if bit_value(sel, i) == 0 {
        let b1 = load(fs, bytes, a2, 0);
        let b2 = load(fs, bytes, b1, 2);
        let b3 = literal(fs, bytes, b2, 40);
        walks_goes(fs, bytes, r, 15, a2, 1, b1);
        walks_goes(fs, bytes, r, 16, b1, 1, b2);
        walks_goes(fs, bytes, r, 17, b2, 1, b3);
        b3
    } else {
        let c = if i < 16 { 1u64 } else { 0 };
        let b1 = binary_by(fs, bytes, a2, 3, 16, 11);
        let b2 = branch(fs, bytes, b1, 21, c, Words::Empty);
        let b3 = load(fs, bytes, b2, 0);
        let b4 = load(fs, bytes, b3, 2);
        walks_goes(fs, bytes, r, 15, a2, 3, b1);
        walks_goes(fs, bytes, r, 18, b1, 1, b2);
        walks_goes(fs, bytes, r, 19, b2, 1, b3);
        walks_goes(fs, bytes, r, 20, b3, 1, b4);
        if i < 16 {
            let b5 = load(fs, bytes, b4, 3);
            walks_goes(fs, bytes, r, 21, b4, 1, b5);
            b5
        } else {
            let k = (i - 16) as u64;
            assert(k << 1 == 2 * k) by (bit_vector) requires k < 4;
            let b5 = binary_by(fs, bytes, b4, 3, 16, 1);
            let b6 = literal(fs, bytes, b5, 1);
            let b7 = combine(fs, bytes, b6, 5, k, 1, e);
            let b8 = literal(fs, bytes, b7, 24);
            let b9 = combine(fs, bytes, b8, 0, k << 1, 24, e);
            walks_goes(fs, bytes, r, 21, b4, 3, b5);
            walks_goes(fs, bytes, r, 24, b5, 1, b6);
            walks_goes(fs, bytes, r, 25, b6, 1, b7);
            walks_goes(fs, bytes, r, 26, b7, 1, b8);
            walks_goes(fs, bytes, r, 27, b8, 1, b9);
            b9
        }
    }
}

proof fn board_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, bit: usize, x: Words, dst: u64,
    sel: u64, pairs: u64, i: nat)
    requires board_code(fs, id, bit), supplied(p.h, dst, pairs, board_slots(sel)), i < 20, 0 <= p.depth,
        p.depth + 1 + id < 128,
    ensures walks(fs, bytes, board_head(p, id, x, dst, sel, pairs, i), board_steps(sel)(i),
        board_head(p, id, x, dst, sel, pairs, i + 1)),
{
    let slots = board_slots(sel);
    let s = sources(p.h, pairs, slots);
    let r = board_head(p, id, x, dst, sel, pairs, i);
    let q = board_head(p, id, x, dst, sel, pairs, i + 1);
    let set = bit_value(sel, i as u64) != 0;
    let n: nat = if !set { 18 } else if i < 16 { 22 } else { 28 };
    let a1 = board_index(fs, bytes, r, id, bit, dst, sel, pairs, i as u64);
    let b = Plain { h: p.h, used: p.used, ..a1 };
    assert(slots[i as int] == board_slot(sel, i as int));
    assert(filled(b, dst, s.take(i as int)) == a1);
    let a2 = pour(fs, bytes, b, dst, pairs, slots, i);
    walks_on(fs, bytes, r, n, a1, 2, a2);
    // One more jump leaves the inner branch if the bit is set.
    let a3 = if set { skip(fs, bytes, a2, 33) } else { a2 };
    let m: nat = if set { n + 3 } else { n + 2 };
    if set { walks_goes(fs, bytes, r, n + 2, a2, 1, a3); }
    let a4 = skip(fs, bytes, a3, 40);
    let a5 = binary_by(fs, bytes, a4, 3, 1, 0);
    let a6 = store(fs, bytes, a5, 3, (i + 1) as u64, Words::Empty);
    let c = repeat(fs, bytes, a6, 0);
    walks_goes(fs, bytes, r, m, a3, 1, a4);
    walks_goes(fs, bytes, r, m + 1, a4, 3, a5);
    walks_goes(fs, bytes, r, m + 4, a5, 1, a6);
    walks_goes(fs, bytes, r, m + 5, a6, 1, c);
    assert(c.l =~= q.l);
}

/// The last get resolves key 41 before cat at n - 3. At n - 2 the
/// append is complete and the callee is about to push its return value.
pub(super) proof fn board_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, bit: usize, p: Plain, x: Words,
    dst: u64, sel: u64, pairs: u64) -> (cuts: (Plain, Plain))
    requires board_code(fs, id, bit), calls(fs, p, id),
        p.x == Words::Put(pairs, Box::new(Words::Put(sel, Box::new(Words::Put(dst, Box::new(x)))))),
        supplied(p.h, dst, pairs, board_slots(sel)),
    ensures ({
        let (cat, push) = cuts;
        let n = 14 + sum(board_steps(sel), 20);
        let ticks = 22 + sum(board_ticks(sel), 20) as int;
        let s = sources(p.h, pairs, board_slots(sel));
        let q = Plain { h: poured(p.h, dst, s), used: p.used + poured_cells(p.h, dst, s),
            ..gave(p, 0, x, p.paid + ticks) };
        let src = cat.h[pairs as int][41];
        let tail = cat.h[src as int];
        &&& stores(fs, bytes, p, x, 0, n, ticks, q.h, poured_cells(p.h, dst, s))
        &&& p.run(fs, bytes, (n - 3) as nat) == Turn::Go(cat)
        &&& p.run(fs, bytes, (n - 2) as nat) == Turn::Go(push)
        &&& cat.id == id && cat.pc == 49 && at(fs, cat, 0) == Kind::Op(17)
        &&& held(cat.h, pairs) && 41 < cat.h[pairs as int].len() && src == p.h[pairs as int][41]
        &&& cat.x == Words::Put(src, Box::new(one(dst))) && joins_buffer(cat.h, dst, src)
        &&& cat.h == poured(p.h, dst, s.take(20))
        &&& writes(fs, bytes, p, (n - 3) as nat, cat, poured_cells(p.h, dst, s.take(20)))
        &&& cat.turn(fs, bytes) == Turn::Go(push)
        &&& push == moved(grown(cat, dst, tail), 1, Words::Empty, cat.l, 3)
        &&& push.paid == cat.paid + 3
        &&& push.pc == 50 && at(fs, push, 0) == Kind::Local(Local::Push(0))
        &&& writes(fs, bytes, cat, 1, push, tail.len())
        &&& writes(fs, bytes, p, (n - 2) as nat, push, poured_cells(p.h, dst, s))
        &&& push.turn(fs, bytes) == Turn::Go(moved(push, 1, one(0), push.l, 1))
        &&& push.run(fs, bytes, 2) == Turn::Go(q) && q.paid == push.paid + 1
        &&& q.h == push.h && q.used == push.used
    }),
{
    let e = Words::Empty;
    let l = seq![dst, sel, pairs];
    assert(top(p.x, 3) == Some((l, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= l);
    }
    let slots = board_slots(sel);
    let s = sources(p.h, pairs, slots);
    let head = board_head(p, id, x, dst, sel, pairs, 0);
    let a = enter(fs, bytes, p, x, id, l, seq![dst, sel, pairs, 0]);
    assert(s.take(0) =~= seq![]);
    assert(a == head);
    goes_walks(fs, bytes, p, 1, a);
    let inv = |i: nat, r: Plain| r == board_head(p, id, x, dst, sel, pairs, i);
    let (steps, ticks, more) = (board_steps(sel), board_ticks(sel), poured_by(p.h, dst, s));
    assert forall |i: nat, r: Plain| i < 20 && #[trigger] inv(i, r) implies
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |t: Plain| inv(i + 1, t)) by {
        board_round(fs, bytes, p, id, bit, x, dst, sel, pairs, i);
        assert(s.take(i as int + 1).drop_last() =~= s.take(i as int));
        assert(inv(i + 1, board_head(p, id, x, dst, sel, pairs, i + 1)));
    }
    let prefix = s.take(20);
    let r = board_head(p, id, x, dst, sel, pairs, 20);
    let b1 = head_literal(fs, bytes, r, 3, 20, 45);
    let b2 = load(fs, bytes, b1, 0);
    let b3 = load(fs, bytes, b2, 2);
    let b4 = literal(fs, bytes, b3, 41);
    assert(slots[20] == 41);
    assert(held(p.h, pairs) && 41 < p.h[pairs as int].len());
    let src = p.h[pairs as int][41];
    assert(joins_buffer(p.h, dst, src));
    poured_keeps(p.h, dst, prefix);
    assert(b4.h == poured(p.h, dst, prefix));
    assert(held(b4.h, pairs) && 41 < b4.h[pairs as int].len());
    assert(b4.h[pairs as int][41] == src);
    let cat = read_cell(fs, bytes, b4, pairs, 41, one(dst));
    assert(joins_buffer(cat.h, dst, src));
    goes_walks(fs, bytes, r, 6, b1);
    walks_goes(fs, bytes, r, 6, b1, 1, b2);
    walks_goes(fs, bytes, r, 7, b2, 1, b3);
    walks_goes(fs, bytes, r, 8, b3, 1, b4);
    walks_on(fs, bytes, r, 9, b4, 1, cat);
    assert(cat.paid == r.paid + 15 && cat.used == r.used);
    let end = |z: Plain| z == cat;
    assert forall |z: Plain| #[trigger] inv(20, z) implies segment(fs, bytes, z, 10, 15, 0, end) by {
        assert(z == r && end(cat));
        assert(walks(fs, bytes, z, 10, cat));
    }
    let z = counted(fs, bytes, inv, steps, ticks, more, 20, 10, 15, 0, end, head);
    assert(z == cat);
    let n = 14 + sum(steps, 20);
    walks_on(fs, bytes, p, 1, head, sum(steps, 20) + 10, cat);
    assert(walks(fs, bytes, p, (n - 3) as nat, cat));
    assert(cat.h == r.h && cat.used == p.used + poured_cells(p.h, dst, prefix));
    filled_live(p, dst, prefix);
    written(fs, bytes, p, (n - 3) as nat, cat, poured_cells(p.h, dst, prefix));
    walks_run(fs, bytes, p, (n - 3) as nat, cat);

    let push = write_buffer(fs, bytes, cat, dst, src, e);
    walks_run(fs, bytes, cat, 1, push);
    assert(cat.turn(fs, bytes) == Turn::Go(push)) by { reveal_with_fuel(Plain::run, 2); }
    walks_on(fs, bytes, p, (n - 3) as nat, cat, 1, push);
    walks_run(fs, bytes, p, (n - 2) as nat, push);

    let t = sum(ticks, 20);
    let q = filled(gave(p, 0, x, p.paid + 22 + t), dst, s);
    assert(s.drop_last() =~= prefix);
    assert(s.last() == src);
    assert(push.h == q.h && push.used == q.used);
    filled_live(p, dst, s);
    written(fs, bytes, p, (n - 2) as nat, push, poured_cells(p.h, dst, s));
    let ret = literal(fs, bytes, push, 0);
    assert(push.turn(fs, bytes) == Turn::Go(ret)) by { reveal_with_fuel(goes, 2); }
    let resumed = result(fs, bytes, ret, 0);
    assert(resumed == q);
    goes_walks(fs, bytes, push, 1, ret);
    walks_goes(fs, bytes, push, 1, ret, 1, q);
    walks_run(fs, bytes, push, 2, q);
    walks_on(fs, bytes, p, (n - 2) as nat, push, 2, q);
    walks_back(fs, bytes, p, x, 0, n, 22 + t as int, q.h, poured_cells(p.h, dst, s));
    (cat, push)
}

// 65 sel_plane_part: the columns that every selected entry admits

/// Entry j, or its complement if bit j of y is clear.
pub(super) open spec fn plane_axis(c: Seq<u64>, y: u64, j: u64) -> u64 {
    if bit_value(y, j) != 0 { c[j as int] } else { c[j as int] ^ u64::MAX }
}

/// The meet of the entries whose bit is set in x, over n positions from
/// start.
pub(super) open spec fn plane_bits(c: Seq<u64>, x: u64, y: u64, start: int, n: nat) -> u64
    decreases n,
{
    if n == 0 { u64::MAX } else {
        let j = (start + n - 1) as u64;
        let b = plane_bits(c, x, y, start, (n - 1) as nat);
        if bit_value(x, j) != 0 { b & plane_axis(c, y, j) } else { b }
    }
}

pub(super) open spec fn plane_steps(x: u64, y: u64, start: u64) -> spec_fn(nat) -> nat {
    |i: nat| {
        let j = (start + i) as u64;
        if bit_value(x, j) == 0 { 20 } else if bit_value(y, j) != 0 { 44 } else { 49 }
    }
}

pub(super) open spec fn plane_ticks(x: u64, y: u64, start: u64) -> spec_fn(nat) -> nat {
    |i: nat| {
        let j = (start + i) as u64;
        if bit_value(x, j) == 0 { 31 } else if bit_value(y, j) != 0 { 68 } else { 75 }
    }
}

/// Only the entries whose bit is set in x are read.
pub(super) open spec fn plane_supplied(h: Seq<Seq<u64>>, axes: u64, x: u64, start: u64, stop: u64) -> bool {
    forall |j: u64| start <= j < stop && #[trigger] bit_value(x, j) != 0 ==> held(h, axes) && j < h[axes as int].len()
}

spec fn plane_locals(x: u64, y: u64, axes: u64, start: u64, stop: u64, bits: u64, j: u64, axis: u64) -> Seq<u64> {
    seq![x, y, axes, start, stop, bits, j, axis]
}

/// The loop head before round i. The last local keeps the entry of an
/// earlier round and is not read before it is set again.
spec fn plane_head(p: Plain, id: usize, e: Words, x: u64, y: u64, axes: u64, start: u64, stop: u64, i: nat, axis: u64)
    -> Plain {
    inner(p, id, e, 4, Words::Empty, plane_locals(x, y, axes, start, stop,
        plane_bits(p.h[axes as int], x, y, start as int, i), (start + i) as u64, axis),
        9 + sum(plane_ticks(x, y, start), i) as int)
}

/// The body for a set bit of x, up to the end of the if.
proof fn plane_body(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, id: usize, bits: usize, neg: usize, x: u64, y: u64,
    axes: u64, start: u64, stop: u64, b: u64, j: u64, axis: u64) -> (q: Plain)
    requires plane_code(fs, id, bits, neg), r.id == id, r.pc == 15, r.x == Words::Empty, 0 <= r.depth,
        r.depth + id < 128, r.l == plane_locals(x, y, axes, start, stop, b, j, axis),
        held(r.h, axes), j < r.h[axes as int].len(),
    ensures ({
        let v = plane_axis(r.h[axes as int], y, j);
        &&& walks(fs, bytes, r, if bit_value(y, j) != 0 { 24 } else { 29 }, q)
        &&& q == (Plain { pc: 34, l: plane_locals(x, y, axes, start, stop, b & v, j, v),
            paid: r.paid + if bit_value(y, j) != 0 { 37int } else { 44 }, ..r })
    }),
{
    let e = Words::Empty;
    let c = r.h[axes as int][j as int];
    let v = plane_axis(r.h[axes as int], y, j);
    let w = bit_value(y, j);
    let a1 = load(fs, bytes, r, 2);
    let a2 = load(fs, bytes, a1, 6);
    let a3 = read_cell(fs, bytes, a2, axes, j, e);
    let a4 = store(fs, bytes, a3, 7, c, e);
    let a5 = load(fs, bytes, a4, 1);
    let a6 = load(fs, bytes, a5, 6);
    bit_call(fs, bytes, bits, a6, e, y, j);
    yields_walks(fs, bytes, a6, e, w, 7, 13);
    let a7 = gave(a6, w, e, a6.paid + 13);
    neg_goes(fs, bytes, neg, a7, e, w);
    let a8 = gave(a7, bit(w == 0), e, a7.paid + 7);
    let a9 = branch(fs, bytes, a8, 29, bit(w == 0), e);
    goes_walks(fs, bytes, r, 1, a1);
    walks_goes(fs, bytes, r, 1, a1, 1, a2);
    walks_on(fs, bytes, r, 2, a2, 1, a3);
    walks_goes(fs, bytes, r, 3, a3, 1, a4);
    walks_goes(fs, bytes, r, 4, a4, 1, a5);
    walks_goes(fs, bytes, r, 5, a5, 1, a6);
    walks_on(fs, bytes, r, 6, a6, 7, a7);
    walks_goes(fs, bytes, r, 13, a7, 5, a8);
    walks_goes(fs, bytes, r, 18, a8, 1, a9);
    let (n, b0): (nat, Plain) = if w != 0 { (19, a9) } else {
        let c1 = binary_by(fs, bytes, a9, 7, u64::MAX, 9);
        let c2 = store(fs, bytes, c1, 7, v, e);
        let c3 = close(fs, bytes, c2);
        walks_goes(fs, bytes, r, 19, a9, 3, c1);
        walks_goes(fs, bytes, r, 22, c1, 1, c2);
        walks_goes(fs, bytes, r, 23, c2, 1, c3);
        (24, c3)
    };
    assert(b0.pc == 29 && b0.l[7] == v && b0.l[5] == b);
    let b1 = binary_of(fs, bytes, b0, 5, 7, 7);
    let b2 = store(fs, bytes, b1, 5, b & v, e);
    let q = close(fs, bytes, b2);
    walks_goes(fs, bytes, r, n, b0, 3, b1);
    walks_goes(fs, bytes, r, n + 3, b1, 1, b2);
    walks_goes(fs, bytes, r, n + 4, b2, 1, q);
    assert(q.l =~= plane_locals(x, y, axes, start, stop, b & v, j, v));
    q
}

proof fn plane_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, bits: usize, neg: usize, e: Words, x: u64,
    y: u64, axes: u64, start: u64, stop: u64, i: nat, axis: u64) -> (q: Plain)
    requires plane_code(fs, id, bits, neg), plane_supplied(p.h, axes, x, start, stop), start + i < stop,
        0 <= p.depth, p.depth + 1 + id < 128,
    ensures walks(fs, bytes, plane_head(p, id, e, x, y, axes, start, stop, i, axis), plane_steps(x, y, start)(i), q),
        q == plane_head(p, id, e, x, y, axes, start, stop, i + 1, q.l[7]),
{
    let r = plane_head(p, id, e, x, y, axes, start, stop, i, axis);
    let j = (start + i) as u64;
    let b = r.l[5];
    let a1 = head_local(fs, bytes, r, 6, 4, 39);
    let a2 = asked(fs, bytes, bits, a1, 0, 6, 34);
    goes_walks(fs, bytes, r, 5, a1);
    walks_on(fs, bytes, r, 5, a1, 10, a2);
    let (n, a3): (nat, Plain) = if bit_value(x, j) == 0 { (15, a2) } else {
        let k: nat = if bit_value(y, j) != 0 { 24 } else { 29 };
        let a3 = plane_body(fs, bytes, a2, id, bits, neg, x, y, axes, start, stop, b, j, axis);
        walks_on(fs, bytes, r, 15, a2, k, a3);
        (15 + k, a3)
    };
    let a4 = binary_by(fs, bytes, a3, 6, 1, 0);
    let a5 = store(fs, bytes, a4, 6, (j + 1) as u64, Words::Empty);
    let q = repeat(fs, bytes, a5, 4);
    walks_goes(fs, bytes, r, n, a3, 3, a4);
    walks_goes(fs, bytes, r, n + 3, a4, 1, a5);
    walks_goes(fs, bytes, r, n + 4, a5, 1, q);
    assert(q.l =~= plane_head(p, id, e, x, y, axes, start, stop, i + 1, q.l[7]).l);
    q
}

pub(super) proof fn plane_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, bits: usize, neg: usize, p: Plain,
    e: Words, x: u64, y: u64, axes: u64, start: u64, stop: u64)
    requires plane_code(fs, id, bits, neg), calls(fs, p, id), start <= stop,
        p.x == Words::Put(stop, Box::new(Words::Put(start, Box::new(Words::Put(axes, Box::new(Words::Put(y,
            Box::new(Words::Put(x, Box::new(e)))))))))),
        plane_supplied(p.h, axes, x, start, stop),
    ensures ({
        let n = (stop - start) as nat;
        stores(fs, bytes, p, e, plane_bits(p.h[axes as int], x, y, start as int, n),
            13 + sum(plane_steps(x, y, start), n), 18 + sum(plane_ticks(x, y, start), n) as int, p.h, 0)
    }),
{
    let o = Words::Empty;
    let l = seq![x, y, axes, start, stop];
    assert(top(p.x, 5) == Some((l, e))) by {
        reveal_with_fuel(top, 6);
        assert(top(p.x, 5)->Some_0.0 =~= l);
    }
    let n = (stop - start) as nat;
    let a0 = enter(fs, bytes, p, e, id, l, plane_locals(x, y, axes, start, stop, 0, 0, 0));
    let a1 = literal(fs, bytes, a0, u64::MAX);
    let a2 = store(fs, bytes, a1, 5, u64::MAX, o);
    let a3 = load(fs, bytes, a2, 3);
    let a4 = store(fs, bytes, a3, 6, start, o);
    let head = plane_head(p, id, e, x, y, axes, start, stop, 0, 0);
    assert(a4.l =~= head.l);
    goes_walks(fs, bytes, p, 1, a0);
    walks_goes(fs, bytes, p, 1, a0, 1, a1);
    walks_goes(fs, bytes, p, 2, a1, 1, a2);
    walks_goes(fs, bytes, p, 3, a2, 1, a3);
    walks_goes(fs, bytes, p, 4, a3, 1, a4);
    let inv = |i: nat, r: Plain| r == plane_head(p, id, e, x, y, axes, start, stop, i, r.l[7]);
    let (steps, ticks, more) = (plane_steps(x, y, start), plane_ticks(x, y, start), |i: nat| 0nat);
    assert forall |i: nat, r: Plain| i < n && #[trigger] inv(i, r) implies
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |t: Plain| inv(i + 1, t)) by {
        let q = plane_round(fs, bytes, p, id, bits, neg, e, x, y, axes, start, stop, i, r.l[7]);
        assert(inv(i + 1, q));
    }
    let v = plane_bits(p.h[axes as int], x, y, start as int, n);
    let q = gave(p, v, e, p.paid + 18 + sum(ticks, n));
    let end = |t: Plain| t == q;
    assert forall |r: Plain| #[trigger] inv(n, r) implies segment(fs, bytes, r, 8, 9, 0, end) by {
        let b1 = head_local(fs, bytes, r, 6, 4, 39);
        let b2 = last(fs, bytes, b1, 5);
        goes_walks(fs, bytes, r, 6, b1);
        walks_goes(fs, bytes, r, 6, b1, 2, b2);
        assert(end(b2));
    }
    assert(inv(0, head));
    let z = counted(fs, bytes, inv, steps, ticks, more, n, 8, 9, 0, end, head);
    sum_same(0, n);
    walks_on(fs, bytes, p, 5, head, sum(steps, n) + 8, z);
    walks_back(fs, bytes, p, e, v, 13 + sum(steps, n), 18 + sum(ticks, n) as int, p.h, 0);
}
}
