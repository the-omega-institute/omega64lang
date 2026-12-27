//! Four selector functions that write a buffer or run a loop return for
//! every argument that meets the stated condition. The condition speaks
//! about the state at the call. Room in the heap is no condition for the
//! return. It decides only whether the run also fits the runtime.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{calls, gave};
use super::leaf_code::{no11_code, sel_pair_code};
use super::leaf_scalars::{binary_by, bit_call, bit_value, branch, combine, enter, goes, inner, load, one, result,
    right, store};
use super::leaf_walks::{counted, goes_walks, grown, grown_live, grown_none, grown_twice, head_literal, head_local,
    joins_buffer, literal, read_cell, repeat, segment, stores, sum_same, walks, walks_back, walks_goes, walks_on,
    write_buffer, write_decimal, write_word, yields_walks};
use crate::business_render::decimal;

verus! {
// 7 append_word: b 32 push b n num 0

pub(super) open spec fn word_cells(n: u64) -> Seq<u64> { seq![32u64] + cells(decimal(n)) }

pub(super) proof fn word_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, b: u64, n: u64)
    requires append_code(fs, id), calls(fs, p, id), p.x == Words::Put(n, Box::new(Words::Put(b, Box::new(x)))),
        held(p.h, b),
    ensures stores(fs, bytes, p, x, 0, 9, 13, p.h.update(b as int, p.h[b as int] + word_cells(n)),
        word_cells(n).len()),
{
    let e = Words::Empty;
    let l = seq![b, n];
    assert(top(p.x, 2) == Some((l, x))) by {
        reveal_with_fuel(top, 3);
        assert(top(p.x, 2)->Some_0.0 =~= l);
    }
    let a = enter(fs, bytes, p, x, id, l, l);
    let c1 = load(fs, bytes, a, 0);
    let c2 = literal(fs, bytes, c1, 32);
    let c3 = write_word(fs, bytes, c2, b, 32, e);
    let s = seq![32u64];
    let t = cells(decimal(n));
    grown_twice(a, b, s, t);
    let c4 = load(fs, bytes, c3, 0);
    let c5 = load(fs, bytes, c4, 1);
    let c6 = write_decimal(fs, bytes, c5, b, n, e);
    let c7 = literal(fs, bytes, c6, 0);
    let q = result(fs, bytes, c7, 0);
    goes_walks(fs, bytes, p, 1, a);
    walks_goes(fs, bytes, p, 1, a, 1, c1);
    walks_goes(fs, bytes, p, 2, c1, 1, c2);
    walks_on(fs, bytes, p, 3, c2, 1, c3);
    walks_goes(fs, bytes, p, 4, c3, 1, c4);
    walks_goes(fs, bytes, p, 5, c4, 1, c5);
    walks_on(fs, bytes, p, 6, c5, 1, c6);
    walks_goes(fs, bytes, p, 7, c6, 1, c7);
    walks_goes(fs, bytes, p, 8, c7, 1, q);
    grown_live(p, b, s + t);
    walks_back(fs, bytes, p, x, 0, 9, 13, p.h.update(b as int, p.h[b as int] + word_cells(n)), word_cells(n).len());
}

// 55 sel_pair: one if dest one_pair cat else dest zero_pair cat end 0

pub(super) open spec fn pair_choice(one: u64, zero_pair: u64, one_pair: u64) -> u64 {
    if one != 0 { one_pair } else { zero_pair }
}

pub(super) proof fn choice_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, dest: u64, one: u64,
    zero_pair: u64, one_pair: u64)
    requires sel_pair_code(fs, id), calls(fs, p, id), p.x == Words::Put(one_pair, Box::new(Words::Put(zero_pair,
            Box::new(Words::Put(one, Box::new(Words::Put(dest, Box::new(x)))))))),
        joins_buffer(p.h, dest, pair_choice(one, zero_pair, one_pair)),
    ensures ({
            let s = p.h[pair_choice(one, zero_pair, one_pair) as int];
            stores(fs, bytes, p, x, 0, 9, 12, p.h.update(dest as int, p.h[dest as int] + s), s.len())
        }),
{
    let e = Words::Empty;
    let l = seq![dest, one, zero_pair, one_pair];
    assert(top(p.x, 4) == Some((l, x))) by {
        reveal_with_fuel(top, 5);
        assert(top(p.x, 4)->Some_0.0 =~= l);
    }
    let y = pair_choice(one, zero_pair, one_pair);
    let s = p.h[y as int];
    let a = enter(fs, bytes, p, x, id, l, l);
    let c1 = load(fs, bytes, a, 1);
    let c2 = branch(fs, bytes, c1, 6, one, e);
    let c3 = load(fs, bytes, c2, 0);
    let c4 = load(fs, bytes, c3, if one != 0 { 3 } else { 2 });
    let c5 = write_buffer(fs, bytes, c4, dest, y, e);
    let c6 = Plain { pc: 10, ..c5 };
    assert(goes(fs, bytes, c5, 1, c6)) by { reveal_with_fuel(goes, 2); }
    let c7 = literal(fs, bytes, c6, 0);
    let q = result(fs, bytes, c7, 0);
    goes_walks(fs, bytes, p, 1, a);
    walks_goes(fs, bytes, p, 1, a, 1, c1);
    walks_goes(fs, bytes, p, 2, c1, 1, c2);
    walks_goes(fs, bytes, p, 3, c2, 1, c3);
    walks_goes(fs, bytes, p, 4, c3, 1, c4);
    walks_on(fs, bytes, p, 5, c4, 1, c5);
    walks_goes(fs, bytes, p, 6, c5, 1, c6);
    walks_goes(fs, bytes, p, 7, c6, 1, c7);
    walks_goes(fs, bytes, p, 8, c7, 1, q);
    grown_live(p, dest, s);
    walks_back(fs, bytes, p, x, 0, 9, 12, p.h.update(dest as int, p.h[dest as int] + s), s.len());
}

// 66 sel_no11_part: mark every column that is set in two neighbours

/// The columns that are set in c[j - 1] and c[j] for some j of the first
/// n positions from start.
pub(super) open spec fn neighbours(c: Seq<u64>, start: int, n: nat) -> u64
    decreases n,
{
    if n == 0 { 0 } else {
        let j = start + n - 1;
        neighbours(c, start, (n - 1) as nat) | (c[j] & c[j - 1])
    }
}

/// The loop head before round i.
spec fn part_head(p: Plain, id: usize, x: Words, axes: u64, start: u64, stop: u64, i: nat) -> Plain {
    inner(p, id, x, 2, Words::Empty, seq![axes, start, stop, neighbours(p.h[axes as int], start as int, i),
        (start + i) as u64], 5 + 42 * i as int)
}

proof fn part_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, axes: u64, start: u64,
    stop: u64, i: nat)
    requires no11_code(fs, id), held(p.h, axes), 1 <= start, start + i < stop <= p.h[axes as int].len(),
    ensures walks(fs, bytes, part_head(p, id, x, axes, start, stop, i), 22,
        part_head(p, id, x, axes, start, stop, i + 1)),
{
    let e = Words::Empty;
    let r = part_head(p, id, x, axes, start, stop, i);
    let c = p.h[axes as int];
    let j = (start + i) as u64;
    let bad = r.l[3];
    let (u, v) = (c[j as int], c[j - 1]);
    let a1 = head_local(fs, bytes, r, 4, 2, 26);
    let a2 = load(fs, bytes, a1, 3);
    let a3 = load(fs, bytes, a2, 0);
    let a4 = load(fs, bytes, a3, 4);
    let a5 = read_cell(fs, bytes, a4, axes, j, one(bad));
    let a6 = load(fs, bytes, a5, 0);
    let a7 = binary_by(fs, bytes, a6, 4, 1, 1);
    let a8 = read_cell(fs, bytes, a7, axes, (j - 1) as u64, a5.x);
    let a9 = combine(fs, bytes, a8, 7, u, v, one(bad));
    let b1 = combine(fs, bytes, a9, 8, bad, u & v, e);
    let b2 = store(fs, bytes, b1, 3, bad | (u & v), e);
    let b3 = binary_by(fs, bytes, b2, 4, 1, 0);
    let b4 = store(fs, bytes, b3, 4, (j + 1) as u64, e);
    let b5 = repeat(fs, bytes, b4, 2);
    goes_walks(fs, bytes, r, 5, a1);
    walks_goes(fs, bytes, r, 5, a1, 1, a2);
    walks_goes(fs, bytes, r, 6, a2, 1, a3);
    walks_goes(fs, bytes, r, 7, a3, 1, a4);
    walks_on(fs, bytes, r, 8, a4, 1, a5);
    walks_goes(fs, bytes, r, 9, a5, 1, a6);
    walks_goes(fs, bytes, r, 10, a6, 3, a7);
    walks_on(fs, bytes, r, 13, a7, 1, a8);
    walks_goes(fs, bytes, r, 14, a8, 1, a9);
    walks_goes(fs, bytes, r, 15, a9, 1, b1);
    walks_goes(fs, bytes, r, 16, b1, 1, b2);
    walks_goes(fs, bytes, r, 17, b2, 3, b3);
    walks_goes(fs, bytes, r, 20, b3, 1, b4);
    walks_goes(fs, bytes, r, 21, b4, 1, b5);
    let q = part_head(p, id, x, axes, start, stop, i + 1);
    assert(b5.l =~= q.l);
}

/// The columns that no two neighbours from start to stop both have.
/// An empty range gives every column and asks nothing of the table.
pub(super) proof fn part_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, axes: u64, start: u64,
    stop: u64)
    requires no11_code(fs, id), calls(fs, p, id),
        p.x == Words::Put(stop, Box::new(Words::Put(start, Box::new(Words::Put(axes, Box::new(x)))))),
        start == stop || held(p.h, axes) && 1 <= start < stop <= p.h[axes as int].len(),
    ensures stores(fs, bytes, p, x, neighbours(p.h[axes as int], start as int, (stop - start) as nat) ^ u64::MAX,
        (13 + 22 * (stop - start)) as nat, 19 + 42 * (stop - start), p.h, 0),
{
    let e = Words::Empty;
    let l = seq![axes, start, stop];
    assert(top(p.x, 3) == Some((l, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= l);
    }
    let n = (stop - start) as nat;
    let c = p.h[axes as int];
    let a = enter(fs, bytes, p, x, id, l, seq![axes, start, stop, 0, 0]);
    let a1 = load(fs, bytes, a, 1);
    let a2 = store(fs, bytes, a1, 4, start, e);
    let head = part_head(p, id, x, axes, start, stop, 0);
    assert(a2.l =~= head.l);
    goes_walks(fs, bytes, p, 1, a);
    walks_goes(fs, bytes, p, 1, a, 1, a1);
    walks_goes(fs, bytes, p, 2, a1, 1, a2);
    let inv = |i: nat, r: Plain| r == part_head(p, id, x, axes, start, stop, i);
    let (steps, ticks, more) = (|i: nat| 22nat, |i: nat| 42nat, |i: nat| 0nat);
    assert forall |i: nat, r: Plain| i < n && #[trigger] inv(i, r) implies
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |s: Plain| inv(i + 1, s)) by {
        part_round(fs, bytes, p, id, x, axes, start, stop, i);
        assert(inv(i + 1, part_head(p, id, x, axes, start, stop, i + 1)));
    }
    let v = neighbours(c, start as int, n) ^ u64::MAX;
    let q = gave(p, v, x, p.paid + 19 + 42 * n);
    let end = |s: Plain| s == q;
    assert forall |r: Plain| #[trigger] inv(n, r) implies segment(fs, bytes, r, 10, 14, 0, end) by {
        let b1 = head_local(fs, bytes, r, 4, 2, 26);
        let b2 = binary_by(fs, bytes, b1, 3, u64::MAX, 9);
        let b3 = result(fs, bytes, b2, v);
        goes_walks(fs, bytes, r, 6, b1);
        walks_goes(fs, bytes, r, 6, b1, 3, b2);
        walks_goes(fs, bytes, r, 9, b2, 1, b3);
        assert(end(b3));
    }
    let z = counted(fs, bytes, inv, steps, ticks, more, n, 10, 14, 0, end, head);
    sum_same(22, n);
    walks_on(fs, bytes, p, 3, head, 22 * n + 10, z);
    walks_back(fs, bytes, p, x, v, (13 + 22 * n) as nat, 19 + 42 * n as int, p.h, 0);
}

// 56 sel_digits: the low width columns of value as digits, highest first

/// The loop head before round i. The first i digits are written.
spec fn digits_head(p: Plain, id: usize, x: Words, dest: u64, value: u64, width: u64, i: nat) -> Plain {
    grown(inner(p, id, x, 0, Words::Empty, seq![dest, value, (width - i) as u64], 3 + 39 * i as int), dest,
        sel_digits(value, width).take(i as int))
}

proof fn digits_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, bit: usize, x: Words, dest: u64,
    value: u64, width: u64, i: nat)
    requires sel_digits_code(fs, id, bit), held(p.h, dest), i < width, 0 <= p.depth, p.depth + 1 + id < 128,
    ensures walks(fs, bytes, digits_head(p, id, x, dest, value, width, i), 23,
        digits_head(p, id, x, dest, value, width, i + 1)),
{
    let e = Words::Empty;
    let all = sel_digits(value, width);
    let r = digits_head(p, id, x, dest, value, width, i);
    let q = digits_head(p, id, x, dest, value, width, i + 1);
    let k = (width - 1 - i) as u64;
    let b = bit_value(value, k);
    let d = all[i as int];
    assert(d == b + 48) by {
        let y = right(value, k);
        assert(y & 1 == 0 || y & 1 == 1) by (bit_vector);
        assert(0u64 & 1 == 0) by (bit_vector);
    }
    let a1 = head_literal(fs, bytes, r, 2, 0, 19);
    let a2 = binary_by(fs, bytes, a1, 2, 1, 1);
    let a3 = store(fs, bytes, a2, 2, k, e);
    let a4 = load(fs, bytes, a3, 0);
    let a5 = load(fs, bytes, a4, 1);
    let a6 = load(fs, bytes, a5, 2);
    bit_call(fs, bytes, bit, a6, one(dest), value, k);
    yields_walks(fs, bytes, a6, one(dest), b, 7, 13);
    let a7 = gave(a6, b, one(dest), a6.paid + 13);
    let a8 = literal(fs, bytes, a7, 48);
    let a9 = combine(fs, bytes, a8, 0, b, 48, one(dest));
    let c1 = write_word(fs, bytes, a9, dest, d, e);
    let c2 = repeat(fs, bytes, c1, 0);
    goes_walks(fs, bytes, r, 5, a1);
    walks_goes(fs, bytes, r, 5, a1, 3, a2);
    walks_goes(fs, bytes, r, 8, a2, 1, a3);
    walks_goes(fs, bytes, r, 9, a3, 1, a4);
    walks_goes(fs, bytes, r, 10, a4, 1, a5);
    walks_goes(fs, bytes, r, 11, a5, 1, a6);
    walks_on(fs, bytes, r, 12, a6, 7, a7);
    walks_goes(fs, bytes, r, 19, a7, 1, a8);
    walks_goes(fs, bytes, r, 20, a8, 1, a9);
    walks_on(fs, bytes, r, 21, a9, 1, c1);
    walks_goes(fs, bytes, r, 22, c1, 1, c2);
    let u = inner(p, id, x, 0, e, q.l, 3 + 39 * (i + 1) as int);
    grown_twice(u, dest, all.take(i as int), seq![d]);
    assert(all.take(i as int) + seq![d] =~= all.take(i as int + 1));
    assert(c2.l =~= q.l);
    assert(c2 == q);
}

pub(super) proof fn digits_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, bit: usize, p: Plain, x: Words,
    dest: u64, value: u64, width: u64)
    requires sel_digits_code(fs, id, bit), calls(fs, p, id),
        p.x == Words::Put(width, Box::new(Words::Put(value, Box::new(Words::Put(dest, Box::new(x)))))),
        held(p.h, dest),
    ensures stores(fs, bytes, p, x, 0, (9 + 23 * width) as nat, 12 + 39 * width,
        p.h.update(dest as int, p.h[dest as int] + sel_digits(value, width)), width as nat),
{
    let e = Words::Empty;
    let l = seq![dest, value, width];
    assert(top(p.x, 3) == Some((l, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= l);
    }
    let n = width as nat;
    let all = sel_digits(value, width);
    let a = enter(fs, bytes, p, x, id, l, l);
    let head = digits_head(p, id, x, dest, value, width, 0);
    assert(all.take(0) =~= seq![]);
    grown_none(a, dest);
    assert(a == head);
    goes_walks(fs, bytes, p, 1, a);
    let inv = |i: nat, r: Plain| r == digits_head(p, id, x, dest, value, width, i);
    let (steps, ticks, more) = (|i: nat| 23nat, |i: nat| 39nat, |i: nat| 1nat);
    assert forall |i: nat, r: Plain| i < n && #[trigger] inv(i, r) implies
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |s: Plain| inv(i + 1, s)) by {
        digits_round(fs, bytes, p, id, bit, x, dest, value, width, i);
        assert(inv(i + 1, digits_head(p, id, x, dest, value, width, i + 1)));
    }
    let h = p.h.update(dest as int, p.h[dest as int] + all);
    let q = Plain { h, used: p.used + n, ..gave(p, 0, x, p.paid + 12 + 39 * n) };
    let end = |s: Plain| s == q;
    assert(all.take(n as int) =~= all);
    assert forall |r: Plain| #[trigger] inv(n, r) implies segment(fs, bytes, r, 8, 9, 0, end) by {
        let b1 = head_literal(fs, bytes, r, 2, 0, 19);
        let b2 = literal(fs, bytes, b1, 0);
        let b3 = result(fs, bytes, b2, 0);
        goes_walks(fs, bytes, r, 6, b1);
        walks_goes(fs, bytes, r, 6, b1, 1, b2);
        walks_goes(fs, bytes, r, 7, b2, 1, b3);
        assert(end(b3));
    }
    let z = counted(fs, bytes, inv, steps, ticks, more, n, 8, 9, 0, end, head);
    sum_same(23, n);
    walks_on(fs, bytes, p, 1, head, 23 * n + 8, z);
    grown_live(p, dest, all);
    walks_back(fs, bytes, p, x, 0, (9 + 23 * n) as nat, 12 + 39 * n as int, h, n);
}
}
