//! Exact calls of the early clock_slots branches.
use super::*;
use alloc::boxed::Box;
use super::helper_progress::{bit, calls, gave, leaves};
use super::leaf_clock::{divide, kept, kept_by, packed, returned, Scan};
use super::leaf_clock_100::{head_below, stepped};
use super::leaf_code::{ones_code, tail_shape};
use super::leaf_clock_mixed::{mix_args, mix_body, mix_call, mix_enters, mix_most, mix_slots};
use super::leaf_clock_mixed_code::mix_audited;
use super::leaf_scalars::{at, binary_by, binary_of, branch, close, combine, both_bits, enter, goes, goes_on, inner, missing,
    load, mark, moved, neg_goes, one, ones_call, ones_hits, store, tail_call, tail_hits, tail_steps, tail_ticks,
    used_call, used_steps, used_ticks as proof_used_ticks, when};
use super::leaf_walks::{goes_walks, literal, repeat, stores, walks_back, walks_goes, walks_run};
use super::plain::*;
use super::replay_link::safe_chain;

verus! {
pub(super) open spec fn slots_args(sel: u64, a: u64, b: u64, position: u64, x: Words) -> Words {
    Words::Put(position, Box::new(Words::Put(b, Box::new(Words::Put(a,
        Box::new(Words::Put(sel, Box::new(x))))))))
}

spec fn slots_locals(sel: u64, a: u64, b: u64, position: u64) -> Seq<u64> {
    seq![sel, a, b, position, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}

#[verifier::spinoff_prover]
proof fn slots_intro(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, entry: Plain) -> (q: Plain)
    requires slots_three_code(fs, entry.id, neg), entry.pc == 0,
        entry.l.len() == 19, entry.x == Words::Empty,
    ensures goes(fs, bytes, entry, 8, q),
        q == moved(entry, if entry.l[2] == 3 { 8 } else { 103 }, Words::Empty,
            entry.l.update(13, entry.l[1] >> 1), 14),
{
    reveal(slots_three_code);
    let prefix = kept_by(fs, bytes, entry, 1, 1, 6, 13);
    let test = binary_by(fs, bytes, prefix, 2, 3, 10);
    let q = branch(fs, bytes, test, 103, bit(entry.l[2] == 3), Words::Empty);
    goes_on(fs, bytes, entry, 4, prefix, 3, test);
    goes_on(fs, bytes, entry, 7, test, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn slots_enter(fs: Seq<Function>, bytes: Seq<u8>, id: usize, neg: usize, p: Plain,
    x: Words, sel: u64, a: u64, b: u64, position: u64) -> (q: Plain)
    requires slots_three_code(fs, id, neg), calls(fs, p, id),
        p.x == slots_args(sel, a, b, position, x),
    ensures ({
        let args = slots_locals(sel, a, b, position);
        let entry = inner(p, id, x, 0, Words::Empty, args, 4);
        let l = args.update(13, a >> 1);
        &&& goes(fs, bytes, p, 9, q)
        &&& p.turn(fs, bytes) == Turn::Go(entry)
        &&& entry.run(fs, bytes, 8) == Turn::Go(q)
        &&& q == inner(p, id, x, if b == 3 { 8 } else { 103 }, Words::Empty, l, 18)
        &&& 0 <= q.depth && q.depth + id < 128 && q.rest is Above
    }),
{
    reveal(slots_three_code);
    let args = seq![sel, a, b, position];
    let l = slots_locals(sel, a, b, position);
    assert(top(p.x, 4) == Some((args, x))) by {
        reveal_with_fuel(top, 5);
        assert(top(p.x, 4)->Some_0.0 =~= args);
    }
    let entry = enter(fs, bytes, p, x, id, args, l);
    let q = slots_intro(fs, bytes, neg, entry);
    goes_on(fs, bytes, p, 1, entry, 8, q);
    goes_walks(fs, bytes, entry, 8, q);
    walks_run(fs, bytes, entry, 8, q);
    assert(p.turn(fs, bytes) == Turn::Go(entry)) by { reveal_with_fuel(goes, 2); }
    q
}

#[verifier::spinoff_prover]
proof fn three_test(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_three_code(fs, p.id, neg), p.pc == 8, p.l.len() == 19, p.x == Words::Empty,
    ensures goes(fs, bytes, p, 12, q),
        q == (Plain { pc: if slots_three_sparse(p.l[13]) { 20 } else { 44 },
            l: p.l.update(7, first_one(p.l[13])), paid: p.paid + 24, ..p }),
{
    reveal(slots_three_code);
    let v = p.l[13];
    let a = moved(p, 6, Words::Empty, p.l.update(7, first_one(v)), 12);
    assert(goes(fs, bytes, p, 6, a)) by { reveal_with_fuel(goes, 7); }
    let w = v & v.wrapping_add(first_one(v));
    let b = moved(a, 5, one(w), a.l, 11);
    assert(goes(fs, bytes, a, 5, b)) by { reveal_with_fuel(goes, 6); }
    let q = branch(fs, bytes, b, 44, w, Words::Empty);
    goes_on(fs, bytes, p, 6, a, 5, b);
    goes_on(fs, bytes, p, 11, b, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn three_loop_guard(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_three_code(fs, p.id, neg), p.pc == 20, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures goes(fs, bytes, p, if p.l[13] == 0 { 10nat } else { 8nat }, q),
        q == (Plain { pc: if p.l[13] == 0 { 90 } else { 26 }, paid: p.paid + 10, ..p }),
{
    reveal(slots_three_code);
    let head = stepped(fs, bytes, p);
    let a = load(fs, bytes, head, 13);
    let test = bit(p.l[13] == 0);
    neg_goes(fs, bytes, neg, a, Words::Empty, p.l[13]);
    let b = gave(a, test, Words::Empty, a.paid + 7);
    let next = branch(fs, bytes, b, 26, test, Words::Empty);
    goes_on(fs, bytes, p, 1, head, 1, a);
    goes_on(fs, bytes, p, 2, a, 5, b);
    goes_on(fs, bytes, p, 7, b, 1, next);
    if p.l[13] != 0 { return next; }
    let stop = stepped(fs, bytes, next);
    let q = stepped(fs, bytes, stop);
    goes_on(fs, bytes, p, 8, next, 1, stop);
    goes_on(fs, bytes, p, 9, stop, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn three_loop_round(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_three_code(fs, p.id, neg), p.pc == 26, p.l.len() == 19, p.x == Words::Empty,
    ensures goes(fs, bytes, p, 17, q),
        q == (Plain { pc: 20, paid: p.paid + 34,
            l: p.l.update(0, p.l[0] | slots_three_mask(p.l[13])).update(13, p.l[13] >> 1), ..p }),
{
    reveal(slots_three_code);
    let v = p.l[13];
    let pending = Words::Put(28478732096638464, Box::new(one(p.l[0])));
    let a = moved(p, 5, Words::Put(v % 6, Box::new(pending)), p.l, 8);
    assert(goes(fs, bytes, p, 5, a)) by { reveal_with_fuel(goes, 6); }
    let shift = ((v % 6) as u64) << 3;
    assert(shift < 64) by (bit_vector) requires v % 6 < 6, shift == ((v % 6) as u64) << 3;
    let b = moved(a, 3, Words::Put(28478732096638464u64 >> shift, Box::new(one(p.l[0]))), p.l, 9);
    assert(goes(fs, bytes, a, 3, b)) by { reveal_with_fuel(goes, 4); }
    let c = moved(b, 4, Words::Empty, p.l.update(0, p.l[0] | slots_three_mask(v)), 10);
    assert(goes(fs, bytes, b, 4, c)) by { reveal_with_fuel(goes, 5); }
    let d = kept_by(fs, bytes, c, 13, 1, 6, 13);
    let q = repeat(fs, bytes, d, 20);
    goes_on(fs, bytes, p, 5, a, 3, b);
    goes_on(fs, bytes, p, 8, b, 4, c);
    goes_on(fs, bytes, p, 12, c, 4, d);
    goes_on(fs, bytes, p, 16, d, 1, q);
    q
}

spec fn three_rounds(prefix: u64) -> nat
    decreases prefix,
{
    if prefix == 0 { 0 } else { 1 + three_rounds(prefix / 2) }
}

/// The sparse scan pays for a final zero test and at most one round per prefix bit.
proof fn three_scan_bound(sel: u64, prefix: u64, bits: u64)
    requires bits <= 63, prefix >> bits == 0,
    ensures 0 <= slots_three_scan(sel, prefix).1 <= 10 + 44 * (bits as int),
    decreases bits,
{
    slots_three_step(sel, prefix);
    if prefix != 0 {
        assert(bits > 0) by { assert(prefix >> 0 == prefix) by (bit_vector); }
        let remaining = (bits - 1) as u64;
        assert((prefix >> 1) >> remaining == prefix >> bits) by (bit_vector)
            requires bits == remaining + 1, bits <= 63;
        three_scan_bound(sel | slots_three_mask(prefix), prefix >> 1, remaining);
    }
}

#[verifier::spinoff_prover]
proof fn three_sparse(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_three_code(fs, p.id, neg), p.pc == 20, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let v = p.l[13];
        let s = slots_three_scan(p.l[0], v);
        &&& q == (Plain { pc: 90, l: p.l.update(0, s.0).update(13, 0), paid: p.paid + s.1, ..p })
        &&& goes(fs, bytes, p, 25 * three_rounds(v) + 10, q)
    }),
    decreases p.l[13],
{
    let v = p.l[13];
    slots_three_step(p.l[0], v);
    let a = three_loop_guard(fs, bytes, neg, p);
    if v == 0 {
        assert(p.l.update(0, p.l[0]).update(13, 0) =~= p.l);
        return a;
    }
    let b = three_loop_round(fs, bytes, neg, a);
    let next = v >> 1;
    assert(next == v / 2 && next < v) by (bit_vector) requires v > 0, next == v >> 1;
    let q = three_sparse(fs, bytes, neg, b);
    goes_on(fs, bytes, p, 8, a, 17, b);
    goes_on(fs, bytes, p, 25, b, 25 * three_rounds(next) + 10, q);
    assert(q.l =~= p.l.update(0, slots_three_scan(p.l[0], v).0).update(13, 0));
    q
}

spec fn three_offset_steps(prefix: u64, low: u64) -> nat {
    if low <= 1 { 0 }
    else if prefix % 6 == 0 { 10 }
    else { (14 + when(low > 2, 5)) as nat }
}

#[verifier::spinoff_prover]
proof fn three_offset(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_run_code(fs, p.id, neg), p.pc == 65, p.l.len() == 19,
        p.l[7] > 1, p.x == Words::Empty,
    ensures ({
        let v = p.l[13];
        let c = p.l[7];
        let s = if v % 6 == 0 { p.l[0] | 3584 }
            else if c > 2 { (p.l[0] | 34304) | 11520 }
            else { p.l[0] | 34304 };
        &&& goes(fs, bytes, p, three_offset_steps(v, c), q)
        &&& q == (Plain { pc: 89, l: p.l.update(0, s), paid: p.paid + run_middle_ticks(v, c), ..p })
    }),
{
    reveal(slots_run_code);
    let v = p.l[13];
    let c = p.l[7];
    let a = moved(p, 3, one(v % 6), p.l, 6);
    assert(goes(fs, bytes, p, 3, a)) by { reveal_with_fuel(goes, 4); }
    let b = branch(fs, bytes, a, 83, v % 6, Words::Empty);
    goes_on(fs, bytes, p, 3, a, 1, b);
    if v % 6 == 0 {
        let s = kept_by(fs, bytes, b, 0, 3584, 8, 0);
        let e = close(fs, bytes, s);
        let q = close(fs, bytes, e);
        goes_on(fs, bytes, p, 4, b, 4, s);
        goes_on(fs, bytes, p, 8, s, 1, e);
        goes_on(fs, bytes, p, 9, e, 1, q);
        q
    } else {
        let s = kept_by(fs, bytes, b, 0, 34304, 8, 0);
        let t = moved(s, 3, one(bit(c > 2)), s.l, 6);
        assert(goes(fs, bytes, s, 3, t)) by { reveal_with_fuel(goes, 4); }
        let e = mark(fs, bytes, t, 0, 11520, bit(c > 2), Words::Empty);
        let edge = stepped(fs, bytes, e);
        let q = close(fs, bytes, edge);
        let n = (12 + when(c > 2, 5)) as nat;
        goes_on(fs, bytes, p, 4, b, 4, s);
        goes_on(fs, bytes, p, 8, s, 3, t);
        goes_on(fs, bytes, p, 11, t, (1 + when(c > 2, 5)) as nat, e);
        goes_on(fs, bytes, p, n, e, 1, edge);
        goes_on(fs, bytes, p, n + 1, edge, 1, q);
        assert(q.l =~= p.l.update(0, if c > 2 { (p.l[0] | 34304) | 11520 } else { p.l[0] | 34304 }));
        q
    }
}

spec fn three_run_steps(v: u64, low: u64) -> nat {
    (16 + when(v != 0, 5) + when(v != low, 5)) as nat + three_offset_steps(v, low)
}

#[verifier::spinoff_prover]
proof fn three_contiguous(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_run_code(fs, p.id, neg), p.pc == 44, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128, p.l[7] == first_one(p.l[13]),
    ensures ({
        let v = p.l[13];
        &&& goes(fs, bytes, p, three_run_steps(v, p.l[7]), q)
        &&& q == (Plain { pc: 90, l: p.l.update(0, slots_three_run(p.l[0], v)),
            paid: p.paid + run_ticks(v), ..p })
    }),
{
    reveal(slots_run_code);
    reveal(slots_three_return_code);
    reveal(slots_three_code);
    let v = p.l[13];
    let low = p.l[7];
    let a = load(fs, bytes, p, 13);
    let b = mark(fs, bytes, a, 0, 17920, v, Words::Empty);
    let c = binary_of(fs, bytes, b, 13, 7, 10);
    let eq = bit(v == low);
    neg_goes(fs, bytes, neg, c, Words::Empty, eq);
    let test = bit(v != low);
    assert(bit(eq == 0) == test);
    let d = gave(c, test, Words::Empty, c.paid + 7);
    let e = mark(fs, bytes, d, 0, 16640, test, Words::Empty);
    let f = moved(e, 3, one(bit(low > 1)), e.l, 6);
    assert(goes(fs, bytes, e, 3, f)) by { reveal_with_fuel(goes, 4); }
    let g = branch(fs, bytes, f, 89, bit(low > 1), Words::Empty);
    let k = when(v != 0, 5);
    let j = when(v != low, 5);
    goes_on(fs, bytes, p, 1, a, (1 + k) as nat, b);
    goes_on(fs, bytes, p, (2 + k) as nat, b, 3, c);
    goes_on(fs, bytes, p, (5 + k) as nat, c, 5, d);
    goes_on(fs, bytes, p, (10 + k) as nat, d, (1 + j) as nat, e);
    goes_on(fs, bytes, p, (11 + k + j) as nat, e, 3, f);
    goes_on(fs, bytes, p, (14 + k + j) as nat, f, 1, g);
    let n = (15 + k + j) as nat;
    let end = if low > 1 {
        let q = three_offset(fs, bytes, neg, g);
        goes_on(fs, bytes, p, n, g, three_offset_steps(v, low), q);
        q
    } else { g };
    let q = close(fs, bytes, end);
    goes_on(fs, bytes, p, n + three_offset_steps(v, low), end, 1, q);
    assert(q.l =~= p.l.update(0, slots_three_run(p.l[0], v)));
    q
}

#[verifier::spinoff_prover]
proof fn three_finish(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_run_code(fs, p.id, neg), p.pc == 90, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let hit = p.l[1] >> 63 == 0;
        &&& goes(fs, bytes, p, (10 + when(hit, 5)) as nat, q)
        &&& q == (Plain { pc: 101, x: one(p.l[0] | three_zero(p.l[1])),
            l: p.l.update(0, p.l[0] | three_zero(p.l[1])),
            paid: p.paid + 15 + when(hit, 7), ..p })
        &&& at(fs, q, 0) == Kind::Return
    }),
{
    reveal(slots_run_code);
    reveal(slots_three_return_code);
    reveal(slots_three_code);
    let high = p.l[1] >> 63;
    let a = binary_by(fs, bytes, p, 1, 63, 6);
    neg_goes(fs, bytes, neg, a, Words::Empty, high);
    let b = gave(a, bit(high == 0), Words::Empty, a.paid + 7);
    let c = mark(fs, bytes, b, 0, 3584, bit(high == 0), Words::Empty);
    let q = load(fs, bytes, c, 0);
    let n = when(high == 0, 5);
    goes_on(fs, bytes, p, 3, a, 5, b);
    goes_on(fs, bytes, p, 8, b, (1 + n) as nat, c);
    goes_on(fs, bytes, p, (9 + n) as nat, c, 1, q);
    if high != 0 { assert(p.l[0] | 0u64 == p.l[0]) by (bit_vector); }
    q
}

pub(super) closed spec fn slots_three_receipt(sel: u64, a: u64) -> Scan {
    let p = a >> 1;
    let low = first_one(p);
    let sparse = slots_three_sparse(p);
    let s = if sparse { slots_three_scan(sel, p).0 } else { slots_three_run(sel, p) };
    let n = if sparse { 25 * three_rounds(p) + 10 } else { three_run_steps(p, low) };
    let t = if sparse { slots_three_scan(sel, p).1 } else { run_ticks(p) };
    let hit = a >> 63 == 0;
    Scan { value: s | three_zero(a), steps: (32 + when(hit, 5)) as nat + n, ticks: 57 + when(hit, 7) + t }
}

pub(super) proof fn slots_three_receipt_bound(sel: u64, a: u64)
    ensures 0 <= slots_three_receipt(sel, a).ticks <= 2846,
{
    let prefix = a >> 1;
    if slots_three_sparse(prefix) {
        assert(prefix >> 63 == 0) by (bit_vector) requires prefix == a >> 1;
        three_scan_bound(sel, prefix, 63);
    } else {
        assert(0 <= run_ticks(prefix) <= 65);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn slots_three_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, neg: usize, p: Plain,
    x: Words, sel: u64, a: u64, position: u64) -> (q: Plain)
    requires slots_run_code(fs, id, neg), calls(fs, p, id),
        p.x == slots_args(sel, a, 3, position, x),
    ensures ({
        let r = slots_three_receipt(sel, a);
        &&& stores(fs, bytes, p, x, r.value, r.steps, r.ticks, p.h, 0)
        &&& q == gave(p, r.value, x, p.paid + r.ticks)
        &&& exists |cut: Plain| #[trigger] p.run(fs, bytes, (r.steps - 1) as nat) == Turn::Go(cut)
            && cut.id == id && cut.pc == 101 && at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(q)
    }),
{
    reveal(slots_run_code);
    reveal(slots_three_return_code);
    reveal(slots_three_code);
    let enter = slots_enter(fs, bytes, id, neg, p, x, sel, a, 3, position);
    let head = three_test(fs, bytes, neg, enter);
    goes_on(fs, bytes, p, 9, enter, 12, head);
    let v = a >> 1;
    let sparse = slots_three_sparse(v);
    let n = if sparse { 25 * three_rounds(v) + 10 } else { three_run_steps(v, first_one(v)) };
    let stop = if sparse { three_sparse(fs, bytes, neg, head) }
        else { three_contiguous(fs, bytes, neg, head) };
    goes_on(fs, bytes, p, 21, head, n, stop);
    let cut = three_finish(fs, bytes, neg, stop);
    let len = (31 + when(a >> 63 == 0, 5)) as nat + n;
    goes_on(fs, bytes, p, 21 + n, stop, (10 + when(a >> 63 == 0, 5)) as nat, cut);
    goes_walks(fs, bytes, p, len, cut);
    walks_run(fs, bytes, p, len, cut);
    let r = slots_three_receipt(sel, a);
    let q = returned(fs, bytes, cut, r.value);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    walks_goes(fs, bytes, p, len, cut, 1, q);
    walks_back(fs, bytes, p, x, r.value, r.steps, r.ticks, p.h, 0);
    q
}

spec fn power_body_steps(a: u64, b: u64) -> nat {
    let prefix = a >> 1;
    let p = when(prefix != 0, 5);
    if b == 1 { (27 + p + when(a != u64::MAX, 5)) as nat }
    else { (58 + p + when(b != 2 || a != u64::MAX, 5)
        + when(prefix >= b, 5) + when(b >> 63 == 0, 5)) as nat }
}

#[verifier::spinoff_prover]
proof fn power_ready(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_power_code(fs, p.id, neg), p.pc == 103, p.l.len() == 19,
        p.x == Words::Empty, p.l[2] == first_one(p.l[2]), p.l[2] > 0,
    ensures goes(fs, bytes, p, 14, q),
        q == (Plain { pc: if p.l[2] == 1 { 117 } else { 135 },
            l: p.l.update(4, p.l[2]), paid: p.paid + 26, ..p }),
{
    reveal(slots_power_code);
    let v = p.l[2];
    let a = moved(p, 6, Words::Empty, p.l.update(4, v), 12);
    assert(goes(fs, bytes, p, 6, a)) by { reveal_with_fuel(goes, 7); }
    let b = binary_of(fs, bytes, a, 2, 4, 10);
    let c = branch(fs, bytes, b, 185, 1, Words::Empty);
    let d = binary_by(fs, bytes, c, 4, 1, 10);
    let q = branch(fs, bytes, d, 135, bit(v == 1), Words::Empty);
    goes_on(fs, bytes, p, 6, a, 3, b);
    goes_on(fs, bytes, p, 9, b, 1, c);
    goes_on(fs, bytes, p, 10, c, 3, d);
    goes_on(fs, bytes, p, 13, d, 1, q);
    q
}

proof fn power_one(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_power_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 117, p.l.len() == 19, p.x == Words::Empty, p.l[2] == 1,
        p.l[13] == p.l[1] >> 1, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let a = p.l[1];
        let v = slots_power(p.l[0], a, 1);
        let add = when(p.l[13] != 0, 5) + when(a != u64::MAX, 5);
        &&& goes(fs, bytes, p, (13 + add) as nat, q)
        &&& q == (Plain { pc: 183, l: p.l.update(0, v), x: one(v),
            paid: p.paid + power_ticks(a, 1) - 40, ..p })
    }),
{
    reveal(slots_power_code);
    let a = load(fs, bytes, p, 13);
    let b = mark(fs, bytes, a, 0, 16640, p.l[13], Words::Empty);
    let c = binary_by(fs, bytes, b, 1, u64::MAX, 10);
    let eq = bit(p.l[1] == u64::MAX);
    neg_goes(fs, bytes, neg, c, Words::Empty, eq);
    let test = bit(p.l[1] != u64::MAX);
    assert(bit(eq == 0) == test);
    let d = gave(c, test, Words::Empty, c.paid + 7);
    let e = mark(fs, bytes, d, 0, 1536, test, Words::Empty);
    let f = stepped(fs, bytes, e);
    let q = load(fs, bytes, f, 0);
    let i = when(p.l[13] != 0, 5);
    let j = when(p.l[1] != u64::MAX, 5);
    goes_on(fs, bytes, p, 1, a, (1 + i) as nat, b);
    goes_on(fs, bytes, p, (2 + i) as nat, b, 3, c);
    goes_on(fs, bytes, p, (5 + i) as nat, c, 5, d);
    goes_on(fs, bytes, p, (10 + i) as nat, d, (1 + j) as nat, e);
    goes_on(fs, bytes, p, (11 + i + j) as nat, e, 1, f);
    goes_on(fs, bytes, p, (12 + i + j) as nat, f, 1, q);
    assert(first_one(1) == 1) by (bit_vector);
    assert(q.l =~= p.l.update(0, slots_power(p.l[0], p.l[1], 1)));
    q
}

#[verifier::spinoff_prover]
proof fn power_high_head(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_power_code(fs, p.id, neg), p.pc == 135, p.l.len() == 19,
        p.x == Words::Empty, p.l[4] == p.l[2], neg < p.id, neg_code(fs, neg),
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let a = p.l[1];
        let b = p.l[2];
        let s = p.l[0] | 1024;
        let t = if p.l[13] != 0 { s | 4096 } else { s };
        let mark_000 = b != 2 || a != u64::MAX;
        let v = if mark_000 { t | 256 } else { t };
        &&& goes(fs, bytes, p, (24 + when(p.l[13] != 0, 5) + when(mark_000, 5)) as nat, q)
        &&& q == (Plain { pc: 161, l: p.l.update(0, v),
            paid: p.paid + 40 + when(p.l[13] != 0, 7) + when(mark_000, 7), ..p })
    }),
{
    reveal(slots_power_code);
    let a = kept_by(fs, bytes, p, 0, 1024, 8, 0);
    let b = load(fs, bytes, a, 13);
    let c = mark(fs, bytes, b, 0, 4096, p.l[13], Words::Empty);
    let d = binary_by(fs, bytes, c, 4, 2, 10);
    let low = p.l[4] == 2;
    neg_goes(fs, bytes, neg, d, Words::Empty, bit(low));
    assert(bit(bit(low) == 0) == bit(!low));
    let e = gave(d, bit(!low), Words::Empty, d.paid + 7);
    let f = binary_by(fs, bytes, e, 1, u64::MAX, 10);
    let high = p.l[1] == u64::MAX;
    neg_goes(fs, bytes, neg, f, one(bit(!low)), bit(high));
    assert(bit(bit(high) == 0) == bit(!high));
    let g = gave(f, bit(!high), one(bit(!low)), f.paid + 7);
    let h = combine(fs, bytes, g, 8, bit(!low), bit(!high), Words::Empty);
    let test = bit(!low || !high);
    both_bits(!low, !high);
    let q = mark(fs, bytes, h, 0, 256, test, Words::Empty);
    let n = when(p.l[13] != 0, 5);
    let m = when(!low || !high, 5);
    goes_on(fs, bytes, p, 4, a, 1, b);
    goes_on(fs, bytes, p, 5, b, (1 + n) as nat, c);
    goes_on(fs, bytes, p, (6 + n) as nat, c, 3, d);
    goes_on(fs, bytes, p, (9 + n) as nat, d, 5, e);
    goes_on(fs, bytes, p, (14 + n) as nat, e, 3, f);
    goes_on(fs, bytes, p, (17 + n) as nat, f, 5, g);
    goes_on(fs, bytes, p, (22 + n) as nat, g, 1, h);
    goes_on(fs, bytes, p, (23 + n) as nat, h, (1 + m) as nat, q);
    assert(q.l =~= p.l.update(0, q.l[0]));
    q
}

#[verifier::spinoff_prover]
proof fn power_high_tail(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_power_code(fs, p.id, neg), p.pc == 161, p.l.len() == 19,
        p.x == Words::Empty, p.l[4] == p.l[2], neg < p.id, neg_code(fs, neg),
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let b = p.l[2];
        let pfx = p.l[13];
        let s = if pfx >= b { p.l[0] | 16640 } else { p.l[0] };
        let v = if b >> 63 == 0 { s | 512 } else { s };
        let n = when(pfx >= b, 5) + when(b >> 63 == 0, 5);
        &&& goes(fs, bytes, p, (20 + n) as nat, q)
        &&& q == (Plain { pc: 183, x: one(v), l: p.l.update(0, v),
            paid: p.paid + 29 + when(pfx >= b, 7) + when(b >> 63 == 0, 7), ..p })
    }),
{
    reveal(slots_power_code);
    let a = binary_of(fs, bytes, p, 13, 4, 11);
    let low = p.l[13] < p.l[2];
    neg_goes(fs, bytes, neg, a, Words::Empty, bit(low));
    assert(bit(bit(low) == 0) == bit(!low));
    let b = gave(a, bit(!low), Words::Empty, a.paid + 7);
    let c = mark(fs, bytes, b, 0, 16640, bit(!low), Words::Empty);
    let d = binary_by(fs, bytes, c, 4, 63, 6);
    let high = p.l[2] >> 63;
    neg_goes(fs, bytes, neg, d, Words::Empty, high);
    let e = gave(d, bit(high == 0), Words::Empty, d.paid + 7);
    let f = mark(fs, bytes, e, 0, 512, bit(high == 0), Words::Empty);
    let g = close(fs, bytes, f);
    let q = load(fs, bytes, g, 0);
    let i = when(!low, 5);
    let j = when(high == 0, 5);
    goes_on(fs, bytes, p, 3, a, 5, b);
    goes_on(fs, bytes, p, 8, b, (1 + i) as nat, c);
    goes_on(fs, bytes, p, (9 + i) as nat, c, 3, d);
    goes_on(fs, bytes, p, (12 + i) as nat, d, 5, e);
    goes_on(fs, bytes, p, (17 + i) as nat, e, (1 + j) as nat, f);
    goes_on(fs, bytes, p, (18 + i + j) as nat, f, 1, g);
    goes_on(fs, bytes, p, (19 + i + j) as nat, g, 1, q);
    assert(q.l =~= p.l.update(0, q.l[0]));
    q
}

pub(super) closed spec fn slots_power_receipt(sel: u64, a: u64, b: u64) -> Scan {
    Scan { value: slots_power(sel, a, b), steps: 10 + power_body_steps(a, b),
        ticks: 4 + power_ticks(a, b) }
}

pub(super) proof fn slots_power_receipt_bound(sel: u64, a: u64, b: u64)
    ensures 0 <= slots_power_receipt(sel, a, b).ticks <= 141,
{
    assert(0 <= power_ticks(a, b) <= 137);
}

#[verifier::spinoff_prover]
pub(super) proof fn slots_power_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, neg: usize, p: Plain,
    x: Words, sel: u64, a: u64, b: u64, position: u64) -> (q: Plain)
    requires slots_power_code(fs, id, neg), calls(fs, p, id),
        b != 0, b == first_one(b), p.x == slots_args(sel, a, b, position, x),
    ensures ({
        let r = slots_power_receipt(sel, a, b);
        &&& stores(fs, bytes, p, x, r.value, r.steps, r.ticks, p.h, 0)
        &&& q == gave(p, r.value, x, p.paid + r.ticks)
        &&& exists |cut: Plain| #[trigger] p.run(fs, bytes, (r.steps - 1) as nat) == Turn::Go(cut)
            && cut.id == id && cut.pc == 183 && at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(q)
    }),
{
    reveal(slots_power_code);
    reveal(slots_three_code);
    assert(b != 3) by (bit_vector) requires b == first_one(b);
    let entry = slots_enter(fs, bytes, id, neg, p, x, sel, a, b, position);
    let ready = power_ready(fs, bytes, neg, entry);
    goes_on(fs, bytes, p, 9, entry, 14, ready);
    let cut = if b == 1 {
        let q = power_one(fs, bytes, neg, ready);
        goes_on(fs, bytes, p, 23, ready, (power_body_steps(a,b) - 14) as nat, q);
        q
    } else {
        let high = power_high_head(fs, bytes, neg, ready);
        let q = power_high_tail(fs, bytes, neg, high);
        let n = (24 + when(a >> 1 != 0, 5) + when(b != 2 || a != u64::MAX, 5)) as nat;
        let m = (20 + when(a >> 1 >= b, 5) + when(b >> 63 == 0, 5)) as nat;
        goes_on(fs, bytes, p, 23, ready, n, high);
        goes_on(fs, bytes, p, 23 + n, high, m, q);
        assert(q.x == one(slots_power(sel, a, b)));
        q
    };
    let len = 9 + power_body_steps(a, b);
    let r = slots_power_receipt(sel, a, b);
    goes_walks(fs, bytes, p, len, cut);
    walks_run(fs, bytes, p, len, cut);
    let q = returned(fs, bytes, cut, r.value);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    walks_goes(fs, bytes, p, len, cut, 1, q);
    walks_back(fs, bytes, p, x, r.value, r.steps, r.ticks, p.h, 0);
    q
}

pub(super) open spec fn slots_modulus(b: u64) -> u64 {
    if b >> 63 != 0 { u64::MAX } else { b << 1 }
}

#[verifier::spinoff_prover]
proof fn slots_general_entry(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_late_code(fs, p.id, neg), p.pc == 103, p.l.len() == 19, p.x == Words::Empty,
        p.l[2] != 0, p.l[2] != first_one(p.l[2]),
    ensures ({
        let b = p.l[2];
        let low = first_one(b);
        let high = b >> 63 != 0;
        &&& goes(fs, bytes, p, if high { 17nat } else { 19nat }, q)
        &&& q == (Plain { pc: 197, l: p.l.update(4, low).update(5, slots_modulus(b)),
            paid: p.paid + if high { 28int } else { 33int }, ..p })
        &&& 0 < q.l[4] && 0 < q.l[5]
    }),
{
    reveal(slots_late_code);
    reveal(slots_power_code);
    let b = p.l[2];
    let low = first_one(b);
    let a = moved(p, 6, Words::Empty, p.l.update(4, low), 12);
    assert(goes(fs, bytes, p, 6, a)) by { reveal_with_fuel(goes, 7); }
    let cmp = binary_of(fs, bytes, a, 2, 4, 10);
    let start = branch(fs, bytes, cmp, 185, 0, Words::Empty);
    goes_on(fs, bytes, p, 6, a, 3, cmp);
    goes_on(fs, bytes, p, 9, cmp, 1, start);
    let v = binary_by(fs, bytes, start, 2, 63, 6);
    let high = b >> 63;
    let next = branch(fs, bytes, v, 192, high, Words::Empty);
    goes_on(fs, bytes, p, 10, start, 3, v);
    goes_on(fs, bytes, p, 13, v, 1, next);
    let q = if high != 0 {
        let lit = literal(fs, bytes, next, u64::MAX);
        let put = store(fs, bytes, lit, 5, u64::MAX, Words::Empty);
        let out = stepped(fs, bytes, put);
        goes_on(fs, bytes, p, 14, next, 1, lit);
        goes_on(fs, bytes, p, 15, lit, 1, put);
        goes_on(fs, bytes, p, 16, put, 1, out);
        out
    } else {
        let put = kept_by(fs, bytes, next, 2, 1, 5, 5);
        let out = close(fs, bytes, put);
        goes_on(fs, bytes, p, 14, next, 4, put);
        goes_on(fs, bytes, p, 18, put, 1, out);
        out
    };
    assert(low != 0 && slots_modulus(b) != 0) by (bit_vector)
        requires b != 0, low == first_one(b);
    q
}

/// Late position seeds all the easy slots before the remaining scans.
#[verifier::spinoff_prover]
proof fn slots_late_gate(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_late_code(fs, p.id, neg), p.pc == 197, p.l.len() == 19, p.x == Words::Empty,
        neg < p.id, neg_code(fs, neg), 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let late = p.l[3] > 1;
        let even = p.l[4] != 1;
        let s = if even { (p.l[0] | 20224) | 4096 } else { p.l[0] | 20224 };
        &&& goes(fs, bytes, p, if late { (18 + when(even, 5)) as nat } else { 4nat }, q)
        &&& if late {
            &&& q == (Plain { pc: 322, l: p.l.update(0, s), paid: p.paid + 28 + when(even, 7), ..p })
            &&& q.l[0] & 20224 == 20224
        } else {
            q == moved(p, 19, Words::Empty, p.l, 7)
        }
    }),
{
    reveal(slots_late_code);
    let late = p.l[3] > 1;
    let a = moved(p, 3, one(bit(late)), p.l, 6);
    assert(goes(fs, bytes, p, 3, a)) by { reveal_with_fuel(goes, 4); }
    let b = branch(fs, bytes, a, 216, bit(late), Words::Empty);
    goes_on(fs, bytes, p, 3, a, 1, b);
    if !late { return b; }
    let seeded = kept_by(fs, bytes, b, 0, 20224, 8, 0);
    let c = binary_by(fs, bytes, seeded, 4, 1, 10);
    let e = p.l[4] != 1;
    neg_goes(fs, bytes, neg, c, Words::Empty, bit(!e));
    assert(bit(bit(!e) == 0) == bit(e));
    let d = gave(c, bit(e), Words::Empty, c.paid + 7);
    let marked = mark(fs, bytes, d, 0, 4096, bit(e), Words::Empty);
    let q = stepped(fs, bytes, marked);
    goes_on(fs, bytes, p, 4, b, 4, seeded);
    goes_on(fs, bytes, p, 8, seeded, 3, c);
    goes_on(fs, bytes, p, 11, c, 5, d);
    goes_on(fs, bytes, p, 16, d, (1 + when(e, 5)) as nat, marked);
    goes_on(fs, bytes, p, (17 + when(e, 5)) as nat, marked, 1, q);
    let v = p.l[0];
    assert(q.l =~= p.l.update(0, q.l[0]));
    assert(((v | 20224) | 4096) & 20224 == 20224 && (v | 20224) & 20224 == 20224)
        by (bit_vector);
    q
}

/// This split is valid without trusting an observer. The missing-one test
/// either returns or exposes the real general scans with the original frame.
#[verifier::spinoff_prover]
proof fn slots_mask_gate(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires slots_late_code(fs, p.id, neg), p.pc == 322, p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let full = p.l[0] & 65280 == 65280;
        &&& goes(fs, bytes, p, if full { 7nat } else { 6nat }, q)
        &&& if full {
            &&& q == (Plain { pc: 329, x: one(p.l[0]), paid: p.paid + 13, ..p })
            &&& at(fs, q, 0) == Kind::Return
        } else { q == moved(p, 9, Words::Empty, p.l, 12) }
    }),
{
    reveal(slots_late_code);
    let full = p.l[0] & 65280 == 65280;
    let a = binary_by(fs, bytes, p, 0, 65280, 7);
    let b = moved(a, 2, one(bit(full)), a.l, 5);
    assert(goes(fs, bytes, a, 2, b)) by { reveal_with_fuel(goes, 3); }
    let next = branch(fs, bytes, b, 331, bit(full), Words::Empty);
    goes_on(fs, bytes, p, 3, a, 2, b);
    goes_on(fs, bytes, p, 5, b, 1, next);
    if !full { return next; }
    let q = load(fs, bytes, next, 0);
    goes_on(fs, bytes, p, 6, next, 1, q);
    q
}

spec fn slots_accum_round_state(l: Seq<u64>) -> Seq<u64> {
    let n = l[13] % l[5];
    let d = n.wrapping_sub(l[2]);
    let keep = n & d;
    l.update(6,n).update(7,d).update(11,keep).update(8,l[8] | keep)
        .update(9,l[9] | (n ^ keep)).update(13,l[13] >> 1)
}

spec fn slots_accum_walk(l: Seq<u64>, cap: nat) -> (Seq<u64>,nat)
    decreases cap,
{
    if cap == 0 || l[13] < l[17] { (l,0) }
    else {
        let (z, n) = slots_accum_walk(slots_accum_round_state(l),(cap - 1) as nat);
        (z, n + 1)
    }
}

#[verifier::spinoff_prover]
proof fn slots_accum_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires accum_code(fs,p.id,neg), p.pc == 940, p.l.len() == 19,
        p.x == Words::Empty, p.l[5] != 0,
    ensures goes(fs,bytes,p,27,q),
        q == (Plain { pc: 933, l: slots_accum_round_state(p.l), paid: p.paid + 47, ..p }),
        q.l[14] == p.l[14],
{
    let empty = Words::Empty;
    let a = load(fs,bytes,p,13);
    let b = load(fs,bytes,a,5);
    let c = divide(fs,bytes,b,4,p.l[13],p.l[5],empty);
    let n = p.l[13] % p.l[5];
    let saved = store(fs,bytes,c,6,n,empty);
    let d = kept(fs,bytes,saved,6,2,1,7);
    let keep = kept(fs,bytes,d,6,7,7,11);
    let e = kept(fs,bytes,keep,8,11,8,8);
    let delta = n ^ keep.l[11];
    let f = load(fs,bytes,e,9);
    let g = binary_of(fs,bytes,f,6,11,9);
    let h = combine(fs,bytes,g,8,p.l[9],delta,empty);
    let i = store(fs,bytes,h,9,p.l[9] | delta,empty);
    let shift = kept_by(fs,bytes,i,13,1,6,13);
    let q = repeat(fs,bytes,shift,933);
    goes_on(fs,bytes,p,1,a,1,b);
    goes_on(fs,bytes,p,2,b,1,c);
    goes_on(fs,bytes,p,3,c,1,saved);
    goes_on(fs,bytes,p,4,saved,4,d);
    goes_on(fs,bytes,p,8,d,4,keep);
    goes_on(fs,bytes,p,12,keep,4,e);
    goes_on(fs,bytes,p,16,e,1,f);
    goes_on(fs,bytes,p,17,f,3,g);
    goes_on(fs,bytes,p,20,g,1,h);
    goes_on(fs,bytes,p,21,h,1,i);
    goes_on(fs,bytes,p,22,i,4,shift);
    goes_on(fs,bytes,p,26,shift,1,q);
    q
}

#[verifier::spinoff_prover]
proof fn slots_accum_goes(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, cap: nat) -> (q: Plain)
    requires accum_code(fs,p.id,neg), p.pc == 933, p.l.len() == 19, p.x == Words::Empty,
        p.l[5] != 0, cap <= 63, p.l[13] >> (cap as u64) < p.l[17],
    ensures ({
        let (l,n) = slots_accum_walk(p.l,cap);
        &&& goes(fs,bytes,p,32*n+6,q)
        &&& q == (Plain { pc: 967, l, paid: p.paid + 55*n + 8, ..p })
        &&& q.l.len() == 19 && q.l[13] < p.l[17] && n <= cap
        &&& q.l[14] == p.l[14]
    }),
    decreases cap,
{
    let stop = p.l[17];
    let v = p.l[13];
    let head = stepped(fs,bytes,p);
    let cmp = binary_of(fs,bytes,head,13,17,11);
    let a = branch(fs,bytes,cmp,940,bit(v < stop),Words::Empty);
    goes_on(fs,bytes,p,1,head,3,cmp);
    goes_on(fs,bytes,p,4,cmp,1,a);
    if v < stop {
        let q = stepped(fs,bytes,a);
        goes_on(fs,bytes,p,5,a,1,q);
        return q;
    }
    assert(cap > 0) by { assert(v >> 0 == v) by (bit_vector); }
    let b = slots_accum_round(fs,bytes,a,neg);
    let k = (cap - 1) as nat;
    let (h,j) = (k as u64, cap as u64);
    assert((v >> 1) >> h == v >> j) by (bit_vector) requires j == h + 1, j <= 63;
    let q = slots_accum_goes(fs,bytes,b,neg,k);
    let (_,n) = slots_accum_walk(b.l,k);
    goes_on(fs,bytes,p,5,a,27,b);
    goes_on(fs,bytes,p,32,b,32*n+6,q);
    q
}

/// The independently executed accumulation loop delivers the actual
/// clock_ones call site PC971 with the existing four arguments.
#[verifier::spinoff_prover]
proof fn slots_accum_to_ones(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires accum_code(fs,p.id,neg), p.pc == 933, p.l.len() == 19, p.x == Words::Empty,
        p.l[5] != 0, p.l[17] != 0, p.l[13] < 9223372036854775808,
    ensures ({
        let (l,n) = slots_accum_walk(p.l,63);
        &&& goes(fs,bytes,p,32*n+10,q)
        &&& q == (Plain { pc: 971, l,
            x: slots_args(l[0],l[2],l[8],l[9],Words::Empty), paid:p.paid+55*n+12, ..p })
        &&& q.l.len() == 19
        &&& n <= 63 && q.l[13] < p.l[17]
        &&& q.l[14] == p.l[14]
    }),
{
    let v = p.l[13];
    assert(v >> 63 == 0) by (bit_vector) requires v < 9223372036854775808;
    let stop = slots_accum_goes(fs,bytes,p,neg,63);
    let (_,n) = slots_accum_walk(p.l,63);
    let a = load(fs,bytes,stop,0);
    let b = load(fs,bytes,a,2);
    let c = load(fs,bytes,b,8);
    let q = load(fs,bytes,c,9);
    goes_on(fs,bytes,p,32*n+6,stop,1,a);
    goes_on(fs,bytes,p,32*n+7,a,1,b);
    goes_on(fs,bytes,p,32*n+8,b,1,c);
    goes_on(fs,bytes,p,32*n+9,c,1,q);
    q
}

spec fn slots_end_receipt(l: Seq<u64>) -> Scan {
    let (sel,a,top,prefix) = (l[0],l[1],l[14],l[13]);
    if top == 0 { Scan { value: sel, steps: 4, ticks: 3 } }
    else { Scan { value: tail_word(sel,a,top,prefix), steps: 7 + tail_steps(a,top,prefix),
        ticks: 6 + tail_ticks(a,top,prefix) } }
}

// The branch at PC974 either loads the mask or executes the real
// clock_tail call. Its receipt already includes the four argument pops.
proof fn slots_end_receipt_bound(l: Seq<u64>)
    requires l.len() == 19,
    ensures 0 < slots_end_receipt(l).ticks <= if l[14] == 0 { 3int } else { 134int },
{
    if l[14] != 0 {
        let (a, top, prefix) = (l[1], l[14], l[13]);
        assert(0 <= tail_hits(a, prefix) <= 3);
        assert(69 <= tail_ticks(a, top, prefix) <= 128);
    }
}

#[verifier::spinoff_prover]
proof fn slots_end(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain,Plain))
    requires slots_ones_code(fs,p.id,neg,used), tail_shape(fs,tail_id(fs,p.id),neg),
        p.pc == 974, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = slots_end_receipt(p.l);
        &&& p.run(fs,bytes,(r.steps-1) as nat) == Turn::Go(out.0)
        &&& p.run(fs,bytes,r.steps) == Turn::Go(out.1)
        &&& p.safe(fs, bytes, r.steps)
        &&& out.0.id == p.id && (out.0.pc == 981 && at(fs,out.0,0) == Kind::Return
            || out.0.pc == 984 && at(fs,out.0,0) == Kind::Finish)
        &&& out.0.turn(fs,bytes) == Turn::Go(out.1)
        &&& out.1 == leaves(p,r.value,p.paid+r.ticks)
        &&& out.1.paid-p.paid == r.ticks
        &&& 0 < out.1.paid-p.paid <= if p.l[14] == 0 { 3int } else { 134int }
    }),
{
    reveal(slots_ones_code);
    reveal(slots_top_code);
    reveal(slots_single_code);
    reveal(accum_code);
    slots_end_receipt_bound(p.l);
    let z = Words::Empty;
    let (sel,a,top,prefix) = (p.l[0],p.l[1],p.l[14],p.l[13]);
    let arg = load(fs,bytes,p,14);
    let branch = branch(fs,bytes,arg,983,top,z);
    goes_on(fs,bytes,p,1,arg,1,branch);
    if top == 0 {
        let cut = load(fs,bytes,branch,0);
        let q = leaves(p,sel,p.paid+3);
        assert(goes(fs,bytes,cut,1,q)) by { reveal_with_fuel(goes,2); }
        goes_on(fs,bytes,p,2,branch,1,cut);
        goes_walks(fs,bytes,p,3,cut);
        walks_run(fs,bytes,p,3,cut);
        walks_goes(fs,bytes,p,3,cut,1,q);
        walks_run(fs,bytes,p,4,q);
        (cut,q)
    } else {
        let s = load(fs,bytes,branch,0);
        let b = load(fs,bytes,s,1);
        let c = load(fs,bytes,b,14);
        let call = load(fs,bytes,c,13);
        goes_on(fs,bytes,p,2,branch,1,s);
        goes_on(fs,bytes,p,3,s,1,b);
        goes_on(fs,bytes,p,4,b,1,c);
        goes_on(fs,bytes,p,5,c,1,call);
        goes_walks(fs,bytes,p,6,call);
        walks_run(fs,bytes,p,6,call);
        tail_call(fs,bytes,tail_id(fs,p.id),neg,call,z,sel,a,top,prefix);
        let r = slots_end_receipt(p.l);
        let cut = gave(call,r.value,z,call.paid+tail_ticks(a,top,prefix));
        p.chain(fs,bytes,6,call,tail_steps(a,top,prefix));
        safe_chain(fs, bytes, p, 6, call, tail_steps(a, top, prefix));
        let q = returned(fs,bytes,cut,r.value);
        assert(cut.run(fs,bytes,1) == Turn::Go(q)) by {
            reveal_with_fuel(goes,2);
            reveal_with_fuel(Plain::run,2);
        }
        p.chain(fs,bytes,(r.steps-1) as nat,cut,1);
        goes_walks(fs, bytes, cut, 1, q);
        walks_run(fs, bytes, cut, 1, q);
        safe_chain(fs, bytes, p, (r.steps - 1) as nat, cut, 1);
        (cut,q)
    }
}

spec fn slots_accum_receipt(l: Seq<u64>) -> Scan {
    let (z,n) = slots_accum_walk(l,63);
    let v = accum_bits(z[0],z[2],z[8],z[9]);
    let h = ones_hits(z[2],z[8],z[9]);
    slots_end_receipt(z.update(0,v)).after(32*n+31+(5*h) as nat,55*n+46+7*h)
}

/// The multi-slot accumulation arm independently reaches 84's actual
/// final Return/Finish, using the checked clock_ones and clock_tail leaves.
#[verifier::spinoff_prover]
proof fn slots_accum_returns(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain,Plain))
    requires slots_ones_code(fs,p.id,neg,used), tail_shape(fs,tail_id(fs,p.id),neg),
        ones_code(fs,accum_id(fs,p.id)), p.pc == 933, p.l.len() == 19, p.x == Words::Empty,
        p.l[5] != 0, p.l[17] != 0, p.l[13] < 9223372036854775808,
        p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = slots_accum_receipt(p.l);
        &&& p.run(fs,bytes,(r.steps-1) as nat) == Turn::Go(out.0)
        &&& p.run(fs,bytes,r.steps) == Turn::Go(out.1)
        &&& p.safe(fs, bytes, r.steps)
        &&& out.0.id == p.id && (out.0.pc == 981 && at(fs,out.0,0) == Kind::Return
            || out.0.pc == 984 && at(fs,out.0,0) == Kind::Finish)
        &&& out.0.turn(fs,bytes) == Turn::Go(out.1)
        &&& out.1 == leaves(p,r.value,p.paid+r.ticks)
        &&& out.1.paid-p.paid == r.ticks
        &&& 0 < out.1.paid-p.paid <= if p.l[14] == 0 { 3535int } else { 3666int }
    }),
{
    reveal(slots_ones_code);
    let call = slots_accum_to_ones(fs,bytes,p,neg);
    let (l,n) = slots_accum_walk(p.l,63);
    let e = Words::Empty;
    goes_walks(fs,bytes,p,32*n+10,call);
    walks_run(fs,bytes,p,32*n+10,call);
    ones_call(fs,bytes,accum_id(fs,p.id),call,e,l[0],l[2],l[8],l[9]);
    let v = accum_bits(l[0],l[2],l[8],l[9]);
    let h = ones_hits(l[2],l[8],l[9]);
    let m = (19 + 5*h) as nat;
    let resumed = gave(call,v,e,call.paid+33+7*h);
    let a = store(fs,bytes,resumed,0,v,e);
    let next = close(fs,bytes,a);
    goes_on(fs,bytes,resumed,1,a,1,next);
    goes_walks(fs,bytes,resumed,2,next);
    walks_run(fs,bytes,resumed,2,next);
    p.chain(fs,bytes,32*n+10,call,m);
    safe_chain(fs, bytes, p, 32*n+10, call, m);
    p.chain(fs,bytes,32*n+10+m,resumed,2);
    safe_chain(fs, bytes, p, 32*n+10+m, resumed, 2);
    let out = slots_end(fs,bytes,next,neg,used);
    let after = slots_end_receipt(next.l);
    assert(next.l[14] == call.l[14]);
    assert(0 <= h <= 3 && n <= 63);
    assert(next.paid == p.paid + 55*n + 46 + 7*h);
    p.chain(fs,bytes,32*n+12+m,next,(after.steps-1) as nat);
    p.chain(fs,bytes,32*n+12+m,next,after.steps);
    safe_chain(fs, bytes, p, 32*n+12+m, next, after.steps);
    out
}

/// Start at the actual easy-mask guard and return to the same saved caller.
#[verifier::spinoff_prover]
proof fn slots_accum_from_909(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, Plain))
    requires slots_ones_code(fs,p.id,neg,used), tail_shape(fs,tail_id(fs,p.id),neg),
        ones_code(fs,accum_id(fs,p.id)), neg_code(fs,neg), neg < p.id,
        p.pc == 909, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128, p.l[0] & 20224u64 == 20224u64,
        p.l[5] != 0, p.l[17] != 0, p.l[13] < 9223372036854775808u64,
    ensures ({
        let r = slots_accum_receipt(p.l).after(11,19);
        let (cut,q) = out;
        &&& super::fence::stays(fs, bytes, p, (r.steps-1) as nat, p.depth, p.id, -1)
        &&& p.run(fs,bytes,(r.steps-1) as nat) == Turn::Go(cut)
        &&& p.run(fs,bytes,r.steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, r.steps)
        &&& cut.id == p.id && cut.depth == p.depth
        &&& (cut.pc == 981 && at(fs,cut,0) == Kind::Return
            || cut.pc == 984 && at(fs,cut,0) == Kind::Finish)
        &&& cut.turn(fs,bytes) == Turn::Go(q)
        &&& q == leaves(p,r.value,p.paid+r.ticks)
        &&& q.paid-p.paid == r.ticks
        &&& 0 < q.paid-p.paid <= if p.l[14] == 0 { 3554int } else { 3685int }
        &&& q.h == p.h && q.used == p.used
    }),
{
    reveal(slots_ones_code);
    reveal(slots_single_code);
    let ready = slots_accum_gate(fs,bytes,p,neg);
    let out = slots_accum_returns(fs,bytes,ready,neg,used);
    let r = slots_accum_receipt(p.l);
    assert(ready.l == p.l && ready.paid == p.paid+19);
    assert(r.steps > 0);
    let prior = (r.steps-1) as nat;
    goes_walks(fs,bytes,p,11,ready);
    walks_run(fs,bytes,p,11,ready);
    p.chain(fs,bytes,11,ready,prior);
    p.chain(fs,bytes,11,ready,r.steps);
    safe_chain(fs, bytes, p, 11, ready, r.steps);
    assert(out.0.depth == p.depth);

    let fenced = Plain { rest: super::fence::stopping_parent(p.rest, 0, p.id, 984), ..p };
    let entered = slots_accum_gate(fs,bytes,fenced,neg);
    let (cut,q) = slots_accum_returns(fs,bytes,entered,neg,used);
    assert(q.depth == p.depth-1);
    assert(cut.depth == p.depth);
    goes_walks(fs,bytes,fenced,11,entered);
    walks_run(fs,bytes,fenced,11,entered);
    fenced.chain(fs,bytes,11,entered,prior);
    super::fence::prefix_stays_with_stopping_parent(fs, bytes, p, p.id, p.depth, 984, 11+prior, cut);
    out
}

/// Probing retains a nonzero threshold for each class of missing bits.
/// PC785 picks the minimum nonzero threshold, then writes it to stop.
/// From PC644 the actual frame either skips the probe, inspects the
/// remaining columns directly, or computes more flags before PC719.
#[verifier::spinoff_prover]
proof fn slots_probe_entry(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_probe_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 644, p.l.len() == 19, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let select = p.l[0];
        let missing = outstanding(select);
        let enabled = p.l[14] == 0 && select & 20224u64 == 20224u64;
        let multiple = missing & missing.wrapping_sub(1) != 0;
        let pc = if !enabled { 805usize } else if multiple { 665usize } else { 719usize };
        &&& goes(fs, bytes, p, if enabled { 25nat } else { 19nat }, q)
        &&& q == (Plain { pc, l: p.l.update(10, missing),
            paid: p.paid + if enabled { 48int } else { 36int }, ..p })
        &&& enabled ==> missing & !45056u64 == 0
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    reveal(outstanding);
    let empty = Words::Empty;
    let select = p.l[0];
    let missing = outstanding(select);
    let top_zero = p.l[14] == 0;
    let easy_full = select & 20224u64 == 20224u64;
    let enabled = top_zero && easy_full;
    let init = packed(fs, bytes, p, 0, 65280, 7, 65280, 9, 10);
    let top = load(fs, bytes, init, 14);
    neg_goes(fs, bytes, neg, top, empty, p.l[14]);
    let check_easy = gave(top, bit(top_zero), empty, top.paid + 7);
    let easy = binary_by(fs, bytes, check_easy, 0, 20224, 7);
    let want = literal(fs, bytes, easy, 20224);
    let equal = combine(fs, bytes, want, 10, select & 20224u64, 20224, one(bit(top_zero)));
    let check_probe = combine(fs, bytes, equal, 7, bit(top_zero), bit(easy_full), empty);
    assert(bit(top_zero) & bit(easy_full) == bit(enabled)) by (bit_vector)
        requires enabled == (top_zero && easy_full);
    let start = branch(fs, bytes, check_probe, 805, bit(enabled), empty);
    goes_on(fs, bytes, p, 6, init, 1, top);
    goes_on(fs, bytes, p, 7, top, 5, check_easy);
    goes_on(fs, bytes, p, 12, check_easy, 3, easy);
    goes_on(fs, bytes, p, 15, easy, 1, want);
    goes_on(fs, bytes, p, 16, want, 1, equal);
    goes_on(fs, bytes, p, 17, equal, 1, check_probe);
    goes_on(fs, bytes, p, 18, check_probe, 1, start);
    if !enabled {
        return start;
    }
    assert(missing & !45056u64 == 0) by (bit_vector)
        requires select & 20224u64 == 20224u64,
            missing == (select & 65280u64) ^ 65280u64;
    let first = load(fs, bytes, start, 10);
    let less = binary_by(fs, bytes, first, 10, 1, 1);
    let both = combine(fs, bytes, less, 7, missing, missing.wrapping_sub(1), empty);
    let q = branch(fs, bytes, both, 719, missing & missing.wrapping_sub(1), empty);
    goes_on(fs, bytes, p, 19, start, 1, first);
    goes_on(fs, bytes, p, 20, first, 3, less);
    goes_on(fs, bytes, p, 23, less, 1, both);
    goes_on(fs, bytes, p, 24, both, 1, q);
    q
}

/// The multiple-column path prepares the three values used by the actual
/// flag tests without changing the selected mask or caller frame.
#[verifier::spinoff_prover]
proof fn slots_probe_flag_inputs(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_probe_code(fs, p.id, neg), p.pc == 665,
        p.l.len() == 19, p.x == Words::Empty, p.l[5] != 0,
    ensures ({
        let n = p.l[13] % p.l[5];
        let c = n.wrapping_sub(p.l[2]);
        let mask = (n | p.l[2]) ^ p.l[2];
        &&& goes(fs, bytes, p, 14, q)
        &&& q == moved(p, 14, Words::Empty, p.l.update(6, n).update(7, c).update(11, mask), 26)
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    let empty = Words::Empty;
    let n = p.l[13] % p.l[5];
    let c = n.wrapping_sub(p.l[2]);
    let mask = (n | p.l[2]) ^ p.l[2];
    let a = load(fs, bytes, p, 13);
    let b = load(fs, bytes, a, 5);
    let r = divide(fs, bytes, b, 4, p.l[13], p.l[5], empty);
    let n_set = store(fs, bytes, r, 6, n, empty);
    let c_set = kept(fs, bytes, n_set, 6, 2, 1, 7);
    let mask_result = missing(fs, bytes, c_set, 6, 2);
    let q = store(fs, bytes, mask_result, 11, mask, empty);
    goes_on(fs, bytes, p, 1, a, 1, b);
    goes_on(fs, bytes, p, 2, b, 1, r);
    goes_on(fs, bytes, p, 3, r, 1, n_set);
    goes_on(fs, bytes, p, 4, n_set, 4, c_set);
    goes_on(fs, bytes, p, 8, c_set, 5, mask_result);
    goes_on(fs, bytes, p, 13, mask_result, 1, q);
    assert(q.l =~= p.l.update(6, n).update(7, c).update(11, mask));
    q
}

/// The three real guards share the same frame and can only add flags.
#[verifier::spinoff_prover]
proof fn slots_probe_flag_marks(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_probe_code(fs, p.id, neg), p.pc == 679,
        p.l.len() == 19, p.x == Words::Empty,
        p.l[7] == p.l[6].wrapping_sub(p.l[2]),
        p.l[11] == (p.l[6] | p.l[2]) ^ p.l[2],
    ensures ({
        let (n, b, c, mask) = (p.l[6], p.l[2], p.l[7], p.l[11]);
        let first = mask & c != 0;
        let second = (mask | c) ^ c != 0;
        let third = (n & b) & c != 0;
        let extra = when(first, 1) + when(second, 1) + when(third, 1);
        &&& goes(fs, bytes, p, (16 + 5*extra) as nat, q)
        &&& q == moved(p, 31, Words::Empty, p.l.update(0, probe_bits(p.l[0], n, b)), 31 + 7*extra)
        &&& p.l[0] & 20224u64 == 20224u64 ==> q.l[0] & 20224u64 == 20224u64
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    reveal(probe_bits);
    let empty = Words::Empty;
    let (n, b, c, mask) = (p.l[6], p.l[2], p.l[7], p.l[11]);
    let m = mask & c;
    let d = (mask | c) ^ c;
    let f = (n & b) & c;
    let a = binary_of(fs, bytes, p, 11, 7, 7);
    let first = mark(fs, bytes, a, 0, 4096, m, empty);
    let test = missing(fs, bytes, first, 11, 7);
    let second = mark(fs, bytes, test, 0, 8192, d, empty);
    let divisor = binary_of(fs, bytes, second, 6, 2, 7);
    let correction = load(fs, bytes, divisor, 7);
    let both = combine(fs, bytes, correction, 7, n & b, c, empty);
    let q = mark(fs, bytes, both, 0, 32768, f, empty);
    let x = when(m != 0, 5);
    let y = when(d != 0, 5);
    let z = when(f != 0, 5);
    goes_on(fs, bytes, p, 3, a, (1+x) as nat, first);
    goes_on(fs, bytes, p, (4+x) as nat, first, 5, test);
    goes_on(fs, bytes, p, (9+x) as nat, test, (1+y) as nat, second);
    goes_on(fs, bytes, p, (10+x+y) as nat, second, 3, divisor);
    goes_on(fs, bytes, p, (13+x+y) as nat, divisor, 1, correction);
    goes_on(fs, bytes, p, (14+x+y) as nat, correction, 1, both);
    goes_on(fs, bytes, p, (15+x+y) as nat, both, (1+z) as nat, q);
    if p.l[0] & 20224u64 == 20224u64 {
        slots_keep_easy(p.l[0], 4096);
        assert(first.l[0] & 20224u64 == 20224u64);
        slots_keep_easy(first.l[0], 8192);
        assert(second.l[0] & 20224u64 == 20224u64);
        slots_keep_easy(second.l[0], 32768);
    }
    assert(q.l =~= p.l.update(0, probe_bits(p.l[0], n, b)));
    q
}

/// After recomputing flags, clear the temporary and enter the same
/// threshold checks as the single-column path.
#[verifier::spinoff_prover]
proof fn slots_probe_flag_commit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_probe_code(fs, p.id, neg), p.pc == 710,
        p.l.len() == 19, p.x == Words::Empty, p.l[0] & 20224u64 == 20224u64,
    ensures goes(fs, bytes, p, 9, q),
        q == moved(p, 9, Words::Empty, p.l.update(11, 0).update(10, outstanding(p.l[0])), 14),
        q.l[10] & !45056u64 == 0,
{
    reveal(slots_probe_code);
    reveal(probe_op);
    reveal(outstanding);
    let empty = Words::Empty;
    let select = p.l[0];
    let zero = literal(fs, bytes, p, 0);
    let clear = store(fs, bytes, zero, 11, 0, empty);
    let refresh = packed(fs, bytes, clear, 0, 65280, 7, 65280, 9, 10);
    let q = close(fs, bytes, refresh);
    goes_on(fs, bytes, p, 1, zero, 1, clear);
    goes_on(fs, bytes, p, 2, clear, 6, refresh);
    goes_on(fs, bytes, p, 8, refresh, 1, q);
    let remain = q.l[10];
    assert(remain & !45056u64 == 0) by (bit_vector)
        requires select & 20224u64 == 20224u64,
            remain == (select & 65280u64) ^ 65280u64;
    q
}

spec fn slots_probe_stop(gap: u64, second: u64) -> u64 {
    if gap == 0 || (second != 0 && second < gap) { second } else { gap }
}

spec fn slots_probe_steps(gap: u64, second: u64) -> nat {
    if gap == 0 || second == 0 { 13 }
    else { (18 + when(second < gap,3)) as nat }
}

spec fn slots_probe_ticks(gap: u64, second: u64) -> int {
    if gap == 0 { 13 }
    else if second == 0 { 13 }
    else { 20 + when(second < gap,2) }
}

#[verifier::spinoff_prover]
proof fn slots_probe_choose(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires slots_probe_code(fs,p.id,neg), neg_code(fs,neg), neg < p.id,
        p.pc == 785, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
        p.l[15] != 0 || p.l[16] != 0,
    ensures ({
        let (gap,second) = (p.l[15],p.l[16]);
        let stop = slots_probe_stop(gap,second);
        &&& stop != 0
        &&& goes(fs,bytes,p,slots_probe_steps(gap,second),q)
        &&& q == (Plain { pc: 805, l: p.l.update(15,stop).update(17,stop),
            paid: p.paid + slots_probe_ticks(gap,second), ..p })
    }),
{
    let e = Words::Empty;
    let (gap,second) = (p.l[15],p.l[16]);
    let a = load(fs,bytes,p,15);
    neg_goes(fs,bytes,neg,a,e,gap);
    let b = gave(a,bit(gap == 0),e,a.paid+7);
    let c = branch(fs,bytes,b,791,bit(gap == 0),e);
    goes_on(fs,bytes,p,1,a,5,b);
    goes_on(fs,bytes,p,6,b,1,c);
    let at_stop = if gap == 0 {
        let x = load(fs,bytes,c,16);
        let y = store(fs,bytes,x,15,second,e);
        let q = stepped(fs,bytes,y);
        goes_on(fs,bytes,p,7,c,1,x);
        goes_on(fs,bytes,p,8,x,1,y);
        goes_on(fs,bytes,p,9,y,1,q);
        q
    } else {
        let x = load(fs,bytes,c,16);
        let y = branch(fs,bytes,x,801,second,e);
        goes_on(fs,bytes,p,7,c,1,x);
        goes_on(fs,bytes,p,8,x,1,y);
        let close_outer = if second == 0 { y } else {
            let test = binary_of(fs,bytes,y,16,15,11);
            let chosen = branch(fs,bytes,test,800,bit(second < gap),e);
            goes_on(fs,bytes,p,9,y,3,test);
            goes_on(fs,bytes,p,12,test,1,chosen);
            let end = if second < gap {
                let read = load(fs,bytes,chosen,16);
                let set = store(fs,bytes,read,15,second,e);
                let q = close(fs,bytes,set);
                goes_on(fs,bytes,p,13,chosen,1,read);
                goes_on(fs,bytes,p,14,read,1,set);
                goes_on(fs,bytes,p,15,set,1,q);
                q
            } else { chosen };
            let q = close(fs,bytes,end);
            goes_on(fs,bytes,p,(13+when(second<gap,3)) as nat,end,1,q);
            q
        };
        let q = close(fs,bytes,close_outer);
        let n = if second == 0 { 9nat } else { (14+when(second<gap,3)) as nat };
        goes_on(fs,bytes,p,n,close_outer,1,q);
        q
    };
    let stop = slots_probe_stop(gap,second);
    let read = load(fs,bytes,at_stop,15);
    let set = store(fs,bytes,read,17,stop,e);
    let q = close(fs,bytes,set);
    let n = (slots_probe_steps(gap,second) - 3) as nat;
    goes_on(fs,bytes,p,n,at_stop,1,read);
    goes_on(fs,bytes,p,n+1,read,1,set);
    goes_on(fs,bytes,p,n+2,set,1,q);
    assert(q.l =~= p.l.update(15,stop).update(17,stop));
    q
}

/// The original easy-mask guard chooses accumulation or the mixed scan.
#[verifier::spinoff_prover]
proof fn slots_accum_gate(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires accum_code(fs,p.id,neg), neg_code(fs,neg), neg < p.id,
        p.pc == 909, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures goes(fs,bytes,p,11,q),
        q == (Plain { pc: if p.l[0] & 20224u64 == 20224u64 { 933usize } else { 916usize },
            paid: p.paid+19, ..p }),
{
    let e = Words::Empty;
    let complete = p.l[0] & 20224u64 == 20224u64;
    let a = binary_by(fs,bytes,p,0,20224,7);
    let b = moved(a,2,one(bit(complete)),a.l,5);
    assert(goes(fs,bytes,a,2,b)) by { reveal_with_fuel(goes,3); }
    neg_goes(fs,bytes,neg,b,e,bit(complete));
    let c = gave(b,bit(!complete),e,b.paid+7);
    let q = branch(fs,bytes,c,933,bit(!complete),e);
    goes_on(fs,bytes,p,3,a,2,b);
    goes_on(fs,bytes,p,5,b,5,c);
    goes_on(fs,bytes,p,10,c,1,q);
    q
}

/// Position 0 or 1 takes the real mixed child rather than the fail edge.
/// The supplied stop and twice are the values from the current caller frame.
#[verifier::spinoff_prover]
proof fn slots_mix_entry(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires mixed_code(fs,p.id,neg), p.pc == 916, p.l.len() == 19, p.x == Words::Empty,
        p.l[3] <= 1, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let l = mix_slots(p.l[0],p.l[1],p.l[2],p.l[13],p.l[17],p.l[5],p.l[14]);
        &&& goes(fs,bytes,p,11,q)
        &&& q == moved(p,14,mix_args(l,Words::Empty),p.l,14)
        &&& calls(fs,q,mixed_id(fs,p.id))
    }),
{
    let test = moved(p,3,one(0),p.l,6);
    assert(goes(fs,bytes,p,3,test)) by { reveal_with_fuel(goes,4); }
    let a = branch(fs,bytes,test,923,0,Words::Empty);
    let q = moved(a,7,mix_args(mix_slots(p.l[0],p.l[1],p.l[2],p.l[13],p.l[17],p.l[5],p.l[14]),
        Words::Empty),p.l,7);
    assert(goes(fs,bytes,a,7,q)) by { reveal_with_fuel(goes,8); }
    goes_on(fs,bytes,p,3,test,1,a);
    goes_on(fs,bytes,p,4,a,7,q);
    q
}

/// An early-position mixed scan calls the checked child, then returns
/// that same result through the current frame at PC931.
#[verifier::spinoff_prover]
proof fn slots_probe_mixed_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, Plain))
    requires slots_ones_code(fs, p.id, neg, used), neg_code(fs, neg),
        p.pc == 916, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[3] <= 1, mix_enters(p.l[13], p.l[17], p.l[5]),
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let l = mix_slots(p.l[0], p.l[1], p.l[2], p.l[13], p.l[17], p.l[5], p.l[14]);
        let s = mix_body(l).after(13, 21);
        let (cut, q) = out;
        &&& p.run(fs, bytes, (s.steps-1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, s.steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, s.steps)
        &&& cut.id == p.id && cut.pc == 931 && at(fs, cut, 0) == Kind::Return
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q == leaves(p, s.value, p.paid+s.ticks)
        &&& q.paid - p.paid <= 4624
    }),
{
    reveal(slots_ones_code);
    reveal(mixed_code);
    mix_audited(fs, p.id, neg);
    let (sel, a, b, prefix, stop, twice, top) = (p.l[0], p.l[1], p.l[2], p.l[13], p.l[17], p.l[5], p.l[14]);
    let l = mix_slots(sel, a, b, prefix, stop, twice, top);
    let s = mix_body(l);
    mix_most(l);
    let e = Words::Empty;
    let call = slots_mix_entry(fs, bytes, p, neg);
    mix_call(fs, bytes, p.id, neg, call, e, sel, a, b, prefix, stop, twice, top);
    goes_walks(fs, bytes, p, 11, call);
    walks_run(fs, bytes, p, 11, call);
    let cut = gave(call, s.value, e, call.paid+7+s.ticks);
    p.chain(fs, bytes, 11, call, 1+s.steps);
    safe_chain(fs, bytes, p, 11, call, 1+s.steps);
    let q = returned(fs, bytes, cut, s.value);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    assert(cut.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    p.chain(fs, bytes, 12+s.steps, cut, 1);
    goes_walks(fs, bytes, cut, 1, q);
    walks_run(fs, bytes, cut, 1, q);
    safe_chain(fs, bytes, p, 12+s.steps, cut, 1);
    (cut, q)
}

/// Arithmetic obligation at the non-return edge PC785. The incoming probe
/// scope selected only the three hard columns. Each tested group either
/// retains a nonzero threshold or clears that group's bits.
proof fn slots_probe_threshold(missing: u64, gap: u64, second: u64)
    requires missing & !45056u64 == 0, missing != 0,
        missing & 12288 != 0 ==> gap != 0,
        missing & 32768 != 0 ==> second != 0,
    ensures slots_probe_stop(gap,second) != 0,
{
    assert(missing & 12288 != 0 || missing & 32768 != 0) by (bit_vector)
        requires missing & !45056u64 == 0, missing != 0;
}

/// The two probe guards keep an in-range threshold or clear its group
/// and zero its threshold slot before continuing.
#[verifier::spinoff_prover]
proof fn slots_probe_filter_group(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize,
    threshold: usize, keep: u64) -> (q: Plain)
    requires slots_probe_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
        p.pc == 735 && threshold == 15 && keep == 52992
            || p.pc == 764 && threshold == 16 && keep == 32512,
    ensures ({
        let t = p.l[threshold as int];
        let discard = t == 0 || p.l[13] < t;
        let slots = if discard {
            p.l.update(10, p.l[10] & keep).update(threshold as int, 0)
        } else { p.l };
        &&& goes(fs, bytes, p, if discard { 19nat } else { 12nat }, q)
        &&& q == moved(p, 15, Words::Empty, slots, if discard { 28int } else { 19int })
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    let t = p.l[threshold as int];
    let skip = t == 0 || p.l[13] < t;
    let empty = Words::Empty;
    let a = load(fs, bytes, p, threshold);
    neg_goes(fs, bytes, neg, a, empty, t);
    let zero = gave(a, bit(t == 0), empty, a.paid + 7);
    let below = binary_of(fs, bytes, zero, 13, threshold, 11);
    let test = combine(fs, bytes, below, 8, bit(t == 0), bit(p.l[13] < t), empty);
    let below_prefix = p.l[13] < t;
    assert(bit(t == 0) | bit(below_prefix) == bit(skip)) by (bit_vector)
        requires skip == (t == 0 || below_prefix);
    let path = branch(fs, bytes, test, (p.pc + 14) as usize, bit(skip), empty);
    goes_on(fs, bytes, p, 1, a, 5, zero);
    goes_on(fs, bytes, p, 6, zero, 3, below);
    goes_on(fs, bytes, p, 9, below, 1, test);
    goes_on(fs, bytes, p, 10, test, 1, path);
    if skip {
        let reduced = kept_by(fs, bytes, path, 10, keep, 7, 10);
        let zero = literal(fs, bytes, reduced, 0);
        let cleared = store(fs, bytes, zero, threshold, 0, empty);
        let inner = close(fs, bytes, cleared);
        let q = close(fs, bytes, inner);
        goes_on(fs, bytes, p, 11, path, 4, reduced);
        goes_on(fs, bytes, p, 15, reduced, 1, zero);
        goes_on(fs, bytes, p, 16, zero, 1, cleared);
        goes_on(fs, bytes, p, 17, cleared, 1, inner);
        goes_on(fs, bytes, p, 18, inner, 1, q);
        q
    } else {
        let q = close(fs, bytes, path);
        goes_on(fs, bytes, p, 11, path, 1, q);
        q
    }
}

/// The probe uses the lowest set bit of either the gap sum or the
/// divisor with its first one removed.
#[verifier::spinoff_prover]
proof fn slots_probe_find_threshold(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize,
    operation: usize, threshold: usize) -> (q: Plain)
    requires slots_probe_code(fs, p.id, neg), p.l.len() == 19, p.x == Words::Empty,
        p.pc == 725 && operation == 0 && threshold == 15
            || p.pc == 754 && operation == 9 && threshold == 16,
    ensures ({
        let sum = numeric(operation, p.l[2], p.l[4]).unwrap();
        &&& goes(fs, bytes, p, 10, q)
        &&& q == moved(p, 10, Words::Empty, p.l.update(threshold as int, first_one(sum)), 19)
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    let empty = Words::Empty;
    let word = numeric(operation, p.l[2], p.l[4]).unwrap();
    let sum = kept(fs, bytes, p, 2, 4, operation, threshold);
    let loaded = load(fs, bytes, sum, threshold);
    let zero = literal(fs, bytes, loaded, 0);
    let arguments = load(fs, bytes, zero, threshold);
    let negated = combine(fs, bytes, arguments, 1, 0, word, one(word));
    let word_low = combine(fs, bytes, negated, 7, word, 0u64.wrapping_sub(word), empty);
    let q = store(fs, bytes, word_low, threshold, first_one(word), empty);
    goes_on(fs, bytes, p, 4, sum, 1, loaded);
    goes_on(fs, bytes, p, 5, loaded, 1, zero);
    goes_on(fs, bytes, p, 6, zero, 1, arguments);
    goes_on(fs, bytes, p, 7, arguments, 1, negated);
    goes_on(fs, bytes, p, 8, negated, 1, word_low);
    goes_on(fs, bytes, p, 9, word_low, 1, q);
    assert(q.l =~= p.l.update(threshold as int, first_one(word)));
    q
}

/// A missing group either skips threshold calculation or computes and
/// filters the threshold in the current frame before joining the next group.
#[verifier::spinoff_prover]
proof fn slots_probe_run_group(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize,
    mask: u64, operation: usize, slot: usize, keep: u64) -> (out: (Plain, nat))
    requires slots_probe_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.l.len() == 19, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        p.pc == 721 && mask == 12288 && operation == 0 && slot == 15 && keep == 52992
            || p.pc == 750 && mask == 32768 && operation == 9 && slot == 16 && keep == 32512,
    ensures ({
        let enabled = p.l[10] & mask != 0;
        let t = first_one(numeric(operation, p.l[2], p.l[4]).unwrap());
        let discard = t == 0 || p.l[13] < t;
        let l = if !enabled { p.l }
            else if discard { p.l.update(10, p.l[10] & keep).update(slot as int, 0) }
            else { p.l.update(slot as int, t) };
        let steps = if !enabled { 4nat } else if discard { 33nat } else { 26nat };
        let ticks = if !enabled { 7int } else if discard { 54int } else { 45int };
        &&& goes(fs, bytes, p, steps, out.0)
        &&& out.0 == moved(p, 29, Words::Empty, l, ticks)
        &&& out.1 == steps
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    let empty = Words::Empty;
    let missing = p.l[10] & mask;
    let test = binary_by(fs, bytes, p, 10, mask, 7);
    let start = branch(fs, bytes, test, (p.pc + 29) as usize, missing, empty);
    goes_on(fs, bytes, p, 3, test, 1, start);
    if missing == 0 {
        return (start, 4);
    }
    let threshold = slots_probe_find_threshold(fs, bytes, start, neg, operation, slot);
    let q = slots_probe_filter_group(fs, bytes, threshold, neg, slot, keep);
    let t = threshold.l[slot as int];
    let discard = t == 0 || threshold.l[13] < t;
    goes_on(fs, bytes, p, 4, start, 10, threshold);
    goes_on(fs, bytes, p, 14, threshold, if discard { 19nat } else { 12nat }, q);
    if discard {
        assert(q.l =~= p.l.update(10, p.l[10] & keep).update(slot as int, 0));
    }
    (q, if discard { 33nat } else { 26nat })
}

/// At PC719 the two actual group checks either clear missing columns or
/// supply a positive threshold bounded by the current prefix.
#[verifier::spinoff_prover]
proof fn slots_probe_ready_to_exit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_probe_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 719, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
        p.l[10] & !45056u64 == 0, p.l[16] == 0,
    ensures ({
        let (q, steps) = out;
        &&& 10 <= steps <= 68
        &&& goes(fs, bytes, p, steps, q)
        &&& q == (Plain { pc: 779, l: p.l.update(10, q.l[10])
            .update(15, q.l[15]).update(16, q.l[16]), paid: q.paid, ..p })
        &&& 16 <= q.paid - p.paid <= 110
        &&& q.l[10] & !45056u64 == 0
        &&& q.l[15] <= q.l[13] && q.l[16] <= q.l[13]
        &&& q.l[10] & 12288 != 0 ==> q.l[15] != 0
        &&& q.l[10] & 32768 != 0 ==> q.l[16] != 0
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    let zero = literal(fs, bytes, p, 0);
    let start = store(fs, bytes, zero, 15, 0, Words::Empty);
    let (gap, gap_steps) = slots_probe_run_group(fs, bytes, start, neg, 12288, 0, 15, 52992);
    let (q, second_steps) = slots_probe_run_group(fs, bytes, gap, neg, 32768, 9, 16, 32512);
    goes_on(fs, bytes, p, 1, zero, 1, start);
    goes_on(fs, bytes, p, 2, start, gap_steps, gap);
    goes_on(fs, bytes, p, 2 + gap_steps, gap, second_steps, q);
    let original = p.l[10];
    let first = gap.l[10];
    let final_mask = q.l[10];
    assert(first == original || first == original & 52992);
    assert(final_mask == first || final_mask == first & 32512);
    assert(final_mask & !45056u64 == 0 && final_mask & 12288u64 == first & 12288u64) by (bit_vector)
        requires original & !45056u64 == 0, first == original || first == original & 52992,
            final_mask == first || final_mask == first & 32512;
    if original & 12288 != 0 && gap.l[15] == 0 {
        assert(first == original & 52992);
        assert(first & 12288u64 == 0) by (bit_vector) requires first == original & 52992;
    }
    if first & 32768 != 0 && q.l[16] == 0 {
        assert(final_mask == first & 32512);
        assert(final_mask & 32768u64 == 0) by (bit_vector) requires final_mask == first & 32512;
    }
    assert(q.l =~= p.l.update(10, q.l[10]).update(15, q.l[15]).update(16, q.l[16]));
    (q, 2 + gap_steps + second_steps)
}

/// At the end of the probe, return for an empty mask or carry the
/// surviving threshold into the next scan of the same frame.
#[verifier::spinoff_prover]
proof fn slots_probe_after_filter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_probe_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 779, p.l.len() == 19, p.x == Words::Empty,
        p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
        p.l[10] & !45056u64 == 0,
        p.l[10] & 12288 != 0 ==> p.l[15] != 0,
        p.l[10] & 32768 != 0 ==> p.l[16] != 0,
        p.l[15] <= p.l[13], p.l[16] <= p.l[13],
    ensures ({
        let (missing, gap, second) = (p.l[10], p.l[15], p.l[16]);
        let (q, steps) = out;
        if missing == 0 {
            let cut = moved(p, 4, one(p.l[0]), p.l, 10);
            &&& steps == 9
            &&& goes(fs, bytes, p, steps, q)
            &&& p.run(fs, bytes, 8) == Turn::Go(cut)
            &&& cut.pc == 783 && at(fs, cut, 0) == Kind::Return
            &&& cut.turn(fs, bytes) == Turn::Go(q)
            &&& p.run(fs, bytes, 9) == Turn::Go(q)
            &&& q == leaves(p, p.l[0], p.paid + 10)
        } else {
            let stop = slots_probe_stop(gap, second);
            &&& 0 < stop <= p.l[13]
            &&& steps == 7 + slots_probe_steps(gap, second)
            &&& goes(fs, bytes, p, steps, q)
            &&& q == (Plain { pc: 805, l: p.l.update(15, stop).update(17, stop),
                paid: p.paid + 9 + slots_probe_ticks(gap, second), ..p })
        }
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    let missing = p.l[10];
    let empty = Words::Empty;
    let a = load(fs, bytes, p, 10);
    neg_goes(fs, bytes, neg, a, empty, missing);
    let test = gave(a, bit(missing == 0), empty, a.paid + 7);
    let next = branch(fs, bytes, test, 785, bit(missing == 0), empty);
    goes_on(fs, bytes, p, 1, a, 5, test);
    goes_on(fs, bytes, p, 6, test, 1, next);
    if missing == 0 {
        let cut = load(fs, bytes, next, 0);
        goes_on(fs, bytes, p, 7, next, 1, cut);
        goes_walks(fs, bytes, p, 8, cut);
        walks_run(fs, bytes, p, 8, cut);
        let q = returned(fs, bytes, cut, p.l[0]);
        assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
        goes_on(fs, bytes, p, 8, cut, 1, q);
        walks_goes(fs, bytes, p, 8, cut, 1, q);
        walks_run(fs, bytes, p, 9, q);
        (q, 9)
    } else {
        let (gap, second) = (next.l[15], next.l[16]);
        slots_probe_threshold(missing, gap, second);
        let q = slots_probe_choose(fs, bytes, next, neg);
        goes_on(fs, bytes, p, 7, next, slots_probe_steps(gap, second), q);
        (q, 7 + slots_probe_steps(gap, second))
    }
}

/// Follow the real probe to its early return or its positive-stop continuation.
#[verifier::spinoff_prover]
proof fn slots_probe_from_719(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat, bool))
    requires slots_probe_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 719, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128,
        p.l[10] & !45056u64 == 0, p.l[16] == 0,
    ensures ({
        let (q, steps, returned) = out;
        &&& 19 <= steps <= 96
        &&& 26 <= q.paid - p.paid <= 141
        &&& goes(fs, bytes, p, steps, q)
        &&& if returned {
            q == leaves(p, p.l[0], q.paid)
        } else {
            &&& 0 < q.l[17] <= p.l[13] && q.l[15] == q.l[17]
            &&& q.l[10] != 0 && q.l[10] & !45056u64 == 0
            &&& q == (Plain { pc: 805, l: p.l.update(10, q.l[10]).update(15, q.l[15])
                .update(16, q.l[16]).update(17, q.l[17]), paid: q.paid, ..p })
        }
    }),
{
    reveal(slots_probe_steps);
    reveal(slots_probe_ticks);
    let (ready, before) = slots_probe_ready_to_exit(fs, bytes, p, neg);
    let (q, after) = slots_probe_after_filter(fs, bytes, ready, neg);
    goes_on(fs, bytes, p, before, ready, after, q);
    let returned = ready.l[10] == 0;
    if !returned {
        assert(q.l =~= p.l.update(10, q.l[10]).update(15, q.l[15])
            .update(16, q.l[16]).update(17, q.l[17]));
    }
    (q, before + after, returned)
}

/// Join the probe from PC644. A disabled probe carries the old stop.
/// An enabled probe either returns in the caller or supplies a positive stop.
#[verifier::spinoff_prover]
proof fn slots_probe_from_644(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat, bool))
    requires slots_probe_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 644, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128, p.l[5] != 0, p.l[16] == 0,
    ensures ({
        let (q, steps, returned) = out;
        let enabled = p.l[14] == 0 && p.l[0] & 20224u64 == 20224u64;
        let remaining = outstanding(p.l[0]);
        let multiple = remaining & remaining.wrapping_sub(1) != 0;
        let select = if enabled && multiple {
            probe_bits(p.l[0], p.l[13] % p.l[5], p.l[2])
        } else { p.l[0] };
        &&& 19 <= steps <= 175
        &&& 36 <= q.paid - p.paid <= 281
        &&& goes(fs, bytes, p, steps, q)
        &&& if returned {
            &&& enabled
            &&& q == leaves(p, select, q.paid)
        } else {
            &&& q == (Plain { pc: 805, l: q.l, paid: q.paid, ..p })
            &&& q.l.len() == 19
            &&& q.l[0] == select && q.l[13] == p.l[13]
            &&& q.l[2] == p.l[2] && q.l[3] == p.l[3] && q.l[5] == p.l[5]
            &&& if enabled {
                0 < q.l[17] <= p.l[13] && q.l[10] != 0 && q.l[10] & !45056u64 == 0
            } else { q.l[17] == p.l[17] && q.l[10] == remaining }
        }
    }),
{
    let start = slots_probe_entry(fs, bytes, p, neg);
    if start.pc == 805 {
        return (start, 19, false);
    }
    let (ready, before) = if start.pc == 719 {
        (start, 25nat)
    } else {
        let inputs = slots_probe_flag_inputs(fs, bytes, start, neg);
        let marked = slots_probe_flag_marks(fs, bytes, inputs, neg);
        let ready = slots_probe_flag_commit(fs, bytes, marked, neg);
        let (n, b, c, mask) = (inputs.l[6], inputs.l[2], inputs.l[7], inputs.l[11]);
        let extra = when(mask & c != 0, 1) + when((mask | c) ^ c != 0, 1)
            + when((n & b) & c != 0, 1);
        let marked_steps = (16 + 5*extra) as nat;
        goes_on(fs, bytes, p, 25, start, 14, inputs);
        goes_on(fs, bytes, p, 39, inputs, marked_steps, marked);
        goes_on(fs, bytes, p, 39 + marked_steps, marked, 9, ready);
        (ready, 48 + marked_steps)
    };
    let (q, after, returned) = slots_probe_from_719(fs, bytes, ready, neg);
    goes_on(fs, bytes, p, before, ready, after, q);
    (q, before + after, returned)
}

/// At PC805 test the actual remaining mask before selecting the single
/// column body or the shared multi-column guard.
#[verifier::spinoff_prover]
proof fn slots_probe_dispatch(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_single_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 805, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let m = p.l[10];
        let single = m & m.wrapping_sub(1) == 0;
        &&& goes(fs, bytes, p, 11, q)
        &&& q == (Plain { pc: if single { 812usize } else { 909usize },
            paid: p.paid + 19, ..p })
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let empty = Words::Empty;
    let m = p.l[10];
    let reduced = m & m.wrapping_sub(1);
    let a = load(fs, bytes, p, 10);
    let b = binary_by(fs, bytes, a, 10, 1, 1);
    let c = combine(fs, bytes, b, 7, m, m.wrapping_sub(1), empty);
    neg_goes(fs, bytes, neg, c, empty, reduced);
    let test = gave(c, bit(reduced == 0), empty, c.paid + 7);
    let q = branch(fs, bytes, test, 909, bit(reduced == 0), empty);
    goes_on(fs, bytes, p, 1, a, 3, b);
    goes_on(fs, bytes, p, 4, b, 1, c);
    goes_on(fs, bytes, p, 5, c, 5, test);
    goes_on(fs, bytes, p, 10, test, 1, q);
    q
}

/// Prepare the actual scan mask according to the remaining column.
#[verifier::spinoff_prover]
proof fn slots_probe_single_mask(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_single_code(fs, p.id, neg), p.pc == 812,
        p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let direct = p.l[10] & 52224u64 != 0;
        let mask = if direct { p.l[2] } else { !p.l[2] };
        &&& goes(fs, bytes, p, if direct { 7nat } else { 9nat }, q)
        &&& q == moved(p, 12, Words::Empty, p.l.update(11, mask), if direct { 9int } else { 14int })
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let empty = Words::Empty;
    let bits = p.l[10] & 52224u64;
    let test = binary_by(fs, bytes, p, 10, 52224, 7);
    let start = branch(fs, bytes, test, 819, bits, empty);
    goes_on(fs, bytes, p, 3, test, 1, start);
    if bits != 0 {
        let a = load(fs, bytes, start, 2);
        let b = store(fs, bytes, a, 11, p.l[2], empty);
        let q = stepped(fs, bytes, b);
        goes_on(fs, bytes, p, 4, start, 1, a);
        goes_on(fs, bytes, p, 5, a, 1, b);
        goes_on(fs, bytes, p, 6, b, 1, q);
        q
    } else {
        let value = p.l[2];
        assert(value ^ u64::MAX == !value) by (bit_vector);
        let b = kept_by(fs, bytes, start, 2, u64::MAX, 9, 11);
        let q = close(fs, bytes, b);
        goes_on(fs, bytes, p, 4, start, 4, b);
        goes_on(fs, bytes, p, 8, b, 1, q);
        q
    }
}

/// The two real zero tests either leave the slot or fill it with ones.
#[verifier::spinoff_prover]
proof fn slots_probe_single_flip(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize,
    bits: u64, slot: usize) -> (q: Plain)
    requires slots_single_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.l.len() == 19, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        p.pc == 824 && bits == 61440 && slot == 18 || p.pc == 832 && bits == 38400 && slot == 12,
    ensures ({
        let flip = p.l[10] & bits == 0;
        let l = if flip { p.l.update(slot as int, u64::MAX) } else { p.l };
        &&& goes(fs, bytes, p, if flip { 12nat } else { 9nat }, q)
        &&& q == moved(p, 8, Words::Empty, l, if flip { 16int } else { 14int })
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let empty = Words::Empty;
    let m = p.l[10] & bits;
    let a = binary_by(fs, bytes, p, 10, bits, 7);
    neg_goes(fs, bytes, neg, a, empty, m);
    let test = gave(a, bit(m == 0), empty, a.paid + 7);
    let start = branch(fs, bytes, test, (p.pc+8) as usize, bit(m == 0), empty);
    goes_on(fs, bytes, p, 3, a, 5, test);
    goes_on(fs, bytes, p, 8, test, 1, start);
    if m != 0 {
        return start;
    }
    let lit = literal(fs, bytes, start, u64::MAX);
    let put = store(fs, bytes, lit, slot, u64::MAX, empty);
    let q = close(fs, bytes, put);
    goes_on(fs, bytes, p, 9, start, 1, lit);
    goes_on(fs, bytes, p, 10, lit, 1, put);
    goes_on(fs, bytes, p, 11, put, 1, q);
    q
}

/// The single-column configuration enters one of two actual loops.
#[verifier::spinoff_prover]
proof fn slots_probe_single_setup(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_single_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 812, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        let m = p.l[10];
        let direct = m & 52224u64 != 0;
        let mask = if direct { p.l[2] } else { !p.l[2] };
        let digit = if m & 61440u64 == 0 { u64::MAX } else { p.l[18] };
        let flip = if m & 38400u64 == 0 { u64::MAX } else { p.l[12] };
        &&& 29 <= steps <= 37
        &&& 44 <= q.paid - p.paid <= 53
        &&& goes(fs, bytes, p, steps, q)
        &&& q == (Plain { pc: if m & 36864u64 != 0 { 844usize } else { 874usize },
            l: p.l.update(11, mask).update(18, digit).update(12, flip), paid: q.paid, ..p })
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let m = p.l[10];
    let v = slots_probe_single_mask(fs, bytes, p, neg);
    let digit = slots_probe_single_flip(fs, bytes, v, neg, 61440, 18);
    let flip = slots_probe_single_flip(fs, bytes, digit, neg, 38400, 12);
    let n = if m & 52224u64 != 0 { 7nat } else { 9nat };
    let d = if m & 61440u64 == 0 { 12nat } else { 9nat };
    let f = if m & 38400u64 == 0 { 12nat } else { 9nat };
    let chosen = binary_by(fs, bytes, flip, 10, 36864, 7);
    let q = branch(fs, bytes, chosen, 874, m & 36864u64, Words::Empty);
    goes_on(fs, bytes, p, n, v, d, digit);
    goes_on(fs, bytes, p, n+d, digit, f, flip);
    goes_on(fs, bytes, p, n+d+f, flip, 3, chosen);
    goes_on(fs, bytes, p, n+d+f+3, chosen, 1, q);
    assert(q.l =~= p.l.update(11, q.l[11]).update(18, q.l[18]).update(12, q.l[12]));
    (q, n+d+f+4)
}

/// Both loops use the same initial prefix bound and real remainder step.
#[verifier::spinoff_prover]
proof fn slots_probe_single_round_start(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_single_code(fs, p.id, neg), p.pc == 844 || p.pc == 874,
        p.l.len() == 19, p.x == Words::Empty, p.l[5] != 0,
    ensures ({
        let (q, steps) = out;
        if p.l[13] < p.l[17] {
            &&& steps == 6 && goes(fs, bytes, p, steps, q)
            &&& q == (Plain { pc: if p.pc == 844 { 873usize } else { 907usize },
                paid: p.paid + 8, ..p })
        } else {
            &&& steps == 9 && goes(fs, bytes, p, steps, q)
            &&& q == moved(p, 11, Words::Empty, p.l.update(6, p.l[13] % p.l[5]), 15)
        }
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let stop = if p.pc == 844 { 873 } else { 907 };
    let head = head_below(fs, bytes, p, 13, 17, stop);
    if p.l[13] < p.l[17] {
        return (head, 6);
    }
    let a = load(fs, bytes, head, 13);
    let b = load(fs, bytes, a, 5);
    let r = divide(fs, bytes, b, 4, p.l[13], p.l[5], Words::Empty);
    let q = store(fs, bytes, r, 6, p.l[13] % p.l[5], Words::Empty);
    goes_on(fs, bytes, p, 5, head, 1, a);
    goes_on(fs, bytes, p, 6, a, 1, b);
    goes_on(fs, bytes, p, 7, b, 1, r);
    goes_on(fs, bytes, p, 8, r, 1, q);
    (q, 9)
}

/// Produce the exact word tested by the two single-column loop bodies.
#[verifier::spinoff_prover]
proof fn slots_probe_single_condition(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_single_code(fs, p.id, neg), p.pc == 855 || p.pc == 885,
        p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let (q, steps) = out;
        let direct = p.pc == 855;
        let (n, b, mask) = (p.l[6], p.l[2], p.l[11]);
        let c = n.wrapping_sub(b);
        let w = if direct { (n & mask) & c } else { ((n ^ p.l[18]) & mask) & (c ^ p.l[12]) };
        &&& steps == if direct { 7nat } else { 11nat }
        &&& goes(fs, bytes, p, steps, q)
        &&& q == moved(p, steps as int, one(w), p.l, if direct { 16int } else { 26int })
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let empty = Words::Empty;
    let (n, b, mask) = (p.l[6], p.l[2], p.l[11]);
    let c = n.wrapping_sub(b);
    if p.pc == 855 {
        let a = binary_of(fs, bytes, p, 6, 11, 7);
        let b = binary_of(fs, bytes, a, 6, 2, 1);
        let q = combine(fs, bytes, b, 7, n & mask, c, empty);
        goes_on(fs, bytes, p, 3, a, 3, b);
        goes_on(fs, bytes, p, 6, b, 1, q);
        (q, 7)
    } else {
        let a = binary_of(fs, bytes, p, 6, 18, 9);
        let m = load(fs, bytes, a, 11);
        let first = combine(fs, bytes, m, 7, n ^ p.l[18], mask, empty);
        let second_args = binary_of(fs, bytes, first, 6, 2, 1);
        let f = load(fs, bytes, second_args, 12);
        let second = combine(fs, bytes, f, 9, c, p.l[12], one((n ^ p.l[18]) & mask));
        let q = combine(fs, bytes, second, 7, (n ^ p.l[18]) & mask, c ^ p.l[12], empty);
        goes_on(fs, bytes, p, 3, a, 1, m);
        goes_on(fs, bytes, p, 4, m, 1, first);
        goes_on(fs, bytes, p, 5, first, 3, second_args);
        goes_on(fs, bytes, p, 8, second_args, 1, f);
        goes_on(fs, bytes, p, 9, f, 1, second);
        goes_on(fs, bytes, p, 10, second, 1, q);
        (q, 11)
    }
}

/// A successful witness returns at PC866/900. The failing guard reaches
/// the exact instruction that will shift the prefix.
#[verifier::spinoff_prover]
proof fn slots_probe_single_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat, bool))
    requires slots_single_code(fs, p.id, neg), p.pc == 855 || p.pc == 885,
        p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
    ensures ({
        let (q, steps, hit) = out;
        let direct = p.pc == 855;
        let (n, b, mask) = (p.l[6], p.l[2], p.l[11]);
        let c = n.wrapping_sub(b);
        let w = if direct { (n & mask) & c } else { ((n ^ p.l[18]) & mask) & (c ^ p.l[12]) };
        let ticks = if direct { 17int } else { 27int };
        &&& hit == (w != 0)
        &&& steps == (if direct { 8nat } else { 12nat }) + if hit { 4nat } else { 0nat }
        &&& goes(fs, bytes, p, steps, q)
        &&& if hit {
            let value = p.l[0] | p.l[10];
            let cut = Plain { pc: if direct { 866usize } else { 900usize },
                x: one(value), paid: p.paid + ticks + 6, ..p };
            &&& goes(fs, bytes, p, (steps-1) as nat, cut)
            &&& at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(q)
            &&& q == leaves(p, value, cut.paid)
        } else {
            q == (Plain { pc: if direct { 868usize } else { 902usize },
                paid: p.paid + ticks, ..p })
        }
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let (test, n) = slots_probe_single_condition(fs, bytes, p, neg);
    let value = test.x->Put_0;
    let next = branch(fs, bytes, test, if p.pc == 855 { 868 } else { 902 }, value, Words::Empty);
    goes_on(fs, bytes, p, n, test, 1, next);
    if value == 0 {
        return (next, n+1, false);
    }
    let cut = binary_of(fs, bytes, next, 0, 10, 8);
    let q = returned(fs, bytes, cut, p.l[0] | p.l[10]);
    goes_on(fs, bytes, p, n+1, next, 3, cut);
    goes_on(fs, bytes, p, n+4, cut, 1, q);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    (q, n+5, true)
}

/// A failed witness shifts the prefix and returns to the same loop.
#[verifier::spinoff_prover]
proof fn slots_probe_single_continue(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_single_code(fs, p.id, neg), p.pc == 868 || p.pc == 902,
        p.l.len() == 19, p.x == Words::Empty,
    ensures goes(fs, bytes, p, 5, q),
        q == (Plain { pc: if p.pc == 868 { 844usize } else { 874usize },
            l: p.l.update(13, p.l[13] >> 1), paid: p.paid + 7, ..p }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let head = if p.pc == 868 { 844 } else { 874 };
    let shrink = kept_by(fs, bytes, p, 13, 1, 6, 13);
    let q = repeat(fs, bytes, shrink, head);
    goes_on(fs, bytes, p, 4, shrink, 1, q);
    q
}

/// Every round returns, exits below stop, or strictly shifts the prefix.
#[verifier::spinoff_prover]
proof fn slots_probe_single_loop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, cap: nat)
    -> (out: (Plain, nat, bool))
    requires slots_single_code(fs, p.id, neg), p.pc == 844 || p.pc == 874,
        p.l.len() == 19, p.x == Words::Empty, p.rest is Above, p.l[5] != 0,
        cap <= 63, p.l[13] >> (cap as u64) < p.l[17],
    ensures ({
        let (q, steps, hit) = out;
        &&& 6 <= steps <= 26*cap+25
        &&& 8 <= q.paid - p.paid <= 49*cap+48
        &&& goes(fs, bytes, p, steps, q)
        &&& if hit {
            &&& q == leaves(p, p.l[0] | p.l[10], q.paid)
            &&& exists |cut: Plain| #[trigger] goes(fs, bytes, p, (steps-1) as nat, cut)
                && cut.id == p.id && cut.pc == (if p.pc == 844 { 866usize } else { 900usize })
                && at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(q)
        } else {
            &&& q == (Plain { pc: if p.pc == 844 { 873usize } else { 907usize },
                l: p.l.update(6, q.l[6]).update(13, q.l[13]), paid: q.paid, ..p })
            &&& q.l.len() == 19 && q.l[13] < p.l[17]
        }
    }),
    decreases cap,
{
    let (start, initial) = slots_probe_single_round_start(fs, bytes, p, neg);
    if p.l[13] < p.l[17] {
        assert(p.l =~= p.l.update(6, start.l[6]).update(13, start.l[13]));
        return (start, initial, false);
    }
    let (test, checked, hit) = slots_probe_single_test(fs, bytes, start, neg);
    goes_on(fs, bytes, p, initial, start, checked, test);
    if hit {
        let pc = if p.pc == 844 { 866usize } else { 900usize };
        let ticks = if p.pc == 844 { 38int } else { 48int };
        let cut = Plain { pc, x: one(p.l[0] | p.l[10]), paid: p.paid+ticks, ..start };
        assert(goes(fs, bytes, start, (checked-1) as nat, cut));
        goes_on(fs, bytes, p, initial, start, (checked-1) as nat, cut);
        let count = initial + checked;
        let prior = (count-1) as nat;
        assert(prior == initial + (checked-1) as nat);
        assert(test == leaves(p, p.l[0] | p.l[10], test.paid));
        assert(6 <= count <= 26*cap+25 && 8 <= test.paid-p.paid <= 49*cap+48);
        assert(exists |point: Plain| #[trigger] goes(fs, bytes, p, prior, point)
            && point.id == p.id && point.pc == pc
            && at(fs, point, 0) == Kind::Return && point.turn(fs, bytes) == Turn::Go(test)) by {
            assert(goes(fs, bytes, p, prior, cut));
        }
        return (test, count, true);
    }
    let next = slots_probe_single_continue(fs, bytes, test, neg);
    let before = initial + checked + 5;
    goes_on(fs, bytes, p, initial+checked, test, 5, next);
    let v = p.l[13];
    let k = cap as u64;
    if cap == 0 {
        assert(v >> k == v) by (bit_vector) requires k == 0;
        assert(false);
    }
    let rest = (cap-1) as u64;
    assert((v >> 1) >> rest == v >> k) by (bit_vector)
        requires rest < 63, k == rest + 1;
    let (q, tail, hit) = slots_probe_single_loop(fs, bytes, next, neg, (cap-1) as nat);
    goes_on(fs, bytes, p, before, next, tail, q);
    let count = before + tail;
    assert(before <= 26 && next.paid-p.paid <= 49);
    assert(6 <= count <= 26*cap+25 && 8 <= q.paid-p.paid <= 49*cap+48);
    if hit {
        let pc = if p.pc == 844 { 866usize } else { 900usize };
        let cut = choose |cut: Plain| #[trigger] goes(fs, bytes, next, (tail-1) as nat, cut)
            && cut.id == next.id && cut.pc == (if next.pc == 844 { 866usize } else { 900usize })
            && at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(q);
        goes_on(fs, bytes, p, before, next, (tail-1) as nat, cut);
        let prior = (count-1) as nat;
        assert(prior == before + (tail-1) as nat);
        assert(q == leaves(p, p.l[0] | p.l[10], q.paid));
        assert(exists |point: Plain| #[trigger] goes(fs, bytes, p, prior, point)
            && point.id == p.id && point.pc == pc
            && at(fs, point, 0) == Kind::Return && point.turn(fs, bytes) == Turn::Go(q)) by {
            assert(goes(fs, bytes, p, prior, cut));
        }
    } else {
        assert(q.l =~= p.l.update(6, q.l[6]).update(13, q.l[13]));
    }
    (q, count, hit)
}

/// In the single-column branch either a witness returns immediately or
/// the bounded loop reaches the shared tail at PC974.
#[verifier::spinoff_prover]
proof fn slots_probe_single_from_812(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat, bool))
    requires slots_single_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 812, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[5] != 0, p.l[17] != 0, p.l[13] < 9223372036854775808u64,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps, hit) = out;
        &&& 35 <= steps <= 1702
        &&& 52 <= q.paid - p.paid <= 3188
        &&& goes(fs, bytes, p, steps, q)
        &&& if hit {
            &&& q == leaves(p, p.l[0] | p.l[10], q.paid)
            &&& exists |cut: Plain| #[trigger] goes(fs, bytes, p, (steps-1) as nat, cut)
                && cut.id == p.id && cut.pc == (if p.l[10] & 36864u64 != 0 { 866usize } else { 900usize })
                && at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(q)
        } else {
            &&& q == (Plain { pc: 974, l: q.l, paid: q.paid, ..p })
            &&& q.l.len() == 19 && q.l[13] < p.l[17]
            &&& q.l[0] == p.l[0] && q.l[1] == p.l[1] && q.l[14] == p.l[14]
        }
    }),
{
    reveal(slots_single_code);
    reveal(single_op);
    let (head, before) = slots_probe_single_setup(fs, bytes, p, neg);
    let prefix = p.l[13];
    assert(prefix >> 63 == 0) by (bit_vector) requires prefix < 9223372036854775808u64;
    let (r, len, hit) = slots_probe_single_loop(fs, bytes, head, neg, 63);
    goes_on(fs, bytes, p, before, head, len, r);
    if hit {
        let cut = choose |cut: Plain| #[trigger] goes(fs, bytes, head, (len-1) as nat, cut)
            && cut.id == head.id && cut.pc == (if head.pc == 844 { 866usize } else { 900usize })
            && at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(r);
        goes_on(fs, bytes, p, before, head, (len-1) as nat, cut);
        let prior = (before+len-1) as nat;
        assert(prior == before + (len-1) as nat);
        assert(r == leaves(p, p.l[0] | p.l[10], r.paid));
        assert(exists |point: Plain| #[trigger] goes(fs, bytes, p, prior, point)
            && point.id == p.id
            && point.pc == (if p.l[10] & 36864u64 != 0 { 866usize } else { 900usize })
            && at(fs, point, 0) == Kind::Return && point.turn(fs, bytes) == Turn::Go(r)) by {
            assert(goes(fs, bytes, p, prior, cut));
        }
        return (r, before+len, true);
    }
    let middle = stepped(fs, bytes, r);
    let q = stepped(fs, bytes, middle);
    goes_on(fs, bytes, p, before+len, r, 1, middle);
    goes_on(fs, bytes, p, before+len+1, middle, 1, q);
    (q, before+len+2, false)
}

/// Finish the single-column path in the original caller, either by a
/// witness in the loop or through the common tail reached at PC974.
#[verifier::spinoff_prover]
proof fn slots_probe_single_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat, Plain))
    requires slots_ones_code(fs, p.id, neg, used), tail_shape(fs, tail_id(fs, p.id), neg),
        neg_code(fs, neg), neg < p.id, p.pc == 812, p.l.len() == 19, p.x == Words::Empty,
        p.rest is Above, p.l[5] != 0, p.l[17] != 0, p.l[13] < 9223372036854775808u64,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps, cut) = out;
        &&& steps > 0
        &&& p.run(fs, bytes, (steps-1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& cut.id == p.id
        &&& (cut.pc == 866 || cut.pc == 900 || cut.pc == 981 || cut.pc == 984)
        &&& (at(fs, cut, 0) == Kind::Return || at(fs, cut, 0) == Kind::Finish)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 3322
    }),
{
    reveal(slots_ones_code);
    let (r, before, hit) = slots_probe_single_from_812(fs, bytes, p, neg);
    goes_walks(fs, bytes, p, before, r);
    walks_run(fs, bytes, p, before, r);
    if hit {
        let cut = choose |cut: Plain| #[trigger] goes(fs, bytes, p, (before-1) as nat, cut)
            && cut.id == p.id && cut.pc == (if p.l[10] & 36864u64 != 0 { 866usize } else { 900usize })
            && at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(r);
        goes_walks(fs, bytes, p, (before-1) as nat, cut);
        walks_run(fs, bytes, p, (before-1) as nat, cut);
        (r, before, cut)
    } else {
        let (cut, q) = slots_end(fs, bytes, r, neg, used);
        let s = slots_end_receipt(r.l);
        assert(s.steps > 0);
        p.chain(fs, bytes, before, r, (s.steps-1) as nat);
        p.chain(fs, bytes, before, r, s.steps);
        safe_chain(fs, bytes, p, before, r, s.steps);
        (q, before+s.steps, cut)
    }
}

/// Join the actual PC805 dispatch and its single, mixed, or accumulating child.
#[verifier::spinoff_prover]
proof fn slots_probe_finish(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat, Plain))
    requires slots_ones_code(fs, p.id, neg, used), tail_shape(fs, tail_id(fs, p.id), neg),
        ones_code(fs, accum_id(fs, p.id)), neg_code(fs, neg), neg < p.id, p.pc == 805,
        p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[5] != 0, p.l[17] != 0, p.l[13] < 9223372036854775808u64,
        p.l[3] > 1 ==> p.l[0] & 20224u64 == 20224u64,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps, cut) = out;
        &&& steps > 0
        &&& p.run(fs, bytes, (steps-1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& cut.id == p.id && (cut.pc == 866 || cut.pc == 900 || cut.pc == 931 || cut.pc == 981 || cut.pc == 984)
        &&& (at(fs, cut, 0) == Kind::Return || at(fs, cut, 0) == Kind::Finish)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 4662
        &&& p.l[0] & 20224 == 20224 ==> q.paid - p.paid <= 3704
        &&& (p.l[10] & p.l[10].wrapping_sub(1) != 0 && p.l[0] & 20224u64 == 20224u64
            ==> super::fence::stays(fs, bytes, p, (steps - 1) as nat, p.depth, p.id, -1))
    }),
{
    reveal(slots_ones_code);
    let first = slots_probe_dispatch(fs, bytes, p, neg);
    goes_walks(fs, bytes, p, 11, first);
    walks_run(fs, bytes, p, 11, first);
    if first.pc == 812 {
        let (q, steps, cut) = slots_probe_single_return(fs, bytes, first, neg, used);
        p.chain(fs, bytes, 11, first, (steps-1) as nat);
        p.chain(fs, bytes, 11, first, steps);
        safe_chain(fs, bytes, p, 11, first, steps);
        (q, 11+steps, cut)
    } else if first.l[0] & 20224u64 == 20224u64 {
        let (cut, q) = slots_accum_from_909(fs, bytes, first, neg, used);
        let s = slots_accum_receipt(first.l).after(11, 19);
        let prior = (s.steps - 1) as nat;
        p.chain(fs, bytes, 11, first, prior);
        p.chain(fs, bytes, 11, first, s.steps);
        safe_chain(fs, bytes, p, 11, first, s.steps);

        let fenced = Plain { rest: super::fence::stopping_parent(p.rest, 0, p.id, 984), ..p };
        let initial = slots_probe_dispatch(fs, bytes, fenced, neg);
        goes_walks(fs, bytes, fenced, 11, initial);
        walks_run(fs, bytes, fenced, 11, initial);
        let (terminal, _) = slots_accum_from_909(fs, bytes, initial, neg, used);
        assert(initial.l == first.l && terminal.depth == p.depth);
        fenced.chain(fs, bytes, 11, initial, prior);
        reveal(slots_single_code);
        super::fence::prefix_stays_with_stopping_parent(fs, bytes, p, p.id, p.depth, 984, 11 + prior, terminal);
        (q, 11 + s.steps, cut)
    } else {
        let ready = slots_accum_gate(fs, bytes, first, neg);
        goes_walks(fs, bytes, first, 11, ready);
        walks_run(fs, bytes, first, 11, ready);
        p.chain(fs, bytes, 11, first, 11);
        safe_chain(fs, bytes, p, 11, first, 11);
        let (cut, q) = slots_probe_mixed_return(fs, bytes, ready, neg, used);
        let l = mix_slots(ready.l[0], ready.l[1], ready.l[2], ready.l[13],
            ready.l[17], ready.l[5], ready.l[14]);
        let s = mix_body(l).after(13, 21);
        p.chain(fs, bytes, 22, ready, (s.steps-1) as nat);
        p.chain(fs, bytes, 22, ready, s.steps);
        safe_chain(fs, bytes, p, 22, ready, s.steps);
        (q, 22+s.steps, cut)
    }
}

/// Follow the checked probe and finish any continuing path at the real parent.
#[verifier::spinoff_prover]
proof fn slots_probe_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), tail_shape(fs, tail_id(fs, p.id), neg),
        ones_code(fs, accum_id(fs, p.id)), neg_code(fs, neg), neg < p.id, p.pc == 644,
        p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[5] != 0, p.l[16] == 0, p.l[17] != 0, p.l[13] < 9223372036854775808u64,
        p.l[3] > 1 ==> p.l[0] & 20224u64 == 20224u64,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 4943
        &&& p.l[3] > 1 ==> q.paid - p.paid <= 3985
    }),
{
    reveal(slots_ones_code);
    let (ready, before, returned) = slots_probe_from_644(fs, bytes, p, neg);
    goes_walks(fs, bytes, p, before, ready);
    walks_run(fs, bytes, p, before, ready);
    if returned {
        return (ready, before);
    }
    if p.l[3] > 1 && ready.l[0] != p.l[0] {
        reveal(probe_bits);
        let n = p.l[13] % p.l[5];
        let b = p.l[2];
        let d = n.wrapping_sub(b);
        let mask = (n | b) ^ b;
        let first = if mask & d != 0 { p.l[0] | 4096u64 } else { p.l[0] };
        let second = if (mask | d) ^ d != 0 { first | 8192u64 } else { first };
        slots_keep_easy(p.l[0], 4096);
        assert(first & 20224u64 == 20224u64);
        slots_keep_easy(first, 8192);
        assert(second & 20224u64 == 20224u64);
        slots_keep_easy(second, 32768);
    }
    let (q, steps, _) = slots_probe_finish(fs, bytes, ready, neg, used);
    p.chain(fs, bytes, before, ready, steps);
    safe_chain(fs, bytes, p, before, ready, steps);
    (q, before+steps)
}

/// The initial low bit is a positive stop. The same guard identifies
/// the case where a second threshold can replace it.
#[verifier::spinoff_prover]
proof fn slots_probe_initial_stop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_top_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 501, p.l.len() == 19, p.x == Words::Empty, p.l[4] != 0,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let low = p.l[4];
        let top = p.l[2] ^ low;
        let narrow = low == 1 && top >= 2 && top & top.wrapping_sub(1) == 0;
        &&& goes(fs, bytes, p, 30, q)
        &&& q == (Plain { pc: if narrow { 523usize } else { 537usize },
            l: p.l.update(17, low).update(14, top), paid: p.paid+55, ..p })
        &&& q.l[17] > 0
    }),
{
    reveal(slots_top_code);
    reveal(top_op);
    let e = Words::Empty;
    let low = p.l[4];
    let top = p.l[2] ^ low;
    let narrow = low == 1 && top >= 2 && top & top.wrapping_sub(1) == 0;
    let get_low = load(fs, bytes, p, 4);
    let stop = store(fs, bytes, get_low, 17, low, e);
    let t = kept(fs, bytes, stop, 2, 4, 9, 14);
    let low_eq = binary_by(fs, bytes, t, 4, 1, 10);
    let top_lt = binary_by(fs, bytes, low_eq, 14, 2, 11);
    let low_one = low == 1;
    let top_large = top >= 2;
    let top_single = top & top.wrapping_sub(1) == 0;
    let low_test = bit(low_one);
    let top_test = bit(top_large);
    neg_goes(fs, bytes, neg, top_lt, one(low_test), bit(top < 2));
    let top_ge = gave(top_lt, top_test, one(low_test), top_lt.paid+7);
    let eligible = combine(fs, bytes, top_ge, 7, low_test, top_test, e);
    let first = load(fs, bytes, eligible, 14);
    let rest = binary_by(fs, bytes, first, 14, 1, 1);
    let test_power = combine(fs, bytes, rest, 7, top, top.wrapping_sub(1), eligible.x);
    let j = bit(top_single);
    let candidate = bit(low_one && top_large);
    assert(low_test & top_test == candidate) by (bit_vector)
        requires low_test == bit(low_one), top_test == bit(top_large), candidate == bit(low_one && top_large);
    assert(candidate & j == bit(narrow)) by (bit_vector)
        requires candidate == bit(low_one && top_large), j == bit(top_single),
            narrow == (low_one && top_large && top_single);
    neg_goes(fs, bytes, neg, test_power, one(candidate), top & top.wrapping_sub(1));
    let pow = gave(test_power, j, one(candidate), test_power.paid+7);
    let both = combine(fs, bytes, pow, 7, candidate, j, e);
    let q = branch(fs, bytes, both, 537, bit(narrow), e);
    goes_on(fs, bytes, p, 1, get_low, 1, stop);
    goes_on(fs, bytes, p, 2, stop, 4, t);
    goes_on(fs, bytes, p, 6, t, 3, low_eq);
    goes_on(fs, bytes, p, 9, low_eq, 3, top_lt);
    goes_on(fs, bytes, p, 12, top_lt, 5, top_ge);
    goes_on(fs, bytes, p, 17, top_ge, 1, eligible);
    goes_on(fs, bytes, p, 18, eligible, 1, first);
    goes_on(fs, bytes, p, 19, first, 3, rest);
    goes_on(fs, bytes, p, 22, rest, 1, test_power);
    goes_on(fs, bytes, p, 23, test_power, 5, pow);
    goes_on(fs, bytes, p, 28, pow, 1, both);
    goes_on(fs, bytes, p, 29, both, 1, q);
    q
}

/// Continuing after the top guard preserves a positive stop at PC540.
/// The narrow tail branch reaches the argument loads at PC529.
#[verifier::spinoff_prover]
proof fn slots_probe_update_stop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_top_code(fs, p.id, neg), p.l.len() == 19, p.x == Words::Empty,
        p.pc == 523 && p.l[14] != 0 || p.pc == 537 && p.l[17] != 0,
    ensures ({
        let (q, steps) = out;
        let tail = p.pc == 523 && p.l[13] < p.l[14];
        let l = if p.pc == 523 { p.l.update(17, p.l[14]) } else { p.l.update(14, 0) };
        &&& goes(fs, bytes, p, steps, q)
        &&& steps == if p.pc == 537 { 3nat } else if tail { 6nat } else { 7nat }
        &&& q == (Plain { pc: if tail { 529usize } else { 540usize }, l,
            paid: p.paid + if p.pc == 523 { 9int } else { 2int }, ..p })
        &&& q.l[17] > 0
    }),
{
    reveal(slots_top_code);
    reveal(top_op);
    let e = Words::Empty;
    if p.pc == 537 {
        let z = literal(fs, bytes, p, 0);
        let b = store(fs, bytes, z, 14, 0, e);
        let q = close(fs, bytes, b);
        goes_on(fs, bytes, p, 1, z, 1, b);
        goes_on(fs, bytes, p, 2, b, 1, q);
        return (q, 3);
    }
    let top = load(fs, bytes, p, 14);
    let stop = store(fs, bytes, top, 17, p.l[14], e);
    let test = binary_of(fs, bytes, stop, 13, 17, 11);
    let tail = p.l[13] < p.l[14];
    let next = branch(fs, bytes, test, 536, bit(tail), e);
    goes_on(fs, bytes, p, 1, top, 1, stop);
    goes_on(fs, bytes, p, 2, stop, 3, test);
    goes_on(fs, bytes, p, 5, test, 1, next);
    if tail {
        return (next, 6);
    }
    let q = stepped(fs, bytes, next);
    goes_on(fs, bytes, p, 6, next, 1, q);
    (q, 7)
}

/// Compose the stop selection before the band and probe scans.
#[verifier::spinoff_prover]
proof fn slots_probe_prepare_stop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_top_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 501, p.l.len() == 19, p.x == Words::Empty, p.l[4] != 0,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        let low = p.l[4];
        let top = p.l[2] ^ low;
        let narrow = low == 1 && top >= 2 && top & top.wrapping_sub(1) == 0;
        let tail = narrow && p.l[13] < top;
        let l = p.l.update(17, if narrow { top } else { low }).update(14, if narrow { top } else { 0 });
        &&& goes(fs, bytes, p, steps, q)
        &&& steps == if !narrow { 33nat } else if tail { 36nat } else { 37nat }
        &&& q == (Plain { pc: if tail { 529usize } else { 540usize }, l,
            paid: p.paid + if narrow { 64int } else { 57int }, ..p })
        &&& q.l[17] > 0
    }),
{
    let first = slots_probe_initial_stop(fs, bytes, p, neg);
    let (q, after) = slots_probe_update_stop(fs, bytes, first, neg);
    goes_on(fs, bytes, p, 30, first, after, q);
    assert(q.l =~= p.l.update(17, q.l[17]).update(14, q.l[14]));
    (q, 30 + after)
}

/// Return through the real top-bit tail call, preserving its original parent.
#[verifier::spinoff_prover]
proof fn slots_probe_top_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, Plain))
    requires slots_top_code(fs, p.id, neg), tail_shape(fs, tail_id(fs, p.id), neg),
        p.pc == 529, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (cut, q) = out;
        let (sel, a, top, prefix) = (p.l[0], p.l[1], p.l[14], p.l[13]);
        let steps = tail_steps(a, top, prefix);
        let ticks = tail_ticks(a, top, prefix);
        &&& p.run(fs, bytes, 4+steps) == Turn::Go(cut)
        &&& p.run(fs, bytes, 5+steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, 5 + steps)
        &&& cut.id == p.id && cut.pc == 534 && at(fs, cut, 0) == Kind::Return
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q == leaves(p, tail_word(sel, a, top, prefix), p.paid+4+ticks)
    }),
{
    reveal(slots_top_code);
    reveal(top_op);
    let (sel, a, top, prefix) = (p.l[0], p.l[1], p.l[14], p.l[13]);
    let e = Words::Empty;
    let call = moved(p, 4, slots_args(sel, a, top, prefix, e), p.l, 4);
    assert(goes(fs, bytes, p, 4, call)) by { reveal_with_fuel(goes, 5); }
    goes_walks(fs, bytes, p, 4, call);
    walks_run(fs, bytes, p, 4, call);
    let child = tail_id(fs, p.id);
    tail_call(fs, bytes, child, neg, call, e, sel, a, top, prefix);
    let value = tail_word(sel, a, top, prefix);
    let steps = tail_steps(a, top, prefix);
    let cut = gave(call, value, e, call.paid+tail_ticks(a, top, prefix));
    p.chain(fs, bytes, 4, call, steps);
    safe_chain(fs, bytes, p, 4, call, steps);
    let q = returned(fs, bytes, cut, value);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    assert(cut.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    p.chain(fs, bytes, 4+steps, cut, 1);
    goes_walks(fs, bytes, cut, 1, q);
    walks_run(fs, bytes, cut, 1, q);
    safe_chain(fs, bytes, p, 4+steps, cut, 1);
    (cut, q)
}

/// The real band head chooses the scan or skips directly to the probe.
#[verifier::spinoff_prover]
proof fn slots_probe_band_entry(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_band_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 540, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let v = p.l[2] & p.l[2].wrapping_add(p.l[4]);
        &&& goes(fs, bytes, p, 11, q)
        &&& q == (Plain { pc: if v == 0 { 547usize } else { 644usize },
            paid: p.paid+19, ..p })
    }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let e = Words::Empty;
    let b = p.l[2];
    let l = p.l[4];
    let m = b & b.wrapping_add(l);
    let a = load(fs, bytes, p, 2);
    let add = binary_of(fs, bytes, a, 2, 4, 0);
    let test = combine(fs, bytes, add, 7, b, b.wrapping_add(l), e);
    neg_goes(fs, bytes, neg, test, e, m);
    let branch_arg = gave(test, bit(m == 0), e, test.paid+7);
    let q = branch(fs, bytes, branch_arg, 644, bit(m == 0), e);
    goes_on(fs, bytes, p, 1, a, 3, add);
    goes_on(fs, bytes, p, 4, add, 1, test);
    goes_on(fs, bytes, p, 5, test, 5, branch_arg);
    goes_on(fs, bytes, p, 10, branch_arg, 1, q);
    q
}

/// The first band guard uses the same prefix and divisor in the active frame.
#[verifier::spinoff_prover]
proof fn slots_probe_band_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_band_code(fs, p.id, neg), p.pc == 547, p.l.len() == 19, p.x == Words::Empty,
    ensures goes(fs, bytes, p, 4, q),
        q == (Plain { pc: if p.l[13] < p.l[2] { 551usize } else { 603usize },
            paid: p.paid+7, ..p }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let a = binary_of(fs, bytes, p, 13, 2, 11);
    let q = branch(fs, bytes, a, 603, bit(p.l[13] < p.l[2]), Words::Empty);
    goes_on(fs, bytes, p, 3, a, 1, q);
    q
}

/// When the prefix is below the divisor, the band arm sets two flags and
/// records the actual quotient before checking the rest.
#[verifier::spinoff_prover]
proof fn slots_probe_band_quotient(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_band_code(fs, p.id, neg), p.pc == 551,
        p.l.len() == 19, p.x == Words::Empty, p.l[4] != 0,
    ensures ({
        let n = p.l[13] / p.l[4];
        let select = p.l[0] | 3072u64;
        &&& goes(fs, bytes, p, 8, q)
        &&& q == moved(p, 8, Words::Empty, p.l.update(0, select).update(6, n), 14)
    }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let e = Words::Empty;
    let prefix = p.l[13];
    let low = p.l[4];
    let sel = kept_by(fs, bytes, p, 0, 3072, 8, 0);
    let a = load(fs, bytes, sel, 13);
    let b = load(fs, bytes, a, 4);
    let division = divide(fs, bytes, b, 3, prefix, low, e);
    let q = store(fs, bytes, division, 6, prefix / low, e);
    goes_on(fs, bytes, p, 4, sel, 1, a);
    goes_on(fs, bytes, p, 5, a, 1, b);
    goes_on(fs, bytes, p, 6, b, 1, division);
    goes_on(fs, bytes, p, 7, division, 1, q);
    q
}

/// The three successive band flags depend on the stored quotient and
/// the original divisor and low bit.
#[verifier::spinoff_prover]
proof fn slots_probe_band_flags(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_band_code(fs, p.id, neg), p.pc == 559, p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let (q, steps) = out;
        let (n, b, low) = (p.l[6], p.l[2], p.l[4]);
        let first = n != 0;
        let second = n & n.wrapping_add(1) != 0;
        let third = b.wrapping_add(low) != 0;
        let start = if first { p.l[0] | 16384u64 } else { p.l[0] };
        let prior = if second { start | 32768u64 } else { start };
        let select = if third { prior | 512u64 } else { prior };
        let hits = when(first, 1) + when(second, 1) + when(third, 1);
        &&& steps == (12+5*hits) as nat
        &&& goes(fs, bytes, p, steps, q)
        &&& q == moved(p, 27, Words::Empty, p.l.update(0, select), 21+7*hits)
    }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let e = Words::Empty;
    let (n, b, low) = (p.l[6], p.l[2], p.l[4]);
    let first = load(fs, bytes, p, 6);
    let after_first = mark(fs, bytes, first, 0, 16384, n, e);
    let test = super::leaf_scalars::beside(fs, bytes, after_first, 6, 0);
    let power = n & n.wrapping_add(1);
    let after_second = mark(fs, bytes, test, 0, 32768, power, e);
    let add = binary_of(fs, bytes, after_second, 2, 4, 0);
    let sum = b.wrapping_add(low);
    let q = mark(fs, bytes, add, 0, 512, sum, e);
    let x = when(n != 0, 5);
    let y = when(power != 0, 5);
    let z = when(sum != 0, 5);
    goes_on(fs, bytes, p, 1, first, (1+x) as nat, after_first);
    goes_on(fs, bytes, p, (2+x) as nat, after_first, 5, test);
    goes_on(fs, bytes, p, (7+x) as nat, test, (1+y) as nat, after_second);
    goes_on(fs, bytes, p, (8+x+y) as nat, after_second, 3, add);
    goes_on(fs, bytes, p, (11+x+y) as nat, add, (1+z) as nat, q);
    assert(q.l =~= p.l.update(0, q.l[0]));
    (q, (12+x+y+z) as nat)
}

/// The last below-divisor branch condition controls one flag, then the
/// active frame returns at PC601.
#[verifier::spinoff_prover]
proof fn slots_probe_band_below_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat, Plain))
    requires slots_band_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 586, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps, cut) = out;
        let mark_bit = p.l[4] == 2 && p.l[1] != u64::MAX;
        let select = if mark_bit { p.l[0] | 256u64 } else { p.l[0] };
        let ticks = 25 + when(mark_bit, 7);
        &&& steps == (15 + when(mark_bit, 5)) as nat
        &&& goes(fs, bytes, p, (steps-1) as nat, cut)
        &&& goes(fs, bytes, p, steps, q)
        &&& cut.pc == 601 && cut.id == p.id && cut.x == one(select)
        &&& at(fs, cut, 0) == Kind::Return && cut.turn(fs, bytes) == Turn::Go(q)
        &&& q == leaves(p, select, p.paid+ticks)
    }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let e = Words::Empty;
    let first = p.l[4] == 2;
    let second = p.l[1] != u64::MAX;
    let x = bit(first);
    let y = bit(second);
    let test = bit(first && second);
    assert(x & y == test) by (bit_vector)
        requires x == bit(first), y == bit(second), test == bit(first && second);
    let low = binary_by(fs, bytes, p, 4, 2, 10);
    let arg = binary_by(fs, bytes, low, 1, u64::MAX, 10);
    neg_goes(fs, bytes, neg, arg, one(x), bit(!second));
    let differs = gave(arg, y, one(x), arg.paid+7);
    let both = combine(fs, bytes, differs, 7, x, y, e);
    let marked = mark(fs, bytes, both, 0, 256, test, e);
    let cut = load(fs, bytes, marked, 0);
    let q = returned(fs, bytes, cut, marked.l[0]);
    let extra = when(first && second, 5);
    goes_on(fs, bytes, p, 3, low, 3, arg);
    goes_on(fs, bytes, p, 6, arg, 5, differs);
    goes_on(fs, bytes, p, 11, differs, 1, both);
    goes_on(fs, bytes, p, 12, both, (1+extra) as nat, marked);
    goes_on(fs, bytes, p, (13+extra) as nat, marked, 1, cut);
    goes_on(fs, bytes, p, (14+extra) as nat, cut, 1, q);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    (q, (15+extra) as nat, cut)
}

/// Either band mask can be tested in six real steps without changing the frame.
#[verifier::spinoff_prover]
proof fn slots_probe_band_mask(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize,
    mask: u64, otherwise: usize) -> (q: Plain)
    requires slots_band_code(fs, p.id, neg), p.l.len() == 19, p.x == Words::Empty,
        p.pc == 603 && mask == 61184 && otherwise == 612
            || p.pc == 612 && mask == 20224 && otherwise == 643,
    ensures goes(fs, bytes, p, 6, q),
        q == (Plain { pc: if p.l[0] & mask == mask { (p.pc+6) as usize } else { otherwise },
            paid: p.paid+12, ..p }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let e = Words::Empty;
    let selected = p.l[0] & mask;
    let a = binary_by(fs, bytes, p, 0, mask, 7);
    let b = literal(fs, bytes, a, mask);
    let test = combine(fs, bytes, b, 10, selected, mask, e);
    let q = branch(fs, bytes, test, otherwise, bit(selected == mask), e);
    goes_on(fs, bytes, p, 3, a, 1, b);
    goes_on(fs, bytes, p, 4, b, 1, test);
    goes_on(fs, bytes, p, 5, test, 1, q);
    q
}

/// The enabled band test records the prefix and its lowest set bit.
#[verifier::spinoff_prover]
proof fn slots_probe_band_prefix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_band_code(fs, p.id, neg), p.pc == 618, p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let n = p.l[13];
        &&& goes(fs, bytes, p, 8, q)
        &&& q == moved(p, 8, Words::Empty, p.l.update(6, n).update(7, first_one(n)), 14)
    }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let e = Words::Empty;
    let n = p.l[13];
    let a = load(fs, bytes, p, 13);
    let b = store(fs, bytes, a, 6, n, e);
    let c = load(fs, bytes, b, 6);
    let z = literal(fs, bytes, c, 0);
    let d = load(fs, bytes, z, 6);
    let minus = combine(fs, bytes, d, 1, 0, n, one(n));
    let shared = combine(fs, bytes, minus, 7, n, 0u64.wrapping_sub(n), e);
    let q = store(fs, bytes, shared, 7, first_one(n), e);
    goes_on(fs, bytes, p, 1, a, 1, b);
    goes_on(fs, bytes, p, 2, b, 1, c);
    goes_on(fs, bytes, p, 3, c, 1, z);
    goes_on(fs, bytes, p, 4, z, 1, d);
    goes_on(fs, bytes, p, 5, d, 1, minus);
    goes_on(fs, bytes, p, 6, minus, 1, shared);
    goes_on(fs, bytes, p, 7, shared, 1, q);
    q
}

/// The actual band guards either point to the lone Return or expose an
/// End chain where the state continues into the probe unchanged.
#[verifier::spinoff_prover]
proof fn slots_probe_band_decide(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat))
    requires slots_band_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 626, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        let (low, c, n) = (p.l[4], p.l[7], p.l[6]);
        let enough = low >= c;
        let below = n & n.wrapping_add(c) == 0;
        let pc = if !enough { 642usize } else if below { 638usize } else { 641usize };
        &&& steps == if enough { 20nat } else { 9nat }
        &&& goes(fs, bytes, p, steps, q)
        &&& q == (Plain { pc, paid: p.paid + if enough { 33int } else { 14int }, ..p })
    }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let e = Words::Empty;
    let (low, c, n) = (p.l[4], p.l[7], p.l[6]);
    let cmp = binary_of(fs, bytes, p, 4, 7, 11);
    neg_goes(fs, bytes, neg, cmp, e, bit(low < c));
    let test = gave(cmp, bit(low >= c), e, cmp.paid+7);
    let a = branch(fs, bytes, test, 642, bit(low >= c), e);
    goes_on(fs, bytes, p, 3, cmp, 5, test);
    goes_on(fs, bytes, p, 8, test, 1, a);
    if low < c {
        return (a, 9);
    }
    let first = load(fs, bytes, a, 6);
    let sum = binary_of(fs, bytes, first, 6, 7, 0);
    let overlap = n & n.wrapping_add(c);
    let b = combine(fs, bytes, sum, 7, n, n.wrapping_add(c), e);
    neg_goes(fs, bytes, neg, b, e, overlap);
    let mark = gave(b, bit(overlap == 0), e, b.paid+7);
    let q = branch(fs, bytes, mark, 641, bit(overlap == 0), e);
    goes_on(fs, bytes, p, 9, a, 1, first);
    goes_on(fs, bytes, p, 10, first, 3, sum);
    goes_on(fs, bytes, p, 13, sum, 1, b);
    goes_on(fs, bytes, p, 14, b, 5, mark);
    goes_on(fs, bytes, p, 19, mark, 1, q);
    (q, 20)
}

/// A successful band test returns the unchanged selected word.
#[verifier::spinoff_prover]
proof fn slots_probe_band_early_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (q: Plain)
    requires slots_band_code(fs, p.id, neg), p.pc == 609 || p.pc == 638,
        p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
    ensures goes(fs, bytes, p, 2, q), q == leaves(p, p.l[0], p.paid+1),
{
    reveal(slots_band_code);
    reveal(band_op);
    let cut = load(fs, bytes, p, 0);
    let q = returned(fs, bytes, cut, p.l[0]);
    goes_on(fs, bytes, p, 1, cut, 1, q);
    q
}

/// Join the high-prefix band arm without assuming whether it returns.
#[verifier::spinoff_prover]
proof fn slots_probe_band_late(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize)
    -> (out: (Plain, nat, bool))
    requires slots_band_code(fs, p.id, neg), neg_code(fs, neg), neg < p.id,
        p.pc == 603, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps, returned) = out;
        &&& 8 <= steps <= 43
        &&& 13 <= q.paid-p.paid <= 72
        &&& goes(fs, bytes, p, steps, q)
        &&& if returned {
            q == leaves(p, p.l[0], q.paid)
        } else {
            q == (Plain { pc: 644, l: p.l.update(6, q.l[6]).update(7, q.l[7]), paid: q.paid, ..p })
        }
    }),
{
    reveal(slots_band_code);
    reveal(band_op);
    let first = slots_probe_band_mask(fs, bytes, p, neg, 61184, 612);
    if first.pc == 609 {
        let q = slots_probe_band_early_return(fs, bytes, first, neg);
        goes_on(fs, bytes, p, 6, first, 2, q);
        return (q, 8, true);
    }
    let second = slots_probe_band_mask(fs, bytes, first, neg, 20224, 643);
    goes_on(fs, bytes, p, 6, first, 6, second);
    if second.pc == 643 {
        let q = close(fs, bytes, second);
        goes_on(fs, bytes, p, 12, second, 1, q);
        assert(q.l =~= p.l.update(6, q.l[6]).update(7, q.l[7]));
        return (q, 13, false);
    }
    let tested = slots_probe_band_prefix(fs, bytes, second, neg);
    let (next, count) = slots_probe_band_decide(fs, bytes, tested, neg);
    goes_on(fs, bytes, p, 12, second, 8, tested);
    goes_on(fs, bytes, p, 20, tested, count, next);
    let before = 20 + count;
    if next.pc == 638 {
        let q = slots_probe_band_early_return(fs, bytes, next, neg);
        goes_on(fs, bytes, p, before, next, 2, q);
        return (q, before+2, true);
    }
    let (joined, extra) = if next.pc == 641 {
        (close(fs, bytes, next), 1nat)
    } else { (next, 0nat) };
    if extra != 0 {
        goes_on(fs, bytes, p, before, next, extra, joined);
    }
    let a = close(fs, bytes, joined);
    let q = close(fs, bytes, a);
    goes_on(fs, bytes, p, before+extra, joined, 1, a);
    goes_on(fs, bytes, p, before+extra+1, a, 1, q);
    (q, before+extra+2, false)
}

/// Finish the band scan or pass the original stop into the actual probe.
#[verifier::spinoff_prover]
proof fn slots_probe_band_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), tail_shape(fs, tail_id(fs, p.id), neg),
        ones_code(fs, accum_id(fs, p.id)), neg_code(fs, neg), neg < p.id,
        p.pc == 540, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[4] != 0, p.l[5] != 0, p.l[16] == 0, p.l[17] != 0, p.l[13] < 9223372036854775808u64,
        p.l[3] > 1 ==> p.l[0] & 20224u64 == 20224u64,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 5041
        &&& p.l[3] > 1 ==> q.paid - p.paid <= 4083
    }),
{
    reveal(slots_ones_code);
    let entry = slots_probe_band_entry(fs, bytes, p, neg);
    if entry.pc == 644 {
        let (q, steps) = slots_probe_return(fs, bytes, entry, neg, used);
        goes_walks(fs, bytes, p, 11, entry);
        walks_run(fs, bytes, p, 11, entry);
        p.chain(fs, bytes, 11, entry, steps);
        safe_chain(fs, bytes, p, 11, entry, steps);
        return (q, 11+steps);
    }
    let body = slots_probe_band_guard(fs, bytes, entry, neg);
    goes_on(fs, bytes, p, 11, entry, 4, body);
    if body.pc == 551 {
        let scan = slots_probe_band_quotient(fs, bytes, body, neg);
        let (flags, middle) = slots_probe_band_flags(fs, bytes, scan, neg);
        let (q, after, _) = slots_probe_band_below_return(fs, bytes, flags, neg);
        goes_on(fs, bytes, p, 15, body, 8, scan);
        goes_on(fs, bytes, p, 23, scan, middle, flags);
        goes_on(fs, bytes, p, 23+middle, flags, after, q);
        let steps = 23+middle+after;
        goes_walks(fs, bytes, p, steps, q);
        walks_run(fs, bytes, p, steps, q);
        return (q, steps);
    }
    let (ready, before, returned) = slots_probe_band_late(fs, bytes, body, neg);
    goes_on(fs, bytes, p, 15, body, before, ready);
    goes_walks(fs, bytes, p, 15+before, ready);
    walks_run(fs, bytes, p, 15+before, ready);
    if returned {
        return (ready, 15+before);
    }
    let (q, steps) = slots_probe_return(fs, bytes, ready, neg, used);
    p.chain(fs, bytes, 15+before, ready, steps);
    safe_chain(fs, bytes, p, 15+before, ready, steps);
    (q, 15+before+steps)
}

/// At PC501 the same snapshot either returns through clock_tail or
/// reaches the band and probe with the initialized positive stop.
#[verifier::spinoff_prover]
proof fn slots_probe_from_501(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), tail_shape(fs, tail_id(fs, p.id), neg),
        ones_code(fs, accum_id(fs, p.id)), neg_code(fs, neg), neg < p.id,
        p.pc == 501, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[4] != 0, p.l[5] != 0, p.l[16] == 0, p.l[13] < 9223372036854775808u64,
        p.l[3] > 1 ==> p.l[0] & 20224u64 == 20224u64,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 5105
        &&& p.l[3] > 1 ==> q.paid - p.paid <= 4147
    }),
{
    reveal(slots_ones_code);
    let (ready, before) = slots_probe_prepare_stop(fs, bytes, p, neg);
    goes_walks(fs, bytes, p, before, ready);
    walks_run(fs, bytes, p, before, ready);
    if ready.pc == 529 {
        let (_, q) = slots_probe_top_return(fs, bytes, ready, neg);
        let steps = 5+tail_steps(ready.l[1], ready.l[14], ready.l[13]);
        assert(tail_ticks(ready.l[1], ready.l[14], ready.l[13]) <= 128);
        p.chain(fs, bytes, before, ready, steps);
        safe_chain(fs, bytes, p, before, ready, steps);
        (q, before+steps)
    } else {
        let (q, steps) = slots_probe_band_return(fs, bytes, ready, neg, used);
        p.chain(fs, bytes, before, ready, steps);
        safe_chain(fs, bytes, p, before, ready, steps);
        (q, before+steps)
    }
}

/// The first ordinary scan tests the same nonempty low-run prefix and
/// selects its real body or the next guard.
#[verifier::spinoff_prover]
proof fn slots_probe_run_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 331, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let prefix = p.l[13];
        let keep = prefix < p.l[5] && prefix & prefix.wrapping_add(1) == 0 && prefix != 0;
        &&& goes(fs, bytes, p, 24, q)
        &&& q == (Plain { pc: if keep { 347usize } else { 392usize }, paid: p.paid+46, ..p })
    }),
{
    reveal(slots_ones_code);
    reveal(ones_op);
    let e = Words::Empty;
    let prefix = p.l[13];
    let within = prefix < p.l[5];
    let overlap = prefix & prefix.wrapping_add(1);
    let contiguous = overlap == 0;
    let present = prefix != 0;
    let first = bit(within && contiguous);
    let keep = bit(within && contiguous && present);
    assert(bit(within) & bit(contiguous) == first) by (bit_vector)
        requires first == bit(within && contiguous);
    assert(first & bit(present) == keep) by (bit_vector)
        requires first == bit(within && contiguous), keep == bit(within && contiguous && present);
    let bound = binary_of(fs, bytes, p, 13, 5, 11);
    let a = super::leaf_scalars::beside(fs, bytes, bound, 13, 0);
    neg_goes(fs, bytes, neg, a, one(bit(within)), overlap);
    let b = gave(a, bit(contiguous), one(bit(within)), a.paid+7);
    let both = combine(fs, bytes, b, 7, bit(within), bit(contiguous), e);
    let zero = binary_by(fs, bytes, both, 13, 0, 10);
    neg_goes(fs, bytes, neg, zero, one(first), bit(!present));
    let nonempty = gave(zero, bit(present), one(first), zero.paid+7);
    let test = combine(fs, bytes, nonempty, 7, first, bit(present), e);
    let q = branch(fs, bytes, test, 392, keep, e);
    goes_on(fs, bytes, p, 3, bound, 5, a);
    goes_on(fs, bytes, p, 8, a, 5, b);
    goes_on(fs, bytes, p, 13, b, 1, both);
    goes_on(fs, bytes, p, 14, both, 3, zero);
    goes_on(fs, bytes, p, 17, zero, 5, nonempty);
    goes_on(fs, bytes, p, 22, nonempty, 1, test);
    goes_on(fs, bytes, p, 23, test, 1, q);
    q
}

/// The next scan consumes the original easy-bit mask and bounds the prefix.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), p.pc == 392, p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let keep = p.l[13] < p.l[5] && p.l[0] & 20224u64 == 20224u64;
        &&& goes(fs, bytes, p, 10, q)
        &&& q == (Plain { pc: if keep { 402usize } else { 501usize }, paid: p.paid+22, ..p })
    }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let e = Words::Empty;
    let within = p.l[13] < p.l[5];
    let selected = p.l[0] & 20224u64;
    let complete = selected == 20224u64;
    let keep = bit(within && complete);
    assert(bit(within) & bit(complete) == keep) by (bit_vector)
        requires keep == bit(within && complete);
    let a = binary_of(fs, bytes, p, 13, 5, 11);
    let mask = binary_by(fs, bytes, a, 0, 20224, 7);
    let literal = literal(fs, bytes, mask, 20224);
    let equal = combine(fs, bytes, literal, 10, selected, 20224, one(bit(within)));
    let test = combine(fs, bytes, equal, 7, bit(within), bit(complete), e);
    let q = branch(fs, bytes, test, 501, keep, e);
    goes_on(fs, bytes, p, 3, a, 3, mask);
    goes_on(fs, bytes, p, 6, mask, 1, literal);
    goes_on(fs, bytes, p, 7, literal, 1, equal);
    goes_on(fs, bytes, p, 8, equal, 1, test);
    goes_on(fs, bytes, p, 9, test, 1, q);
    q
}

/// Record the actual shifting threshold and test whether the prefix is
/// a single run relative to that threshold.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_first(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 402, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let prefix = p.l[13];
        let c = first_one(prefix);
        let bitrun = prefix & prefix.wrapping_add(c) == 0;
        &&& goes(fs, bytes, p, 17, q)
        &&& q == (Plain { pc: if bitrun { 415usize } else { 500usize },
            l: p.l.update(7, c), paid: p.paid+31, ..p })
    }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let e = Words::Empty;
    let prefix = p.l[13];
    let low = first_one(prefix);
    let a = load(fs, bytes, p, 13);
    let z = literal(fs, bytes, a, 0);
    let b = load(fs, bytes, z, 13);
    let minus = combine(fs, bytes, b, 1, 0, prefix, one(prefix));
    let low_word = combine(fs, bytes, minus, 7, prefix, 0u64.wrapping_sub(prefix), e);
    let stored = store(fs, bytes, low_word, 7, low, e);
    let c = load(fs, bytes, stored, 13);
    let sum = binary_of(fs, bytes, c, 13, 7, 0);
    let m = prefix & prefix.wrapping_add(low);
    let test = combine(fs, bytes, sum, 7, prefix, prefix.wrapping_add(low), e);
    neg_goes(fs, bytes, neg, test, e, m);
    let ok = gave(test, bit(m == 0), e, test.paid+7);
    let q = branch(fs, bytes, ok, 500, bit(m == 0), e);
    goes_on(fs, bytes, p, 1, a, 1, z);
    goes_on(fs, bytes, p, 2, z, 1, b);
    goes_on(fs, bytes, p, 3, b, 1, minus);
    goes_on(fs, bytes, p, 4, minus, 1, low_word);
    goes_on(fs, bytes, p, 5, low_word, 1, stored);
    goes_on(fs, bytes, p, 6, stored, 1, c);
    goes_on(fs, bytes, p, 7, c, 3, sum);
    goes_on(fs, bytes, p, 10, sum, 1, test);
    goes_on(fs, bytes, p, 11, test, 5, ok);
    goes_on(fs, bytes, p, 16, ok, 1, q);
    q
}

/// A shifted prefix can use the gap branch only if the low bit is large enough.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_gap_gate(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 415, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures goes(fs, bytes, p, 9, q),
        q == (Plain { pc: if p.l[4] >= p.l[7] {420usize} else {446usize},
            paid: p.paid+14, ..p }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let e = Words::Empty;
    let below = p.l[4] < p.l[7];
    let a = binary_of(fs, bytes, p, 4, 7, 11);
    neg_goes(fs, bytes, neg, a, e, bit(below));
    let yes = gave(a, bit(!below), e, a.paid+7);
    let q = branch(fs, bytes, yes, 446, bit(!below), e);
    goes_on(fs, bytes, p, 3, a, 5, yes);
    goes_on(fs, bytes, p, 8, yes, 1, q);
    q
}

/// The shifted short branch computes the gap and tests it before
/// returning at PC444.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_gap_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 420, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        let gap = first_one(p.l[2].wrapping_add(p.l[4]));
        let mark_bit = gap != 0 && p.l[13] >= gap;
        let s = if mark_bit { p.l[0] | 4096u64 } else { p.l[0] };
        let count = if gap == 0 { 14nat } else { (24 + when(mark_bit,5)) as nat };
        let ticks = if gap == 0 { 22int } else { 36 + when(mark_bit,7) };
        &&& steps == count && goes(fs, bytes, p, steps, q)
        &&& q == leaves(p, s, p.paid+ticks)
    }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let e = Words::Empty;
    let word = p.l[2].wrapping_add(p.l[4]);
    let gap = first_one(word);
    let sum = kept(fs, bytes, p, 2, 4, 0, 15);
    let x = load(fs, bytes, sum, 15);
    let z = literal(fs, bytes, x, 0);
    let y = load(fs, bytes, z, 15);
    let minus = combine(fs, bytes, y, 1, 0, word, one(word));
    let low = combine(fs, bytes, minus, 7, word, 0u64.wrapping_sub(word), e);
    let slot = store(fs, bytes, low, 15, gap, e);
    let a = load(fs, bytes, slot, 15);
    let first = branch(fs, bytes, a, 443, gap, e);
    goes_on(fs, bytes, p, 4, sum, 1, x);
    goes_on(fs, bytes, p, 5, x, 1, z);
    goes_on(fs, bytes, p, 6, z, 1, y);
    goes_on(fs, bytes, p, 7, y, 1, minus);
    goes_on(fs, bytes, p, 8, minus, 1, low);
    goes_on(fs, bytes, p, 9, low, 1, slot);
    goes_on(fs, bytes, p, 10, slot, 1, a);
    goes_on(fs, bytes, p, 11, a, 1, first);
    let (ready, before) = if gap == 0 {
        (first, 12nat)
    } else {
        let enough = p.l[13] >= gap;
        let less = binary_of(fs, bytes, first, 13, 15, 11);
        neg_goes(fs, bytes, neg, less, e, bit(!enough));
        let test = gave(less, bit(enough), e, less.paid+7);
        let marked = mark(fs, bytes, test, 0, 4096, bit(enough), e);
        let extra = when(enough, 5);
        let ready = close(fs, bytes, marked);
        goes_on(fs, bytes, p, 12, first, 3, less);
        goes_on(fs, bytes, p, 15, less, 5, test);
        goes_on(fs, bytes, p, 20, test, (1+extra) as nat, marked);
        goes_on(fs, bytes, p, (21+extra) as nat, marked, 1, ready);
        (ready, (22+extra) as nat)
    };
    let cut = load(fs, bytes, ready, 0);
    let q = returned(fs, bytes, cut, ready.l[0]);
    goes_on(fs, bytes, p, before, ready, 1, cut);
    goes_on(fs, bytes, p, before+1, cut, 1, q);
    (q, before+2)
}

/// Each direct scan passes its own actual five arguments to div_used and
/// stores the result in the active frame.
#[verifier::spinoff_prover]
proof fn slots_probe_run_used(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), used_code(fs, used), used < p.id,
        p.pc == 310 || p.pc == 347 || p.pc == 356, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let a = if p.pc == 347 { p.l[13] } else { 1 };
        let b = p.l[2];
        let r = a.wrapping_sub(b);
        let value = used_bits(p.l[0], a, b, r, 8);
        &&& p.run(fs, bytes, 8+used_steps(a, b, r)) == Turn::Go(q)
        &&& p.safe(fs, bytes, 8 + used_steps(a, b, r))
        &&& q == moved(p, 9, Words::Empty, p.l.update(0, value), 11+proof_used_ticks(a, b, r))
        &&& 11 <= q.paid - p.paid <= 201
    }),
{
    reveal(slots_ones_code);
    reveal(ones_op);
    reveal(slots_early_code);
    reveal(early_op);
    let e = Words::Empty;
    let sel = p.l[0];
    let a = if p.pc == 347 { p.l[13] } else { 1 };
    let b = p.l[2];
    let r = a.wrapping_sub(b);
    let stack = Words::Put(8, Box::new(slots_args(sel, a, b, r, e)));
    let call = moved(p, 7, stack, p.l, 10);
    assert(goes(fs, bytes, p, 7, call)) by { reveal_with_fuel(goes, 8); }
    goes_walks(fs, bytes, p, 7, call);
    walks_run(fs, bytes, p, 7, call);
    used_call(fs, bytes, used, call, e, sel, a, b, r, 8);
    let n = used_steps(a, b, r);
    let value = used_bits(sel, a, b, r, 8);
    let result = gave(call, value, e, call.paid+proof_used_ticks(a, b, r));
    p.chain(fs, bytes, 7, call, n);
    safe_chain(fs, bytes, p, 7, call, n);
    let q = store(fs, bytes, result, 0, value, e);
    goes_walks(fs, bytes, result, 1, q);
    walks_run(fs, bytes, result, 1, q);
    p.chain(fs, bytes, 7+n, result, 1);
    safe_chain(fs, bytes, p, 7+n, result, 1);
    q
}

/// The direct scan completes the two remaining bit tests and returns at PC390.
#[verifier::spinoff_prover]
proof fn slots_probe_run_flags(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat, Plain))
    requires slots_ones_code(fs, p.id, neg, used), p.pc == 365,
        p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
    ensures ({
        let (q, steps, cut) = out;
        let mask = p.l[13] << 1;
        let b = p.l[2];
        let first = mask & b != 0;
        let second = (mask | b) ^ b != 0;
        let a = if first { p.l[0] | 1024u64 } else { p.l[0] };
        let value = if second { a | 256u64 } else { a };
        let hits = when(first, 1) + when(second, 1);
        &&& steps == (16+5*hits) as nat
        &&& goes(fs, bytes, p, (steps-1) as nat, cut) && goes(fs, bytes, p, steps, q)
        &&& cut.id == p.id && cut.pc == 390 && at(fs, cut, 0) == Kind::Return
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q == leaves(p, value, p.paid + 27 + 7*hits)
    }),
{
    reveal(slots_ones_code);
    reveal(ones_op);
    let e = Words::Empty;
    let b = p.l[2];
    let m = p.l[13] << 1;
    let saved = kept_by(fs, bytes, p, 13, 1, 5, 11);
    let common = binary_of(fs, bytes, saved, 11, 2, 7);
    let first = mark(fs, bytes, common, 0, 1024, m & b, e);
    let remaining = missing(fs, bytes, first, 11, 2);
    let second = mark(fs, bytes, remaining, 0, 256, (m | b) ^ b, e);
    let cut = load(fs, bytes, second, 0);
    let q = returned(fs, bytes, cut, second.l[0]);
    let x = when(m & b != 0, 5);
    let y = when((m | b) ^ b != 0, 5);
    goes_on(fs, bytes, p, 4, saved, 3, common);
    goes_on(fs, bytes, p, 7, common, (1+x) as nat, first);
    goes_on(fs, bytes, p, (8+x) as nat, first, 5, remaining);
    goes_on(fs, bytes, p, (13+x) as nat, remaining, (1+y) as nat, second);
    goes_on(fs, bytes, p, (14+x+y) as nat, second, 1, cut);
    goes_on(fs, bytes, p, (15+x+y) as nat, cut, 1, q);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    (q, (16+x+y) as nat, cut)
}

/// The true PC346 branch returns through the two audited div_used calls.
#[verifier::spinoff_prover]
proof fn slots_probe_run_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), used_code(fs, used), used < p.id,
        p.pc == 347, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& 0 <= q.paid - p.paid <= 443
    }),
{
    let first = slots_probe_run_used(fs, bytes, p, neg, used);
    let second = slots_probe_run_used(fs, bytes, first, neg, used);
    let (q, finish, _) = slots_probe_run_flags(fs, bytes, second, neg, used);
    let a = p.l[13];
    let b = p.l[2];
    let n = 8+used_steps(a, b, a.wrapping_sub(b));
    let m = 8+used_steps(1, b, 1u64.wrapping_sub(b));
    goes_walks(fs, bytes, second, finish, q);
    walks_run(fs, bytes, second, finish, q);
    p.chain(fs, bytes, n, first, m);
    safe_chain(fs, bytes, p, n, first, m);
    p.chain(fs, bytes, n+m, second, finish);
    safe_chain(fs, bytes, p, n+m, second, finish);
    (q, n+m+finish)
}

/// The wide shifted branch reads the marked column before its calculation.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_wide_gate(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), p.pc == 446, p.l.len() == 19, p.x == Words::Empty,
    ensures goes(fs, bytes, p, 4, q),
        q == (Plain { pc: if p.l[0] & 4096 == 0 {499usize} else {450usize},
            paid: p.paid+7, ..p }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let m = p.l[0] & 4096;
    let test = binary_by(fs, bytes, p, 0, 4096, 7);
    let q = branch(fs, bytes, test, 499, m, Words::Empty);
    goes_on(fs, bytes, p, 3, test, 1, q);
    q
}

/// The shifted wide arm binds the real subtraction and XOR mask.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_wide_mask(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), p.pc == 450, p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let (prefix, b) = (p.l[13], p.l[2]);
        let n = prefix.wrapping_sub(b);
        let mask = ((prefix ^ b) ^ n) & prefix;
        &&& goes(fs, bytes, p, 12, q)
        &&& q == moved(p, 12, Words::Empty, p.l.update(6, n).update(11, mask), 24)
    }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let e = Words::Empty;
    let (prefix, b) = (p.l[13], p.l[2]);
    let n = prefix.wrapping_sub(b);
    let diff = kept(fs, bytes, p, 13, 2, 1, 6);
    let first = binary_of(fs, bytes, diff, 13, 2, 9);
    let get_n = load(fs, bytes, first, 6);
    let second = combine(fs, bytes, get_n, 9, prefix ^ b, n, e);
    let get_prefix = load(fs, bytes, second, 13);
    let bits = (prefix ^ b) ^ n;
    let mask = combine(fs, bytes, get_prefix, 7, bits, prefix, e);
    let q = store(fs, bytes, mask, 11, bits & prefix, e);
    goes_on(fs, bytes, p, 4, diff, 3, first);
    goes_on(fs, bytes, p, 7, first, 1, get_n);
    goes_on(fs, bytes, p, 8, get_n, 1, second);
    goes_on(fs, bytes, p, 9, second, 1, get_prefix);
    goes_on(fs, bytes, p, 10, get_prefix, 1, mask);
    goes_on(fs, bytes, p, 11, mask, 1, q);
    q
}

/// The two shift-and-decrement words contribute the interval to the mask.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_wide_extend(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_ones_code(fs, p.id, neg, used), p.pc == 462, p.l.len() == 19, p.x == Words::Empty,
    ensures ({
        let first = (p.l[7] << 1).wrapping_sub(1);
        let second = (p.l[4] << 1).wrapping_sub(1);
        let mask = (first ^ second) | p.l[11];
        &&& goes(fs, bytes, p, 14, q)
        &&& q == moved(p, 14, Words::Empty, p.l.update(11, mask), 32)
    }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let e = Words::Empty;
    let first = (p.l[7] << 1).wrapping_sub(1);
    let second = (p.l[4] << 1).wrapping_sub(1);
    let a = binary_by(fs, bytes, p, 7, 1, 5);
    let b = literal(fs, bytes, a, 1);
    let lo = combine(fs, bytes, b, 1, p.l[7] << 1, 1, e);
    let c = binary_by(fs, bytes, lo, 4, 1, 5);
    let d = literal(fs, bytes, c, 1);
    let hi = combine(fs, bytes, d, 1, p.l[4] << 1, 1, one(first));
    let added = combine(fs, bytes, hi, 9, first, second, e);
    let prior = load(fs, bytes, added, 11);
    let mask = combine(fs, bytes, prior, 8, first ^ second, p.l[11], e);
    let q = store(fs, bytes, mask, 11, (first ^ second) | p.l[11], e);
    goes_on(fs, bytes, p, 3, a, 1, b);
    goes_on(fs, bytes, p, 4, b, 1, lo);
    goes_on(fs, bytes, p, 5, lo, 3, c);
    goes_on(fs, bytes, p, 8, c, 1, d);
    goes_on(fs, bytes, p, 9, d, 1, hi);
    goes_on(fs, bytes, p, 10, hi, 1, added);
    goes_on(fs, bytes, p, 11, added, 1, prior);
    goes_on(fs, bytes, p, 12, prior, 1, mask);
    goes_on(fs, bytes, p, 13, mask, 1, q);
    q
}

/// The wide arm records its two flags then returns through PC497.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_wide_flags(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), p.pc == 476,
        p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
    ensures ({
        let (q, steps) = out;
        let (sel, mask, b) = (p.l[0], p.l[11], p.l[2]);
        let first = mask & b != 0;
        let second = (mask | b) ^ b != 0;
        let a = if first { sel | 32768u64 } else { sel };
        let value = if second { a | 8192u64 } else { a };
        let hits = when(first, 1) + when(second, 1);
        &&& steps == (12+5*hits) as nat
        &&& goes(fs, bytes, p, steps, q)
        &&& q == leaves(p, value, p.paid+20+7*hits)
    }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let e = Words::Empty;
    let (mask, b) = (p.l[11], p.l[2]);
    let test = binary_of(fs, bytes, p, 11, 2, 7);
    let a = mark(fs, bytes, test, 0, 32768, mask & b, e);
    let apart = missing(fs, bytes, a, 11, 2);
    let b1 = mark(fs, bytes, apart, 0, 8192, (mask | b) ^ b, e);
    let cut = load(fs, bytes, b1, 0);
    let q = returned(fs, bytes, cut, b1.l[0]);
    let x = when(mask & b != 0, 5);
    let y = when((mask | b) ^ b != 0, 5);
    goes_on(fs, bytes, p, 3, test, (1+x) as nat, a);
    goes_on(fs, bytes, p, (4+x) as nat, a, 5, apart);
    goes_on(fs, bytes, p, (9+x) as nat, apart, (1+y) as nat, b1);
    goes_on(fs, bytes, p, (10+x+y) as nat, b1, 1, cut);
    goes_on(fs, bytes, p, (11+x+y) as nat, cut, 1, q);
    (q, (12+x+y) as nat)
}

/// Compose both shifted returns and the branch that reaches PC501.
#[verifier::spinoff_prover]
proof fn slots_probe_shift_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat, bool))
    requires slots_ones_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 392, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps, returned) = out;
        &&& steps > 0 && goes(fs, bytes, p, steps, q)
        &&& 0 <= q.paid - p.paid <= 164
        &&& if returned {
            q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        } else {
            &&& q == (Plain { pc: 501, l: p.l.update(7, q.l[7]), paid: q.paid, ..p })
            &&& q.paid - p.paid <= 74
        }
    }),
{
    reveal(slots_ones_code);
    reveal(shifted_op);
    let entry = slots_probe_shift_guard(fs, bytes, p, neg, used);
    if entry.pc == 501 {
        assert(entry.l =~= p.l.update(7, entry.l[7]));
        return (entry, 10, false);
    }
    let first = slots_probe_shift_first(fs, bytes, entry, neg, used);
    goes_on(fs, bytes, p, 10, entry, 17, first);
    if first.pc == 500 {
        let q = close(fs, bytes, first);
        goes_on(fs, bytes, p, 27, first, 1, q);
        return (q, 28, false);
    }
    let gate = slots_probe_shift_gap_gate(fs, bytes, first, neg, used);
    goes_on(fs, bytes, p, 27, first, 9, gate);
    if gate.pc == 420 {
        let (q, steps) = slots_probe_shift_gap_return(fs, bytes, gate, neg, used);
        goes_on(fs, bytes, p, 36, gate, steps, q);
        return (q, 36+steps, true);
    }
    let w = slots_probe_shift_wide_gate(fs, bytes, gate, neg, used);
    goes_on(fs, bytes, p, 36, gate, 4, w);
    if w.pc == 499 {
        let a = close(fs, bytes, w);
        let q = close(fs, bytes, a);
        goes_on(fs, bytes, p, 40, w, 1, a);
        goes_on(fs, bytes, p, 41, a, 1, q);
        return (q, 42, false);
    }
    let a = slots_probe_shift_wide_mask(fs, bytes, w, neg, used);
    let b = slots_probe_shift_wide_extend(fs, bytes, a, neg, used);
    let (q, steps) = slots_probe_shift_wide_flags(fs, bytes, b, neg, used);
    goes_on(fs, bytes, p, 40, w, 12, a);
    goes_on(fs, bytes, p, 52, a, 14, b);
    goes_on(fs, bytes, p, 66, b, steps, q);
    (q, 66+steps, true)
}

/// From PC331 the ordinary clock body either returns via the direct or
/// shifted scan, or continues through the top, band and probe.
#[verifier::spinoff_prover]
proof fn slots_probe_from_331(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), tail_shape(fs, tail_id(fs, p.id), neg),
        ones_code(fs, accum_id(fs, p.id)), neg_code(fs, neg), neg < p.id, used_code(fs, used), used < p.id,
        p.pc == 331, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[4] != 0, p.l[5] != 0, p.l[16] == 0, p.l[13] < 9223372036854775808u64,
        p.l[3] > 1 ==> p.l[0] & 20224u64 == 20224u64,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 5225
        &&& p.l[3] > 1 ==> q.paid - p.paid <= 4357
    }),
{
    let first = slots_probe_run_guard(fs, bytes, p, neg, used);
    goes_walks(fs, bytes, p, 24, first);
    walks_run(fs, bytes, p, 24, first);
    if first.pc == 347 {
        let (q, steps) = slots_probe_run_return(fs, bytes, first, neg, used);
        p.chain(fs, bytes, 24, first, steps);
        safe_chain(fs, bytes, p, 24, first, steps);
        return (q, 24+steps);
    }
    let (ready, before, returned) = slots_probe_shift_return(fs, bytes, first, neg, used);
    goes_on(fs, bytes, p, 24, first, before, ready);
    goes_walks(fs, bytes, p, 24+before, ready);
    walks_run(fs, bytes, p, 24+before, ready);
    if returned {
        return (ready, 24+before);
    }
    let (q, steps) = slots_probe_from_501(fs, bytes, ready, neg, used);
    p.chain(fs, bytes, 24+before, ready, steps);
    safe_chain(fs, bytes, p, 24+before, ready, steps);
    (q, 24+before+steps)
}

/// The mask at PC322 either returns immediately or admits the remaining scans.
#[verifier::spinoff_prover]
proof fn slots_probe_late_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_late_code(fs, p.id, neg), slots_ones_code(fs, p.id, neg, used),
        tail_shape(fs, tail_id(fs, p.id), neg), ones_code(fs, accum_id(fs, p.id)),
        neg_code(fs, neg), neg < p.id, used_code(fs, used), used < p.id,
        p.pc == 197, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        p.l[3] > 1, p.l[4] != 0, p.l[5] != 0, p.l[16] == 0, p.l[13] < 9223372036854775808u64,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 4404
    }),
{
    let entry = slots_late_gate(fs, bytes, neg, p);
    let start = slots_mask_gate(fs, bytes, neg, entry);
    let before = (18 + when(p.l[4] != 1, 5)) as nat;
    if start.pc == 329 {
        let q = returned(fs, bytes, start, entry.l[0]);
        goes_on(fs, bytes, p, before, entry, 7, start);
        goes_on(fs, bytes, p, before+7, start, 1, q);
        goes_walks(fs, bytes, p, before+8, q);
        walks_run(fs, bytes, p, before+8, q);
        return (q, before+8);
    }
    let (q, steps) = slots_probe_from_331(fs, bytes, start, neg, used);
    goes_on(fs, bytes, p, before, entry, 6, start);
    goes_walks(fs, bytes, p, before+6, start);
    walks_run(fs, bytes, p, before+6, start);
    p.chain(fs, bytes, before+6, start, steps);
    safe_chain(fs, bytes, p, before+6, start, steps);
    (q, before+6+steps)
}

/// The first early-position marks depend on the low bit, numerator and prefix.
#[verifier::spinoff_prover]
proof fn slots_probe_early_seed(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_early_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 216, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        let b = p.l[4] != 1;
        let a = p.l[1] != 0;
        let c = p.l[13] != 9223372036854775807u64;
        let x = if a { p.l[0] | 4096u64 } else { p.l[0] };
        let y = if c { x | 256u64 } else { x };
        let extra = when(a, 1) + when(c, 1);
        &&& steps == if b { (21+5*extra) as nat } else { 9nat }
        &&& goes(fs, bytes, p, steps, q)
        &&& q == moved(p, 23, Words::Empty, if b { p.l.update(0, y) } else { p.l },
            if b { 30+7*extra } else { 14int })
    }),
{
    reveal(slots_early_code);
    reveal(early_op);
    let e = Words::Empty;
    let odd = p.l[4] == 1;
    let a = binary_by(fs, bytes, p, 4, 1, 10);
    neg_goes(fs, bytes, neg, a, e, bit(odd));
    let test = gave(a, bit(!odd), e, a.paid+7);
    let start = branch(fs, bytes, test, 239, bit(!odd), e);
    goes_on(fs, bytes, p, 3, a, 5, test);
    goes_on(fs, bytes, p, 8, test, 1, start);
    if odd {
        return (start, 9);
    }
    let get = load(fs, bytes, start, 1);
    let first = mark(fs, bytes, get, 0, 4096, p.l[1], e);
    let top = 9223372036854775807u64;
    let prefix_at_top = p.l[13] == top;
    let check = binary_by(fs, bytes, first, 13, top, 10);
    neg_goes(fs, bytes, neg, check, e, bit(prefix_at_top));
    let pick = gave(check, bit(!prefix_at_top), e, check.paid+7);
    let second = mark(fs, bytes, pick, 0, 256, bit(!prefix_at_top), e);
    let q = close(fs, bytes, second);
    let x = when(p.l[1] != 0, 5);
    let y = when(!prefix_at_top, 5);
    goes_on(fs, bytes, p, 9, start, 1, get);
    goes_on(fs, bytes, p, 10, get, (1+x) as nat, first);
    goes_on(fs, bytes, p, (11+x) as nat, first, 3, check);
    goes_on(fs, bytes, p, (14+x) as nat, check, 5, pick);
    goes_on(fs, bytes, p, (19+x) as nat, pick, (1+y) as nat, second);
    goes_on(fs, bytes, p, (20+x+y) as nat, second, 1, q);
    assert(q.l =~= p.l.update(0, q.l[0]));
    (q, (21+x+y) as nat)
}

/// Preserve the early comparison's selected bit and reach the mode branch.
#[verifier::spinoff_prover]
proof fn slots_probe_early_prefix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_early_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 239, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        let mark_prefix = p.l[13] >= p.l[4];
        let word = if mark_prefix { p.l[0] | 16384u64 } else { p.l[0] };
        &&& steps == (9+when(mark_prefix,5)) as nat && goes(fs, bytes, p, steps, q)
        &&& q == moved(p, 10, Words::Empty, p.l.update(0, word), 14+when(mark_prefix,7))
    }),
{
    reveal(slots_early_code);
    reveal(early_op);
    let e = Words::Empty;
    let mark_prefix = p.l[13] >= p.l[4];
    let a = binary_of(fs, bytes, p, 13, 4, 11);
    neg_goes(fs, bytes, neg, a, e, bit(!mark_prefix));
    let test = gave(a, bit(mark_prefix), e, a.paid+7);
    let q = mark(fs, bytes, test, 0, 16384, bit(mark_prefix), e);
    let n = when(mark_prefix, 5);
    goes_on(fs, bytes, p, 3, a, 5, test);
    goes_on(fs, bytes, p, 8, test, (1+n) as nat, q);
    (q, (9+n) as nat)
}

/// Choose the ordinary early flag path or one last div_used call.
#[verifier::spinoff_prover]
proof fn slots_probe_early_route(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (q: Plain)
    requires slots_early_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 249, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let flags = p.l[1] >> 63 == 0 || p.l[4] != 1;
        &&& goes(fs, bytes, p, 18, q)
        &&& q == (Plain { pc: if flags {259usize} else {303usize}, paid: p.paid+31, ..p })
    }),
{
    reveal(slots_early_code);
    reveal(early_op);
    let e = Words::Empty;
    let high = p.l[1] >> 63;
    let flat = high == 0;
    let even = p.l[4] != 1;
    let flags = bit(flat || even);
    assert(bit(flat) | bit(even) == flags) by (bit_vector) requires flags == bit(flat || even);
    let a = binary_by(fs, bytes, p, 1, 63, 6);
    neg_goes(fs, bytes, neg, a, e, high);
    let b = gave(a, bit(flat), e, a.paid+7);
    let c = binary_by(fs, bytes, b, 4, 1, 10);
    neg_goes(fs, bytes, neg, c, one(bit(flat)), bit(!even));
    let d = gave(c, bit(even), one(bit(flat)), c.paid+7);
    let test = combine(fs, bytes, d, 8, bit(flat), bit(even), e);
    let q = branch(fs, bytes, test, 303, flags, e);
    goes_on(fs, bytes, p, 3, a, 5, b);
    goes_on(fs, bytes, p, 8, b, 3, c);
    goes_on(fs, bytes, p, 11, c, 5, d);
    goes_on(fs, bytes, p, 16, d, 1, test);
    goes_on(fs, bytes, p, 17, test, 1, q);
    q
}

/// Write the two unconditional flags and the real divisor edge flag.
#[verifier::spinoff_prover]
proof fn slots_probe_early_fixed_flags(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_early_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 259, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        let b = p.l[2];
        let bit512 = b | b.wrapping_sub(1) != u64::MAX;
        let sel = (p.l[0] | 1024u64) | 2048u64;
        let value = if bit512 { sel | 512u64 } else { sel };
        &&& steps == (21+when(bit512,5)) as nat && goes(fs, bytes, p, steps, q)
        &&& q == moved(p, 22, Words::Empty, p.l.update(0, value), 38+when(bit512,7))
    }),
{
    reveal(slots_early_code);
    reveal(early_op);
    let e = Words::Empty;
    let v = p.l[2];
    let first = kept_by(fs, bytes, p, 0, 1024, 8, 0);
    let second = kept_by(fs, bytes, first, 0, 2048, 8, 0);
    let a = load(fs, bytes, second, 2);
    let b = binary_by(fs, bytes, a, 2, 1, 1);
    let sum = v | v.wrapping_sub(1);
    let c = combine(fs, bytes, b, 8, v, v.wrapping_sub(1), e);
    let d = literal(fs, bytes, c, u64::MAX);
    let equal = combine(fs, bytes, d, 10, sum, u64::MAX, e);
    neg_goes(fs, bytes, neg, equal, e, bit(sum == u64::MAX));
    let test = gave(equal, bit(sum != u64::MAX), e, equal.paid+7);
    let q = mark(fs, bytes, test, 0, 512, bit(sum != u64::MAX), e);
    let extra = when(sum != u64::MAX, 5);
    goes_on(fs, bytes, p, 4, first, 4, second);
    goes_on(fs, bytes, p, 8, second, 1, a);
    goes_on(fs, bytes, p, 9, a, 3, b);
    goes_on(fs, bytes, p, 12, b, 1, c);
    goes_on(fs, bytes, p, 13, c, 1, d);
    goes_on(fs, bytes, p, 14, d, 1, equal);
    goes_on(fs, bytes, p, 15, equal, 5, test);
    goes_on(fs, bytes, p, 20, test, (1+extra) as nat, q);
    assert(q.l =~= p.l.update(0, q.l[0]));
    (q, (21+extra) as nat)
}

/// This last early flag arm crosses the original Else and End at PC321.
#[verifier::spinoff_prover]
proof fn slots_probe_early_low_flags(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_early_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        p.pc == 281, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        let enabled = p.l[4] >= 2;
        let marked = p.l[4] != 2 || p.l[1] >> 63 == 0;
        let sel = if enabled && marked { p.l[0] | 256u64 } else { p.l[0] };
        &&& steps == if enabled { (30+when(marked,5)) as nat } else { 11nat }
        &&& goes(fs, bytes, p, steps, q)
        &&& q == (Plain { pc: 322, l: p.l.update(0, sel),
            paid: p.paid + if enabled {45+when(marked,7)} else {14int}, ..p })
    }),
{
    reveal(slots_early_code);
    reveal(early_op);
    let e = Words::Empty;
    let low = p.l[4];
    let a = binary_by(fs, bytes, p, 4, 2, 11);
    neg_goes(fs, bytes, neg, a, e, bit(low < 2));
    let test = gave(a, bit(low >= 2), e, a.paid+7);
    let b = branch(fs, bytes, test, 302, bit(low >= 2), e);
    goes_on(fs, bytes, p, 3, a, 5, test);
    goes_on(fs, bytes, p, 8, test, 1, b);
    let (before_else, before) = if low < 2 { (b, 9nat) }
    else {
        let high = p.l[1] >> 63;
        let lhs = low != 2;
        let rhs = high == 0;
        let marked = bit(lhs || rhs);
        assert(bit(lhs) | bit(rhs) == marked) by (bit_vector) requires marked == bit(lhs || rhs);
        let a = binary_by(fs, bytes, b, 4, 2, 10);
        neg_goes(fs, bytes, neg, a, e, bit(!lhs));
        let c = gave(a, bit(lhs), e, a.paid+7);
        let d = binary_by(fs, bytes, c, 1, 63, 6);
        neg_goes(fs, bytes, neg, d, one(bit(lhs)), high);
        let rhs_state = gave(d, bit(rhs), one(bit(lhs)), d.paid+7);
        let test = combine(fs, bytes, rhs_state, 8, bit(lhs), bit(rhs), e);
        let marked_state = mark(fs, bytes, test, 0, 256, marked, e);
        let done = close(fs, bytes, marked_state);
        let extra = when(lhs || rhs, 5);
        goes_on(fs, bytes, p, 9, b, 3, a);
        goes_on(fs, bytes, p, 12, a, 5, c);
        goes_on(fs, bytes, p, 17, c, 3, d);
        goes_on(fs, bytes, p, 20, d, 5, rhs_state);
        goes_on(fs, bytes, p, 25, rhs_state, 1, test);
        goes_on(fs, bytes, p, 26, test, (1+extra) as nat, marked_state);
        goes_on(fs, bytes, p, (27+extra) as nat, marked_state, 1, done);
        (done, (28+extra) as nat)
    };
    let finish = stepped(fs, bytes, before_else);
    let q = close(fs, bytes, finish);
    goes_on(fs, bytes, p, before, before_else, 1, finish);
    goes_on(fs, bytes, p, before+1, finish, 1, q);
    assert(q.l =~= p.l.update(0, q.l[0]));
    (q, before+2)
}

/// The alternate early arm preserves the selected mask or calls div_used.
#[verifier::spinoff_prover]
proof fn slots_probe_early_alt(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), used_code(fs, used), used < p.id,
        neg_code(fs, neg), neg < p.id, p.pc == 303, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        let keep = p.l[0] & 20224u64 == 20224u64;
        let b = p.l[2];
        let r = 1u64.wrapping_sub(b);
        let s = if keep { p.l[0] } else { used_bits(p.l[0], 1, b, r, 8) };
        &&& steps == if keep { 13nat } else { 22+used_steps(1,b,r) }
        &&& p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q == (Plain { pc: 322, l: p.l.update(0, s),
            paid: p.paid + if keep {19int} else {30+proof_used_ticks(1,b,r)}, ..p })
        &&& q.paid - p.paid <= 220
    }),
{
    reveal(slots_ones_code);
    reveal(slots_early_code);
    reveal(early_op);
    let e = Words::Empty;
    let selected = p.l[0] & 20224u64;
    let keep = selected == 20224u64;
    let a = binary_by(fs, bytes, p, 0, 20224, 7);
    let lit = literal(fs, bytes, a, 20224);
    let eq = combine(fs, bytes, lit, 10, selected, 20224, e);
    neg_goes(fs, bytes, neg, eq, e, bit(keep));
    let test = gave(eq, bit(!keep), e, eq.paid+7);
    let ready = branch(fs, bytes, test, 320, bit(!keep), e);
    goes_on(fs, bytes, p, 3, a, 1, lit);
    goes_on(fs, bytes, p, 4, lit, 1, eq);
    goes_on(fs, bytes, p, 5, eq, 5, test);
    goes_on(fs, bytes, p, 10, test, 1, ready);
    goes_walks(fs, bytes, p, 11, ready);
    walks_run(fs, bytes, p, 11, ready);
    let (last, before) = if keep { (ready, 11nat) } else {
        let called = slots_probe_run_used(fs, bytes, ready, neg, used);
        let b = p.l[2];
        let n = 8+used_steps(1,b,1u64.wrapping_sub(b));
        p.chain(fs, bytes, 11, ready, n);
        safe_chain(fs, bytes, p, 11, ready, n);
        let closed = close(fs, bytes, called);
        goes_walks(fs, bytes, called, 1, closed);
        walks_run(fs, bytes, called, 1, closed);
        p.chain(fs, bytes, 11+n, called, 1);
        safe_chain(fs, bytes, p, 11+n, called, 1);
        (closed, 12+n)
    };
    let a = close(fs, bytes, last);
    let q = close(fs, bytes, a);
    goes_on(fs, bytes, last, 1, a, 1, q);
    goes_walks(fs, bytes, last, 2, q);
    walks_run(fs, bytes, last, 2, q);
    p.chain(fs, bytes, before, last, 2);
    safe_chain(fs, bytes, p, before, last, 2);
    assert(q.l =~= p.l.update(0, q.l[0]));
    (q, before+2)
}

/// Combine the original early-position preprocessing before the mask test.
#[verifier::spinoff_prover]
proof fn slots_probe_early_frame(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, used: usize)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), neg_code(fs, neg), neg < p.id,
        used_code(fs, used), used < p.id, p.pc == 216, p.l.len() == 19, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (q, steps) = out;
        &&& 0 < steps && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q == (Plain { pc: 322, l: p.l.update(0, q.l[0]), paid: q.paid, ..p })
        &&& q.paid - p.paid <= 316
    }),
{
    reveal(slots_ones_code);
    let (first, n) = slots_probe_early_seed(fs, bytes, p, neg, used);
    let (second, m) = slots_probe_early_prefix(fs, bytes, first, neg, used);
    let start = slots_probe_early_route(fs, bytes, second, neg, used);
    goes_on(fs, bytes, p, n, first, m, second);
    goes_on(fs, bytes, p, n+m, second, 18, start);
    let before = n+m+18;
    if start.pc == 303 {
        let (q, len) = slots_probe_early_alt(fs, bytes, start, neg, used);
        goes_walks(fs, bytes, p, before, start);
        walks_run(fs, bytes, p, before, start);
        p.chain(fs, bytes, before, start, len);
        safe_chain(fs, bytes, p, before, start, len);
        assert(q.l =~= p.l.update(0, q.l[0]));
        return (q, before+len);
    }
    let (fixed, k) = slots_probe_early_fixed_flags(fs, bytes, start, neg, used);
    let (q, after) = slots_probe_early_low_flags(fs, bytes, fixed, neg, used);
    goes_on(fs, bytes, p, before, start, k, fixed);
    goes_on(fs, bytes, p, before+k, fixed, after, q);
    let len = before+k+after;
    goes_walks(fs, bytes, p, len, q);
    walks_run(fs, bytes, p, len, q);
    assert(q.l =~= p.l.update(0, q.l[0]));
    (q, len)
}

/// General nonzero divisors complete the actual body from PC103.
#[verifier::spinoff_prover]
proof fn slots_probe_body_returns(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, used: usize, p: Plain)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, p.id, neg, used), tail_shape(fs, tail_id(fs, p.id), neg),
        ones_code(fs, accum_id(fs, p.id)), neg_code(fs, neg), neg < p.id,
        used_code(fs, used), used < p.id,
        p.pc == 103, p.l.len() == 19, p.x == Words::Empty, p.rest is Above,
        0 <= p.depth && p.depth + p.id < 128,
        p.l[2] != 0 && p.l[2] != first_one(p.l[2]),
        p.l[13] < 9223372036854775808u64 && p.l[16] == 0,
    ensures ({
        let (q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& q.paid - p.paid <= 5593
        &&& p.l[3] > 1 ==> q.paid - p.paid <= 4437
    }),
{
    reveal(slots_ones_code);
    reveal(slots_early_code);
    reveal(slots_late_code);
    let b = p.l[2];
    let first = slots_general_entry(fs, bytes, neg, p);
    let count = if b >> 63 != 0 { 17nat } else { 19nat };
    goes_walks(fs, bytes, p, count, first);
    walks_run(fs, bytes, p, count, first);
    if p.l[3] > 1 {
        let (q, steps) = slots_probe_late_return(fs, bytes, first, neg, used);
        p.chain(fs, bytes, count, first, steps);
        safe_chain(fs, bytes, p, count, first, steps);
        return (q, count+steps);
    }
    let entry = slots_late_gate(fs, bytes, neg, first);
    goes_on(fs, bytes, p, count, first, 4, entry);
    goes_walks(fs, bytes, p, count+4, entry);
    walks_run(fs, bytes, p, count+4, entry);
    let (ready, scanned) = slots_probe_early_frame(fs, bytes, entry, neg, used);
    p.chain(fs, bytes, count+4, entry, scanned);
    safe_chain(fs, bytes, p, count+4, entry, scanned);
    let prep = count+4+scanned;
    let last = slots_mask_gate(fs, bytes, neg, ready);
    if last.pc == 329 {
        let q = returned(fs, bytes, last, ready.l[0]);
        goes_on(fs, bytes, ready, 7, last, 1, q);
        goes_walks(fs, bytes, ready, 8, q);
        walks_run(fs, bytes, ready, 8, q);
        p.chain(fs, bytes, prep, ready, 8);
        safe_chain(fs, bytes, p, prep, ready, 8);
        return (q, prep+8);
    }
    goes_walks(fs, bytes, ready, 6, last);
    walks_run(fs, bytes, ready, 6, last);
    p.chain(fs, bytes, prep, ready, 6);
    safe_chain(fs, bytes, p, prep, ready, 6);
    let (q, steps) = slots_probe_from_331(fs, bytes, last, neg, used);
    p.chain(fs, bytes, prep+6, last, steps);
    safe_chain(fs, bytes, p, prep+6, last, steps);
    (q, prep+6+steps)
}

/// The actual general-divisor call returns to its original saved parent.
#[verifier::spinoff_prover]
pub(super) proof fn slots_probe_general_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize,
    neg: usize, used: usize, p: Plain, x: Words, sel: u64, a: u64, b: u64, position: u64)
    -> (out: (Plain, nat))
    requires slots_ones_code(fs, id, neg, used), tail_shape(fs, tail_id(fs, id), neg),
        ones_code(fs, accum_id(fs, id)), neg_code(fs, neg), neg < id, used_code(fs, used), used < id,
        calls(fs, p, id), p.x == slots_args(sel, a, b, position, x),
        b != 0 && b != 3 && b != first_one(b),
    ensures ({
        let (q, steps) = out;
        &&& steps > 9 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q.x is Put && q == gave(p, q.x->Put_0, x, q.paid)
        &&& p.turn(fs, bytes) is Go
        &&& q.paid - p.turn(fs, bytes)->Go_0.paid <= 5607
        &&& q.paid - p.paid <= 5611
        &&& position > 1 ==> q.paid - p.turn(fs, bytes)->Go_0.paid <= 4451
            && q.paid - p.paid <= 4455
        &&& super::fence::stays(fs, bytes, p.turn(fs, bytes)->Go_0, (steps - 2) as nat, p.depth + 1, id, -1)
        &&& exists |cut: Plain|
            #[trigger] p.run(fs, bytes, (steps - 1) as nat) == Turn::Go(cut)
            && cut.id == id && cut.depth == p.depth + 1 && super::fence::leaving(at(fs, cut, 0))
            && cut.turn(fs, bytes) == Turn::Go(q)
    }),
{
    reveal(slots_ones_code);
    reveal(slots_early_code);
    reveal(slots_late_code);
    reveal(slots_single_code);
    let start = slots_enter(fs, bytes, id, neg, p, x, sel, a, b, position);
    let entry = p.turn(fs, bytes)->Go_0;
    let half = a >> 1;
    assert(half < 9223372036854775808u64) by (bit_vector) requires half == a >> 1;
    let shadow = Plain { rest: super::fence::stopping_parent(start.rest, 0, id, 984), ..start };
    let (end, n) = slots_probe_body_returns(fs, bytes, neg, used, shadow);
    let (cut, q) = super::fence::first_return_from_shadow(fs, bytes, start, 984, n, end);
    assert(start.safe(fs, bytes, n));
    goes_walks(fs, bytes, p, 9, start);
    walks_run(fs, bytes, p, 9, start);
    p.chain(fs, bytes, 9, start, (n - 1) as nat);
    p.chain(fs, bytes, 9, start, n);
    safe_chain(fs, bytes, p, 9, start, n);
    let initial = Plain { rest: super::fence::stopping_parent(entry.rest, 0, id, 984), ..entry };
    let later = slots_intro(fs, bytes, neg, initial);
    goes_walks(fs, bytes, initial, 8, later);
    walks_run(fs, bytes, initial, 8, later);
    super::fence::prefix_stays_with_stopping_parent(fs, bytes, entry, id, entry.depth, 984, 8, later);
    super::fence::join_stays(fs, bytes, entry, start, 8, (n - 1) as nat, entry.depth, id);
    assert(exists |last: Plain|
        #[trigger] p.run(fs, bytes, (9 + n - 1) as nat) == Turn::Go(last)
        && last.id == id && last.depth == p.depth + 1 && super::fence::leaving(at(fs, last, 0))
        && last.turn(fs, bytes) == Turn::Go(q)) by {
        assert(p.run(fs, bytes, (9 + n - 1) as nat) == Turn::Go(cut));
    }
    (q, 9+n)
}

/// OR updates preserve the easy columns that the late-position gate seeded.
proof fn slots_keep_easy(sel: u64, proposed: u64)
    requires sel & 20224 == 20224,
    ensures (sel | proposed) & 20224 == 20224,
{
    assert((sel | proposed) & 20224 == 20224) by (bit_vector)
        requires sel & 20224 == 20224;
}
}
