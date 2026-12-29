//! Exact calls of the early clock_slots branches.
use super::*;
use alloc::boxed::Box;
use super::helper_progress::{bit, calls, gave, leaves};
use super::leaf_clock::{divide, kept, kept_by, packed, returned, Scan};
use super::leaf_clock_100::{head_below, stepped};
use super::leaf_clock_mixed::{mix_args, mix_body, mix_call, mix_enters, mix_slots};
use super::leaf_clock_mixed_code::mix_audited;
use super::leaf_scalars::{at, binary_by, binary_of, branch, close, combine, both_bits, enter, goes, goes_on, inner,
    load, mark, missing, moved, neg_goes, one, store, when};
use super::leaf_walks::{goes_walks, literal, repeat, stores, walks_back, walks_goes, walks_run};
use super::plain::*;

verus! {
pub(super) open spec fn slots_args(sel: u64, a: u64, b: u64, position: u64, x: Words) -> Words {
    Words::Put(position, Box::new(Words::Put(b, Box::new(Words::Put(a,
        Box::new(Words::Put(sel, Box::new(x))))))))
}

spec fn slots_locals(sel: u64, a: u64, b: u64, position: u64) -> Seq<u64> {
    seq![sel, a, b, position, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}

#[verifier::spinoff_prover]
proof fn slots_enter(fs: Seq<Function>, bytes: Seq<u8>, id: usize, neg: usize, p: Plain,
    x: Words, sel: u64, a: u64, b: u64, position: u64) -> (q: Plain)
    requires slots_three_code(fs, id, neg), calls(fs, p, id),
        p.x == slots_args(sel, a, b, position, x),
    ensures ({
        let l = slots_locals(sel, a, b, position).update(13, a >> 1);
        &&& goes(fs, bytes, p, 9, q)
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
    let prefix = kept_by(fs, bytes, entry, 1, 1, 6, 13);
    let test = binary_by(fs, bytes, prefix, 2, 3, 10);
    let q = branch(fs, bytes, test, 103, bit(b == 3), Words::Empty);
    goes_on(fs, bytes, p, 1, entry, 4, prefix);
    goes_on(fs, bytes, p, 5, prefix, 3, test);
    goes_on(fs, bytes, p, 8, test, 1, q);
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
proof fn slots_probe_accum_gate(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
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
proof fn slots_probe_mix_entry(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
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
        &&& cut.id == p.id && cut.pc == 931 && at(fs, cut, 0) == Kind::Return
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q == leaves(p, s.value, p.paid+s.ticks)
    }),
{
    reveal(slots_ones_code);
    reveal(mixed_code);
    mix_audited(fs, p.id, neg);
    let (sel, a, b, prefix, stop, twice, top) = (p.l[0], p.l[1], p.l[2], p.l[13], p.l[17], p.l[5], p.l[14]);
    let l = mix_slots(sel, a, b, prefix, stop, twice, top);
    let s = mix_body(l);
    let e = Words::Empty;
    let call = slots_probe_mix_entry(fs, bytes, p, neg);
    mix_call(fs, bytes, p.id, neg, call, e, sel, a, b, prefix, stop, twice, top);
    goes_walks(fs, bytes, p, 11, call);
    walks_run(fs, bytes, p, 11, call);
    let cut = gave(call, s.value, e, call.paid+7+s.ticks);
    p.chain(fs, bytes, 11, call, 1+s.steps);
    let q = returned(fs, bytes, cut, s.value);
    assert(cut.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    assert(cut.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    p.chain(fs, bytes, 12+s.steps, cut, 1);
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

/// OR updates preserve the easy columns that the late-position gate seeded.
proof fn slots_keep_easy(sel: u64, proposed: u64)
    requires sel & 20224 == 20224,
    ensures (sel | proposed) & 20224 == 20224,
{
    assert((sel | proposed) & 20224 == 20224) by (bit_vector)
        requires sel & 20224 == 20224;
}
}
