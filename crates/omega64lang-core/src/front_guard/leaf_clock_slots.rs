//! Exact calls of the early clock_slots branches.
use super::*;
use alloc::boxed::Box;
use super::helper_progress::{bit, calls, gave, leaves};
use super::leaf_clock::{kept_by, returned, Scan};
use super::leaf_clock_100::stepped;
use super::leaf_scalars::{at, binary_by, binary_of, branch, close, combine, both_bits, enter, goes, goes_on, inner,
    load, mark, moved, neg_goes, one, when};
use super::leaf_walks::{goes_walks, repeat, stores, walks_back, walks_goes, walks_run};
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
}
