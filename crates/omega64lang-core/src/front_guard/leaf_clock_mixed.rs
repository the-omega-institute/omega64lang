//! clock_mixed returns exactly when its loop can end and its remainder
//! has a divisor. Two theorems show what happens in the other two cases.
//! No theorem asks for a finished run, and none asks for the loop to end.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{bit, calls, gave, leaves};
use super::leaf_clock::{divide, divide_zero, kept, kept_by, returned, Scan};
use super::leaf_clock_100::{head_below, stepped};
use super::leaf_clock_mixed_code::*;
use super::leaf_scalars::{at, binary_by, binary_of, branch, combine, enter, found, goes, goes_on, halves, inner,
    last, load, mark, met, missing, moved, neg_goes, one, right, store, tail_call, tail_steps, tail_ticks, unmet,
    when, with};
use super::leaf_walks::{goes_walks, literal, repeat, stores, walks, walks_back, walks_goes, walks_on, walks_run,
    yields_walks};

verus! {
/// From p the function of the frame returns as s says. A segment may
/// contain a proved call, so this is the form that allows any instruction.
spec fn ends_with(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Scan) -> bool {
    walks(fs, bytes, p, s.steps, leaves(p, s.value, p.paid + s.ticks))
}

proof fn ends_after(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, t: int, q: Plain, s: Scan)
    requires p.rest is Above, goes(fs, bytes, p, n, q), ends_with(fs, bytes, q, s), q.paid == p.paid + t,
        q.rest == p.rest, q.depth == p.depth, q.h == p.h, q.used == p.used,
    ensures ends_with(fs, bytes, p, s.after(n, t)),
{
    let z = s.after(n, t);
    assert(leaves(q, s.value, q.paid + s.ticks) == leaves(p, z.value, p.paid + z.ticks));
    goes_walks(fs, bytes, p, n, q);
    walks_on(fs, bytes, p, n, q, s.steps, leaves(p, z.value, p.paid + z.ticks));
}

/// v w u m o >v
proof fn folded(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, k: usize, m: usize, o: usize)
    -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), k < p.l.len(), m == 8 || m == 9, o == 7 || o == 8,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Local(Local::Get(k)), at(fs, p, 3) == Kind::Op(m), at(fs, p, 4) == Kind::Op(o),
        at(fs, p, 5) == Kind::Local(Local::Set(i)),
    ensures goes(fs, bytes, p, 6, q), q == moved(p, 6, p.x, p.l.update(i as int, numeric(o, p.l[i as int],
        numeric(m, p.l[j as int], p.l[k as int]).unwrap()).unwrap()), 12),
{
    let w = numeric(m, p.l[j as int], p.l[k as int]).unwrap();
    let v = numeric(o, p.l[i as int], w).unwrap();
    let a = load(fs, bytes, p, i);
    let b = binary_of(fs, bytes, a, j, k, m);
    let c = combine(fs, bytes, b, o, p.l[i as int], w, p.x);
    let q = store(fs, bytes, c, i, v, p.x);
    goes_on(fs, bytes, p, 1, a, 3, b);
    goes_on(fs, bytes, p, 4, b, 1, c);
    goes_on(fs, bytes, p, 5, c, 1, q);
    q
}

// The loop.

/// The locals after one round. The slots are sel, a, b, prefix, stop,
/// twice, top, n, d, retained, zero, fall and both.
spec fn mix_round(l: Seq<u64>) -> Seq<u64> {
    let n = l[3] % l[5];
    let d = n.wrapping_sub(l[2]);
    let r = n & d;
    l.update(7, n).update(8, d).update(10, l[10] & (n | d)).update(9, r).update(11, l[11] | (n ^ r))
        .update(12, l[12] | r).update(3, l[3] >> 1)
}

/// A round after its test, PC 37 to the head.
proof fn round_goes(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, tail: usize, r: Plain) -> (q: Plain)
    requires mix_code(fs, r.id, neg, tail), r.pc == 37, r.x == Words::Empty, r.l.len() == 13, r.l[5] != 0,
    ensures goes(fs, bytes, r, 33, q), q == (Plain { pc: 30, l: mix_round(r.l), paid: r.paid + 59, ..r }),
{
    mix_listed(fs, r.id, neg, tail);
    let e = Words::Empty;
    let n = r.l[3] % r.l[5];
    let a1 = load(fs, bytes, r, 3);
    let a2 = load(fs, bytes, a1, 5);
    let a3 = divide(fs, bytes, a2, 4, r.l[3], r.l[5], e);
    let a4 = store(fs, bytes, a3, 7, n, e);
    let a5 = kept(fs, bytes, a4, 7, 2, 1, 8);
    let a6 = folded(fs, bytes, a5, 10, 7, 8, 8, 7);
    let a7 = kept(fs, bytes, a6, 7, 8, 7, 9);
    let a8 = folded(fs, bytes, a7, 11, 7, 9, 9, 8);
    let a9 = kept(fs, bytes, a8, 12, 9, 8, 12);
    let b1 = kept_by(fs, bytes, a9, 3, 1, 6, 3);
    let q = repeat(fs, bytes, b1, 30);
    goes_on(fs, bytes, r, 1, a1, 1, a2);
    goes_on(fs, bytes, r, 2, a2, 1, a3);
    goes_on(fs, bytes, r, 3, a3, 1, a4);
    goes_on(fs, bytes, r, 4, a4, 4, a5);
    goes_on(fs, bytes, r, 8, a5, 6, a6);
    goes_on(fs, bytes, r, 14, a6, 4, a7);
    goes_on(fs, bytes, r, 18, a7, 6, a8);
    goes_on(fs, bytes, r, 24, a8, 4, a9);
    goes_on(fs, bytes, r, 28, a9, 4, b1);
    goes_on(fs, bytes, r, 32, b1, 1, q);
    assert(q.l =~= mix_round(r.l));
    q
}

/// The loop from its head, with at most k rounds.
spec fn mix_scan(l: Seq<u64>, k: nat) -> Scan
    decreases k,
{
    if k == 0 || l[3] < l[4] { mix_end(l).after(6, 8) } else { mix_scan(mix_round(l), (k - 1) as nat).after(38, 67) }
}

/// A trial word has 64 bits and stop is not zero, so 64 shifts end the loop.
proof fn mix_loop(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, tail: usize, r: Plain, k: nat)
    requires mix_code(fs, r.id, neg, tail), r.pc == 30, r.x == Words::Empty, r.l.len() == 13, r.rest is Above,
        0 <= r.depth, r.depth + r.id < 128,
        k <= 64, r.l[5] != 0 || r.l[3] < r.l[4], right(r.l[3], k as u64) < r.l[4],
    ensures ends_with(fs, bytes, r, mix_scan(r.l, k)),
    decreases k,
{
    mix_listed(fs, r.id, neg, tail);
    let l = r.l;
    let a = head_below(fs, bytes, r, 3, 4, 70);
    if l[3] < l[4] {
        mix_close(fs, bytes, neg, tail, a);
        ends_after(fs, bytes, r, 6, 8, a, mix_end(l));
        return;
    }
    let p = l[3];
    assert(k > 0) by { assert(p >> 0 == p) by (bit_vector); }
    let q = round_goes(fs, bytes, neg, tail, a);
    goes_on(fs, bytes, r, 5, a, 33, q);
    let j = (k - 1) as nat;
    let (i, s) = (j as u64, k as u64);
    assert((p >> 1) >> i == if s < 64 { p >> s } else { 0 }) by (bit_vector) requires s == i + 1, s <= 64;
    mix_loop(fs, bytes, neg, tail, q, j);
    ends_after(fs, bytes, r, 38, 67, q, mix_scan(mix_round(l), j));
}

// After the loop.

/// The two marks for one word of the trials.
spec fn pair_marks(sel: u64, v: u64, b: u64, hi: u64, lo: u64) -> u64 {
    with(with(sel, unmet(v, b), hi), met(v, b), lo)
}

/// v b or b xor if sel hi or >sel end  v b meet if sel lo or >sel end
proof fn pair_goes(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, i: usize, hi: u64, lo: u64) -> (q: Plain)
    requires r.pc < 800, r.x == Words::Empty, r.l.len() == 13, 0 < i < 13,
        at(fs, r, 0) == Kind::Local(Local::Get(i)), at(fs, r, 1) == Kind::Local(Local::Get(2)),
        at(fs, r, 2) == Kind::Op(8), at(fs, r, 3) == Kind::Local(Local::Get(2)), at(fs, r, 4) == Kind::Op(9),
        at(fs, r, 5) == Kind::If((r.pc + 11) as usize), at(fs, r, 6) == Kind::Local(Local::Get(0)),
        at(fs, r, 7) == Kind::Local(Local::Push(hi)), at(fs, r, 8) == Kind::Op(8),
        at(fs, r, 9) == Kind::Local(Local::Set(0)), at(fs, r, 10) == Kind::End(None),
        at(fs, r, 11) == Kind::Local(Local::Get(i)), at(fs, r, 12) == Kind::Local(Local::Get(2)),
        at(fs, r, 13) == Kind::Op(7), at(fs, r, 14) == Kind::If((r.pc + 20) as usize),
        at(fs, r, 15) == Kind::Local(Local::Get(0)), at(fs, r, 16) == Kind::Local(Local::Push(lo)),
        at(fs, r, 17) == Kind::Op(8), at(fs, r, 18) == Kind::Local(Local::Set(0)), at(fs, r, 19) == Kind::End(None),
    ensures goes(fs, bytes, r, (10 + 5 * found(r.l[i as int], r.l[2])) as nat, q),
        q == moved(r, 20, Words::Empty, r.l.update(0, pair_marks(r.l[0], r.l[i as int], r.l[2], hi, lo)),
            19 + 7 * found(r.l[i as int], r.l[2])),
{
    let e = Words::Empty;
    let (v, b) = (r.l[i as int], r.l[2]);
    let a = missing(fs, bytes, r, i, 2);
    let c = mark(fs, bytes, a, 0, hi, (v | b) ^ b, e);
    let d = binary_of(fs, bytes, c, i, 2, 7);
    let q = mark(fs, bytes, d, 0, lo, v & b, e);
    let n = (1 + when(unmet(v, b), 5)) as nat;
    goes_on(fs, bytes, r, 5, a, n, c);
    goes_on(fs, bytes, r, 5 + n, c, 3, d);
    goes_on(fs, bytes, r, 8 + n, d, (1 + when(met(v, b), 5)) as nat, q);
    assert(q.l =~= r.l.update(0, pair_marks(r.l[0], v, b, hi, lo)));
    q
}

spec fn six_marks(l: Seq<u64>) -> u64 {
    pair_marks(pair_marks(pair_marks(l[0], l[10] ^ u64::MAX, l[2], 256, 2048), l[11], l[2], 8192, 16384),
        l[12], l[2], 4096, 32768)
}

spec fn six_hits(l: Seq<u64>) -> int { found(l[10] ^ u64::MAX, l[2]) + found(l[11], l[2]) + found(l[12], l[2]) }

/// The rest of the body after the loop, PC 70 on.
spec fn mix_end(l: Seq<u64>) -> Scan {
    let (s, h) = (six_marks(l), six_hits(l));
    if l[6] != 0 {
        Scan { steps: (41 + 5 * h + tail_steps(l[1], l[6], l[3])) as nat, ticks: 70 + 7 * h
            + tail_ticks(l[1], l[6], l[3]), value: tail_word(s, l[1], l[6], l[3]) }
    } else { Scan { steps: (38 + 5 * h) as nat, ticks: 67 + 7 * h, value: s } }
}

/// The six marks, PC 70 to 134.
proof fn six_goes(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, tail: usize, r: Plain) -> (q: Plain)
    requires mix_code(fs, r.id, neg, tail), r.pc == 70, r.x == Words::Empty, r.l.len() == 13,
    ensures goes(fs, bytes, r, (34 + 5 * six_hits(r.l)) as nat, q),
        q == moved(r, 64, Words::Empty, r.l.update(10, r.l[10] ^ u64::MAX).update(0, six_marks(r.l)),
            64 + 7 * six_hits(r.l)),
{
    mix_listed(fs, r.id, neg, tail);
    let (z, b) = (r.l[10] ^ u64::MAX, r.l[2]);
    let a = kept_by(fs, bytes, r, 10, u64::MAX, 9, 10);
    let c = pair_goes(fs, bytes, a, 10, 256, 2048);
    let d = pair_goes(fs, bytes, c, 11, 8192, 16384);
    let q = pair_goes(fs, bytes, d, 12, 4096, 32768);
    let n1 = (10 + 5 * found(z, b)) as nat;
    let n2 = (10 + 5 * found(r.l[11], b)) as nat;
    let n3 = (10 + 5 * found(r.l[12], b)) as nat;
    goes_on(fs, bytes, r, 4, a, n1, c);
    goes_on(fs, bytes, r, 4 + n1, c, n2, d);
    goes_on(fs, bytes, r, 4 + n1 + n2, d, n3, q);
    assert(q.l =~= r.l.update(10, z).update(0, six_marks(r.l)));
    q
}

proof fn mix_close(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, tail: usize, r: Plain)
    requires mix_code(fs, r.id, neg, tail), r.pc == 70, r.x == Words::Empty, r.l.len() == 13, r.rest is Above,
        0 <= r.depth, r.depth + r.id < 128,
    ensures ends_with(fs, bytes, r, mix_end(r.l)),
{
    mix_listed(fs, r.id, neg, tail);
    let e = Words::Empty;
    let l = r.l;
    let (s, h) = (six_marks(l), six_hits(l));
    let a = six_goes(fs, bytes, neg, tail, r);
    let n = (34 + 5 * h) as nat;
    let b = load(fs, bytes, a, 6);
    let c = branch(fs, bytes, b, 143, l[6], e);
    goes_on(fs, bytes, r, n, a, 1, b);
    goes_on(fs, bytes, r, n + 1, b, 1, c);
    if l[6] == 0 {
        let q = last(fs, bytes, c, 0);
        goes_walks(fs, bytes, c, 2, q);
        ends_after(fs, bytes, r, n + 2, 66 + 7 * h, c, Scan { steps: 2, ticks: 1, value: s });
        return;
    }
    let c1 = load(fs, bytes, c, 0);
    let c2 = load(fs, bytes, c1, 1);
    let c3 = load(fs, bytes, c2, 6);
    let c4 = load(fs, bytes, c3, 3);
    goes_on(fs, bytes, r, n + 2, c, 1, c1);
    goes_on(fs, bytes, r, n + 3, c1, 1, c2);
    goes_on(fs, bytes, r, n + 4, c2, 1, c3);
    goes_on(fs, bytes, r, n + 5, c3, 1, c4);
    let (v, m, t) = (tail_word(s, l[1], l[6], l[3]), tail_steps(l[1], l[6], l[3]), tail_ticks(l[1], l[6], l[3]));
    tail_call(fs, bytes, tail, neg, c4, e, s, l[1], l[6], l[3]);
    yields_walks(fs, bytes, c4, e, v, m, t);
    let d = gave(c4, v, e, c4.paid + t);
    let q = returned(fs, bytes, d, v);
    walks_goes(fs, bytes, c4, m, d, 1, q);
    assert(ends_with(fs, bytes, c4, Scan { steps: m + 1, ticks: t, value: v }));
    ends_after(fs, bytes, r, n + 6, 70 + 7 * h, c4, Scan { steps: m + 1, ticks: t, value: v });
}

// Before the loop.

/// Bit 63 and bit 0 of the divisor are set and bit 1 is not.
spec fn edge_word(b: u64) -> u64 { ((b >> 63) & (b & 1)) & bit(b & 2 == 0) }

spec fn not_run(p: u64) -> bool { (p | (p >> 1)) != 9223372036854775807 }

/// The mark for slot 001, the word zero, and the cost: PC 0 to 30.
spec fn front_slots(l: Seq<u64>) -> Seq<u64> {
    l.update(0, with(l[0], edge_word(l[2]) != 0 && not_run(l[3]), 512)).update(10, u64::MAX)
}

spec fn front_steps(l: Seq<u64>) -> nat {
    if edge_word(l[2]) == 0 { 19 } else if not_run(l[3]) { 38 } else { 33 }
}

spec fn front_ticks(l: Seq<u64>) -> int {
    if edge_word(l[2]) == 0 { 36 } else if not_run(l[3]) { 67 } else { 60 }
}

proof fn front_goes(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, tail: usize, r: Plain) -> (q: Plain)
    requires mix_code(fs, r.id, neg, tail), r.pc == 0, r.x == Words::Empty, r.l.len() == 13,
        0 <= r.depth, r.depth + r.id < 128,
    ensures goes(fs, bytes, r, front_steps(r.l), q),
        q == moved(r, 30, Words::Empty, front_slots(r.l), front_ticks(r.l)),
{
    mix_listed(fs, r.id, neg, tail);
    let e = Words::Empty;
    let (b, p) = (r.l[2], r.l[3]);
    let u = (b >> 63) & (b & 1);
    let a1 = binary_by(fs, bytes, r, 2, 63, 6);
    let a2 = binary_by(fs, bytes, a1, 2, 1, 7);
    let a3 = combine(fs, bytes, a2, 7, b >> 63, b & 1, e);
    let a4 = binary_by(fs, bytes, a3, 2, 2, 7);
    neg_goes(fs, bytes, neg, a4, one(u), b & 2);
    let a5 = gave(a4, bit(b & 2 == 0), one(u), a4.paid + 7);
    let a6 = combine(fs, bytes, a5, 7, u, bit(b & 2 == 0), e);
    let a7 = branch(fs, bytes, a6, 28, edge_word(b), e);
    goes_on(fs, bytes, r, 3, a1, 3, a2);
    goes_on(fs, bytes, r, 6, a2, 1, a3);
    goes_on(fs, bytes, r, 7, a3, 3, a4);
    goes_on(fs, bytes, r, 10, a4, 5, a5);
    goes_on(fs, bytes, r, 15, a5, 1, a6);
    goes_on(fs, bytes, r, 16, a6, 1, a7);
    let c = if edge_word(b) != 0 {
        let z = bit(!not_run(p));
        let b1 = halves(fs, bytes, a7, 3, 9223372036854775807);
        neg_goes(fs, bytes, neg, b1, e, z);
        let w = bit(not_run(p));
        let b2 = gave(b1, w, e, b1.paid + 7);
        let b3 = mark(fs, bytes, b2, 0, 512, w, e);
        let b4 = stepped(fs, bytes, b3);
        let n = (1 + when(w != 0, 5)) as nat;
        goes_on(fs, bytes, r, 17, a7, 7, b1);
        goes_on(fs, bytes, r, 24, b1, 5, b2);
        goes_on(fs, bytes, r, 29, b2, n, b3);
        goes_on(fs, bytes, r, 29 + n, b3, 1, b4);
        b4
    } else { a7 };
    let m = (front_steps(r.l) - 2) as nat;
    let c1 = literal(fs, bytes, c, u64::MAX);
    let c2 = store(fs, bytes, c1, 10, u64::MAX, e);
    goes_on(fs, bytes, r, m, c, 1, c1);
    goes_on(fs, bytes, r, m + 1, c1, 1, c2);
    assert(c2.l =~= front_slots(r.l));
    c2
}

// The call.

/// The locals at the start of the body.
pub(super) open spec fn mix_slots(sel: u64, a: u64, b: u64, prefix: u64, stop: u64, twice: u64, top: u64) -> Seq<u64> {
    seq![sel, a, b, prefix, stop, twice, top, 0, 0, 0, 0, 0, 0]
}

/// The body of clock_mixed for arguments that enter it.
pub(super) closed spec fn mix_body(l: Seq<u64>) -> Scan {
    mix_scan(front_slots(l), 64).after(front_steps(l), front_ticks(l))
}

/// The loop ends, and its remainder is not reached with a zero divisor.
pub(super) open spec fn mix_enters(prefix: u64, stop: u64, twice: u64) -> bool {
    stop != 0 && (twice != 0 || prefix < stop)
}

/// The seven arguments on the stack of the caller.
pub(super) open spec fn mix_args(l: Seq<u64>, x: Words) -> Words {
    Words::Put(l[6], Box::new(Words::Put(l[5], Box::new(Words::Put(l[4], Box::new(Words::Put(l[3], Box::new(
        Words::Put(l[2], Box::new(Words::Put(l[1], Box::new(Words::Put(l[0], Box::new(x))))))))))))))
}

proof fn mix_begin(fs: Seq<Function>, bytes: Seq<u8>, slots: usize, neg: usize, p: Plain, x: Words, l: Seq<u64>)
    -> (q: Plain)
    requires slots_code(fs, slots, neg), calls(fs, p, mix_id(fs, slots)), p.x == mix_args(l, x), l.len() == 13,
        forall |i: int| 7 <= i < 13 ==> l[i] == 0,
    ensures goes(fs, bytes, p, 1 + front_steps(l), q),
        q == inner(p, mix_id(fs, slots), x, 30, Words::Empty, front_slots(l), 7 + front_ticks(l)),
{
    mix_facts(fs, slots, neg);
    let id = mix_id(fs, slots);
    let a = l.take(7);
    assert(top(p.x, 7) == Some((a, x))) by {
        reveal_with_fuel(top, 8);
        assert(top(p.x, 7)->Some_0.0 =~= a);
    }
    let r = enter(fs, bytes, p, x, id, a, l);
    let q = front_goes(fs, bytes, neg, end_id(fs, slots), r);
    goes_on(fs, bytes, p, 1, r, front_steps(l), q);
    q
}

/// clock_mixed returns for all arguments with stop != 0, and with
/// twice != 0 if the loop has a round at all.
pub(super) proof fn mix_call(fs: Seq<Function>, bytes: Seq<u8>, slots: usize, neg: usize, p: Plain, x: Words,
    sel: u64, a: u64, b: u64, prefix: u64, stop: u64, twice: u64, top: u64)
    requires slots_code(fs, slots, neg), calls(fs, p, mix_id(fs, slots)), mix_enters(prefix, stop, twice),
        p.x == mix_args(mix_slots(sel, a, b, prefix, stop, twice, top), x),
    ensures ({
        let s = mix_body(mix_slots(sel, a, b, prefix, stop, twice, top));
        stores(fs, bytes, p, x, s.value, 1 + s.steps, 7 + s.ticks, p.h, 0)
    }),
{
    mix_facts(fs, slots, neg);
    let l = mix_slots(sel, a, b, prefix, stop, twice, top);
    let s = mix_body(l);
    let q = mix_begin(fs, bytes, slots, neg, p, x, l);
    let z = mix_scan(front_slots(l), 64);
    mix_loop(fs, bytes, neg, end_id(fs, slots), q, 64);
    let n = 1 + front_steps(l);
    goes_walks(fs, bytes, p, n, q);
    let out = gave(p, s.value, x, p.paid + 7 + s.ticks);
    assert(leaves(q, z.value, q.paid + z.ticks) == out);
    walks_on(fs, bytes, p, n, q, z.steps, out);
    walks_back(fs, bytes, p, x, s.value, 1 + s.steps, 7 + s.ticks, p.h, 0);
}

// The entry conditions cannot be dropped.

/// With twice == 0 and a round to do, clock_mixed gets stuck at its remainder.
pub(super) proof fn mix_stuck(fs: Seq<Function>, bytes: Seq<u8>, slots: usize, neg: usize, p: Plain, x: Words,
    sel: u64, a: u64, b: u64, prefix: u64, stop: u64, top: u64)
    requires slots_code(fs, slots, neg), calls(fs, p, mix_id(fs, slots)), prefix >= stop,
        p.x == mix_args(mix_slots(sel, a, b, prefix, stop, 0, top), x),
    ensures p.leads(fs, bytes, Turn::Stuck),
{
    mix_facts(fs, slots, neg);
    let e = Words::Empty;
    let l = mix_slots(sel, a, b, prefix, stop, 0, top);
    let q = mix_begin(fs, bytes, slots, neg, p, x, l);
    mix_listed(fs, q.id, neg, end_id(fs, slots));
    let n = 1 + front_steps(l);
    let q1 = head_below(fs, bytes, q, 3, 4, 70);
    let q2 = load(fs, bytes, q1, 3);
    let q3 = load(fs, bytes, q2, 5);
    goes_on(fs, bytes, p, n, q, 5, q1);
    goes_on(fs, bytes, p, n + 5, q1, 1, q2);
    goes_on(fs, bytes, p, n + 6, q2, 1, q3);
    divide_zero(fs, bytes, q3, 4, prefix, e);
    goes_walks(fs, bytes, p, n + 7, q3);
    walks_run(fs, bytes, p, n + 7, q3);
    p.chain(fs, bytes, n + 7, q3, 1);
    assert(p.run(fs, bytes, n + 8) == Turn::Stuck);
}

/// The locals after k rounds.
spec fn mix_rounds(l: Seq<u64>, k: nat) -> Seq<u64>
    decreases k,
{
    if k == 0 { l } else { mix_rounds(mix_round(l), (k - 1) as nat) }
}

/// The state is in the same call as r, at any instruction of it.
spec fn same_call(t: Turn, r: Plain) -> bool {
    match t { Turn::Go(q) => q.id == r.id && q.rest == r.rest && q.depth == r.depth, _ => false }
}

/// Local words, plain operations and the head of a loop.
spec fn stays(k: Kind) -> bool {
    match k { Kind::Local(_) | Kind::Loop => true, Kind::Op(n) => n <= 11, _ => false }
}

/// They go to the next instruction and stay in the call.
proof fn straight(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, m: nat, j: nat)
    requires goes(fs, bytes, p, n, q), j <= m <= n, p.pc + m < 1000,
        forall |i: int| 0 <= i < m ==> stays(#[trigger] at(fs, p, i)),
    ensures same_call(p.run(fs, bytes, j), p),
    decreases j,
{
    reveal_with_fuel(goes, 2);
    if j > 0 {
        assert(stays(at(fs, p, 0)));
        let r = p.turn(fs, bytes)->Go_0;
        assert(r.pc == p.pc + 1 && r.id == p.id && r.rest == p.rest && r.depth == p.depth);
        assert forall |i: int| 0 <= i < m - 1 implies stays(#[trigger] at(fs, r, i)) by {
            assert(at(fs, r, i) == at(fs, p, i + 1));
        }
        straight(fs, bytes, r, (n - 1) as nat, q, (m - 1) as nat, (j - 1) as nat);
    }
}

/// With stop == 0 the test at the head never holds. After n steps from
/// the head the machine is still in the call.
proof fn mix_stays(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, tail: usize, r: Plain, n: nat)
    requires mix_code(fs, r.id, neg, tail), r.pc == 30, r.x == Words::Empty, r.l.len() == 13,
        r.l[4] == 0, r.l[5] != 0,
    ensures same_call(r.run(fs, bytes, n), r),
    decreases n,
{
    mix_listed(fs, r.id, neg, tail);
    let a = head_below(fs, bytes, r, 3, 4, 70);
    let q = round_goes(fs, bytes, neg, tail, a);
    if n <= 4 {
        straight(fs, bytes, r, 5, a, 4, n);
        return;
    }
    goes_walks(fs, bytes, r, 5, a);
    walks_run(fs, bytes, r, 5, a);
    r.chain(fs, bytes, 5, a, (n - 5) as nat);
    if n <= 37 {
        straight(fs, bytes, a, 33, q, 32, (n - 5) as nat);
        return;
    }
    goes_walks(fs, bytes, a, 33, q);
    walks_run(fs, bytes, a, 33, q);
    a.chain(fs, bytes, 33, q, (n - 38) as nat);
    mix_stays(fs, bytes, neg, tail, q, (n - 38) as nat);
}

/// Each round costs 67 ticks.
proof fn mix_pays(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, tail: usize, r: Plain, k: nat)
    requires mix_code(fs, r.id, neg, tail), r.pc == 30, r.x == Words::Empty, r.l.len() == 13,
        r.l[4] == 0, r.l[5] != 0,
    ensures goes(fs, bytes, r, 38 * k, Plain { l: mix_rounds(r.l, k), paid: r.paid + 67 * k, ..r }),
    decreases k,
{
    if k == 0 { reveal_with_fuel(goes, 1); return; }
    mix_listed(fs, r.id, neg, tail);
    let a = head_below(fs, bytes, r, 3, 4, 70);
    let q = round_goes(fs, bytes, neg, tail, a);
    goes_on(fs, bytes, r, 5, a, 33, q);
    let j = (k - 1) as nat;
    mix_pays(fs, bytes, neg, tail, q, j);
    goes_on(fs, bytes, r, 38, q, 38 * j, Plain { l: mix_rounds(r.l, k), paid: r.paid + 67 * k, ..r });
}

/// With stop == 0 and twice != 0 clock_mixed does not return. From step
/// 39 on the machine is always inside the call, and its price passes
/// every bound.
pub(super) proof fn mix_endless(fs: Seq<Function>, bytes: Seq<u8>, slots: usize, neg: usize, p: Plain, x: Words,
    sel: u64, a: u64, b: u64, prefix: u64, twice: u64, top: u64)
    requires slots_code(fs, slots, neg), calls(fs, p, mix_id(fs, slots)), twice != 0,
        p.x == mix_args(mix_slots(sel, a, b, prefix, 0, twice, top), x),
    ensures forall |n: nat| n >= 39 ==> match #[trigger] p.run(fs, bytes, n) {
            Turn::Go(q) => q.id == mix_id(fs, slots) && q.depth == p.depth + 1
                && q.rest == (Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }),
            _ => false,
        },
        forall |k: nat| p.paid + 67 * k <= (#[trigger] p.run(fs, bytes, 39 + 38 * k))->Go_0.paid,
{
    mix_facts(fs, slots, neg);
    let l = mix_slots(sel, a, b, prefix, 0, twice, top);
    let r = mix_begin(fs, bytes, slots, neg, p, x, l);
    let m = 1 + front_steps(l);
    goes_walks(fs, bytes, p, m, r);
    walks_run(fs, bytes, p, m, r);
    assert forall |n: nat| n >= 39 implies match #[trigger] p.run(fs, bytes, n) {
        Turn::Go(q) => q.id == mix_id(fs, slots) && q.depth == p.depth + 1
            && q.rest == (Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }),
        _ => false,
    } by {
        p.chain(fs, bytes, m, r, (n - m) as nat);
        mix_stays(fs, bytes, neg, end_id(fs, slots), r, (n - m) as nat);
    }
    assert forall |k: nat| p.paid + 67 * k <= (#[trigger] p.run(fs, bytes, 39 + 38 * k))->Go_0.paid by {
        let q = Plain { l: mix_rounds(r.l, k), paid: r.paid + 67 * k, ..r };
        mix_pays(fs, bytes, neg, end_id(fs, slots), r, k);
        goes_walks(fs, bytes, r, 38 * k, q);
        walks_run(fs, bytes, r, 38 * k, q);
        let o = (39 - m) as nat;
        p.chain(fs, bytes, m, r, 38 * k + o);
        r.chain(fs, bytes, 38 * k, q, o);
        mix_stays(fs, bytes, neg, end_id(fs, slots), r, 38 * k + o);
        never_less(fs, bytes, q, o);
    }
}

/// No instruction lowers the price.
proof fn never_less(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat)
    requires p.run(fs, bytes, n) is Go,
    ensures p.run(fs, bytes, n)->Go_0.paid >= p.paid,
    decreases n,
{
    if n > 0 { never_less(fs, bytes, p.turn(fs, bytes)->Go_0, (n - 1) as nat); }
}

// Bounds.

proof fn mix_end_most(l: Seq<u64>)
    ensures mix_end(l).steps <= 148, mix_end(l).ticks <= 240,
{}

proof fn mix_scan_most(l: Seq<u64>, k: nat)
    ensures mix_scan(l, k).steps <= 154 + 38 * k, mix_scan(l, k).ticks <= 248 + 67 * k,
    decreases k,
{
    mix_end_most(l);
    if k > 0 { mix_scan_most(mix_round(l), (k - 1) as nat); }
}

/// The counts above are exact. These bounds hold for all arguments.
pub(super) proof fn mix_most(l: Seq<u64>)
    ensures mix_body(l).steps <= 2624, mix_body(l).ticks <= 4603,
{
    mix_scan_most(front_slots(l), 64);
}
}
