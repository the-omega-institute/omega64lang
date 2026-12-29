//! The two selector branches at the start of clock_hard.
use super::*;
use alloc::boxed::Box;
use super::helper_progress::{bit, calls, gave};
use super::leaf_clock::{divide, divide_zero, kept, kept_by, last_body, last_call, returned};
use super::leaf_clock_100::{head_below, zero_body, zero_call};
use super::leaf_clock_100_code::{zero_audited, zero_id};
use super::leaf_clock_code::{clock_audited, last_id};
use super::leaf_scalars::{at, binary_by, binary_of, branch, combine, enter, goes, goes_on, inner, load,
    moved, one, store};
use super::leaf_walks::{goes_walks, repeat, stores, stores_walks, walks_back, walks_goes, walks_on, walks_run};
use super::plain::*;
use super::Kind::{Break, End, If, Local as L, Loop, Op};
use super::Local::{Get, Set, Push};

verus! {
/// The two headers are read from the same table that check_last_code checks.
proof fn early_listed(fs: Seq<Function>, hard: usize)
    requires last_code(fs, hard),
    ensures
        fs[hard as int].args == 3, fs[hard as int].slots == 16,
        zero_id(fs, hard) < hard, last_id(fs, hard) < hard,
        ({
            let c = fs[hard as int].code@;
            &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Push(61184))
            &&& c[2].kind == Kind::Op(10) && c[3].kind == Kind::If(11)
            &&& c[4].kind == Kind::Local(Local::Get(0)) && c[5].kind == Kind::Local(Local::Get(1))
            &&& c[6].kind == Kind::Local(Local::Get(2)) && c[7].kind == Kind::Call(zero_id(fs, hard))
            &&& c[8].kind == Kind::Op(8) && c[9].kind == Kind::Return
            &&& c[11].kind == Kind::Local(Local::Get(0)) && c[12].kind == Kind::Local(Local::Push(32512))
            &&& c[13].kind == Kind::Op(10) && c[14].kind == Kind::If(22)
            &&& c[15].kind == Kind::Local(Local::Get(0)) && c[16].kind == Kind::Local(Local::Get(1))
            &&& c[17].kind == Kind::Local(Local::Get(2)) && c[18].kind == Kind::Call(last_id(fs, hard))
            &&& c[19].kind == Kind::Op(8) && c[20].kind == Kind::Return
        }),
{
    reveal(last_code);
    zero_audited(fs, hard);
    clock_audited(fs, hard);
}

pub(super) open spec fn hard_slots(sel: u64, a: u64, b: u64) -> Seq<u64> {
    seq![sel, a, b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}

/// sel key eq if
proof fn selector_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, key: u64) -> (q: Plain)
    requires p.pc < 900, p.l.len() > 0, p.x == Words::Empty,
        at(fs, p, 0) == Kind::Local(Local::Get(0)), at(fs, p, 1) == Kind::Local(Local::Push(key)),
        at(fs, p, 2) == Kind::Op(10), at(fs, p, 3) == Kind::If((p.pc + 11) as usize),
    ensures goes(fs, bytes, p, 4, q),
        q == (Plain { pc: (p.pc + if p.l[0] == key { 4usize } else { 11usize }) as usize, paid: p.paid + 7, ..p }),
{
    let r = binary_by(fs, bytes, p, 0, key, 10);
    let q = branch(fs, bytes, r, (p.pc + 11) as usize, bit(p.l[0] == key), Words::Empty);
    goes_on(fs, bytes, p, 3, r, 1, q);
    q
}

/// Call 89, take the matching selector branch, and execute its Return.
/// Counts start at the parent's Call and include the Return.
pub(super) proof fn hard_early_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, p: Plain, x: Words,
    sel: u64, a: u64, b: u64)
    requires last_code(fs, hard), calls(fs, p, hard), sel == 61184 || sel == 32512 && b != 0,
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(sel, Box::new(x)))))),
    ensures ({
        let zero = sel == 61184;
        let s = if zero { zero_body(a, b) } else { last_body(a, b) };
        let value = sel | s.value;
        let steps = (if zero { 11nat } else { 15nat }) + s.steps;
        let ticks = (if zero { 19int } else { 26int }) + s.ticks;
        let pc = if zero { 9usize } else { 20usize };
        let r = inner(p, hard, x, pc, one(value), hard_slots(sel, a, b), ticks);
        &&& p.run(fs, bytes, (steps - 1) as nat) == Turn::Go(r)
        &&& at(fs, r, 0) == Kind::Return
        &&& r.turn(fs, bytes) == Turn::Go(gave(p, value, x, p.paid + ticks))
        &&& stores(fs, bytes, p, x, value, steps, ticks, p.h, 0)
    }),
{
    early_listed(fs, hard);
    zero_audited(fs, hard);
    clock_audited(fs, hard);
    let args = seq![sel, a, b];
    let l = hard_slots(sel, a, b);
    assert(top(p.x, 3) == Some((args, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= args);
    }
    let entry = enter(fs, bytes, p, x, hard, args, l);
    let first = selector_test(fs, bytes, entry, 61184);
    goes_on(fs, bytes, p, 1, entry, 4, first);
    let zero = sel == 61184;
    let start = if zero { first } else {
        let next = selector_test(fs, bytes, first, 32512);
        goes_on(fs, bytes, p, 5, first, 4, next);
        next
    };
    let before: nat = if zero { 5 } else { 9 };
    let a0 = load(fs, bytes, start, 0);
    let a1 = load(fs, bytes, a0, 1);
    let call = load(fs, bytes, a1, 2);
    goes_on(fs, bytes, p, before, start, 1, a0);
    goes_on(fs, bytes, p, before + 1, a0, 1, a1);
    goes_on(fs, bytes, p, before + 2, a1, 1, call);

    if zero { zero_call(fs, bytes, hard, call, one(sel), a, b); }
    else { last_call(fs, bytes, hard, call, one(sel), a, b); }
    let s = if zero { zero_body(a, b) } else { last_body(a, b) };
    stores_walks(fs, bytes, call, one(sel), s.value, 1 + s.steps, 2 + s.ticks, call.h, 0);
    let merged = gave(call, s.value, one(sel), call.paid + 2 + s.ticks);
    let n = before + 4 + s.steps;
    goes_walks(fs, bytes, p, before + 3, call);
    walks_on(fs, bytes, p, before + 3, call, 1 + s.steps, merged);
    let r = combine(fs, bytes, merged, 8, sel, s.value, Words::Empty);
    walks_goes(fs, bytes, p, n, merged, 1, r);
    walks_run(fs, bytes, p, n + 1, r);
    let q = returned(fs, bytes, r, sel | s.value);
    assert(r.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    walks_goes(fs, bytes, p, n + 1, r, 1, q);
    walks_back(fs, bytes, p, x, sel | s.value, n + 2, q.paid - p.paid, p.h, 0);
}

/// The actual modulus stored in slot 3 by the general prefix.
pub(super) open spec fn hard_twice(b: u64) -> u64 {
    if b >> 63 != 0 { u64::MAX } else { b << 1 }
}

pub(super) struct Reduction {
    pub slots: Seq<u64>,
    pub rounds: nat,
}

spec fn reduction_slots(l: Seq<u64>) -> Seq<u64> {
    let n = l[4] % l[3];
    let d = n.wrapping_sub(l[2]);
    l.update(5, n).update(6, d).update(7, l[7] | (n & d))
        .update(8, l[8] | ((n | d) ^ d)).update(4, l[4] >> 1)
}

/// The accumulator after the guard stops the scan, with k shifts available.
pub(super) closed spec fn reduction(l: Seq<u64>, k: nat) -> Reduction
    decreases k,
{
    if k == 0 || l[4] < l[3] {
        Reduction { slots: l, rounds: 0 }
    } else {
        let r = reduction(reduction_slots(l), (k - 1) as nat);
        Reduction { rounds: r.rounds + 1, ..r }
    }
}

spec fn reduction_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[74].kind == Loop && c[75].kind == L(Get(4)) && c[76].kind == L(Get(3))
    &&& c[77].kind == Op(11) && c[78].kind == If(81) && c[79].kind == Break(108)
    &&& c[81].kind == L(Get(4)) && c[82].kind == L(Get(3)) && c[83].kind == Op(4)
    &&& c[84].kind == L(Set(5)) && c[85].kind == L(Get(5)) && c[86].kind == L(Get(2))
    &&& c[87].kind == Op(1) && c[88].kind == L(Set(6))
    &&& c[89].kind == L(Get(7)) && c[90].kind == L(Get(5)) && c[91].kind == L(Get(6))
    &&& c[92].kind == Op(7) && c[93].kind == Op(8) && c[94].kind == L(Set(7))
    &&& c[95].kind == L(Get(8)) && c[96].kind == L(Get(5)) && c[97].kind == L(Get(6))
    &&& c[98].kind == Op(8) && c[99].kind == L(Get(6))
    &&& c[100].kind == Op(9) && c[101].kind == Op(8) && c[102].kind == L(Set(8))
    &&& c[103].kind == L(Get(4)) && c[104].kind == L(Push(1)) && c[105].kind == Op(6)
    &&& c[106].kind == L(Set(4)) && c[107].kind == End(Some(74))
}

proof fn reduction_listed(fs: Seq<Function>, id: usize)
    requires last_code(fs, id),
    ensures reduction_code(fs, id),
{
    reveal(last_code);
}

/// One taken body at 81, through the back edge at 107.
proof fn reduction_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires reduction_code(fs, p.id), p.pc == 81, p.x == Words::Empty,
        p.l.len() == 16, p.l[3] != 0,
    ensures goes(fs, bytes, p, 27, q),
        q == (Plain { pc: 74, l: reduction_slots(p.l), paid: p.paid + 50, ..p }),
{
    let e = Words::Empty;
    let a = load(fs, bytes, p, 4);
    let b = load(fs, bytes, a, 3);
    let c = divide(fs, bytes, b, 4, p.l[4], p.l[3], e);
    let n = p.l[4] % p.l[3];
    let n_saved = store(fs, bytes, c, 5, n, e);
    let d_saved = kept(fs, bytes, n_saved, 5, 2, 1, 6);
    let d = n.wrapping_sub(p.l[2]);
    goes_on(fs, bytes, p, 1, a, 1, b);
    goes_on(fs, bytes, p, 2, b, 1, c);
    goes_on(fs, bytes, p, 3, c, 1, n_saved);
    goes_on(fs, bytes, p, 4, n_saved, 4, d_saved);

    let keep = moved(d_saved, 6, e, d_saved.l.update(7, p.l[7] | (n & d)), 12);
    assert(goes(fs, bytes, d_saved, 6, keep)) by { reveal_with_fuel(goes, 7); }
    let change = moved(keep, 8, e, keep.l.update(8, p.l[8] | ((n | d) ^ d)), 17);
    assert(goes(fs, bytes, keep, 8, change)) by { reveal_with_fuel(goes, 9); }
    let shift = kept_by(fs, bytes, change, 4, 1, 6, 4);
    let q = repeat(fs, bytes, shift, 74);
    goes_on(fs, bytes, p, 8, d_saved, 6, keep);
    goes_on(fs, bytes, p, 14, keep, 8, change);
    goes_on(fs, bytes, p, 22, change, 4, shift);
    goes_on(fs, bytes, p, 26, shift, 1, q);
    q
}

proof fn reduction_goes(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: nat) -> (q: Plain)
    requires reduction_code(fs, p.id), p.pc == 74, p.x == Words::Empty, p.l.len() == 16,
        p.l[3] != 0, k <= 62, p.l[4] >> (k as u64) < p.l[3],
    ensures ({
        let r = reduction(p.l, k);
        &&& goes(fs, bytes, p, 32 * r.rounds + 6, q)
        &&& q == (Plain { pc: 108, l: r.slots, paid: p.paid + 58 * r.rounds + 8, ..p })
        &&& r.slots.len() == 16 && r.slots[3] == p.l[3] && r.slots[4] < p.l[3]
        &&& r.rounds <= k
    }),
    decreases k,
{
    let (v, t) = (p.l[4], p.l[3]);
    let a = head_below(fs, bytes, p, 4, 3, 108);
    if v < t { return a; }
    assert(k > 0) by { assert(v >> 0 == v) by (bit_vector); }
    let next = reduction_round(fs, bytes, a);
    let j = (k - 1) as nat;
    let (i, m) = (j as u64, k as u64);
    assert((v >> 1) >> i == v >> m) by (bit_vector) requires m == i + 1, m <= 62;
    let q = reduction_goes(fs, bytes, next, j);
    goes_on(fs, bytes, a, 27, next, 32 * reduction(next.l, j).rounds + 6, q);
    goes_on(fs, bytes, p, 5, a, 27 + 32 * reduction(next.l, j).rounds + 6, q);
    q
}

/// PC 74 through the first state at PC 108, on the same active frame.
pub(super) proof fn hard_reduction(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires last_code(fs, p.id), p.pc == 74, p.x == Words::Empty, p.l.len() == 16,
        p.l[2] != 0, p.l[3] == hard_twice(p.l[2]), p.l[4] == p.l[1] >> 1,
    ensures ({
        let r = reduction(p.l, 62);
        &&& p.run(fs, bytes, 32 * r.rounds + 6) == Turn::Go(q)
        &&& goes(fs, bytes, p, 32 * r.rounds + 6, q)
        &&& q == (Plain { pc: 108, l: r.slots, paid: p.paid + 58 * r.rounds + 8, ..p })
        &&& r.slots.len() == 16 && r.slots[3] == p.l[3] && r.slots[4] < p.l[3]
        &&& r.rounds <= 62
    }),
{
    reduction_listed(fs, p.id);
    let (v, b, t) = (p.l[4], p.l[2], p.l[3]);
    assert(t >= 2) by (bit_vector) requires b != 0, t == hard_twice(b);
    let a = p.l[1];
    assert(v >> 62 < 2) by (bit_vector) requires v == a >> 1;
    let q = reduction_goes(fs, bytes, p, 62);
    let n = 32 * reduction(p.l, 62).rounds + 6;
    goes_walks(fs, bytes, p, n, q);
    walks_run(fs, bytes, p, n, q);
    q
}

/// The zero-divisor contrast on the same instructions, starting at PC 74.
pub(super) proof fn hard_reduction_zero(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires last_code(fs, p.id), p.pc == 74, p.x == Words::Empty, p.l.len() == 16,
        p.l[2] == 0, p.l[3] == hard_twice(p.l[2]),
    ensures ({
        let at_remainder = Plain { pc: 83, paid: p.paid + 10,
            x: Words::Put(0, Box::new(one(p.l[4]))), ..p };
        &&& p.run(fs, bytes, 7) == Turn::Go(at_remainder)
        &&& at_remainder.turn(fs, bytes) == Turn::Stuck
        &&& p.run(fs, bytes, 8) == Turn::Stuck
    }),
{
    reduction_listed(fs, p.id);
    assert(0u64 >> 63 == 0 && 0u64 << 1 == 0) by (bit_vector);
    assert(p.l[3] == 0);
    let a = head_below(fs, bytes, p, 4, 3, 108);
    let b = load(fs, bytes, a, 4);
    let c = load(fs, bytes, b, 3);
    goes_on(fs, bytes, p, 5, a, 1, b);
    goes_on(fs, bytes, p, 6, b, 1, c);
    goes_walks(fs, bytes, p, 7, c);
    walks_run(fs, bytes, p, 7, c);
    divide_zero(fs, bytes, c, 4, p.l[4], Words::Empty);
    p.chain(fs, bytes, 7, c, 1);
}

/// Compare the reduced prefix with low, before either arm makes a call.
pub(super) proof fn hard_reduction_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires last_code(fs, p.id), p.pc == 108, p.x == Words::Empty, p.l.len() == 16,
    ensures goes(fs, bytes, p, 4, q),
        q == (Plain { pc: if p.l[4] < p.l[9] { 112 } else { 119 }, paid: p.paid + 7, ..p }),
{
    reveal(last_code);
    let a = binary_of(fs, bytes, p, 4, 9, 11);
    let q = branch(fs, bytes, a, 119, bit(p.l[4] < p.l[9]), Words::Empty);
    goes_on(fs, bytes, p, 3, a, 1, q);
    q
}
}
