//! The early returns and reduction of clock_hard.
use super::*;
use alloc::boxed::Box;
use super::helper_progress::{bit, calls, gave, leaves};
use super::leaf_bound::{graph_ones, hard_at, ones_at, slots_at};
use super::leaf_clock::{divide, divide_zero, kept, kept_by, last_body, last_call, prefix_body, prefix_call,
    returned, with_local};
use super::leaf_clock_100::{head_below, zero_body, zero_call};
use super::leaf_clock_100_code::{zero_audited, zero_id};
use super::leaf_clock_code::{clock_audited, clock_code, last_id, prefix_id};
use super::leaf_code::ones_code;
use super::leaf_scalars::{at, binary_by, binary_of, branch, close, combine, enter, goes, goes_on, inner,
    load, mark, moved, neg_goes, one, ones_call, ones_hits, store, when};
use super::leaf_walks::{goes_walks, repeat, stores, stores_walks, walks, walks_back, walks_goes,
    walks_on, walks_run, yields_walks};
use super::plain::*;
use super::Kind::{Break, Call, End, If, Local as L, Loop, Op, Return};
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

/// The target, price and slots immediately before Return or at PC208.
pub(super) struct Middle {
    pub pc: usize,
    pub steps: nat,
    pub ticks: int,
    pub slots: Seq<u64>,
    pub value: Option<u64>,
}

impl Middle {
    pub(super) open spec fn ready(self, p: Plain) -> Plain {
        Plain { pc: self.pc, l: self.slots, paid: p.paid + self.ticks,
            x: match self.value { Some(v) => one(v), None => Words::Empty }, ..p }
    }

    pub(super) open spec fn after(self, steps: nat, ticks: int) -> Self {
        Self { steps: steps + self.steps, ticks: ticks + self.ticks, ..self }
    }
}

spec fn middle_ones(l: Seq<u64>, sel: u64, pc: usize) -> Middle {
    let h = ones_hits(l[2], l[7], l[8]);
    Middle { pc, slots: l, steps: (19 + 5 * h) as nat, ticks: 33 + 7 * h,
        value: Some(accum_bits(sel, l[2], l[7], l[8])) }
}

spec fn middle_final(l: Seq<u64>) -> Middle {
    let s = l[0];
    if s == 65280 {
        Middle { pc: 182, slots: l, value: Some(s), steps: 5, ticks: 8 }
    } else {
        let slots = l.update(15, l[9]);
        if s & 36864 != 4096 {
            Middle { pc: 208, slots, value: None, steps: 12, ticks: 21 }
        } else if l[7] & l[2] != 0 {
            Middle { pc: 199, slots, value: Some(s | 32768), steps: 19, ticks: 34 }
        } else {
            let r = prefix_body(l[4], l[2]);
            Middle { pc: 206, slots, value: Some(s | r.value),
                steps: 21 + r.steps, ticks: 37 + r.ticks }
        }
    }
}

spec fn middle_gap(l: Seq<u64>) -> Seq<u64> {
    let p = l[4];
    let low = l[9];
    let gap = l[10];
    l.update(10, gap & 0u64.wrapping_sub(gap))
        .update(5, bit(p & p.wrapping_add(low) < low))
}

spec fn middle_band(l: Seq<u64>) -> Middle {
    if l[10].wrapping_sub(1) >= l[4] {
        let s = if l[5] == 0 { l[0] | 32768 } else { l[0] };
        middle_ones(l.update(0, s), s, 159).after(
            (11 + when(l[5] == 0, 5)) as nat, 13 + when(l[5] == 0, 7))
    } else if l[5] != 0 {
        middle_ones(l, l[0] | 4096, 170).after(8, 11)
    } else {
        middle_final(l.update(0, l[0] | 8192)).after(7, 9)
    }
}

pub(super) closed spec fn hard_middle_receipt(l: Seq<u64>, pc: usize) -> Middle {
    if pc == 112 {
        middle_ones(l, l[0], 117).after(4, 4)
    } else if l[0] & 12288 == 12288 {
        middle_final(l).after(6, 12)
    } else {
        middle_band(middle_gap(l)).after(31, 60)
    }
}

/// Previous sibling targets and the audited table at the actual call sites.
pub(super) closed spec fn hard_middle_code(fs: Seq<Function>, hard: usize,
    neg: usize, ones: usize) -> bool {
    let c = fs[hard as int].code@;
    &&& last_code(fs, hard) && neg < hard && ones < hard
    &&& neg_code(fs, neg) && ones_code(fs, ones)
    &&& c[144].kind == Call(neg) && c[147].kind == Call(neg)
    &&& c[116].kind == Call(ones) && c[158].kind == Call(ones) && c[169].kind == Call(ones)
}

/// Resolve not and clock_ones through the same accepted graph as the caller.
pub(super) proof fn hard_middle_audited(fs: Seq<Function>, ops: Seq<(&str, usize, usize)>,
    clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops),
    ensures hard_middle_code(fs, hard_at(fs, trial), neg, ones_at(fs, trial)),
{
    reveal(clock_graph);
    reveal(trial_graph);
    reveal(trial_start_code);
    reveal(trial_dispatch_code);
    reveal(last_code);
    let hard = hard_at(fs, trial);
    let ones = ones_at(fs, trial);
    assert(accum_id(fs, slots_at(fs, trial)) == ones);
    assert(fs[trial as int].code@[5].kind == Call(neg));
    assert(crate::procedure::valid_function(fs, ops, hard as int));
    assert(crate::procedure::valid_row(fs, ops, hard as int, 144));
    assert(crate::procedure::valid_row(fs, ops, hard as int, 116));
    graph_ones(fs, clock, neg, word, trial, guard, inc, reader, board);
}

spec fn middle_kind(fs: Seq<Function>, id: usize, neg: usize, ones: usize, pc: int) -> Kind {
    if pc == 116 || pc == 158 || pc == 169 { Call(ones) }
    else if pc == 144 || pc == 147 { Call(neg) }
    else if pc == 204 { Call(prefix_id(fs, id)) }
    else {
        match HARD_LAST@[pc] {
            Call(0) => Call(last_id(fs, id)),
            Call(_) => Call(called_at(fs, id, pc)),
            k => k,
        }
    }
}

spec fn middle_table(fs: Seq<Function>, id: usize, neg: usize, ones: usize) -> bool {
    forall |i: int| 112 <= i < 208 ==> (#[trigger] fs[id as int].code@[i]).kind ==
        middle_kind(fs, id, neg, ones, i)
}

proof fn middle_listed(fs: Seq<Function>, id: usize, neg: usize, ones: usize)
    requires hard_middle_code(fs, id, neg, ones),
    ensures middle_table(fs, id, neg, ones), last_code(fs, id), clock_code(fs, id),
        neg < id, ones < id, prefix_id(fs, id) < id, neg_code(fs, neg), ones_code(fs, ones),
{
    reveal(hard_middle_code);
    reveal(last_code);
    clock_audited(fs, id);
}

proof fn middle_chain(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, t: int, q: Plain, m: Middle)
    requires goes(fs, bytes, p, n, q), walks(fs, bytes, q, m.steps, m.ready(q)),
        q == (Plain { pc: q.pc, l: q.l, x: q.x, paid: p.paid + t, ..p }),
    ensures walks(fs, bytes, p, m.after(n, t).steps, m.after(n, t).ready(p)),
{
    goes_walks(fs, bytes, p, n, q);
    walks_on(fs, bytes, p, n, q, m.steps, m.ready(q));
}

proof fn middle_accumulate(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, s: u64, ret: usize)
    requires ones_code(fs, id), calls(fs, p, id), p.l.len() == 16, ret == p.pc + 1,
        p.x == Words::Put(p.l[8], Box::new(Words::Put(p.l[7], Box::new(Words::Put(p.l[2],
            Box::new(one(s))))))),
    ensures walks(fs, bytes, p, middle_ones(p.l, s, ret).steps, middle_ones(p.l, s, ret).ready(p)),
{
    let (b, k, c) = (p.l[2], p.l[7], p.l[8]);
    ones_call(fs, bytes, id, p, Words::Empty, s, b, k, c);
    let r = middle_ones(p.l, s, ret);
    yields_walks(fs, bytes, p, Words::Empty, r.value.unwrap(), r.steps, r.ticks);
}

proof fn middle_load_ones(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires middle_table(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        0 <= p.depth, p.depth + p.id < 128, p.l.len() == 16,
        (p.pc == 112 || p.pc == 154), p.x == Words::Empty,
    ensures ({
        let m = middle_ones(p.l, p.l[0], (p.pc + 5) as usize).after(4, 4);
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    let s = p.l[0];
    let q = moved(p, 4, Words::Put(p.l[8], Box::new(Words::Put(p.l[7], Box::new(Words::Put(p.l[2],
        Box::new(one(s))))))), p.l, 4);
    assert(goes(fs, bytes, p, 4, q)) by { reveal_with_fuel(goes, 5); }
    middle_accumulate(fs, bytes, ones, q, s, (p.pc + 5) as usize);
    middle_chain(fs, bytes, p, 4, 4, q, middle_ones(p.l, s, (p.pc + 5) as usize));
}

proof fn middle_last(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires middle_table(fs, p.id, neg, ones), clock_code(fs, p.id), prefix_id(fs, p.id) < p.id,
        p.pc == 177, p.x == Words::Empty, p.l.len() == 16,
        0 <= p.depth, p.depth + p.id < 128,
    ensures walks(fs, bytes, p, middle_final(p.l).steps, middle_final(p.l).ready(p)),
{
    let e = Words::Empty;
    let s = p.l[0];
    let a = binary_by(fs, bytes, p, 0, 65280, 10);
    let b = branch(fs, bytes, a, 184, bit(s == 65280), e);
    goes_on(fs, bytes, p, 3, a, 1, b);
    if s == 65280 {
        let q = load(fs, bytes, b, 0);
        goes_on(fs, bytes, p, 4, b, 1, q);
        goes_walks(fs, bytes, p, 5, q);
    } else {
        let c = load(fs, bytes, b, 9);
        let d = store(fs, bytes, c, 15, p.l[9], e);
        let f = binary_by(fs, bytes, d, 0, 36864, 7);
        let g = moved(f, 2, one(bit(s & 36864 == 4096)), d.l, 5);
        assert(goes(fs, bytes, f, 2, g)) by { reveal_with_fuel(goes, 3); }
        let h = branch(fs, bytes, g, 208, bit(s & 36864 == 4096), e);
        goes_on(fs, bytes, p, 4, b, 1, c);
        goes_on(fs, bytes, p, 5, c, 1, d);
        goes_on(fs, bytes, p, 6, d, 3, f);
        goes_on(fs, bytes, p, 9, f, 2, g);
        goes_on(fs, bytes, p, 11, g, 1, h);
        if s & 36864 != 4096 {
            goes_walks(fs, bytes, p, 12, h);
        } else {
            let common = p.l[7] & p.l[2];
            let i = binary_of(fs, bytes, h, 7, 2, 7);
            let j = branch(fs, bytes, i, 201, common, e);
            goes_on(fs, bytes, p, 12, h, 3, i);
            goes_on(fs, bytes, p, 15, i, 1, j);
            if common != 0 {
                let q = binary_by(fs, bytes, j, 0, 32768, 8);
                goes_on(fs, bytes, p, 16, j, 3, q);
                goes_walks(fs, bytes, p, 19, q);
            } else {
                let k = load(fs, bytes, j, 0);
                let l = load(fs, bytes, k, 4);
                let call = load(fs, bytes, l, 2);
                goes_on(fs, bytes, p, 16, j, 1, k);
                goes_on(fs, bytes, p, 17, k, 1, l);
                goes_on(fs, bytes, p, 18, l, 1, call);
                let (v, b) = (p.l[4], p.l[2]);
                let r = prefix_body(v, b);
                prefix_call(fs, bytes, p.id, call, one(s), v, b);
                stores_walks(fs, bytes, call, one(s), r.value, 1 + r.steps, 2 + r.ticks, call.h, 0);
                let back = gave(call, r.value, one(s), call.paid + 2 + r.ticks);
                let q = combine(fs, bytes, back, 8, s, r.value, e);
                goes_walks(fs, bytes, p, 19, call);
                walks_on(fs, bytes, p, 19, call, 1 + r.steps, back);
                walks_goes(fs, bytes, p, 20 + r.steps, back, 1, q);
            }
        }
    }
}

proof fn middle_without_gap(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires middle_table(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        p.pc == 146, p.x == Words::Empty, p.l.len() == 16,
        0 <= p.depth, p.depth + p.id < 128, neg_code(fs, neg), neg < p.id,
    ensures ({
        let s = if p.l[5] == 0 { p.l[0] | 32768 } else { p.l[0] };
        let m = middle_ones(p.l.update(0, s), s, 159).after(
            (11 + when(p.l[5] == 0, 5)) as nat, 13 + when(p.l[5] == 0, 7));
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    let e = Words::Empty;
    let n = p.l[5];
    let a = load(fs, bytes, p, 5);
    neg_goes(fs, bytes, neg, a, e, n);
    let b = gave(a, bit(n == 0), e, a.paid + 7);
    let q = mark(fs, bytes, b, 0, 32768, bit(n == 0), e);
    let steps = (7 + when(n == 0, 5)) as nat;
    let ticks = 9 + when(n == 0, 7);
    goes_on(fs, bytes, p, 1, a, 5, b);
    goes_on(fs, bytes, p, 6, b, (1 + when(n == 0, 5)) as nat, q);
    middle_load_ones(fs, bytes, neg, ones, q);
    middle_chain(fs, bytes, p, steps, ticks, q, middle_ones(q.l, q.l[0], 159).after(4, 4));
}

proof fn middle_with_gap(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires middle_table(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        clock_code(fs, p.id), prefix_id(fs, p.id) < p.id,
        p.pc == 161, p.x == Words::Empty, p.l.len() == 16,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let m = if p.l[5] != 0 { middle_ones(p.l, p.l[0] | 4096, 170).after(8, 11) }
            else { middle_final(p.l.update(0, p.l[0] | 8192)).after(7, 9) };
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    let e = Words::Empty;
    let a = load(fs, bytes, p, 5);
    let b = branch(fs, bytes, a, 172, p.l[5], e);
    goes_on(fs, bytes, p, 1, a, 1, b);
    if p.l[5] != 0 {
        let s = p.l[0] | 4096;
        let c = binary_by(fs, bytes, b, 0, 4096, 8);
        let d = load(fs, bytes, c, 2);
        let f = load(fs, bytes, d, 7);
        let q = load(fs, bytes, f, 8);
        goes_on(fs, bytes, p, 2, b, 3, c);
        goes_on(fs, bytes, p, 5, c, 1, d);
        goes_on(fs, bytes, p, 6, d, 1, f);
        goes_on(fs, bytes, p, 7, f, 1, q);
        middle_accumulate(fs, bytes, ones, q, s, 170);
        middle_chain(fs, bytes, p, 8, 11, q, middle_ones(p.l, s, 170));
    } else {
        let c = kept_by(fs, bytes, b, 0, 8192, 8, 0);
        let q = close(fs, bytes, c);
        goes_on(fs, bytes, p, 2, b, 4, c);
        goes_on(fs, bytes, p, 6, c, 1, q);
        middle_last(fs, bytes, neg, ones, q);
        middle_chain(fs, bytes, p, 7, 9, q, middle_final(q.l));
    }
}

proof fn middle_test_gap(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain) -> (q: Plain)
    requires middle_table(fs, p.id, neg, ones), neg_code(fs, neg), neg < p.id,
        p.pc == 125, p.x == Words::Empty, p.l.len() == 16, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let l = middle_gap(p.l);
        let pc = if l[10].wrapping_sub(1) >= l[4] { 146 } else { 161 };
        &&& q == (Plain { pc, l, paid: p.paid + 48, ..p })
        &&& goes(fs, bytes, p, 25, q)
    }),
{
    let e = Words::Empty;
    let l = middle_gap(p.l);
    let a = moved(p, 6, e, p.l.update(10, l[10]), 12);
    assert(goes(fs, bytes, p, 6, a)) by { reveal_with_fuel(goes, 7); }
    let b = moved(a, 8, e, l, 17);
    assert(goes(fs, bytes, a, 8, b)) by { reveal_with_fuel(goes, 9); }
    let c = binary_by(fs, bytes, b, 10, 1, 1);
    let hit = l[10].wrapping_sub(1) < l[4];
    let d = with_local(fs, bytes, c, l[10].wrapping_sub(1), e, 4, 11);
    neg_goes(fs, bytes, neg, d, e, bit(hit));
    let f = gave(d, bit(!hit), e, d.paid + 7);
    assert(bit(bit(hit) == 0) == bit(!hit));
    let q = branch(fs, bytes, f, 161, bit(!hit), e);
    goes_on(fs, bytes, p, 6, a, 8, b);
    goes_on(fs, bytes, p, 14, b, 3, c);
    goes_on(fs, bytes, p, 17, c, 2, d);
    goes_on(fs, bytes, p, 19, d, 5, f);
    goes_on(fs, bytes, p, 24, f, 1, q);
    q
}

proof fn middle_select(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires middle_table(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        clock_code(fs, p.id), prefix_id(fs, p.id) < p.id, neg_code(fs, neg), neg < p.id,
        (p.pc == 112 || p.pc == 119), p.x == Words::Empty, p.l.len() == 16,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let m = hard_middle_receipt(p.l, p.pc);
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    let e = Words::Empty;
    if p.pc == 112 {
        middle_load_ones(fs, bytes, neg, ones, p);
        return;
    }
    let s = p.l[0];
    let a = binary_by(fs, bytes, p, 0, 12288, 7);
    let b = moved(a, 2, one(bit(s & 12288 < 12288)), a.l, 5);
    assert(goes(fs, bytes, a, 2, b)) by { reveal_with_fuel(goes, 3); }
    let c = branch(fs, bytes, b, 177, bit(s & 12288 < 12288), e);
    goes_on(fs, bytes, p, 3, a, 2, b);
    goes_on(fs, bytes, p, 5, b, 1, c);
    assert(s & 12288 <= 12288) by (bit_vector);
    if s & 12288 == 12288 {
        middle_last(fs, bytes, neg, ones, c);
        middle_chain(fs, bytes, p, 6, 12, c, middle_final(c.l));
    } else {
        let q = middle_test_gap(fs, bytes, neg, ones, c);
        goes_on(fs, bytes, p, 6, c, 25, q);
        if q.pc == 146 {
            middle_without_gap(fs, bytes, neg, ones, q);
        } else {
            middle_with_gap(fs, bytes, neg, ones, q);
        }
        middle_chain(fs, bytes, p, 31, 60, q, middle_band(q.l));
    }
}

proof fn middle_inputs(l: Seq<u64>, pc: usize)
    requires l.len() == 16, pc == 112 || pc == 119,
    ensures ({
        let m = hard_middle_receipt(l, pc);
        m.slots.len() == 16 && m.slots[1] == l[1] && m.slots[2] == l[2]
    }),
{}

/// The middle segment ends in the same frame at PC208 or executes its Return.
pub(super) proof fn hard_middle(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    -> (q: Plain)
    requires hard_middle_code(fs, p.id, neg, ones), p.pc == 112 || p.pc == 119,
        p.x == Words::Empty, p.l.len() == 16, p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let m = hard_middle_receipt(p.l, p.pc);
        let r = m.ready(p);
        &&& r.l.len() == 16 && r.l[1] == p.l[1] && r.l[2] == p.l[2]
        &&& p.run(fs, bytes, m.steps) == Turn::Go(r)
        &&& match m.value {
            Some(v) => {
                &&& at(fs, r, 0) == Return
                &&& r.turn(fs, bytes) == Turn::Go(q)
                &&& q == leaves(p, v, p.paid + m.ticks)
                &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
            },
            None => m.pc == 208 && q == r,
        }
    }),
{
    middle_listed(fs, p.id, neg, ones);
    middle_select(fs, bytes, neg, ones, p);
    middle_inputs(p.l, p.pc);
    let m = hard_middle_receipt(p.l, p.pc);
    let r = m.ready(p);
    walks_run(fs, bytes, p, m.steps, r);
    if let Some(v) = m.value {
        assert(m.pc == 117 || m.pc == 159 || m.pc == 170
            || m.pc == 182 || m.pc == 199 || m.pc == 206);
        let q = returned(fs, bytes, r, v);
        assert(r.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
        p.chain(fs, bytes, m.steps, r, 1);
        assert(r.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
        q
    } else {
        r
    }
}

/// Include the four instructions at PC108 that choose PC112 or PC119.
pub(super) proof fn hard_middle_from108(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    -> (q: Plain)
    requires hard_middle_code(fs, p.id, neg, ones), p.pc == 108, p.x == Words::Empty, p.l.len() == 16,
        p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let m = hard_middle_receipt(p.l, if p.l[4] < p.l[9] { 112 } else { 119 }).after(4, 7);
        let r = m.ready(p);
        &&& r.l.len() == 16 && r.l[1] == p.l[1] && r.l[2] == p.l[2]
        &&& p.run(fs, bytes, m.steps) == Turn::Go(r)
        &&& match m.value {
            Some(v) => {
                &&& at(fs, r, 0) == Return
                &&& r.turn(fs, bytes) == Turn::Go(q)
                &&& q == leaves(p, v, p.paid + m.ticks)
                &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
            },
            None => m.pc == 208 && q == r,
        }
    }),
{
    reveal(hard_middle_code);
    let start = hard_reduction_guard(fs, bytes, p);
    goes_walks(fs, bytes, p, 4, start);
    walks_run(fs, bytes, p, 4, start);
    let q = hard_middle(fs, bytes, neg, ones, start);
    let m = hard_middle_receipt(start.l, start.pc);
    p.chain(fs, bytes, 4, start, m.steps);
    if m.value.is_some() { p.chain(fs, bytes, 4, start, m.steps + 1); }
    q
}
}
