//! The early returns and reduction of clock_hard.
use super::*;
use alloc::boxed::Box;
use super::helper_progress::{bit, calls, gave, leaves, piled};
use super::leaf_bound::{graph_ones, graph_tail, hard_at, ones_at, slots_at, used_at};
use super::leaf_clock::{divide, divide_zero, kept, kept_by, last_body, last_call, packed, prefix_body, prefix_call,
    returned, with_local, Scan};
use super::leaf_clock_100::{head_below, stepped, zero_body, zero_call};
use super::leaf_clock_100_code::{zero_audited, zero_id};
use super::leaf_clock_code::{clock_audited, clock_code, last_id, prefix_id};
use super::leaf_code::{ones_code, tail_shape};
use super::leaf_loops::{board_slot, board_slots, board_steps, board_ticks as per_board_tick,
    poured, poured_apart, poured_cells, joined_text, sources, sum_slots, supplied};
use super::leaf_clock_slots::{slots_args, slots_power_call, slots_power_receipt,
    slots_power_receipt_bound, slots_probe_general_call, slots_three_call, slots_three_receipt,
    slots_three_receipt_bound};
use super::leaf_scalars::{at, binary_by, binary_of, both_bits, branch, close, combine, enter,
    goes, goes_on, inner, load, mark, moved, neg_goes, one, ones_call, ones_hits, result, rise_steps, store,
    used_call as proof_used_call, used_steps, used_ticks as proof_used_ticks, when};
use super::leaf_walks::{drop_word, goes_walks, grown, joins_buffer, literal, read_cell, repeat, stores,
    stores_walks, sum, walks, walks_back, walks_goes, walks_on, walks_run, write_buffer, yields_walks};
use super::plain::*;
use super::replay_link::safe_chain;
use super::replay_link::{Answer, ModeAnswer, ModeMachine, mode_cat_capacity_edge, mode_exact_paid_prefix,
    mode_free_delta, mode_host, mode_poised, mode_unfunded_scalar};
use super::Kind::{Break, Call, End, If, Local as L, Loop, Op, Return, Finish};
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
#[verifier::spinoff_prover]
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
        &&& r.slots[1] == p.l[1] && r.slots[2] == p.l[2] && r.slots[9] == p.l[9]
        &&& r.slots[4] <= p.l[4]
        &&& r.rounds <= k
    }),
    decreases k,
{
    let (v, t) = (p.l[4], p.l[3]);
    let a = head_below(fs, bytes, p, 4, 3, 108);
    if v < t { return a; }
    assert(k > 0) by { assert(v >> 0 == v) by (bit_vector); }
    let next = reduction_round(fs, bytes, a);
    let next_value = next.l[4];
    assert(next_value <= v) by (bit_vector) requires next_value == v >> 1;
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
        &&& r.slots[1] == p.l[1] && r.slots[2] == p.l[2] && r.slots[9] == p.l[9]
        &&& r.slots[4] <= p.l[4]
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
    &&& group_code(fs, hard, neg, ones) && c[60].kind == Call(neg)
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
        &&& m.slots.len() == 16 && m.slots[1] == l[1] && m.slots[2] == l[2]
        &&& m.slots[4] == l[4] && m.slots[9] == l[9]
        &&& m.value.is_none() ==> m.slots[15] == l[9]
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
        &&& r.l[4] == p.l[4] && r.l[9] == p.l[9]
        &&& p.run(fs, bytes, m.steps) == Turn::Go(r)
        &&& match m.value {
            Some(v) => {
                &&& at(fs, r, 0) == Return
                &&& r.turn(fs, bytes) == Turn::Go(q)
                &&& q == leaves(p, v, p.paid + m.ticks)
                &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
            },
            None => m.pc == 208 && q == r && r.l[15] == p.l[9],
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
        &&& r.l[4] == p.l[4] && r.l[9] == p.l[9]
        &&& p.run(fs, bytes, m.steps) == Turn::Go(r)
        &&& match m.value {
            Some(v) => {
                &&& at(fs, r, 0) == Return
                &&& r.turn(fs, bytes) == Turn::Go(q)
                &&& q == leaves(p, v, p.paid + m.ticks)
                &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
            },
            None => m.pc == 208 && q == r && r.l[15] == p.l[9],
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

/// Straight-line setup, followed by PC71's Return or the PC74 loop head.
spec fn hard_prefix_receipt(l: Seq<u64>) -> Middle {
    let b = l[2];
    let low = first_one(b);
    let sel = if low > 1 { l[0] | 4096 } else { l[0] };
    let p = l[1] >> 1;
    let gap = b.wrapping_add(low);
    let slots = l.update(3, hard_twice(b)).update(9, low).update(0, sel)
        .update(4, p).update(10, gap);
    let enter = b & gap == 0;
    let early = enter && p & p.wrapping_add(low) < low;
    Middle {
        pc: if early { 71 } else { 74 }, slots,
        value: if early { Some(sel) } else { None },
        steps: (34 + when(b >> 63 == 0, 2) + when(low > 1, 5) + when(enter, 9)) as nat,
        ticks: 56 + when(b >> 63 == 0, 5) + when(low > 1, 7)
            + when(enter, 17) + when(early, 1),
    }
}

/// PC208--217 selects the loop limit without a call or buffer edge.
spec fn hard_group_limit(l: Seq<u64>) -> u64 {
    if l[15] < 2147483648 { 2147483648 } else { l[15] }
}

#[verifier::spinoff_prover]
proof fn hard_group_setup(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires group_code(fs, p.id, called_at(fs, p.id, 60), called_at(fs, p.id, 116)),
        p.pc == 208, p.x == Words::Empty, p.l.len() == 16,
    ensures goes(fs, bytes, p, (6 + when(p.l[15] < 2147483648, 3)) as nat, q),
        q == moved(p, 9, Words::Empty, p.l.update(11, hard_group_limit(p.l)),
            9 + when(p.l[15] < 2147483648, 2)),
{
    reveal(group_code);
    let stop = p.l[15];
    let a = load(fs, bytes, p, 15);
    let b = store(fs, bytes, a, 11, stop, Words::Empty);
    let c = binary_by(fs, bytes, b, 15, 2147483648, 11);
    let d = branch(fs, bytes, c, 217, bit(stop < 2147483648), Words::Empty);
    goes_on(fs, bytes, p, 1, a, 1, b);
    goes_on(fs, bytes, p, 2, b, 3, c);
    goes_on(fs, bytes, p, 5, c, 1, d);
    if stop >= 2147483648 { return d; }
    let e = literal(fs, bytes, d, 2147483648);
    let f = store(fs, bytes, e, 11, 2147483648, Words::Empty);
    let q = close(fs, bytes, f);
    assert(q.l =~= p.l.update(11, 2147483648));
    goes_on(fs, bytes, p, 6, d, 1, e);
    goes_on(fs, bytes, p, 7, e, 1, f);
    goes_on(fs, bytes, p, 8, f, 1, q);
    q
}

spec fn hard_prefix_code(fs: Seq<Function>, id: usize, neg: usize) -> bool {
    forall |i: int| 22 <= i < 74 ==> (#[trigger] fs[id as int].code@[i]).kind
        == if i == 60 { Call(neg) } else { match HARD_LAST@[i] {
            Call(0) => Call(last_id(fs, id)),
            Call(_) => Call(called_at(fs, id, i)),
            k => k,
        } }
}

#[verifier::spinoff_prover]
proof fn hard_init_modulus(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires hard_prefix_code(fs, p.id, neg), p.pc == 22, p.x == Words::Empty, p.l.len() == 16,
    ensures ({
        let low_half = p.l[2] >> 63 == 0;
        &&& q == (Plain { pc: 34, l: p.l.update(3, hard_twice(p.l[2])), paid: p.paid + 9
            + when(low_half, 5), ..p })
        &&& goes(fs, bytes, p, (7 + when(low_half, 2)) as nat, q)
    }),
{
    let hi = p.l[2] >> 63;
    let a = binary_by(fs, bytes, p, 2, 63, 6);
    let b = branch(fs, bytes, a, 29, hi, Words::Empty);
    goes_on(fs, bytes, p, 3, a, 1, b);
    if hi != 0 {
        let q = Plain { pc: 34, l: p.l.update(3, u64::MAX), paid: b.paid + 2, ..p };
        assert(goes(fs, bytes, b, 3, q)) by { reveal_with_fuel(goes, 4); }
        goes_on(fs, bytes, p, 4, b, 3, q);
        q
    } else {
        let c = kept_by(fs, bytes, b, 2, 1, 5, 3);
        let q = close(fs, bytes, c);
        goes_on(fs, bytes, p, 4, b, 4, c);
        goes_on(fs, bytes, p, 8, c, 1, q);
        q
    }
}

#[verifier::spinoff_prover]
proof fn hard_init_low(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires hard_prefix_code(fs, p.id, neg), p.pc == 34, p.x == Words::Empty, p.l.len() == 16,
    ensures ({
        let low = first_one(p.l[2]);
        let s = if low > 1 { p.l[0] | 4096 } else { p.l[0] };
        &&& q == (Plain { pc: 49, l: p.l.update(9, low).update(0, s),
            paid: p.paid + 19 + when(low > 1, 7), ..p })
        &&& goes(fs, bytes, p, (10 + when(low > 1, 5)) as nat, q)
    }),
{
    let low = first_one(p.l[2]);
    let a = moved(p, 6, Words::Empty, p.l.update(9, low), 12);
    assert(goes(fs, bytes, p, 6, a)) by { reveal_with_fuel(goes, 7); }
    let b = moved(a, 3, one(bit(low > 1)), a.l, 6);
    assert(goes(fs, bytes, a, 3, b)) by { reveal_with_fuel(goes, 4); }
    let q = mark(fs, bytes, b, 0, 4096, bit(low > 1), Words::Empty);
    goes_on(fs, bytes, p, 6, a, 3, b);
    goes_on(fs, bytes, p, 9, b, (1 + when(low > 1, 5)) as nat, q);
    q
}

#[verifier::spinoff_prover]
proof fn hard_init_gap(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires hard_prefix_code(fs, p.id, neg), p.pc == 49, p.x == Words::Empty, p.l.len() == 16,
        neg_code(fs, neg), neg < p.id, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let gap = p.l[2].wrapping_add(p.l[9]);
        &&& q == (Plain { pc: 61, l: p.l.update(4, p.l[1] >> 1).update(10, gap),
            x: one(bit(p.l[2] & gap == 0)), paid: p.paid + 27, ..p })
        &&& goes(fs, bytes, p, 16, q)
    }),
{
    let a = kept_by(fs, bytes, p, 1, 1, 6, 4);
    let b = kept(fs, bytes, a, 2, 9, 0, 10);
    let c = binary_of(fs, bytes, b, 2, 10, 7);
    let z = p.l[2] & p.l[2].wrapping_add(p.l[9]);
    neg_goes(fs, bytes, neg, c, Words::Empty, z);
    let q = gave(c, bit(z == 0), Words::Empty, c.paid + 7);
    goes_on(fs, bytes, p, 4, a, 4, b);
    goes_on(fs, bytes, p, 8, b, 3, c);
    goes_on(fs, bytes, p, 11, c, 5, q);
    q
}

#[verifier::spinoff_prover]
proof fn hard_prefix_end(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires hard_prefix_code(fs, p.id, neg), p.pc == 61, p.l.len() == 16,
        p.x == one(bit(p.l[2] & p.l[10] == 0)),
    ensures ({
        let enter = p.l[2] & p.l[10] == 0;
        let early = enter && p.l[4] & p.l[4].wrapping_add(p.l[9]) < p.l[9];
        &&& q == (Plain { pc: if early { 71 } else { 74 },
            x: if early { one(p.l[0]) } else { Words::Empty },
            paid: p.paid + 1 + when(enter, 17) + when(early, 1), ..p })
        &&& goes(fs, bytes, p, (1 + when(enter, 9)) as nat, q)
    }),
{
    let enter = p.l[2] & p.l[10] == 0;
    let a = branch(fs, bytes, p, 74, bit(enter), Words::Empty);
    if !enter { return a; }
    let hit = p.l[4] & p.l[4].wrapping_add(p.l[9]) < p.l[9];
    let b = moved(a, 7, one(bit(hit)), a.l, 16);
    assert(goes(fs, bytes, a, 7, b)) by { reveal_with_fuel(goes, 8); }
    let c = branch(fs, bytes, b, 73, bit(hit), Words::Empty);
    let q = if hit { load(fs, bytes, c, 0) } else { close(fs, bytes, c) };
    goes_on(fs, bytes, p, 1, a, 7, b);
    goes_on(fs, bytes, p, 8, b, 1, c);
    goes_on(fs, bytes, p, 9, c, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn hard_prefix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires last_code(fs, p.id), at(fs, p, 38) == Call(neg),
        neg_code(fs, neg), neg < p.id, 0 <= p.depth, p.depth + p.id < 128,
        p.pc == 22, p.x == Words::Empty, p.l.len() == 16,
    ensures ({
        let r = hard_prefix_receipt(p.l);
        &&& q == r.ready(p) && goes(fs, bytes, p, r.steps, q)
        &&& q.l.len() == 16 && q.l[1] == p.l[1] && q.l[2] == p.l[2]
        &&& q.l[3] == hard_twice(p.l[2]) && q.l[4] == p.l[1] >> 1
        &&& q.l[9] == first_one(p.l[2])
        &&& r.value.is_some() ==> at(fs, q, 0) == Return
    }),
{
    reveal(last_code);
    assert(hard_prefix_code(fs, p.id, neg));
    let a = hard_init_modulus(fs, bytes, p, neg);
    let b = hard_init_low(fs, bytes, a, neg);
    let c = hard_init_gap(fs, bytes, b, neg);
    let q = hard_prefix_end(fs, bytes, c, neg);
    let n = (7 + when(p.l[2] >> 63 == 0, 2)) as nat;
    let m = (10 + when(first_one(p.l[2]) > 1, 5)) as nat;
    goes_on(fs, bytes, p, n, a, m, b);
    goes_on(fs, bytes, p, n + m, b, 16, c);
    goes_on(fs, bytes, p, n + m + 16, c, (1 + when(c.l[2] & c.l[10] == 0, 9)) as nat, q);
    q
}

/// The regular path measured from PC22.  Each receipt consumes the
/// slots produced by the preceding segment.
pub(super) closed spec fn hard_general_receipt(l: Seq<u64>) -> Middle {
    let start = hard_prefix_receipt(l);
    if start.value.is_some() { start }
    else {
        let r = reduction(start.slots, 62);
        let pc = if r.slots[4] < r.slots[9] { 112 } else { 119 };
        hard_middle_receipt(r.slots, pc).after(
            start.steps + 32 * r.rounds + 10, start.ticks + 58 * r.rounds + 15)
    }
}

#[verifier::spinoff_prover]
proof fn hard_general_from22(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    -> (q: Plain)
    requires hard_middle_code(fs, p.id, neg, ones), p.pc == 22, p.x == Words::Empty,
        p.l.len() == 16, p.l[2] != 0, p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let m = hard_general_receipt(p.l);
        let r = m.ready(p);
        &&& p.run(fs, bytes, m.steps) == Turn::Go(r)
        &&& r.l.len() == 16 && r.l[1] == p.l[1] && r.l[2] == p.l[2]
        &&& match m.value {
            Some(v) => {
                &&& at(fs, r, 0) == Return
                &&& r.turn(fs, bytes) == Turn::Go(q)
                &&& q == leaves(p, v, p.paid + m.ticks)
                &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
            },
            None => {
                &&& q == r && r.pc == 208 && r.l[15] == first_one(p.l[2])
                &&& r.l[4] <= p.l[1] >> 1
            },
        }
    }),
{
    reveal(hard_middle_code);
    let first = hard_prefix(fs, bytes, p, neg);
    let a = hard_prefix_receipt(p.l);
    goes_walks(fs, bytes, p, a.steps, first);
    walks_run(fs, bytes, p, a.steps, first);
    if let Some(v) = a.value {
        let q = returned(fs, bytes, first, v);
        assert(first.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
        walks_goes(fs, bytes, p, a.steps, first, 1, q);
        walks_run(fs, bytes, p, a.steps + 1, q);
        return q;
    }
    let reduced = hard_reduction(fs, bytes, first);
    let r = reduction(first.l, 62);
    let n = 32 * r.rounds + 6;
    let next = hard_middle_from108(fs, bytes, neg, ones, reduced);
    let m = hard_middle_receipt(reduced.l, if reduced.l[4] < reduced.l[9] { 112 } else { 119 })
        .after(4, 7);
    p.chain(fs, bytes, a.steps, first, n);
    p.chain(fs, bytes, a.steps + n, reduced, m.steps);
    if m.value.is_some() {
        p.chain(fs, bytes, a.steps + n, reduced, m.steps + 1);
    }
    next
}

/// Take the ordinary selector path from the caller's real Call instruction.
/// A Return restores that caller.  A pending branch has the active 89 frame
/// and the exact inputs required by the group scan at PC208.
#[verifier::spinoff_prover]
pub(super) proof fn hard_general_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize,
    neg: usize, ones: usize, p: Plain, x: Words, sel: u64, a: u64, b: u64) -> (q: Plain)
    requires hard_middle_code(fs, hard, neg, ones), calls(fs, p, hard),
        sel != 61184 && sel != 32512, b != 0,
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(sel, Box::new(x)))))),
    ensures ({
        let m = hard_general_receipt(hard_slots(sel, a, b)).after(9, 17);
        let r = inner(p, hard, x, m.pc, match m.value { Some(v) => one(v), None => Words::Empty },
            m.slots, m.ticks);
        &&& p.run(fs, bytes, m.steps) == Turn::Go(r)
        &&& r.l.len() == 16 && r.l[1] == a && r.l[2] == b
        &&& match m.value {
            Some(v) => {
                &&& at(fs, r, 0) == Return
                &&& r.turn(fs, bytes) == Turn::Go(q)
                &&& q == gave(p, v, x, p.paid + m.ticks)
                &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
            },
            None => {
                &&& q == r && r.pc == 208 && r.l[15] == first_one(b)
                &&& r.l[4] <= a >> 1
            },
        }
    }),
{
    reveal(hard_middle_code);
    early_listed(fs, hard);
    let args = seq![sel, a, b];
    assert(top(p.x, 3) == Some((args, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= args);
    }
    let entry = enter(fs, bytes, p, x, hard, args, hard_slots(sel, a, b));
    let first = selector_test(fs, bytes, entry, 61184);
    let start = selector_test(fs, bytes, first, 32512);
    goes_on(fs, bytes, p, 1, entry, 4, first);
    goes_on(fs, bytes, p, 5, first, 4, start);
    goes_walks(fs, bytes, p, 9, start);
    walks_run(fs, bytes, p, 9, start);
    assert(start.depth + hard <= p.depth + p.id);
    let q = hard_general_from22(fs, bytes, neg, ones, start);
    let m = hard_general_receipt(start.l);
    p.chain(fs, bytes, 9, start, m.steps);
    if m.value.is_some() { p.chain(fs, bytes, 9, start, m.steps + 1); }
    q
}

/// The loop heads and exits of the audited suffix.
spec fn group_head(phase: int) -> usize {
    if phase == 0 { 217 } else if phase == 1 { 278 } else { 336 }
}

spec fn group_exit(phase: int) -> usize {
    if phase == 0 { 247 } else if phase == 1 { 306 } else { 364 }
}

spec fn group_bound_slot(phase: int) -> usize { if phase == 2 { 15 } else { 11 } }

spec fn group_stride(phase: int) -> u64 { if phase == 2 { 4 } else { 2 } }

spec fn group_pair_b(b: u64) -> u64 { (b & 2147483647).wrapping_mul(4294967297) }

spec fn group_copies(p: u64, phase: int) -> u64 {
    if phase == 1 { p.wrapping_mul(2147483649) & 4611686016279904255 }
    else { single_missing::packed_pair(p) }
}

spec fn group_keep(w: u64, d: u64, phase: int) -> u64 {
    let mask = if phase == 1 { 9223372039002259456u64 } else { 9223512776490647552u64 };
    (w | mask).wrapping_sub(d) & w
}

spec fn wide_bits(p: u64, b: u64) -> u64 { p & p.wrapping_sub(b) }

spec fn group_round_slots(l: Seq<u64>, phase: int) -> Seq<u64> {
    let p = l[4];
    let s = if phase == 0 {
        let h = p >> 1;
        l.update(5, h).update(7, (wide_bits(p, l[2]) | wide_bits(h, l[2])) | l[7])
    } else {
        let w = group_copies(p, phase);
        l.update(13, w).update(14, l[14] | group_keep(w, l[12], phase))
    };
    s.update(4, p >> group_stride(phase))
}

#[verifier::opaque]
spec fn group_pass(l: Seq<u64>, phase: int, k: nat) -> Reduction
    decreases k,
{
    if k == 0 || l[4] < l[group_bound_slot(phase) as int] {
        Reduction { slots: l, rounds: 0 }
    } else {
        let r = group_pass(group_round_slots(l, phase), phase, (k - 1) as nat);
        Reduction { rounds: 1 + r.rounds, ..r }
    }
}

#[verifier::spinoff_prover]
proof fn wide_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize, ones: usize) -> (q: Plain)
    requires group_code(fs, p.id, neg, ones), p.pc == 224, p.l.len() == 16, p.x == Words::Empty,
    ensures goes(fs, bytes, p, 23, q),
        q == (Plain { pc: 217, l: group_round_slots(p.l, 0), paid: p.paid + 46, ..p }),
{
    reveal(group_code);
    let a = kept_by(fs, bytes, p, 4, 1, 6, 5);
    let v = wide_bits(p.l[4], p.l[2]);
    let b = moved(a, 5, one(v), a.l, 11);
    assert(goes(fs, bytes, a, 5, b)) by { reveal_with_fuel(goes, 6); }
    let w = wide_bits(a.l[5], a.l[2]);
    let c = moved(b, 5, Words::Put(w, Box::new(one(v))), b.l, 11);
    assert(goes(fs, bytes, b, 5, c)) by { reveal_with_fuel(goes, 6); }
    let d = moved(c, 4, Words::Empty, c.l.update(7, (v | w) | p.l[7]), 10);
    assert(goes(fs, bytes, c, 4, d)) by { reveal_with_fuel(goes, 5); }
    let e = kept_by(fs, bytes, d, 4, 2, 6, 4);
    let q = repeat(fs, bytes, e, 217);
    goes_on(fs, bytes, p, 4, a, 5, b);
    goes_on(fs, bytes, p, 9, b, 5, c);
    goes_on(fs, bytes, p, 14, c, 4, d);
    goes_on(fs, bytes, p, 18, d, 4, e);
    goes_on(fs, bytes, p, 22, e, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn packed_group_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    neg: usize, ones: usize, phase: int) -> (q: Plain)
    requires group_code(fs, p.id, neg, ones), phase == 1 || phase == 2,
        p.pc == group_head(phase) + 7, p.l.len() == 16, p.x == Words::Empty,
    ensures goes(fs, bytes, p, 21, q),
        q == (Plain { pc: group_head(phase), l: group_round_slots(p.l, phase),
            paid: p.paid + 41, ..p }),
{
    reveal(group_code);
    let v = group_copies(p.l[4], phase);
    let a = if phase == 1 {
        packed(fs, bytes, p, 4, 2147483649, 2, 4611686016279904255, 7, 13)
    } else {
        packed(fs, bytes, p, 4, 35185445863425, 2, 1152675210780966911, 7, 13)
    };
    let guard = if phase == 1 { 9223372039002259456u64 } else { 9223512776490647552u64 };
    let b = moved(a, 4, Words::Put(v | guard, Box::new(one(p.l[14]))), a.l, 7);
    assert(goes(fs, bytes, a, 4, b)) by { reveal_with_fuel(goes, 5); }
    let e = one(p.l[14]);
    let c = with_local(fs, bytes, b, v | guard, e, 12, 1);
    let d = with_local(fs, bytes, c, (v | guard).wrapping_sub(p.l[12]), e, 13, 7);
    let f = combine(fs, bytes, d, 8, p.l[14], group_keep(v, p.l[12], phase), Words::Empty);
    let g = store(fs, bytes, f, 14, p.l[14] | group_keep(v, p.l[12], phase), Words::Empty);
    let s = kept_by(fs, bytes, g, 4, group_stride(phase), 6, 4);
    let q = repeat(fs, bytes, s, group_head(phase));
    goes_on(fs, bytes, p, 6, a, 4, b);
    goes_on(fs, bytes, p, 10, b, 2, c);
    goes_on(fs, bytes, p, 12, c, 2, d);
    goes_on(fs, bytes, p, 14, d, 1, f);
    goes_on(fs, bytes, p, 15, f, 1, g);
    goes_on(fs, bytes, p, 16, g, 4, s);
    goes_on(fs, bytes, p, 20, s, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn group_scan_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    neg: usize, ones: usize, phase: int) -> (q: Plain)
    requires group_code(fs, p.id, neg, ones), 0 <= phase <= 2,
        p.pc == group_head(phase), p.l.len() == 16, p.x == Words::Empty,
    ensures ({
        let stop = p.l[4] < p.l[group_bound_slot(phase) as int];
        &&& goes(fs, bytes, p, if stop { 6nat } else { 5nat }, q)
        &&& q == (Plain { pc: if stop { group_exit(phase) } else { (p.pc + 7) as usize },
            paid: p.paid + 8, ..p })
    }),
{
    reveal(group_code);
    if phase == 0 { head_below(fs, bytes, p, 4, 11, 247) }
    else if phase == 1 { head_below(fs, bytes, p, 4, 11, 306) }
    else { head_below(fs, bytes, p, 4, 15, 364) }
}

proof fn group_shift_bound(v: u64, next: u64, phase: int, k: nat)
    requires 0 <= phase <= 2, 0 < k <= if phase == 2 { 4nat } else { 16nat },
        next == v >> group_stride(phase),
    ensures next >> (((k - 1) as nat * group_stride(phase)) as u64)
        == v >> ((k * group_stride(phase)) as u64),
{
    let j = (k - 1) as nat;
    let h = (j * group_stride(phase)) as u64;
    let n = (k * group_stride(phase)) as u64;
    if phase == 2 {
        assert(next >> h == v >> n) by (bit_vector) requires next == v >> 4, n == h + 4, n <= 16;
    } else {
        assert(next >> h == v >> n) by (bit_vector) requires next == v >> 2, n == h + 2, n <= 32;
    }
}

#[verifier::spinoff_prover]
proof fn group_scan(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    neg: usize, ones: usize, phase: int, k: nat) -> (q: Plain)
    requires group_code(fs, p.id, neg, ones), 0 <= phase <= 2,
        p.pc == group_head(phase), p.l.len() == 16, p.x == Words::Empty,
        k <= if phase == 2 { 4nat } else { 16nat }, p.l[4] >> ((k * group_stride(phase)) as u64)
            < p.l[group_bound_slot(phase) as int],
    ensures ({
        let r = group_pass(p.l, phase, k);
        let steps = if phase == 0 { 28nat } else { 26nat };
        let ticks = if phase == 0 { 54int } else { 49int };
        &&& goes(fs, bytes, p, steps * r.rounds + 6, q)
        &&& q == (Plain { pc: group_exit(phase), l: r.slots, paid: p.paid + ticks * r.rounds + 8, ..p })
        &&& q.l.len() == 16 && q.l[4] < q.l[group_bound_slot(phase) as int]
        &&& q.l[group_bound_slot(phase) as int] == p.l[group_bound_slot(phase) as int]
        &&& q.l[1] == p.l[1] && q.l[2] == p.l[2] && q.l[15] == p.l[15] && r.rounds <= k
    }),
    decreases k,
{
    reveal(group_pass);
    let slot = group_bound_slot(phase);
    let a = group_scan_guard(fs, bytes, p, neg, ones, phase);
    let v = p.l[4];
    let lim = p.l[slot as int];
    if v < lim { return a; }
    assert(k > 0) by { assert(v >> 0 == v) by (bit_vector); }
    let b = if phase == 0 { wide_round(fs, bytes, a, neg, ones) }
        else { packed_group_round(fs, bytes, a, neg, ones, phase) };
    let j = (k - 1) as nat;
    group_shift_bound(v, b.l[4], phase, k);
    let q = group_scan(fs, bytes, b, neg, ones, phase, j);
    let body = if phase == 0 { 23nat } else { 21nat };
    let steps = if phase == 0 { 28nat } else { 26nat };
    let tail = steps * group_pass(b.l, phase, j).rounds + 6;
    goes_on(fs, bytes, a, body, b, tail, q);
    goes_on(fs, bytes, p, 5, a, body + tail, q);
    q
}

spec fn group_fold_pair(l: Seq<u64>) -> Seq<u64> {
    let y = l[14];
    l.update(7, l[7] | ((y & 2147483647) | (y >> 32)))
}

spec fn group_fold_four(l: Seq<u64>) -> Seq<u64> {
    let y = l[14] | (l[14] >> 32);
    l.update(14, y).update(7, l[7] | ((y | (y >> 16)) & 32767))
}

spec fn group_narrow(l: Seq<u64>) -> Middle {
    let start = l.update(12, single_missing::packed_b(l[2])).update(14, 0);
    let r = group_pass(start, 2, 4);
    let out = group_fold_four(r.slots);
    middle_ones(out, out[0], 385).after(34 + 26 * r.rounds, 60int + 49 * r.rounds)
}

spec fn group_paired(l: Seq<u64>) -> Middle {
    let raise = l[15] < 32768;
    let limit = if raise { 32768 } else { l[15] };
    let start = l.update(11, limit).update(12, group_pair_b(l[2]));
    let r = group_pass(start, 1, 8);
    let out = group_fold_pair(r.slots);
    let n = (32 + when(raise, 3)) as nat + 26 * r.rounds;
    let t = 58 + when(raise, 2) + 49 * r.rounds;
    if out[4] < out[15] {
        middle_ones(out, out[0], 325).after(n + 4, t + 4)
    } else {
        group_narrow(out).after(n + 1, t)
    }
}

spec fn group_after_wide(l: Seq<u64>) -> Middle {
    if l[4] < l[15] {
        middle_ones(l, l[0], 256).after(8, 11)
    } else if l[4] < 32768 {
        group_narrow(l).after(13, 21)
    } else {
        group_paired(l).after(13, 21)
    }
}

/// The actual cut before a last Return or Finish.
pub(super) closed spec fn hard_group_receipt(l: Seq<u64>) -> Middle {
    let a = l.update(11, hard_group_limit(l));
    let r = group_pass(a, 0, 16);
    let raise = l[15] < 2147483648;
    group_after_wide(r.slots).after(
        (12 + when(raise, 3)) as nat + 28 * r.rounds, 17 + when(raise, 2) + 54 * r.rounds)
}

#[verifier::spinoff_prover]
proof fn group_load_ones(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires group_code(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        0 <= p.depth, p.depth + p.id < 128, p.l.len() == 16, p.x == Words::Empty,
        p.pc == 251 || p.pc == 320 || p.pc == 380,
    ensures ({
        let m = middle_ones(p.l, p.l[0], (p.pc + 5) as usize).after(4, 4);
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    reveal(group_code);
    let s = p.l[0];
    let a = load(fs, bytes, p, 0);
    let b = load(fs, bytes, a, 2);
    let c = load(fs, bytes, b, 7);
    let q = load(fs, bytes, c, 8);
    goes_on(fs, bytes, p, 1, a, 1, b);
    goes_on(fs, bytes, p, 2, b, 1, c);
    goes_on(fs, bytes, p, 3, c, 1, q);
    middle_accumulate(fs, bytes, ones, q, s, (p.pc + 5) as usize);
    middle_chain(fs, bytes, p, 4, 4, q, middle_ones(p.l, s, (p.pc + 5) as usize));
}

#[verifier::spinoff_prover]
proof fn group_narrow_fold(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    -> (q: Plain)
    requires group_code(fs, p.id, neg, ones), p.pc == 364, p.l.len() == 16, p.x == Words::Empty,
    ensures q == moved(p, 16, Words::Empty, group_fold_four(p.l), 34),
        goes(fs, bytes, p, 16, q),
{
    reveal(group_code);
    let y = p.l[14] | (p.l[14] >> 32);
    let hi = moved(p, 6, Words::Empty, p.l.update(14, y), 12);
    assert(goes(fs, bytes, p, 6, hi)) by { reveal_with_fuel(goes, 7); }
    let a = load(fs, bytes, hi, 7);
    let b = load(fs, bytes, a, 14);
    let c = binary_by(fs, bytes, b, 14, 16, 6);
    let d = combine(fs, bytes, c, 8, y, y >> 16, one(p.l[7]));
    let fold = (y | (y >> 16)) & 32767;
    let e = moved(d, 2, Words::Put(fold, Box::new(one(p.l[7]))), d.l, 5);
    assert(goes(fs, bytes, d, 2, e)) by { reveal_with_fuel(goes, 3); }
    let f = combine(fs, bytes, e, 8, p.l[7], fold, Words::Empty);
    let q = store(fs, bytes, f, 7, p.l[7] | fold, Words::Empty);
    goes_on(fs, bytes, p, 6, hi, 1, a);
    goes_on(fs, bytes, p, 7, a, 1, b);
    goes_on(fs, bytes, p, 8, b, 3, c);
    goes_on(fs, bytes, p, 11, c, 1, d);
    goes_on(fs, bytes, p, 12, d, 2, e);
    goes_on(fs, bytes, p, 14, e, 1, f);
    goes_on(fs, bytes, p, 15, f, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn group_walk_narrow(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires group_code(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        0 <= p.depth, p.depth + p.id < 128, p.l.len() == 16, p.x == Words::Empty,
        p.pc == 328, p.l[4] < 32768, p.l[15] != 0,
    ensures ({
        let m = group_narrow(p.l);
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    reveal(group_code);
    let a = packed(fs, bytes, p, 2, 32767, 7, 281479271743489, 2, 12);
    let b = moved(a, 2, Words::Empty, a.l.update(14, 0), 2);
    assert(goes(fs, bytes, a, 2, b)) by { reveal_with_fuel(goes, 3); }
    assert(b.l == p.l.update(12, single_missing::packed_b(p.l[2])).update(14, 0));
    goes_on(fs, bytes, p, 6, a, 2, b);
    let v = b.l[4];
    assert(v >> 16 == 0) by (bit_vector) requires v < 32768;
    let out = group_scan(fs, bytes, b, neg, ones, 2, 4);
    let rounds = group_pass(b.l, 2, 4).rounds;
    let ready = group_narrow_fold(fs, bytes, neg, ones, out);
    let n = 14 + 26 * rounds;
    goes_on(fs, bytes, p, 8, b, 26 * rounds + 6, out);
    goes_on(fs, bytes, p, n, out, 16, ready);
    group_load_ones(fs, bytes, neg, ones, ready);
    middle_chain(fs, bytes, p, n + 16, 56int + 49 * rounds, ready,
        middle_ones(ready.l, ready.l[0], 385).after(4, 4));
}

#[verifier::spinoff_prover]
proof fn group_walk_pair(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires group_code(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        0 <= p.depth, p.depth + p.id < 128, p.l.len() == 16, p.x == Words::Empty,
        p.pc == 263, p.l[4] < 2147483648, p.l[15] != 0,
    ensures ({
        let m = group_paired(p.l);
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    reveal(group_code);
    let stop = p.l[15];
    let a = load(fs, bytes, p, 15);
    let b = store(fs, bytes, a, 11, stop, Words::Empty);
    let c = binary_by(fs, bytes, b, 15, 32768, 11);
    let d = branch(fs, bytes, c, 272, bit(stop < 32768), Words::Empty);
    goes_on(fs, bytes, p, 1, a, 1, b);
    goes_on(fs, bytes, p, 2, b, 3, c);
    goes_on(fs, bytes, p, 5, c, 1, d);
    let raised = stop < 32768;
    let start = if raised {
        let e = literal(fs, bytes, d, 32768);
        let f = store(fs, bytes, e, 11, 32768, Words::Empty);
        let q = close(fs, bytes, f);
        assert(q.l =~= p.l.update(11, 32768));
        goes_on(fs, bytes, d, 1, e, 1, f);
        goes_on(fs, bytes, d, 2, f, 1, q);
        goes_on(fs, bytes, p, 6, d, 3, q);
        q
    } else { d };
    let n0 = (6 + when(raised, 3)) as nat;
    let entry = packed(fs, bytes, start, 2, 2147483647, 7, 4294967297, 2, 12);
    assert(entry.l == p.l.update(11, if raised { 32768u64 } else { stop })
        .update(12, group_pair_b(p.l[2])));
    goes_on(fs, bytes, p, n0, start, 6, entry);
    let v = entry.l[4];
    assert(v >> 16 < 32768) by (bit_vector) requires v < 2147483648;
    let out = group_scan(fs, bytes, entry, neg, ones, 1, 8);
    let rounds = group_pass(entry.l, 1, 8).rounds;
    let n = n0 + 12 + 26 * rounds;
    goes_on(fs, bytes, p, n0 + 6, entry, 26 * rounds + 6, out);

    let low = out.l[14] & 2147483647;
    let low_stack = Words::Put(low, Box::new(one(out.l[7])));
    let f = moved(out, 4, low_stack, out.l, 7);
    assert(goes(fs, bytes, out, 4, f)) by { reveal_with_fuel(goes, 5); }
    let g = binary_by(fs, bytes, f, 14, 32, 6);
    let h = combine(fs, bytes, g, 8, low, out.l[14] >> 32, one(out.l[7]));
    let i = combine(fs, bytes, h, 8, out.l[7], low | (out.l[14] >> 32), Words::Empty);
    let fold = store(fs, bytes, i, 7, group_fold_pair(out.l)[7], Words::Empty);
    assert(fold.l == group_fold_pair(out.l));
    goes_on(fs, bytes, p, n, out, 4, f);
    goes_on(fs, bytes, p, n + 4, f, 3, g);
    goes_on(fs, bytes, p, n + 7, g, 1, h);
    goes_on(fs, bytes, p, n + 8, h, 1, i);
    goes_on(fs, bytes, p, n + 9, i, 1, fold);
    let cmp = binary_of(fs, bytes, fold, 4, 15, 11);
    let early = fold.l[4] < stop;
    let next = branch(fs, bytes, cmp, 327, bit(early), Words::Empty);
    goes_on(fs, bytes, p, n + 10, fold, 3, cmp);
    goes_on(fs, bytes, p, n + 13, cmp, 1, next);
    let t = 58 + when(raised, 2) + 49 * rounds;
    if early {
        group_load_ones(fs, bytes, neg, ones, next);
        middle_chain(fs, bytes, p, n + 14, t, next,
            middle_ones(next.l, next.l[0], 325).after(4, 4));
    } else {
        let q = close(fs, bytes, next);
        goes_on(fs, bytes, p, n + 14, next, 1, q);
        group_walk_narrow(fs, bytes, neg, ones, q);
        middle_chain(fs, bytes, p, n + 15, t, q, group_narrow(q.l));
    }
}

#[verifier::spinoff_prover]
proof fn group_wide_end(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    requires group_code(fs, p.id, neg, ones), ones_code(fs, ones), ones < p.id,
        neg_code(fs, neg), neg < p.id, 0 <= p.depth, p.depth + p.id < 128,
        p.l.len() == 16, p.x == Words::Empty, p.pc == 247,
        p.l[15] != 0, p.l[4] < hard_group_limit(p.l),
    ensures ({
        let m = group_after_wide(p.l);
        walks(fs, bytes, p, m.steps, m.ready(p))
    }),
{
    reveal(group_code);
    let v = p.l[4];
    let s = v < p.l[15];
    let a = binary_of(fs, bytes, p, 4, 15, 11);
    let b = branch(fs, bytes, a, 258, bit(s), Words::Empty);
    goes_on(fs, bytes, p, 3, a, 1, b);
    if s {
        group_load_ones(fs, bytes, neg, ones, b);
        middle_chain(fs, bytes, p, 4, 7, b, middle_ones(b.l, b.l[0], 256).after(4, 4));
        return;
    }
    let c = binary_by(fs, bytes, b, 4, 32768, 11);
    let hit = v < 32768;
    neg_goes(fs, bytes, neg, c, Words::Empty, bit(hit));
    let d = gave(c, bit(!hit), Words::Empty, c.paid + 7);
    assert(bit(bit(hit) == 0) == bit(!hit));
    let q = branch(fs, bytes, d, 328, bit(!hit), Words::Empty);
    goes_on(fs, bytes, p, 4, b, 3, c);
    goes_on(fs, bytes, p, 7, c, 5, d);
    goes_on(fs, bytes, p, 12, d, 1, q);
    if hit {
        group_walk_narrow(fs, bytes, neg, ones, q);
        middle_chain(fs, bytes, p, 13, 21, q, group_narrow(q.l));
    } else {
        group_walk_pair(fs, bytes, neg, ones, q);
        middle_chain(fs, bytes, p, 13, 21, q, group_paired(q.l));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn hard_group(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize, p: Plain)
    -> (q: Plain)
    requires hard_middle_code(fs, p.id, neg, ones), p.pc == 208, p.x == Words::Empty,
        p.l.len() == 16, 0 <= p.depth, p.depth + p.id < 128, p.rest is Above,
        p.l[4] < 9223372036854775808, p.l[15] != 0,
    ensures ({
        let m = hard_group_receipt(p.l);
        let r = m.ready(p);
        &&& m.value.is_some() && (m.pc == 256 || m.pc == 325 || m.pc == 385)
        &&& at(fs, r, 0) == (if m.pc == 385 { Finish } else { Return })
        &&& p.run(fs, bytes, m.steps) == Turn::Go(r)
        &&& r.turn(fs, bytes) == Turn::Go(q)
        &&& q == leaves(p, m.value.unwrap(), p.paid + m.ticks)
        &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
    }),
{
    reveal(hard_middle_code);
    reveal(group_code);
    let head = hard_group_setup(fs, bytes, p);
    let v = head.l[4];
    assert(v >> 32 < 2147483648) by (bit_vector) requires v < 9223372036854775808;
    let wide = group_scan(fs, bytes, head, neg, ones, 0, 16);
    let r = group_pass(head.l, 0, 16);
    let n = (12 + when(p.l[15] < 2147483648, 3)) as nat + 28 * r.rounds;
    let t = 17 + when(p.l[15] < 2147483648, 2) + 54 * r.rounds;
    goes_on(fs, bytes, p, (6 + when(p.l[15] < 2147483648, 3)) as nat,
        head, 28 * r.rounds + 6, wide);
    group_wide_end(fs, bytes, neg, ones, wide);
    middle_chain(fs, bytes, p, n, t, wide, group_after_wide(wide.l));
    let m = hard_group_receipt(p.l);
    let end = m.ready(p);
    walks_run(fs, bytes, p, m.steps, end);
    assert(at(fs, end, 0) == if m.pc == 385 { Finish } else { Return });
    let q = leaves(p, m.value.unwrap(), p.paid + m.ticks);
    assert(end.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    p.chain(fs, bytes, m.steps, end, 1);
    q
}

/// The rest of the normal call uses the PC208 snapshot from that same call.
pub(super) closed spec fn hard_normal_receipt(sel: u64, a: u64, b: u64) -> Middle {
    let m = hard_general_receipt(hard_slots(sel, a, b)).after(9, 17);
    if m.value.is_some() { m }
    else { hard_group_receipt(m.slots).after(m.steps, m.ticks) }
}

#[verifier::spinoff_prover]
proof fn hard_close_normal(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, neg: usize, ones: usize,
    p: Plain, x: Words, m: Middle, start: Plain) -> (q: Plain)
    requires hard_middle_code(fs, hard, neg, ones), calls(fs, p, hard),
        m.value.is_none() && m.pc == 208, m.slots.len() == 16,
        m.slots[4] < 9223372036854775808 && m.slots[15] != 0,
        start == inner(p, hard, x, 208, Words::Empty, m.slots, m.ticks),
        p.run(fs, bytes, m.steps) == Turn::Go(start),
    ensures ({
        let f = hard_group_receipt(m.slots).after(m.steps, m.ticks);
        let cut = inner(p, hard, x, f.pc, one(f.value.unwrap()), f.slots, f.ticks);
        &&& f.value.is_some() && (f.pc == 256 || f.pc == 325 || f.pc == 385)
        &&& at(fs, cut, 0) == (if f.pc == 385 { Finish } else { Return })
        &&& p.run(fs, bytes, f.steps) == Turn::Go(cut)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q == gave(p, f.value.unwrap(), x, p.paid + f.ticks)
        &&& p.run(fs, bytes, f.steps + 1) == Turn::Go(q)
    }),
{
    let q = hard_group(fs, bytes, neg, ones, start);
    let f = hard_group_receipt(start.l);
    p.chain(fs, bytes, m.steps, start, f.steps);
    p.chain(fs, bytes, m.steps, start, f.steps + 1);
    q
}

/// Exact successful normal call, with every reachable terminator retained.
#[verifier::spinoff_prover]
pub(super) proof fn hard_normal_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize,
    neg: usize, ones: usize, p: Plain, x: Words, sel: u64, a: u64, b: u64) -> (q: Plain)
    requires hard_middle_code(fs, hard, neg, ones), calls(fs, p, hard),
        sel != 61184 && sel != 32512, b != 0,
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(sel, Box::new(x)))))),
    ensures ({
        let m = hard_normal_receipt(sel, a, b);
        let cut = inner(p, hard, x, m.pc, one(m.value.unwrap()), m.slots, m.ticks);
        &&& m.value.is_some()
        &&& at(fs, cut, 0) == (if m.pc == 385 { Finish } else { Return })
        &&& p.run(fs, bytes, m.steps) == Turn::Go(cut)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q == gave(p, m.value.unwrap(), x, p.paid + m.ticks)
        &&& p.run(fs, bytes, m.steps + 1) == Turn::Go(q)
    }),
{
    let q = hard_general_call(fs, bytes, hard, neg, ones, p, x, sel, a, b);
    let m = hard_general_receipt(hard_slots(sel, a, b)).after(9, 17);
    if m.value.is_some() { return q; }
    let v = m.slots[4];
    let stop = m.slots[15];
    assert(v < 9223372036854775808 && stop != 0) by (bit_vector)
        requires v <= a >> 1, stop == first_one(b), b != 0;
    hard_close_normal(fs, bytes, hard, neg, ones, p, x, m, q)
}

/// The receipt starts at 90's Call at PC156 and includes 89's terminator.
pub(super) closed spec fn trial_hard_receipt(sel: u64, a: u64, b: u64) -> Scan {
    if sel == 61184 {
        let s = zero_body(a, b);
        Scan { value: sel | s.value, steps: 11 + s.steps, ticks: 19int + s.ticks }
    } else if sel == 32512 {
        let s = last_body(a, b);
        Scan { value: sel | s.value, steps: 15 + s.steps, ticks: 26int + s.ticks }
    } else {
        let s = hard_normal_receipt(sel, a, b);
        Scan { value: s.value.unwrap(), steps: 1 + s.steps, ticks: s.ticks }
    }
}

/// The current y in local slot 1 is the word tested by not at PC134.
/// A zero word breaks to PC174 without preparing any call arguments.
#[verifier::spinoff_prover]
proof fn trial_y_guard(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires proper_scan_code(fs, p.id, neg), p.pc == 132, p.x == Words::Empty,
        p.l.len() == 14, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let zero = p.l[1] == 0;
        &&& goes(fs, bytes, p, if zero { 9nat } else { 8nat }, q)
        &&& q == (Plain { pc: if zero { 174 } else { 138 }, paid: p.paid + 10, ..p })
    }),
{
    reveal(proper_scan_code);
    let head = stepped(fs, bytes, p);
    let arg = load(fs, bytes, head, 1);
    let test = bit(p.l[1] == 0);
    neg_goes(fs, bytes, neg, arg, Words::Empty, p.l[1]);
    let after = gave(arg, test, Words::Empty, arg.paid + 7);
    let next = branch(fs, bytes, after, 138, test, Words::Empty);
    goes_on(fs, bytes, p, 1, head, 1, arg);
    goes_on(fs, bytes, p, 2, arg, 5, after);
    goes_on(fs, bytes, p, 7, after, 1, next);
    if p.l[1] != 0 { return next; }
    let q = stepped(fs, bytes, next);
    goes_on(fs, bytes, p, 8, next, 1, q);
    q
}

pub(super) open spec fn trial_arguments(l: Seq<u64>, slots: bool) -> Words {
    let args = Words::Put(l[1], Box::new(Words::Put(l[0], Box::new(one(l[8])))));
    if slots { Words::Put(l[9], Box::new(args)) } else { args }
}

/// Execute the count comparison and the actual loads for the selected call.
#[verifier::spinoff_prover]
proof fn trial_prepare(fs: Seq<Function>, bytes: Seq<u8>, slots: usize, hard: usize, p: Plain)
    -> (q: Plain)
    requires trial_dispatch_code(fs, p.id, slots, hard), p.pc == 138,
        p.x == Words::Empty, p.l.len() == 14, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let short = p.l[2] < 4;
        &&& goes(fs, bytes, p, if short { 8nat } else { 7nat }, q)
        &&& q == (Plain { pc: if short { 146 } else { 156 }, x: trial_arguments(p.l, short),
            paid: p.paid + if short { 11int } else { 10int }, ..p })
        &&& calls(fs, q, if short { slots } else { hard })
    }),
{
    reveal(trial_dispatch_code);
    let short = p.l[2] < 4;
    let cmp = binary_by(fs, bytes, p, 2, 4, 11);
    let start = branch(fs, bytes, cmp, 153, bit(short), Words::Empty);
    goes_on(fs, bytes, p, 3, cmp, 1, start);
    let sel = load(fs, bytes, start, 8);
    let x = load(fs, bytes, sel, 0);
    let y = load(fs, bytes, x, 1);
    goes_on(fs, bytes, p, 4, start, 1, sel);
    goes_on(fs, bytes, p, 5, sel, 1, x);
    goes_on(fs, bytes, p, 6, x, 1, y);
    if !short { return y; }
    let q = load(fs, bytes, y, 9);
    goes_on(fs, bytes, p, 7, y, 1, q);
    q
}

/// Consume the matching 89 terminator, then execute 90's Set8 and End.
#[verifier::spinoff_prover]
proof fn trial_store_hard(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize,
    slots: usize, hard: usize, p: Plain) -> (q: Plain)
    requires trial_dispatch_code(fs, p.id, slots, hard), hard_middle_code(fs, hard, neg, ones),
        p.pc == 156, p.l.len() == 14, p.x == trial_arguments(p.l, false),
        p.l[1] != 0, calls(fs, p, hard),
    ensures ({
        let r = trial_hard_receipt(p.l[8], p.l[0], p.l[1]);
        &&& p.run(fs, bytes, r.steps) == Turn::Go(gave(p, r.value, Words::Empty, p.paid + r.ticks))
        &&& p.run(fs, bytes, r.steps + 2) == Turn::Go(q)
        &&& q == (Plain { pc: 159, x: Words::Empty, l: p.l.update(8, r.value),
            paid: p.paid + r.ticks + 1, ..p })
    }),
{
    reveal(trial_dispatch_code);
    let (sel, a, b) = (p.l[8], p.l[0], p.l[1]);
    if sel == 61184 || sel == 32512 {
        hard_early_call(fs, bytes, hard, p, Words::Empty, sel, a, b);
    } else {
        hard_normal_call(fs, bytes, hard, neg, ones, p, Words::Empty, sel, a, b);
    }
    let r = trial_hard_receipt(sel, a, b);
    let resumed = gave(p, r.value, Words::Empty, p.paid + r.ticks);
    let saved = store(fs, bytes, resumed, 8, r.value, Words::Empty);
    let q = close(fs, bytes, saved);
    goes_on(fs, bytes, resumed, 1, saved, 1, q);
    goes_walks(fs, bytes, resumed, 2, q);
    walks_run(fs, bytes, resumed, 2, q);
    p.chain(fs, bytes, r.steps, resumed, 2);
    q
}

/// One dispatcher visit of the actual 90 frame. The hard arm consumes the
/// returned word at PC157. The slots arm exposes its real call at PC146.
#[verifier::spinoff_prover]
pub(super) proof fn trial_dispatch_visit(fs: Seq<Function>, bytes: Seq<u8>, ops: Seq<(&str, usize, usize)>,
    clock: usize, neg: usize, word: usize, trial: usize, guard: usize, inc: usize,
    reader: usize, board: usize, p: Plain) -> (q: Plain)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == trial, p.pc == 132,
        p.x == Words::Empty, p.l.len() == 14, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        if p.l[1] == 0 {
            &&& p.run(fs, bytes, 9) == Turn::Go(q)
            &&& q == (Plain { pc: 174, paid: p.paid + 10, ..p })
        } else if p.l[2] < 4 {
            &&& p.run(fs, bytes, 16) == Turn::Go(q)
            &&& q == (Plain { pc: 146, x: trial_arguments(p.l, true), paid: p.paid + 21, ..p })
            &&& calls(fs, q, slots_at(fs, trial))
        } else {
            let r = trial_hard_receipt(p.l[8], p.l[0], p.l[1]);
            let call = Plain { pc: 156, x: trial_arguments(p.l, false), paid: p.paid + 20, ..p };
            let resumed = gave(call, r.value, Words::Empty, call.paid + r.ticks);
            &&& p.run(fs, bytes, 15) == Turn::Go(call)
            &&& calls(fs, call, hard_at(fs, trial))
            &&& p.run(fs, bytes, 15 + r.steps) == Turn::Go(resumed)
            &&& p.run(fs, bytes, 17 + r.steps) == Turn::Go(q)
            &&& q == (Plain { pc: 159, l: p.l.update(8, r.value), paid: p.paid + 21 + r.ticks, ..p })
        }
    }),
{
    reveal(clock_graph);
    reveal(trial_graph);
    let start = trial_y_guard(fs, bytes, neg, p);
    if p.l[1] == 0 {
        goes_walks(fs, bytes, p, 9, start);
        walks_run(fs, bytes, p, 9, start);
        return start;
    }
    let hard = hard_at(fs, trial);
    let slots = slots_at(fs, trial);
    let call = trial_prepare(fs, bytes, slots, hard, start);
    if p.l[2] < 4 {
        goes_on(fs, bytes, p, 8, start, 8, call);
        goes_walks(fs, bytes, p, 16, call);
        walks_run(fs, bytes, p, 16, call);
        return call;
    }
    goes_on(fs, bytes, p, 8, start, 7, call);
    goes_walks(fs, bytes, p, 15, call);
    walks_run(fs, bytes, p, 15, call);
    hard_middle_audited(fs, ops, clock, neg, word, trial, guard, inc, reader, board);
    let q = trial_store_hard(fs, bytes, neg, ones_at(fs, trial), slots, hard, call);
    let r = trial_hard_receipt(p.l[8], p.l[0], p.l[1]);
    p.chain(fs, bytes, 15, call, r.steps);
    p.chain(fs, bytes, 15, call, r.steps + 2);
    q
}

/// Consume the short branch's Call result at PC147, advance its position,
/// and take the Else edge to the same PC159 used by the hard branch.
#[verifier::spinoff_prover]
pub(super) proof fn trial_save_slots(fs: Seq<Function>, bytes: Seq<u8>, slots: usize, hard: usize,
    p: Plain, value: u64) -> (q: Plain)
    requires trial_dispatch_code(fs, p.id, slots, hard),
        p.pc == 147, p.x == one(value), p.l.len() == 14,
    ensures goes(fs, bytes, p, 6, q),
        q == (Plain { pc: 159, x: Words::Empty,
            l: p.l.update(8, value).update(9, p.l[9].wrapping_add(1)), paid: p.paid + 8, ..p }),
{
    reveal(trial_dispatch_code);
    let saved = store(fs, bytes, p, 8, value, Words::Empty);
    let bumped = kept_by(fs, bytes, saved, 9, 1, 0, 9);
    let q = stepped(fs, bytes, bumped);
    goes_on(fs, bytes, p, 1, saved, 4, bumped);
    goes_on(fs, bytes, p, 5, bumped, 1, q);
    q
}

/// Splice a separately proved 84 Call receipt into the short arm from PC146.
/// Its exact result is consumed by the parent before taking the Else edge.
pub(super) proof fn trial_slots_after_call(fs: Seq<Function>, bytes: Seq<u8>, slots: usize, hard: usize,
    p: Plain, r: Scan) -> (q: Plain)
    requires trial_dispatch_code(fs, p.id, slots, hard), calls(fs, p, slots),
        p.pc == 146, p.l.len() == 14, p.x == trial_arguments(p.l, true),
        p.run(fs, bytes, r.steps) == Turn::Go(gave(p, r.value, Words::Empty, p.paid + r.ticks)),
    ensures p.run(fs, bytes, r.steps + 6) == Turn::Go(q),
        p.safe(fs, bytes, r.steps) ==> p.safe(fs, bytes, r.steps + 6),
        q == (Plain { pc: 159, x: Words::Empty,
            l: p.l.update(8, r.value).update(9, p.l[9].wrapping_add(1)),
            paid: p.paid + r.ticks + 8, ..p }),
{
    let resumed = gave(p, r.value, Words::Empty, p.paid + r.ticks);
    let q = trial_save_slots(fs, bytes, slots, hard, resumed, r.value);
    goes_walks(fs, bytes, resumed, 6, q);
    walks_run(fs, bytes, resumed, 6, q);
    p.chain(fs, bytes, r.steps, resumed, 6);
    if p.safe(fs, bytes, r.steps) {
        safe_chain(fs, bytes, p, r.steps, resumed, 6);
    }
    q
}

spec fn trial_remainder_slots(l: Seq<u64>) -> Seq<u64> {
    let r = (l[0] % l[1]) as u64;
    l.update(5, r).update(0, l[1]).update(1, r)
}

/// PC165 through the actual loop back-edge. The unchanged divisor was
/// checked at PC134, and the next divisor is the strictly smaller remainder.
#[verifier::spinoff_prover]
proof fn trial_advance(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires proper_scan_code(fs, p.id, neg), p.pc == 165,
        p.x == Words::Empty, p.l.len() == 14, p.l[1] != 0,
    ensures goes(fs, bytes, p, 9, q),
        q == (Plain { pc: 132, l: trial_remainder_slots(p.l), paid: p.paid + 11, ..p }),
        q.l.len() == 14 && q.l[1] < p.l[1] && q.l[2] == p.l[2] && q.l[8] == p.l[8],
{
    reveal(proper_scan_code);
    let x = load(fs, bytes, p, 0);
    let y = load(fs, bytes, x, 1);
    let rem = divide(fs, bytes, y, 4, p.l[0], p.l[1], Words::Empty);
    let r = (p.l[0] % p.l[1]) as u64;
    let a = store(fs, bytes, rem, 5, r, Words::Empty);
    let b = load(fs, bytes, a, 1);
    let c = store(fs, bytes, b, 0, p.l[1], Words::Empty);
    let d = load(fs, bytes, c, 5);
    let e = store(fs, bytes, d, 1, r, Words::Empty);
    let q = repeat(fs, bytes, e, 132);
    goes_on(fs, bytes, p, 1, x, 1, y);
    goes_on(fs, bytes, p, 2, y, 1, rem);
    goes_on(fs, bytes, p, 3, rem, 1, a);
    goes_on(fs, bytes, p, 4, a, 1, b);
    goes_on(fs, bytes, p, 5, b, 1, c);
    goes_on(fs, bytes, p, 6, c, 1, d);
    goes_on(fs, bytes, p, 7, d, 1, e);
    goes_on(fs, bytes, p, 8, e, 1, q);
    vstd::arithmetic::div_mod::lemma_mod_bound(p.l[0] as int, p.l[1] as int);
    q
}

/// PC159 chooses the early break or an exact Euclidean loop update.
#[verifier::spinoff_prover]
proof fn trial_after_dispatch(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires proper_scan_code(fs, p.id, neg), p.pc == 159,
        p.x == Words::Empty, p.l.len() == 14, p.l[1] != 0,
    ensures ({
        if p.l[8] == 65280 {
            &&& goes(fs, bytes, p, 5, q)
            &&& q == (Plain { pc: 174, paid: p.paid + 7, ..p })
        } else {
            &&& goes(fs, bytes, p, 13, q)
            &&& q == (Plain { pc: 132, l: trial_remainder_slots(p.l), paid: p.paid + 18, ..p })
            &&& q.l.len() == 14 && q.l[1] < p.l[1] && q.l[2] == p.l[2] && q.l[8] == p.l[8]
        }
    }),
{
    reveal(proper_scan_code);
    let done = p.l[8] == 65280;
    let test = binary_by(fs, bytes, p, 8, 65280, 10);
    let next = branch(fs, bytes, test, 165, bit(done), Words::Empty);
    goes_on(fs, bytes, p, 3, test, 1, next);
    if done {
        let q = stepped(fs, bytes, next);
        goes_on(fs, bytes, p, 4, next, 1, q);
        q
    } else {
        let q = trial_advance(fs, bytes, next, neg);
        goes_on(fs, bytes, p, 4, next, 9, q);
        q
    }
}

#[verifier::spinoff_prover]
proof fn trial_finish(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, neg: usize) -> (q: Plain)
    requires proper_scan_code(fs, p.id, neg), p.pc == 174,
        p.x == Words::Empty, p.l.len() == 14, p.rest is Above,
    ensures ({
        let v = p.l[8] & 65280;
        let cut = moved(p, 3, one(v), p.l, 6);
        &&& at(fs, cut, 0) == Finish
        &&& p.run(fs, bytes, 3) == Turn::Go(cut)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& p.run(fs, bytes, 4) == Turn::Go(q)
        &&& p.safe(fs, bytes, 4)
        &&& q == leaves(p, v, p.paid + 6)
    }),
{
    reveal(proper_scan_code);
    let v = p.l[8] & 65280;
    let cut = binary_by(fs, bytes, p, 8, 65280, 7);
    let q = leaves(p, v, p.paid + 6);
    assert(goes(fs, bytes, cut, 1, q)) by { reveal_with_fuel(goes, 2); }
    goes_walks(fs, bytes, p, 3, cut);
    walks_run(fs, bytes, p, 3, cut);
    goes_walks(fs, bytes, cut, 1, q);
    walks_run(fs, bytes, cut, 1, q);
    assert(cut.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    p.chain(fs, bytes, 3, cut, 1);
    safe_chain(fs, bytes, p, 3, cut, 1);
    q
}

/// Continue from PC132 with the hard dispatch selected by the actual count.
pub(super) closed spec fn trial_hard_loop(sel: u64, x: u64, y: u64) -> Scan
    decreases y,
{
    if y == 0 {
        Scan { value: sel & 65280, steps: 13, ticks: 16 }
    } else {
        let r = trial_hard_receipt(sel, x, y);
        if r.value == 65280 {
            Scan { value: 65280, steps: 26 + r.steps, ticks: 34 + r.ticks }
        } else {
            trial_hard_loop(r.value, y, (x % y) as u64).after(30 + r.steps, 39 + r.ticks)
        }
    }
}

/// Compose a checked prefix with the actual PC177 finish.
proof fn trial_finish_after(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, stop: Plain,
    neg: usize, n: nat, r: Scan) -> (out: (Plain, Plain))
    requires proper_scan_code(fs, p.id, neg), stop.id == p.id, stop.pc == 174,
        stop.x == Words::Empty, stop.l.len() == 14, p.rest is Above,
        p.run(fs, bytes, n) == Turn::Go(stop),
        stop == (Plain { pc: 174, l: stop.l, paid: p.paid + r.ticks - 6, ..p }),
        r.steps == n + 4, r.value == stop.l[8] & 65280,
    ensures ({
        &&& p.run(fs, bytes, (r.steps - 1) as nat) == Turn::Go(out.0)
        &&& p.run(fs, bytes, r.steps) == Turn::Go(out.1)
        &&& (p.safe(fs, bytes, n) ==> p.safe(fs, bytes, r.steps))
        &&& out.0.id == p.id && out.0.pc == 177 && at(fs, out.0, 0) == Finish
        &&& out.0.turn(fs, bytes) == Turn::Go(out.1)
        &&& out.1 == leaves(p, r.value, p.paid + r.ticks)
    }),
{
    let q = trial_finish(fs, bytes, stop, neg);
    let cut = moved(stop, 3, one(r.value), stop.l, 6);
    p.chain(fs, bytes, n, stop, 3);
    p.chain(fs, bytes, n, stop, 4);
    if p.safe(fs, bytes, n) {
        safe_chain(fs, bytes, p, n, stop, 4);
    }
    (cut, q)
}

/// One nonzero hard visit passes through the actual call and dispatch tail.
#[verifier::spinoff_prover]
proof fn trial_hard_round(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize,
    slots: usize, hard: usize, p: Plain) -> (q: Plain)
    requires proper_scan_code(fs, p.id, neg), trial_dispatch_code(fs, p.id, slots, hard),
        hard_middle_code(fs, hard, neg, ones), p.pc == 132, p.l[2] >= 4,
        p.x == Words::Empty, p.l.len() == 14, p.l[1] != 0, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = trial_hard_receipt(p.l[8], p.l[0], p.l[1]);
        let saved = p.l.update(8, r.value);
        &&& q.l.len() == 14 && q.l[2] == p.l[2]
        &&& if r.value == 65280 {
            &&& p.run(fs, bytes, 22 + r.steps) == Turn::Go(q)
            &&& q == (Plain { pc: 174, l: saved, paid: p.paid + 28 + r.ticks, ..p })
        } else {
            &&& p.run(fs, bytes, 30 + r.steps) == Turn::Go(q)
            &&& q == (Plain { l: trial_remainder_slots(saved), paid: p.paid + 39 + r.ticks, ..p })
            &&& q.l[1] < p.l[1] && q.l[0] == p.l[1] && q.l[8] == r.value
            &&& q.l[1] == p.l[0] % p.l[1]
        }
    }),
{
    let guard = trial_y_guard(fs, bytes, neg, p);
    let call = trial_prepare(fs, bytes, slots, hard, guard);
    goes_on(fs, bytes, p, 8, guard, 7, call);
    goes_walks(fs, bytes, p, 15, call);
    walks_run(fs, bytes, p, 15, call);
    let saved = trial_store_hard(fs, bytes, neg, ones, slots, hard, call);
    let r = trial_hard_receipt(p.l[8], p.l[0], p.l[1]);
    p.chain(fs, bytes, 15, call, r.steps + 2);
    let q = trial_after_dispatch(fs, bytes, saved, neg);
    let n = if r.value == 65280 { 5nat } else { 13nat };
    goes_walks(fs, bytes, saved, n, q);
    walks_run(fs, bytes, saved, n, q);
    p.chain(fs, bytes, 17 + r.steps, saved, n);
    q
}

#[verifier::spinoff_prover]
proof fn trial_hard_loop_run(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, ones: usize,
    slots: usize, hard: usize, p: Plain) -> (out: (Plain, Plain))
    requires proper_scan_code(fs, p.id, neg), trial_dispatch_code(fs, p.id, slots, hard),
        hard_middle_code(fs, hard, neg, ones), p.pc == 132, p.l[2] >= 4,
        p.x == Words::Empty, p.l.len() == 14, p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = trial_hard_loop(p.l[8], p.l[0], p.l[1]);
        &&& r.steps > 0
        &&& p.run(fs, bytes, (r.steps - 1) as nat) == Turn::Go(out.0)
        &&& out.0.id == p.id && out.0.pc == 177
        &&& at(fs, out.0, 0) == Finish && out.0.turn(fs, bytes) == Turn::Go(out.1)
        &&& p.run(fs, bytes, r.steps) == Turn::Go(out.1)
        &&& out.1 == leaves(p, r.value, p.paid + r.ticks)
    }),
    decreases p.l[1],
{
    reveal(trial_hard_loop);
    let r = trial_hard_loop(p.l[8], p.l[0], p.l[1]);
    if p.l[1] == 0 {
        let stop = trial_y_guard(fs, bytes, neg, p);
        goes_walks(fs, bytes, p, 9, stop);
        walks_run(fs, bytes, p, 9, stop);
        trial_finish_after(fs, bytes, p, stop, neg, 9, r)
    } else {
        let next = trial_hard_round(fs, bytes, neg, ones, slots, hard, p);
        let call = trial_hard_receipt(p.l[8], p.l[0], p.l[1]);
        if call.value == 65280 {
            assert(65280u64 & 65280 == 65280) by (bit_vector);
            trial_finish_after(fs, bytes, p, next, neg, 22 + call.steps, r)
        } else {
            let n = 30 + call.steps;
            let (cut, q) = trial_hard_loop_run(fs, bytes, neg, ones, slots, hard, next);
            let m = trial_hard_loop(next.l[8], next.l[0], next.l[1]);
            p.chain(fs, bytes, n, next, (m.steps - 1) as nat);
            p.chain(fs, bytes, n, next, m.steps);
            (cut, q)
        }
    }
}

/// A real hard-dispatch loop returns without a successful-trace premise.
pub(super) proof fn trial_hard_loop_returns(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (out: (Plain, Plain))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == trial, p.pc == 132, p.l[2] >= 4,
        p.x == Words::Empty, p.l.len() == 14, p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = trial_hard_loop(p.l[8], p.l[0], p.l[1]);
        &&& r.steps > 0
        &&& p.run(fs, bytes, (r.steps - 1) as nat) == Turn::Go(out.0)
        &&& out.0.id == p.id && out.0.pc == 177
        &&& at(fs, out.0, 0) == Finish && out.0.turn(fs, bytes) == Turn::Go(out.1)
        &&& p.run(fs, bytes, r.steps) == Turn::Go(out.1)
        &&& out.1 == leaves(p, r.value, p.paid + r.ticks)
    }),
{
    reveal(clock_graph);
    reveal(trial_graph);
    hard_middle_audited(fs, ops, clock, neg, word, trial, guard, inc, reader, board);
    trial_hard_loop_run(fs, bytes, neg, ones_at(fs, trial), slots_at(fs, trial), hard_at(fs, trial), p)
}

/// The independent PC146 receipt for divisors covered by the two early returns.
pub(super) closed spec fn trial_short_receipt(sel: u64, a: u64, b: u64) -> Scan {
    if b == 3 { slots_three_receipt(sel, a) } else { slots_power_receipt(sel, a, b) }
}

#[verifier::spinoff_prover]
proof fn trial_short_round(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, slots: usize,
    hard: usize, p: Plain) -> (q: Plain)
    requires proper_scan_code(fs, p.id, neg), trial_dispatch_code(fs, p.id, slots, hard),
        slots_run_code(fs, slots, neg), slots_power_code(fs, slots, neg),
        p.pc == 132, p.l.len() == 14, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        p.l[2] < 4, p.l[1] != 0, p.l[1] == 3 || p.l[1] == first_one(p.l[1]),
    ensures ({
        let r = trial_short_receipt(p.l[8], p.l[0], p.l[1]);
        let saved = p.l.update(8, r.value).update(9, p.l[9].wrapping_add(1));
        &&& q.l.len() == 14 && q.l[2] == p.l[2]
        &&& q.paid - p.paid <= 2893
        &&& p.safe(fs, bytes, (if r.value == 65280 {27nat} else {35nat}) + r.steps)
        &&& if r.value == 65280 {
            &&& p.run(fs, bytes, 27 + r.steps) == Turn::Go(q)
            &&& q == (Plain { pc: 174, l: saved, paid: p.paid + 36 + r.ticks, ..p })
        } else {
            &&& p.run(fs, bytes, 35 + r.steps) == Turn::Go(q)
            &&& q == (Plain { l: trial_remainder_slots(saved), paid: p.paid + 47 + r.ticks, ..p })
            &&& q.l[1] < p.l[1] && q.l[0] == p.l[1] && q.l[8] == r.value
            &&& q.l[1] == p.l[0] % p.l[1]
        }
    }),
{
    let guard = trial_y_guard(fs, bytes, neg, p);
    let call = trial_prepare(fs, bytes, slots, hard, guard);
    goes_on(fs, bytes, p, 8, guard, 8, call);
    goes_walks(fs, bytes, p, 16, call);
    walks_run(fs, bytes, p, 16, call);
    let (sel, a, b, position) = (p.l[8], p.l[0], p.l[1], p.l[9]);
    assert(call.x == slots_args(sel, a, b, position, Words::Empty));
    if b == 3 {
        slots_three_call(fs, bytes, slots, neg, call, Words::Empty, sel, a, position);
        slots_three_receipt_bound(sel, a);
    } else {
        slots_power_call(fs, bytes, slots, neg, call, Words::Empty, sel, a, b, position);
        slots_power_receipt_bound(sel, a, b);
    }
    reveal(trial_short_receipt);
    let r = trial_short_receipt(sel, a, b);
    let saved = trial_slots_after_call(fs, bytes, slots, hard, call, r);
    p.chain(fs, bytes, 16, call, r.steps + 6);
    safe_chain(fs, bytes, p, 16, call, r.steps + 6);
    let q = trial_after_dispatch(fs, bytes, saved, neg);
    let n = if r.value == 65280 { 5nat } else { 13nat };
    goes_walks(fs, bytes, saved, n, q);
    walks_run(fs, bytes, saved, n, q);
    p.chain(fs, bytes, 22 + r.steps, saved, n);
    safe_chain(fs, bytes, p, 22 + r.steps, saved, n);
    q
}

/// A general divisor's slot call resumes the same trial, writes the mask,
/// and takes the true finish or the real remainder edge.
#[verifier::spinoff_prover]
proof fn trial_slots_general_round(fs: Seq<Function>, bytes: Seq<u8>, neg: usize,
    slots: usize, used: usize, hard: usize, p: Plain) -> (out: (Plain, nat))
    requires proper_scan_code(fs, p.id, neg), trial_dispatch_code(fs, p.id, slots, hard),
        slots_ones_code(fs, slots, neg, used), tail_shape(fs, tail_id(fs, slots), neg),
        ones_code(fs, accum_id(fs, slots)), neg_code(fs, neg), neg < slots,
        used_code(fs, used), used < slots, p.pc == 132, p.l.len() == 14, p.x == Words::Empty,
        0 <= p.depth, p.depth+p.id < 128, p.l[2] < 4,
        p.l[1] != 0 && p.l[1] != 3 && p.l[1] != first_one(p.l[1]),
    ensures ({
        let (q, n) = out;
        let mask = q.l[8];
        let saved = p.l.update(8, mask).update(9, p.l[9].wrapping_add(1));
        &&& n > 0 && p.run(fs, bytes, n) == Turn::Go(q)
        &&& p.safe(fs, bytes, n)
        &&& q.l.len() == 14 && q.l[2] == p.l[2]
        &&& q.paid - p.paid <= 5658
        &&& p.l[9] > 1 ==> q.paid - p.paid <= 4502
        &&& if mask == 65280 {
            q == (Plain { pc: 174, l: saved, paid: q.paid, ..p })
        } else {
            &&& q == (Plain { l: trial_remainder_slots(saved), paid: q.paid, ..p })
            &&& q.l[1] < p.l[1] && q.l[0] == p.l[1] && q.l[1] == p.l[0] % p.l[1]
        }
    }),
{
    let guard = trial_y_guard(fs, bytes, neg, p);
    let call = trial_prepare(fs, bytes, slots, hard, guard);
    goes_on(fs, bytes, p, 8, guard, 8, call);
    goes_walks(fs, bytes, p, 16, call);
    walks_run(fs, bytes, p, 16, call);
    let (sel, a, b, position) = (p.l[8], p.l[0], p.l[1], p.l[9]);
    assert(call.x == slots_args(sel, a, b, position, Words::Empty));
    let (resumed, steps) =
        slots_probe_general_call(fs, bytes, slots, neg, used, call, Words::Empty, sel, a, b, position);
    let r = Scan { value: resumed.x->Put_0, steps, ticks: resumed.paid-call.paid };
    let saved = trial_slots_after_call(fs, bytes, slots, hard, call, r);
    p.chain(fs, bytes, 16, call, steps+6);
    safe_chain(fs, bytes, p, 16, call, steps+6);
    let q = trial_after_dispatch(fs, bytes, saved, neg);
    let after = if r.value == 65280 { 5nat } else { 13nat };
    goes_walks(fs, bytes, saved, after, q);
    walks_run(fs, bytes, saved, after, q);
    p.chain(fs, bytes, 22+steps, saved, after);
    safe_chain(fs, bytes, p, 22+steps, saved, after);
    (q, 22+steps+after)
}

/// The receipt for the short loop on an existing chain of threes and powers of two.
pub(super) closed spec fn trial_short_loop(sel: u64, x: u64, y: u64) -> Scan
    decreases y,
{
    if y == 0 {
        Scan { value: sel & 65280, steps: 13, ticks: 16 }
    } else {
        let r = trial_short_receipt(sel, x, y);
        if r.value == 65280 {
            Scan { value: 65280, steps: 31 + r.steps, ticks: 42 + r.ticks }
        } else {
            trial_short_loop(r.value, y, (x % y) as u64).after(35 + r.steps, 47 + r.ticks)
        }
    }
}

#[verifier::spinoff_prover]
proof fn trial_short_loop_run(fs: Seq<Function>, bytes: Seq<u8>, neg: usize,
    slots: usize, hard: usize, p: Plain) -> (out: (Plain, Plain))
    requires proper_scan_code(fs, p.id, neg), trial_dispatch_code(fs, p.id, slots, hard),
        slots_run_code(fs, slots, neg), slots_power_code(fs, slots, neg),
        p.pc == 132, p.l[2] < 4 && short_divisors(p.l[0], p.l[1]),
        p.x == Words::Empty, p.l.len() == 14, p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = trial_short_loop(p.l[8], p.l[0], p.l[1]);
        &&& r.steps > 0
        &&& p.run(fs, bytes, (r.steps - 1) as nat) == Turn::Go(out.0)
        &&& at(fs, out.0, 0) == Finish && out.0.turn(fs, bytes) == Turn::Go(out.1)
        &&& p.run(fs, bytes, r.steps) == Turn::Go(out.1)
        &&& out.1 == leaves(p, r.value, p.paid + r.ticks)
    }),
    decreases p.l[1],
{
    reveal(trial_short_loop);
    let r = trial_short_loop(p.l[8], p.l[0], p.l[1]);
    if p.l[1] == 0 {
        let stop = trial_y_guard(fs, bytes, neg, p);
        goes_walks(fs, bytes, p, 9, stop);
        walks_run(fs, bytes, p, 9, stop);
        trial_finish_after(fs, bytes, p, stop, neg, 9, r)
    } else {
        let next = trial_short_round(fs, bytes, neg, slots, hard, p);
        let call = trial_short_receipt(p.l[8], p.l[0], p.l[1]);
        if call.value == 65280 {
            assert(65280u64 & 65280 == 65280) by (bit_vector);
            trial_finish_after(fs, bytes, p, next, neg, 27 + call.steps, r)
        } else {
            let n = 35 + call.steps;
            let (cut, q) = trial_short_loop_run(fs, bytes, neg, slots, hard, next);
            let m = trial_short_loop(next.l[8], next.l[0], next.l[1]);
            p.chain(fs, bytes, n, next, (m.steps - 1) as nat);
            p.chain(fs, bytes, n, next, m.steps);
            (cut, q)
        }
    }
}

/// The real short loop for the audited chain shape with only early-return divisors.
pub(super) proof fn trial_short_loop_returns(fs: Seq<Function>, bytes: Seq<u8>,
    clock: usize, neg: usize, word: usize, trial: usize, guard: usize, inc: usize,
    reader: usize, board: usize, p: Plain) -> (out: (Plain, Plain))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        p.id == trial, p.pc == 132, p.l[2] < 4 && short_divisors(p.l[0], p.l[1]),
        p.x == Words::Empty, p.l.len() == 14, p.rest is Above, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = trial_short_loop(p.l[8], p.l[0], p.l[1]);
        &&& r.steps > 0
        &&& p.run(fs, bytes, (r.steps - 1) as nat) == Turn::Go(out.0)
        &&& at(fs, out.0, 0) == Finish && out.0.turn(fs, bytes) == Turn::Go(out.1)
        &&& p.run(fs, bytes, r.steps) == Turn::Go(out.1)
        &&& out.1 == leaves(p, r.value, p.paid + r.ticks)
    }),
{
    reveal(clock_graph);
    reveal(trial_graph);
    reveal(slots_ones_code);
    reveal(slots_early_code);
    reveal(slots_late_code);
    trial_short_loop_run(fs, bytes, neg, slots_at(fs, trial), hard_at(fs, trial), p)
}

/// Budget the remaining observed divisions and the final zero-guard exit.
spec fn short_round_budget(position: nat, remaining: nat) -> int
    decreases remaining,
{
    if remaining == 0 {
        16
    } else {
        (if position < 2 { 5658int } else { 4502int })
            + short_round_budget(position + 1, (remaining - 1) as nat)
    }
}

proof fn short_round_budget_covers_exit(position: nat, remaining: nat)
    ensures short_round_budget(position, remaining) >= 16,
    decreases remaining,
{
    if remaining > 0 {
        short_round_budget_covers_exit(position + 1, (remaining - 1) as nat);
    }
}

spec fn short_round_count(p: Plain) -> int {
    crate::native_k5::divisions(p.l[0], p.l[1])
}

spec fn bounded_short_rounds(p: Plain) -> bool {
    0 <= short_round_count(p) && p.l[9] + short_round_count(p) <= p.l[2] < 4
}

/// Every small-count trial either finishes or revisits PC132 with a
/// strictly smaller divisor. Each variant uses the actual call and return.
#[verifier::spinoff_prover]
proof fn trial_slots_loop_returns(fs: Seq<Function>, bytes: Seq<u8>, neg: usize,
    slots: usize, used: usize, hard: usize, p: Plain) -> (out: (Plain, Plain, nat))
    requires proper_scan_code(fs, p.id, neg), trial_dispatch_code(fs, p.id, slots, hard),
        slots_run_code(fs, slots, neg), slots_power_code(fs, slots, neg),
        slots_ones_code(fs, slots, neg, used), tail_shape(fs, tail_id(fs, slots), neg),
        ones_code(fs, accum_id(fs, slots)), neg_code(fs, neg), neg < slots,
        used_code(fs, used), used < slots, p.pc == 132, p.l.len() == 14, p.x == Words::Empty,
        p.rest is Above, p.l[2] < 4, 0 <= p.depth, p.depth+p.id < 128,
    ensures ({
        let (cut, q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, (steps-1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& cut.id == p.id && cut.pc == 177 && at(fs, cut, 0) == Finish
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& bounded_short_rounds(p)
            ==> q.paid - p.paid <= short_round_budget(p.l[9] as nat, short_round_count(p) as nat)
    }),
    decreases p.l[1],
{
    let divisor = p.l[1];
    let (next, before) = if divisor == 0 {
        let stop = trial_y_guard(fs, bytes, neg, p);
        goes_walks(fs, bytes, p, 9, stop);
        walks_run(fs, bytes, p, 9, stop);
        (stop, 9nat)
    } else if divisor == 3 || divisor == first_one(divisor) {
        let next = trial_short_round(fs, bytes, neg, slots, hard, p);
        let r = trial_short_receipt(p.l[8], p.l[0], divisor);
        let steps = if r.value == 65280 {27+r.steps} else {35+r.steps};
        (next, steps)
    } else {
        trial_slots_general_round(fs, bytes, neg, slots, used, hard, p)
    };
    if next.pc == 174 {
        let r = Scan { value: next.l[8] & 65280, steps: before+4, ticks: next.paid-p.paid+6 };
        let (cut, q) = trial_finish_after(fs, bytes, p, next, neg, before, r);
        if bounded_short_rounds(p) && divisor != 0 {
            remainder_length(divisor, (p.l[0] % divisor) as u64);
            assert(short_round_count(p) > 0);
            short_round_budget_covers_exit(p.l[9] as nat + 1, (short_round_count(p) - 1) as nat);
        }
        return (cut, q, r.steps);
    }
    let (cut, q, after) = trial_slots_loop_returns(fs, bytes, neg, slots, used, hard, next);
    p.chain(fs, bytes, before, next, (after-1) as nat);
    p.chain(fs, bytes, before, next, after);
    safe_chain(fs, bytes, p, before, next, after);
    if bounded_short_rounds(p) {
        remainder_length(divisor, next.l[1]);
        assert(short_round_count(p) == 1 + short_round_count(next));
        assert(p.l[9] < 3);
        assert(next.l[9] == p.l[9].wrapping_add(1));
        assert(next.l[9] as int == p.l[9] as int + 1);
        assert(bounded_short_rounds(next));
    }
    (cut, q, before+after)
}

/// Run the remainder phase using the call targets selected by the audited source.
#[verifier::spinoff_prover]
proof fn trial_slots_graph_returns(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (out: (Plain, Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops),
        p.id == trial, p.pc == 132, p.l.len() == 14, p.x == Words::Empty,
        p.rest is Above, p.l[2] < 4, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (cut, q, steps) = out;
        &&& steps > 0 && p.run(fs, bytes, (steps - 1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& cut.id == trial && cut.pc == 177 && at(fs, cut, 0) == Finish
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& bounded_short_rounds(p)
            ==> q.paid - p.paid <= short_round_budget(p.l[9] as nat, short_round_count(p) as nat)
    }),
{
    graph_tail(fs, clock, neg, word, trial, guard, inc, reader, board);
    graph_ones(fs, clock, neg, word, trial, guard, inc, reader, board);
    reveal(clock_graph);
    reveal(trial_graph);
    reveal(trial_dispatch_code);
    reveal(slots_ones_code);
    reveal(slots_early_code);
    reveal(slots_late_code);
    reveal(slots_power_code);
    reveal(slots_three_code);

    let slots = slots_at(fs, trial);
    let used = used_at(fs, trial);
    let hard = hard_at(fs, trial);
    assert(tail_id(fs, slots) == super::leaf_bound::tail_at(fs, trial));
    assert(accum_id(fs, slots) == ones_at(fs, trial));
    assert(fs[slots as int].code@[317].kind == Kind::Call(used));
    assert(crate::procedure::valid_function(fs, ops, slots as int));
    assert(crate::procedure::valid_row(fs, ops, slots as int, 317));
    assert(used < slots);
    trial_slots_loop_returns(fs, bytes, neg, slots, used, hard, p)
}

/// Number of source instructions in the selected bootstrap prefix.
spec fn trial_setup_steps(x: u64, y: u64, count: u64) -> nat {
    if count < 4 { 15 }
    else if count == 4 { (41 + when(trial_start_exception(x,y), 3)) as nat }
    else { (30 + when(count > 18, 3) + when(count > 21, 3)) as nat }
}

#[verifier::spinoff_prover]
proof fn trial_setup_guard(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires trial_start_code(fs, p.id, neg), p.pc == 0, p.l.len() == 14, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let short = p.l[2] < 4;
        &&& goes(fs, bytes, p, 11, q)
        &&& q == (Plain { pc: if short { 42 } else { 7 }, l: p.l.update(10, bit(short)),
            paid: p.paid + 16, ..p })
    }),
{
    reveal(trial_start_code);
    let short = p.l[2] < 4;
    let a = kept_by(fs, bytes, p, 2, 4, 11, 10);
    let b = load(fs, bytes, a, 10);
    neg_goes(fs, bytes, neg, b, Words::Empty, bit(short));
    assert(bit(bit(short) == 0) == bit(!short));
    let c = gave(b, bit(!short), Words::Empty, b.paid + 7);
    let q = branch(fs, bytes, c, 42, bit(!short), Words::Empty);
    goes_on(fs, bytes, p, 4, a, 1, b);
    goes_on(fs, bytes, p, 5, b, 5, c);
    goes_on(fs, bytes, p, 10, c, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn trial_set_preset(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires trial_start_code(fs, p.id, neg), p.pc == 7, p.l.len() == 14, p.x == Words::Empty,
    ensures ({
        let count = p.l[2];
        let s = if count > 21 { 57088u64 } else if count > 18 { 24320u64 } else { 20224u64 };
        &&& goes(fs, bytes, p, (10 + when(count > 18, 3) + when(count > 21, 3)) as nat, q)
        &&& q == (Plain { pc: 23, l: p.l.update(8,s),
            paid: p.paid + 16 + when(count > 18, 2) + when(count > 21, 2), ..p })
    }),
{
    reveal(trial_start_code);
    let count = p.l[2];
    let a = moved(p, 2, Words::Empty, p.l.update(8,20224), 2);
    assert(goes(fs, bytes, p, 2, a)) by { reveal_with_fuel(goes, 3); }
    let b = moved(a, 3, one(bit(count > 18)), a.l, 6);
    assert(goes(fs, bytes, a, 3, b)) by { reveal_with_fuel(goes, 4); }
    let c = branch(fs, bytes, b, 16, bit(count > 18), Words::Empty);
    goes_on(fs, bytes, p, 2, a, 3, b);
    goes_on(fs, bytes, p, 5, b, 1, c);
    let d = if count > 18 {
        let out = moved(c, 3, Words::Empty, c.l.update(8,24320), 2);
        assert(goes(fs, bytes, c, 3, out)) by { reveal_with_fuel(goes, 4); }
        goes_on(fs, bytes, p, 6, c, 3, out);
        out
    } else { c };
    let i = (6 + when(count > 18, 3)) as nat;
    let e = moved(d, 3, one(bit(count > 21)), d.l, 6);
    assert(goes(fs, bytes, d, 3, e)) by { reveal_with_fuel(goes, 4); }
    let f = branch(fs, bytes, e, 23, bit(count > 21), Words::Empty);
    goes_on(fs, bytes, p, i, d, 3, e);
    goes_on(fs, bytes, p, i + 3, e, 1, f);
    if count <= 21 {
        assert(f.l =~= p.l.update(8, if count > 18 { 24320u64 } else { 20224u64 }));
        return f;
    }
    let q = moved(f, 3, Words::Empty, f.l.update(8,57088), 2);
    assert(goes(fs, bytes, f, 3, q)) by { reveal_with_fuel(goes, 4); }
    goes_on(fs, bytes, p, i + 4, f, 3, q);
    assert(q.l =~= p.l.update(8,57088));
    q
}

#[verifier::spinoff_prover]
proof fn trial_exception_goes(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires trial_start_code(fs, p.id, neg), p.pc == 23, p.l.len() == 14, p.x == Words::Empty,
    ensures ({
        let four = p.l[2] == 4;
        let hit = four && trial_start_exception(p.l[0],p.l[1]);
        &&& goes(fs, bytes, p, (5 + when(four, 11) + when(hit, 3)) as nat, q)
        &&& q == (Plain { pc: 42, l: if hit { p.l.update(8,18176) } else { p.l },
            paid: p.paid + 7 + when(four, 22) + when(hit,2), ..p })
    }),
{
    reveal(trial_start_code);
    let four = p.l[2] == 4;
    let a = binary_by(fs, bytes, p, 2, 4, 10);
    let b = branch(fs, bytes, a, 41, bit(four), Words::Empty);
    goes_on(fs, bytes, p, 3, a, 1, b);
    if !four {
        let q = close(fs, bytes, b);
        goes_on(fs, bytes, p, 4, b, 1, q);
        return q;
    }
    let c = binary_by(fs, bytes, b, 1, 9223372036854775809, 10);
    let d = binary_of(fs, bytes, c, 0, 1, 1);
    let e = moved(d, 2, Words::Put(bit(p.l[0].wrapping_sub(p.l[1]) == 4611686018427387905),
        Box::new(c.x)), d.l, 5);
    assert(goes(fs, bytes, d, 2, e)) by { reveal_with_fuel(goes, 3); }
    let h1 = p.l[1] == 9223372036854775809;
    let h2 = p.l[0].wrapping_sub(p.l[1]) == 4611686018427387905;
    let test = combine(fs, bytes, e, 7, bit(h1), bit(h2), Words::Empty);
    both_bits(h1,h2);
    let f = branch(fs, bytes, test, 40, bit(h1 && h2), Words::Empty);
    goes_on(fs, bytes, p, 4, b, 3, c);
    goes_on(fs, bytes, p, 7, c, 3, d);
    goes_on(fs, bytes, p, 10, d, 2, e);
    goes_on(fs, bytes, p, 12, e, 1, test);
    goes_on(fs, bytes, p, 13, test, 1, f);
    let g = if h1 && h2 {
        let out = moved(f, 3, Words::Empty, f.l.update(8,18176), 2);
        assert(goes(fs, bytes, f, 3, out)) by { reveal_with_fuel(goes, 4); }
        goes_on(fs, bytes, p, 14, f, 3, out);
        out
    } else { f };
    let h = close(fs, bytes, g);
    let q = close(fs, bytes, h);
    let n = (14 + when(h1 && h2, 3)) as nat;
    goes_on(fs, bytes, p, n, g, 1, h);
    goes_on(fs, bytes, p, n + 1, h, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn trial_setup(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain) -> (q: Plain)
    requires trial_start_code(fs, p.id, neg), p.pc == 0, p.l.len() == 14, p.x == Words::Empty,
        p.l[8] == 0, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (x,y,count) = (p.l[0],p.l[1],p.l[2]);
        let l = p.l.update(10,bit(count < 4)).update(8,trial_start_mask(x,y,count)).update(3,x).update(4,y);
        &&& goes(fs, bytes, p, trial_setup_steps(x,y,count), q)
        &&& q == (Plain { pc: 46, l, paid: p.paid + trial_start_cost(x,y,count), ..p })
    }),
{
    reveal(trial_start_code);
    let q = trial_setup_guard(fs, bytes, neg, p);
    let (x,y,count) = (p.l[0],p.l[1],p.l[2]);
    let n: nat = if count < 4 { 11 } else {
        (26 + when(count > 18, 3) + when(count > 21, 3)
            + when(count == 4, 11) + when(count == 4 && trial_start_exception(x,y), 3)) as nat
    };
    let start = if count < 4 { q } else {
        let a = trial_set_preset(fs, bytes, neg, q);
        let b = trial_exception_goes(fs, bytes, neg, a);
        let m = (10 + when(count > 18, 3) + when(count > 21, 3)) as nat;
        goes_on(fs, bytes, p, 11, q, m, a);
        goes_on(fs, bytes, p, 11 + m, a, (5 + when(count == 4, 11)
            + when(count == 4 && trial_start_exception(x,y), 3)) as nat, b);
        b
    };
    let out = moved(start, 4, Words::Empty, start.l.update(3,x).update(4,y), 4);
    assert(goes(fs, bytes, start, 4, out)) by { reveal_with_fuel(goes, 5); }
    goes_on(fs, bytes, p, n, start, 4, out);
    assert(out.l =~= p.l.update(10,bit(count < 4)).update(8,trial_start_mask(x,y,count)).update(3,x).update(4,y));
    out
}

/// The same first-scan guard as the proper scan, on the separate divisor b.
#[verifier::spinoff_prover]
proof fn trial_first_guard(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, used: usize, p: Plain) -> (q: Plain)
    requires final_scan_code(fs, p.id, neg, used), p.pc == 46, p.l.len() == 14, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let zero = p.l[4] == 0;
        &&& goes(fs, bytes, p, if zero { 9nat } else { 8nat }, q)
        &&& q == (Plain { pc: if zero { 132 } else { 52 }, paid: p.paid + 10, ..p })
    }),
{
    reveal(final_scan_code);
    let head = stepped(fs, bytes, p);
    let arg = load(fs, bytes, head, 4);
    let test = bit(p.l[4] == 0);
    neg_goes(fs, bytes, neg, arg, Words::Empty, p.l[4]);
    let after = gave(arg, test, Words::Empty, arg.paid + 7);
    let next = branch(fs, bytes, after, 52, test, Words::Empty);
    goes_on(fs, bytes, p, 1, head, 1, arg);
    goes_on(fs, bytes, p, 2, arg, 5, after);
    goes_on(fs, bytes, p, 7, after, 1, next);
    if p.l[4] != 0 { return next; }
    let q = stepped(fs, bytes, next);
    goes_on(fs, bytes, p, 8, next, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn trial_first_restore(fs: Seq<Function>, bytes: Seq<u8>, used: usize, p: Plain) -> (q: Plain)
    requires clock_final_code(fs, p.id, used), p.pc == 52, p.l.len() == 14, p.x == Words::Empty,
        p.l[4] != 0,
    ensures ({
        let b = p.l[4];
        let n = crate::division_proof::trial_word(p.l[3],b,0);
        let short = p.l[10] != 0;
        &&& goes(fs, bytes, p, 18, q)
        &&& q == (Plain { pc: if short { 70 } else { 78 }, l: p.l.update(6,n).update(7,n.wrapping_sub(b)),
            paid: p.paid + 36, ..p })
    }),
{
    reveal(clock_final_code);
    let a = p.l[3];
    let b = p.l[4];
    let start = binary_by(fs, bytes, p, 3, 1, 6);
    let divisor = load(fs, bytes, start, 4);
    let rem = divide(fs, bytes, divisor, 4, a >> 1, b, Words::Empty);
    let v = ((a >> 1u64) % b) << 1u64;
    let w = a & 1u64;
    let hi = moved(rem, 2, one(v), p.l, 5);
    assert(goes(fs, bytes, rem, 2, hi)) by { reveal_with_fuel(goes, 3); }
    let lo = binary_by(fs, bytes, hi, 3, 1, 7);
    let merged = combine(fs, bytes, lo, 8, v, w, Words::Empty);
    let n = crate::division_proof::trial_word(a,b,0);
    let z = a >> 0u64;
    assert(z == a) by (bit_vector) requires z == a >> 0u64;
    assert(n == ((((z >> 1u64) % b) << 1u64) | (z & 1u64)));
    assert(n == v | w);
    let put = store(fs, bytes, merged, 6, n, Words::Empty);
    let sub = kept(fs, bytes, put, 6, 4, 1, 7);
    let flag = load(fs, bytes, sub, 10);
    let q = branch(fs, bytes, flag, 78, p.l[10], Words::Empty);
    goes_on(fs, bytes, p, 3, start, 1, divisor);
    goes_on(fs, bytes, p, 4, divisor, 1, rem);
    goes_on(fs, bytes, p, 5, rem, 2, hi);
    goes_on(fs, bytes, p, 7, hi, 3, lo);
    goes_on(fs, bytes, p, 10, lo, 1, merged);
    goes_on(fs, bytes, p, 11, merged, 1, put);
    goes_on(fs, bytes, p, 12, put, 4, sub);
    goes_on(fs, bytes, p, 16, sub, 1, flag);
    goes_on(fs, bytes, p, 17, flag, 1, q);
    q
}

#[verifier::spinoff_prover]
proof fn trial_first_used(fs: Seq<Function>, bytes: Seq<u8>, used: usize, p: Plain) -> (q: Plain)
    requires clock_final_code(fs, p.id, used), p.pc == 70, p.l.len() == 14, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (sel,n,b,d) = (p.l[8],p.l[6],p.l[4],p.l[7]);
        let r = used_bits(sel,n,b,d,8);
        &&& p.run(fs, bytes, 7 + used_steps(n,b,d)) == Turn::Go(q)
        &&& p.safe(fs, bytes, 7 + used_steps(n,b,d))
        &&& q == (Plain { pc: 116, l: p.l.update(8,r), paid: p.paid + 6 + proof_used_ticks(n,b,d), ..p })
    }),
{
    reveal(clock_final_code);
    let (sel,n,b,d) = (p.l[8],p.l[6],p.l[4],p.l[7]);
    let a = load(fs, bytes, p, 8);
    let b1 = load(fs, bytes, a, 6);
    let c = load(fs, bytes, b1, 4);
    let e = load(fs, bytes, c, 7);
    let call = literal(fs, bytes, e, 8);
    goes_on(fs, bytes, p, 1, a, 1, b1);
    goes_on(fs, bytes, p, 2, b1, 1, c);
    goes_on(fs, bytes, p, 3, c, 1, e);
    goes_on(fs, bytes, p, 4, e, 1, call);
    goes_walks(fs, bytes, p, 5, call);
    walks_run(fs, bytes, p, 5, call);
    proof_used_call(fs, bytes, used, call, Words::Empty, sel,n,b,d,8);
    let r = used_bits(sel,n,b,d,8);
    let resumed = gave(call, r, Words::Empty, call.paid + proof_used_ticks(n,b,d));
    let saved = store(fs, bytes, resumed, 8, r, Words::Empty);
    let q = stepped(fs, bytes, saved);
    goes_on(fs, bytes, resumed, 1, saved, 1, q);
    goes_walks(fs, bytes, resumed, 2, q);
    walks_run(fs, bytes, resumed, 2, q);
    p.chain(fs, bytes, 5, call, used_steps(n,b,d));
    p.chain(fs, bytes, 5 + used_steps(n,b,d), resumed, 2);
    safe_chain(fs, bytes, p, 5, call, used_steps(n,b,d));
    safe_chain(fs, bytes, p, 5 + used_steps(n,b,d), resumed, 2);
    q
}

spec fn trial_first_flags_steps(n: u64, b: u64) -> nat {
    let d = n.wrapping_sub(b);
    let common = n & b;
    let only = n ^ common;
    let keep = only & d;
    (41 + (5 * (when(keep != 0,1) + when(only ^ keep != 0,1) + when(common & d != 0,1)))) as nat
}

#[verifier::spinoff_prover]
proof fn trial_first_marks(fs: Seq<Function>, bytes: Seq<u8>, used: usize, p: Plain) -> (q: Plain)
    requires clock_final_code(fs, p.id, used), p.pc == 78, p.l.len() == 14, p.x == Words::Empty,
        p.l[7] == p.l[6].wrapping_sub(p.l[4]),
    ensures ({
        let (n,b,d) = (p.l[6],p.l[4],p.l[7]);
        let c = n & b;
        let o = n ^ c;
        let k = o & d;
        let s = if k != 0 {p.l[8] | 4096} else {p.l[8]};
        let s = if o ^ k != 0 {s | 8192} else {s};
        let s = if c & d != 0 {s | 32768} else {s};
        &&& goes(fs, bytes, p, (trial_first_flags_steps(n,b) - 18) as nat, q)
        &&& q == (Plain { pc: 116, l: p.l.update(11,c).update(12,o).update(13,k).update(8,s),
            paid: p.paid + clock_final_ticks(n,b,false) - 36, ..p })
    }),
{
    reveal(clock_final_code);
    let a = kept(fs, bytes, p, 6, 4, 7, 11);
    let b = kept(fs, bytes, a, 6, 11, 9, 12);
    let c = kept(fs, bytes, b, 12, 7, 7, 13);
    let d = load(fs, bytes, c, 13);
    let keep = c.l[13];
    let e = mark(fs, bytes, d, 8, 4096, keep, Words::Empty);
    let f = binary_of(fs, bytes, e, 12, 13, 9);
    let only = c.l[12] ^ keep;
    let g = mark(fs, bytes, f, 8, 8192, only, Words::Empty);
    let h = binary_of(fs, bytes, g, 11, 7, 7);
    let both = c.l[11] & c.l[7];
    let i = mark(fs, bytes, h, 8, 32768, both, Words::Empty);
    let q = close(fs, bytes, i);
    let j = when(keep != 0, 5);
    let m = when(only != 0, 5);
    let n = when(both != 0, 5);
    goes_on(fs, bytes, p, 4, a, 4, b);
    goes_on(fs, bytes, p, 8, b, 4, c);
    goes_on(fs, bytes, p, 12, c, 1, d);
    goes_on(fs, bytes, p, 13, d, (1 + j) as nat, e);
    goes_on(fs, bytes, p, (14 + j) as nat, e, 3, f);
    goes_on(fs, bytes, p, (17 + j) as nat, f, (1 + m) as nat, g);
    goes_on(fs, bytes, p, (18 + j + m) as nat, g, 3, h);
    goes_on(fs, bytes, p, (21 + j + m) as nat, h, (1 + n) as nat, i);
    goes_on(fs, bytes, p, (22 + j + m + n) as nat, i, 1, q);
    assert(q.l =~= c.l.update(8,q.l[8]));
    q
}

spec fn trial_first_receipt(sel: u64, a: u64, b: u64, short: bool) -> Scan {
    let n = crate::division_proof::trial_word(a,b,0);
    let d = n.wrapping_sub(b);
    Scan {
        value: clock_final_bits(sel,a,b,short),
        steps: if short { 25 + used_steps(n,b,d) } else { trial_first_flags_steps(n,b) },
        ticks: if short { 42 + proof_used_ticks(n,b,d) } else { clock_final_ticks(n,b,false) },
    }
}

#[verifier::spinoff_prover]
proof fn trial_first_visit(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, used: usize, p: Plain) -> (q: Plain)
    requires final_scan_code(fs, p.id, neg, used), p.pc == 46, p.l.len() == 14, p.x == Words::Empty,
        p.l[4] != 0, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let r = trial_first_receipt(p.l[8],p.l[3],p.l[4],p.l[10] != 0);
        &&& p.run(fs, bytes, 8 + r.steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, 8 + r.steps)
        &&& q == (Plain { pc: 116, l: q.l, paid: p.paid + 10 + r.ticks, ..p })
        &&& q.l.len() == 14 && q.l[8] == r.value
        &&& forall |i: int| 0 <= i < 14 && i != 6 && i != 7 && i != 8 && i != 11 && i != 12 && i != 13
            ==> #[trigger] q.l[i] == p.l[i]
    }),
{
    reveal(final_scan_code);
    let g = trial_first_guard(fs, bytes, neg, used, p);
    let restored = trial_first_restore(fs, bytes, used, g);
    goes_on(fs, bytes, p, 8, g, 18, restored);
    goes_walks(fs, bytes, p, 26, restored);
    walks_run(fs, bytes, p, 26, restored);
    let n = restored.l[6];
    let b = restored.l[4];
    let d = restored.l[7];
    let q = if p.l[10] != 0 {
        let z = trial_first_used(fs, bytes, used, restored);
        p.chain(fs, bytes, 26, restored, 7 + used_steps(n,b,d));
        safe_chain(fs, bytes, p, 26, restored, 7 + used_steps(n,b,d));
        z
    } else {
        let z = trial_first_marks(fs, bytes, used, restored);
        let m = (trial_first_flags_steps(n,b) - 18) as nat;
        goes_on(fs, bytes, p, 26, restored, m, z);
        goes_walks(fs, bytes, p, 26 + m, z);
        walks_run(fs, bytes, p, 26 + m, z);
        z
    };
    q
}

spec fn trial_first_next(l: Seq<u64>) -> Seq<u64> {
    let r = l[3] % l[4];
    l.update(5,r).update(3,l[4]).update(4,r)
}

#[verifier::spinoff_prover]
proof fn trial_first_tail(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, used: usize, p: Plain) -> (q: Plain)
    requires final_scan_code(fs, p.id, neg, used), p.pc == 116, p.l.len() == 14, p.x == Words::Empty,
        p.l[4] != 0,
    ensures ({
        let done = p.l[8] == 65280;
        &&& goes(fs, bytes, p, if done { 5nat } else { 13nat }, q)
        &&& if done {
            &&& q == moved(p, 5, one(65280), p.l, 8)
            &&& at(fs, q, 0) == Return
        } else {
            &&& q == (Plain { pc: 46, l: trial_first_next(p.l), paid: p.paid + 18, ..p })
            &&& q.l.len() == 14 && q.l[4] < p.l[4]
        }
    }),
{
    reveal(final_scan_code);
    let done = p.l[8] == 65280;
    let test = binary_by(fs, bytes, p, 8, 65280, 10);
    let next = branch(fs, bytes, test, 123, bit(done), Words::Empty);
    goes_on(fs, bytes, p, 3, test, 1, next);
    if done {
        let q = load(fs, bytes, next, 8);
        goes_on(fs, bytes, p, 4, next, 1, q);
        return q;
    }
    let a = load(fs, bytes, next, 3);
    let b = load(fs, bytes, a, 4);
    let r = p.l[3] % p.l[4];
    let rem = divide(fs, bytes, b, 4, p.l[3], p.l[4], Words::Empty);
    let saved = store(fs, bytes, rem, 5, r, Words::Empty);
    let c = load(fs, bytes, saved, 4);
    let d = store(fs, bytes, c, 3, p.l[4], Words::Empty);
    let e = load(fs, bytes, d, 5);
    let f = store(fs, bytes, e, 4, r, Words::Empty);
    let q = repeat(fs, bytes, f, 46);
    goes_on(fs, bytes, p, 4, next, 1, a);
    goes_on(fs, bytes, p, 5, a, 1, b);
    goes_on(fs, bytes, p, 6, b, 1, rem);
    goes_on(fs, bytes, p, 7, rem, 1, saved);
    goes_on(fs, bytes, p, 8, saved, 1, c);
    goes_on(fs, bytes, p, 9, c, 1, d);
    goes_on(fs, bytes, p, 10, d, 1, e);
    goes_on(fs, bytes, p, 11, e, 1, f);
    goes_on(fs, bytes, p, 12, f, 1, q);
    vstd::arithmetic::div_mod::lemma_mod_bound(p.l[3] as int, p.l[4] as int);
    q
}

spec fn trial_sweep(sel: u64, a: u64, b: u64, short: bool) -> (Scan, bool)
    decreases b,
{
    if b == 0 { (Scan { value: sel, steps: 9, ticks: 10 }, false) }
    else {
        let r = trial_first_receipt(sel,a,b,short);
        if r.value == 65280 { (r.after(13,18), true) }
        else {
            let (s, stop) = trial_sweep(r.value, b, a % b, short);
            (s.after(21 + r.steps,28 + r.ticks), stop)
        }
    }
}

#[verifier::spinoff_prover]
proof fn trial_sweep_walk(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, used: usize, p: Plain) -> (q: Plain)
    requires final_scan_code(fs, p.id, neg, used), p.pc == 46, p.l.len() == 14, p.x == Words::Empty,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (r, stop) = trial_sweep(p.l[8],p.l[3],p.l[4],p.l[10] != 0);
        &&& p.run(fs, bytes, r.steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, r.steps)
        &&& q == (Plain { pc: if stop { 121 } else { 132 }, l: q.l,
            x: if stop { one(65280) } else { Words::Empty }, paid: p.paid + r.ticks, ..p })
        &&& q.l.len() == 14 && q.l[8] == r.value
        &&& q.l[0] == p.l[0] && q.l[1] == p.l[1] && q.l[2] == p.l[2] && q.l[9] == p.l[9]
        &&& if stop { r.value == 65280 && at(fs, q, 0) == Return } else { q.l[4] == 0 }
    }),
    decreases p.l[4],
{
    let (sel,a,b,short) = (p.l[8],p.l[3],p.l[4],p.l[10] != 0);
    if b == 0 {
        let q = trial_first_guard(fs, bytes, neg, used, p);
        goes_walks(fs, bytes, p, 9, q);
        walks_run(fs, bytes, p, 9, q);
        return q;
    }
    let visit = trial_first_visit(fs, bytes, neg, used, p);
    let next = trial_first_tail(fs, bytes, neg, used, visit);
    let r = trial_first_receipt(sel,a,b,short);
    let n = if r.value == 65280 { 5nat } else { 13nat };
    goes_walks(fs, bytes, visit, n, next);
    walks_run(fs, bytes, visit, n, next);
    p.chain(fs, bytes, 8 + r.steps, visit, n);
    safe_chain(fs, bytes, p, 8 + r.steps, visit, n);
    if r.value == 65280 { return next; }
    let q = trial_sweep_walk(fs, bytes, neg, used, next);
    let (tail, _) = trial_sweep(next.l[8], next.l[3], next.l[4], next.l[10] != 0);
    p.chain(fs, bytes, 21 + r.steps, next, tail.steps);
    safe_chain(fs, bytes, p, 21 + r.steps, next, tail.steps);
    q
}

/// Run the independent restoring-trial sweep inside the selected trial frame.
#[verifier::spinoff_prover]
proof fn trial_sweep_from_entry(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, used: usize,
    entry: Plain) -> (q: Plain)
    requires trial_start_code(fs, entry.id, neg), final_scan_code(fs, entry.id, neg, used),
        entry.pc == 0, entry.x == Words::Empty, entry.l.len() == 14,
        forall |i: int| 3 <= i < 14 ==> #[trigger] entry.l[i] == 0,
        0 <= entry.depth, entry.depth + entry.id < 128,
    ensures ({
        let (a, b, count) = (entry.l[0], entry.l[1], entry.l[2]);
        let (r, stop) = trial_sweep(trial_start_mask(a, b, count), a, b, count < 4);
        let n = trial_setup_steps(a, b, count) + r.steps;
        let t = trial_start_cost(a, b, count) + r.ticks;
        &&& entry.run(fs, bytes, n) == Turn::Go(q)
        &&& entry.safe(fs, bytes, n)
        &&& q == moved(entry, if stop { 121 } else { 132 },
            if stop { one(65280) } else { Words::Empty }, q.l, t)
        &&& q.l.len() == 14 && q.l[0] == a && q.l[1] == b && q.l[2] == count && q.l[8] == r.value
        &&& if stop { r.value == 65280 && at(fs,q,0) == Return } else { q.l[9] == 0 }
    }),
{
    let (a, b, count) = (entry.l[0], entry.l[1], entry.l[2]);
    let head = trial_setup(fs,bytes,neg,entry);
    let n = trial_setup_steps(a,b,count);
    goes_walks(fs,bytes,entry,n,head);
    walks_run(fs,bytes,entry,n,head);
    let q = trial_sweep_walk(fs,bytes,neg,used,head);
    let (r,_) = trial_sweep(trial_start_mask(a,b,count),a,b,count < 4);
    entry.chain(fs,bytes,n,head,r.steps);
    safe_chain(fs, bytes, entry, n, head, r.steps);
    q
}

/// Bound the initialization, restoring sweep and short Euclidean loop.
pub(super) closed spec fn short_trial_budget(a: u64, b: u64, count: u64) -> int {
    let first = trial_sweep(trial_start_mask(a, b, count), a, b, true).0;
    trial_start_cost(a, b, count) + first.ticks + short_round_budget(0, count as nat)
}

/// Each short restoring visit pays for one div_used call and its caller edges.
proof fn short_trial_sweep_bound(sel: u64, a: u64, b: u64)
    ensures trial_sweep(sel, a, b, true).0.ticks <= 10 + 260 * crate::native_k5::divisions(a, b),
    decreases b,
{
    if b != 0 {
        let n = crate::division_proof::trial_word(a, b, 0);
        let d = n.wrapping_sub(b);
        assert(proof_used_ticks(n, b, d) <= 190);
        let r = trial_first_receipt(sel, a, b, true);
        let rem = (a % b) as u64;
        if r.value != 65280 {
            short_trial_sweep_bound(r.value, b, rem);
        } else {
            remainder_length(b, rem);
        }
    }
}

proof fn short_trial_budget_bound(a: u64, b: u64, count: u64)
    requires count < 4, crate::native_k5::divisions(a, b) == count,
    ensures short_trial_budget(a, b, count) <= 16644,
{
    short_trial_sweep_bound(trial_start_mask(a, b, count), a, b);
    assert(short_round_budget(0, count as nat) <= 15834) by {
        reveal_with_fuel(short_round_budget, 5);
    }
}

/// Follow the actual count dispatch from the initialized trial frame.
#[verifier::spinoff_prover]
proof fn trial_body_returns(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (out: (Plain, Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops),
        p.id == trial, p.pc == 0, p.x == Words::Empty, p.l.len() == 14, p.rest is Above,
        forall |i: int| 3 <= i < 14 ==> #[trigger] p.l[i] == 0,
        0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let (cut, q, steps) = out;
        &&& steps > 0
        &&& p.run(fs, bytes, (steps - 1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, steps) == Turn::Go(q)
        &&& (p.l[2] < 4 ==> p.safe(fs, bytes, steps))
        &&& cut.id == trial && (cut.pc == 121 && at(fs, cut, 0) == Return
            || cut.pc == 177 && at(fs, cut, 0) == Finish)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q.x is Put && q == leaves(p, q.x->Put_0, q.paid)
        &&& p.l[2] < 4 && short_round_count(p) == p.l[2]
            ==> q.paid - p.paid <= short_trial_budget(p.l[0], p.l[1], p.l[2])
    }),
{
    reveal(clock_graph);
    reveal(trial_graph);
    let (a, b, count) = (p.l[0], p.l[1], p.l[2]);
    let end = trial_sweep_from_entry(fs, bytes, neg, used_at(fs, trial), p);
    let (first, stop) = trial_sweep(trial_start_mask(a, b, count), a, b, count < 4);
    let before = trial_setup_steps(a, b, count) + first.steps;
    if stop {
        let q = returned(fs, bytes, end, 65280);
        short_round_budget_covers_exit(0, count as nat);
        assert(end.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
        assert(end.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
        goes_walks(fs, bytes, end, 1, q);
        walks_run(fs, bytes, end, 1, q);
        p.chain(fs, bytes, before, end, 1);
        safe_chain(fs, bytes, p, before, end, 1);
        return (end, q, before + 1);
    }

    let (cut, q, remaining) = if count < 4 {
        let result =
            trial_slots_graph_returns(fs, bytes, ops, clock, neg, word, trial, guard, inc, reader, board, end);
        if short_round_count(p) == count {
            assert(end.l[9] == 0 && bounded_short_rounds(end));
        }
        safe_chain(fs, bytes, p, before, end, result.2);
        result
    } else {
        let (cut, q) =
            trial_hard_loop_returns(fs, bytes, ops, clock, neg, word, trial, guard, inc, reader, board, end);
        let r = trial_hard_loop(first.value, a, b);
        assert(q.x is Put && q == leaves(end, q.x->Put_0, q.paid));
        (cut, q, r.steps)
    };
    p.chain(fs, bytes, before, end, (remaining - 1) as nat);
    p.chain(fs, bytes, before, end, remaining);
    (cut, q, before + remaining)
}

/// Set up the paid child frame and identify the exact first instruction.
#[verifier::spinoff_prover]
proof fn trial_real_entry(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize,
    word: usize, trial: usize, guard: usize, inc: usize, reader: usize, board: usize,
    p: Plain, x: Words, a: u64, b: u64, count: u64) -> (entry: Plain)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        calls(fs, p, trial),
        p.x == Words::Put(count, Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(x)))))),
    ensures ({
        let l = seq![a, b, count, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        &&& entry == inner(p, trial, x, 0, Words::Empty, l, 3)
        &&& entry.l.len() == 14
        &&& forall |i: int| 3 <= i < 14 ==> #[trigger] entry.l[i] == 0
        &&& 0 <= entry.depth && entry.depth + trial < 128
        &&& p.turn(fs, bytes) == Turn::Go(entry)
        &&& p.run(fs, bytes, 1) == Turn::Go(entry)
        &&& fs[trial as int].code@[177].kind == Finish
    }),
{
    reveal(clock_graph);
    reveal(trial_graph);
    reveal(trial_start_code);
    reveal(proper_scan_code);
    let args = seq![a, b, count];
    let l = seq![a, b, count, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert(top(p.x, 3) == Some((args, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= args);
    }
    let entry = enter(fs, bytes, p, x, trial, args, l);
    assert(entry.depth + trial <= p.depth + p.id);
    goes_walks(fs, bytes, p, 1, entry);
    walks_run(fs, bytes, p, 1, entry);
    assert(p.turn(fs, bytes) == Turn::Go(entry)) by { reveal_with_fuel(goes, 2); }
    entry
}

/// The original clock_trials frame reaches its first return with its caller saved.
#[verifier::spinoff_prover]
pub(super) proof fn trial_call_returns(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize,
    p: Plain, x: Words, a: u64, b: u64, count: u64) -> (out: (Plain, Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), calls(fs, p, trial),
        p.x == Words::Put(count, Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(x)))))),
    ensures ({
        let (cut, q, steps) = out;
        &&& steps > 1 && p.turn(fs, bytes) is Go
        &&& super::fence::stays(fs, bytes, p.turn(fs, bytes)->Go_0,
            (steps - 2) as nat, p.depth + 1, trial, -1)
        &&& p.run(fs, bytes, (steps - 1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, steps) == Turn::Go(q)
        &&& (count < 4 ==> p.safe(fs, bytes, steps))
        &&& cut.id == trial && cut.depth == p.depth + 1
        &&& (cut.pc == 121 && at(fs, cut, 0) == Return || cut.pc == 177 && at(fs, cut, 0) == Finish)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q.x is Put && q == gave(p, q.x->Put_0, x, q.paid)
        &&& count < 4 && crate::native_k5::divisions(a, b) == count
            ==> q.paid - p.paid <= 3 + short_trial_budget(a, b, count)
                && q.paid - p.paid <= 16647
    }),
{
    let entry = trial_real_entry(fs, bytes, clock, neg, word, trial, guard, inc, reader, board,
        p, x, a, b, count);
    let shadow = Plain { rest: super::fence::stopping_parent(entry.rest, 0, trial, 177), ..entry };
    let (shadow_cut, end, steps) =
        trial_body_returns(fs, bytes, ops, clock, neg, word, trial, guard, inc, reader, board, shadow);
    let (cut, q) = super::fence::first_return_from_shadow(fs, bytes, entry, 177, steps, end);
    assert(shadow_cut == (Plain { rest: super::fence::stopping_parent(cut.rest, 0, trial, 177), ..cut }));
    p.chain(fs, bytes, 1, entry, (steps - 1) as nat);
    p.chain(fs, bytes, 1, entry, steps);
    if count < 4 {
        assert(goes(fs, bytes, p, 1, entry)) by {
            reveal_with_fuel(goes, 2);
            assert(at(fs, p, 0) == Call(trial));
        }
        goes_walks(fs, bytes, p, 1, entry);
        walks_run(fs, bytes, p, 1, entry);
        safe_chain(fs, bytes, p, 1, entry, steps);
    }
    if count < 4 && crate::native_k5::divisions(a, b) == count {
        short_trial_budget_bound(a, b, count);
    }
    (cut, q, 1 + steps)
}

/// Bind the available fuel for the actual clock_trials call to its checked trace.
#[verifier::spinoff_prover]
pub(super) proof fn trial_call_fuel(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, m: super::replay_link::ModeMachine, p: Plain, x: Words,
    a: u64, b: u64, count: u64, total: int) -> (out: (Plain, Plain, nat, Option<(nat, Plain, Plain)>))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), calls(fs, p, trial), p.paid <= total,
        super::replay_link::mode_poised(fs, total, m, p),
        p.x == Words::Put(count, Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(x)))))),
    ensures ({
        let (cut, q, n, unpaid) = out;
        &&& n > 1 && p.turn(fs, bytes) is Go
        &&& super::fence::stays(fs, bytes, p.turn(fs, bytes)->Go_0, (n - 2) as nat, p.depth + 1, trial, -1)
        &&& p.run(fs, bytes, (n - 1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, n) == Turn::Go(q)
        &&& cut.id == trial && cut.depth == p.depth + 1
        &&& (cut.pc == 121 && at(fs, cut, 0) == Return || cut.pc == 177 && at(fs, cut, 0) == Finish)
        &&& cut.turn(fs, bytes) == Turn::Go(q)
        &&& q.x is Put && q == gave(p, q.x->Put_0, x, q.paid)
        &&& count < 4 && crate::native_k5::divisions(a, b) == count
            ==> q.paid - p.paid <= 3 + short_trial_budget(a, b, count)
                && q.paid - p.paid <= 16647
        &&& match unpaid {
            None => q.paid <= total && super::replay_link::mode_surely(fs, bytes, total, m, p, n),
            Some((k, before, after)) => {
                &&& total < q.paid && k < n
                &&& p.run(fs, bytes, k) == Turn::Go(before)
                &&& before.turn(fs, bytes) == Turn::Go(after)
                &&& before.paid <= total < after.paid
                &&& super::replay_link::mode_surely(fs, bytes, total, m, p, k)
                &&& forall |before_vm: super::replay_link::ModeMachine,
                    after_vm: super::replay_link::ModeMachine, answer: super::replay_link::ModeAnswer|
                    #[trigger] super::replay_link::mode_host(fs, bytes, before_vm, after_vm, answer)
                    && super::replay_link::mode_poised(fs, total, before_vm, before)
                    && super::replay_link::scalar_fuel_edge(at(fs, before, 0))
                    ==> answer == (super::replay_link::ModeAnswer {
                        told: super::replay_link::Answer::Stopped, fault: None })
                &&& forall |i: nat| i <= k ==> {
                    let step = #[trigger] p.run(fs, bytes, i);
                    &&& step is Go && step->Go_0.paid <= total
                }
            },
        }
    }),
{
    let (cut, q, n) = trial_call_returns(fs, bytes, ops, clock, neg, word, trial, guard,
        inc, reader, board, p, x, a, b, count);
    let unpaid = super::replay_link::mode_funded_call(fs, bytes, total, m, p, n, q);
    if let Some((_, before, after)) = unpaid {
        assert forall |before_vm: super::replay_link::ModeMachine,
            after_vm: super::replay_link::ModeMachine, answer: super::replay_link::ModeAnswer|
            #[trigger] super::replay_link::mode_host(fs, bytes, before_vm, after_vm, answer)
            && super::replay_link::mode_poised(fs, total, before_vm, before)
            && super::replay_link::scalar_fuel_edge(at(fs, before, 0))
            implies answer == (super::replay_link::ModeAnswer {
                told: super::replay_link::Answer::Stopped, fault: None }) by {
            super::replay_link::mode_unfunded_scalar(fs, bytes, total, before_vm, after_vm, before, after, answer);
        }
    }
    (cut, q, n, unpaid)
}

/// Execute the actual count test and operand loads before the trial call.
#[verifier::spinoff_prover]
proof fn short_board_trial_entry(fs: Seq<Function>, bytes: Seq<u8>, trial: usize, guard: usize,
    neg: usize, p: Plain) -> (call: Plain)
    requires select_clock_code(fs, p.id, trial, guard, neg), p.pc == 47,
        p.l.len() == 15, p.x == Words::Empty, p.l[11] < 4, 0 <= p.depth, p.depth + p.id < 128,
    ensures ({
        let args = Words::Put(p.l[11], Box::new(Words::Put(p.l[1],
            Box::new(Words::Put(p.l[0], Box::new(Words::Empty))))));
        &&& p.run(fs, bytes, 7) == Turn::Go(call)
        &&& p.safe(fs, bytes, 7)
        &&& call == (Plain { pc: 54, x: args, paid: p.paid + 10, ..p })
        &&& calls(fs, call, trial)
    }),
{
    reveal(select_clock_code);
    let cmp = binary_by(fs, bytes, p, 11, 28, 11);
    let start = branch(fs, bytes, cmp, 57, 1, Words::Empty);
    let a = load(fs, bytes, start, 0);
    let b = load(fs, bytes, a, 1);
    let call = load(fs, bytes, b, 11);
    goes_on(fs, bytes, p, 3, cmp, 1, start);
    goes_on(fs, bytes, p, 4, start, 1, a);
    goes_on(fs, bytes, p, 5, a, 1, b);
    goes_on(fs, bytes, p, 6, b, 1, call);
    goes_walks(fs, bytes, p, 7, call);
    walks_run(fs, bytes, p, 7, call);
    call
}

/// The board's short trial stage charges exactly the original call plus
/// the selector edges and stores the returned mask in the original frame.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_trial(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (out: (Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 47,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        p.l[11] < 4, crate::native_k5::divisions(p.l[0], p.l[1]) == p.l[11],
    ensures ({
        let (q, steps) = out;
        &&& steps > 9 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& p.safe(fs, bytes, steps)
        &&& q == (Plain { pc: 60, l: p.l.update(8, q.l[8]), paid: q.paid, ..p })
        &&& q.paid - p.paid <= 16658
    }),
{
    reveal(clock_graph);
    let call = short_board_trial_entry(fs, bytes, trial, guard, neg, p);
    let (_, resumed, n) = trial_call_returns(fs, bytes, ops, clock, neg, word, trial, guard,
        inc, reader, board, call, Words::Empty, p.l[0], p.l[1], p.l[11]);
    let mask = resumed.x->Put_0;
    reveal(select_clock_code);
    let saved = store(fs, bytes, resumed, 8, mask, Words::Empty);
    let q = stepped(fs, bytes, saved);
    goes_on(fs, bytes, resumed, 1, saved, 1, q);
    goes_walks(fs, bytes, resumed, 2, q);
    walks_run(fs, bytes, resumed, 2, q);
    p.chain(fs, bytes, 7, call, n);
    p.chain(fs, bytes, 7 + n, resumed, 2);
    safe_chain(fs, bytes, p, 7, call, n);
    safe_chain(fs, bytes, p, 7 + n, resumed, 2);
    (q, 9 + n)
}

/// The ordinary mode consumes the same board trial if its budget covers it.
pub(super) proof fn short_board_trial_funded(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain,
    m: super::replay_link::ModeMachine, total: int) -> (out: (Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 47,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        p.l[11] < 4, crate::native_k5::divisions(p.l[0], p.l[1]) == p.l[11],
        super::replay_link::mode_poised(fs, total, m, p), p.paid + 16658 <= total,
    ensures ({
        let (q, steps) = out;
        &&& steps > 9 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& q == (Plain { pc: 60, l: p.l.update(8, q.l[8]), paid: q.paid, ..p })
        &&& q.paid - p.paid <= 16658
        &&& super::replay_link::mode_surely(fs, bytes, total, m, p, steps)
    }),
{
    let (q, n) = short_board_trial(fs, bytes, ops, clock, neg, word, trial, guard, inc, reader, board, p);
    let pfx = super::replay_link::mode_funded_call(fs, bytes, total, m, p, n, q);
    assert(pfx is None);
    (q, n)
}

/// Use the visited slot calls from the same observed PC47-to-PC60 run
/// to identify the bits in the mask actually stored by the selector.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_trial_mask_on_trace(fs: Seq<Function>, bytes: Seq<u8>, total: int,
    clock: usize, trial: usize, guard: usize, neg: usize, select: ClockSelect,
    p: Plain, q: Plain, v: Seq<ModeMachine>, answers: Seq<ModeAnswer>)
    requires select_clock_code(fs, clock, trial, guard, neg), select.trial_steps(fs, clock, trial),
        trial_graph(fs, trial, neg, called_at(fs, trial, 75),
            called_at(fs, trial, 146), called_at(fs, trial, 156)),
        select.child_visits(fs, trial, neg),
        p.id == clock && p.pc == 47 && p.l.len() == 15 && p.l[11] == 3,
        crate::native_k5::divisions(p.l[0], p.l[1]) == 3,
        q.id == clock && q.pc == 60 && q.h == p.h && q.used == p.used,
        p.run(fs, bytes, answers.len()) == Turn::Go(q) && p.safe(fs, bytes, answers.len()),
        q.paid <= total && q.h.len() <= 2_000_001,
        v.len() == answers.len() + 1 && mode_poised(fs, total, v[0], p),
        forall |i: int| 0 <= i < answers.len() ==> #[trigger] mode_host(fs, bytes, v[i], v[i + 1], answers[i]),
        ({
            let start = select.start().active;
            let stop = select.code.at[60].active;
            let m = v[0];
            let z = v[answers.len() as int];
            &&& m.id == start.id && m.vm == start.vm && m.slots == start.slots
            &&& z.id == stop.id && z.vm == stop.vm && z.slots == stop.slots
        }),
    ensures q.l[8] == select.trial_mask(),
        forall |slot: u64| 8 <= slot < 16 ==>
            #[trigger] slot_set(q.l[8], slot) == chain_seen(p.l[0], p.l[1], slot),
{
    let n = answers.len();
    super::replay_link::poised_live(fs, total, v[0], p);
    mode_exact_paid_prefix(fs, bytes, total, p, n, n, q, v, answers);
    let a = v[0];
    let b = v[n as int];
    assert(super::replay_link::valued(a.slots, p.l));
    assert(super::replay_link::valued(b.slots, q.l));
    let l = select.start().active.slots;
    assert(l.len() == 15 && l[0].value == p.l[0] && l[1].value == p.l[1] && l[11].value == 3);
    select.trials(fs, clock, trial, guard, neg);
    assert(select.code.at[60].active.slots[8].value == q.l[8]);
    select.record_visits(fs, trial, neg);
    reveal(ClockSelect::recorded);
    let used = called_at(fs, trial, 75);
    let slots = called_at(fs, trial, 146);
    let hard = called_at(fs, trial, 156);
    let (start, scan, rest) = choose |start: TrialStart, scan: FinalScan, rest: ProperScan|
        #[trigger] scan.trial_path(fs, trial, neg, used, slots, hard, start, select, rest);
    assert forall |slot: u64| 8 <= slot < 16 implies
        #[trigger] slot_set(q.l[8], slot) == chain_seen(p.l[0], p.l[1], slot) by {
        scan.exact_slot(fs, clock, trial, guard, neg, used, slots, hard, start, select, rest, slot);
    }
}

/// Each observed edge preserves the stack below both frame bases.
#[verifier::spinoff_prover]
proof fn ordinary_slot_stack_edge(fs: Seq<Function>, bytes: Seq<u8>, a: RowPoint, b: RowPoint, base: nat)
    requires a.vm_step(fs, bytes, b),
        base <= a.active.vm.frame.base && base <= b.active.vm.frame.base,
        a.active.vm.frame.base <= a.active.vm.stack.len(),
        b.active.vm.frame.base <= b.active.vm.stack.len(),
        matches!(a.active.kind(fs), Kind::Return | Kind::Finish) ==>
            a.callers.len() > 0 && a.callers.last().kind(fs) is Call,
    ensures crate::control::frame_prefix(a.active.vm.stack, b.active.vm.stack, base),
{
    let x = a.active.vm;
    let y = b.active.vm;
    let k = a.active.kind(fs);
    match k {
        Kind::Call(_) => {
            assert(a.call(fs, b));
            assert(y.stack == x.stack.take(y.frame.base as int));
        },
        Kind::Return | Kind::Finish => {
            assert(a.resume(fs, b));
            assert(y.stack == x.stack);
        },
        Kind::Local(_) | Kind::Op(_) | Kind::Text { .. } => {
            assert(k != Kind::Op(23));
            a.launch_vm_data(fs, bytes, b);
            let r = a.dispatch_input(fs, b);
            let (take, _, _) = crate::procedure::data_cost(k, PRIMITIVES@).unwrap();
            let left = x.stack.len() - take;
            assert(r.stack == y.stack && base <= left);
            if crate::procedure::buffer_kind(k) {
                assert(crate::procedure::can_invoke(k, PRIMITIVES@,
                    a.heaps.last().words().len() as usize, x.frame.base, x.stack, x.fuel));
                let result = choose |result| #[trigger] buffer_completion(k, bytes, &a.heaps.last(),
                    &b.heaps.last(), x.stack, y.stack, x.fuel, y.fuel, result, Ok(()));
                assert(buffer_completion(k, bytes, &a.heaps.last(), &b.heaps.last(), x.stack,
                    y.stack, x.fuel, y.fuel, result, Ok(())));
            }
            assert(y.stack.take(left) =~= x.stack.take(left));
            shorter_prefix(x.stack, y.stack, left as nat, base);
        },
        _ => {
            if k is If {
                assert(x.frame.base < x.stack.len());
                assert(y.stack =~= x.stack.drop_last());
            } else {
                assert(y.stack == x.stack);
            }
        },
    }
    assert(y.stack.take(base as int) =~= x.stack.take(base as int));
}

/// Preserve the original child input across the actual nested calls.
/// The heap history stays equal when the observed interval has no buffer step.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_slot_child_context(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, last: int)
    requires vm_prefix(fs, bytes, v), 0 <= first <= last < v.len(),
        forall |i: int| first <= i <= last ==> v[first].callers.len() <= (#[trigger] v[i]).callers.len(),
    ensures ({
        let d = v[first].callers.len();
        let base = v[first].active.vm.frame.base as nat;
        &&& base <= v[last].active.vm.frame.base
        &&& crate::control::frame_prefix(v[first].active.vm.stack, v[last].active.vm.stack, base)
        &&& forall |j: int| d <= j < v[last].callers.len() ==> base <= (#[trigger] v[last].callers[j]).vm.frame.base
        &&& v[first].heaps.len() <= v[last].heaps.len()
        &&& (v[last].heaps == v[first].heaps <==>
            forall |j: int| first <= j < last ==> !crate::procedure::buffer_kind((#[trigger] v[j]).active.kind(fs)))
    }),
    decreases last - first,
{
    let d = v[first].callers.len();
    let base = v[first].active.vm.frame.base as nat;
    vm_project(fs, bytes, v, last as nat);
    if first < last {
        let i = last - 1;
        ordinary_slot_child_context(fs, bytes, v, first, i);
        vm_project(fs, bytes, v, i as nat);
        let a = v[i];
        let b = v[last];
        let k = a.active.kind(fs);
        assert(a.vm_step(fs, bytes, b));
        match k {
            Kind::Call(_) => {
                assert(b.callers == a.callers.push(a.active));
                assert(a.active.vm.frame.base <= b.active.vm.frame.base);
            },
            Kind::Return | Kind::Finish => {
                assert(b.callers == a.callers.drop_last());
                assert(d <= a.callers.len() - 1);
                assert(b.active.vm.frame.base == a.callers.last().vm.frame.base);
                vm_trace(fs, v, i as nat).nested_progress(fs, bytes, i as nat);
                assert(a.active.linked(fs, a.callers, v[0].active));
            },
            Kind::Local(_) | Kind::Op(_) | Kind::Text { .. } => {
                assert(k != Kind::Op(23));
                a.launch_vm_data(fs, bytes, b);
                assert(b.callers == a.callers && b.active.vm.frame.base == a.active.vm.frame.base);
                assert(!crate::procedure::buffer_kind(k) ==> a.heaps == b.heaps);
            },
            _ => {
                assert(b.callers == a.callers && b.active.vm.frame.base == a.active.vm.frame.base);
            },
        }
        assert forall |j: int| d <= j < b.callers.len() implies
            base <= (#[trigger] b.callers[j]).vm.frame.base by {
            if j < a.callers.len() {
                assert(b.callers[j] == a.callers[j]);
            } else {
                assert(b.callers[j] == a.active);
            }
        }
        ordinary_slot_stack_edge(fs, bytes, a, b, base);
    }
}

proof fn ordinary_slot_graph_frame(fs: Seq<Function>, slots: usize, reachable: Seq<bool>, a: RowFrame)
    requires ordinary_slot_call_graph(fs, slots, reachable), ordinary_slot_member(reachable, a.id),
        a.id < fs.len(), a.vm.frame.pc < fs[a.id as int].code@.len(),
    ensures ({
        let op = a.kind(fs);
        let code = fs[a.id as int].code@;
        let pc = a.vm.frame.pc as int;
        &&& match op {
            Kind::Call(child) => ordinary_slot_member(reachable, child),
            _ => true,
        }
        &&& crate::procedure::buffer_kind(op) ==>
            op is Text && pc + 1 < code.len() && code[pc + 1].kind == Kind::Op(23)
    }),
{
    reveal(ordinary_slot_call_graph);
    assert(slot_child_code(fs, a.id as int, reachable));
    assert(slot_child_ok(fs[a.id as int].code@, a.vm.frame.pc as int, reachable));
}

#[verifier::spinoff_prover]
proof fn ordinary_slot_graph_active(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, last: int, slots: usize, reachable: Seq<bool>)
    requires vm_prefix(fs, bytes, v), ordinary_slot_call_graph(fs, slots, reachable),
        0 <= first <= last < v.len(), v[first].active.id == slots,
        forall |i: int| first <= i <= last ==> v[first].callers.len() <= (#[trigger] v[i]).callers.len(),
    ensures ordinary_slot_member(reachable, v[last].active.id),
        forall |j: int| v[first].callers.len() <= j < v[last].callers.len() ==>
            ordinary_slot_member(reachable, (#[trigger] v[last].callers[j]).id),
    decreases last - first,
{
    reveal(ordinary_slot_call_graph);
    if first < last {
        let i = last - 1;
        let a = v[i];
        let b = v[last];
        let depth = v[first].callers.len();
        ordinary_slot_graph_active(fs, bytes, v, first, i, slots, reachable);
        vm_project(fs, bytes, v, i as nat);
        vm_trace(fs, v, i as nat).nested_progress(fs, bytes, i as nat);
        assert(a.active.linked(fs, a.callers, v[0].active));
        ordinary_slot_graph_frame(fs, slots, reachable, a.active);
        RowTrace::launch_vm_step(fs, bytes, v, i);
        match a.active.kind(fs) {
            Kind::Call(child) => {
                assert(b.active.id == child && a.call(fs, b));
            },
            Kind::Return | Kind::Finish => {
                assert(a.resume(fs, b) && a.callers.len() - 1 >= depth);
                assert(ordinary_slot_member(reachable, a.callers.last().id));
            },
            _ => {},
        }
        assert forall |j: int| depth <= j < b.callers.len() implies
            ordinary_slot_member(reachable, (#[trigger] b.callers[j]).id) by {
            if j < a.callers.len() {
                assert(b.callers[j] == a.callers[j]);
            } else {
                assert(b.callers[j] == a.active);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_slot_graph_no_buffer(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, last: int, slots: usize, reachable: Seq<bool>)
    requires vm_prefix(fs, bytes, v), ordinary_slot_call_graph(fs, slots, reachable),
        0 <= first <= last < v.len(), v[first].active.id == slots,
        matches!(v.index(last).active.kind(fs), Kind::Return | Kind::Finish),
        forall |i: int| first <= i <= last ==> v[first].callers.len() <= (#[trigger] v[i]).callers.len(),
    ensures forall |i: int| first <= i < last ==>
        !crate::procedure::buffer_kind((#[trigger] v[i]).active.kind(fs)),
{
    assert forall |i: int| first <= i < last implies
        !crate::procedure::buffer_kind((#[trigger] v[i]).active.kind(fs)) by {
        let a = v[i];
        let b = v[i + 1];
        if crate::procedure::buffer_kind(a.active.kind(fs)) {
            ordinary_slot_graph_active(fs, bytes, v, first, i, slots, reachable);
            vm_project(fs, bytes, v, i as nat);
            vm_trace(fs, v, i as nat).nested_progress(fs, bytes, i as nat);
            assert(a.active.linked(fs, a.callers, v[0].active));
            ordinary_slot_graph_frame(fs, slots, reachable, a.active);
            RowTrace::launch_vm_step(fs, bytes, v, i);
            a.launch_vm_data(fs, bytes, b);
            assert(b.active.kind(fs) == Kind::Op(23));
            if i + 1 < last {
                RowTrace::launch_vm_step(fs, bytes, v, i + 1);
            }
        }
    }
}

/// Recover the short slot call and its mask store from an ordinary
/// execution. The return index is selected by saved frame depth.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_slot_return(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    start: int, limit: int, trial: usize, slots: usize, hard: usize) -> (back: int)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        trial_dispatch_code(fs, trial, slots, hard),
        0 <= start <= limit < path.v.len(),
        ({
            let a = path.v[start];
            let end = path.v[limit];
            &&& a.active.id == trial && a.active.vm.frame.pc == 142
            &&& a.active.slots.len() == 14
            &&& end.callers.len() <= a.callers.len()
            &&& matches!(end.active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let v = path.v;
        let call = start + 4;
        let a = v[start];
        let c = v[call];
        let entered = v[call + 1];
        let exit = v[back - 1];
        let resumed = v[back];
        let saved = v[back + 1];
        let l = a.active.slots;
        &&& call + 1 < back < limit
        &&& RowTrace::ordinary_shallower(v, call + 1).index_of_first(true) == Some(back - call - 1)
        &&& string_local(fs, trial, v[start], v[start + 1])
        &&& string_local(fs, trial, v[start + 1], v[start + 2])
        &&& string_local(fs, trial, v[start + 2], v[start + 3])
        &&& string_local(fs, trial, v[start + 3], c)
        &&& c.active.id == trial && c.active.vm.frame.pc == 146 && c.callers == a.callers
        &&& c.active.slots == l && c.heaps == a.heaps
        &&& c.active.vm.stack == a.active.vm.stack.push(l[8]).push(l[0]).push(l[1]).push(l[9])
        &&& c.active.vm.fuel + 4 == a.active.vm.fuel
        &&& c.call(fs, entered) && entered.active.id == slots && entered.active.vm.frame.pc == 0
        &&& entered.active.slots.take(4) == seq![l[8], l[0], l[1], l[9]]
        &&& entered.active.vm.stack == a.active.vm.stack && entered.heaps == c.heaps
        &&& entered.active.vm.fuel + 8 == a.active.vm.fuel
        &&& path.seg[start] == path.seg[call] && path.seg[call] == path.seg[call + 1]
        &&& exit.active.id == slots && exit.callers == c.callers.push(c.active)
        &&& exit.callers == entered.callers
        &&& (forall |j: int| call + 1 <= j < back ==>
            entered.callers.len() <= (#[trigger] v[j]).callers.len())
        &&& exit.active.vm.frame.base == entered.active.vm.frame.base
        &&& exit.active.vm.frame.depth == entered.active.vm.frame.depth
        &&& exit.active.vm.stack == entered.active.vm.stack.push(exit.active.vm.stack.last())
        &&& (forall |j: int| call + 1 <= j < back - 1 ==>
            !crate::procedure::buffer_kind((#[trigger] v[j]).active.kind(fs)))
            ==> exit.heaps == entered.heaps
        &&& exit.resume(fs, resumed) && exit.heaps == resumed.heaps
        &&& exit.active.vm.fuel <= entered.active.vm.fuel
        &&& resumed.active.id == trial && resumed.active.vm.frame.pc == 147 && resumed.callers == a.callers
        &&& resumed.active.slots == l && resumed.active.vm.stack == exit.active.vm.stack
        &&& resumed.active.vm.fuel == exit.active.vm.fuel
        &&& string_local(fs, trial, resumed, saved) && saved.active.vm.frame.pc == 148
        &&& saved.active.slots == l.update(8, exit.active.vm.stack.last())
        &&& saved.active.vm.stack == a.active.vm.stack
        &&& saved.active.vm.fuel + 1 == exit.active.vm.fuel
        &&& path.seg[back - 1] == path.seg[back] && path.seg[back] == path.seg[back + 1]
    }),
{
    let v = path.v;
    let a = v[start];
    let l = a.active.slots;
    let id = trial as int;
    assert(fs[id].code@[142].kind == Kind::Local(Get(8))
        && fs[id].code@[143].kind == Kind::Local(Get(0))
        && fs[id].code@[144].kind == Kind::Local(Get(1))
        && fs[id].code@[145].kind == Kind::Local(Get(9))
        && fs[id].code@[146].kind == Kind::Call(slots)
        && fs[id].code@[147].kind == Kind::Local(Set(8))
        && fs[slots as int].args == 4
        && fs[id].code@.len() > 159) by { reveal(trial_dispatch_code); }
    RowTrace::parse_recover_line_local(fs, bytes, v, start, limit);
    assert(v[start + 1].active.vm.frame.pc == 143);
    RowTrace::parse_recover_line_local(fs, bytes, v, start + 1, limit);
    assert(v[start + 2].active.vm.frame.pc == 144);
    RowTrace::parse_recover_line_local(fs, bytes, v, start + 2, limit);
    assert(v[start + 3].active.vm.frame.pc == 145);
    RowTrace::parse_recover_line_local(fs, bytes, v, start + 3, limit);
    let i = start + 4;
    let c = v[i];
    assert(c.active.vm.frame.pc == 146 && c.active.kind(fs) == Kind::Call(slots));
    assert(i < limit);
    let back = RowTrace::ordinary_walk_call_return(fs, bytes, v, i, limit);
    let entered = v[i + 1];
    let exit = v[back - 1];
    let resumed = v[back];
    assert(entered.active.slots.take(4) =~= seq![l[8], l[0], l[1], l[9]]);
    let last = (back - 1) as nat;
    vm_project(fs, bytes, v, last);
    let prefix = vm_trace(fs, v, last);
    prefix.nested_progress(fs, bytes, last);
    assert(exit.active.linked(fs, exit.callers, v[0].active));
    assert(exit.callers.last() == c.active);
    assert(exit.active.id == slots);
    assert(exit.active.vm.frame.base == entered.active.vm.frame.base);
    assert(exit.active.vm.frame.depth == entered.active.vm.frame.depth) by {
        vm_project(fs, bytes, v, (i + 1) as nat);
        assert(exit.callers == entered.callers);
    }
    assert forall |j: int| i + 1 <= j <= back - 1 implies
        entered.callers.len() <= (#[trigger] v[j]).callers.len() by {
        assert(entered.callers.len() == c.callers.len() + 1);
    }
    ordinary_slot_child_context(fs, bytes, v, i + 1, back - 1);
    assert(step_result::<()>(fs, slots as int, exit.active.vm, exit.active.vm, Ok(ReplayProgress::Returned)));
    assert(exit.active.vm.stack.len() == exit.active.vm.frame.base + 1);
    assert(entered.active.vm.frame.base == entered.active.vm.stack.len());
    assert(exit.active.vm.stack.take(exit.active.vm.frame.base as int) == entered.active.vm.stack);
    assert(exit.active.vm.stack =~= entered.active.vm.stack.push(exit.active.vm.stack.last()));
    RowTrace::ordinary_parse_fuel(fs, bytes, v, i + 1, back - 1);
    assert(resumed.active.vm.stack == exit.active.vm.stack && resumed.active.vm.fuel == exit.active.vm.fuel);
    RowTrace::parse_recover_line_local(fs, bytes, v, back, limit);
    let seg = path.seg;
    assert forall |k: int| start <= k < i + 1 implies #[trigger] seg[k] == seg[k + 1] by {
        assert(RowTrace::ordinary_operation(fs, bytes, v[k], v[k + 1], seg[k], seg[k + 1]));
    }
    assert(RowTrace::ordinary_operation(fs, bytes, exit, resumed, seg[back - 1], seg[back]));
    assert(RowTrace::ordinary_operation(fs, bytes, resumed, v[back + 1], seg[back], seg[back + 1]));
    back
}

/// Project a local or numeric instruction onto the same ordinary edge.
#[verifier::spinoff_prover]
proof fn ordinary_trial_operand(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath, i: int)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= i < path.v.len() - 1,
        matches!(path.v.index(i).active.kind(fs), Kind::Local(_) | Kind::Op(0..=11)),
    ensures ({
        let a = path.v[i];
        let b = path.v[i + 1];
        &&& b.active.id == a.active.id && b.active.vm.frame.pc == a.active.vm.frame.pc + 1
        &&& match a.active.kind(fs) {
            Kind::Local(_) => string_local(fs, a.active.id, a, b),
            Kind::Op(_) => a.heaps == b.heaps && a.callers == b.callers
                && a.active.slots == b.active.slots && blank_op(fs, a.active.id, a.active.vm, b.active.vm),
            _ => false,
        }
    }),
{
    let a = path.v[i];
    let b = path.v[i + 1];
    let k = a.active.kind(fs);
    RowTrace::launch_vm_step(fs, bytes, path.v, i);
    if let Kind::Op(op) = k {
        RowTrace::ordinary_operation_on(fs, bytes, path.v, path.seg, i);
        assert(record_result(k, a.active.vm, b.active.vm, &path.seg[i], &path.seg[i + 1]));
        RowTrace::launch_vm_numeric(fs, bytes, a, b, op);
        reveal(blank_op);
    } else {
        a.launch_vm_data(fs, bytes, b);
    }
}

/// Locate the short dispatch by the comparison made in the active frame.
#[verifier::spinoff_prover]
proof fn ordinary_trial_short_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, trial: usize, slots: usize, hard: usize)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        trial_dispatch_code(fs, trial, slots, hard),
        0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        path.v[first].active.id == trial, path.v[first].active.vm.frame.pc == 138,
        path.v[first].active.slots.len() == 14, path.v[first].active.slots[2].value < 4,
    ensures first + 4 <= limit,
        ({
            let v = path.v;
            &&& string_local(fs, trial, v[first], v[first + 1])
            &&& string_local(fs, trial, v[first + 1], v[first + 2])
            &&& blank_op(fs, trial, v[first + 2].active.vm, v[first + 3].active.vm)
            &&& v[first + 2].heaps == v[first + 3].heaps
            &&& v[first + 2].callers == v[first + 3].callers
            &&& v[first + 2].active.slots == v[first + 3].active.slots
            &&& v[first + 2].active.id == trial && v[first + 3].active.id == trial
            &&& v[first + 3].active.vm.stack.last().value != 0
            &&& string_dispatch(fs, trial, v[first + 3], v[first + 4])
            &&& v[first + 4].active.id == trial && v[first + 4].active.vm.frame.pc == 142
            &&& v[first + 4].active.slots == v[first].active.slots
            &&& v[first + 4].callers == v[first].callers
        }),
{
    reveal(trial_dispatch_code);
    let v = path.v;
    let a = v[first];
    let c = fs[trial as int].code@;
    assert(c[138].kind == L(Get(2)) && c[139].kind == L(Push(4)) && c[140].kind == Op(11)
        && c[141].kind == If(153));
    RowTrace::parse_recover_line_local(fs, bytes, v, first, limit);
    RowTrace::parse_recover_line_local(fs, bytes, v, first + 1, limit);
    assert(first + 2 < limit);
    ordinary_trial_operand(fs, bytes, path, first + 2);
    let n = v[first + 2];
    let test = v[first + 3];
    assert(n.active.vm.stack == a.active.vm.stack.push(a.active.slots[2]).push(arg(4)));
    reveal(blank_op);
    assert(crate::audit_rules::word_result(11, a.active.slots[2].value, 4, test.active.vm.stack.last().value));
    RowTrace::parse_recover_line_control(fs, bytes, v, first + 3, limit);
}

/// Follow the caller from the actual restored frame to the end of its short branch.
#[verifier::spinoff_prover]
proof fn ordinary_trial_short_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    back: int, limit: int, trial: usize, slots: usize, hard: usize)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        trial_dispatch_code(fs, trial, slots, hard),
        0 <= back <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        path.v[back].active.id == trial, path.v[back].active.vm.frame.pc == 147,
    ensures back + 6 <= limit,
        ({
            let v = path.v;
            &&& string_local(fs, trial, v[back], v[back + 1])
            &&& string_local(fs, trial, v[back + 1], v[back + 2])
            &&& string_local(fs, trial, v[back + 2], v[back + 3])
            &&& blank_op(fs, trial, v[back + 3].active.vm, v[back + 4].active.vm)
            &&& v[back + 3].heaps == v[back + 4].heaps
            &&& v[back + 3].callers == v[back + 4].callers
            &&& v[back + 3].active.slots == v[back + 4].active.slots
            &&& v[back + 3].active.id == trial && v[back + 4].active.id == trial
            &&& string_local(fs, trial, v[back + 4], v[back + 5])
            &&& string_dispatch(fs, trial, v[back + 5], v[back + 6])
            &&& v[back + 6].active.vm.frame.pc == 159
        }),
{
    reveal(trial_dispatch_code);
    let v = path.v;
    let c = fs[trial as int].code@;
    assert(c[147].kind == L(Set(8)) && c[148].kind == L(Get(9)) && c[149].kind == L(Push(1))
        && c[150].kind == Op(0) && c[151].kind == L(Set(9)) && c[152].kind == Kind::Else(159));
    RowTrace::parse_recover_line_local(fs, bytes, v, back, limit);
    RowTrace::parse_recover_line_local(fs, bytes, v, back + 1, limit);
    RowTrace::parse_recover_line_local(fs, bytes, v, back + 2, limit);
    assert(back + 3 < limit);
    ordinary_trial_operand(fs, bytes, path, back + 3);
    RowTrace::parse_recover_line_local(fs, bytes, v, back + 4, limit);
    assert(back + 5 < limit);
    RowTrace::launch_vm_step(fs, bytes, v, back + 5);
}

/// Project the executed short branch, including its selected child and
/// the restored caller, onto the existing dispatch certificate.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_short_dispatch(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, trial: usize, slots: usize, hard: usize)
    -> (out: (int, TrialDispatch))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        trial_dispatch_code(fs, trial, slots, hard),
        clock_slots_closed(fs, slots),
        0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            let end = path.v[limit];
            &&& a.active.id == trial && a.active.vm.frame.pc == 138 && a.active.slots.len() == 14
            &&& a.active.slots[2].value < 4 && end.callers.len() <= a.callers.len()
            &&& matches!(end.active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (back, dispatch) = out;
        let v = path.v;
        let before = v[first].active.slots;
        let after = v[back + 6].active.slots;
        &&& first + 9 < back && back + 6 <= limit
        &&& RowTrace::ordinary_shallower(v, first + 9).index_of_first(true) == Some(back - first - 9)
        &&& dispatch.code.at.len() == 160 && dispatch.code.ready.len() == 160
        &&& dispatch.start() == v[first] && dispatch.end() == v[back + 6]
        &&& dispatch.code.at[146] == v[first + 8] && dispatch.code.at[147] == v[back]
        &&& dispatch.entered == v[first + 9] && dispatch.exit == v[back - 1]
        &&& v[first + 8].call(fs, v[first + 9]) && v[back - 1].resume(fs, v[back])
        &&& dispatch.steps(fs, trial, slots, hard)
        &&& dispatch.cost() == 23 + v[first + 9].active.vm.fuel - v[back - 1].active.vm.fuel
        &&& sum_frame(v[first], v[back + 6], 159, dispatch.cost())
        &&& v[back + 6].heaps == v[first].heaps
        &&& after == before.update(8, v[back - 1].active.vm.stack.last()).update(9, after[9])
        &&& after[9].value == before[9].value.wrapping_add(1)
    }),
{
    reveal(clock_slots_closed);
    let reachable = choose |members: Seq<bool>| #[trigger]
        ordinary_slot_call_graph(fs, slots, members);
    let v = path.v;
    ordinary_trial_short_head(fs, bytes, path, first, limit, trial, slots, hard);
    let back = ordinary_short_slot_return(fs, bytes, path, first + 4, limit, trial, slots, hard);
    ordinary_trial_short_tail(fs, bytes, path, back, limit, trial, slots, hard);
    let entered = v[first + 9];
    let exit = v[back - 1];
    ordinary_slot_graph_no_buffer(fs, bytes, v, first + 9, back - 1, slots, reachable);
    assert(entered.heaps == exit.heaps);

    // Slots for unvisited PCs cannot witness any edge of the short branch.
    let at = Seq::new(160, |pc: int| {
        if 138 <= pc <= 146 {
            v[first + pc - 138]
        } else if 147 <= pc <= 152 {
            v[back + pc - 147]
        } else if pc == 159 {
            v[back + 6]
        } else {
            v[first]
        }
    });
    let ready = Seq::new(at.len(), |pc: int| at[pc].active.vm);
    let code = SumPart { at, ready };
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| (138 <= pc < 141 || 142 <= pc < 146 || 147 <= pc < 152)
        implies #[trigger] code.edge(fs, trial, pc) by {
        if pc == 140 || pc == 150 {
            let i = if pc == 140 { first + 2 } else { back + 3 };
            assert(at[pc] == v[i] && at[pc + 1] == v[i + 1]);
            reveal(trial_dispatch_code);
            if pc == 140 {
                assert(v[i].active.vm.frame.pc == 140 && v[i].active.kind(fs) == Op(11));
            } else {
                assert(v[i].active.vm.frame.pc == 150 && v[i].active.kind(fs) == Op(0));
            }
        } else {
            assert(string_local(fs, trial, at[pc], at[pc + 1]));
        }
    }
    let dispatch = TrialDispatch { code, entered, exit };
    reveal(TrialDispatch::steps);
    assert(dispatch.steps(fs, trial, slots, hard));
    dispatch.advance(fs, trial, slots, hard);
    (back, dispatch)
}

pub(super) open spec fn ordinary_proper_scalar_edge(fs: Seq<Function>, v: Seq<RowPoint>, first: int, id: usize,
    lo: int, pc: int) -> bool
{
    let at = first + pc - lo;
    let a = v[at];
    let b = v[at + 1];
    &&& a.active.id == id && a.active.vm.frame.pc == pc
    &&& b.active.id == id && b.active.vm.frame.pc == pc + 1
    &&& match a.active.kind(fs) {
        Kind::Local(_) => string_local(fs, id, a, b),
        Kind::Op(n) => n < 12 && a.heaps == b.heaps && a.callers == b.callers
            && a.active.slots == b.active.slots && blank_op(fs, id, a.active.vm, b.active.vm),
        _ => false,
    }
}

/// Recover a straight sequence of scalar instructions before the
/// terminal snapshot. Its points retain the original trace indices.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_proper_scalar_run(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, lo: int, hi: int)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= first <= limit < path.v.len(), 0 <= lo <= hi < fs[id as int].code@.len(),
        id < fs.len(), path.v[first].active.id == id, path.v[first].active.vm.frame.pc == lo,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        forall |pc: int| lo <= pc < hi ==> {
            let op = (#[trigger] fs[id as int].code@[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
    ensures first + hi - lo <= limit,
        path.v[first + hi - lo].active.vm.frame.pc == hi,
        path.v[first + hi - lo].active.id == id,
        path.v[first + hi - lo].callers == path.v[first].callers,
        path.v[first + hi - lo].heaps == path.v[first].heaps,
        path.v[first + hi - lo].files == path.v[first].files,
        forall |pc: int| lo <= pc < hi ==> #[trigger] ordinary_proper_scalar_edge(fs, path.v, first, id, lo, pc),
    decreases hi - lo,
{
    let v = path.v;
    if lo < hi {
        ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, lo, hi - 1);
        let at = first + hi - 1 - lo;
        assert(v[at].active.kind(fs) == fs[id as int].code@[hi - 1].kind);
        assert(at < limit);
        RowTrace::launch_vm_step(fs,bytes,v,at);
        assert(v[at].files == v[at+1].files);
        ordinary_trial_operand(fs, bytes, path, at);
        assert(ordinary_proper_scalar_edge(fs, v, first, id, lo, hi - 1));
        assert(v[at + 1].callers == v[at].callers);
        assert(v[at + 1].heaps == v[at].heaps);
    }
}

/// Link the selected mask branch to its actual next Euclidean guard or
/// to the shared return path. The result uses the production tail contract.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_proper_trial_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, slots: usize, hard: usize,
    dispatch: TrialDispatch) -> (out: (int, TrialDispatch))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        proper_scan_code(fs, id, neg), 0 <= first <= limit < path.v.len(),
        dispatch.steps(fs, id, slots, hard),
        dispatch.code.at.len() == 160, dispatch.code.ready.len() == 160,
        dispatch.end() == path.v[first],
        ({
            let a = path.v[first].active;
            &&& a.id == id && a.vm.frame.pc == 159
            &&& a.slots.len() == 14 && a.slots[1].value > 0
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let v = path.v;
        let (next, certified) = out;
        let a = v[first];
        let b = v[next];
        let full = a.active.slots[8].value == 65280;
        &&& next == first + if full {5int} else {13int}
        &&& next <= limit
        &&& certified.code.at.take(160) == dispatch.code.at
        &&& certified.code.ready.take(160) == dispatch.code.ready
        &&& certified.start() == dispatch.start()
        &&& certified.code.at[146] == dispatch.code.at[146]
        &&& certified.code.at[147] == dispatch.code.at[147]
        &&& certified.entered == dispatch.entered && certified.exit == dispatch.exit
        &&& certified.steps(fs, id, slots, hard)
        &&& certified.tail_steps(fs, id, b, full)
        &&& b.active.id == id && b.heaps == a.heaps
        &&& if full {
            sum_frame(a, b, 174, 7) && b.active.slots == a.active.slots
        } else {
            let l = a.active.slots;
            let m = b.active.slots;
            &&& sum_frame(a, b, 132, 18) && m.len() == 14
            &&& m == l.update(0, l[1]).update(1, m[5]).update(5, m[5])
            &&& m[5].value == l[0].value % l[1].value
        }
    }),
{
    reveal(proper_scan_code);
    let v = path.v;
    let c = fs[id as int].code@;
    let a = v[first];
    assert forall |p: int| 159 <= p < 162 || 165 <= p < 173 implies {
        let op = (#[trigger] c[p]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {};
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 159, 162);
    let check = v[first + 2];
    let branch = v[first + 3];
    assert(ordinary_proper_scalar_edge(fs, v, first, id, 159, 159));
    assert(ordinary_proper_scalar_edge(fs, v, first, id, 159, 160));
    assert(ordinary_proper_scalar_edge(fs, v, first, id, 159, 161));
    assert(check.active.vm.stack == a.active.vm.stack.push(a.active.slots[8]).push(arg(65280)));
    reveal(blank_op);
    assert(crate::audit_rules::word_result(10, a.active.slots[8].value, 65280, branch.active.vm.stack.last().value));
    RowTrace::parse_recover_line_control(fs, bytes, v, first + 3, limit);
    let full = a.active.slots[8].value == 65280;
    let next = if full { first + 5 } else { first + 13 };
    if full {
        assert(v[first + 4].active.vm.frame.pc == 163 && first + 4 < limit);
        RowTrace::launch_vm_step(fs, bytes, v, first + 4);
    } else {
        assert(v[first + 4].active.vm.frame.pc == 165);
        ordinary_proper_scalar_run(fs, bytes, path, first + 4, limit, id, 165, 173);
        RowTrace::parse_recover_line_control(fs, bytes, v, first + 12, limit);
    }
    let extra = Seq::new(14, |i: int| {
        let pc = 160 + i;
        if pc <= 162 { v[first + pc - 159] }
        else if pc == 163 && full { v[first + 4] }
        else if pc >= 165 && !full { v[first + 4 + pc - 165] }
        else { a }
    });
    let code = SumPart {
        at: dispatch.code.at + extra,
        ready: dispatch.code.ready + Seq::new(14, |i: int| extra[i].active.vm),
    };
    assert(code.at.take(160) =~= dispatch.code.at);
    assert(code.ready.take(160) =~= dispatch.code.ready);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 159 <= pc < 162 || !full && 165 <= pc < 173
        implies #[trigger] code.edge(fs, id, pc) by {
        let (start, lo) = if pc < 162 { (first, 159int) } else { (first + 4, 165int) };
        assert(ordinary_proper_scalar_edge(fs, v, start, id, lo, pc));
        let index = start + pc - lo;
        assert(code.at[pc] == v[index] && code.at[pc + 1] == v[index + 1]);
        assert(v[index].active.vm.frame.pc == pc);
    }
    let certified = TrialDispatch { code, ..dispatch };
    reveal(TrialDispatch::steps);
    assert forall |pc: int| 138 <= pc < 159 && dispatch.code.edge(fs, id, pc)
        implies #[trigger] code.edge(fs, id, pc) by {
        assert(code.at[pc] == dispatch.code.at[pc]);
        assert(code.at[pc + 1] == dispatch.code.at[pc + 1]);
        assert(code.ready[pc] == dispatch.code.ready[pc]);
    }
    assert(certified.steps(fs, id, slots, hard));
    reveal(TrialDispatch::tail_steps);
    assert(certified.tail_steps(fs, id, v[next], full));
    certified.tail(fs, id, neg, v[next], full);
    (next, certified)
}

/// Project the decoded Boolean helper without changing the observed segment.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_not(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    call: int, limit: int, neg: usize) -> (n: NegCall)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= call < limit < path.v.len(), neg_code(fs, neg),
        path.v[call].active.kind(fs) == Call(neg),
        path.v[limit].callers.len() <= path.v[call].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures call + 5 <= limit, n.caller == path.v[call], n.next == path.v[call + 5],
        n.steps(fs, neg),
        n.next.files == n.caller.files,
{
    let v = path.v;
    RowTrace::launch_vm_step(fs, bytes, v, call);
    let entry = call + 1;
    assert(v[call].call(fs, v[entry]));
    ordinary_proper_scalar_run(fs, bytes, path, entry, limit, neg, 0, 3);
    assert(ordinary_proper_scalar_edge(fs, v, entry, neg, 0, 0));
    assert(ordinary_proper_scalar_edge(fs, v, entry, neg, 0, 1));
    assert(ordinary_proper_scalar_edge(fs, v, entry, neg, 0, 2));
    let exit = entry + 3;
    assert(v[exit].active.kind(fs) == Finish && v[exit].callers == v[entry].callers);
    assert(exit < limit);
    RowTrace::launch_vm_step(fs, bytes, v, exit);
    assert(v[exit].resume(fs, v[exit + 1]));
    assert(v[call].files == v[entry].files && v[exit].files == v[exit+1].files);
    let n = NegCall::ordinary_make(v, call);
    reveal(NegCall::steps);
    assert(n.steps(fs, neg));
    n
}

/// Locate a loop's zero test and its actual destination.
/// Recover a guard once the five relevant decoded operations are known.
#[verifier::spinoff_prover]
proof fn ordinary_euclid_guard_decoded(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, pc: int, slot: usize, stop: int)
    -> (out: (int, EuclidGuard))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= first <= limit < path.v.len(),
        id < fs.len(), neg_code(fs,neg),
        0 <= pc && pc+6 <= usize::MAX && 0 <= stop <= usize::MAX, ({
            let c = fs[id as int].code@;
            &&& pc+6 < c.len() && stop < c.len()
            &&& c[pc].kind == Kind::Loop && c[pc+1].kind == Kind::Local(Local::Get(slot))
            &&& c[pc+2].kind == Kind::Call(neg) && c[pc+3].kind == Kind::If((pc+6) as usize)
            &&& c[pc+4].kind == Kind::Break(stop as usize)
        }),
        ({
            let a = path.v[first];
            let end = path.v[limit];
            &&& a.active.id == id && a.active.vm.frame.pc == pc && slot < a.active.slots.len()
            &&& end.callers.len() <= a.callers.len()
            &&& matches!(end.active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, guard) = out;
        let a = path.v[first];
        let b = path.v[next];
        let zero = a.active.slots[slot as int].value == 0;
        &&& next == first + if zero {9int} else {8int}
        &&& next <= limit && guard.head == a
        &&& guard.load == path.v[first+1] && guard.negation.caller == path.v[first+2]
        &&& guard.negation.next == path.v[first+7] && guard.branch == path.v[first+8]
        &&& guard.scan_steps(fs, id, neg, b, zero, pc)
        &&& b.active.id == id && b.active.slots == a.active.slots && b.heaps == a.heaps
        &&& sum_frame(a, b, if zero {stop} else {pc + 6}, 10)
    }),
{
    let v = path.v;
    let a = v[first];
    RowTrace::parse_recover_line_control(fs, bytes, v, first, limit);
    assert(v[first + 1].active.vm.frame.pc == pc + 1);
    RowTrace::parse_recover_line_local(fs, bytes, v, first + 1, limit);
    let call = first + 2;
    assert(v[call].active.kind(fs) == Call(neg) && call < limit);
    let n = ordinary_short_child_not(fs, bytes, path, call, limit, neg);
    n.advance(fs, neg);
    let branch = call + 5;
    let zero = a.active.slots[slot as int].value == 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, branch, limit);
    let after = branch + 1;
    let next = after + if zero {1int} else {0int};
    if zero {
        assert(v[after].active.vm.frame.pc == pc + 4);
        RowTrace::parse_recover_line_control(fs, bytes, v, after, limit);
    }
    let guard = EuclidGuard { head: a, load: v[first + 1], negation: n, branch: v[after] };
    reveal(EuclidGuard::scan_steps);
    assert(guard.scan_steps(fs, id, neg, v[next], zero, pc));
    guard.scan_test(fs, id, neg, v[next], zero, pc, slot, stop);
    (next, guard)
}

/// Preserve the PC132 and PC20 users of the original guard proof.
#[verifier::spinoff_prover]
proof fn ordinary_proper_guard(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, pc: int, slot: usize, stop: int)
    -> (out: (int, EuclidGuard))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= first <= limit < path.v.len(),
        (pc == 132 && slot == 1 && stop == 174 && proper_scan_code(fs, id, neg))
            || (pc == 20 && slot == 13 && stop == 43 && slots_three_code(fs, id, neg)),
        ({
            let a = path.v[first];
            let end = path.v[limit];
            &&& a.active.id == id && a.active.vm.frame.pc == pc && slot < a.active.slots.len()
            &&& end.callers.len() <= a.callers.len()
            &&& matches!(end.active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, guard) = out;
        let a = path.v[first];
        let b = path.v[next];
        let zero = a.active.slots[slot as int].value == 0;
        &&& next == first + if zero {9int} else {8int}
        &&& next <= limit && guard.head == a
        &&& guard.scan_steps(fs, id, neg, b, zero, pc)
        &&& b.active.id == id && b.active.slots == a.active.slots && b.heaps == a.heaps
        &&& sum_frame(a, b, if zero {stop} else {pc + 6}, 10)
    }),
{
    reveal(proper_scan_code);
    reveal(slots_three_code);
    ordinary_euclid_guard_decoded(fs,bytes,path,first,limit,id,neg,pc,slot,stop)
}


#[verifier::spinoff_prover]
proof fn ordinary_proper_output(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (output: SumPart)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        proper_scan_code(fs, id, neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id, path.v[first].active.vm.frame.pc == 174,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures first + 3 <= limit, output.steps(fs, id, 174, 177),
        output.at[174] == path.v[first], output.at[177] == path.v[first + 3],
        path.v[first + 3].active.id == id && path.v[first + 3].active.vm.frame.pc == 177,
{
    reveal(proper_scan_code);
    let v = path.v;
    let c = fs[id as int].code@;
    assert forall |pc: int| 174 <= pc < 177 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {};
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 174, 177);
    let output = SumPart::ordinary_projection(fs, v, first, 174, 177, 177, 0);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 174 <= pc < 177 implies #[trigger] output.edge(fs, id, pc) by {
        assert(ordinary_proper_scalar_edge(fs, v, first, id, 174, pc));
        assert(output.at[pc] == v[first + pc - 174]);
        assert(output.at[pc + 1] == v[first + pc + 1 - 174]);
    }
    output
}

pub(super) struct ShortTrialVisit {
    pub call: int,
    pub back: int,
}

impl ShortTrialVisit {
    /// The child interval is inclusive, from call + 1 through back - 1.
    pub(super) open spec fn on_path(self, fs: Seq<Function>, v: Seq<RowPoint>,
        first: int, finish: int, round: TrialDispatch) -> bool
    {
        let call = self.call;
        let back = self.back;
        &&& 0 <= first <= call < call + 1 < back < finish < v.len()
        &&& RowTrace::ordinary_shallower(v, call + 1).index_of_first(true) == Some(back - call - 1)
        &&& round.code.at[146] == v[call] && round.code.at[147] == v[back]
        &&& round.entered == v[call + 1] && round.exit == v[back - 1]
        &&& v[call].call(fs, v[call + 1]) && v[back - 1].resume(fs, v[back])
    }
}

/// The initial divisor test is shared by all four short child traces.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_start(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, first: int, finish: int, slots: usize, neg: usize)
    -> (out: (int, SlotsThreeStart))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_three_code(fs, slots, neg), visit.on_path(fs, path.v, first, finish, round),
        round.entered.active.id == slots,
    ensures ({
        let (next, start) = out;
        let entry = path.v[visit.call + 1];
        let three = entry.active.slots[2].value == 3;
        &&& next == visit.call + 1 + if three {20int} else {8int}
        &&& next <= visit.back - 1
        &&& start.start() == round.entered && start.end == path.v[next]
        &&& start.steps(fs, slots)
        &&& start.end.active.vm.frame.pc == if three {
            if slots_three_sparse(entry.active.slots[1].value >> 1) {20int} else {44int}
        } else {103int}
    }),
{
    reveal(slots_three_code);
    let v = path.v;
    let c = fs[slots as int].code@;
    let entry = visit.call + 1;
    let limit = visit.back - 1;
    assert(v[visit.call].call(fs, v[entry]));
    assert(v[entry].active.vm.frame.pc == 0);
    assert(v[entry].active.slots.len() == 19);
    let instructions = seq![
        L(Get(1)), L(Push(1)), Op(6), L(Set(13)),
        L(Get(2)), L(Push(3)), Op(10), If(103),
        L(Get(13)), L(Push(0)), L(Get(13)), Op(1), Op(7), L(Set(7)),
        L(Get(13)), L(Get(13)), L(Get(7)), Op(0), Op(7), If(44)
    ];
    assert(SLOTS_THREE_IN@ == instructions) by (compute);
    assert forall |pc: int| 0 <= pc < 7 || 8 <= pc < 19 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[pc].kind == SLOTS_THREE_IN@[pc]);
        assert(SLOTS_THREE_IN@[pc] == instructions[pc]);
    }
    ordinary_proper_scalar_run(fs, bytes, path, entry, limit, slots, 0, 7);
    assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, 4));
    assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, 5));
    assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, 6));
    let operands = v[entry + 6];
    let choice = v[entry + 7];
    let three = v[entry].active.slots[2].value == 3;
    assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, 0));
    assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, 1));
    assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, 2));
    assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, 3));
    assert(v[entry + 4].active.slots[2] == v[entry].active.slots[2]);
    reveal(blank_op);
    assert(operands.active.vm.stack[operands.active.vm.stack.len() - 2].value
        == v[entry].active.slots[2].value && operands.active.vm.stack.last().value == 3);
    assert(crate::audit_rules::word_result(10, v[entry].active.slots[2].value, 3,
        choice.active.vm.stack.last().value));
    RowTrace::parse_recover_line_control(fs, bytes, v, entry + 7, limit);
    let next = if three { entry + 20 } else { entry + 8 };
    if three {
        assert(v[entry + 8].active.vm.frame.pc == 8);
        ordinary_proper_scalar_run(fs, bytes, path, entry + 8, limit, slots, 8, 19);
        RowTrace::parse_recover_line_control(fs, bytes, v, entry + 19, limit);
    }
    let at = Seq::new(20, |pc: int| if pc <= 7 || three { v[entry + pc] } else { choice });
    let code = SumPart { at, ready: Seq::new(20, |pc: int| at[pc].active.vm) };
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 0 <= pc < 7 || three && 8 <= pc < 19
        implies #[trigger] code.edge(fs, slots, pc) by {
        if pc < 7 {
            assert(ordinary_proper_scalar_edge(fs, v, entry, slots, 0, pc));
        } else {
            assert(ordinary_proper_scalar_edge(fs, v, entry + 8, slots, 8, pc));
        }
        assert(code.at[pc] == v[entry + pc] && code.at[pc + 1] == v[entry + pc + 1]);
    }
    let start = SlotsThreeStart { code, end: v[next] };
    reveal(SlotsThreeStart::steps);
    assert(start.steps(fs, slots));
    start.advance(fs, slots, neg, v[visit.call]);
    (next, start)
}

/// Both divisor-three bodies join at PC90 and return through PC101.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_three_return(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int, slots: usize, neg: usize)
    -> (ret: SlotsThreeReturn)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_three_return_code(fs, slots, neg), visit.on_path(fs, path.v, root, finish, round),
        visit.call + 1 <= first < visit.back,
        ({
            let a = path.v[first];
            &&& a.active.id == slots && a.active.vm.frame.pc == 90 && a.active.slots.len() == 19
            &&& a.callers == round.entered.callers
        }),
    ensures ret.steps(fs, slots, neg), ret.start() == path.v[first], ret.end() == round.exit,
        visit.back - 1 == first + if path.v[first].active.slots[1].value >> 63 == 0 {15int} else {10int},
{
    reveal(slots_three_return_code);
    let v = path.v;
    let c = fs[slots as int].code@;
    let limit = visit.back - 1;
    let a = v[first];
    assert forall |pc: int| 90 <= pc < 93 || 95 <= pc < 99 || pc == 100 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {};
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, slots, 90, 93);
    assert(ordinary_proper_scalar_edge(fs, v, first, slots, 90, 90));
    assert(ordinary_proper_scalar_edge(fs, v, first, slots, 90, 91));
    assert(ordinary_proper_scalar_edge(fs, v, first, slots, 90, 92));
    let call = first + 3;
    assert(call < limit) by {
        if call == limit { assert(v[limit].active.kind(fs) == Call(neg)); }
    }
    RowTrace::ordinary_first_shallow(fs, bytes, v, visit.call + 1);
    assert(v[limit].callers.len() == round.entered.callers.len());
    assert(v[call].callers == a.callers);
    let n = ordinary_short_child_not(fs, bytes, path, call, limit, neg);
    n.advance(fs, neg);
    let test = call + 5;
    let take = v[test].active.vm.stack.last().value != 0;
    reveal(blank_op);
    assert(v[call].active.vm.stack.last().value == a.active.slots[1].value >> 63);
    assert(take == (a.active.slots[1].value >> 63 == 0));
    RowTrace::parse_recover_line_control(fs, bytes, v, test, limit);
    let body = test + 1;
    let load = body + if take {5int} else {0int};
    if take {
        assert(v[body].active.vm.frame.pc == 95);
        ordinary_proper_scalar_run(fs, bytes, path, body, limit, slots, 95, 99);
        RowTrace::parse_recover_line_control(fs, bytes, v, body + 4, limit);
    }
    assert(v[load].active.id == slots && v[load].active.vm.frame.pc == 100);
    ordinary_proper_scalar_run(fs, bytes, path, load, limit, slots, 100, 101);
    let exit = load + 1;
    let at = Seq::new(102, |pc: int| {
        if 90 <= pc <= 93 { v[first + pc - 90] }
        else if pc == 94 { v[test] }
        else if 95 <= pc <= 99 && take { v[body + pc - 95] }
        else if 100 <= pc <= 101 { v[load + pc - 100] }
        else { a }
    });
    let code = SumPart { at, ready: Seq::new(102, |pc: int| at[pc].active.vm) };
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 90 <= pc < 93 || take && 95 <= pc < 99
        implies #[trigger] code.edge(fs, slots, pc) by {
        let (start, lo) = if pc < 93 { (first, 90int) } else { (body, 95int) };
        assert(ordinary_proper_scalar_edge(fs, v, start, slots, lo, pc));
        let i = start + pc - lo;
        assert(at[pc] == v[i] && at[pc + 1] == v[i + 1]);
    }
    assert(ordinary_proper_scalar_edge(fs, v, load, slots, 100, 100));
    let ret = SlotsThreeReturn { code, test: n };
    reveal(SlotsThreeReturn::steps);
    assert(ret.steps(fs, slots, neg));
    ret.advance(fs, slots, neg);
    assert(v[exit].callers == round.entered.callers);
    if exit < limit {
        assert(v[exit].active.kind(fs) == Return);
        assert(false);
    }
    ret
}

/// Project a single divisor-three loop body and its actual backedge.
#[verifier::spinoff_prover]
proof fn ordinary_short_three_round(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, slots: usize, neg: usize) -> (body: SlotsThreeRound)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_three_code(fs, slots, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == slots && a.active.vm.frame.pc == 26 && a.active.slots.len() == 19
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures first + 17 <= limit, body.start() == path.v[first],
        body.steps(fs, slots, path.v[first + 17]),
        ({
            let a = path.v[first];
            let b = path.v[first + 17];
            &&& b.active.id == slots && b.active.slots.len() == 19
            &&& sum_frame(a,b,20,34)
            &&& b.active.slots[13].value == a.active.slots[13].value >> 1
        }),
{
    reveal(slots_three_code);
    let v = path.v;
    let c = fs[slots as int].code@;
    let instructions = seq![
        L(Get(0)),L(Push(28478732096638464)),L(Get(13)),L(Push(6)),Op(4),L(Push(3)),
        Op(5),Op(6),L(Push(65280)),Op(7),Op(8),L(Set(0)),
        L(Get(13)),L(Push(1)),Op(6),L(Set(13))
    ];
    assert(SLOTS_THREE_BODY@ == instructions) by (compute);
    assert forall |p: int| 26 <= p < 42 implies {
        let op = (#[trigger] c[p]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by { assert(c[p].kind == instructions[p-26]); }
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, slots, 26, 42);
    RowTrace::parse_recover_line_control(fs, bytes, v, first + 16, limit);
    let code = SumPart::ordinary_projection(fs, v, first, 26, 42, 42, 0);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |p: int| 26 <= p < 42 implies #[trigger] code.edge(fs, slots, p) by {
        assert(ordinary_proper_scalar_edge(fs, v, first, slots, 26, p));
        assert(code.at[p] == v[first + p - 26] && code.at[p + 1] == v[first + p - 25]);
    }
    let body = SlotsThreeRound { code };
    assert(body.steps(fs, slots, v[first + 17]));
    body.advance(fs, slots, neg, v[first + 17]);
    body
}

/// Read each divisor-three scan round until the actual exit to PC90.
#[verifier::spinoff_prover]
proof fn ordinary_short_three_loop(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, slots: usize, neg: usize) -> (out: (int, SlotsThreeLoop))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_three_code(fs, slots, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            let end = path.v[limit];
            &&& a.active.id == slots && a.active.vm.frame.pc == 20 && a.active.slots.len() == 19
            &&& end.callers.len() <= a.callers.len()
            &&& matches!(end.active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, body) = out;
        &&& first < next <= limit
        &&& body.visits.len() > 0 && body.start() == path.v[first] && body.end == path.v[next]
        &&& body.steps(fs, slots, neg)
        &&& body.end.active.id == slots && body.end.active.vm.frame.pc == 90
        &&& body.end.active.slots.len() == 19 && body.end.callers == path.v[first].callers
    }),
    decreases limit - first,
{
    reveal(slots_three_code);
    reveal(SlotsThreeLoop::steps);
    let v = path.v;
    let a = v[first];
    let (target, guard) = ordinary_proper_guard(fs, bytes, path, first, limit, slots, neg, 20, 13, 43);
    if a.active.slots[13].value == 0 {
        assert(v[target].active.kind(fs) == Kind::Else(90) && target < limit);
        RowTrace::launch_vm_step(fs, bytes, v, target);
        let body = SlotsThreeLoop {
            visits: seq![guard],
            rounds: seq![],
            leave: v[target],
            end: v[target + 1],
        };
        assert(body.steps(fs, slots, neg));
        return (target + 1, body);
    }
    let body = ordinary_short_three_round(fs, bytes, path, target, limit, slots, neg);
    let next = target + 17;
    assert(v[next].callers == a.callers);
    let (end, rest) = ordinary_short_three_loop(fs, bytes, path, next, limit, slots, neg);
    let scan = SlotsThreeLoop {
        visits: seq![guard] + rest.visits,
        rounds: seq![body] + rest.rounds,
        ..rest
    };
    assert forall |j: int| 0 <= j < scan.rounds.len() implies {
        let r = #[trigger] scan.rounds[j];
        &&& scan.visits[j].scan_steps(fs, slots, neg, r.start(), false, 20)
        &&& r.steps(fs, slots, scan.visits[j+1].head)
    } by {
        if j == 0 {
            assert(scan.rounds[0] == body && scan.visits[0] == guard);
            assert(scan.visits[1].head == rest.start() && rest.start() == v[next]);
        } else {
            assert(scan.rounds[j] == rest.rounds[j-1] && scan.visits[j] == rest.visits[j-1]);
            assert(scan.visits[j+1] == rest.visits[j]);
        }
    }
    assert(scan.steps(fs, slots, neg));
    (end, scan)
}

/// Construct the complete divisor-three certificate for the looping arm.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_three_sparse(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, first: int, finish: int, slots: usize, neg: usize)
    -> (trace: SlotsThreeTrace)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_three_return_code(fs, slots, neg), visit.on_path(fs, path.v, first, finish, round),
        round.entered.active.id == slots, round.entered.active.slots[2].value == 3,
        slots_three_sparse(round.entered.active.slots[1].value >> 1),
    ensures trace.steps(round, fs, slots, neg),
        trace.body.start() == path.v[visit.call + 21],
        trace.ret.end() == path.v[visit.back - 1],
{
    reveal(slots_three_return_code);
    let v = path.v;
    let (head, entry) = ordinary_short_child_start(fs, bytes, path, round, visit, first, finish, slots, neg);
    entry.advance(fs, slots, neg, v[visit.call]);
    RowTrace::ordinary_first_shallow(fs, bytes, v, visit.call + 1);
    let limit = visit.back - 1;
    let (tail, body) = ordinary_short_three_loop(fs, bytes, path, head, limit, slots, neg);
    let ret = ordinary_short_child_three_return(fs, bytes, path, round, visit, first, tail, finish, slots, neg);
    // The certificate consumes run only on the other arm.
    let run = SlotsRun { code: entry.code, test: ret.test };
    SlotsThreeTrace { entry, body, run, ret }
}

/// Recover a conditional four-instruction update and the join of its two arms.
#[verifier::spinoff_prover]
proof fn ordinary_short_flag(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, pc: int) -> (next: int)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        0 <= first <= limit < path.v.len(),
        id < fs.len(), 0 <= pc && pc + 6 < fs[id as int].code@.len(),
        ({
            let c = fs[id as int].code@;
            &&& c[pc].kind == Kind::If((pc + 6) as usize)
            &&& c[pc + 5].kind == Kind::End(None)
            &&& forall |p: int| pc + 1 <= p < pc + 5 ==> {
                let op = (#[trigger] c[p]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
        }),
        path.v[first].active.id == id, path.v[first].active.vm.frame.pc == pc,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let v = path.v;
        let a = v[first];
        let take = a.active.vm.stack.last().value != 0;
        &&& next == first + if take {6int} else {1int}
        &&& next <= limit && v[next].active.id == id && v[next].active.vm.frame.pc == pc + 6
        &&& v[next].callers == a.callers
        &&& v[next].files == a.files
        &&& string_dispatch(fs, id, a, v[first + 1])
        &&& take ==> {
            &&& forall |p: int| pc + 1 <= p < pc + 5 ==>
                #[trigger] ordinary_proper_scalar_edge(fs, v, first + 1, id, pc + 1, p)
            &&& string_dispatch(fs, id, v[first + 5], v[next])
        }
    }),
{
    let v = path.v;
    let take = v[first].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, first, limit);
    RowTrace::launch_vm_step(fs,bytes,v,first);
    assert(v[first+1].files == v[first].files);
    if take {
        ordinary_proper_scalar_run(fs, bytes, path, first + 1, limit, id, pc + 1, pc + 5);
        RowTrace::parse_recover_line_control(fs, bytes, v, first + 5, limit);
        RowTrace::launch_vm_step(fs,bytes,v,first+5);
        assert(v[first+6].files == v[first+5].files);
        first + 6
    } else {
        first + 1
    }
}

/// Extract the scalar portions of the existing decoded-code contract.
#[verifier::spinoff_prover]
proof fn ordinary_short_three_run_code(fs: Seq<Function>, slots: usize, neg: usize)
    requires slots_run_code(fs, slots, neg),
    ensures forall |p: int| p == 44 || 46 <= p < 50 || 51 <= p < 54 || 56 <= p < 60
        || 61 <= p < 64 || 65 <= p < 68 || 69 <= p < 76 || 77 <= p < 81 || 83 <= p < 87
        ==> {
            let op = (#[trigger] fs[slots as int].code@[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(slots_run_code);
    let c = fs[slots as int].code@;
    let instructions = seq![
        L(Get(13)),If(51),L(Get(0)),L(Push(17920)),Op(8),L(Set(0)),End(None),
        L(Get(13)),L(Get(7)),Op(10),Call(0),If(61),
        L(Get(0)),L(Push(16640)),Op(8),L(Set(0)),End(None),
        L(Push(1)),L(Get(7)),Op(11),If(89),
        L(Get(13)),L(Push(6)),Op(4),If(83),
        L(Get(0)),L(Push(34304)),Op(8),L(Set(0)),
        L(Push(2)),L(Get(7)),Op(11),If(82),
        L(Get(0)),L(Push(11520)),Op(8),L(Set(0)),End(None),Kind::Else(88),
        L(Get(0)),L(Push(3584)),Op(8),L(Set(0)),End(None),End(None),End(None)
    ];
    assert(SLOTS_RUN@ == instructions) by (compute);
    assert forall |p: int| p == 44 || 46 <= p < 50 || 51 <= p < 54 || 56 <= p < 60
        || 61 <= p < 64 || 65 <= p < 68 || 69 <= p < 76 || 77 <= p < 81 || 83 <= p < 87
        implies {
            let op = (#[trigger] c[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by { assert(c[p].kind == instructions[p-44]); }
}

spec fn ordinary_short_run_head(fs: Seq<Function>, slots: usize, neg: usize, code: SumPart, test: NegCall)
    -> bool
{
    let run = SlotsRun { code, test };
    let z = code.at;
    &&& code.at.len() >= 65 && code.steps(fs, slots, 44, 45) && code.trial_start_if(fs, slots, 45, 51)
    &&& code.trial_start_taken(45) ==> run.store_steps(fs, slots, 46)
    &&& code.steps(fs, slots, 51, 54) && test.caller == z[54] && test.next == z[55]
    &&& test.steps(fs, neg) && code.trial_start_if(fs, slots, 55, 61)
    &&& code.trial_start_taken(55) ==> run.store_steps(fs, slots, 56)
    &&& code.steps(fs, slots, 61, 64)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_three_run_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, slots: usize, neg: usize) -> (out: (int, SumPart, NegCall))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_run_code(fs, slots, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == slots && a.active.vm.frame.pc == 44
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, test) = out;
        &&& first < next <= limit
        &&& code.at.len() == 65 && code.ready.len() == 65
        &&& code.at[44] == path.v[first] && code.at[64] == path.v[next]
        &&& path.v[next].active.id == slots && path.v[next].active.vm.frame.pc == 64
        &&& path.v[next].callers == path.v[first].callers
        &&& ordinary_short_run_head(fs, slots, neg, code, test)
    }),
{
    reveal(slots_run_code);
    ordinary_short_three_run_code(fs, slots, neg);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, slots, 44, 45);
    let q45 = first + 1;
    let take45 = v[q45].active.vm.stack.last().value != 0;
    let q51 = ordinary_short_flag(fs, bytes, path, q45, limit, slots, 45);
    ordinary_proper_scalar_run(fs, bytes, path, q51, limit, slots, 51, 54);
    let q54 = q51 + 3;
    let test = ordinary_short_child_not(fs, bytes, path, q54, limit, neg);
    test.advance(fs, neg);
    let q55 = q54 + 5;
    let take55 = v[q55].active.vm.stack.last().value != 0;
    let q61 = ordinary_short_flag(fs, bytes, path, q55, limit, slots, 55);
    ordinary_proper_scalar_run(fs, bytes, path, q61, limit, slots, 61, 64);
    let q64 = q61 + 3;
    let at = Seq::new(65, |pc: int| {
        if 44 <= pc <= 45 { v[first + pc - 44] }
        else if 46 <= pc <= 50 && take45 { v[q45 + pc - 45] }
        else if 51 <= pc <= 54 { v[q51 + pc - 51] }
        else if pc == 55 { v[q55] }
        else if 56 <= pc <= 60 && take55 { v[q55 + pc - 55] }
        else if 61 <= pc <= 64 { v[q61 + pc - 61] }
        else { a }
    });
    let code = SumPart { at, ready: Seq::new(65, |pc: int| at[pc].active.vm) };
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |p: int| p == 44 || take45 && 46 <= p < 50 || 51 <= p < 54
        || take55 && 56 <= p < 60 || 61 <= p < 64 implies #[trigger] code.edge(fs, slots, p) by {
        let (base,lo) = if p == 44 { (first,44int) }
            else if p < 50 { (q45 + 1,46int) }
            else if p < 54 { (q51,51int) }
            else if p < 60 { (q55 + 1,56int) }
            else { (q61,61int) };
        assert(ordinary_proper_scalar_edge(fs, v, base, slots, lo, p));
        let i = base + p - lo;
        assert(at[p] == v[i] && at[p + 1] == v[i + 1]);
    }
    assert(ordinary_short_run_head(fs, slots, neg, code, test));
    (q64, code, test)
}

spec fn ordinary_short_run_tail(fs: Seq<Function>, slots: usize, code: SumPart, test: NegCall) -> bool {
    let run = SlotsRun { code, test };
    &&& code.at.len() > 90
    &&& code.trial_start_if(fs, slots, 64, 89)
    &&& code.trial_start_taken(64) ==> run.offset_steps(fs, slots)
    &&& string_dispatch(fs, slots, code.at[89], code.at[90])
}

#[verifier::spinoff_prover]
proof fn ordinary_short_three_run_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    q64: int, limit: int, slots: usize, neg: usize, test: NegCall) -> (out: (int, SumPart))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_run_code(fs, slots, neg), 0 <= q64 <= limit < path.v.len(),
        path.v[q64].active.id == slots, path.v[q64].active.vm.frame.pc == 64,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next, code) = out;
        &&& q64 < next <= limit
        &&& code.at.len() == 91 && code.ready.len() == 91
        &&& code.at[64] == path.v[q64] && code.at[90] == path.v[next]
        &&& path.v[next].active.id == slots && path.v[next].active.vm.frame.pc == 90
        &&& path.v[next].callers == path.v[q64].callers
        &&& ordinary_short_run_tail(fs, slots, code, test)
    }),
{
    reveal(slots_run_code);
    ordinary_short_three_run_code(fs, slots, neg);
    let v = path.v;
    let a = v[q64];
    let take64 = v[q64].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, q64, limit);
    let q65 = q64 + 1;

    let mut q68 = q65;
    let mut q69 = q65;
    let mut q76 = q65;
    let mut q82 = q65;
    let mut q83 = q65;
    let mut q88 = q65;
    let mut q89 = q65;
    let mut take68 = false;
    let mut take76 = false;
    if take64 {
        ordinary_proper_scalar_run(fs, bytes, path, q65, limit, slots, 65, 68);
        q68 = q65 + 3;
        take68 = v[q68].active.vm.stack.last().value != 0;
        RowTrace::parse_recover_line_control(fs, bytes, v, q68, limit);
        if take68 {
            q69 = q68 + 1;
            ordinary_proper_scalar_run(fs, bytes, path, q69, limit, slots, 69, 76);
            q76 = q69 + 7;
            take76 = v[q76].active.vm.stack.last().value != 0;
            q82 = ordinary_short_flag(fs, bytes, path, q76, limit, slots, 76);
            assert(v[q82].active.kind(fs) == Kind::Else(88) && q82 < limit);
            RowTrace::launch_vm_step(fs, bytes, v, q82);
            q88 = q82 + 1;
        } else {
            q83 = q68 + 1;
            ordinary_proper_scalar_run(fs, bytes, path, q83, limit, slots, 83, 87);
            RowTrace::parse_recover_line_control(fs, bytes, v, q83 + 4, limit);
            q88 = q83 + 5;
        }
        RowTrace::parse_recover_line_control(fs, bytes, v, q88, limit);
        q89 = q88 + 1;
    }
    RowTrace::parse_recover_line_control(fs, bytes, v, q89, limit);
    let next = q89 + 1;
    let at = Seq::new(91, |pc: int| {
        if pc == 64 { a }
        else if 65 <= pc <= 68 && take64 { v[q65 + pc - 65] }
        else if 69 <= pc <= 76 && take64 && take68 { v[q69 + pc - 69] }
        else if 77 <= pc <= 81 && take64 && take68 && take76 { v[q76 + pc - 76] }
        else if pc == 82 && take64 && take68 { v[q82] }
        else if 83 <= pc <= 87 && take64 && !take68 { v[q83 + pc - 83] }
        else if pc == 88 && take64 { v[q88] }
        else if pc == 89 { v[q89] }
        else if pc == 90 { v[next] }
        else { a }
    });
    let code = SumPart { at, ready: Seq::new(91, |pc: int| at[pc].active.vm) };
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |p: int| take64 && 65 <= p < 68
        || take64 && take68 && 69 <= p < 76 || take64 && take68 && take76 && 77 <= p < 81
        || take64 && !take68 && 83 <= p < 87 implies #[trigger] code.edge(fs, slots, p) by {
        let (base,lo) = if p < 68 { (q65,65int) }
            else if p < 76 { (q69,69int) }
            else if p < 81 { (q76 + 1,77int) }
            else { (q83,83int) };
        assert(ordinary_proper_scalar_edge(fs, v, base, slots, lo, p));
        let i = base + p - lo;
        assert(at[p] == v[i] && at[p + 1] == v[i + 1]);
    }
    assert(ordinary_short_run_tail(fs, slots, code, test));
    (next, code)
}

/// Project the alternative divisor-three body, containing no loop backedge.
#[verifier::spinoff_prover]
proof fn ordinary_short_child_three_run(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, slots: usize, neg: usize) -> (out: (int, SlotsRun))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_run_code(fs, slots, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == slots && a.active.vm.frame.pc == 44 && a.active.slots.len() == 19
            &&& !slots_three_sparse(a.active.slots[13].value)
            &&& a.active.slots[7].value == a.active.slots[13].value
                & 0u64.wrapping_sub(a.active.slots[13].value)
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, body) = out;
        &&& first < next <= limit && body.steps(fs, slots, neg)
        &&& body.start() == path.v[first] && body.end() == path.v[next]
        &&& body.end().active.id == slots && body.end().active.vm.frame.pc == 90
        &&& body.end().active.slots.len() == 19 && body.end().callers == path.v[first].callers
    }),
{
    let (q64, head, test) = ordinary_short_three_run_head(fs, bytes, path, first, limit, slots, neg);
    let (next, tail) = ordinary_short_three_run_tail(fs, bytes, path, q64, limit, slots, neg, test);
    let code = SumPart { at: head.at + tail.at.skip(65), ready: head.ready.take(64) + tail.ready.skip(64) };
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |p: int| 44 <= p < 64 && head.edge(fs, slots, p)
        || 64 <= p < 90 && tail.edge(fs, slots, p) implies #[trigger] code.edge(fs, slots, p) by {
        if p < 64 {
            assert(code.at[p] == head.at[p] && code.at[p + 1] == head.at[p + 1]);
            assert(code.ready[p] == head.ready[p]);
        } else {
            assert(tail.at[64] == head.at[64]);
            assert(code.at[p] == tail.at[p] && code.at[p + 1] == tail.at[p + 1]);
            assert(code.ready[p] == tail.ready[p]);
        }
    }
    let body = SlotsRun { code, test };
    reveal(SlotsRun::steps);
    assert(body.steps(fs, slots, neg));
    body.advance(fs, slots, neg);
    (next, body)
}

/// Both divisor-three arms now supply the same downstream certificate.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_three_trace(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, first: int, finish: int, slots: usize, neg: usize)
    -> (trace: SlotsThreeTrace)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_run_code(fs, slots, neg), visit.on_path(fs, path.v, first, finish, round),
        round.entered.active.id == slots, round.entered.active.slots[2].value == 3,
    ensures trace.steps(round, fs, slots, neg),
        trace.entry.start() == path.v[visit.call + 1],
        trace.ret.end() == path.v[visit.back - 1],
{
    reveal(slots_run_code);
    reveal(slots_three_return_code);
    let v = path.v;
    if slots_three_sparse(round.entered.active.slots[1].value >> 1) {
        let trace = ordinary_short_child_three_sparse(fs, bytes, path, round, visit, first, finish, slots, neg);
        assert(trace.entry.start() == round.entered);
        return trace;
    }
    let (head, entry) = ordinary_short_child_start(fs, bytes, path, round, visit, first, finish, slots, neg);
    entry.advance(fs, slots, neg, v[visit.call]);
    let limit = visit.back - 1;
    RowTrace::ordinary_first_shallow(fs, bytes, v, visit.call + 1);
    let (tail, run) = ordinary_short_child_three_run(fs, bytes, path, head, limit, slots, neg);
    let ret = ordinary_short_child_three_return(fs, bytes, path, round, visit, first, tail, finish, slots, neg);
    // The certificate consumes body only on the looping arm.
    let body = SlotsThreeLoop { visits: seq![], rounds: seq![], leave: entry.end, end: run.end() };
    SlotsThreeTrace { entry, body, run, ret }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_power_code(fs: Seq<Function>, id: usize, neg: usize)
    requires slots_power_code(fs, id, neg),
    ensures forall |p: int| 103 <= p < 112 || 113 <= p < 116 || p == 117
        || 119 <= p < 123 || 124 <= p < 127 || 129 <= p < 133
        || 135 <= p < 140 || 141 <= p < 145 || 146 <= p < 149 || 150 <= p < 153
        || p == 154 || 156 <= p < 160 || 161 <= p < 164 || 166 <= p < 170
        || 171 <= p < 174 || 176 <= p < 180 || p == 182
        ==> {
            let op = (#[trigger] fs[id as int].code@[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
{
    reveal(slots_power_code);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(2)),L(Push(0)),L(Get(2)),Op(1),Op(7),L(Set(4)),
        L(Get(2)),L(Get(4)),Op(10),If(185),
        L(Get(4)),L(Push(1)),Op(10),If(135),
        L(Get(13)),If(124),L(Get(0)),L(Push(16640)),Op(8),L(Set(0)),End(None),
        L(Get(1)),L(Push(u64::MAX)),Op(10),Call(0),If(134),
        L(Get(0)),L(Push(1536)),Op(8),L(Set(0)),End(None),Kind::Else(182),
        L(Get(0)),L(Push(1024)),Op(8),L(Set(0)),
        L(Get(13)),If(146),L(Get(0)),L(Push(4096)),Op(8),L(Set(0)),End(None),
        L(Get(4)),L(Push(2)),Op(10),Call(0),L(Get(1)),L(Push(u64::MAX)),Op(10),Call(0),
        Op(8),If(161),L(Get(0)),L(Push(256)),Op(8),L(Set(0)),End(None),
        L(Get(13)),L(Get(4)),Op(11),Call(0),If(171),
        L(Get(0)),L(Push(16640)),Op(8),L(Set(0)),End(None),
        L(Get(4)),L(Push(63)),Op(6),Call(0),If(181),
        L(Get(0)),L(Push(512)),Op(8),L(Set(0)),End(None),
        End(None),L(Get(0)),Return
    ];
    assert(SLOTS_POWER@ == instructions) by (compute);
    assert forall |p: int| 103 <= p < 112 || 113 <= p < 116 || p == 117
        || 119 <= p < 123 || 124 <= p < 127 || 129 <= p < 133
        || 135 <= p < 140 || 141 <= p < 145 || 146 <= p < 149 || 150 <= p < 153
        || p == 154 || 156 <= p < 160 || 161 <= p < 164 || 166 <= p < 170
        || 171 <= p < 174 || 176 <= p < 180 || p == 182 implies {
            let op = (#[trigger] c[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by { assert(c[p].kind == instructions[p-103]); }
}

/// Recover the low-bit test and the subsequent choice between the two power arms.
#[verifier::spinoff_prover]
proof fn ordinary_short_power_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (head: SumPart)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_power_code(fs, id, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            let b = a.active.slots[2].value;
            &&& a.active.id == id && a.active.vm.frame.pc == 103 && a.active.slots.len() == 19
            &&& b > 0 && b == b & 0u64.wrapping_sub(b)
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let v = path.v;
        &&& first + 14 <= limit && head.at.len() == 117 && head.ready.len() == 117
        &&& head.at[103] == v[first] && head.at[116] == v[first + 13]
        &&& head.steps(fs, id, 103, 112) && string_dispatch(fs, id, head.at[112], head.at[113])
        &&& head.steps(fs, id, 113, 116)
        &&& string_dispatch(fs, id, head.at[116], v[first + 14])
        &&& v[first + 14].active.id == id && v[first + 14].callers == v[first].callers
        &&& v[first + 14].active.vm.frame.pc == if head.trial_start_taken(116) {117int} else {135int}
    }),
{
    reveal(slots_power_code);
    ordinary_short_power_code(fs, id, neg);
    let v = path.v;
    let a = v[first];
    let b = a.active.slots[2].value;
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 103, 112);
    let code = SumPart::ordinary_projection(fs, v, first, 103, 112, 112, 0);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |p: int| 103 <= p < 112 implies #[trigger] code.edge(fs, id, p) by {
        assert(ordinary_proper_scalar_edge(fs, v, first, id, 103, p));
        assert(code.at[p] == v[first + p - 103] && code.at[p+1] == v[first + p - 102]);
    }
    code.execute(fs,id,103,L(Get(2)));
    code.execute(fs,id,104,L(Push(0)));
    code.execute(fs,id,105,L(Get(2)));
    code.execute(fs,id,106,Op(1));
    code.execute(fs,id,107,Op(7));
    code.execute(fs,id,108,L(Set(4)));
    assert(v[first + 6].active.slots[4].value == b);
    code.execute(fs,id,109,L(Get(2)));
    code.execute(fs,id,110,L(Get(4)));
    code.execute(fs,id,111,Op(10));
    assert(v[first + 9].active.vm.stack.last().value == 1);
    RowTrace::parse_recover_line_control(fs, bytes, v, first + 9, limit);
    assert(v[first + 10].active.vm.frame.pc == 113);
    ordinary_proper_scalar_run(fs, bytes, path, first + 10, limit, id, 113, 116);
    RowTrace::parse_recover_line_control(fs, bytes, v, first + 13, limit);
    let at = Seq::new(117, |pc: int| if pc >= 103 {v[first+pc-103]} else {a});
    let head = SumPart { at, ready: Seq::new(117, |pc: int| at[pc].active.vm) };
    assert forall |p: int| 103 <= p < 112 || 113 <= p < 116 implies #[trigger] head.edge(fs, id, p) by {
        if p < 112 {
            assert(ordinary_proper_scalar_edge(fs, v, first, id, 103, p));
        } else {
            assert(ordinary_proper_scalar_edge(fs, v, first+10, id, 113, p));
        }
    }
    head
}

/// Project the PC117 arm of the power-of-two child.
#[verifier::spinoff_prover]
proof fn ordinary_short_power_one(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SlotsPower))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_power_code(fs, id, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 117
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, arm) = out;
        &&& first < next <= limit && arm.one_steps(fs, id, neg)
        &&& arm.code.at.len() == 183 && arm.code.ready.len() == 183
        &&& arm.code.at[117] == path.v[first] && arm.code.at[182] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 182
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_power_code);
    ordinary_short_power_code(fs, id, neg);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 117, 118);
    let q118 = first+1;
    let take118 = v[q118].active.vm.stack.last().value != 0;
    let q124 = ordinary_short_flag(fs, bytes, path, q118, limit, id, 118);
    ordinary_proper_scalar_run(fs, bytes, path, q124, limit, id, 124, 127);
    let q127 = q124+3;
    let test = ordinary_short_child_not(fs, bytes, path, q127, limit, neg);
    test.advance(fs, neg);
    let q128 = q127+5;
    let take128 = v[q128].active.vm.stack.last().value != 0;
    let q134 = ordinary_short_flag(fs, bytes, path, q128, limit, id, 128);
    assert(v[q134].active.kind(fs) == Kind::Else(182) && q134 < limit);
    RowTrace::launch_vm_step(fs, bytes, v, q134);
    let next = q134+1;
    let at = Seq::new(183, |pc: int| {
        if 117 <= pc <= 118 {v[first+pc-117]}
        else if take118 && 119 <= pc <= 123 {v[q118+pc-118]}
        else if 124 <= pc <= 127 {v[q124+pc-124]}
        else if pc == 128 {v[q128]}
        else if take128 && 129 <= pc <= 133 {v[q128+pc-128]}
        else if pc == 134 {v[q134]}
        else if pc == 182 {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(183, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| pc == 117 || take118 && 119 <= pc < 123 || 124 <= pc < 127
        || take128 && 129 <= pc < 133 implies #[trigger] code.edge(fs, id, pc) by {
        let (base,lo) = if pc == 117 {(first,117int)}
            else if pc < 123 {(q118+1,119int)}
            else if pc < 127 {(q124,124int)}
            else {(q128+1,129int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    let arm = SlotsPower {code, max_one: test, two: test, max_many: test, reaches: test, high: test};
    assert(arm.one_steps(fs,id,neg));
    (next,arm)
}

spec fn ordinary_short_power_many_head_steps(fs: Seq<Function>, id: usize, neg: usize, arm: SlotsPower) -> bool {
    let x = arm.code;
    &&& x.steps(fs,id,135,140) && arm.or_steps(fs,id,140)
    &&& x.steps(fs,id,146,149) && arm.neg_steps(fs,neg,149,arm.two)
    &&& x.steps(fs,id,150,153) && arm.neg_steps(fs,neg,153,arm.max_many)
    &&& x.steps(fs,id,154,155)
}

/// Recover the first two calls in the PC135 arm.
#[verifier::spinoff_prover]
proof fn ordinary_short_power_many_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SlotsPower))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_power_code(fs, id, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 135
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, arm) = out;
        &&& first < next <= limit && ordinary_short_power_many_head_steps(fs,id,neg,arm)
        &&& arm.code.at.len() == 156 && arm.code.ready.len() == 156
        &&& arm.code.at[135] == path.v[first] && arm.code.at[155] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 155
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_power_code);
    ordinary_short_power_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,135,140);
    let q140 = first+5;
    let take140 = v[q140].active.vm.stack.last().value != 0;
    let q146 = ordinary_short_flag(fs,bytes,path,q140,limit,id,140);
    ordinary_proper_scalar_run(fs,bytes,path,q146,limit,id,146,149);
    let q149 = q146+3;
    let two = ordinary_short_child_not(fs,bytes,path,q149,limit,neg);
    two.advance(fs,neg);
    let q150 = q149+5;
    ordinary_proper_scalar_run(fs,bytes,path,q150,limit,id,150,153);
    let q153 = q150+3;
    let max_many = ordinary_short_child_not(fs,bytes,path,q153,limit,neg);
    max_many.advance(fs,neg);
    let q154 = q153+5;
    ordinary_proper_scalar_run(fs,bytes,path,q154,limit,id,154,155);
    let next = q154+1;
    let at = Seq::new(156, |pc: int| {
        if 135 <= pc <= 140 {v[first+pc-135]}
        else if take140 && 141 <= pc <= 145 {v[q140+pc-140]}
        else if 146 <= pc <= 149 {v[q146+pc-146]}
        else if 150 <= pc <= 153 {v[q150+pc-150]}
        else if 154 <= pc <= 155 {v[q154+pc-154]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(156, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 135 <= pc < 140 || take140 && 141 <= pc < 145
        || 146 <= pc < 149 || 150 <= pc < 153 || pc == 154 implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 140 {(first,135int)}
            else if pc < 145 {(q140+1,141int)}
            else if pc < 149 {(q146,146int)}
            else if pc < 153 {(q150,150int)}
            else {(q154,154int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    let arm = SlotsPower {code, max_one: two, two, max_many, reaches: two, high: two};
    assert(ordinary_short_power_many_head_steps(fs,id,neg,arm));
    (next,arm)
}

spec fn ordinary_short_power_many_tail_steps(fs: Seq<Function>, id: usize, neg: usize, arm: SlotsPower) -> bool {
    let x = arm.code;
    &&& arm.or_steps(fs,id,155)
    &&& x.steps(fs,id,161,164) && arm.neg_steps(fs,neg,164,arm.reaches)
    &&& arm.or_steps(fs,id,165)
    &&& x.steps(fs,id,171,174) && arm.neg_steps(fs,neg,174,arm.high)
    &&& arm.or_steps(fs,id,175) && string_dispatch(fs,id,x.at[181],x.at[182])
}

/// Recover the remaining conditional updates and calls of the PC135 arm.
#[verifier::spinoff_prover]
proof fn ordinary_short_power_many_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SlotsPower))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_power_code(fs, id, neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 155
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, arm) = out;
        &&& first < next <= limit && ordinary_short_power_many_tail_steps(fs,id,neg,arm)
        &&& arm.code.at.len() == 183 && arm.code.ready.len() == 183
        &&& arm.code.at[155] == path.v[first] && arm.code.at[182] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 182
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_power_code);
    ordinary_short_power_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    let take155 = a.active.vm.stack.last().value != 0;
    let q161 = ordinary_short_flag(fs,bytes,path,first,limit,id,155);
    ordinary_proper_scalar_run(fs,bytes,path,q161,limit,id,161,164);
    let q164 = q161+3;
    let reaches = ordinary_short_child_not(fs,bytes,path,q164,limit,neg);
    reaches.advance(fs,neg);
    let q165 = q164+5;
    let take165 = v[q165].active.vm.stack.last().value != 0;
    let q171 = ordinary_short_flag(fs,bytes,path,q165,limit,id,165);
    ordinary_proper_scalar_run(fs,bytes,path,q171,limit,id,171,174);
    let q174 = q171+3;
    let high = ordinary_short_child_not(fs,bytes,path,q174,limit,neg);
    high.advance(fs,neg);
    let q175 = q174+5;
    let take175 = v[q175].active.vm.stack.last().value != 0;
    let q181 = ordinary_short_flag(fs,bytes,path,q175,limit,id,175);
    assert(v[q181].active.kind(fs) == Kind::End(None) && q181 < limit);
    RowTrace::launch_vm_step(fs,bytes,v,q181);
    let next = q181+1;
    let at = Seq::new(183, |pc: int| {
        if pc == 155 {a}
        else if take155 && 156 <= pc <= 160 {v[first+pc-155]}
        else if 161 <= pc <= 164 {v[q161+pc-161]}
        else if pc == 165 {v[q165]}
        else if take165 && 166 <= pc <= 170 {v[q165+pc-165]}
        else if 171 <= pc <= 174 {v[q171+pc-171]}
        else if pc == 175 {v[q175]}
        else if take175 && 176 <= pc <= 180 {v[q175+pc-175]}
        else if pc == 181 {v[q181]}
        else if pc == 182 {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(183, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| take155 && 156 <= pc < 160 || 161 <= pc < 164
        || take165 && 166 <= pc < 170 || 171 <= pc < 174
        || take175 && 176 <= pc < 180 implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 160 {(first+1,156int)}
            else if pc < 164 {(q161,161int)}
            else if pc < 170 {(q165+1,166int)}
            else if pc < 174 {(q171,171int)}
            else {(q175+1,176int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    let arm = SlotsPower {code, max_one: reaches, two: reaches, max_many: reaches, reaches, high};
    assert(ordinary_short_power_many_tail_steps(fs,id,neg,arm));
    (next,arm)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_power_many(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SlotsPower))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_power_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 135
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, arm) = out;
        &&& first < next <= limit && arm.many_steps(fs,id,neg)
        &&& arm.code.at.len() == 183 && arm.code.ready.len() == 183
        &&& arm.code.at[135] == path.v[first] && arm.code.at[182] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 182
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    let (mid, head) = ordinary_short_power_many_head(fs,bytes,path,first,limit,id,neg);
    let (next, tail) = ordinary_short_power_many_tail(fs,bytes,path,mid,limit,id,neg);
    let h = head.code;
    let t = tail.code;
    let code = SumPart {at: h.at + t.at.skip(156), ready: h.ready.take(155) + t.ready.skip(155)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 135 <= pc < 155 && h.edge(fs,id,pc)
        || 155 <= pc < 182 && t.edge(fs,id,pc) implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 155 {
            assert(code.at[pc] == h.at[pc] && code.at[pc+1] == h.at[pc+1]);
            assert(code.ready[pc] == h.ready[pc]);
        } else {
            assert(t.at[155] == h.at[155]);
            assert(code.at[pc] == t.at[pc] && code.at[pc+1] == t.at[pc+1]);
            assert(code.ready[pc] == t.ready[pc]);
        }
    }
    let arm = SlotsPower {code, max_one: head.max_one, two: head.two, max_many: head.max_many,
        reaches: tail.reaches, high: tail.high};
    assert(arm.many_steps(fs,id,neg));
    (next,arm)
}

/// Join the selected power arm to the actual first returned child snapshot.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_power_trace(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, first: int, finish: int, slots: usize, neg: usize)
    -> (trace: SlotsPowerTrace)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_power_code(fs,slots,neg), visit.on_path(fs,path.v,first,finish,round),
        round.entered.active.id == slots,
        ({
            let b = round.entered.active.slots[2].value;
            b > 0 && b == b & 0u64.wrapping_sub(b)
        }),
    ensures trace.steps(round,fs,slots,neg),
        trace.entry.start() == path.v[visit.call+1], trace.body.end() == path.v[visit.back-1],
{
    reveal(slots_power_code);
    let v = path.v;
    let b = round.entered.active.slots[2].value;
    assert(b != 3u64) by(bit_vector) requires b == b & 0u64.wrapping_sub(b);
    let (start, entry) = ordinary_short_child_start(fs,bytes,path,round,visit,first,finish,slots,neg);
    entry.advance(fs,slots,neg,v[visit.call]);
    let limit = visit.back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    let head = ordinary_short_power_head(fs,bytes,path,start,limit,slots,neg);
    let branch = start+14;
    let take = head.trial_start_taken(116);
    let (last, arm) = if take {
        ordinary_short_power_one(fs,bytes,path,branch,limit,slots,neg)
    } else {
        ordinary_short_power_many(fs,bytes,path,branch,limit,slots,neg)
    };
    ordinary_short_power_code(fs,slots,neg);
    ordinary_proper_scalar_run(fs,bytes,path,last,limit,slots,182,183);
    let exit = last+1;
    assert(v[exit].callers == round.entered.callers);
    if exit < limit {
        assert(v[exit].active.kind(fs) == Return);
        assert(false);
    }
    let a = arm.code;
    let code = SumPart {at: head.at + a.at.skip(117) + seq![v[exit]],
        ready: head.ready + a.ready.skip(117) + seq![v[exit].active.vm]};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 103 <= pc < 116 && head.edge(fs,slots,pc)
        || 117 <= pc < 182 && a.edge(fs,slots,pc) implies #[trigger] code.edge(fs,slots,pc) by {
        if pc < 116 {
            assert(code.at[pc] == head.at[pc] && code.at[pc+1] == head.at[pc+1]);
            assert(code.ready[pc] == head.ready[pc]);
        } else {
            assert(code.at[pc] == a.at[pc] && code.at[pc+1] == a.at[pc+1]);
            assert(code.ready[pc] == a.ready[pc]);
        }
    }
    assert(ordinary_proper_scalar_edge(fs,v,last,slots,182,182));
    let body = SlotsPower {code, max_one: arm.max_one, two: arm.two, max_many: arm.max_many,
        reaches: arm.reaches, high: arm.high};
    reveal(SlotsPower::steps);
    assert(body.steps(fs,slots,neg));
    SlotsPowerTrace {entry,body}
}

#[verifier::spinoff_prover]
proof fn ordinary_short_non_power_code(fs: Seq<Function>, id: usize, neg: usize)
    requires slots_late_code(fs,id,neg),
    ensures forall |p: int| 185 <= p < 188 || 189 <= p < 191 || 192 <= p < 196
        || 197 <= p < 200 || 201 <= p < 208 || 210 <= p < 214 || 322 <= p < 327 || p == 328
        ==> {
            let op = (#[trigger] fs[id as int].code@[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(slots_late_code);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(2)),L(Push(63)),Op(6),If(192),
        L(Push(u64::MAX)),L(Set(5)),Kind::Else(197),
        L(Get(2)),L(Push(1)),Op(5),L(Set(5)),End(None),
        L(Push(1)),L(Get(3)),Op(11),If(216),
        L(Get(0)),L(Push(20224)),Op(8),L(Set(0)),
        L(Get(4)),L(Push(1)),Op(10),Call(0),If(215),
        L(Get(0)),L(Push(4096)),Op(8),L(Set(0)),End(None),Kind::Else(322),
    ];
    assert(SLOTS_LATE@ == instructions) by(compute);
    assert forall |p: int| 185 <= p < 188 || 189 <= p < 191 || 192 <= p < 196
        || 197 <= p < 200 || 201 <= p < 208 || 210 <= p < 214 || 322 <= p < 327 || p == 328
        implies {
            let op = (#[trigger] c[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        if p < 216 {
            assert(c[p].kind == instructions[p-185]);
        }
    }
}

spec fn ordinary_short_non_power_prefix_steps(fs: Seq<Function>, id: usize, code: SumPart) -> bool {
    let z = code.at;
    &&& z.len() == 201
    &&& code.steps(fs,id,103,112) && string_dispatch(fs,id,z[112],z[185])
    &&& code.steps(fs,id,185,188) && code.trial_start_if(fs,id,188,192)
    &&& if code.trial_start_taken(188) {
        code.steps(fs,id,189,191) && string_dispatch(fs,id,z[191],z[197])
    } else {
        code.steps(fs,id,192,196) && string_dispatch(fs,id,z[196],z[197])
    }
    &&& code.steps(fs,id,197,200)
}

/// Recover the initial non-power choice and its sign test.
#[verifier::spinoff_prover]
proof fn ordinary_short_non_power_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (code: SumPart)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_late_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            let b = a.active.slots[2].value;
            &&& a.active.id == id && a.active.vm.frame.pc == 103 && a.active.slots.len() == 19
            &&& b > 0 && b != b & 0u64.wrapping_sub(b)
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let v = path.v;
        &&& first+13 <= limit && code.at.len() == 189 && code.ready.len() == 189
        &&& code.at[103] == v[first] && code.at[188] == v[first+13]
        &&& code.steps(fs,id,103,112) && string_dispatch(fs,id,code.at[112],code.at[185])
        &&& code.steps(fs,id,185,188)
        &&& v[first+13].active.id == id && v[first+13].active.vm.frame.pc == 188
        &&& v[first+13].callers == v[first].callers
    }),
{
    reveal(slots_late_code);
    reveal(slots_power_code);
    ordinary_short_power_code(fs,id,neg);
    ordinary_short_non_power_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    let b = a.active.slots[2].value;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,103,112);
    let head = SumPart::ordinary_projection(fs,v,first,103,112,112,0);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |p: int| 103 <= p < 112 implies #[trigger] head.edge(fs,id,p) by {
        assert(ordinary_proper_scalar_edge(fs,v,first,id,103,p));
        assert(head.at[p] == v[first+p-103] && head.at[p+1] == v[first+p-102]);
    }
    head.execute(fs,id,103,L(Get(2)));
    head.execute(fs,id,104,L(Push(0)));
    head.execute(fs,id,105,L(Get(2)));
    head.execute(fs,id,106,Op(1));
    head.execute(fs,id,107,Op(7));
    head.execute(fs,id,108,L(Set(4)));
    assert(v[first+6].active.slots[4].value == b & 0u64.wrapping_sub(b));
    head.execute(fs,id,109,L(Get(2)));
    head.execute(fs,id,110,L(Get(4)));
    head.execute(fs,id,111,Op(10));
    assert(v[first+9].active.vm.stack.last().value == 0);
    RowTrace::parse_recover_line_control(fs,bytes,v,first+9,limit);
    let q185 = first+10;
    ordinary_proper_scalar_run(fs,bytes,path,q185,limit,id,185,188);
    let at = Seq::new(189, |pc: int| {
        if 103 <= pc <= 112 {v[first+pc-103]}
        else if 185 <= pc <= 188 {v[q185+pc-185]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(189, |pc: int| at[pc].active.vm)};
    assert forall |pc: int| 103 <= pc < 112 || 185 <= pc < 188
        implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 112 {
            assert(ordinary_proper_scalar_edge(fs,v,first,id,103,pc));
        } else {
            assert(ordinary_proper_scalar_edge(fs,v,q185,id,185,pc));
        }
    }
    code
}

spec fn ordinary_short_non_power_index_steps(fs: Seq<Function>, id: usize, code: SumPart) -> bool {
    let z = code.at;
    &&& code.trial_start_if(fs,id,188,192)
    &&& if code.trial_start_taken(188) {
        code.steps(fs,id,189,191) && string_dispatch(fs,id,z[191],z[197])
    } else {
        code.steps(fs,id,192,196) && string_dispatch(fs,id,z[196],z[197])
    }
    &&& code.steps(fs,id,197,200)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_non_power_index(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    q188: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_late_code(fs,id,neg), 0 <= q188 <= limit < path.v.len(),
        path.v[q188].active.id == id, path.v[q188].active.vm.frame.pc == 188,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next, code) = out;
        let v = path.v;
        &&& q188 < next <= limit && code.at.len() == 201 && code.ready.len() == 201
        &&& code.at[188] == v[q188] && code.at[200] == v[next]
        &&& ordinary_short_non_power_index_steps(fs,id,code)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 200
        &&& v[next].callers == v[q188].callers
        &&& code.trial_start_taken(200) == (1 < v[q188].active.slots[3].value)
    }),
{
    reveal(slots_late_code);
    ordinary_short_non_power_code(fs,id,neg);
    let v = path.v;
    let a = v[q188];
    let take188 = v[q188].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q188,limit);
    let q197 = if take188 {
        ordinary_proper_scalar_run(fs,bytes,path,q188+1,limit,id,189,191);
        assert(v[q188+3].active.kind(fs) == Kind::Else(197) && q188+3 < limit);
        RowTrace::launch_vm_step(fs,bytes,v,q188+3);
        q188+4
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,q188+1,limit,id,192,196);
        RowTrace::parse_recover_line_control(fs,bytes,v,q188+5,limit);
        q188+6
    };
    ordinary_proper_scalar_run(fs,bytes,path,q197,limit,id,197,200);
    let next = q197+3;
    let at = Seq::new(201, |pc: int| {
        if pc == 188 {a}
        else if take188 && 189 <= pc <= 191 {v[q188+pc-188]}
        else if !take188 && 192 <= pc <= 196 {v[q188+pc-191]}
        else if 197 <= pc <= 200 {v[q197+pc-197]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(201, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| take188 && 189 <= pc < 191 || !take188 && 192 <= pc < 196
        || 197 <= pc < 200 implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 191 {(q188+1,189int)}
            else if pc < 196 {(q188+1,192int)}
            else {(q197,197int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert(ordinary_short_non_power_index_steps(fs,id,code));
    if take188 {
        code.execute(fs,id,189,L(Push(u64::MAX)));
        code.execute(fs,id,190,L(Set(5)));
        assert(at[191].active.slots[3] == at[188].active.slots[3]);
    } else {
        code.execute(fs,id,192,L(Get(2)));
        code.execute(fs,id,193,L(Push(1)));
        code.execute(fs,id,194,Op(5));
        code.execute(fs,id,195,L(Set(5)));
        assert(at[196].active.slots[3] == at[188].active.slots[3]);
    }
    code.execute(fs,id,197,L(Push(1)));
    code.execute(fs,id,198,L(Get(3)));
    code.execute(fs,id,199,Op(11));
    assert(at[197].active.slots[3] == a.active.slots[3]);
    (next,code)
}

/// Join the shared non-power prefix through its actual sign and index tests.
#[verifier::spinoff_prover]
proof fn ordinary_short_non_power_prefix(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_late_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            let b = a.active.slots[2].value;
            &&& a.active.id == id && a.active.vm.frame.pc == 103 && a.active.slots.len() == 19
            &&& b > 0 && b != b & 0u64.wrapping_sub(b)
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code) = out;
        &&& first < next <= limit && ordinary_short_non_power_prefix_steps(fs,id,code)
        &&& code.at.len() == 201 && code.ready.len() == 201
        &&& code.at[103] == path.v[first] && code.at[200] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 200
        &&& path.v[next].callers == path.v[first].callers
        &&& code.trial_start_taken(188) == (path.v[first].active.slots[2].value >> 63 != 0)
        &&& code.trial_start_taken(200) == (1 < path.v[first].active.slots[3].value)
    }),
{
    let head = ordinary_short_non_power_head(fs,bytes,path,first,limit,id,neg);
    head.non_power_head(fs,id,neg);
    let (next, tail) = ordinary_short_non_power_index(fs,bytes,path,first+13,limit,id,neg);
    let code = SumPart {at: head.at + tail.at.skip(189), ready: head.ready.take(188) + tail.ready.skip(188)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 103 <= pc < 188 && head.edge(fs,id,pc)
        || 188 <= pc < 200 && tail.edge(fs,id,pc) implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 188 {
            assert(code.at[pc] == head.at[pc] && code.at[pc+1] == head.at[pc+1]);
            assert(code.ready[pc] == head.ready[pc]);
        } else {
            assert(head.at[188] == tail.at[188]);
            assert(code.at[pc] == tail.at[pc] && code.at[pc+1] == tail.at[pc+1]);
            assert(code.ready[pc] == tail.ready[pc]);
        }
    }
    assert(ordinary_short_non_power_prefix_steps(fs,id,code));
    (next,code)
}

/// Bind saturation and continuation to the same child interval.
#[verifier::spinoff_prover]
proof fn ordinary_short_non_power_return(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int, id: usize, neg: usize)
    -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_late_code(fs,id,neg), visit.on_path(fs,path.v,root,finish,round),
        visit.call+1 <= first < visit.back,
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 322 && a.callers == round.entered.callers
        }),
    ensures ({
        let (next, code) = out;
        let v = path.v;
        &&& first < next < visit.back && code.short_return_steps(round,fs,id)
        &&& code.at.len() == 332 && code.ready.len() == 332
        &&& code.at[322] == v[first] && v[next].active.id == id && v[next].callers == v[first].callers
        &&& if code.trial_start_taken(327) {
            next == visit.back-1 && v[next].active.vm.frame.pc == 329
        } else {
            code.at[331] == v[next] && v[next].active.vm.frame.pc == 331
        }
    }),
{
    reveal(slots_late_code);
    ordinary_short_non_power_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    let limit = visit.back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,322,327);
    let q327 = first+5;
    let take = v[q327].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q327,limit);
    let target = q327+1;
    let next = if take {
        ordinary_proper_scalar_run(fs,bytes,path,target,limit,id,328,329);
        assert(ordinary_proper_scalar_edge(fs,v,target,id,328,328));
        let exit = target+1;
        assert(v[exit].callers == round.entered.callers);
        if exit < limit {
            assert(v[exit].active.kind(fs) == Return);
            assert(false);
        }
        exit
    } else {
        target
    };
    let at = Seq::new(332, |pc: int| {
        if 322 <= pc <= 327 {v[first+pc-322]}
        else if take && pc == 328 || !take && pc == 331 {v[target]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(332, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 322 <= pc < 327 implies #[trigger] code.edge(fs,id,pc) by {
        assert(ordinary_proper_scalar_edge(fs,v,first,id,322,pc));
        assert(at[pc] == v[first+pc-322] && at[pc+1] == v[first+pc-321]);
    }
    assert(code.short_return_steps(round,fs,id));
    (next,code)
}

spec fn ordinary_short_late_arm_steps(fs: Seq<Function>, id: usize, neg: usize,
    code: SumPart, odd: NegCall) -> bool {
    let z = code.at;
    &&& code.steps(fs,id,201,208)
    &&& odd.caller == z[208] && odd.steps(fs,neg) && odd.next == z[209]
    &&& code.trial_start_if(fs,id,209,215)
    &&& code.trial_start_taken(209) ==> code.steps(fs,id,210,214) && string_dispatch(fs,id,z[214],z[215])
    &&& string_dispatch(fs,id,z[215],z[322])
}

/// Recover the odd test and selected mask update of the last short pair.
#[verifier::spinoff_prover]
proof fn ordinary_short_late_arm(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_late_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 201
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, odd) = out;
        &&& first < next <= limit && ordinary_short_late_arm_steps(fs,id,neg,code,odd)
        &&& code.at.len() == 323 && code.ready.len() == 323
        &&& code.at[201] == path.v[first] && code.at[322] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 322
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_late_code);
    ordinary_short_non_power_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,201,208);
    let q208 = first+7;
    let odd = ordinary_short_child_not(fs,bytes,path,q208,limit,neg);
    odd.advance(fs,neg);
    let q209 = q208+5;
    let take = v[q209].active.vm.stack.last().value != 0;
    let q215 = ordinary_short_flag(fs,bytes,path,q209,limit,id,209);
    assert(v[q215].active.kind(fs) == Kind::Else(322) && q215 < limit);
    RowTrace::launch_vm_step(fs,bytes,v,q215);
    let next = q215+1;
    let at = Seq::new(323, |pc: int| {
        if 201 <= pc <= 208 {v[first+pc-201]}
        else if pc == 209 {v[q209]}
        else if take && 210 <= pc <= 214 {v[q209+pc-209]}
        else if pc == 215 {v[q215]}
        else if pc == 322 {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(323, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 201 <= pc < 208 || take && 210 <= pc < 214
        implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 208 {
            assert(ordinary_proper_scalar_edge(fs,v,first,id,201,pc));
        } else {
            assert(ordinary_proper_scalar_edge(fs,v,q209+1,id,210,pc));
        }
    }
    assert(ordinary_short_late_arm_steps(fs,id,neg,code,odd));
    (next,code,odd)
}

/// Produce a last-pair trace through the common mask test.
/// The unsaturated continuation remains at its actual PC331 snapshot.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_late_trace(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, first: int, finish: int, slots: usize, neg: usize)
    -> (out: (int, SlotsLateTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_late_code(fs,slots,neg), visit.on_path(fs,path.v,first,finish,round),
        round.entered.active.id == slots,
        ({
            let l = round.entered.active.slots;
            let b = l[2].value;
            &&& 0 < b < 9223372036854775808u64 && b != 3 && b != b & 0u64.wrapping_sub(b)
            &&& l[3].value == 2
        }),
    ensures ({
        let (next, trace) = out;
        &&& trace.steps(round,fs,slots,neg) && trace.entry.start() == path.v[visit.call+1]
        &&& if trace.code.trial_start_taken(327) {
            next == visit.back-1
        } else {
            visit.call+1 < next < visit.back
            && trace.code.at[331] == path.v[next] && path.v[next].active.vm.frame.pc == 331
        }
    }),
{
    reveal(slots_late_code);
    reveal(slots_power_code);
    let v = path.v;
    let (start, entry) = ordinary_short_child_start(fs,bytes,path,round,visit,first,finish,slots,neg);
    entry.advance(fs,slots,neg,v[visit.call]);
    let limit = visit.back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    let b = round.entered.active.slots[2].value;
    assert(b >> 63 == 0) by(bit_vector) requires b < 9223372036854775808u64;
    assert(v[start].active.slots[2].value == b && v[start].active.slots[3].value == 2);
    let (test, head) = ordinary_short_non_power_prefix(fs,bytes,path,start,limit,slots,neg);
    assert(!head.trial_start_taken(188) && head.trial_start_taken(200));
    RowTrace::parse_recover_line_control(fs,bytes,v,test,limit);
    let (mid, body, odd) = ordinary_short_late_arm(fs,bytes,path,test+1,limit,slots,neg);
    let (next, tail) = ordinary_short_non_power_return(fs,bytes,path,round,visit,first,mid,finish,slots,neg);
    let code = SumPart {
        at: head.at + body.at.skip(201) + tail.at.skip(323),
        ready: head.ready + body.ready.skip(201).take(121) + tail.ready.skip(322)
    };
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 103 <= pc < 200 && head.edge(fs,slots,pc)
        || 201 <= pc < 322 && body.edge(fs,slots,pc)
        || 322 <= pc < 331 && tail.edge(fs,slots,pc) implies #[trigger] code.edge(fs,slots,pc) by {
        if pc < 200 {
            assert(code.at[pc] == head.at[pc] && code.at[pc+1] == head.at[pc+1]);
            assert(code.ready[pc] == head.ready[pc]);
        } else if pc < 322 {
            assert(code.at[pc] == body.at[pc] && code.at[pc+1] == body.at[pc+1]);
            assert(code.ready[pc] == body.ready[pc]);
        } else {
            assert(body.at[322] == tail.at[322]);
            assert(code.at[pc] == tail.at[pc] && code.at[pc+1] == tail.at[pc+1]);
            assert(code.ready[pc] == tail.ready[pc]);
        }
    }
    let trace = SlotsLateTrace {entry,code,odd};
    reveal(SlotsLateTrace::steps);
    assert(trace.steps(round,fs,slots,neg));
    (next,trace)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_early_code(fs: Seq<Function>, id: usize, neg: usize, used: usize)
    requires slots_early_code(fs,id,neg,used),
    ensures forall |p: int| 216 <= p < 219 || p == 221 || 223 <= p < 227 || 228 <= p < 231
        || 233 <= p < 237 || 239 <= p < 242 || 244 <= p < 248 || 249 <= p < 252
        || 253 <= p < 256 || p == 257 || 259 <= p < 274 || 276 <= p < 280
        || 281 <= p < 284 || 286 <= p < 289 || 290 <= p < 293 || p == 294
        || 296 <= p < 300 || 303 <= p < 308 || 310 <= p < 317 || p == 318
        ==> {
            let op = (#[trigger] fs[id as int].code@[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(slots_early_code);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(4)),L(Push(1)),Op(10),Call(0),If(239),
        L(Get(1)),If(228),L(Get(0)),L(Push(4096)),Op(8),L(Set(0)),End(None),
        L(Get(13)),L(Push(9223372036854775807)),Op(10),Call(0),If(238),
        L(Get(0)),L(Push(256)),Op(8),L(Set(0)),End(None),End(None),
        L(Get(13)),L(Get(4)),Op(11),Call(0),If(249),
        L(Get(0)),L(Push(16384)),Op(8),L(Set(0)),End(None),
        L(Get(1)),L(Push(63)),Op(6),Call(0),
        L(Get(4)),L(Push(1)),Op(10),Call(0),Op(8),If(303),
        L(Get(0)),L(Push(1024)),Op(8),L(Set(0)),
        L(Get(0)),L(Push(2048)),Op(8),L(Set(0)),
        L(Get(2)),L(Get(2)),L(Push(1)),Op(1),Op(8),L(Push(u64::MAX)),Op(10),Call(0),If(281),
        L(Get(0)),L(Push(512)),Op(8),L(Set(0)),End(None),
        L(Get(4)),L(Push(2)),Op(11),Call(0),If(302),
        L(Get(4)),L(Push(2)),Op(10),Call(0),L(Get(1)),L(Push(63)),Op(6),Call(0),Op(8),If(301),
        L(Get(0)),L(Push(256)),Op(8),L(Set(0)),End(None),End(None),Kind::Else(321),
        L(Get(0)),L(Push(20224)),Op(7),L(Push(20224)),Op(10),Call(0),If(320),
        L(Get(0)),L(Push(1)),L(Get(2)),L(Push(1)),L(Get(2)),Op(1),L(Push(8)),Call(0),
        L(Set(0)),End(None),End(None),End(None),
    ];
    assert(SLOTS_EARLY@ == instructions) by(compute);
    assert forall |p: int| 216 <= p < 219 || p == 221 || 223 <= p < 227 || 228 <= p < 231
        || 233 <= p < 237 || 239 <= p < 242 || 244 <= p < 248 || 249 <= p < 252
        || 253 <= p < 256 || p == 257 || 259 <= p < 274 || 276 <= p < 280
        || 281 <= p < 284 || 286 <= p < 289 || 290 <= p < 293 || p == 294
        || 296 <= p < 300 || 303 <= p < 308 || 310 <= p < 317 || p == 318
        implies {
            let op = (#[trigger] c[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[p].kind == instructions[p-216]);
    }
}

spec fn ordinary_short_early_neg_steps(fs: Seq<Function>, neg: usize, code: SumPart,
    inv: Seq<NegCall>, pc: int) -> bool {
    inv.len() > pc && inv[pc].caller == code.at[pc] && inv[pc].steps(fs,neg)
        && inv[pc].next == code.at[pc+1]
}

spec fn ordinary_short_early_flag_steps(fs: Seq<Function>, id: usize, code: SumPart, pc: int) -> bool {
    &&& code.trial_start_if(fs,id,pc,pc+6)
    &&& code.trial_start_taken(pc) ==> code.steps(fs,id,pc+1,pc+5)
        && string_dispatch(fs,id,code.at[pc+5],code.at[pc+6])
}

spec fn ordinary_short_early_reach_head_steps(fs: Seq<Function>, id: usize, neg: usize,
    code: SumPart, inv: Seq<NegCall>) -> bool {
    &&& code.steps(fs,id,216,219) && ordinary_short_early_neg_steps(fs,neg,code,inv,219)
    &&& code.trial_start_if(fs,id,220,239)
    &&& code.trial_start_taken(220) ==> {
        &&& code.steps(fs,id,221,222) && ordinary_short_early_flag_steps(fs,id,code,222)
        &&& code.steps(fs,id,228,231) && ordinary_short_early_neg_steps(fs,neg,code,inv,231)
        &&& ordinary_short_early_flag_steps(fs,id,code,232) && string_dispatch(fs,id,code.at[238],code.at[239])
    }
}

/// Project the first early-pair guard and its optional nested updates.
#[verifier::spinoff_prover]
proof fn ordinary_short_early_reach_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SumPart, Seq<NegCall>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 216
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, inv) = out;
        &&& first < next <= limit && ordinary_short_early_reach_head_steps(fs,id,neg,code,inv)
        &&& code.at.len() == 240 && code.ready.len() == 240 && inv.len() == 240
        &&& code.at[216] == path.v[first] && code.at[239] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 239
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_early_code);
    ordinary_short_early_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,216,219);
    let q219 = first+3;
    let n219 = ordinary_short_child_not(fs,bytes,path,q219,limit,neg);
    n219.advance(fs,neg);
    let q220 = q219+5;
    let take220 = v[q220].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q220,limit);
    let q221 = q220+1;
    let mut q222 = q221;
    let mut q228 = q221;
    let mut q231 = q221;
    let mut q232 = q221;
    let mut q238 = q221;
    let mut take222 = false;
    let mut take232 = false;
    let mut n231 = n219;
    let next = if take220 {
        ordinary_proper_scalar_run(fs,bytes,path,q221,limit,id,221,222);
        q222 = q221+1;
        take222 = v[q222].active.vm.stack.last().value != 0;
        q228 = ordinary_short_flag(fs,bytes,path,q222,limit,id,222);
        ordinary_proper_scalar_run(fs,bytes,path,q228,limit,id,228,231);
        q231 = q228+3;
        n231 = ordinary_short_child_not(fs,bytes,path,q231,limit,neg);
        n231.advance(fs,neg);
        q232 = q231+5;
        take232 = v[q232].active.vm.stack.last().value != 0;
        q238 = ordinary_short_flag(fs,bytes,path,q232,limit,id,232);
        RowTrace::parse_recover_line_control(fs,bytes,v,q238,limit);
        q238+1
    } else {
        q221
    };
    let at = Seq::new(240, |pc: int| {
        if 216 <= pc <= 219 {v[first+pc-216]}
        else if pc == 220 {v[q220]}
        else if take220 && 221 <= pc <= 222 {v[q221+pc-221]}
        else if take220 && take222 && 223 <= pc <= 227 {v[q222+pc-222]}
        else if take220 && 228 <= pc <= 231 {v[q228+pc-228]}
        else if take220 && pc == 232 {v[q232]}
        else if take220 && take232 && 233 <= pc <= 237 {v[q232+pc-232]}
        else if take220 && pc == 238 {v[q238]}
        else if pc == 239 {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(240, |pc: int| at[pc].active.vm)};
    let inv = Seq::new(240, |pc: int| if pc == 231 {n231} else {n219});
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 216 <= pc < 219 || take220 && (pc == 221
        || take222 && 223 <= pc < 227 || 228 <= pc < 231 || take232 && 233 <= pc < 237)
        implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 219 {(first,216int)}
            else if pc == 221 {(q221,221int)}
            else if pc < 227 {(q222+1,223int)}
            else if pc < 231 {(q228,228int)}
            else {(q232+1,233int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert(ordinary_short_early_reach_head_steps(fs,id,neg,code,inv));
    (next,code,inv)
}

spec fn ordinary_short_early_reach_tail_steps(fs: Seq<Function>, id: usize, neg: usize,
    code: SumPart, inv: Seq<NegCall>) -> bool {
    &&& code.steps(fs,id,239,242) && ordinary_short_early_neg_steps(fs,neg,code,inv,242)
    &&& ordinary_short_early_flag_steps(fs,id,code,243)
    &&& code.steps(fs,id,249,252) && ordinary_short_early_neg_steps(fs,neg,code,inv,252)
    &&& code.steps(fs,id,253,256) && ordinary_short_early_neg_steps(fs,neg,code,inv,256)
    &&& code.steps(fs,id,257,258)
}

/// Project the remaining reach tests through the PC258 branch decision.
#[verifier::spinoff_prover]
proof fn ordinary_short_early_reach_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SumPart, Seq<NegCall>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 239
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, inv) = out;
        &&& first < next <= limit && ordinary_short_early_reach_tail_steps(fs,id,neg,code,inv)
        &&& code.at.len() == 259 && code.ready.len() == 259 && inv.len() == 259
        &&& code.at[239] == path.v[first] && code.at[258] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 258
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_early_code);
    ordinary_short_early_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,239,242);
    let q242 = first+3;
    let n242 = ordinary_short_child_not(fs,bytes,path,q242,limit,neg);
    n242.advance(fs,neg);
    let q243 = q242+5;
    let take = v[q243].active.vm.stack.last().value != 0;
    let q249 = ordinary_short_flag(fs,bytes,path,q243,limit,id,243);
    ordinary_proper_scalar_run(fs,bytes,path,q249,limit,id,249,252);
    let q252 = q249+3;
    let n252 = ordinary_short_child_not(fs,bytes,path,q252,limit,neg);
    n252.advance(fs,neg);
    let q253 = q252+5;
    ordinary_proper_scalar_run(fs,bytes,path,q253,limit,id,253,256);
    let q256 = q253+3;
    let n256 = ordinary_short_child_not(fs,bytes,path,q256,limit,neg);
    n256.advance(fs,neg);
    let q257 = q256+5;
    ordinary_proper_scalar_run(fs,bytes,path,q257,limit,id,257,258);
    let next = q257+1;
    let at = Seq::new(259, |pc: int| {
        if 239 <= pc <= 242 {v[first+pc-239]}
        else if pc == 243 {v[q243]}
        else if take && 244 <= pc <= 248 {v[q243+pc-243]}
        else if 249 <= pc <= 252 {v[q249+pc-249]}
        else if 253 <= pc <= 256 {v[q253+pc-253]}
        else if 257 <= pc <= 258 {v[q257+pc-257]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(259, |pc: int| at[pc].active.vm)};
    let inv = Seq::new(259, |pc: int| if pc == 252 {n252} else if pc == 256 {n256} else {n242});
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 239 <= pc < 242 || take && 244 <= pc < 248
        || 249 <= pc < 252 || 253 <= pc < 256 || pc == 257
        implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 242 {(first,239int)}
            else if pc < 248 {(q243+1,244int)}
            else if pc < 252 {(q249,249int)}
            else if pc < 256 {(q253,253int)}
            else {(q257,257int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert(ordinary_short_early_reach_tail_steps(fs,id,neg,code,inv));
    (next,code,inv)
}

/// Join the early-pair reach tests and recover the actual low/high successor.
#[verifier::spinoff_prover]
proof fn ordinary_short_early_reach(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SumPart, Seq<NegCall>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 216
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, inv) = out;
        let v = path.v;
        &&& first < next <= limit && code.at.len() == 259 && code.ready.len() == 259 && inv.len() == 259
        &&& code.at[216] == v[first]
        &&& ordinary_short_early_reach_head_steps(fs,id,neg,code,inv)
        &&& ordinary_short_early_reach_tail_steps(fs,id,neg,code,inv)
        &&& string_dispatch(fs,id,code.at[258],v[next])
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& v[next].active.vm.frame.pc == if code.trial_start_taken(258) {259int} else {303int}
    }),
{
    reveal(slots_early_code);
    let (mid, head, pre) = ordinary_short_early_reach_head(fs,bytes,path,first,limit,id,neg,used);
    let (test, tail, post) = ordinary_short_early_reach_tail(fs,bytes,path,mid,limit,id,neg,used);
    let code = SumPart {at: head.at + tail.at.skip(240), ready: head.ready.take(239) + tail.ready.skip(239)};
    let inv = pre.take(239) + post.skip(239);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 216 <= pc < 239 && head.edge(fs,id,pc)
        || 239 <= pc < 258 && tail.edge(fs,id,pc) implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 239 {
            assert(code.at[pc] == head.at[pc] && code.at[pc+1] == head.at[pc+1]);
            assert(code.ready[pc] == head.ready[pc]);
        } else {
            assert(head.at[239] == tail.at[239]);
            assert(code.at[pc] == tail.at[pc] && code.at[pc+1] == tail.at[pc+1]);
            assert(code.ready[pc] == tail.ready[pc]);
        }
    }
    assert(ordinary_short_early_reach_head_steps(fs,id,neg,code,inv));
    assert(ordinary_short_early_reach_tail_steps(fs,id,neg,code,inv));
    RowTrace::parse_recover_line_control(fs,bytes,path.v,test,limit);
    (test+1,code,inv)
}

spec fn ordinary_short_early_low_head_steps(fs: Seq<Function>, id: usize, neg: usize,
    code: SumPart, inv: Seq<NegCall>) -> bool {
    &&& code.steps(fs,id,259,274) && ordinary_short_early_neg_steps(fs,neg,code,inv,274)
    &&& ordinary_short_early_flag_steps(fs,id,code,275)
    &&& code.steps(fs,id,281,284) && ordinary_short_early_neg_steps(fs,neg,code,inv,284)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_early_low_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SumPart, Seq<NegCall>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 259
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, inv) = out;
        &&& first < next <= limit && ordinary_short_early_low_head_steps(fs,id,neg,code,inv)
        &&& code.at.len() == 286 && code.ready.len() == 286 && inv.len() == 286
        &&& code.at[259] == path.v[first] && code.at[285] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 285
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_early_code);
    ordinary_short_early_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,259,274);
    let q274 = first+15;
    let n274 = ordinary_short_child_not(fs,bytes,path,q274,limit,neg);
    n274.advance(fs,neg);
    let q275 = q274+5;
    let take = v[q275].active.vm.stack.last().value != 0;
    let q281 = ordinary_short_flag(fs,bytes,path,q275,limit,id,275);
    ordinary_proper_scalar_run(fs,bytes,path,q281,limit,id,281,284);
    let q284 = q281+3;
    let n284 = ordinary_short_child_not(fs,bytes,path,q284,limit,neg);
    n284.advance(fs,neg);
    let next = q284+5;
    let at = Seq::new(286, |pc: int| {
        if 259 <= pc <= 274 {v[first+pc-259]}
        else if pc == 275 {v[q275]}
        else if take && 276 <= pc <= 280 {v[q275+pc-275]}
        else if 281 <= pc <= 284 {v[q281+pc-281]}
        else if pc == 285 {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(286, |pc: int| at[pc].active.vm)};
    let inv = Seq::new(286, |pc: int| if pc == 284 {n284} else {n274});
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 259 <= pc < 274 || take && 276 <= pc < 280 || 281 <= pc < 284
        implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 274 {(first,259int)}
            else if pc < 280 {(q275+1,276int)}
            else {(q281,281int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert(ordinary_short_early_low_head_steps(fs,id,neg,code,inv));
    (next,code,inv)
}

spec fn ordinary_short_early_low_tail_steps(fs: Seq<Function>, id: usize, neg: usize,
    code: SumPart, inv: Seq<NegCall>) -> bool {
    &&& code.trial_start_if(fs,id,285,302)
    &&& code.trial_start_taken(285) ==> {
        &&& code.steps(fs,id,286,289) && ordinary_short_early_neg_steps(fs,neg,code,inv,289)
        &&& code.steps(fs,id,290,293) && ordinary_short_early_neg_steps(fs,neg,code,inv,293)
        &&& code.steps(fs,id,294,295) && ordinary_short_early_flag_steps(fs,id,code,295)
        &&& string_dispatch(fs,id,code.at[301],code.at[302])
    }
    &&& string_dispatch(fs,id,code.at[302],code.at[321])
}

#[verifier::spinoff_prover]
proof fn ordinary_short_early_low_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize, prior: Seq<NegCall>)
    -> (out: (int, SumPart, Seq<NegCall>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 285
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, inv) = out;
        &&& first < next <= limit && ordinary_short_early_low_tail_steps(fs,id,neg,code,inv)
        &&& code.at.len() == 322 && code.ready.len() == 322 && inv.len() == 322
        &&& code.at[285] == path.v[first] && code.at[321] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 321
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_early_code);
    ordinary_short_early_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    let take = a.active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,first,limit);
    let q286 = first+1;
    let mut q290 = q286;
    let mut q294 = q286;
    let mut q295 = q286;
    let mut q301 = q286;
    let mut take295 = false;
    let mut n289 = prior[284];
    let mut n293 = prior[284];
    let q302 = if take {
        ordinary_proper_scalar_run(fs,bytes,path,q286,limit,id,286,289);
        n289 = ordinary_short_child_not(fs,bytes,path,q286+3,limit,neg);
        n289.advance(fs,neg);
        q290 = q286+8;
        ordinary_proper_scalar_run(fs,bytes,path,q290,limit,id,290,293);
        n293 = ordinary_short_child_not(fs,bytes,path,q290+3,limit,neg);
        n293.advance(fs,neg);
        q294 = q290+8;
        ordinary_proper_scalar_run(fs,bytes,path,q294,limit,id,294,295);
        q295 = q294+1;
        take295 = v[q295].active.vm.stack.last().value != 0;
        q301 = ordinary_short_flag(fs,bytes,path,q295,limit,id,295);
        RowTrace::parse_recover_line_control(fs,bytes,v,q301,limit);
        q301+1
    } else {
        q286
    };
    assert(v[q302].active.kind(fs) == Kind::Else(321) && q302 < limit);
    RowTrace::launch_vm_step(fs,bytes,v,q302);
    let next = q302+1;
    let at = Seq::new(322, |pc: int| {
        if pc == 285 {a}
        else if take && 286 <= pc <= 289 {v[q286+pc-286]}
        else if take && 290 <= pc <= 293 {v[q290+pc-290]}
        else if take && 294 <= pc <= 295 {v[q294+pc-294]}
        else if take && take295 && 296 <= pc <= 300 {v[q295+pc-295]}
        else if take && pc == 301 {v[q301]}
        else if pc == 302 {v[q302]}
        else if pc == 321 {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(322, |pc: int| at[pc].active.vm)};
    let inv = Seq::new(322, |pc: int| if pc == 293 {n293} else {n289});
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| take && (286 <= pc < 289 || 290 <= pc < 293
        || pc == 294 || take295 && 296 <= pc < 300) implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 289 {(q286,286int)}
            else if pc < 293 {(q290,290int)}
            else if pc == 294 {(q294,294int)}
            else {(q295+1,296int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert(ordinary_short_early_low_tail_steps(fs,id,neg,code,inv));
    (next,code,inv)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_early_low(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SumPart, Seq<NegCall>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 259
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, inv) = out;
        &&& first < next <= limit && code.at.len() == 322 && code.ready.len() == 322 && inv.len() == 322
        &&& code.at[259] == path.v[first] && code.at[321] == path.v[next]
        &&& ordinary_short_early_low_head_steps(fs,id,neg,code,inv)
        &&& ordinary_short_early_low_tail_steps(fs,id,neg,code,inv)
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 321
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    let (mid, head, pre) = ordinary_short_early_low_head(fs,bytes,path,first,limit,id,neg,used);
    let (next, tail, post) = ordinary_short_early_low_tail(fs,bytes,path,mid,limit,id,neg,used,pre);
    let code = SumPart {at: head.at + tail.at.skip(286), ready: head.ready.take(285)+tail.ready.skip(285)};
    let inv = pre.take(285)+post.skip(285);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 259 <= pc < 285 && head.edge(fs,id,pc)
        || 285 <= pc < 321 && tail.edge(fs,id,pc) implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 285 {
            assert(code.at[pc] == head.at[pc] && code.at[pc+1] == head.at[pc+1]);
            assert(code.ready[pc] == head.ready[pc]);
        } else {
            assert(head.at[285] == tail.at[285]);
            assert(code.at[pc] == tail.at[pc] && code.at[pc+1] == tail.at[pc+1]);
            assert(code.ready[pc] == tail.ready[pc]);
        }
    }
    assert(ordinary_short_early_low_head_steps(fs,id,neg,code,inv));
    assert(ordinary_short_early_low_tail_steps(fs,id,neg,code,inv));
    (next,code,inv)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_code(fs: Seq<Function>, id: usize)
    requires used_code(fs,id),
    ensures forall |p: int| 0 <= p < 109 && p != 21 && p != 24 && p != 30 && p != 35
        && p != 39 && p != 44 && p != 50 && p != 55 && p != 63 && p != 68
        && p != 74 && p != 79 && p != 87 && p != 92 && p != 98 && p != 103
        ==> {
            let op = (#[trigger] fs[id as int].code@[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(used_code);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(1)),L(Get(2)),Op(9),L(Set(7)),L(Get(7)),L(Get(3)),Op(9),L(Set(8)),
        L(Get(1)),L(Get(2)),Op(7),L(Set(5)),L(Get(1)),L(Get(2)),Op(8),L(Push(u64::MAX)),Op(9),L(Set(6)),
        L(Get(6)),L(Get(8)),Op(7),If(25),L(Push(2)),L(Set(9)),End(None),
        L(Get(6)),L(Get(8)),Op(8),L(Get(8)),Op(9),If(36),L(Get(9)),L(Push(1)),Op(8),L(Set(9)),End(None),
        L(Get(5)),L(Get(8)),Op(7),If(45),L(Get(9)),L(Push(128)),Op(8),L(Set(9)),End(None),
        L(Get(5)),L(Get(8)),Op(8),L(Get(8)),Op(9),If(56),L(Get(9)),L(Push(64)),Op(8),L(Set(9)),End(None),
        L(Get(7)),L(Get(1)),Op(7),L(Set(5)),
        L(Get(5)),L(Get(8)),Op(7),If(69),L(Get(9)),L(Push(32)),Op(8),L(Set(9)),End(None),
        L(Get(5)),L(Get(8)),Op(8),L(Get(8)),Op(9),If(80),L(Get(9)),L(Push(16)),Op(8),L(Set(9)),End(None),
        L(Get(7)),L(Get(2)),Op(7),L(Set(5)),
        L(Get(5)),L(Get(8)),Op(7),If(93),L(Get(9)),L(Push(8)),Op(8),L(Set(9)),End(None),
        L(Get(5)),L(Get(8)),Op(8),L(Get(8)),Op(9),If(104),L(Get(9)),L(Push(4)),Op(8),L(Set(9)),End(None),
        L(Get(0)),L(Get(9)),L(Get(4)),Op(5),Op(8),Kind::Finish,
    ];
    assert(USED@ == instructions) by(compute);
    assert forall |p: int| 0 <= p < 109 && p != 21 && p != 24 && p != 30 && p != 35
        && p != 39 && p != 44 && p != 50 && p != 55 && p != 63 && p != 68
        && p != 74 && p != 79 && p != 87 && p != 92 && p != 98 && p != 103
        implies {
            let op = (#[trigger] c[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[p].kind == instructions[p]);
    }
}

spec fn ordinary_short_used_frame(points: Seq<RowPoint>) -> UsedCall {
    let first = points[0];
    UsedCall {
        caller: first, entered: first, exit: points.last(), next: points.last(),
        at: Seq::new(points.len(), |pc: int| points[pc].active.vm),
        locals: Seq::new(points.len(), |pc: int| points[pc].active.slots),
    }
}

proof fn ordinary_short_used_scalar(fs: Seq<Function>, v: Seq<RowPoint>, points: Seq<RowPoint>,
    first: int, id: usize, lo: int, hi: int)
    requires 0 <= lo < hi < points.len(),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] points[pc]) == v[first+pc-lo],
        forall |pc: int| lo <= pc < hi ==> #[trigger] ordinary_proper_scalar_edge(fs,v,first,id,lo,pc),
    ensures ordinary_short_used_frame(points).line(fs,id,lo,hi),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] points[pc]).active.vm.frame.pc == pc,
{
    let trace = ordinary_short_used_frame(points);
    reveal(UsedCall::edge);
    assert forall |pc: int| lo <= pc < hi implies #[trigger] trace.edge(fs,id,pc) by {
        assert(ordinary_proper_scalar_edge(fs,v,first,id,lo,pc));
        assert(points[pc] == v[first+pc-lo] && points[pc+1] == v[first+pc+1-lo]);
    }
    assert forall |pc: int| lo <= pc <= hi implies (#[trigger] points[pc]).active.vm.frame.pc == pc by {
        if pc < hi { assert(ordinary_proper_scalar_edge(fs,v,first,id,lo,pc)); }
        else { assert(ordinary_proper_scalar_edge(fs,v,first,id,lo,pc-1)); }
    }
}

/// Index the actual scalar segment using the decoded instruction positions.
#[verifier::spinoff_prover]
proof fn ordinary_short_used_line(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, lo: int, hi: int) -> (points: Seq<RowPoint>)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        used_code(fs,id), 0 <= first <= limit < path.v.len(),
        (lo,hi) == (0,18) || (lo,hi) == (56,60) || (lo,hi) == (80,84) || (lo,hi) == (104,109),
        path.v[first].active.id == id, path.v[first].active.vm.frame.pc == lo,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let v = path.v;
        let next = first+hi-lo;
        &&& next <= limit && points.len() == hi+1
        &&& points[lo] == v[first] && points[hi] == v[next]
        &&& ordinary_short_used_frame(points).line(fs,id,lo,hi)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == hi
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& forall |pc: int| lo <= pc <= hi ==> (#[trigger] points[pc]).active.vm.frame.pc == pc
    }),
{
    reveal(used_code);
    ordinary_short_used_code(fs,id);
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,lo,hi);
    let v = path.v;
    let points = Seq::new((hi+1) as nat, |pc: int| if pc >= lo {v[first+pc-lo]} else {v[first]});
    ordinary_short_used_scalar(fs,v,points,first,id,lo,hi);
    points
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_block_code(fs: Seq<Function>, id: usize, lo: int, cond: int, hi: int)
    requires used_code(fs,id),
        (lo,cond,hi) == (18,21,25) || (lo,cond,hi) == (25,30,36)
        || (lo,cond,hi) == (36,39,45) || (lo,cond,hi) == (45,50,56)
        || (lo,cond,hi) == (60,63,69) || (lo,cond,hi) == (69,74,80)
        || (lo,cond,hi) == (84,87,93) || (lo,cond,hi) == (93,98,104),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() == 110
        &&& c[cond].kind == If(hi as usize) && c[hi-1].kind == End(None)
        &&& forall |pc: int| lo <= pc < cond || cond < pc < hi-1 ==> {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
    }),
{
    reveal(used_code);
    ordinary_short_used_code(fs,id);
    assert(USED@[21] == If(25) && USED@[24] == End(None)) by(compute);
    assert(USED@[30] == If(36) && USED@[35] == End(None)) by(compute);
    assert(USED@[39] == If(45) && USED@[44] == End(None)) by(compute);
    assert(USED@[50] == If(56) && USED@[55] == End(None)) by(compute);
    assert(USED@[63] == If(69) && USED@[68] == End(None)) by(compute);
    assert(USED@[74] == If(80) && USED@[79] == End(None)) by(compute);
    assert(USED@[87] == If(93) && USED@[92] == End(None)) by(compute);
    assert(USED@[98] == If(104) && USED@[103] == End(None)) by(compute);
    let c = fs[id as int].code@;
    assert forall |pc: int| lo <= pc < cond || cond < pc < hi-1 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {}
}

/// Build one of div_used's forward-only conditional blocks from actual steps.
#[verifier::spinoff_prover]
proof fn ordinary_short_used_block(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, lo: int, cond: int, hi: int)
    -> (out: (int, Seq<RowPoint>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        used_code(fs,id), 0 <= first <= limit < path.v.len(),
        (lo,cond,hi) == (18,21,25) || (lo,cond,hi) == (25,30,36)
        || (lo,cond,hi) == (36,39,45) || (lo,cond,hi) == (45,50,56)
        || (lo,cond,hi) == (60,63,69) || (lo,cond,hi) == (69,74,80)
        || (lo,cond,hi) == (84,87,93) || (lo,cond,hi) == (93,98,104),
        path.v[first].active.id == id, path.v[first].active.vm.frame.pc == lo,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next, points) = out;
        let v = path.v;
        &&& first < next <= limit && points.len() == hi+1
        &&& points[lo] == v[first] && points[hi] == v[next]
        &&& ordinary_short_used_frame(points).block(fs,id,lo,cond,hi)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == hi
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& forall |pc: int| lo <= pc <= cond || points[cond].active.vm.stack.last().value != 0
            && cond < pc < hi || pc == hi ==> (#[trigger] points[pc]).active.vm.frame.pc == pc
    }),
{
    ordinary_short_used_block_code(fs,id,lo,cond,hi);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,lo,cond);
    let branch = first+cond-lo;
    let take = v[branch].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,branch,limit);
    let next = if take {
        ordinary_proper_scalar_run(fs,bytes,path,branch+1,limit,id,cond+1,hi-1);
        let end = branch+hi-cond-1;
        RowTrace::parse_recover_line_control(fs,bytes,v,end,limit);
        end+1
    } else {
        branch+1
    };
    let points = Seq::new((hi+1) as nat, |pc: int| {
        if lo <= pc <= cond || take && cond < pc < hi {v[first+pc-lo]}
        else if pc == hi {v[next]}
        else {v[first]}
    });
    let trace = ordinary_short_used_frame(points);
    ordinary_short_used_scalar(fs,v,points,first,id,lo,cond);
    reveal(UsedCall::edge);
    assert(trace.edge(fs,id,cond));
    if take {
        ordinary_short_used_scalar(fs,v,points,branch+1,id,cond+1,hi-1);
        assert(trace.edge(fs,id,hi-1));
    }
    assert(trace.block(fs,id,lo,cond,hi));
    (next,points)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_copy(fs: Seq<Function>, id: usize, from: Seq<RowPoint>, to: Seq<RowPoint>,
    lo: int, cond: int, hi: int)
    requires used_code(fs,id), 0 <= lo <= cond <= hi < from.len(), hi < to.len(),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] from[pc]) == to[pc],
        ({
            let trace = ordinary_short_used_frame(from);
            let taken = from[cond].active.vm.stack.last().value != 0;
            &&& if cond < hi {
                &&& fs[id as int].code@[cond].kind == If(hi as usize)
                &&& trace.block(fs,id,lo,cond,hi)
            } else { trace.line(fs,id,lo,hi) }
            &&& forall |pc: int| lo <= pc < hi && (pc <= cond || taken) ==> {
                let p = #[trigger] from[pc];
                &&& p.active.vm.frame.pc == pc
                &&& pc != cond ==> !(fs[id as int].code@[pc].kind is If)
            }
        }),
    ensures if cond < hi { ordinary_short_used_frame(to).block(fs,id,lo,cond,hi) }
        else { ordinary_short_used_frame(to).line(fs,id,lo,hi) },
{
    let x = ordinary_short_used_frame(from);
    let y = ordinary_short_used_frame(to);
    let taken = from[cond].active.vm.stack.last().value != 0;
    reveal(UsedCall::edge);
    assert forall |pc: int| lo <= pc < hi && (pc <= cond || taken)
        implies #[trigger] y.edge(fs,id,pc) by {
        assert(x.edge(fs,id,pc));
        assert(from[pc] == to[pc] && from[pc+1] == to[pc+1] && from[hi] == to[hi]);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_join_line(fs: Seq<Function>, id: usize, from: Seq<RowPoint>,
    to: Seq<RowPoint>, lo: int, hi: int)
    requires used_code(fs,id), 0 <= lo <= hi < from.len(), hi < to.len(),
        (lo,hi) == (0,18) || (lo,hi) == (56,60) || (lo,hi) == (80,84) || (lo,hi) == (104,109),
        ordinary_short_used_frame(from).line(fs,id,lo,hi),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] from[pc]) == to[pc],
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] from[pc]).active.vm.frame.pc == pc,
    ensures ordinary_short_used_frame(to).line(fs,id,lo,hi),
{
    ordinary_short_used_code(fs,id);
    ordinary_short_used_copy(fs,id,from,to,lo,hi,hi);
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_join_block(fs: Seq<Function>, id: usize, from: Seq<RowPoint>,
    to: Seq<RowPoint>, lo: int, cond: int, hi: int)
    requires used_code(fs,id), 0 <= lo <= cond < hi < from.len(), hi < to.len(),
        (lo,cond,hi) == (18,21,25) || (lo,cond,hi) == (25,30,36)
        || (lo,cond,hi) == (36,39,45) || (lo,cond,hi) == (45,50,56)
        || (lo,cond,hi) == (60,63,69) || (lo,cond,hi) == (69,74,80)
        || (lo,cond,hi) == (84,87,93) || (lo,cond,hi) == (93,98,104),
        ordinary_short_used_frame(from).block(fs,id,lo,cond,hi),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] from[pc]) == to[pc],
        forall |pc: int| lo <= pc <= cond || from[cond].active.vm.stack.last().value != 0
            && cond < pc < hi || pc == hi ==> (#[trigger] from[pc]).active.vm.frame.pc == pc,
    ensures ordinary_short_used_frame(to).block(fs,id,lo,cond,hi),
{
    reveal(used_code);
    ordinary_short_used_code(fs,id);
    assert(USED@[21] == If(25) && USED@[24] == End(None)) by(compute);
    assert(USED@[30] == If(36) && USED@[35] == End(None)) by(compute);
    assert(USED@[39] == If(45) && USED@[44] == End(None)) by(compute);
    assert(USED@[50] == If(56) && USED@[55] == End(None)) by(compute);
    assert(USED@[63] == If(69) && USED@[68] == End(None)) by(compute);
    assert(USED@[74] == If(80) && USED@[79] == End(None)) by(compute);
    assert(USED@[87] == If(93) && USED@[92] == End(None)) by(compute);
    assert(USED@[98] == If(104) && USED@[103] == End(None)) by(compute);
    ordinary_short_used_copy(fs,id,from,to,lo,cond,hi);
}

spec fn ordinary_short_used_first_steps(fs: Seq<Function>, id: usize, points: Seq<RowPoint>) -> bool {
    let t = ordinary_short_used_frame(points);
    &&& t.line(fs,id,0,18)
    &&& t.block(fs,id,18,21,25) && t.block(fs,id,25,30,36)
    &&& t.block(fs,id,36,39,45) && t.block(fs,id,45,50,56)
    &&& forall |pc: int| 0 <= pc <= 18 || 18 <= pc <= 21 || 25 <= pc <= 30 || 36 <= pc <= 39
        || 45 <= pc <= 50 || pc == 56
        || points[21].active.vm.stack.last().value != 0 && 21 < pc < 25
        || points[30].active.vm.stack.last().value != 0 && 30 < pc < 36
        || points[39].active.vm.stack.last().value != 0 && 39 < pc < 45
        || points[50].active.vm.stack.last().value != 0 && 50 < pc < 56
        ==> (#[trigger] points[pc]).active.vm.frame.pc == pc
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_first(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize) -> (out: (int, Seq<RowPoint>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        used_code(fs,id), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id, path.v[first].active.vm.frame.pc == 0,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next, points) = out;
        let v = path.v;
        &&& first < next <= limit && points.len() == 57
        &&& points[0] == v[first] && points[56] == v[next]
        &&& ordinary_short_used_first_steps(fs,id,points)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 56
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    let a = ordinary_short_used_line(fs,bytes,path,first,limit,id,0,18);
    let (q25,b) = ordinary_short_used_block(fs,bytes,path,first+18,limit,id,18,21,25);
    let (q36,c) = ordinary_short_used_block(fs,bytes,path,q25,limit,id,25,30,36);
    let (q45,d) = ordinary_short_used_block(fs,bytes,path,q36,limit,id,36,39,45);
    let (next,e) = ordinary_short_used_block(fs,bytes,path,q45,limit,id,45,50,56);
    let points = a + b.skip(19) + c.skip(26) + d.skip(37) + e.skip(46);
    assert forall |pc: int| 0 <= pc <= 18 implies (#[trigger] a[pc]) == points[pc] by {}
    assert forall |pc: int| 18 <= pc <= 25 implies (#[trigger] b[pc]) == points[pc] by {}
    assert forall |pc: int| 25 <= pc <= 36 implies (#[trigger] c[pc]) == points[pc] by {}
    assert forall |pc: int| 36 <= pc <= 45 implies (#[trigger] d[pc]) == points[pc] by {}
    assert forall |pc: int| 45 <= pc <= 56 implies (#[trigger] e[pc]) == points[pc] by {}
    ordinary_short_used_join_line(fs,id,a,points,0,18);
    ordinary_short_used_join_block(fs,id,b,points,18,21,25);
    ordinary_short_used_join_block(fs,id,c,points,25,30,36);
    ordinary_short_used_join_block(fs,id,d,points,36,39,45);
    ordinary_short_used_join_block(fs,id,e,points,45,50,56);
    assert(ordinary_short_used_first_steps(fs,id,points));
    (next,points)
}

spec fn ordinary_short_used_middle_steps(fs: Seq<Function>, id: usize, points: Seq<RowPoint>) -> bool {
    let t = ordinary_short_used_frame(points);
    &&& t.line(fs,id,56,60)
    &&& t.block(fs,id,60,63,69) && t.block(fs,id,69,74,80)
    &&& forall |pc: int| 56 <= pc <= 63 || 69 <= pc <= 74 || pc == 80
        || points[63].active.vm.stack.last().value != 0 && 63 < pc < 69
        || points[74].active.vm.stack.last().value != 0 && 74 < pc < 80
        ==> (#[trigger] points[pc]).active.vm.frame.pc == pc
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_middle(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize) -> (out: (int, Seq<RowPoint>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        used_code(fs,id), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id, path.v[first].active.vm.frame.pc == 56,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next, points) = out;
        let v = path.v;
        &&& first < next <= limit && points.len() == 81
        &&& points[56] == v[first] && points[80] == v[next]
        &&& ordinary_short_used_middle_steps(fs,id,points)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 80
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    let a = ordinary_short_used_line(fs,bytes,path,first,limit,id,56,60);
    let (q69,b) = ordinary_short_used_block(fs,bytes,path,first+4,limit,id,60,63,69);
    let (next,c) = ordinary_short_used_block(fs,bytes,path,q69,limit,id,69,74,80);
    let points = a + b.skip(61) + c.skip(70);
    assert forall |pc: int| 56 <= pc <= 60 implies (#[trigger] a[pc]) == points[pc] by {}
    assert forall |pc: int| 60 <= pc <= 69 implies (#[trigger] b[pc]) == points[pc] by {}
    assert forall |pc: int| 69 <= pc <= 80 implies (#[trigger] c[pc]) == points[pc] by {}
    ordinary_short_used_join_line(fs,id,a,points,56,60);
    ordinary_short_used_join_block(fs,id,b,points,60,63,69);
    ordinary_short_used_join_block(fs,id,c,points,69,74,80);
    assert(ordinary_short_used_middle_steps(fs,id,points));
    (next,points)
}

spec fn ordinary_short_used_last_steps(fs: Seq<Function>, id: usize, points: Seq<RowPoint>) -> bool {
    let t = ordinary_short_used_frame(points);
    &&& t.line(fs,id,80,84)
    &&& t.block(fs,id,84,87,93) && t.block(fs,id,93,98,104)
    &&& t.line(fs,id,104,109)
    &&& forall |pc: int| 80 <= pc <= 87 || 93 <= pc <= 98 || 104 <= pc <= 109
        || points[87].active.vm.stack.last().value != 0 && 87 < pc < 93
        || points[98].active.vm.stack.last().value != 0 && 98 < pc < 104
        ==> (#[trigger] points[pc]).active.vm.frame.pc == pc
}

#[verifier::spinoff_prover]
proof fn ordinary_short_used_last(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize) -> (out: (int, Seq<RowPoint>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        used_code(fs,id), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id, path.v[first].active.vm.frame.pc == 80,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next, points) = out;
        let v = path.v;
        &&& first < next <= limit && points.len() == 110
        &&& points[80] == v[first] && points[109] == v[next]
        &&& ordinary_short_used_last_steps(fs,id,points)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 109
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    let a = ordinary_short_used_line(fs,bytes,path,first,limit,id,80,84);
    let (q93,b) = ordinary_short_used_block(fs,bytes,path,first+4,limit,id,84,87,93);
    let (q104,c) = ordinary_short_used_block(fs,bytes,path,q93,limit,id,93,98,104);
    let d = ordinary_short_used_line(fs,bytes,path,q104,limit,id,104,109);
    let points = a + b.skip(85) + c.skip(94) + d.skip(105);
    assert forall |pc: int| 80 <= pc <= 84 implies (#[trigger] a[pc]) == points[pc] by {}
    assert forall |pc: int| 84 <= pc <= 93 implies (#[trigger] b[pc]) == points[pc] by {}
    assert forall |pc: int| 93 <= pc <= 104 implies (#[trigger] c[pc]) == points[pc] by {}
    assert forall |pc: int| 104 <= pc <= 109 implies (#[trigger] d[pc]) == points[pc] by {}
    ordinary_short_used_join_line(fs,id,a,points,80,84);
    ordinary_short_used_join_block(fs,id,b,points,84,87,93);
    ordinary_short_used_join_block(fs,id,c,points,93,98,104);
    ordinary_short_used_join_line(fs,id,d,points,104,109);
    assert(ordinary_short_used_last_steps(fs,id,points));
    (q104+5,points)
}

/// Recover the actual arguments, decoded edges and first return of div_used.
/// Recover the actual arguments, decoded edges and first return of div_used.
#[verifier::spinoff_prover]
proof fn ordinary_short_used_call(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    call: int, limit: int, id: usize) -> (out: (int, UsedCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        used_code(fs,id), 0 <= call < limit < path.v.len(),
        path.v[call].active.kind(fs) == Call(id),
        path.v[call].active.id < fs.len(),
        path.v[call].active.vm.frame.pc < fs[path.v[call].active.id as int].code@.len(),
        path.v[limit].callers.len() <= path.v[call].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (back, trace) = out;
        &&& call+1 < back <= limit && trace.steps(fs,id)
        &&& trace.caller == path.v[call] && trace.entered == path.v[call+1]
        &&& trace.exit == path.v[back-1] && trace.next == path.v[back]
        &&& trace.exit.active.vm.frame.pc == 109 && trace.exit.active.kind(fs) == Kind::Finish
        &&& trace.exit.resume(fs,trace.next)
        &&& RowTrace::ordinary_shallower(path.v,call+1).index_of_first(true) == Some(back-call-1)
    }),
{
    reveal(used_code);
    let v = path.v;
    let start = call+1;
    assert(fs[v[call].active.id as int].code@.len() <= usize::MAX);
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    let child_limit = back-1;
    assert(v[child_limit].resume(fs,v[back]));
    assert(matches!(v.index(child_limit).active.kind(fs), Kind::Return | Kind::Finish));
    let (q56,a) = ordinary_short_used_first(fs,bytes,path,start,child_limit,id);
    let (q80,b) = ordinary_short_used_middle(fs,bytes,path,q56,child_limit,id);
    let (exit,c) = ordinary_short_used_last(fs,bytes,path,q80,child_limit,id);
    assert(USED@[109] == Kind::Finish) by(compute);
    assert(v[exit].active.kind(fs) == Kind::Finish && v[exit].callers == v[start].callers);
    assert(exit == child_limit) by {
        if exit < child_limit {
            assert(v[exit].callers.len() == v[call].callers.len()+1);
            assert(!matches!(v.index(exit).active.kind(fs), Kind::Return | Kind::Finish));
        }
    }
    let points = a + b.skip(57) + c.skip(81);
    assert forall |pc: int| 0 <= pc <= 56 implies (#[trigger] a[pc]) == points[pc] by {}
    assert forall |pc: int| 56 <= pc <= 80 implies (#[trigger] b[pc]) == points[pc] by {}
    assert forall |pc: int| 80 <= pc <= 109 implies (#[trigger] c[pc]) == points[pc] by {}
    ordinary_short_used_join_line(fs,id,a,points,0,18);
    ordinary_short_used_join_block(fs,id,a,points,18,21,25);
    ordinary_short_used_join_block(fs,id,a,points,25,30,36);
    ordinary_short_used_join_block(fs,id,a,points,36,39,45);
    ordinary_short_used_join_block(fs,id,a,points,45,50,56);
    ordinary_short_used_join_line(fs,id,b,points,56,60);
    ordinary_short_used_join_block(fs,id,b,points,60,63,69);
    ordinary_short_used_join_block(fs,id,b,points,69,74,80);
    ordinary_short_used_join_line(fs,id,c,points,80,84);
    ordinary_short_used_join_block(fs,id,c,points,84,87,93);
    ordinary_short_used_join_block(fs,id,c,points,93,98,104);
    ordinary_short_used_join_line(fs,id,c,points,104,109);
    let source = ordinary_short_used_frame(points);
    let trace = UsedCall {caller: v[call], entered: v[start], exit: v[exit], next: v[exit+1], ..source};
    reveal(UsedCall::edge);
    assert forall |pc: int| source.edge(fs,id,pc) implies #[trigger] trace.edge(fs,id,pc) by {}
    reveal(UsedCall::steps);
    assert(trace.steps(fs,id));
    (exit+1,trace)
}


spec fn ordinary_short_early_high_steps(fs: Seq<Function>, id: usize, neg: usize, used: usize,
    code: SumPart, inv: Seq<NegCall>, used_call: UsedCall) -> bool {
    let z = code.at;
    &&& code.steps(fs,id,303,308) && ordinary_short_early_neg_steps(fs,neg,code,inv,308)
    &&& code.trial_start_if(fs,id,309,320)
    &&& code.trial_start_taken(309) ==> {
        &&& code.steps(fs,id,310,317) && used_call.caller == z[317]
        &&& used_call.steps(fs,used) && used_call.next == z[318]
        &&& string_local(fs,id,z[318],z[319]) && string_dispatch(fs,id,z[319],z[320])
    }
    &&& string_dispatch(fs,id,z[320],z[321])
}

/// Project the high branch and its optional div_used invocation.
#[verifier::spinoff_prover]
proof fn ordinary_short_early_high(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize)
    -> (out: (int, SumPart, Seq<NegCall>, UsedCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 303
            &&& path.v[limit].callers.len() <= a.callers.len()
            &&& matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (next, code, inv, used_call) = out;
        &&& first < next <= limit && ordinary_short_early_high_steps(fs,id,neg,used,code,inv,used_call)
        &&& code.at.len() == 322 && code.ready.len() == 322 && inv.len() == 322
        &&& code.at[303] == path.v[first] && code.at[321] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 321
        &&& path.v[next].callers == path.v[first].callers
    }),
{
    reveal(slots_early_code);
    ordinary_short_early_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,303,308);
    let q308 = first+5;
    let n308 = ordinary_short_child_not(fs,bytes,path,q308,limit,neg);
    n308.advance(fs,neg);
    let q309 = q308+5;
    let take = v[q309].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q309,limit);
    let q310 = q309+1;
    let mut q318 = q310;
    // No UsedCall obligation exists on the skipped arm.
    let mut used_call = ordinary_short_used_frame(seq![a]);
    let q320 = if take {
        ordinary_proper_scalar_run(fs,bytes,path,q310,limit,id,310,317);
        let (back, actual) = ordinary_short_used_call(fs,bytes,path,q310+7,limit,used);
        actual.advance(fs,used);
        q318 = back;
        used_call = actual;
        ordinary_proper_scalar_run(fs,bytes,path,q318,limit,id,318,319);
        assert(ordinary_proper_scalar_edge(fs,v,q318,id,318,318));
        RowTrace::parse_recover_line_control(fs,bytes,v,q318+1,limit);
        q318+2
    } else {
        q310
    };
    RowTrace::parse_recover_line_control(fs,bytes,v,q320,limit);
    let next = q320+1;
    let at = Seq::new(322, |pc: int| {
        if 303 <= pc <= 308 {v[first+pc-303]}
        else if pc == 309 {v[q309]}
        else if take && 310 <= pc <= 317 {v[q310+pc-310]}
        else if take && 318 <= pc <= 319 {v[q318+pc-318]}
        else if pc == 320 {v[q320]}
        else if pc == 321 {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(322, |pc: int| at[pc].active.vm)};
    let inv = Seq::new(322, |pc: int| n308);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 303 <= pc < 308 || take && 310 <= pc < 317
        implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 308 { assert(ordinary_proper_scalar_edge(fs,v,first,id,303,pc)); }
        else { assert(ordinary_proper_scalar_edge(fs,v,q310,id,310,pc)); }
    }
    assert(ordinary_short_early_high_steps(fs,id,neg,used,code,inv,used_call));
    (next,code,inv,used_call)
}

/// Build the early-pair certificate through PC322 and the common mask test.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_early_trace(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, first: int, finish: int, slots: usize, neg: usize, used: usize)
    -> (out: (int, SlotsEarlyTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_early_code(fs,slots,neg,used), visit.on_path(fs,path.v,first,finish,round),
        round.entered.active.id == slots,
        ({
            let l = round.entered.active.slots;
            let b = l[2].value;
            &&& b > 0 && b != 3 && b != b & 0u64.wrapping_sub(b) && l[3].value < 2
        }),
    ensures ({
        let (next, trace) = out;
        &&& trace.steps(round,fs,slots,neg,used) && trace.entry.start() == path.v[visit.call+1]
        &&& if trace.code.trial_start_taken(327) {
            next == visit.back-1
        } else {
            visit.call+1 < next < visit.back
            && trace.code.at[331] == path.v[next] && path.v[next].active.vm.frame.pc == 331
        }
    }),
{
    reveal(slots_early_code);
    reveal(slots_late_code);
    reveal(slots_power_code);
    let v = path.v;
    let (start, entry) = ordinary_short_child_start(fs,bytes,path,round,visit,first,finish,slots,neg);
    entry.advance(fs,slots,neg,v[visit.call]);
    let limit = visit.back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    let (test, head) = ordinary_short_non_power_prefix(fs,bytes,path,start,limit,slots,neg);
    assert(!head.trial_start_taken(200));
    RowTrace::parse_recover_line_control(fs,bytes,v,test,limit);
    let (arm, reach, pre) = ordinary_short_early_reach(fs,bytes,path,test+1,limit,slots,neg,used);
    let take = reach.trial_start_taken(258);
    let (q321, body, post, used_call) = if take {
        let (q,b,i) = ordinary_short_early_low(fs,bytes,path,arm,limit,slots,neg,used);
        (q,b,i,ordinary_short_used_frame(seq![v[arm]]))
    } else {
        ordinary_short_early_high(fs,bytes,path,arm,limit,slots,neg,used)
    };
    RowTrace::parse_recover_line_control(fs,bytes,v,q321,limit);
    let (next, tail) = ordinary_short_non_power_return(fs,bytes,path,round,visit,first,q321+1,finish,slots,neg);
    let code = SumPart {
        at: head.at + reach.at.skip(201) + body.at.skip(259) + tail.at.skip(322),
        ready: head.ready + reach.ready.skip(201) + body.ready.skip(259) + tail.ready.skip(322)
    };
    let inv = pre + post.skip(259);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 103 <= pc < 200 && head.edge(fs,slots,pc)
        || 216 <= pc < 258 && reach.edge(fs,slots,pc)
        || 259 <= pc < 321 && body.edge(fs,slots,pc)
        || 322 <= pc < 331 && tail.edge(fs,slots,pc)
        implies #[trigger] code.edge(fs,slots,pc) by {
        if pc < 200 {
            assert(code.at[pc] == head.at[pc] && code.at[pc+1] == head.at[pc+1]);
            assert(code.ready[pc] == head.ready[pc]);
        } else if pc < 258 {
            assert(code.at[pc] == reach.at[pc] && code.at[pc+1] == reach.at[pc+1]);
            assert(code.ready[pc] == reach.ready[pc]);
        } else if pc < 321 {
            assert(code.at[pc] == body.at[pc] && code.at[pc+1] == body.at[pc+1]);
            assert(code.ready[pc] == body.ready[pc]);
        } else {
            assert(code.at[pc] == tail.at[pc] && code.at[pc+1] == tail.at[pc+1]);
            assert(code.ready[pc] == tail.ready[pc]);
        }
    }
    let trace = SlotsEarlyTrace {entry,code,inv,used_call};
    reveal(SlotsEarlyTrace::steps);
    assert(trace.steps(round,fs,slots,neg,used));
    (next,trace)
}

// Insert inside leaf_clock_hard.rs's verus! block, after ordinary_short_used_call.
// The input index is the PC331 snapshot returned by the unsaturated early/late trace.

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_code(fs: Seq<Function>, id: usize, neg: usize, used: usize)
    requires slots_ones_code(fs,id,neg,used),
    ensures id < fs.len(), fs[id as int].code@.len() > 392,
        neg_code(fs,neg), used_code(fs,used),
        ({
            let c = fs[id as int].code@;
            &&& c[339].kind == Call(neg) && c[344].kind == Call(neg)
            &&& c[346].kind == If(392)
            &&& c[354].kind == Call(used) && c[363].kind == Call(used)
            &&& c[355].kind == L(Set(0)) && c[364].kind == L(Set(0))
            &&& c[372].kind == If(378) && c[377].kind == End(None)
            &&& c[383].kind == If(389) && c[388].kind == End(None)
            &&& c[389].kind == L(Get(0)) && c[390].kind == Return
        }),
        forall |pc: int| 331 <= pc < 339 || 340 <= pc < 344 || pc == 345
            || 347 <= pc < 354 || pc == 355 || 356 <= pc < 363 || pc == 364
            || 365 <= pc < 372 || 373 <= pc < 377 || 378 <= pc < 383
            || 384 <= pc < 388 || pc == 389 ==> {
            let op = (#[trigger] fs[id as int].code@[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(slots_ones_code);
    reveal(slots_early_code);
    reveal(ones_op);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(13)),L(Get(5)),Op(11),L(Get(13)),L(Get(13)),L(Push(1)),Op(0),Op(7),Call(0),
        Op(7),L(Get(13)),L(Push(0)),Op(10),Call(0),Op(7),If(392),
        L(Get(0)),L(Get(13)),L(Get(2)),L(Get(13)),L(Get(2)),Op(1),L(Push(8)),Call(0),L(Set(0)),
        L(Get(0)),L(Push(1)),L(Get(2)),L(Push(1)),L(Get(2)),Op(1),L(Push(8)),Call(0),L(Set(0)),
        L(Get(13)),L(Push(1)),Op(5),L(Set(11)),
        L(Get(11)),L(Get(2)),Op(7),If(378),L(Get(0)),L(Push(1024)),Op(8),L(Set(0)),End(None),
        L(Get(11)),L(Get(2)),Op(8),L(Get(2)),Op(9),If(389),
        L(Get(0)),L(Push(256)),Op(8),L(Set(0)),End(None),L(Get(0)),
    ];
    assert(SLOTS_ONES@ == instructions) by(compute);
    assert forall |pc: int| 331 <= pc < 339 || 340 <= pc < 344 || pc == 345
        || 347 <= pc < 354 || pc == 355 || 356 <= pc < 363 || pc == 364
        || 365 <= pc < 372 || 373 <= pc < 377 || 378 <= pc < 383
        || 384 <= pc < 388 || pc == 389 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[pc].kind == instructions[pc-331]);
    }
}

/// Project the actual two not calls and the PC346 branch.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_guard(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 331 && a.active.slots.len() == 19
            &&& path.v[limit].callers == a.callers
            &&& matches!(path.v.index(limit).active.kind(fs), Return | Finish)
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let a = v[first];
        let target = if trace.code.trial_start_taken(346) {347int} else {392int};
        &&& next == first+24 && next <= limit
        &&& trace.guard_steps(fs,id,neg) && trace.code.at.len() == 502
        &&& trace.code.ready == Seq::new(502, |pc: int| trace.code.at[pc].active.vm)
        &&& trace.code.at[331] == a && trace.code.at[target] == v[next]
        &&& trace.code.steps(fs,id,331,339) && trace.code.steps(fs,id,340,344)
        &&& trace.code.steps(fs,id,345,346)
        &&& trace.run.caller == v[first+8] && trace.run.next == v[first+13]
        &&& trace.nonzero.caller == v[first+17] && trace.nonzero.next == v[first+22]
        &&& trace.code.trial_start_taken(346) == ones_guard(a.active.slots[13].value,a.active.slots[5].value)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == target
        &&& v[next].active.vm.stack == a.active.vm.stack && v[next].active.slots == a.active.slots
        &&& v[next].active.vm.fuel + 46 == a.active.vm.fuel
        &&& v[next].callers == a.callers && v[next].heaps == a.heaps
    }),
{
    ordinary_short_ones_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,331,339);
    let q339 = first+8;
    assert(q339 < limit && v[q339].active.kind(fs) == Call(neg));
    let run = ordinary_short_child_not(fs,bytes,path,q339,limit,neg);
    run.advance(fs,neg);
    let q340 = q339+5;
    ordinary_proper_scalar_run(fs,bytes,path,q340,limit,id,340,344);
    let q344 = q340+4;
    assert(q344 < limit && v[q344].active.kind(fs) == Call(neg));
    let nonzero = ordinary_short_child_not(fs,bytes,path,q344,limit,neg);
    nonzero.advance(fs,neg);
    let q345 = q344+5;
    ordinary_proper_scalar_run(fs,bytes,path,q345,limit,id,345,346);
    let q346 = q345+1;
    let take = v[q346].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q346,limit);
    let next = q346+1;
    let target = if take {347int} else {392int};
    assert(v[next].active.vm.frame.pc == target);
    let at = Seq::new(502, |pc: int| {
        if 331 <= pc <= 339 {v[first+pc-331]}
        else if 340 <= pc <= 344 {v[q340+pc-340]}
        else if 345 <= pc <= 346 {v[q345+pc-345]}
        else if pc == target {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(502, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 331 <= pc < 339 || 340 <= pc < 344 || pc == 345
        implies #[trigger] code.edge(fs,id,pc) by {
        let (start, lo) = if pc < 340 {(first,331int)}
            else if pc < 345 {(q340,340int)} else {(q345,345int)};
        assert(ordinary_proper_scalar_edge(fs,v,start,id,lo,pc));
        let i = start+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    // Only guard_steps is certified here. The true arm fills wide and one;
    // the false arm uses the observed PC392 point to continue the trace.
    let unused = ordinary_short_used_frame(seq![a]);
    let trace = SlotsOnesTrace {
        code, run, nonzero, wide: unused, one: unused,
        contiguous: run, ordered: run, reached: run, large: run, power: run,
        tail: ClockTailTrace {code, short: run, high: run, holes: run},
        band_test: run, not_max: run, within: run, solid: run, no_top: run,
        no_gap: run, no_second: run, done: run, gap_empty: run,
    };
    assert(code.steps(fs,id,331,339) && code.steps(fs,id,340,344) && code.steps(fs,id,345,346));
    assert(code.trial_start_if(fs,id,346,392));
    assert(trace.guard_steps(fs,id,neg));
    trace.guard(fs,id,neg,used);
    (next,trace)
}

// An earlier pop of the same waiting frame cannot be followed by a push of
// that frame again. After entering div_used the fuel is strictly smaller.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_waiting(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    call: int, at: int, last: int)
    requires vm_prefix(fs,bytes,v), 0 <= call && call+1 <= at <= last < v.len(),
        v[call+1].active.vm.fuel < v[call].active.vm.fuel,
        v[last].callers == v[call].callers.push(v[call].active),
    ensures v[at].callers.len() > v[call].callers.len(),
        v[at].callers[v[call].callers.len() as int] == v[call].active,
    decreases last-at,
{
    let depth = v[call].callers.len() as int;
    if at < last {
        ordinary_short_ones_waiting(fs,bytes,v,call,at+1,last);
        RowTrace::launch_vm_step(fs,bytes,v,at);
        let a = v[at];
        let b = v[at+1];
        match a.active.kind(fs) {
            Kind::Call(_) => {
                assert(a.call(fs,b));
                if a.callers.len() == depth {
                    RowTrace::ordinary_parse_fuel(fs,bytes,v,call+1,at);
                    assert(b.callers[depth] == a.active);
                    assert(false);
                }
            },
            Return | Finish => {
                assert(a.resume(fs,b));
            },
            _ => {
                assert(a.callers == b.callers);
            },
        }
        assert(depth < a.callers.len() && a.callers[depth] == b.callers[depth]);
    }
}

/// Replay seven scalar argument instructions, the actual div_used child
/// and the Set(0) in the original slots frame.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_endpoint(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize, pc: int)
    -> (out: (int, int, SumPart, UsedCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), pc == 347 || pc == 356,
        0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == pc,
        path.v[limit].callers == path.v[first].callers,
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
    ensures ({
        let (next, back, code, child) = out;
        let v = path.v;
        let call = first+7;
        &&& call+1 < back && next == back+1 && next <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& code.at.len() == pc+10 && code.at[pc] == v[first] && code.at[pc+9] == v[next]
        &&& code.ready == Seq::new((pc+10) as nat, |p: int| code.at[p].active.vm)
        &&& code.steps(fs,id,pc,pc+7)
        &&& child.caller == v[call] && child.entered == v[call+1]
        &&& child.exit == v[back-1] && child.next == v[back]
        &&& child.entered.callers == v[call].callers.push(v[call].active)
        &&& child.exit.callers == child.entered.callers && child.exit.resume(fs,child.next)
        &&& v[call].active.vm.frame.pc == pc+7 && v[back].active.vm.frame.pc == pc+8
        &&& child.caller == code.at[pc+7] && child.steps(fs,used) && child.next == code.at[pc+8]
        &&& string_local(fs,id,code.at[pc+8],code.at[pc+9])
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == pc+9
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_ones_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,pc,pc+7);
    let call = first+7;
    assert(v[call].active.kind(fs) == Call(used) && call < limit);
    let (back, child) = ordinary_short_used_call(fs,bytes,path,call,limit,used);
    child.advance(fs,used);
    reveal(UsedCall::steps);
    reveal(used_code);
    assert(v[call+1].active.vm.fuel + 5 == v[call].active.vm.fuel);
    assert(v[back-1].callers == v[call].callers.push(v[call].active));
    let shallower = RowTrace::ordinary_shallower(v,call+1);
    let offset = back-call-1;
    reveal(RowTrace::ordinary_shallower);
    assert(0 < offset < shallower.len());
    assert(v[back].callers == v[call].callers);
    assert(shallower[offset]);
    assert forall |j: int| 0 <= j < offset implies !(#[trigger] shallower[j]) by {
        ordinary_short_ones_waiting(fs,bytes,v,call,call+1+j,back-1);
    }
    shallower.index_of_first_ensures(true);
    assert(shallower.index_of_first(true) is Some);
    let k = shallower.index_of_first(true).unwrap();
    assert(k == offset) by {
        if k < offset { assert(!shallower[k]); }
        if k > offset { assert(!shallower[offset]); }
    };
    ordinary_proper_scalar_run(fs,bytes,path,back,limit,id,pc+8,pc+9);
    assert(ordinary_proper_scalar_edge(fs,v,back,id,pc+8,pc+8));
    let next = back+1;
    let at = Seq::new((pc+10) as nat, |p: int| {
        if pc <= p <= pc+7 {v[first+p-pc]}
        else if pc+8 <= p <= pc+9 {v[back+p-(pc+8)]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new((pc+10) as nat, |p: int| at[p].active.vm)};
    reveal(SumPart::edge);
    reveal(SumPart::steps);
    assert forall |p: int| pc <= p < pc+7 implies #[trigger] code.edge(fs,id,p) by {
        assert(ordinary_proper_scalar_edge(fs,v,first,id,pc,p));
        assert(at[p] == v[first+p-pc] && at[p+1] == v[first+p-pc+1]);
    }
    (next,back,code,child)
}

/// Copy just the scalar edges selected by the observed code.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_copy_steps(fs: Seq<Function>, id: usize, from: SumPart, to: SumPart,
    lo: int, hi: int)
    requires from.steps(fs,id,lo,hi), 0 <= lo <= hi < to.at.len(), hi <= to.ready.len(),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] to.at[pc]) == from.at[pc],
        forall |pc: int| lo <= pc < hi ==> (#[trigger] to.ready[pc]) == from.ready[pc],
    ensures to.steps(fs,id,lo,hi),
{
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| lo <= pc < hi implies #[trigger] to.edge(fs,id,pc) by {
        assert(from.edge(fs,id,pc));
        assert(to.at[pc] == from.at[pc] && to.at[pc+1] == from.at[pc+1]);
        assert(to.ready[pc] == from.ready[pc]);
    }
}

// The conditional body has four scalar edges. Its End edge is in ordinary_short_flag.
proof fn ordinary_short_ones_flag_heap(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, next: int, id: usize, pc: int)
    requires 0 <= first < next < v.len(),
        string_dispatch(fs,id,v[first],v[first+1]),
        ({
            let take = v[first].active.vm.stack.last().value != 0;
            &&& next == first + if take {6int} else {1int}
            &&& take ==> {
                &&& forall |p: int| pc+1 <= p < pc+5 ==>
                    #[trigger] ordinary_proper_scalar_edge(fs,v,first+1,id,pc+1,p)
                &&& string_dispatch(fs,id,v[first+5],v[next])
            }
        }),
    ensures v[next].heaps == v[first].heaps,
{
    if v[first].active.vm.stack.last().value != 0 {
        assert(ordinary_proper_scalar_edge(fs,v,first+1,id,pc+1,pc+1));
        assert(ordinary_proper_scalar_edge(fs,v,first+1,id,pc+1,pc+2));
        assert(ordinary_proper_scalar_edge(fs,v,first+1,id,pc+1,pc+3));
        assert(ordinary_proper_scalar_edge(fs,v,first+1,id,pc+1,pc+4));
    }
}

/// Materialize the original guard/endpoint certificate on this slot visit.
spec fn ordinary_short_ones_finish_path_steps(fs: Seq<Function>, id: usize, round: TrialDispatch,
    code: SumPart) -> bool {
    &&& code.steps(fs,id,365,372) && ordinary_short_early_flag_steps(fs,id,code,372)
    &&& code.steps(fs,id,378,383) && ordinary_short_early_flag_steps(fs,id,code,383)
    &&& string_local(fs,id,code.at[389],round.exit)
}

/// Project one of the endpoint branch's two final conditional writes.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_finish_flag(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, lo: int, cond: int, hi: int)
    -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        0 <= first <= limit < path.v.len(),
        id < fs.len(), 0 <= lo < cond && hi == cond+6 && hi < fs[id as int].code@.len(),
        fs[id as int].code@[cond].kind == If(hi as usize) && fs[id as int].code@[hi-1].kind == End(None),
        forall |pc: int| lo <= pc < cond || cond < pc < hi-1 ==> {
            let op = (#[trigger] fs[id as int].code@[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == lo,
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
    ensures ({
        let (next, code) = out;
        let v = path.v;
        &&& first < next <= limit && code.at.len() == hi+1
        &&& code.ready == Seq::new((hi+1) as nat, |pc: int| code.at[pc].active.vm)
        &&& code.at[lo] == v[first] && code.at[hi] == v[next]
        &&& code.steps(fs,id,lo,cond) && ordinary_short_early_flag_steps(fs,id,code,cond)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == hi
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,lo,cond);
    let check = first+cond-lo;
    let take = v[check].active.vm.stack.last().value != 0;
    let next = ordinary_short_flag(fs,bytes,path,check,limit,id,cond);
    ordinary_short_ones_flag_heap(fs,v,check,next,id,cond);
    let at = Seq::new((hi+1) as nat, |pc: int| {
        if lo <= pc <= cond {v[first+pc-lo]}
        else if take && cond < pc < hi {v[check+pc-cond]}
        else if pc == hi {v[next]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new((hi+1) as nat, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| lo <= pc < cond || take && cond < pc < hi-1
        implies #[trigger] code.edge(fs,id,pc) by {
        if pc < cond { assert(ordinary_proper_scalar_edge(fs,v,first,id,lo,pc)); }
        else { assert(ordinary_proper_scalar_edge(fs,v,check+1,id,cond+1,pc)); }
    }
    assert(ordinary_short_early_flag_steps(fs,id,code,cond));
    (next,code)
}

/// The endpoint branch's final two conditional writes and actual return.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_finish_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize) -> (code: SumPart)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), visit.on_path(fs,path.v,root,finish,round),
        visit.call+1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 365,
        path.v[first].callers == round.entered.callers,
    ensures
        code.at.len() == 502 && code.ready == Seq::new(502, |pc: int| code.at[pc].active.vm),
        code.at[365] == path.v[first] && code.at[390] == round.exit,
        round.exit.active.id == id && round.exit.active.vm.frame.pc == 390,
        round.exit.callers == path.v[first].callers && round.exit.heaps == path.v[first].heaps,
        ordinary_short_ones_finish_path_steps(fs,id,round,code),
{
    ordinary_short_ones_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    let limit = visit.back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    let (q378, head) = ordinary_short_ones_finish_flag(fs,bytes,path,first,limit,id,365,372,378);
    let (q389, tail) = ordinary_short_ones_finish_flag(fs,bytes,path,q378,limit,id,378,383,389);
    ordinary_proper_scalar_run(fs,bytes,path,q389,limit,id,389,390);
    assert(ordinary_proper_scalar_edge(fs,v,q389,id,389,389));
    let exit = q389+1;
    assert(v[exit].active.kind(fs) == Return && v[exit].callers == a.callers);
    if exit < limit {
        assert(v[exit].callers.len() == round.entered.callers.len());
        assert(false);
    }
    let at = Seq::new(502, |pc: int| {
        if 365 <= pc <= 378 {head.at[pc]}
        else if 379 <= pc <= 389 {tail.at[pc]}
        else if pc == 390 {v[exit]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(502, |pc: int| at[pc].active.vm)};
    assert forall |pc: int| 365 <= pc <= 378 implies (#[trigger] at[pc]) == head.at[pc] by {}
    assert forall |pc: int| 378 <= pc <= 389 implies (#[trigger] at[pc]) == tail.at[pc] by {}
    assert forall |pc: int| 365 <= pc < 378 implies (#[trigger] code.ready[pc]) == head.ready[pc] by {}
    assert forall |pc: int| 378 <= pc < 389 implies (#[trigger] code.ready[pc]) == tail.ready[pc] by {}
    ordinary_short_ones_copy_steps(fs,id,head,code,365,372);
    if head.trial_start_taken(372) { ordinary_short_ones_copy_steps(fs,id,head,code,373,377); }
    ordinary_short_ones_copy_steps(fs,id,tail,code,378,383);
    if tail.trial_start_taken(383) { ordinary_short_ones_copy_steps(fs,id,tail,code,384,388); }
    assert(ordinary_short_ones_finish_path_steps(fs,id,round,code));
    code
}

/// Assemble the visited endpoint blocks and final path into the existing certificate.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_complete(fs: Seq<Function>, round: TrialDispatch, id: usize, neg: usize, used: usize,
    guard: SlotsOnesTrace, wide_code: SumPart, wide: UsedCall, one_code: SumPart, one: UsedCall, tail: SumPart)
    -> (trace: SlotsOnesTrace)
    requires guard.guard_steps(fs,id,neg) && guard.code.trial_start_taken(346),
        guard.code.at.len() == 502 && guard.code.ready == Seq::new(502, |pc: int| guard.code.at[pc].active.vm),
        wide_code.at.len() == 357 && wide_code.ready == Seq::new(357, |pc: int| wide_code.at[pc].active.vm),
        one_code.at.len() == 366 && one_code.ready == Seq::new(366, |pc: int| one_code.at[pc].active.vm),
        tail.at.len() == 502 && tail.ready == Seq::new(502, |pc: int| tail.at[pc].active.vm),
        guard.code.at[347] == wide_code.at[347] && wide_code.at[356] == one_code.at[356]
            && one_code.at[365] == tail.at[365],
        wide_code.steps(fs,id,347,354), wide.caller == wide_code.at[354] && wide.steps(fs,used)
            && wide.next == wide_code.at[355] && string_local(fs,id,wide_code.at[355],wide_code.at[356]),
        one_code.steps(fs,id,356,363), one.caller == one_code.at[363] && one.steps(fs,used)
            && one.next == one_code.at[364] && string_local(fs,id,one_code.at[364],one_code.at[365]),
        ordinary_short_ones_finish_path_steps(fs,id,round,tail),
    ensures
        trace.steps(round,fs,id,neg,used) && trace.remaining(round,fs,id,neg),
        trace.guard_steps(fs,id,neg) && trace.code.trial_start_taken(346),
        trace.code.at[331] == guard.code.at[331] && trace.code.at[390] == tail.at[390],
        trace.wide == wide && trace.one == one,
{
    let at = Seq::new(502, |pc: int| {
        if pc < 347 {guard.code.at[pc]}
        else if pc < 356 {wide_code.at[pc]}
        else if pc < 365 {one_code.at[pc]}
        else {tail.at[pc]}
    });
    let code = SumPart {at, ready: Seq::new(502, |pc: int| at[pc].active.vm)};
    assert forall |pc: int| 347 <= pc <= 356 implies (#[trigger] at[pc]) == wide_code.at[pc] by {}
    assert forall |pc: int| 356 <= pc <= 365 implies (#[trigger] at[pc]) == one_code.at[pc] by {}
    assert forall |pc: int| 331 <= pc <= 347 implies (#[trigger] at[pc]) == guard.code.at[pc] by {}
    assert forall |pc: int| 365 <= pc < 502 implies (#[trigger] at[pc]) == tail.at[pc] by {}
    assert forall |pc: int| 347 <= pc < 354 implies (#[trigger] code.ready[pc]) == wide_code.ready[pc] by {}
    assert forall |pc: int| 356 <= pc < 363 implies (#[trigger] code.ready[pc]) == one_code.ready[pc] by {}
    assert forall |pc: int| 331 <= pc < 346 implies (#[trigger] code.ready[pc]) == guard.code.ready[pc] by {}
    assert forall |pc: int| 365 <= pc < 502 implies (#[trigger] code.ready[pc]) == tail.ready[pc] by {}
    ordinary_short_ones_copy_steps(fs,id,wide_code,code,347,354);
    ordinary_short_ones_copy_steps(fs,id,one_code,code,356,363);
    ordinary_short_ones_copy_steps(fs,id,guard.code,code,331,339);
    ordinary_short_ones_copy_steps(fs,id,guard.code,code,340,344);
    ordinary_short_ones_copy_steps(fs,id,guard.code,code,345,346);
    ordinary_short_ones_copy_steps(fs,id,tail,code,365,372);
    if tail.trial_start_taken(372) { ordinary_short_ones_copy_steps(fs,id,tail,code,373,377); }
    ordinary_short_ones_copy_steps(fs,id,tail,code,378,383);
    if tail.trial_start_taken(383) { ordinary_short_ones_copy_steps(fs,id,tail,code,384,388); }
    let trace = SlotsOnesTrace {code,wide,one,..guard};
    assert(trace.guard_steps(fs,id,neg) && trace.code.trial_start_taken(346));
    assert(trace.endpoint_steps(fs,id,used,347,wide) && trace.endpoint_steps(fs,id,used,356,one));
    assert(trace.finish_steps(round,fs,id));
    reveal(SlotsOnesTrace::past_band);
    reveal(SlotsOnesTrace::steps);
    reveal(SlotsOnesTrace::remaining);
    assert(trace.steps(round,fs,id,neg,used) && trace.remaining(round,fs,id,neg));
    trace
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_limit(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, finish: int)
    requires vm_prefix(fs,bytes,v), visit.on_path(fs,v,root,finish,round),
    ensures ({
        let limit = visit.back-1;
        &&& v[limit].callers == round.entered.callers
        &&& matches!(v.index(limit).active.kind(fs), Return | Finish)
    }),
{
    let limit = visit.back-1;
    let entry = visit.call+1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    let depth = round.entered.callers.len();
    assert(v[limit].callers.len() == depth);
    assert forall |j: int| entry <= j <= limit implies depth <= (#[trigger] v[j]).callers.len() by {}
    RowTrace::ordinary_walk_saved_callers(fs,bytes,v,entry,limit,depth);
    assert(v[limit].callers.take(depth as int) =~= v[limit].callers);
    assert(round.entered.callers.take(depth as int) =~= round.entered.callers);
}

/// A false guard exposes the shifted entry at PC392. A true guard finishes
/// the certificate at the selected slot's first Return, at PC390, and gives
/// the two div_used resume indices in order.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_child_ones_trace(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize) -> (out: (int, SlotsOnesTrace, Option<(int, int)>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), visit.on_path(fs,path.v,root,finish,round),
        visit.call+1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 331,
        path.v[first].active.slots.len() == 19,
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (next, trace, returns) = out;
        let v = path.v;
        let a = v[first];
        &&& first < next < visit.back && trace.guard_steps(fs,id,neg) && trace.code.at[331] == a
        &&& trace.code.trial_start_taken(346) == ones_guard(a.active.slots[13].value,a.active.slots[5].value)
        &&& v[next].active.id == id && v[next].callers == a.callers && v[next].heaps == a.heaps
        &&& if trace.code.trial_start_taken(346) {
            &&& next == visit.back-1 && trace.code.at[390] == round.exit
            &&& v[next].active.vm.frame.pc == 390 && v[next].active.kind(fs) == Return
            &&& v[next].resume(fs,v[visit.back])
            &&& trace.steps(round,fs,id,neg,used) && trace.remaining(round,fs,id,neg)
            &&& returns is Some
            &&& ({
                let (wide_back, one_back) = returns.unwrap();
                &&& first < wide_back < one_back < next
                &&& trace.wide.next == v[wide_back] && trace.one.next == v[one_back]
            })
        } else {
            &&& returns is None
            &&& next == first+24 && trace.code.at[392] == v[next] && v[next].active.vm.frame.pc == 392
        }
    }),
{
    let v = path.v;
    let a = v[first];
    let limit = visit.back-1;
    ordinary_short_ones_limit(fs,bytes,v,round,visit,root,finish);
    let (target, guard) = ordinary_short_ones_guard(fs,bytes,path,first,limit,id,neg,used);
    if !guard.code.trial_start_taken(346) { return (target,guard,None); }

    let (q356, wide_back, wide_code, wide) =
        ordinary_short_ones_endpoint(fs,bytes,path,target,limit,id,neg,used,347);
    let (q365, one_back, one_code, one) =
        ordinary_short_ones_endpoint(fs,bytes,path,q356,limit,id,neg,used,356);
    let tail = ordinary_short_ones_finish_path(fs,bytes,path,round,visit,root,q365,finish,id,neg,used);
    let trace = ordinary_short_ones_complete(fs,round,id,neg,used,guard,wide_code,wide,one_code,one,tail);
    (limit,trace,Some((wide_back,one_back)))
}

/// Discharge the early/late SumPart continuation with the existing consumer.
/// The caller binds prefix.at[331] to the same snapshot passed to the proof.
pub(super) proof fn ordinary_short_ones_join(fs: Seq<Function>, round: TrialDispatch,
    id: usize, neg: usize, used: usize, prefix: SumPart, trace: SlotsOnesTrace)
    requires trace.code.at[331] == prefix.at[331],
        trace.steps(round,fs,id,neg,used), trace.remaining(round,fs,id,neg),
    ensures prefix.short_remaining(round,fs,id,neg,used),
{
    reveal(SumPart::short_remaining);
    if !prefix.trial_start_taken(327) {
        assert(exists |t: SlotsOnesTrace| #[trigger] t.steps(round,fs,id,neg,used)
            && t.code.at[331] == prefix.at[331] && t.remaining(round,fs,id,neg)) by {
            assert(trace.steps(round,fs,id,neg,used));
        }
    }
}

// Insert inside the verus! block in leaf_clock_hard.rs.

#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_code(fs: Seq<Function>, id: usize, neg: usize, used: usize)
    requires slots_ones_code(fs, id, neg, used),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() > 501
        &&& c[401].kind == If(501) && c[414].kind == If(500)
        &&& c[419].kind == If(446) && c[431].kind == If(443) && c[449].kind == If(499)
        &&& c[413].kind == Call(neg) && c[418].kind == Call(neg) && c[435].kind == Call(neg)
        &&& c[436].kind == If(442) && c[441].kind == End(None) && c[442].kind == End(None)
        &&& c[479].kind == If(485) && c[484].kind == End(None)
        &&& c[490].kind == If(496) && c[495].kind == End(None)
        &&& c[443].kind == L(Get(0)) && c[444].kind == Return
        &&& c[496].kind == L(Get(0)) && c[497].kind == Return
        &&& c[499].kind == End(None) && c[500].kind == End(None) && c[501].kind == L(Get(4))
        &&& forall |pc: int| 392 <= pc < 401 || 402 <= pc < 413 || 415 <= pc < 418
            || 420 <= pc < 431 || 432 <= pc < 435 || 437 <= pc < 441 || pc == 443
            || 446 <= pc < 449 || 450 <= pc < 479 || 480 <= pc < 484
            || 485 <= pc < 490 || 491 <= pc < 495 || pc == 496
            ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    reveal(slots_ones_code);
    reveal(slots_top_code);
    reveal(shifted_op);
    reveal(top_op);
    let instructions = seq![
        L(Get(13)), L(Get(5)), Op(11), L(Get(0)), L(Push(20224)), Op(7),
        L(Push(20224)), Op(10), Op(7), If(501),
        L(Get(13)), L(Push(0)), L(Get(13)), Op(1), Op(7), L(Set(7)),
        L(Get(13)), L(Get(13)), L(Get(7)), Op(0), Op(7), Call(0), If(500),
        L(Get(4)), L(Get(7)), Op(11), Call(0), If(446),
        L(Get(2)), L(Get(4)), Op(0), L(Set(15)),
        L(Get(15)), L(Push(0)), L(Get(15)), Op(1), Op(7), L(Set(15)),
        L(Get(15)), If(443), L(Get(13)), L(Get(15)), Op(11), Call(0), If(442),
        L(Get(0)), L(Push(4096)), Op(8), L(Set(0)), End(None), End(None),
        L(Get(0)), Return, End(None),
        L(Get(0)), L(Push(4096)), Op(7), If(499),
        L(Get(13)), L(Get(2)), Op(1), L(Set(6)),
        L(Get(13)), L(Get(2)), Op(9), L(Get(6)), Op(9), L(Get(13)), Op(7), L(Set(11)),
        L(Get(7)), L(Push(1)), Op(5), L(Push(1)), Op(1),
        L(Get(4)), L(Push(1)), Op(5), L(Push(1)), Op(1), Op(9), L(Get(11)), Op(8), L(Set(11)),
        L(Get(11)), L(Get(2)), Op(7), If(485),
        L(Get(0)), L(Push(32768)), Op(8), L(Set(0)), End(None),
        L(Get(11)), L(Get(2)), Op(8), L(Get(2)), Op(9), If(496),
        L(Get(0)), L(Push(8192)), Op(8), L(Set(0)), End(None),
        L(Get(0)), Return, End(None), End(None), End(None),
    ];
    assert(SLOTS_SHIFTED@ == instructions) by (compute);
    let c = fs[id as int].code@;
    assert forall |pc: int| 392 <= pc < 401 || 402 <= pc < 413 || 415 <= pc < 418
        || 420 <= pc < 431 || 432 <= pc < 435 || 437 <= pc < 441 || pc == 443
        || 446 <= pc < 449 || 450 <= pc < 479 || 480 <= pc < 484
        || 485 <= pc < 490 || 491 <= pc < 495 || pc == 496
        implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == instructions[pc - 392]);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_shifted_line(fs: Seq<Function>, v: Seq<RowPoint>, code: SumPart,
    first: int, id: usize, lo: int, hi: int)
    requires 0 <= lo <= hi < code.at.len(), hi <= code.ready.len(),
        0 <= first && first+hi-lo < v.len(),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] code.at[pc]) == v[first + pc - lo],
        forall |pc: int| lo <= pc < hi ==>
            #[trigger] ordinary_proper_scalar_edge(fs, v, first, id, lo, pc),
    ensures code.steps(fs, id, lo, hi),
{
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| lo <= pc < hi implies #[trigger] code.edge(fs, id, pc) by {
        assert(ordinary_proper_scalar_edge(fs, v, first, id, lo, pc));
        assert(code.at[pc] == v[first + pc - lo] && code.at[pc + 1] == v[first + pc + 1 - lo]);
    }
}

// Copy the visited portion while keeping both PC-indexed prefix sequences.
spec fn ordinary_short_shifted_splice(prefix: SumPart, lo: int, at: Seq<RowPoint>) -> SumPart {
    SumPart {
        at,
        ready: Seq::new(502, |pc: int| if pc < lo {
            prefix.ready[pc]
        } else { at[pc].active.vm }),
    }
}

proof fn ordinary_short_shifted_first_exit(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, finish: int, at: int)
    requires vm_prefix(fs, bytes, v), visit.on_path(fs, v, root, finish, round),
        visit.call + 1 <= at < visit.back, v[at].callers == round.entered.callers,
        v[at].active.kind(fs) == Return,
    ensures at == visit.back - 1 && v[at] == round.exit,
{
    RowTrace::ordinary_first_shallow(fs, bytes, v, visit.call + 1);
    if at < visit.back - 1 {
        assert(!matches!(v.index(at).active.kind(fs), Kind::Return | Kind::Finish));
        assert(false);
    }
}

// These are the only fields owned by this projection.
pub(super) open spec fn ordinary_short_shifted_fields(prefix: SlotsOnesTrace, trace: SlotsOnesTrace) -> bool {
    trace == (SlotsOnesTrace {
        code: trace.code, contiguous: trace.contiguous, ordered: trace.ordered,
        reached: trace.reached, ..prefix
    })
}

pub(super) open spec fn ordinary_short_shifted_keeps(prefix: SumPart, code: SumPart, lo: int) -> bool {
    &&& code.at.len() == 502 && code.ready.len() == 502
    &&& forall |pc: int| 0 <= pc < lo ==> (#[trigger] code.at[pc]) == prefix.at[pc]
    &&& forall |pc: int| 0 <= pc < lo ==> (#[trigger] code.ready[pc]) == prefix.ready[pc]
}

spec fn ordinary_short_shifted_tests(trace: SlotsOnesTrace, fs: Seq<Function>, id: usize, neg: usize) -> bool {
    let c = trace.code;
    &&& trace.contiguous_steps(fs, id, neg)
    &&& c.trial_start_taken(414) ==> {
        &&& c.steps(fs, id, 415, 418)
        &&& trace.ordered.caller == c.at[418] && trace.ordered.steps(fs, neg)
        &&& trace.ordered.next == c.at[419] && c.trial_start_if(fs, id, 419, 446)
    }
}

/// Project the contiguous and ordered tests and follow their actual branches.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_402_419(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_ones_code(fs, id, neg, used), neg_code(fs, neg),
        0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 402,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.code.at.len() == 502 && prefix.code.ready.len() == 502,
    ensures ({
        let (next, trace) = out;
        let c = trace.code;
        let v = path.v;
        let dest = if !c.trial_start_taken(414) {500int}
            else if c.trial_start_taken(419) {420int} else {446int};
        &&& first < next <= limit && c.at[402] == v[first] && c.at[dest] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == dest
        &&& v[next].callers == v[first].callers
        &&& ordinary_short_shifted_keeps(prefix.code, c, 402)
        &&& trace == (SlotsOnesTrace {code: c, contiguous: trace.contiguous, ordered: trace.ordered, ..prefix})
        &&& ordinary_short_shifted_tests(trace, fs, id, neg)
    }),
{
    ordinary_short_shifted_code(fs, id, neg, used);
    let v = path.v;
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 402, 413);
    let q413 = first + 11;
    let contiguous = ordinary_short_child_not(fs, bytes, path, q413, limit, neg);
    contiguous.advance(fs, neg);
    let q414 = q413 + 5;
    let take414 = v[q414].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, q414, limit);
    let q415 = q414 + 1;
    let q418 = q415 + 3;
    let q419 = q418 + 5;
    let (next, ordered, take419) = if take414 {
        ordinary_proper_scalar_run(fs, bytes, path, q415, limit, id, 415, 418);
        let ordered = ordinary_short_child_not(fs, bytes, path, q418, limit, neg);
        ordered.advance(fs, neg);
        RowTrace::parse_recover_line_control(fs, bytes, v, q419, limit);
        (q419 + 1, ordered, v[q419].active.vm.stack.last().value != 0)
    } else {
        (q415, prefix.ordered, false)
    };
    let at = Seq::new(502, |pc: int| {
        if 402 <= pc <= 413 { v[first + pc - 402] }
        else if pc == 414 { v[q414] }
        else if take414 && 415 <= pc <= 418 { v[q415 + pc - 415] }
        else if take414 && pc == 419 { v[q419] }
        else if take414 && take419 && pc == 420 || take414 && !take419 && pc == 446
            || !take414 && pc == 500 { v[next] }
        else { prefix.code.at[pc] }
    });
    let code = ordinary_short_shifted_splice(prefix.code, 402, at);
    let trace = SlotsOnesTrace { code, contiguous, ordered, ..prefix };
    ordinary_short_shifted_line(fs, v, code, first, id, 402, 413);
    assert(code.trial_start_if(fs, id, 414, 500));
    if take414 {
        ordinary_short_shifted_line(fs, v, code, q415, id, 415, 418);
        assert(code.trial_start_if(fs, id, 419, 446));
    }
    assert(ordinary_short_shifted_tests(trace, fs, id, neg));
    (next, trace)
}

spec fn ordinary_short_shifted_gap_inner_steps(fs: Seq<Function>, id: usize, neg: usize,
    code: SumPart, reached: NegCall) -> bool {
    &&& code.steps(fs,id,432,435)
    &&& reached.caller == code.at[435] && reached.steps(fs,neg) && reached.next == code.at[436]
    &&& ordinary_short_early_flag_steps(fs,id,code,436)
    &&& string_dispatch(fs,id,code.at[442],code.at[443])
}

#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_gap_code(fs: Seq<Function>, id: usize, neg: usize, used: usize)
    requires slots_ones_code(fs,id,neg,used),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() > 444
        &&& c[431].kind == If(443) && c[435].kind == Call(neg)
        &&& c[436].kind == If(442) && c[441].kind == End(None) && c[442].kind == End(None)
        &&& c[444].kind == Return
        &&& forall |pc: int| 420 <= pc < 431 || 432 <= pc < 435 || 437 <= pc < 441 || pc == 443
            ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    ordinary_short_shifted_code(fs,id,neg,used);
}

#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_gap_inner(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SumPart, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 432,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
    ensures ({
        let (next, code, reached) = out;
        let v = path.v;
        &&& first < next <= limit && code.at.len() == 444
        &&& code.ready == Seq::new(444,|pc: int| code.at[pc].active.vm)
        &&& code.at[432] == v[first] && code.at[443] == v[next]
        &&& ordinary_short_shifted_gap_inner_steps(fs,id,neg,code,reached)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 443 && v[next].callers == v[first].callers
    }),
{
    ordinary_short_shifted_gap_code(fs,id,neg,used);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,432,435);
    let reached = ordinary_short_child_not(fs,bytes,path,first+3,limit,neg);
    reached.advance(fs,neg);
    let q436 = first+8;
    let take = v[q436].active.vm.stack.last().value != 0;
    let q442 = ordinary_short_flag(fs,bytes,path,q436,limit,id,436);
    RowTrace::parse_recover_line_control(fs,bytes,v,q442,limit);
    let next = q442+1;
    let at = Seq::new(444,|pc: int| {
        if 432 <= pc <= 435 {v[first+pc-432]}
        else if pc == 436 || take && 437 <= pc <= 441 {v[q436+pc-436]}
        else if 442 <= pc <= 443 {v[q442+pc-442]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(444,|pc: int| at[pc].active.vm)};
    ordinary_short_shifted_line(fs,v,code,first,id,432,435);
    if take { ordinary_short_shifted_line(fs,v,code,q436+1,id,437,441); }
    assert(ordinary_short_shifted_gap_inner_steps(fs,id,neg,code,reached));
    (next,code,reached)
}

spec fn ordinary_short_shifted_gap_steps(fs: Seq<Function>, round: TrialDispatch, id: usize, neg: usize,
    code: SumPart, reached: NegCall) -> bool {
    &&& code.steps(fs,id,420,431) && code.trial_start_if(fs,id,431,443)
    &&& code.trial_start_taken(431) ==> ordinary_short_shifted_gap_inner_steps(fs,id,neg,code,reached)
    &&& string_local(fs,id,code.at[443],round.exit)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_gap_join(fs: Seq<Function>, round: TrialDispatch, id: usize, neg: usize,
    head: SumPart, inner: SumPart, reached: NegCall, take: bool, prior: RowPoint, final_load: RowPoint)
    -> (code: SumPart)
    requires head.at.len() == 432,
        head.ready == Seq::new(432,|pc: int| head.at[pc].active.vm),
        head.steps(fs,id,420,431),
        string_local(fs,id,final_load,round.exit),
        (head.at[431].active.vm.stack.last().value != 0) == take,
        string_dispatch(fs,id,head.at[431],if take {inner.at[432]} else {final_load}),
        take ==> inner.at.len() == 444 && inner.ready == Seq::new(444,|pc: int| inner.at[pc].active.vm)
            && inner.at[443] == final_load && ordinary_short_shifted_gap_inner_steps(fs,id,neg,inner,reached),
    ensures code.at[420] == head.at[420] && code.at[444] == round.exit,
        code.at.len() == 445 && code.ready == Seq::new(445,|pc: int| code.at[pc].active.vm),
        ordinary_short_shifted_gap_steps(fs,round,id,neg,code,reached),
{
    let at = Seq::new(445,|pc: int| {
        if 420 <= pc <= 431 {head.at[pc]}
        else if take && 432 <= pc <= 442 {inner.at[pc]}
        else if pc == 443 {final_load}
        else if pc == 444 {round.exit}
        else {prior}
    });
    let code = SumPart {at,ready:Seq::new(445,|pc: int| at[pc].active.vm)};
    assert forall |pc: int| 420 <= pc <= 431 implies (#[trigger] at[pc]) == head.at[pc] by {}
    assert forall |pc: int| 420 <= pc < 431 implies (#[trigger] code.ready[pc]) == head.ready[pc] by {}
    ordinary_short_ones_copy_steps(fs,id,head,code,420,431);
    if take {
        assert forall |pc: int| 432 <= pc <= 443 implies (#[trigger] at[pc]) == inner.at[pc] by {}
        assert forall |pc: int| 432 <= pc < 443 implies (#[trigger] code.ready[pc]) == inner.ready[pc] by {}
        ordinary_short_ones_copy_steps(fs,id,inner,code,432,435);
        if inner.trial_start_taken(436) { ordinary_short_ones_copy_steps(fs,id,inner,code,437,441); }
        assert(ordinary_short_shifted_gap_inner_steps(fs,id,neg,code,reached));
    }
    assert(ordinary_short_shifted_gap_steps(fs,round,id,neg,code,reached));
    code
}

#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_gap_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, unused: NegCall) -> (out: (SumPart, NegCall))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_ones_code(fs, id, neg, used), neg_code(fs, neg),
        visit.on_path(fs, path.v, root, finish, round), visit.call + 1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 420,
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (c,reached) = out;
        &&& c.at[420] == path.v[first] && c.at[444] == round.exit
        &&& round.exit.active.id == id && round.exit.active.vm.frame.pc == 444
        &&& round.exit.callers == path.v[first].callers
        &&& c.at.len() == 445 && c.ready == Seq::new(445,|pc: int| c.at[pc].active.vm)
        &&& ordinary_short_shifted_gap_steps(fs,round,id,neg,c,reached)
    }),
{
    ordinary_short_shifted_gap_code(fs, id, neg, used);
    let v = path.v;
    let limit = visit.back - 1;
    assert(matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish));
    RowTrace::ordinary_first_shallow(fs, bytes, v, visit.call + 1);
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 420, 431);
    let q431 = first + 11;
    let take431 = v[q431].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, q431, limit);
    let q432 = q431 + 1;
    let (q443, inner, reached) = if take431 {
        ordinary_short_shifted_gap_inner(fs,bytes,path,q432,limit,id,neg,used)
    } else {
        (q432, SumPart {at:seq![v[first]],ready:seq![v[first].active.vm]}, unused)
    };
    ordinary_proper_scalar_run(fs, bytes, path, q443, limit, id, 443, 444);
    let exit = q443 + 1;
    ordinary_short_shifted_first_exit(fs, bytes, v, round, visit, root, finish, exit);
    let at = Seq::new(432, |pc: int| {
        if 420 <= pc <= 431 { v[first + pc - 420] }
        else { v[first] }
    });
    let head = SumPart {at,ready:Seq::new(432,|pc: int| at[pc].active.vm)};
    ordinary_short_shifted_line(fs, v, head, first, id, 420, 431);
    assert(ordinary_proper_scalar_edge(fs, v, q443, id, 443, 443));
    let code = ordinary_short_shifted_gap_join(fs,round,id,neg,head,inner,reached,take431,v[first],v[q443]);
    (code,reached)
}

/// Follow the gap arm to the recorded child return at PC444.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_gap_444(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace) -> (trace: SlotsOnesTrace)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 420,
        path.v[first].callers == round.entered.callers,
        prefix.code.at.len() == 502 && prefix.code.ready.len() == 502,
    ensures ({
        let c = trace.code;
        &&& c.at[420] == path.v[first] && c.at[444] == round.exit
        &&& round.exit.active.id == id && round.exit.active.vm.frame.pc == 444
        &&& round.exit.callers == path.v[first].callers
        &&& trace.gap_steps(round,fs,id,neg)
        &&& ordinary_short_shifted_keeps(prefix.code,c,420)
        &&& trace == (SlotsOnesTrace {code:c,reached:trace.reached,..prefix})
    }),
{
    let (local,reached) = ordinary_short_shifted_gap_path(fs,bytes,path,round,visit,root,first,finish,id,neg,used,prefix.reached);
    let at = Seq::new(502,|pc: int| if 420 <= pc <= 444 {local.at[pc]} else {prefix.code.at[pc]});
    let code = ordinary_short_shifted_splice(prefix.code,420,at);
    assert forall |pc: int| 420 <= pc <= 444 implies (#[trigger] at[pc]) == local.at[pc] by {}
    assert forall |pc: int| 420 <= pc < 444 implies (#[trigger] code.ready[pc]) == local.ready[pc] by {}
    ordinary_short_ones_copy_steps(fs,id,local,code,420,431);
    if local.trial_start_taken(431) {
        ordinary_short_ones_copy_steps(fs,id,local,code,432,435);
        if local.trial_start_taken(436) { ordinary_short_ones_copy_steps(fs,id,local,code,437,441); }
    }
    let trace = SlotsOnesTrace {code,reached,..prefix};
    assert(trace.gap_steps(round,fs,id,neg));
    trace
}

/// Follow the borrow arm to the recorded child return at PC497.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_borrow_497(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace) -> (trace: SlotsOnesTrace)
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_ones_code(fs, id, neg, used),
        visit.on_path(fs, path.v, root, finish, round), visit.call + 1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 450,
        path.v[first].callers == round.entered.callers,
        prefix.code.at.len() == 502 && prefix.code.ready.len() == 502,
    ensures ({
        let c = trace.code;
        &&& c.at[450] == path.v[first] && c.at[497] == round.exit
        &&& round.exit.active.id == id && round.exit.active.vm.frame.pc == 497
        &&& round.exit.callers == path.v[first].callers
        &&& trace.borrow_steps(round, fs, id)
        &&& ordinary_short_shifted_keeps(prefix.code, c, 450)
        &&& trace == (SlotsOnesTrace {code: c, ..prefix})
    }),
{
    ordinary_short_shifted_code(fs, id, neg, used);
    let v = path.v;
    let limit = visit.back - 1;
    assert(matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish));
    let (q485, head) = ordinary_short_ones_finish_flag(fs,bytes,path,first,limit,id,450,479,485);
    let (q496, tail) = ordinary_short_ones_finish_flag(fs,bytes,path,q485,limit,id,485,490,496);
    ordinary_proper_scalar_run(fs, bytes, path, q496, limit, id, 496, 497);
    let exit = q496 + 1;
    ordinary_short_shifted_first_exit(fs, bytes, v, round, visit, root, finish, exit);
    let at = Seq::new(502, |pc: int| {
        if 450 <= pc <= 485 {head.at[pc]}
        else if 486 <= pc <= 496 {tail.at[pc]}
        else if pc == 497 {v[exit]}
        else { prefix.code.at[pc] }
    });
    let code = ordinary_short_shifted_splice(prefix.code, 450, at);
    let trace = SlotsOnesTrace { code, ..prefix };
    assert forall |pc: int| 450 <= pc <= 485 implies (#[trigger] at[pc]) == head.at[pc] by {}
    assert forall |pc: int| 485 <= pc <= 496 implies (#[trigger] at[pc]) == tail.at[pc] by {}
    assert forall |pc: int| 450 <= pc < 485 implies (#[trigger] code.ready[pc]) == head.ready[pc] by {}
    assert forall |pc: int| 485 <= pc < 496 implies (#[trigger] code.ready[pc]) == tail.ready[pc] by {}
    ordinary_short_ones_copy_flag(fs,id,head,code,450,479,485);
    ordinary_short_ones_copy_flag(fs,id,tail,code,485,490,496);
    assert(trace.flag_steps(fs, id, 479) && trace.flag_steps(fs, id, 490));
    assert(ordinary_proper_scalar_edge(fs, v, q496, id, 496, 496));
    assert(string_local(fs, id, at[496], round.exit));
    assert(trace.borrow_steps(round, fs, id));
    trace
}

/// Follow only the reached End edges. A direct PC401 jump already lands
/// at PC501 and supplies its own point without calling this helper.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_continue_501(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, limit: int, id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, v), slots_ones_code(fs, id, neg, used),
        0 <= first <= limit < v.len(),
        matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        v[first].active.id == id,
        v[first].active.vm.frame.pc == 499 || v[first].active.vm.frame.pc == 500,
        prefix.code.at.len() == 502 && prefix.code.ready.len() == 502,
    ensures ({
        let (next, trace) = out;
        let c = trace.code;
        let skip = v[first].active.vm.frame.pc == 499;
        &&& first < next < limit && v[next].active.id == id && v[next].active.vm.frame.pc == 501
        &&& c.at[501] == v[next] && v[next].callers == v[first].callers
        &&& c.at[if skip {499int} else {500int}] == v[first]
        &&& skip ==> string_dispatch(fs, id, c.at[499], c.at[500])
        &&& string_dispatch(fs, id, c.at[500], c.at[501])
        &&& ordinary_short_shifted_keeps(prefix.code, c, 499)
        &&& trace == (SlotsOnesTrace {code: c, ..prefix})
    }),
{
    ordinary_short_shifted_code(fs, id, neg, used);
    let skip = v[first].active.vm.frame.pc == 499;
    let q500 = if skip {
        RowTrace::parse_recover_line_control(fs, bytes, v, first, limit);
        first + 1
    } else { first };
    RowTrace::parse_recover_line_control(fs, bytes, v, q500, limit);
    let next = q500 + 1;
    assert(v[next].active.kind(fs) == L(Get(4)) && next < limit);
    let at = prefix.code.at.update(500, v[q500]).update(501, v[next]);
    let at = if skip { at.update(499, v[first]) } else { at };
    let code = ordinary_short_shifted_splice(prefix.code, 499, at);
    (next, SlotsOnesTrace { code, ..prefix })
}

/// Project the last shifted test. Its next point is either the borrow
/// entry at PC450 or the first closing End at PC499.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_446_449(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_ones_code(fs, id, neg, used), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 446,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.code.at.len() == 502 && prefix.code.ready.len() == 502,
    ensures ({
        let (next, trace) = out;
        let c = trace.code;
        let dest = if c.trial_start_taken(449) {450int} else {499int};
        &&& first < next <= limit && c.at[446] == path.v[first] && c.at[dest] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == dest
        &&& path.v[next].callers == path.v[first].callers
        &&& ordinary_short_shifted_keeps(prefix.code, c, 446)
        &&& trace == (SlotsOnesTrace {code: c, ..prefix})
        &&& c.steps(fs, id, 446, 449) && c.trial_start_if(fs, id, 449, 499)
    }),
{
    ordinary_short_shifted_code(fs, id, neg, used);
    let v = path.v;
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 446, 449);
    let q449 = first + 3;
    let dest = if v[q449].active.vm.stack.last().value != 0 {450int} else {499int};
    RowTrace::parse_recover_line_control(fs, bytes, v, q449, limit);
    let next = q449 + 1;
    let at = Seq::new(502, |pc: int| {
        if 446 <= pc <= 449 { v[first + pc - 446] }
        else if pc == dest { v[next] }
        else { prefix.code.at[pc] }
    });
    let code = ordinary_short_shifted_splice(prefix.code, 446, at);
    ordinary_short_shifted_line(fs, v, code, first, id, 446, 449);
    (next, SlotsOnesTrace { code, ..prefix })
}

/// Assemble only shifted_steps. Earlier guard/endpoint evidence passes
/// through intact. A continuation supplies the original PC501 snapshot.
// Replace only ordinary_short_ones_shifted with this block in the
// leaf_clock_hard.rs verus! block. The existing shifted helpers stay in place.

#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_head_392_401(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_ones_code(fs, id, neg, used), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 392,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.code.at.len() >= 392 && prefix.code.ready.len() >= 392,
    ensures ({
        let (next, head) = out;
        let c = head.code;
        let v = path.v;
        let take = c.trial_start_taken(401);
        let dest = if take {402int} else {501int};
        &&& next == first + 10 && next <= limit
        &&& c.at[392] == v[first] && c.at[dest] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == dest
        &&& v[next].callers == v[first].callers
        &&& !take ==> next < limit
        &&& c.steps(fs, id, 392, 401) && c.trial_start_if(fs, id, 401, 501)
        &&& ordinary_short_shifted_keeps(prefix.code, c, 392)
        &&& head == (SlotsOnesTrace {code:c,..prefix})
    }),
{
    ordinary_short_shifted_code(fs, id, neg, used);
    let v = path.v;
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 392, 401);
    let q401 = first + 9;
    let take = v[q401].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, q401, limit);
    let next = q401 + 1;
    let dest = if take {402int} else {501int};
    assert(v[next].active.vm.frame.pc == dest);
    let at = Seq::new(502, |pc: int| {
        if pc < 392 { prefix.code.at[pc] }
        else if 392 <= pc <= 401 { v[first + pc - 392] }
        else if pc == dest { v[next] }
        else { v[first] }
    });
    let code = ordinary_short_shifted_splice(prefix.code, 392, at);
    ordinary_short_shifted_line(fs, v, code, first, id, 392, 401);
    assert(code.trial_start_if(fs, id, 401, 501));
    if !take {
        assert(v[next].active.kind(fs) == L(Get(4)) && next < limit);
    }
    (next, SlotsOnesTrace {code,..prefix})
}

/// Complete the PC446 arm and transfer only the scalar edges of its test.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_tail_446(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_ones_code(fs, id, neg, used), visit.on_path(fs, path.v, root, finish, round),
        visit.call+1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 446,
        path.v[first].callers == round.entered.callers,
        ({let limit = visit.back-1; matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)}),
        prefix.code.at.len() == 502 && prefix.code.ready.len() == 502,
    ensures ({
        let (next, trace) = out;
        let c = trace.code;
        let v = path.v;
        &&& first < next < visit.back && c.at[446] == v[first]
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& ordinary_short_shifted_keeps(prefix.code, c, 446)
        &&& trace == (SlotsOnesTrace {code:c,..prefix})
        &&& c.steps(fs, id, 446, 449) && c.trial_start_if(fs, id, 449, 499)
        &&& if c.trial_start_taken(449) {
            &&& trace.borrow_steps(round, fs, id)
            &&& next == visit.back-1 && c.at[497] == round.exit
            &&& v[next].active.vm.frame.pc == 497
        } else {
            &&& string_dispatch(fs, id, c.at[499], c.at[500])
            &&& string_dispatch(fs, id, c.at[500], c.at[501])
            &&& next < visit.back-1 && c.at[501] == v[next] && v[next].active.vm.frame.pc == 501
        }
    }),
{
    let v = path.v;
    let limit = visit.back-1;
    let (arm, test) = ordinary_short_shifted_446_449(fs, bytes, path, first, limit, id, neg, used, prefix);
    let take = test.code.trial_start_taken(449);
    let dest = if take {450int} else {499int};
    let (next, trace) = if take {
        let t = ordinary_short_shifted_borrow_497(
            fs, bytes, path, round, visit, root, arm, finish, id, neg, used, test);
        (limit,t)
    } else {
        ordinary_short_shifted_continue_501(fs, bytes, v, arm, limit, id, neg, used, test)
    };
    let c = trace.code;
    assert(ordinary_short_shifted_keeps(test.code, c, 450));
    assert(c.at[dest] == test.code.at[dest]);
    ordinary_short_ones_copy_steps(fs, id, test.code, c, 446, 449);
    assert(c.trial_start_taken(449) == take && c.trial_start_if(fs, id, 449, 499));
    assert(ordinary_short_shifted_keeps(prefix.code, c, 446));
    (next,trace)
}

/// Transfer the completed tests using only their points and the chosen destination.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_reuse_tests(fs: Seq<Function>, id: usize, neg: usize,
    tests: SlotsOnesTrace, trace: SlotsOnesTrace)
    requires ordinary_short_shifted_tests(tests, fs, id, neg),
        ordinary_short_shifted_keeps(tests.code, trace.code, 420),
        trace.contiguous == tests.contiguous && trace.ordered == tests.ordered,
        ({
            let c = tests.code;
            let dest = if !c.trial_start_taken(414) {500int}
                else if c.trial_start_taken(419) {420int} else {446int};
            trace.code.at[dest] == c.at[dest]
        }),
    ensures ordinary_short_shifted_tests(trace, fs, id, neg),
{
    let from = tests.code;
    let to = trace.code;
    ordinary_short_ones_copy_steps(fs, id, from, to, 402, 413);
    assert(to.trial_start_taken(414) == from.trial_start_taken(414));
    assert(trace.contiguous_steps(fs, id, neg));
    if to.trial_start_taken(414) {
        ordinary_short_ones_copy_steps(fs, id, from, to, 415, 418);
        assert(to.trial_start_taken(419) == from.trial_start_taken(419));
        assert(to.trial_start_if(fs, id, 419, 446));
    }
}

#[verifier::opaque]
spec fn ordinary_short_shifted_tail_steps(fs: Seq<Function>, round: TrialDispatch,
    id: usize, neg: usize, trace: SlotsOnesTrace) -> bool
{
    let c = trace.code;
    &&& ordinary_short_shifted_tests(trace, fs, id, neg)
    &&& c.trial_start_taken(414) ==> {
        if c.trial_start_taken(419) {
            trace.gap_steps(round, fs, id, neg)
        } else {
            &&& c.steps(fs, id, 446, 449) && c.trial_start_if(fs, id, 449, 499)
            &&& if c.trial_start_taken(449) {trace.borrow_steps(round, fs, id)}
                else {string_dispatch(fs, id, c.at[499], c.at[500])}
        }
    }
    &&& trace.scans_more() ==> string_dispatch(fs, id, c.at[500], c.at[501])
}

/// Continue only the actual arm selected at PC414 and, if reached, PC419.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_tail_402(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_ones_code(fs, id, neg, used), neg_code(fs, neg),
        visit.on_path(fs, path.v, root, finish, round), visit.call+1 <= first < visit.back,
        ({
            let v = path.v;
            let limit = visit.back-1;
            &&& v[first].active.id == id && v[first].active.vm.frame.pc == 402
            &&& v[first].callers == round.entered.callers && v[limit].callers == v[first].callers
            &&& matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish)
        }),
        prefix.code.at.len() == 502 && prefix.code.ready.len() == 502,
        prefix.code.trial_start_taken(401),
    ensures ({
        let (next, trace) = out;
        let c = trace.code;
        let v = path.v;
        &&& first < next < visit.back && c.at[402] == v[first]
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& ordinary_short_shifted_keeps(prefix.code, c, 402)
        &&& ordinary_short_shifted_fields(prefix, trace)
        &&& ordinary_short_shifted_tail_steps(fs, round, id, neg, trace)
        &&& if trace.scans_more() {
            next < visit.back-1 && c.at[501] == v[next] && v[next].active.vm.frame.pc == 501
        } else {
            let pc = if c.trial_start_taken(419) {444int} else {497int};
            &&& next == visit.back-1 && v[next] == round.exit && c.at[pc] == round.exit
            &&& v[next].active.vm.frame.pc == pc
        }
    }),
{
    let v = path.v;
    let limit = visit.back-1;
    let (arm, tests) = ordinary_short_shifted_402_419(fs, bytes, path, first, limit, id, neg, used, prefix);
    let take414 = tests.code.trial_start_taken(414);
    let take419 = take414 && tests.code.trial_start_taken(419);
    let dest = if !take414 {500int} else if take419 {420int} else {446int};
    let (next, trace) = if !take414 {
        ordinary_short_shifted_continue_501(fs, bytes, v, arm, limit, id, neg, used, tests)
    } else if take419 {
        let t = ordinary_short_shifted_gap_444(
            fs, bytes, path, round, visit, root, arm, finish, id, neg, used, tests);
        (limit,t)
    } else {
        ordinary_short_shifted_tail_446(
            fs, bytes, path, round, visit, root, arm, finish, id, neg, used, tests)
    };
    let c = trace.code;
    assert(ordinary_short_shifted_keeps(tests.code, c, 420));
    assert(c.at[dest] == tests.code.at[dest]);
    ordinary_short_shifted_reuse_tests(fs, id, neg, tests, trace);
    assert(ordinary_short_shifted_keeps(prefix.code, c, 402));
    assert(ordinary_short_shifted_fields(prefix, trace));
    assert(c.trial_start_taken(401) && c.trial_start_taken(414) == take414);
    assert(take414 ==> c.trial_start_taken(419) == take419);
    if !take414 {
        assert(trace.scans_more());
    } else if take419 {
        assert(!trace.scans_more());
    } else {
        assert(trace.scans_more() == !c.trial_start_taken(449));
    }
    assert(ordinary_short_shifted_tail_steps(fs, round, id, neg, trace)) by {
        reveal(ordinary_short_shifted_tail_steps);
    }
    (next,trace)
}

/// Assemble the original spec from already established edges and branch points.
#[verifier::spinoff_prover]
proof fn ordinary_short_shifted_assemble(fs: Seq<Function>, round: TrialDispatch, id: usize, neg: usize,
    head: SumPart, trace: SlotsOnesTrace)
    requires head.steps(fs, id, 392, 401), head.trial_start_if(fs, id, 401, 501),
        ordinary_short_shifted_keeps(head, trace.code, 402),
        if head.trial_start_taken(401) {
            &&& trace.code.at[402] == head.at[402]
            &&& ordinary_short_shifted_tail_steps(fs, round, id, neg, trace)
        } else {
            trace.code.at[501] == head.at[501]
        },
    ensures trace.shifted_steps(round, fs, id, neg),
{
    ordinary_short_ones_copy_steps(fs, id, head, trace.code, 392, 401);
    assert(trace.code.trial_start_taken(401) == head.trial_start_taken(401));
    assert(trace.code.trial_start_if(fs, id, 401, 501));
    reveal(ordinary_short_shifted_tail_steps);
    reveal(SlotsOnesTrace::shifted_steps);
}

#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_shifted(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        visit.on_path(fs, path.v, root, finish, round), round.entered.active.id == id,
        slots_ones_code(fs, id, neg, used), neg_code(fs, neg),
        visit.call + 1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 392,
        path.v[first].callers == round.entered.callers,
        prefix.code.at.len() >= 392 && prefix.code.ready.len() >= 392,
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let c = trace.code;
        &&& first < next < visit.back && c.at[392] == v[first]
        &&& ordinary_short_shifted_keeps(prefix.code, c, 392)
        &&& ordinary_short_shifted_fields(prefix, trace)
        &&& trace.shifted_steps(round, fs, id, neg)
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& if trace.scans_more() {
            next < visit.back - 1 && c.at[501] == v[next] && v[next].active.vm.frame.pc == 501
        } else {
            let pc = if c.trial_start_taken(419) {444int} else {497int};
            &&& next == visit.back - 1 && v[next] == round.exit && c.at[pc] == round.exit
            &&& v[next].active.vm.frame.pc == pc
        }
    }),
{
    let v = path.v;
    let limit = visit.back-1;
    ordinary_short_ones_limit(fs, bytes, v, round, visit, root, finish);
    let (target, head) = ordinary_short_shifted_head_392_401(fs, bytes, path, first, limit, id, neg, used, prefix);
    if !head.code.trial_start_taken(401) {
        assert(head.scans_more());
        ordinary_short_shifted_assemble(fs, round, id, neg, head.code, head);
        return (target,head);
    }
    let (next, trace) = ordinary_short_shifted_tail_402(
        fs, bytes, path, round, visit, root, target, finish, id, neg, used, head);
    assert(trace.code.at[402] == head.code.at[402]);
    ordinary_short_shifted_assemble(fs, round, id, neg, head.code, trace);
    assert(ordinary_short_shifted_keeps(prefix.code, trace.code, 392));
    assert(ordinary_short_shifted_fields(prefix, trace));
    (next,trace)
}

// Insert inside the verus! block in leaf_clock_hard.rs.

spec fn clock_tail_scalar(op: Kind) -> bool {
    matches!(op, Kind::Local(_) | Kind::Op(0..=11))
}

/// Classify the scalar edges without restating the decoded instructions.
#[verifier::spinoff_prover]
proof fn ordinary_short_clock_tail_code(fs: Seq<Function>, tail: usize, neg: usize)
    requires tail_code(fs,tail,neg),
    ensures ({
        let c = fs[tail as int].code@;
        &&& tail < fs.len() && c.len() == 64 && fs[tail as int].slots == 4
        &&& c[7].kind == Call(neg) && c[46].kind == Call(neg) && c[54].kind == Call(neg)
        &&& c[8].kind == If(14) && c[13].kind == End(None)
        &&& c[15].kind == If(43)
        &&& c[25].kind == If(31) && c[30].kind == End(None)
        &&& c[36].kind == If(42) && c[41].kind == End(None) && c[42].kind == End(None)
        &&& c[56].kind == If(62) && c[61].kind == End(None) && c[63].kind == Finish
        &&& forall |pc: int| 0 <= pc < 7 || 9 <= pc < 13 || pc == 14 || 16 <= pc < 25
            || 26 <= pc < 30 || 31 <= pc < 36 || 37 <= pc < 41 || 43 <= pc < 46
            || 47 <= pc < 54 || pc == 55 || 57 <= pc < 61 || pc == 62
            ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    reveal(tail_code);
    reveal(tail_op);
    assert(CLOCK_TAIL@[8] == If(14) && CLOCK_TAIL@[13] == End(None)) by (compute);
    assert(CLOCK_TAIL@[15] == If(43)) by (compute);
    assert(CLOCK_TAIL@[25] == If(31) && CLOCK_TAIL@[30] == End(None)) by (compute);
    assert(CLOCK_TAIL@[36] == If(42) && CLOCK_TAIL@[41] == End(None)
        && CLOCK_TAIL@[42] == End(None)) by (compute);
    assert(CLOCK_TAIL@[56] == If(62) && CLOCK_TAIL@[61] == End(None)) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[0]) && clock_tail_scalar(CLOCK_TAIL@[1])
        && clock_tail_scalar(CLOCK_TAIL@[2]) && clock_tail_scalar(CLOCK_TAIL@[3])
        && clock_tail_scalar(CLOCK_TAIL@[4]) && clock_tail_scalar(CLOCK_TAIL@[5])
        && clock_tail_scalar(CLOCK_TAIL@[6])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[9]) && clock_tail_scalar(CLOCK_TAIL@[10])
        && clock_tail_scalar(CLOCK_TAIL@[11]) && clock_tail_scalar(CLOCK_TAIL@[12])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[14])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[16]) && clock_tail_scalar(CLOCK_TAIL@[17])
        && clock_tail_scalar(CLOCK_TAIL@[18]) && clock_tail_scalar(CLOCK_TAIL@[19])
        && clock_tail_scalar(CLOCK_TAIL@[20]) && clock_tail_scalar(CLOCK_TAIL@[21])
        && clock_tail_scalar(CLOCK_TAIL@[22]) && clock_tail_scalar(CLOCK_TAIL@[23])
        && clock_tail_scalar(CLOCK_TAIL@[24])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[26]) && clock_tail_scalar(CLOCK_TAIL@[27])
        && clock_tail_scalar(CLOCK_TAIL@[28]) && clock_tail_scalar(CLOCK_TAIL@[29])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[31]) && clock_tail_scalar(CLOCK_TAIL@[32])
        && clock_tail_scalar(CLOCK_TAIL@[33]) && clock_tail_scalar(CLOCK_TAIL@[34])
        && clock_tail_scalar(CLOCK_TAIL@[35])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[37]) && clock_tail_scalar(CLOCK_TAIL@[38])
        && clock_tail_scalar(CLOCK_TAIL@[39]) && clock_tail_scalar(CLOCK_TAIL@[40])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[43]) && clock_tail_scalar(CLOCK_TAIL@[44])
        && clock_tail_scalar(CLOCK_TAIL@[45])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[47]) && clock_tail_scalar(CLOCK_TAIL@[48])
        && clock_tail_scalar(CLOCK_TAIL@[49]) && clock_tail_scalar(CLOCK_TAIL@[50])
        && clock_tail_scalar(CLOCK_TAIL@[51]) && clock_tail_scalar(CLOCK_TAIL@[52])
        && clock_tail_scalar(CLOCK_TAIL@[53])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[55])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[57]) && clock_tail_scalar(CLOCK_TAIL@[58])
        && clock_tail_scalar(CLOCK_TAIL@[59]) && clock_tail_scalar(CLOCK_TAIL@[60])) by (compute);
    assert(clock_tail_scalar(CLOCK_TAIL@[62])) by (compute);
    let c = fs[tail as int].code@;
    assert forall |pc: int| 0 <= pc < 7 || 9 <= pc < 13 || pc == 14 || 16 <= pc < 25
        || 26 <= pc < 30 || 31 <= pc < 36 || 37 <= pc < 41 || 43 <= pc < 46
        || 47 <= pc < 54 || pc == 55 || 57 <= pc < 61 || pc == 62
        implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == CLOCK_TAIL@[pc]);
        assert(clock_tail_scalar(CLOCK_TAIL@[pc]));
    }
}

/// Retain the heap equality across the observed arms of ordinary_short_flag.
proof fn ordinary_short_clock_tail_flag_heap(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, next: int, tail: usize, pc: int)
    requires ({
        let take = v[first].active.vm.stack.last().value != 0;
        &&& next == first + if take {6int} else {1int}
        &&& string_dispatch(fs,tail,v[first],v[first+1])
        &&& take ==> {
            &&& forall |p: int| pc+1 <= p < pc+5 ==>
                #[trigger] ordinary_proper_scalar_edge(fs,v,first+1,tail,pc+1,p)
            &&& string_dispatch(fs,tail,v[first+5],v[next])
        }
    }),
    ensures v[next].heaps == v[first].heaps,
{
    if v[first].active.vm.stack.last().value != 0 {
        assert(ordinary_proper_scalar_edge(fs,v,first+1,tail,pc+1,pc+1));
        assert(ordinary_proper_scalar_edge(fs,v,first+1,tail,pc+1,pc+2));
        assert(ordinary_proper_scalar_edge(fs,v,first+1,tail,pc+1,pc+3));
        assert(ordinary_proper_scalar_edge(fs,v,first+1,tail,pc+1,pc+4));
    }
}

/// Project clock_tail at an observed call, returning the enclosing frame
/// at the first resume. The callers at PCs 533, 980 and mixed 140 can
/// use their own enclosing bound and keep following the same DrivePath.
/// At that bound, v[limit] is at the caller's depth or shallower.
// Insert these helpers and replace ordinary_short_clock_tail_call in
// leaf_clock_hard.rs's verus! block. Keep the existing code and flag_heap proofs.

#[verifier::opaque]
spec fn ordinary_short_clock_tail_head_steps(fs: Seq<Function>, tail: usize, neg: usize,
    code: SumPart, short: NegCall) -> bool
{
    &&& code.at.len() == 16
    &&& code.steps(fs,tail,0,7)
    &&& short.caller == code.at[7] && short.steps(fs,neg) && short.next == code.at[8]
    &&& ordinary_short_early_flag_steps(fs,tail,code,8)
    &&& code.steps(fs,tail,14,15)
}

#[verifier::opaque]
spec fn ordinary_short_clock_tail_middle_steps(fs: Seq<Function>, tail: usize, code: SumPart) -> bool {
    &&& code.at.len() == 44 && code.trial_start_if(fs,tail,15,43)
    &&& code.trial_start_taken(15) ==> {
        &&& code.steps(fs,tail,16,25) && ordinary_short_early_flag_steps(fs,tail,code,25)
        &&& code.steps(fs,tail,31,36) && ordinary_short_early_flag_steps(fs,tail,code,36)
        &&& string_dispatch(fs,tail,code.at[42],code.at[43])
    }
}

#[verifier::opaque]
spec fn ordinary_short_clock_tail_finish_steps(fs: Seq<Function>, tail: usize, neg: usize,
    code: SumPart, high: NegCall, holes: NegCall) -> bool
{
    &&& code.at.len() == 64
    &&& code.steps(fs,tail,43,46)
    &&& high.caller == code.at[46] && high.steps(fs,neg) && high.next == code.at[47]
    &&& code.steps(fs,tail,47,54)
    &&& holes.caller == code.at[54] && holes.steps(fs,neg) && holes.next == code.at[55]
    &&& code.steps(fs,tail,55,56) && ordinary_short_early_flag_steps(fs,tail,code,56)
    &&& code.steps(fs,tail,62,63)
}

/// Project PC0 through the snapshot at PC15, before its conditional edge.
#[verifier::spinoff_prover]
proof fn ordinary_short_clock_tail_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, tail: usize, neg: usize) -> (out: (int, SumPart, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        tail_code(fs,tail,neg), neg_code(fs,neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == tail && path.v[first].active.vm.frame.pc == 0,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
    ensures ({
        let (next,code,short) = out;
        let v = path.v;
        &&& first < next <= limit && code.at[0] == v[first] && code.at[15] == v[next]
        &&& code.ready == Seq::new(16, |pc: int| code.at[pc].active.vm)
        &&& v[next].active.id == tail && v[next].active.vm.frame.pc == 15
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& ordinary_short_clock_tail_head_steps(fs,tail,neg,code,short)
    }),
{
    ordinary_short_clock_tail_code(fs,tail,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,tail,0,7);
    let q7 = first+7;
    assert(v[q7].active.kind(fs) == Call(neg) && q7 < limit);
    let short = ordinary_short_child_not(fs,bytes,path,q7,limit,neg);
    short.advance(fs,neg);
    let q8 = q7+5;
    let take8 = v[q8].active.vm.stack.last().value != 0;
    let q14 = ordinary_short_flag(fs,bytes,path,q8,limit,tail,8);
    ordinary_short_clock_tail_flag_heap(fs,v,q8,q14,tail,8);
    ordinary_proper_scalar_run(fs,bytes,path,q14,limit,tail,14,15);
    let next = q14+1;

    let at = Seq::new(16, |pc: int| {
        if 0 <= pc <= 7 {v[first+pc]}
        else if pc == 8 || take8 && 9 <= pc <= 13 {v[q8+pc-8]}
        else if 14 <= pc <= 15 {v[q14+pc-14]}
        else {v[first]}
    });
    let code = SumPart {at, ready: Seq::new(16, |pc: int| at[pc].active.vm)};
    ordinary_short_shifted_line(fs,v,code,first,tail,0,7);
    ordinary_short_shifted_line(fs,v,code,q14,tail,14,15);
    assert(code.trial_start_taken(8) == take8 && code.trial_start_if(fs,tail,8,14));
    if take8 {
        ordinary_short_shifted_line(fs,v,code,q8+1,tail,9,13);
        assert(string_dispatch(fs,tail,at[13],at[14]));
    }
    reveal(ordinary_short_clock_tail_head_steps);
    assert(ordinary_short_clock_tail_head_steps(fs,tail,neg,code,short));
    (next,code,short)
}

/// Project the PC15 branch and both conditional writes on its taken arm.
#[verifier::spinoff_prover]
proof fn ordinary_short_clock_tail_middle(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, tail: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        tail_code(fs,tail,neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == tail && path.v[first].active.vm.frame.pc == 15,
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
    ensures ({
        let (next,code) = out;
        let v = path.v;
        &&& first < next <= limit && code.at[15] == v[first] && code.at[43] == v[next]
        &&& code.ready == Seq::new(44, |pc: int| code.at[pc].active.vm)
        &&& v[next].active.id == tail && v[next].active.vm.frame.pc == 43
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& ordinary_short_clock_tail_middle_steps(fs,tail,code)
    }),
{
    ordinary_short_clock_tail_code(fs,tail,neg);
    let v = path.v;
    let take = v[first].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,first,limit);
    let arm = first+1;
    assert(string_dispatch(fs,tail,v[first],v[arm]));
    if take {
        assert(v[first].active.vm.stack.len() > 0);
    }
    assert(v[arm].active.vm.frame.pc == if take {16int} else {43int});
    reveal(ordinary_short_clock_tail_middle_steps);

    if !take {
        let at = Seq::new(44, |pc: int| if pc == 43 {v[arm]} else {v[first]});
        let code = SumPart {at, ready: Seq::new(44, |pc: int| at[pc].active.vm)};
        assert(!code.trial_start_taken(15) && code.trial_start_if(fs,tail,15,43));
        assert(ordinary_short_clock_tail_middle_steps(fs,tail,code));
        return (arm,code);
    }

    let (q31,lower) = ordinary_short_ones_finish_flag(fs,bytes,path,arm,limit,tail,16,25,31);
    let (q42,upper) = ordinary_short_ones_finish_flag(fs,bytes,path,q31,limit,tail,31,36,42);
    RowTrace::parse_recover_line_control(fs,bytes,v,q42,limit);
    let next = q42+1;
    assert(v[next].active.vm.frame.pc == 43 && string_dispatch(fs,tail,v[q42],v[next]));

    let at = Seq::new(44, |pc: int| {
        if 16 <= pc <= 31 {lower.at[pc]}
        else if 31 < pc <= 42 {upper.at[pc]}
        else if pc == 43 {v[next]}
        else {v[first]}
    });
    let code = SumPart {at, ready: Seq::new(44, |pc: int| at[pc].active.vm)};
    assert(at[31] == upper.at[31]);
    ordinary_short_ones_copy_steps(fs,tail,lower,code,16,25);
    ordinary_short_ones_copy_steps(fs,tail,upper,code,31,36);
    if code.trial_start_taken(25) {
        ordinary_short_ones_copy_steps(fs,tail,lower,code,26,30);
    }
    if code.trial_start_taken(36) {
        ordinary_short_ones_copy_steps(fs,tail,upper,code,37,41);
    }
    assert(ordinary_short_early_flag_steps(fs,tail,code,25));
    assert(ordinary_short_early_flag_steps(fs,tail,code,36));
    assert(code.trial_start_taken(15) && code.trial_start_if(fs,tail,15,43));
    assert(ordinary_short_clock_tail_middle_steps(fs,tail,code));
    (next,code)
}

/// Project the two remaining not calls and the PC63 Finish snapshot.
#[verifier::spinoff_prover]
proof fn ordinary_short_clock_tail_finish(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, tail: usize, neg: usize) -> (out: (int, SumPart, NegCall, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        tail_code(fs,tail,neg), neg_code(fs,neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == tail && path.v[first].active.vm.frame.pc == 43,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
    ensures ({
        let (next,code,high,holes) = out;
        let v = path.v;
        &&& first < next <= limit && code.at[43] == v[first] && code.at[63] == v[next]
        &&& code.ready == Seq::new(64, |pc: int| code.at[pc].active.vm)
        &&& v[next].active.id == tail && v[next].active.vm.frame.pc == 63
        &&& v[next].active.kind(fs) == Finish
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& ordinary_short_clock_tail_finish_steps(fs,tail,neg,code,high,holes)
    }),
{
    ordinary_short_clock_tail_code(fs,tail,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,tail,43,46);
    let q46 = first+3;
    assert(v[q46].active.kind(fs) == Call(neg) && q46 < limit);
    let high = ordinary_short_child_not(fs,bytes,path,q46,limit,neg);
    high.advance(fs,neg);
    let q47 = q46+5;
    ordinary_proper_scalar_run(fs,bytes,path,q47,limit,tail,47,54);
    let q54 = q47+7;
    assert(v[q54].active.kind(fs) == Call(neg) && q54 < limit);
    let holes = ordinary_short_child_not(fs,bytes,path,q54,limit,neg);
    holes.advance(fs,neg);
    let q55 = q54+5;
    let (q62,flag) = ordinary_short_ones_finish_flag(fs,bytes,path,q55,limit,tail,55,56,62);
    ordinary_proper_scalar_run(fs,bytes,path,q62,limit,tail,62,63);
    let next = q62+1;
    assert(v[next].active.kind(fs) == Finish);

    let at = Seq::new(64, |pc: int| {
        if 43 <= pc <= 46 {v[first+pc-43]}
        else if 47 <= pc <= 54 {v[q47+pc-47]}
        else if 55 <= pc <= 62 {flag.at[pc]}
        else if pc == 63 {v[next]}
        else {v[first]}
    });
    let code = SumPart {at, ready: Seq::new(64, |pc: int| at[pc].active.vm)};
    ordinary_short_shifted_line(fs,v,code,first,tail,43,46);
    ordinary_short_shifted_line(fs,v,code,q47,tail,47,54);
    ordinary_short_shifted_line(fs,v,code,q62,tail,62,63);
    ordinary_short_ones_copy_steps(fs,tail,flag,code,55,56);
    if code.trial_start_taken(56) {
        ordinary_short_ones_copy_steps(fs,tail,flag,code,57,61);
    }
    assert(ordinary_short_early_flag_steps(fs,tail,code,56));
    reveal(ordinary_short_clock_tail_finish_steps);
    assert(ordinary_short_clock_tail_finish_steps(fs,tail,neg,code,high,holes));
    (next,code,high,holes)
}

/// Stitch the three PC-indexed certificates at their shared snapshots.
#[verifier::spinoff_prover]
proof fn ordinary_short_clock_tail_assemble(fs: Seq<Function>, tail: usize, neg: usize,
    head: SumPart, middle: SumPart, finish: SumPart, short: NegCall, high: NegCall, holes: NegCall)
    -> (trace: ClockTailTrace)
    requires ordinary_short_clock_tail_head_steps(fs,tail,neg,head,short),
        ordinary_short_clock_tail_middle_steps(fs,tail,middle),
        ordinary_short_clock_tail_finish_steps(fs,tail,neg,finish,high,holes),
        head.at[15] == middle.at[15], middle.at[43] == finish.at[43],
        head.ready == Seq::new(16, |pc: int| head.at[pc].active.vm),
        middle.ready == Seq::new(44, |pc: int| middle.at[pc].active.vm),
        finish.ready == Seq::new(64, |pc: int| finish.at[pc].active.vm),
    ensures trace.steps(fs,tail,neg),
        trace.code.at.len() == 64 && trace.code.ready.len() == 64,
        trace.code.at[0] == head.at[0] && trace.code.at[63] == finish.at[63],
{
    reveal(ordinary_short_clock_tail_head_steps);
    reveal(ordinary_short_clock_tail_middle_steps);
    reveal(ordinary_short_clock_tail_finish_steps);
    let at = Seq::new(64, |pc: int| {
        if pc <= 15 {head.at[pc]}
        else if pc <= 43 {middle.at[pc]}
        else {finish.at[pc]}
    });
    let code = SumPart {at, ready: Seq::new(64, |pc: int| at[pc].active.vm)};
    assert(at[15] == middle.at[15] && at[43] == finish.at[43]);

    assert forall |pc: int| 0 <= pc < 15 && head.edge(fs,tail,pc)
        || 15 <= pc < 43 && middle.edge(fs,tail,pc)
        || 43 <= pc < 63 && finish.edge(fs,tail,pc) implies #[trigger] code.edge(fs,tail,pc) by {
        reveal(SumPart::edge);
        let part = if pc < 15 {head} else if pc < 43 {middle} else {finish};
        assert(part.edge(fs,tail,pc));
        assert(at[pc] == part.at[pc] && at[pc+1] == part.at[pc+1]);
        assert(code.ready[pc] == part.ready[pc]);
    }
    reveal(SumPart::steps);
    let trace = ClockTailTrace {code,short,high,holes};
    assert(trace.flag_steps(fs,tail,8) && trace.flag_steps(fs,tail,56));
    assert(code.trial_start_taken(15) == middle.trial_start_taken(15));
    assert(code.trial_start_if(fs,tail,15,43));
    if code.trial_start_taken(15) {
        assert(trace.flag_steps(fs,tail,25) && trace.flag_steps(fs,tail,36));
        assert(string_dispatch(fs,tail,at[42],at[43]));
    }
    reveal(ClockTailTrace::steps);
    assert(trace.steps(fs,tail,neg));
    trace
}

/// Project clock_tail at an observed call, returning the enclosing frame
/// at the first resume. The callers at PCs 533, 980 and mixed 140 can
/// use their own enclosing bound and keep following the same DrivePath.
/// At that bound, v[limit] is at the caller's depth or shallower.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_clock_tail_call(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    call: int, limit: int, tail: usize, neg: usize) -> (out: (int, ClockTailTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        tail_code(fs,tail,neg), neg_code(fs,neg),
        0 <= call < limit < path.v.len(),
        ({
            let v = path.v;
            let a = v[call].active;
            &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
            &&& a.kind(fs) == Call(tail) && v[limit].callers.len() <= v[call].callers.len()
        }),
    ensures ({
        let (back, trace) = out;
        let v = path.v;
        let parent = v[back];
        let y = trace.code.at;
        &&& call+1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& y.len() == 64 && trace.code.ready.len() == 64
        &&& y[0] == v[call+1] && v[call].call(fs,y[0])
        &&& y[0].active.id == tail && y[0].active.vm.frame.pc == 0 && y[0].active.slots.len() == 4
        &&& trace.steps(fs,tail,neg)
        &&& y[63] == v[back-1] && y[63].active.id == tail && y[63].active.vm.frame.pc == 63
        &&& y[63].active.kind(fs) == Finish
        &&& y[63].callers == y[0].callers && y[63].heaps == y[0].heaps
        &&& y[63].resume(fs,parent) && parent.heaps == v[call].heaps
        &&& parent.active.id == v[call].active.id
        &&& parent.active.vm.frame.pc == v[call].active.vm.frame.pc+1
        &&& parent.active.slots == v[call].active.slots && parent.callers == v[call].callers
    }),
{
    let v = path.v;
    let caller = v[call].active;
    assert(fs[caller.id as int].code@.len() <= usize::MAX);
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    let last = back-1;
    let entry = call+1;
    assert(v[call].call(fs,v[entry]));
    assert(v[entry].active.id == tail && v[entry].active.vm.frame.pc == 0);
    assert(fs[tail as int].slots == 4) by { reveal(tail_code); }
    assert(v[entry].active.slots.len() == 4);
    assert(matches!(v.index(last).active.kind(fs), Kind::Return | Kind::Finish));
    assert(v[last].callers == v[entry].callers);

    let (q15,head,short) = ordinary_short_clock_tail_head(fs,bytes,path,entry,last,tail,neg);
    let (q43,middle) = ordinary_short_clock_tail_middle(fs,bytes,path,q15,last,tail,neg);
    let (q63,finish,high,holes) = ordinary_short_clock_tail_finish(fs,bytes,path,q43,last,tail,neg);
    assert(v[q63].callers == v[entry].callers && v[q63].heaps == v[entry].heaps);
    assert(q63 == last) by {
        if q63 < last {
            assert(v[q63].callers.len() == v[call].callers.len()+1);
            assert(!matches!(v.index(q63).active.kind(fs), Kind::Return | Kind::Finish));
        }
    }
    let trace = ordinary_short_clock_tail_assemble(fs,tail,neg,head,middle,finish,short,high,holes);
    (back,trace)
}

// Insert inside leaf_clock_hard.rs's verus! block after ordinary_short_clock_tail_call.
// Pass the same SlotsOnesTrace prefix whose shifted continuation reached PC501.

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_top_code(fs: Seq<Function>, id: usize, neg: usize)
    requires slots_top_code(fs,id,neg), neg_code(fs,neg),
    ensures id < fs.len(), fs[id as int].code@.len() > 540,
        tail_code(fs,tail_id(fs,id),neg),
        ({
            let c = fs[id as int].code@;
            &&& c[513].kind == Call(neg) && c[520].kind == Call(neg)
            &&& c[522].kind == If(537) && c[528].kind == If(536)
            &&& c[533].kind == Call(tail_id(fs,id)) && c[534].kind == Return
            &&& c[536].kind == Kind::Else(540) && c[539].kind == End(None)
        }),
        forall |pc: int| 501 <= pc < 513 || 514 <= pc < 520 || pc == 521
            || 523 <= pc < 528 || 529 <= pc < 533 || 537 <= pc < 539 ==> {
            let kind = (#[trigger] fs[id as int].code@[pc]).kind;
            matches!(kind, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(slots_top_code);
    reveal(top_op);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(4)),L(Set(17)),L(Get(2)),L(Get(4)),Op(9),L(Set(14)),
        L(Get(4)),L(Push(1)),Op(10),L(Get(14)),L(Push(2)),Op(11),Call(0),Op(7),
        L(Get(14)),L(Get(14)),L(Push(1)),Op(1),Op(7),Call(0),Op(7),If(537),
        L(Get(14)),L(Set(17)),L(Get(13)),L(Get(17)),Op(11),If(536),
        L(Get(0)),L(Get(1)),L(Get(14)),L(Get(13)),Call(0),Return,End(None),
        Kind::Else(540),L(Push(0)),L(Set(14)),End(None),
    ];
    assert(SLOTS_TOP@ == instructions) by(compute);
    assert forall |pc: int| 501 <= pc < 513 || 514 <= pc < 520 || pc == 521
        || 523 <= pc < 528 || 529 <= pc < 533 || 537 <= pc < 539 implies {
        let kind = (#[trigger] c[pc]).kind;
        matches!(kind, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[pc].kind == instructions[pc-501]);
    }
}

/// Project the top scan of this slot visit and extend the existing certificate.
/// The two predicates at PC522 and PC528 select either the tail call or PC540.
// Replace ordinary_short_ones_top with the projection and splice below.
// Keep the existing ordinary_short_ones_top_code unchanged.

#[verifier::opaque]
spec fn ordinary_short_ones_top_head_steps(fs: Seq<Function>, id: usize, neg: usize,
    c: SumPart, large: NegCall, power: NegCall) -> bool
{
    &&& c.steps(fs,id,501,513)
    &&& large.caller == c.at[513] && large.steps(fs,neg) && large.next == c.at[514]
    &&& c.steps(fs,id,514,520)
    &&& power.caller == c.at[520] && power.steps(fs,neg) && power.next == c.at[521]
    &&& c.steps(fs,id,521,522)
}

/// Capture the three scalar pieces and the two actual not calls before PC522.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_top_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, prefix: SumPart)
    -> (out: (SumPart, NegCall, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_top_code(fs,id,neg), neg_code(fs,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 501,
        path.v[limit].callers == path.v[first].callers,
        prefix.at.len() >= 502 && prefix.ready.len() >= 502 && prefix.at[501] == path.v[first],
    ensures ({
        let (code,large,power) = out;
        let v = path.v;
        let test = first+29;
        &&& test < limit && code.at.len() == 523 && code.ready.len() == 523
        &&& code.at.take(502) == prefix.at.take(502) && code.ready.take(502) == prefix.ready.take(502)
        &&& code.at[501] == v[first] && code.at[522] == v[test]
        &&& v[test].active.id == id && v[test].active.vm.frame.pc == 522
        &&& v[test].callers == v[first].callers && v[test].heaps == v[first].heaps
        &&& large.caller == v[first+12] && large.next == v[first+17]
        &&& power.caller == v[first+23] && power.next == v[first+28]
        &&& ordinary_short_ones_top_head_steps(fs,id,neg,code,large,power)
    }),
{
    ordinary_short_ones_top_code(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,501,513);
    let q513 = first+12;
    assert(v[q513].active.kind(fs) == Call(neg) && q513 < limit);
    let large = ordinary_short_child_not(fs,bytes,path,q513,limit,neg);
    large.advance(fs,neg);
    let q514 = q513+5;

    ordinary_proper_scalar_run(fs,bytes,path,q514,limit,id,514,520);
    let q520 = q514+6;
    assert(v[q520].active.kind(fs) == Call(neg) && q520 < limit);
    let power = ordinary_short_child_not(fs,bytes,path,q520,limit,neg);
    power.advance(fs,neg);
    let q521 = q520+5;

    ordinary_proper_scalar_run(fs,bytes,path,q521,limit,id,521,522);
    let test = q521+1;
    assert(v[test].active.kind(fs) == If(537) && test < limit);

    let suffix = Seq::new(21, |j: int| {
        let pc = 502+j;
        if pc <= 513 {v[first+pc-501]}
        else if pc <= 520 {v[q514+pc-514]}
        else {v[q521+pc-521]}
    });
    let at = prefix.at.take(502) + suffix;
    let ready = prefix.ready.take(502) + Seq::new(21, |j: int| suffix[j].active.vm);
    let code = SumPart {at,ready};
    assert(at.take(502) =~= prefix.at.take(502));
    assert(ready.take(502) =~= prefix.ready.take(502));
    assert(code.at[501] == v[first]);
    ordinary_short_shifted_line(fs,v,code,first,id,501,513);
    ordinary_short_shifted_line(fs,v,code,q514,id,514,520);
    ordinary_short_shifted_line(fs,v,code,q521,id,521,522);
    reveal(ordinary_short_ones_top_head_steps);
    assert(ordinary_short_ones_top_head_steps(fs,id,neg,code,large,power));
    (code,large,power)
}

#[verifier::opaque]
spec fn ordinary_short_ones_top_tail_steps(fs: Seq<Function>, id: usize, neg: usize,
    call: RowPoint, exit: RowPoint, tail: ClockTailTrace) -> bool
{
    let t = tail_id(fs,id);
    let y = tail.code.at;
    &&& call.call(fs,y[0]) && y[0].active.id == t
    &&& tail.steps(fs,t,neg) && y[63].active.id == t
    &&& y[63].callers == y[0].callers && y[63].heaps == y[0].heaps
    &&& y[63].resume(fs,exit)
}

/// Follow the PC533 call, then identify the original slot frame's first Return.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_top_tail_return(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, call: int, finish: int,
    id: usize, neg: usize) -> (out: (int, ClockTailTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_top_code(fs,id,neg), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        visit.call+1 <= call < visit.back-1,
        path.v[call].active.id == id && path.v[call].active.vm.frame.pc == 533,
        path.v[call].callers == round.entered.callers,
        path.v[visit.back-1].callers == round.entered.callers,
    ensures ({
        let (back,tail) = out;
        let v = path.v;
        let y = tail.code.at;
        &&& call+1 < back && back == visit.back-1 && v[back] == round.exit
        &&& v[back].active.id == id && v[back].active.vm.frame.pc == 534
        &&& v[back].active.kind(fs) == Return && v[back].resume(fs,v[visit.back])
        &&& v[back].callers == v[call].callers && v[back].heaps == v[call].heaps
        &&& y[0] == v[call+1] && y[63] == v[back-1]
        &&& y[0].callers == v[call].callers.push(v[call].active)
        &&& v[call].call(fs,y[0]) && y[63].resume(fs,v[back])
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& ordinary_short_ones_top_tail_steps(fs,id,neg,v[call],round.exit,tail)
    }),
{
    ordinary_short_ones_top_code(fs,id,neg);
    let v = path.v;
    let limit = visit.back-1;
    assert(v[call].active.kind(fs) == Call(tail_id(fs,id)));
    let (back,tail) = ordinary_short_clock_tail_call(fs,bytes,path,call,limit,tail_id(fs,id),neg);
    assert(v[back].active.vm.frame.pc == 534 && v[back].active.kind(fs) == Return);
    ordinary_short_shifted_first_exit(fs,bytes,v,round,visit,root,finish,back);
    reveal(ordinary_short_ones_top_tail_steps);
    assert(ordinary_short_ones_top_tail_steps(fs,id,neg,v[call],round.exit,tail));
    (back,tail)
}

#[verifier::opaque]
spec fn ordinary_short_ones_top_arm_steps(fs: Seq<Function>, id: usize, neg: usize,
    round: TrialDispatch, c: SumPart, tail: ClockTailTrace) -> bool
{
    let z = c.at;
    &&& c.trial_start_if(fs,id,522,537)
    &&& if c.trial_start_taken(522) {
        &&& c.steps(fs,id,523,528) && c.trial_start_if(fs,id,528,536)
        &&& if c.trial_start_taken(528) {
            &&& c.steps(fs,id,529,533)
            &&& ordinary_short_ones_top_tail_steps(fs,id,neg,z[533],round.exit,tail)
        } else {string_dispatch(fs,id,z[536],z[540])}
    } else {
        &&& c.steps(fs,id,537,539) && string_dispatch(fs,id,z[539],z[540])
    }
}

/// Follow only the selected PC522 and PC528 arms.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_top_arms(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, test: int, finish: int,
    id: usize, neg: usize, head: SumPart, old_tail: ClockTailTrace)
    -> (out: (int, SumPart, ClockTailTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_top_code(fs,id,neg), slots_band_code(fs,id,neg), neg_code(fs,neg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= test < visit.back-1,
        head.at.len() == 523 && head.ready.len() == 523 && head.at[522] == path.v[test],
        path.v[test].active.id == id && path.v[test].active.vm.frame.pc == 522,
        path.v[test].callers == round.entered.callers,
        path.v[visit.back-1].callers == round.entered.callers,
        ({let limit = visit.back-1; matches!(path.v.index(limit).active.kind(fs), Return | Finish)}),
    ensures ({
        let (next,code,tail) = out;
        let v = path.v;
        let take = code.trial_start_taken(522);
        let call = test+11;
        &&& test < next <= visit.back-1 && code.at.len() == 541 && code.ready.len() == 541
        &&& code.at.take(523) == head.at && code.ready.take(523) == head.ready
        &&& ordinary_short_ones_top_arm_steps(fs,id,neg,round,code,tail)
        &&& v[next].active.id == id && v[next].callers == v[test].callers
        &&& v[next].heaps == v[test].heaps
        &&& if take && code.trial_start_taken(528) {
            let y = tail.code.at;
            &&& next == visit.back-1 && v[next] == round.exit
            &&& code.at[533] == v[call] && code.at[534] == v[next]
            &&& v[next].active.vm.frame.pc == 534 && v[next].active.kind(fs) == Return
            &&& y[0] == v[call+1] && y[63] == v[next-1]
            &&& y[0].callers == v[call].callers.push(v[call].active)
            &&& v[call].call(fs,y[0]) && y[63].resume(fs,v[next])
            &&& v[next].resume(fs,v[visit.back])
            &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(next-call-1)
        } else {
            &&& next == test + if take {8int} else {4int}
            &&& next < visit.back-1 && code.at[540] == v[next]
            &&& v[next].active.vm.frame.pc == 540 && tail == old_tail
        }
    }),
{
    ordinary_short_ones_top_code(fs,id,neg);
    let v = path.v;
    let limit = visit.back-1;
    let take = v[test].active.vm.stack.last().value != 0;
    assert(v[test].active.kind(fs) == If(537));
    RowTrace::parse_recover_line_control(fs,bytes,v,test,limit);
    assert(v[test].active.vm.stack.len() > 0);
    let arm = test+1;
    assert(string_dispatch(fs,id,v[test],v[arm]));
    assert(v[arm].active.vm.frame.pc == if take {523int} else {537int});
    let q528 = arm+5;
    let selected = q528+1;
    let (next,direct,tail) = if take {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,523,528);
        let direct = v[q528].active.vm.stack.last().value != 0;
        assert(v[q528].active.kind(fs) == If(536));
        RowTrace::parse_recover_line_control(fs,bytes,v,q528,limit);
        assert(v[q528].active.vm.stack.len() > 0);
        assert(string_dispatch(fs,id,v[q528],v[selected]));
        if direct {
            assert(v[selected].active.vm.frame.pc == 529);
            ordinary_proper_scalar_run(fs,bytes,path,selected,limit,id,529,533);
            let call = selected+4;
            assert(call == test+11 && v[call].active.kind(fs) == Call(tail_id(fs,id)));
            assert(call < limit && v[call].callers == round.entered.callers);
            let (back,tail) = ordinary_short_ones_top_tail_return(
                fs,bytes,path,round,visit,root,call,finish,id,neg);
            (back,true,tail)
        } else {
            assert(v[selected].active.vm.frame.pc == 536 && v[selected].active.kind(fs) == Kind::Else(540));
            assert(selected < limit);
            RowTrace::launch_vm_step(fs,bytes,v,selected);
            assert(string_dispatch(fs,id,v[selected],v[selected+1]));
            assert(v[selected+1].active.vm.frame.pc == 540);
            (selected+1,false,old_tail)
        }
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,537,539);
        let end = arm+2;
        RowTrace::parse_recover_line_control(fs,bytes,v,end,limit);
        assert(string_dispatch(fs,id,v[end],v[end+1]));
        assert(v[end+1].active.vm.frame.pc == 540);
        (end+1,false,old_tail)
    };
    if !direct {
        assert(fs[id as int].code@[540].kind == L(Get(2))) by {
            reveal(slots_band_code);
            reveal(band_op);
            assert(SLOTS_BAND@[0] == L(Get(2))) by(compute);
        }
        assert(v[next].active.kind(fs) == L(Get(2)) && next < limit);
    }
    assert(v[next].callers == v[test].callers && v[next].heaps == v[test].heaps);

    let suffix = Seq::new(18, |j: int| {
        let pc = 523+j;
        if take && 523 <= pc <= 528 {v[arm+pc-523]}
        else if direct && 529 <= pc <= 533 {v[selected+pc-529]}
        else if direct && pc == 534 {v[next]}
        else if take && !direct && pc == 536 {v[selected]}
        else if !take && 537 <= pc <= 539 {v[arm+pc-537]}
        else if !direct && pc == 540 {v[next]}
        else {head.at[501]}
    });
    let at = head.at + suffix;
    let ready = head.ready + Seq::new(18, |j: int| suffix[j].active.vm);
    let code = SumPart {at,ready};
    assert(at.take(523) =~= head.at && ready.take(523) =~= head.ready);
    assert(at[522] == v[test] && at[if take {523int} else {537int}] == v[arm]);
    assert(code.trial_start_taken(522) == take && code.trial_start_if(fs,id,522,537));
    reveal(ordinary_short_ones_top_arm_steps);
    if take {
        ordinary_short_shifted_line(fs,v,code,arm,id,523,528);
        assert(at[528] == v[q528] && at[if direct {529int} else {536int}] == v[selected]);
        assert(code.trial_start_taken(528) == direct && code.trial_start_if(fs,id,528,536));
        if direct {
            ordinary_short_shifted_line(fs,v,code,selected,id,529,533);
            assert(at[533] == v[test+11]);
            assert(ordinary_short_ones_top_tail_steps(fs,id,neg,at[533],round.exit,tail));
        } else {
            assert(string_dispatch(fs,id,at[536],at[540]));
        }
    } else {
        ordinary_short_shifted_line(fs,v,code,arm,id,537,539);
        assert(string_dispatch(fs,id,at[539],at[540]));
    }
    assert(ordinary_short_ones_top_arm_steps(fs,id,neg,round,code,tail));
    (next,code,tail)
}

/// Splice the proved pieces into the original top_steps contract.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_top_join(fs: Seq<Function>, id: usize, neg: usize, round: TrialDispatch,
    prefix: SlotsOnesTrace, head: SumPart, code: SumPart, large: NegCall, power: NegCall, tail: ClockTailTrace)
    -> (trace: SlotsOnesTrace)
    requires prefix.code.at.len() >= 502 && prefix.code.ready.len() >= 502,
        head.at.len() == 523 && head.ready.len() == 523,
        head.at.take(502) == prefix.code.at.take(502) && head.ready.take(502) == prefix.code.ready.take(502),
        code.at.len() == 541 && code.ready.len() == 541,
        code.at.take(523) == head.at && code.ready.take(523) == head.ready,
        ordinary_short_ones_top_head_steps(fs,id,neg,head,large,power),
        ordinary_short_ones_top_arm_steps(fs,id,neg,round,code,tail),
    ensures ({
        &&& trace == (SlotsOnesTrace {code,large,power,tail,..prefix})
        &&& trace.code.at.take(502) == prefix.code.at.take(502)
        &&& trace.code.ready.take(502) == prefix.code.ready.take(502)
        &&& trace.code.at[501] == prefix.code.at[501] && trace.top_steps(round,fs,id,neg)
        &&& trace.direct() == (code.trial_start_taken(522) && code.trial_start_taken(528))
    }),
{
    reveal(ordinary_short_ones_top_head_steps);
    reveal(ordinary_short_ones_top_arm_steps);
    reveal(ordinary_short_ones_top_tail_steps);
    assert forall |pc: int| 0 <= pc < 523 implies
        (#[trigger] code.at[pc]) == head.at[pc] by {
        assert(code.at.take(523)[pc] == code.at[pc]);
    }
    assert forall |pc: int| 0 <= pc < 523 implies
        (#[trigger] code.ready[pc]) == head.ready[pc] by {
        assert(code.ready.take(523)[pc] == code.ready[pc]);
    }
    ordinary_short_ones_copy_steps(fs,id,head,code,501,513);
    ordinary_short_ones_copy_steps(fs,id,head,code,514,520);
    ordinary_short_ones_copy_steps(fs,id,head,code,521,522);
    assert(code.at.take(502) =~= head.at.take(502));
    assert(code.ready.take(502) =~= head.ready.take(502));
    let trace = SlotsOnesTrace {code,large,power,tail,..prefix};
    reveal(SlotsOnesTrace::direct);
    reveal(SlotsOnesTrace::top_steps);
    assert(trace.top_steps(round,fs,id,neg));
    trace
}

/// Project the top scan of this slot visit and extend the existing certificate.
/// The two predicates at PC522 and PC528 select either the tail call or PC540.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_top(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        visit.call+1 <= first < visit.back,
        prefix.code.at.len() >= 502 && prefix.code.ready.len() >= 502,
        prefix.code.at[501] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 501
            &&& a.callers == round.entered.callers
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let call = first+40;
        &&& first < next <= visit.back-1
        &&& trace.code.at.len() == 541 && trace.code.ready.len() == 541
        &&& trace.code.at.take(502) == prefix.code.at.take(502)
        &&& trace.code.ready.take(502) == prefix.code.ready.take(502)
        &&& trace.code.at[501] == prefix.code.at[501] && trace.code.at[501] == v[first]
        &&& trace == (SlotsOnesTrace {code: trace.code, large: trace.large,
            power: trace.power, tail: trace.tail, ..prefix})
        &&& trace.top_steps(round,fs,id,neg)
        &&& trace.large.caller == v[first+12] && trace.large.next == v[first+17]
        &&& trace.power.caller == v[first+23] && trace.power.next == v[first+28]
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& v[next].heaps == v[first].heaps
        &&& trace.direct() == (trace.code.trial_start_taken(522) && trace.code.trial_start_taken(528))
        &&& if trace.direct() {
            let y = trace.tail.code.at;
            &&& next == visit.back-1 && v[next] == round.exit
            &&& trace.code.at[533] == v[call] && trace.code.at[534] == v[next]
            &&& v[next].active.vm.frame.pc == 534 && v[next].active.kind(fs) == Return
            &&& y[0] == v[call+1] && y[63] == v[next-1]
            &&& y[0].callers == v[call].callers.push(v[call].active)
            &&& v[call].call(fs,y[0]) && y[63].resume(fs,v[next])
            &&& v[next].resume(fs,v[visit.back])
            &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(next-call-1)
        } else {
            &&& next == first + if trace.code.trial_start_taken(522) {37int} else {33int}
            &&& next < visit.back-1 && trace.code.at[540] == v[next]
            &&& v[next].active.vm.frame.pc == 540
            &&& trace.tail == prefix.tail
        }
    }),
{
    assert(slots_top_code(fs,id,neg) && slots_band_code(fs,id,neg)) by {
        reveal(slots_ones_code);
    }
    let v = path.v;
    let limit = visit.back-1;
    ordinary_short_ones_limit(fs,bytes,v,round,visit,root,finish);
    let (head,large,power) = ordinary_short_ones_top_head(fs,bytes,path,first,limit,id,neg,prefix.code);
    let (next,code,tail) = ordinary_short_ones_top_arms(
        fs,bytes,path,round,visit,root,first+29,finish,id,neg,head,prefix.tail);
    let trace = ordinary_short_ones_top_join(fs,id,neg,round,prefix,head,code,large,power,tail);
    (next,trace)
}

// Insert inside the verus! block in leaf_clock_hard.rs.

#[verifier::spinoff_prover]
proof fn ordinary_short_band_code(fs: Seq<Function>, id: usize, neg: usize)
    requires slots_band_code(fs, id, neg), slots_probe_code(fs, id, neg),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() > 644
        &&& c[545].kind == Call(neg) && c[592].kind == Call(neg)
        &&& c[629].kind == Call(neg) && c[636].kind == Call(neg)
        &&& c[546].kind == If(644) && c[550].kind == If(603)
        &&& c[608].kind == If(612) && c[617].kind == If(643)
        &&& c[630].kind == If(642) && c[637].kind == If(641)
        &&& c[560].kind == If(566) && c[565].kind == End(None)
        &&& c[571].kind == If(577) && c[576].kind == End(None)
        &&& c[580].kind == If(586) && c[585].kind == End(None)
        &&& c[594].kind == If(600) && c[599].kind == End(None)
        &&& c[600].kind == L(Get(0)) && c[601].kind == Return
        &&& c[609].kind == L(Get(0)) && c[610].kind == Return
        &&& c[638].kind == L(Get(0)) && c[639].kind == Return
        &&& c[641].kind == End(None) && c[642].kind == End(None) && c[643].kind == End(None)
        &&& c[644].kind == L(Get(0))
        &&& forall |pc: int| 540 <= pc < 545 || 547 <= pc < 550 || 551 <= pc < 560
            || 561 <= pc < 565 || 566 <= pc < 571 || 572 <= pc < 576
            || 577 <= pc < 580 || 581 <= pc < 585 || 586 <= pc < 592
            || pc == 593 || 595 <= pc < 599 || pc == 600
            || 603 <= pc < 608 || pc == 609 || 612 <= pc < 617
            || 618 <= pc < 629 || 631 <= pc < 636 || pc == 638 ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    reveal(slots_band_code);
    reveal(slots_probe_code);
    reveal(band_op);
    reveal(probe_op);
    let instructions = seq![
        L(Get(2)),L(Get(2)),L(Get(4)),Op(0),Op(7),Call(0),If(644),
        L(Get(13)),L(Get(2)),Op(11),If(603),
        L(Get(0)),L(Push(3072)),Op(8),L(Set(0)),L(Get(13)),L(Get(4)),Op(3),L(Set(6)),
        L(Get(6)),If(566),L(Get(0)),L(Push(16384)),Op(8),L(Set(0)),End(None),
        L(Get(6)),L(Get(6)),L(Push(1)),Op(0),Op(7),If(577),
        L(Get(0)),L(Push(32768)),Op(8),L(Set(0)),End(None),
        L(Get(2)),L(Get(4)),Op(0),If(586),L(Get(0)),L(Push(512)),Op(8),L(Set(0)),End(None),
        L(Get(4)),L(Push(2)),Op(10),L(Get(1)),L(Push(u64::MAX)),Op(10),Call(0),Op(7),If(600),
        L(Get(0)),L(Push(256)),Op(8),L(Set(0)),End(None),L(Get(0)),Return,End(None),
        L(Get(0)),L(Push(61184)),Op(7),L(Push(61184)),Op(10),If(612),L(Get(0)),Return,End(None),
        L(Get(0)),L(Push(20224)),Op(7),L(Push(20224)),Op(10),If(643),
        L(Get(13)),L(Set(6)),L(Get(6)),L(Push(0)),L(Get(6)),Op(1),Op(7),L(Set(7)),
        L(Get(4)),L(Get(7)),Op(11),Call(0),If(642),
        L(Get(6)),L(Get(6)),L(Get(7)),Op(0),Op(7),Call(0),If(641),
        L(Get(0)),Return,End(None),End(None),End(None),End(None),
    ];
    assert(SLOTS_BAND@ == instructions) by (compute);
    assert(SLOTS_PROBE@[0] == L(Get(0))) by (compute);
    let c = fs[id as int].code@;
    assert forall |pc: int| 540 <= pc < 545 || 547 <= pc < 550 || 551 <= pc < 560
        || 561 <= pc < 565 || 566 <= pc < 571 || 572 <= pc < 576
        || 577 <= pc < 580 || 581 <= pc < 585 || 586 <= pc < 592
        || pc == 593 || 595 <= pc < 599 || pc == 600
        || 603 <= pc < 608 || pc == 609 || 612 <= pc < 617
        || 618 <= pc < 629 || 631 <= pc < 636 || pc == 638 implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by { assert(c[pc].kind == instructions[pc - 540]); }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_band_line(fs: Seq<Function>, v: Seq<RowPoint>, code: SumPart,
    first: int, id: usize, lo: int, hi: int)
    requires 0 <= lo <= hi < code.at.len(), hi <= code.ready.len(),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] code.at[pc]) == v[first + pc - lo],
        forall |pc: int| lo <= pc < hi ==>
            #[trigger] ordinary_proper_scalar_edge(fs, v, first, id, lo, pc),
    ensures code.steps(fs, id, lo, hi),
{
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| lo <= pc < hi implies #[trigger] code.edge(fs, id, pc) by {
        assert(ordinary_proper_scalar_edge(fs, v, first, id, lo, pc));
        assert(code.at[pc] == v[first + pc - lo] && code.at[pc + 1] == v[first + pc + 1 - lo]);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_copy_flag(fs: Seq<Function>, id: usize, from: SumPart, to: SumPart,
    lo: int, cond: int, hi: int)
    requires 0 <= lo < cond && hi == cond+6 && hi < from.at.len() && hi < to.at.len(),
        hi <= from.ready.len() && hi <= to.ready.len(),
        from.steps(fs,id,lo,cond), ordinary_short_early_flag_steps(fs,id,from,cond),
        forall |pc: int| lo <= pc <= hi ==> (#[trigger] to.at[pc]) == from.at[pc],
        forall |pc: int| lo <= pc < hi ==> (#[trigger] to.ready[pc]) == from.ready[pc],
    ensures to.steps(fs,id,lo,cond), ordinary_short_early_flag_steps(fs,id,to,cond),
{
    ordinary_short_ones_copy_steps(fs,id,from,to,lo,cond);
    if from.trial_start_taken(cond) {
        ordinary_short_ones_copy_steps(fs,id,from,to,cond+1,hi-1);
    }
    assert(ordinary_short_early_flag_steps(fs,id,to,cond));
}

/// Recover the complete PC551 arm, ending at its Return instruction.
#[verifier::spinoff_prover]
proof fn ordinary_short_band_small(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, round: TrialDispatch, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_band_code(fs, id, neg), slots_probe_code(fs, id, neg), neg_code(fs, neg),
        0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 551,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.code.at.len() == 645 && prefix.code.ready.len() == 645,
    ensures ({
        let (next, trace) = out;
        let code = trace.code;
        let v = path.v;
        &&& first < next <= limit && code.at.len() == 645 && code.ready.len() == 645
        &&& code.at[551] == v[first] && code.at[601] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 601
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& forall |pc: int| 0 <= pc < 551 ==> (#[trigger] code.at[pc]) == prefix.code.at[pc]
        &&& forall |pc: int| 0 <= pc < 551 ==> (#[trigger] code.ready[pc]) == prefix.code.ready[pc]
        &&& trace == (SlotsOnesTrace { code, not_max: trace.not_max, ..prefix })
        &&& trace.small_band_steps(TrialDispatch { exit: v[next], ..round }, fs, id, neg)
    }),
{
    ordinary_short_band_code(fs, id, neg);
    let v = path.v;
    let (q566,a) = ordinary_short_ones_finish_flag(fs,bytes,path,first,limit,id,551,560,566);
    let (q577,b) = ordinary_short_ones_finish_flag(fs,bytes,path,q566,limit,id,566,571,577);
    let (q586,c) = ordinary_short_ones_finish_flag(fs,bytes,path,q577,limit,id,577,580,586);
    ordinary_proper_scalar_run(fs, bytes, path, q586, limit, id, 586, 592);
    let q592 = q586 + 6;
    let not_max = ordinary_short_child_not(fs, bytes, path, q592, limit, neg);
    not_max.advance(fs, neg);
    let q593 = q592 + 5;
    let (q600,d) = ordinary_short_ones_finish_flag(fs,bytes,path,q593,limit,id,593,594,600);
    ordinary_proper_scalar_run(fs, bytes, path, q600, limit, id, 600, 601);
    let next = q600 + 1;
    let at = Seq::new(645, |pc: int| {
        if 551 <= pc <= 566 {a.at[pc]}
        else if 567 <= pc <= 577 {b.at[pc]}
        else if 578 <= pc <= 586 {c.at[pc]}
        else if 586 <= pc <= 592 { v[q586 + pc - 586] }
        else if 593 <= pc <= 600 {d.at[pc]}
        else if pc == 601 {v[next]}
        else { prefix.code.at[pc] }
    });
    let code = SumPart { at, ready: Seq::new(645, |pc: int| {
        if pc < 551 { prefix.code.ready[pc] } else { at[pc].active.vm }
    }) };
    ordinary_short_band_line(fs, v, code, q586, id, 586, 592);
    assert forall |pc: int| 551 <= pc <= 566 implies (#[trigger] at[pc]) == a.at[pc] by {}
    assert forall |pc: int| 566 <= pc <= 577 implies (#[trigger] at[pc]) == b.at[pc] by {}
    assert forall |pc: int| 577 <= pc <= 586 implies (#[trigger] at[pc]) == c.at[pc] by {}
    assert forall |pc: int| 593 <= pc <= 600 implies (#[trigger] at[pc]) == d.at[pc] by {}
    assert forall |pc: int| 551 <= pc < 566 implies (#[trigger] code.ready[pc]) == a.ready[pc] by {}
    assert forall |pc: int| 566 <= pc < 577 implies (#[trigger] code.ready[pc]) == b.ready[pc] by {}
    assert forall |pc: int| 577 <= pc < 586 implies (#[trigger] code.ready[pc]) == c.ready[pc] by {}
    assert forall |pc: int| 593 <= pc < 600 implies (#[trigger] code.ready[pc]) == d.ready[pc] by {}
    ordinary_short_ones_copy_flag(fs,id,a,code,551,560,566);
    ordinary_short_ones_copy_flag(fs,id,b,code,566,571,577);
    ordinary_short_ones_copy_flag(fs,id,c,code,577,580,586);
    ordinary_short_ones_copy_flag(fs,id,d,code,593,594,600);
    assert(ordinary_proper_scalar_edge(fs, v, q600, id, 600, 600));
    let trace = SlotsOnesTrace { code, not_max, ..prefix };
    assert(trace.flag_steps(fs, id, 560) && trace.flag_steps(fs, id, 571)
        && trace.flag_steps(fs, id, 580) && trace.flag_steps(fs, id, 594));
    assert(trace.small_band_steps(TrialDispatch { exit: v[next], ..round }, fs, id, neg));
    (next, trace)
}

/// Follow the wide arm to its Return, or through the End edges to PC644.
#[verifier::spinoff_prover]
proof fn ordinary_short_band_wide(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, round: TrialDispatch, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_band_code(fs, id, neg), slots_probe_code(fs, id, neg), neg_code(fs, neg),
        0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 603,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.code.at.len() == 645 && prefix.code.ready.len() == 645,
        prefix.code.trial_start_taken(546) && !prefix.code.trial_start_taken(550),
    ensures ({
        let (next, trace) = out;
        let code = trace.code;
        let v = path.v;
        &&& first < next <= limit && code.at.len() == 645 && code.ready.len() == 645
        &&& code.at[603] == v[first] && v[next].active.id == id
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& forall |pc: int| 0 <= pc < 603 ==> (#[trigger] code.at[pc]) == prefix.code.at[pc]
        &&& forall |pc: int| 0 <= pc < 603 ==> (#[trigger] code.ready[pc]) == prefix.code.ready[pc]
        &&& trace == (SlotsOnesTrace { code, within: trace.within, solid: trace.solid, ..prefix })
        &&& trace.wide_band_steps(TrialDispatch { exit: v[next], ..round }, fs, id, neg)
        &&& if trace.band_more() {
            code.at[644] == v[next] && v[next].active.vm.frame.pc == 644
        } else {
            let pc = if code.trial_start_taken(608) {610int} else {639int};
            code.at[pc] == v[next] && v[next].active.vm.frame.pc == pc
        }
    }),
{
    ordinary_short_band_code(fs, id, neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 603, 608);
    let q608 = first + 5;
    let take608 = v[q608].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, q608, limit);
    let target608 = q608 + 1;
    let q617 = target608 + 5;
    let q618 = q617 + 1;
    let q629 = q618 + 11;
    let q630 = q629 + 5;
    let q631 = q630 + 1;
    let q636 = q631 + 5;
    let q637 = q636 + 5;
    let q638 = q637 + 1;
    let mut take617 = false;
    let mut take630 = false;
    let mut take637 = false;
    let mut within = prefix.within;
    let mut solid = prefix.solid;
    let mut q642 = first;
    let mut q643 = first;

    let next = if take608 {
        ordinary_proper_scalar_run(fs, bytes, path, target608, limit, id, 609, 610);
        target608 + 1
    } else {
        ordinary_proper_scalar_run(fs, bytes, path, target608, limit, id, 612, 617);
        take617 = v[q617].active.vm.stack.last().value != 0;
        RowTrace::parse_recover_line_control(fs, bytes, v, q617, limit);
        if take617 {
            ordinary_proper_scalar_run(fs, bytes, path, q618, limit, id, 618, 629);
            within = ordinary_short_child_not(fs, bytes, path, q629, limit, neg);
            within.advance(fs, neg);
            take630 = v[q630].active.vm.stack.last().value != 0;
            RowTrace::parse_recover_line_control(fs, bytes, v, q630, limit);
            if take630 {
                ordinary_proper_scalar_run(fs, bytes, path, q631, limit, id, 631, 636);
                solid = ordinary_short_child_not(fs, bytes, path, q636, limit, neg);
                solid.advance(fs, neg);
                take637 = v[q637].active.vm.stack.last().value != 0;
                RowTrace::parse_recover_line_control(fs, bytes, v, q637, limit);
            }
        }
        if take617 && take630 && take637 {
            ordinary_proper_scalar_run(fs, bytes, path, q638, limit, id, 638, 639);
            q638 + 1
        } else {
            q643 = if take617 {
                q642 = if take630 {
                    assert(v[q638].active.vm.frame.pc == 641);
                    RowTrace::parse_recover_line_control(fs, bytes, v, q638, limit);
                    q638 + 1
                } else { q631 };
                assert(v[q642].active.vm.frame.pc == 642);
                RowTrace::parse_recover_line_control(fs, bytes, v, q642, limit);
                q642 + 1
            } else { q618 };
            assert(v[q643].active.vm.frame.pc == 643);
            RowTrace::parse_recover_line_control(fs, bytes, v, q643, limit);
            q643 + 1
        }
    };
    let more = !take608 && (!take617 || !take630 || !take637);
    let at = Seq::new(645, |pc: int| {
        if 603 <= pc <= 608 { v[first + pc - 603] }
        else if take608 && 609 <= pc <= 610 { v[target608 + pc - 609] }
        else if !take608 && 612 <= pc <= 617 { v[target608 + pc - 612] }
        else if !take608 && take617 && 618 <= pc <= 629 { v[q618 + pc - 618] }
        else if !take608 && take617 && pc == 630 { v[q630] }
        else if !take608 && take617 && take630 && 631 <= pc <= 636 { v[q631 + pc - 631] }
        else if !take608 && take617 && take630 && pc == 637 { v[q637] }
        else if !more && !take608 && 638 <= pc <= 639 { v[q638 + pc - 638] }
        else if more && take617 && take630 && pc == 641 { v[q638] }
        else if more && take617 && pc == 642 { v[q642] }
        else if more && pc == 643 { v[q643] }
        else if more && pc == 644 { v[next] }
        else { prefix.code.at[pc] }
    });
    let code = SumPart { at, ready: Seq::new(645, |pc: int| {
        if pc < 603 { prefix.code.ready[pc] } else { at[pc].active.vm }
    }) };
    let trace = SlotsOnesTrace { code, within, solid, ..prefix };
    ordinary_short_band_line(fs, v, code, first, id, 603, 608);
    assert(code.trial_start_taken(608) == take608 && code.trial_start_if(fs, id, 608, 612));
    if take608 {
        assert(ordinary_proper_scalar_edge(fs, v, target608, id, 609, 609));
        assert(string_local(fs, id, at[609], v[next]));
    } else {
        ordinary_short_band_line(fs, v, code, target608, id, 612, 617);
        assert(code.trial_start_taken(617) == take617 && code.trial_start_if(fs, id, 617, 643));
        if take617 {
            ordinary_short_band_line(fs, v, code, q618, id, 618, 629);
            assert(code.trial_start_taken(630) == take630 && code.trial_start_if(fs, id, 630, 642));
            if take630 {
                ordinary_short_band_line(fs, v, code, q631, id, 631, 636);
                assert(code.trial_start_taken(637) == take637 && code.trial_start_if(fs, id, 637, 641));
                if take637 {
                    assert(ordinary_proper_scalar_edge(fs, v, q638, id, 638, 638));
                    assert(string_local(fs, id, at[638], v[next]));
                } else {
                    assert(string_dispatch(fs, id, at[641], at[642]));
                }
            }
            if more { assert(string_dispatch(fs, id, at[642], at[643])); }
        }
        if more { assert(string_dispatch(fs, id, at[643], at[644])); }
    }
    assert(trace.band_more() == more);
    assert(trace.wide_band_steps(TrialDispatch { exit: v[next], ..round }, fs, id, neg)) by {
        reveal(SlotsOnesTrace::wide_band_steps);
    }
    (next, trace)
}

/// Extend the same certificate from the actual PC540 snapshot. PC644
/// remains the entry to the probe. The direct arms stop at the first return.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_band(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, prefix: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        slots_band_code(fs, id, neg), slots_probe_code(fs, id, neg), neg_code(fs, neg),
        visit.on_path(fs, path.v, root, finish, round), round.entered.active.id == id,
        visit.call + 1 <= first < visit.back,
        prefix.code.at.len() > 540 && prefix.code.ready.len() >= 540,
        prefix.code.at[540] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 540 && a.callers == round.entered.callers
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let code = trace.code;
        &&& first < next < visit.back && code.at.len() == 645 && code.ready.len() == 645
        &&& code.at[540] == v[first] && trace.band_steps(round, fs, id, neg)
        &&& trace == (SlotsOnesTrace { code, band_test: trace.band_test, not_max: trace.not_max,
            within: trace.within, solid: trace.solid, ..prefix })
        &&& forall |pc: int| 0 <= pc < 540 ==> (#[trigger] code.at[pc]) == prefix.code.at[pc]
        &&& forall |pc: int| 0 <= pc < 540 ==> (#[trigger] code.ready[pc]) == prefix.code.ready[pc]
        &&& v[next].active.id == id && v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& crate::control::frame_prefix(v[first].active.vm.stack, v[next].active.vm.stack,
            v[first].active.vm.frame.base as nat)
        &&& if trace.band_more() {
            next < visit.back - 1 && code.at[644] == v[next] && v[next].active.vm.frame.pc == 644
        } else {
            let pc = if code.trial_start_taken(550) {601int}
                else if code.trial_start_taken(608) {610int} else {639int};
            &&& next == visit.back - 1 && code.at[pc] == round.exit && v[next] == round.exit
            &&& v[next].active.vm.frame.pc == pc
            &&& v[next].active.vm.stack
                == round.entered.active.vm.stack.push(v[next].active.vm.stack.last())
        }
    }),
{
    ordinary_short_band_code(fs, id, neg);
    let v = path.v;
    let a = v[first];
    let entry = visit.call + 1;
    let limit = visit.back - 1;
    assert(matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish));
    RowTrace::ordinary_first_shallow(fs, bytes, v, entry);
    ordinary_proper_scalar_run(fs, bytes, path, first, limit, id, 540, 545);
    let q545 = first + 5;
    let band_test = ordinary_short_child_not(fs, bytes, path, q545, limit, neg);
    band_test.advance(fs, neg);
    let q546 = q545 + 5;
    let take546 = v[q546].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs, bytes, v, q546, limit);
    let target546 = q546 + 1;
    let q550 = target546 + 3;
    let target550 = q550 + 1;
    let take550 = if take546 {
        ordinary_proper_scalar_run(fs, bytes, path, target546, limit, id, 547, 550);
        RowTrace::parse_recover_line_control(fs, bytes, v, q550, limit);
        v[q550].active.vm.stack.last().value != 0
    } else { false };
    let at = Seq::new(645, |pc: int| {
        if pc < 540 { prefix.code.at[pc] }
        else if 540 <= pc <= 545 { v[first + pc - 540] }
        else if pc == 546 { v[q546] }
        else if take546 && 547 <= pc <= 550 { v[target546 + pc - 547] }
        else if take546 && take550 && pc == 551 || take546 && !take550 && pc == 603 { v[target550] }
        else if !take546 && pc == 644 { v[target546] }
        else { a }
    });
    let head = SumPart { at, ready: Seq::new(645, |pc: int| {
        if pc < 540 { prefix.code.ready[pc] } else { at[pc].active.vm }
    }) };
    let prepared = SlotsOnesTrace { code: head, band_test, ..prefix };
    ordinary_short_band_line(fs, v, head, first, id, 540, 545);
    assert(head.trial_start_taken(546) == take546 && head.trial_start_if(fs, id, 546, 644));
    if take546 {
        ordinary_short_band_line(fs, v, head, target546, id, 547, 550);
        assert(head.trial_start_taken(550) == take550 && head.trial_start_if(fs, id, 550, 603));
    }
    let (next, trace) = if !take546 {
        (target546, prepared)
    } else if take550 {
        ordinary_short_band_small(fs, bytes, path, target550, limit, id, neg, round, prepared)
    } else {
        ordinary_short_band_wide(fs, bytes, path, target550, limit, id, neg, round, prepared)
    };
    let code = trace.code;
    ordinary_short_ones_copy_steps(fs, id, head, code, 540, 545);
    assert(code.trial_start_taken(546) == take546 && code.trial_start_if(fs, id, 546, 644));
    if take546 {
        ordinary_short_ones_copy_steps(fs, id, head, code, 547, 550);
        assert(code.trial_start_taken(550) == take550 && code.trial_start_if(fs, id, 550, 603));
    }
    assert(trace.band_test == band_test && band_test.caller == code.at[545] && band_test.next == code.at[546]);
    if !take546 {
        assert(trace.band_more() && code.at[644] == v[next]);
    } else if take550 {
        assert(!trace.band_more());
    }
    assert(first < next <= limit);
    if trace.band_more() {
        assert(v[next].active.vm.frame.pc == 644 && v[next].active.kind(fs) == L(Get(0)));
        assert(next < limit);
    } else {
        assert(v[next].active.kind(fs) == Return && v[next].callers == v[entry].callers);
        if next < limit {
            assert(!matches!(v.index(next).active.kind(fs), Kind::Return | Kind::Finish));
            assert(false);
        }
        assert(next == limit && v[next] == round.exit);
    }
    if take546 && !take550 && trace.band_more() {
        assert(trace.wide_band_steps(round, fs, id, neg)) by {
            reveal(SlotsOnesTrace::wide_band_steps);
        }
    }
    assert(trace.band_steps(round, fs, id, neg)) by { reveal(SlotsOnesTrace::band_steps); }
    assert forall |j: int| first <= j <= next implies
        v[first].callers.len() <= (#[trigger] v[j]).callers.len() by {}
    ordinary_slot_child_context(fs, bytes, v, first, next);
    if !trace.band_more() {
        assert forall |j: int| entry <= j <= next implies
            v[entry].callers.len() <= (#[trigger] v[j]).callers.len() by {}
        ordinary_slot_child_context(fs, bytes, v, entry, next);
        let e = v[entry].active.vm;
        let z = v[next].active.vm;
        vm_project(fs, bytes, v, next as nat);
        vm_trace(fs, v, next as nat).nested_progress(fs, bytes, next as nat);
        assert(v[next].active.linked(fs, v[next].callers, v[0].active));
        assert(v[visit.call].call(fs, v[entry]));
        assert(z.frame.base == e.frame.base);
        assert(step_result::<()>(fs, id as int, z, z, Ok(ReplayProgress::Returned)));
        assert(z.stack.len() == z.frame.base + 1 && e.stack.len() == e.frame.base);
        assert(z.stack.take(z.frame.base as int) == e.stack);
        assert(z.stack =~= e.stack.push(z.stack.last()));
    }
    (next, trace)
}

// Insert inside the verus! block in leaf_clock_hard.rs.

spec fn probe_scalar_kind(op: Kind) -> bool {
    matches!(op, Kind::Local(_) | Kind::Op(0..=11))
}

/// Read the instruction classes from the production table, indexed from PC644.
#[verifier::spinoff_prover]
proof fn ordinary_short_probe_prefix_code(fs: Seq<Function>, id: usize, neg: usize)
    requires slots_probe_code(fs,id,neg),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() > 805
        &&& c[651].kind == Call(neg)
        &&& c[658].kind == If(805) && c[664].kind == If(719)
        &&& c[682].kind == If(688) && c[687].kind == End(None)
        &&& c[693].kind == If(699) && c[698].kind == End(None)
        &&& c[704].kind == If(710) && c[709].kind == End(None)
        &&& c[718].kind == End(None)
        &&& c[724].kind == If(750) && c[736].kind == Call(neg) && c[741].kind == If(749)
        &&& c[748].kind == End(None) && c[749].kind == End(None)
        &&& c[753].kind == If(779) && c[765].kind == Call(neg) && c[770].kind == If(778)
        &&& c[777].kind == End(None) && c[778].kind == End(None)
        &&& forall |pc: int| 644 <= pc < 651 || 652 <= pc < 658 || 659 <= pc < 664 || 665 <= pc < 682
            || 683 <= pc < 687 || 688 <= pc < 693 || 694 <= pc < 698 || 699 <= pc < 704
            || 705 <= pc < 709 || 710 <= pc < 718 || 719 <= pc < 724 || 725 <= pc < 736
            || 737 <= pc < 741 || 742 <= pc < 748 || 750 <= pc < 753 || 754 <= pc < 765
            || 766 <= pc < 770 || 771 <= pc < 777
            ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    assert(SLOTS_PROBE@[14] == If(805)) by (compute);
    assert(SLOTS_PROBE@[20] == If(719)) by (compute);
    assert(SLOTS_PROBE@[38] == If(688)) by (compute);
    assert(SLOTS_PROBE@[43] == End(None)) by (compute);
    assert(SLOTS_PROBE@[49] == If(699)) by (compute);
    assert(SLOTS_PROBE@[54] == End(None)) by (compute);
    assert(SLOTS_PROBE@[60] == If(710)) by (compute);
    assert(SLOTS_PROBE@[65] == End(None)) by (compute);
    assert(SLOTS_PROBE@[74] == End(None)) by (compute);
    assert(SLOTS_PROBE@[80] == If(750)) by (compute);
    assert(SLOTS_PROBE@[97] == If(749)) by (compute);
    assert(SLOTS_PROBE@[104] == End(None)) by (compute);
    assert(SLOTS_PROBE@[105] == End(None)) by (compute);
    assert(SLOTS_PROBE@[109] == If(779)) by (compute);
    assert(SLOTS_PROBE@[126] == If(778)) by (compute);
    assert(SLOTS_PROBE@[133] == End(None)) by (compute);
    assert(SLOTS_PROBE@[134] == End(None)) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[0]) && probe_scalar_kind(SLOTS_PROBE@[1])
        && probe_scalar_kind(SLOTS_PROBE@[2]) && probe_scalar_kind(SLOTS_PROBE@[3])
        && probe_scalar_kind(SLOTS_PROBE@[4]) && probe_scalar_kind(SLOTS_PROBE@[5])
        && probe_scalar_kind(SLOTS_PROBE@[6])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[8]) && probe_scalar_kind(SLOTS_PROBE@[9])
        && probe_scalar_kind(SLOTS_PROBE@[10]) && probe_scalar_kind(SLOTS_PROBE@[11])
        && probe_scalar_kind(SLOTS_PROBE@[12]) && probe_scalar_kind(SLOTS_PROBE@[13])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[15]) && probe_scalar_kind(SLOTS_PROBE@[16])
        && probe_scalar_kind(SLOTS_PROBE@[17]) && probe_scalar_kind(SLOTS_PROBE@[18])
        && probe_scalar_kind(SLOTS_PROBE@[19])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[21]) && probe_scalar_kind(SLOTS_PROBE@[22])
        && probe_scalar_kind(SLOTS_PROBE@[23]) && probe_scalar_kind(SLOTS_PROBE@[24])
        && probe_scalar_kind(SLOTS_PROBE@[25]) && probe_scalar_kind(SLOTS_PROBE@[26])
        && probe_scalar_kind(SLOTS_PROBE@[27]) && probe_scalar_kind(SLOTS_PROBE@[28])
        && probe_scalar_kind(SLOTS_PROBE@[29]) && probe_scalar_kind(SLOTS_PROBE@[30])
        && probe_scalar_kind(SLOTS_PROBE@[31]) && probe_scalar_kind(SLOTS_PROBE@[32])
        && probe_scalar_kind(SLOTS_PROBE@[33]) && probe_scalar_kind(SLOTS_PROBE@[34])
        && probe_scalar_kind(SLOTS_PROBE@[35]) && probe_scalar_kind(SLOTS_PROBE@[36])
        && probe_scalar_kind(SLOTS_PROBE@[37])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[39]) && probe_scalar_kind(SLOTS_PROBE@[40])
        && probe_scalar_kind(SLOTS_PROBE@[41]) && probe_scalar_kind(SLOTS_PROBE@[42])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[44]) && probe_scalar_kind(SLOTS_PROBE@[45])
        && probe_scalar_kind(SLOTS_PROBE@[46]) && probe_scalar_kind(SLOTS_PROBE@[47])
        && probe_scalar_kind(SLOTS_PROBE@[48])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[50]) && probe_scalar_kind(SLOTS_PROBE@[51])
        && probe_scalar_kind(SLOTS_PROBE@[52]) && probe_scalar_kind(SLOTS_PROBE@[53])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[55]) && probe_scalar_kind(SLOTS_PROBE@[56])
        && probe_scalar_kind(SLOTS_PROBE@[57]) && probe_scalar_kind(SLOTS_PROBE@[58])
        && probe_scalar_kind(SLOTS_PROBE@[59])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[61]) && probe_scalar_kind(SLOTS_PROBE@[62])
        && probe_scalar_kind(SLOTS_PROBE@[63]) && probe_scalar_kind(SLOTS_PROBE@[64])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[66]) && probe_scalar_kind(SLOTS_PROBE@[67])
        && probe_scalar_kind(SLOTS_PROBE@[68]) && probe_scalar_kind(SLOTS_PROBE@[69])
        && probe_scalar_kind(SLOTS_PROBE@[70]) && probe_scalar_kind(SLOTS_PROBE@[71])
        && probe_scalar_kind(SLOTS_PROBE@[72]) && probe_scalar_kind(SLOTS_PROBE@[73])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[75]) && probe_scalar_kind(SLOTS_PROBE@[76])
        && probe_scalar_kind(SLOTS_PROBE@[77]) && probe_scalar_kind(SLOTS_PROBE@[78])
        && probe_scalar_kind(SLOTS_PROBE@[79])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[81]) && probe_scalar_kind(SLOTS_PROBE@[82])
        && probe_scalar_kind(SLOTS_PROBE@[83]) && probe_scalar_kind(SLOTS_PROBE@[84])
        && probe_scalar_kind(SLOTS_PROBE@[85]) && probe_scalar_kind(SLOTS_PROBE@[86])
        && probe_scalar_kind(SLOTS_PROBE@[87]) && probe_scalar_kind(SLOTS_PROBE@[88])
        && probe_scalar_kind(SLOTS_PROBE@[89]) && probe_scalar_kind(SLOTS_PROBE@[90])
        && probe_scalar_kind(SLOTS_PROBE@[91])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[93]) && probe_scalar_kind(SLOTS_PROBE@[94])
        && probe_scalar_kind(SLOTS_PROBE@[95]) && probe_scalar_kind(SLOTS_PROBE@[96])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[98]) && probe_scalar_kind(SLOTS_PROBE@[99])
        && probe_scalar_kind(SLOTS_PROBE@[100]) && probe_scalar_kind(SLOTS_PROBE@[101])
        && probe_scalar_kind(SLOTS_PROBE@[102]) && probe_scalar_kind(SLOTS_PROBE@[103])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[106]) && probe_scalar_kind(SLOTS_PROBE@[107])
        && probe_scalar_kind(SLOTS_PROBE@[108])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[110]) && probe_scalar_kind(SLOTS_PROBE@[111])
        && probe_scalar_kind(SLOTS_PROBE@[112]) && probe_scalar_kind(SLOTS_PROBE@[113])
        && probe_scalar_kind(SLOTS_PROBE@[114]) && probe_scalar_kind(SLOTS_PROBE@[115])
        && probe_scalar_kind(SLOTS_PROBE@[116]) && probe_scalar_kind(SLOTS_PROBE@[117])
        && probe_scalar_kind(SLOTS_PROBE@[118]) && probe_scalar_kind(SLOTS_PROBE@[119])
        && probe_scalar_kind(SLOTS_PROBE@[120])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[122]) && probe_scalar_kind(SLOTS_PROBE@[123])
        && probe_scalar_kind(SLOTS_PROBE@[124]) && probe_scalar_kind(SLOTS_PROBE@[125])) by (compute);
    assert(probe_scalar_kind(SLOTS_PROBE@[127]) && probe_scalar_kind(SLOTS_PROBE@[128])
        && probe_scalar_kind(SLOTS_PROBE@[129]) && probe_scalar_kind(SLOTS_PROBE@[130])
        && probe_scalar_kind(SLOTS_PROBE@[131]) && probe_scalar_kind(SLOTS_PROBE@[132])) by (compute);
    let c = fs[id as int].code@;
    assert forall |pc: int| 644 <= pc < 651 || 652 <= pc < 658 || 659 <= pc < 664 || 665 <= pc < 682
            || 683 <= pc < 687 || 688 <= pc < 693 || 694 <= pc < 698 || 699 <= pc < 704
            || 705 <= pc < 709 || 710 <= pc < 718 || 719 <= pc < 724 || 725 <= pc < 736
            || 737 <= pc < 741 || 742 <= pc < 748 || 750 <= pc < 753 || 754 <= pc < 765
            || 766 <= pc < 770 || 771 <= pc < 777
        implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == SLOTS_PROBE@[pc-644]);
        assert(probe_scalar_kind(SLOTS_PROBE@[pc-644]));
    }
}

/// Retain the actual ordinary conditional dispatch.
proof fn ordinary_short_probe_if(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, limit: int, target: usize)
    requires vm_prefix(fs,bytes,v), 0 <= first <= limit < v.len(),
        v[first].active.kind(fs) == If(target),
        matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures first < limit, ({
        let a = v[first];
        let b = v[first+1];
        let take = a.active.vm.stack.last().value != 0;
        &&& string_dispatch(fs,a.active.id,a,b)
        &&& b.active.vm.frame.pc == if take {a.active.vm.frame.pc+1} else {target as int}
    }),
{
    RowTrace::parse_recover_line_control(fs,bytes,v,first,limit);
    if v[first].active.vm.stack.last().value != 0 {
        assert(v[first].active.vm.stack.len() > 0);
    }
}

pub(super) open spec fn ordinary_short_probe_head_steps(trace: SlotsOnesTrace, fs: Seq<Function>,
    id: usize, neg: usize) -> bool
{
    let c = trace.code;
    let z = c.at;
    &&& z.len() > 805 && c.steps(fs,id,644,651)
    &&& trace.no_top.caller == z[651] && trace.no_top.steps(fs,neg) && trace.no_top.next == z[652]
    &&& c.steps(fs,id,652,658) && c.trial_start_if(fs,id,658,805)
    &&& c.trial_start_taken(658) ==> {
        &&& c.steps(fs,id,659,664) && c.trial_start_if(fs,id,664,719)
        &&& c.trial_start_taken(664) ==> {
            &&& c.steps(fs,id,665,682) && trace.flag_steps(fs,id,682)
            &&& c.steps(fs,id,688,693) && trace.flag_steps(fs,id,693)
            &&& c.steps(fs,id,699,704) && trace.flag_steps(fs,id,704)
            &&& c.steps(fs,id,710,718) && string_dispatch(fs,id,z[718],z[719])
        }
    }
}

/// The gate skips to PC805 or reaches the first filter at PC719.
#[verifier::spinoff_prover]
proof fn ordinary_short_probe_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_probe_code(fs,id,neg), neg_code(fs,neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 644,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.code.at.len() > 644 && prefix.code.ready.len() > 644,
        prefix.code.at[644] == path.v[first],
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let c = trace.code;
        let end = if c.trial_start_taken(658) {719int} else {805int};
        &&& first < next <= limit && c.at.len() == 806 && c.ready.len() == 806
        &&& c.at[644] == v[first] && c.at[end] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == end
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& c.at.take(645) == prefix.code.at.take(645)
        &&& c.ready.take(645) == prefix.code.ready.take(645)
        &&& trace == (SlotsOnesTrace {code: c, no_top: trace.no_top, ..prefix})
        &&& ordinary_short_probe_head_steps(trace,fs,id,neg)
    }),
{
    ordinary_short_probe_prefix_code(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,644,651);
    let q651 = first+7;
    assert(v[q651].active.kind(fs) == Call(neg) && q651 < limit);
    let no_top = ordinary_short_child_not(fs,bytes,path,q651,limit,neg);
    no_top.advance(fs,neg);
    let q652 = q651+5;
    ordinary_proper_scalar_run(fs,bytes,path,q652,limit,id,652,658);
    let q658 = q652+6;
    ordinary_short_probe_if(fs,bytes,v,q658,limit,805);
    let take658 = v[q658].active.vm.stack.last().value != 0;
    let q659 = q658+1;
    let mut q665 = q659;
    let mut q682 = q659;
    let mut q688 = q659;
    let mut q693 = q659;
    let mut q699 = q659;
    let mut q704 = q659;
    let mut q710 = q659;
    let mut q718 = q659;
    let mut take664 = false;
    let mut take682 = false;
    let mut take693 = false;
    let mut take704 = false;
    let next = if take658 {
        ordinary_proper_scalar_run(fs,bytes,path,q659,limit,id,659,664);
        let q664 = q659+5;
        ordinary_short_probe_if(fs,bytes,v,q664,limit,719);
        take664 = v[q664].active.vm.stack.last().value != 0;
        q665 = q664+1;
        let join = if take664 {
            ordinary_proper_scalar_run(fs,bytes,path,q665,limit,id,665,682);
            q682 = q665+17;
            take682 = v[q682].active.vm.stack.last().value != 0;
            q688 = ordinary_short_flag(fs,bytes,path,q682,limit,id,682);
            ordinary_short_ones_flag_heap(fs,v,q682,q688,id,682);
            ordinary_proper_scalar_run(fs,bytes,path,q688,limit,id,688,693);
            q693 = q688+5;
            take693 = v[q693].active.vm.stack.last().value != 0;
            q699 = ordinary_short_flag(fs,bytes,path,q693,limit,id,693);
            ordinary_short_ones_flag_heap(fs,v,q693,q699,id,693);
            ordinary_proper_scalar_run(fs,bytes,path,q699,limit,id,699,704);
            q704 = q699+5;
            take704 = v[q704].active.vm.stack.last().value != 0;
            q710 = ordinary_short_flag(fs,bytes,path,q704,limit,id,704);
            ordinary_short_ones_flag_heap(fs,v,q704,q710,id,704);
            ordinary_proper_scalar_run(fs,bytes,path,q710,limit,id,710,718);
            q718 = q710+8;
            RowTrace::parse_recover_line_control(fs,bytes,v,q718,limit);
            assert(string_dispatch(fs,id,v[q718],v[q718+1]));
            assert(v[q718+1].active.vm.frame.pc == 719);
            assert(v[q718+1].callers == v[q665].callers && v[q718+1].heaps == v[q665].heaps);
            q718+1
        } else {
            q665
        };
        assert(v[join].active.id == id && v[join].active.vm.frame.pc == 719);
        assert(v[join].callers == v[q659].callers && v[join].heaps == v[q659].heaps);
        join
    } else {
        q659
    };
    let at = Seq::new(806, |pc: int| {
        if pc <= 644 {prefix.code.at[pc]}
        else if 645 <= pc <= 651 {v[first+pc-644]}
        else if 652 <= pc <= 658 {v[q652+pc-652]}
        else if take658 && 659 <= pc <= 664 {v[q659+pc-659]}
        else if take664 && 665 <= pc <= 682 {v[q665+pc-665]}
        else if take682 && 683 <= pc <= 687 {v[q682+pc-682]}
        else if take664 && 688 <= pc <= 693 {v[q688+pc-688]}
        else if take693 && 694 <= pc <= 698 {v[q693+pc-693]}
        else if take664 && 699 <= pc <= 704 {v[q699+pc-699]}
        else if take704 && 705 <= pc <= 709 {v[q704+pc-704]}
        else if take664 && 710 <= pc <= 718 {v[q710+pc-710]}
        else if pc == (if take658 {719int} else {805int}) {v[next]}
        else {v[first]}
    });
    let code = SumPart {at, ready: Seq::new(806, |pc: int| {
        if pc <= 644 {prefix.code.ready[pc]} else {at[pc].active.vm}
    })};
    assert(code.at.take(645) =~= prefix.code.at.take(645));
    assert(code.ready.take(645) =~= prefix.code.ready.take(645));
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 644 <= pc < 651 || 652 <= pc < 658 || take658 && 659 <= pc < 664
        || take664 && (665 <= pc < 682 || 688 <= pc < 693 || 699 <= pc < 704 || 710 <= pc < 718)
        || take682 && 683 <= pc < 687 || take693 && 694 <= pc < 698
        || take704 && 705 <= pc < 709 implies #[trigger] code.edge(fs,id,pc) by {
        let (base,lo) = if pc < 651 {(first,644int)}
            else if pc < 658 {(q652,652int)}
            else if pc < 664 {(q659,659int)}
            else if pc < 682 {(q665,665int)}
            else if pc < 687 {(q682+1,683int)}
            else if pc < 693 {(q688,688int)}
            else if pc < 698 {(q693+1,694int)}
            else if pc < 704 {(q699,699int)}
            else if pc < 709 {(q704+1,705int)}
            else {(q710,710int)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,lo,pc));
        let i = base+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    let trace = SlotsOnesTrace {code,no_top,..prefix};
    assert(code.trial_start_taken(658) == take658 && code.trial_start_if(fs,id,658,805));
    if take658 {
        assert(code.trial_start_taken(664) == take664 && code.trial_start_if(fs,id,664,719));
        if take664 {
            assert(trace.flag_steps(fs,id,682));
            assert(trace.flag_steps(fs,id,693));
            assert(trace.flag_steps(fs,id,704));
            assert(string_dispatch(fs,id,at[718],at[719]));
        }
    }
    assert(ordinary_short_probe_head_steps(trace,fs,id,neg));
    (next,trace)
}

/// Project either decoded filter. The input starts at PC719 or PC750,
/// so the filter certificate includes the scalar operand before its If.
#[verifier::spinoff_prover]
proof fn ordinary_short_probe_filter(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, p: int, prefix: SlotsOnesTrace)
    -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_probe_code(fs,id,neg), neg_code(fs,neg), p == 724 || p == 753,
        0 <= first <= limit < path.v.len(),
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let lo = if p == 724 {719int} else {750int};
            &&& path.v[first].active.id == id && path.v[first].active.vm.frame.pc == lo
            &&& prefix.code.at.len() == 806 && prefix.code.ready.len() == 806
            &&& prefix.code.at[lo] == path.v[first] && prefix.code.trial_start_taken(658)
            &&& ordinary_short_probe_head_steps(prefix,fs,id,neg)
            &&& p == 753 ==> prefix.filter_steps(fs,id,neg,724,prefix.no_gap)
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let c = trace.code;
        let lo = if p == 724 {719int} else {750int};
        &&& first < next <= limit && c.at.len() == 806 && c.ready.len() == 806
        &&& c.at[lo] == v[first] && c.at[p+26] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == p+26
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& c.at.take(645) == prefix.code.at.take(645)
        &&& c.ready.take(645) == prefix.code.ready.take(645)
        &&& trace == (SlotsOnesTrace {code: c, no_gap: trace.no_gap,
            no_second: trace.no_second, ..prefix})
        &&& c.trial_start_taken(658) && ordinary_short_probe_head_steps(trace,fs,id,neg)
        &&& trace.filter_steps(fs,id,neg,724,trace.no_gap)
        &&& p == 753 ==> trace.filter_steps(fs,id,neg,753,trace.no_second)
    }),
{
    ordinary_short_probe_prefix_code(fs,id,neg);
    let v = path.v;
    let lo = if p == 724 {719int} else {750int};
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,lo,p);
    let branch = first+p-lo;
    ordinary_short_probe_if(fs,bytes,v,branch,limit,(p+26) as usize);
    let take = v[branch].active.vm.stack.last().value != 0;
    let body = branch+1;
    let mut resume = body;
    let mut write = body;
    let mut end_write = body;
    let mut take_write = false;
    let mut test = if p == 724 {prefix.no_gap} else {prefix.no_second};
    let next = if take {
        ordinary_proper_scalar_run(fs,bytes,path,body,limit,id,p+1,p+12);
        let q_call = body+11;
        assert(v[q_call].active.kind(fs) == Call(neg) && q_call < limit);
        test = ordinary_short_child_not(fs,bytes,path,q_call,limit,neg);
        test.advance(fs,neg);
        resume = q_call+5;
        ordinary_proper_scalar_run(fs,bytes,path,resume,limit,id,p+13,p+17);
        write = resume+4;
        ordinary_short_probe_if(fs,bytes,v,write,limit,(p+25) as usize);
        take_write = v[write].active.vm.stack.last().value != 0;
        end_write = if take_write {
            ordinary_proper_scalar_run(fs,bytes,path,write+1,limit,id,p+18,p+24);
            let end = write+7;
            RowTrace::parse_recover_line_control(fs,bytes,v,end,limit);
            assert(v[end+1].active.vm.frame.pc == p+25);
            assert(string_dispatch(fs,id,v[end],v[end+1]));
            assert(v[end+1].callers == v[write].callers && v[end+1].heaps == v[write].heaps);
            end+1
        } else {
            write+1
        };
        RowTrace::parse_recover_line_control(fs,bytes,v,end_write,limit);
        assert(v[end_write+1].active.vm.frame.pc == p+26);
        assert(string_dispatch(fs,id,v[end_write],v[end_write+1]));
        assert(v[end_write+1].callers == v[body].callers && v[end_write+1].heaps == v[body].heaps);
        end_write+1
    } else {
        body
    };
    let at = Seq::new(806, |pc: int| {
        if pc <= lo {prefix.code.at[pc]}
        else if lo < pc <= p {v[first+pc-lo]}
        else if take && p+1 <= pc <= p+12 {v[body+pc-(p+1)]}
        else if take && p+13 <= pc <= p+17 {v[resume+pc-(p+13)]}
        else if take_write && p+18 <= pc <= p+24 {v[write+pc-(p+17)]}
        else if take && pc == p+25 {v[end_write]}
        else if pc == p+26 {v[next]}
        else {prefix.code.at[pc]}
    });
    let code = SumPart {at, ready: Seq::new(806, |pc: int| {
        if lo < pc <= p+26 {at[pc].active.vm} else {prefix.code.ready[pc]}
    })};
    assert(code.at.take(645) =~= prefix.code.at.take(645));
    assert(code.ready.take(645) =~= prefix.code.ready.take(645));
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| lo <= pc < p || take && (p+1 <= pc < p+12 || p+13 <= pc < p+17)
        || take_write && p+18 <= pc < p+24 implies #[trigger] code.edge(fs,id,pc) by {
        let (base,start) = if pc < p {(first,lo)}
            else if pc < p+12 {(body,p+1)}
            else if pc < p+17 {(resume,p+13)}
            else {(write+1,p+18)};
        assert(ordinary_proper_scalar_edge(fs,v,base,id,start,pc));
        let i = base+pc-start;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert forall |pc: int| 644 <= pc < lo && prefix.code.edge(fs,id,pc)
        implies #[trigger] code.edge(fs,id,pc) by {
        assert(at[pc] == prefix.code.at[pc] && at[pc+1] == prefix.code.at[pc+1]);
        assert(code.ready[pc] == prefix.code.ready[pc]);
    }
    let trace = if p == 724 {
        SlotsOnesTrace {code,no_gap: test,..prefix}
    } else {
        SlotsOnesTrace {code,no_second: test,..prefix}
    };
    assert(code.trial_start_taken(658));
    assert(ordinary_short_probe_head_steps(trace,fs,id,neg));
    assert(code.trial_start_taken(p) == take && code.trial_start_if(fs,id,p,p+26));
    if take {
        assert(code.trial_start_taken(p+17) == take_write);
        assert(code.trial_start_if(fs,id,p+17,p+25));
        assert(string_dispatch(fs,id,at[p+25],at[p+26]));
        if take_write {
            assert(string_dispatch(fs,id,at[p+24],at[p+25]));
        }
    }
    assert(trace.filter_steps(fs,id,neg,p,test));
    if p == 753 {
        assert(trace.filter_steps(fs,id,neg,724,trace.no_gap));
    }
    (next,trace)
}

/// Extend the band certificate to the last point needed by the probe prefix.
/// The returned index is an actual PC779 or PC805 in the same DrivePath.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_probe_prefix(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, first: int, limit: int, id: usize, neg: usize, round: TrialDispatch,
    prefix: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_probe_code(fs,id,neg), neg_code(fs,neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 644,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.code.at.len() > 644 && prefix.code.ready.len() > 644,
        prefix.code.at[644] == path.v[first],
    ensures ({
        let (next, trace) = out;
        let c = trace.code;
        let v = path.v;
        let pc = if c.trial_start_taken(658) {779int} else {805int};
        &&& first < next <= limit && c.at.len() == 806 && c.ready.len() == 806
        &&& c.at[644] == v[first] && c.at[pc] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == pc
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& c.at.take(645) == prefix.code.at.take(645)
        &&& c.ready.take(645) == prefix.code.ready.take(645)
        &&& trace == (SlotsOnesTrace {code: c, no_top: trace.no_top, no_gap: trace.no_gap,
            no_second: trace.no_second, ..prefix})
        &&& ordinary_short_probe_head_steps(trace,fs,id,neg)
        &&& if c.trial_start_taken(658) {
            &&& trace.filter_steps(fs,id,neg,724,trace.no_gap)
            &&& trace.filter_steps(fs,id,neg,753,trace.no_second)
        } else {
            trace.probe_steps(round,fs,id,neg)
        }
    }),
{
    let (middle, head) = ordinary_short_probe_head(fs,bytes,path,first,limit,id,neg,prefix);
    if head.code.trial_start_taken(658) {
        let (q750, first_filter) =
            ordinary_short_probe_filter(fs,bytes,path,middle,limit,id,neg,724,head);
        let (next, trace) = ordinary_short_probe_filter(fs,bytes,path,q750,limit,id,neg,753,first_filter);
        assert(trace.code.at.take(645) == prefix.code.at.take(645));
        assert(trace.code.ready.take(645) == prefix.code.ready.take(645));
        assert(trace.code.at.take(645)[644] == trace.code.at[644]);
        assert(prefix.code.at.take(645)[644] == prefix.code.at[644]);
        assert(trace.code.at[644] == prefix.code.at[644]);
        assert(trace == (SlotsOnesTrace {code:trace.code,no_top:trace.no_top,no_gap:trace.no_gap,
            no_second:trace.no_second,..prefix}));
        assert(trace.code.trial_start_taken(658) && trace.code.at[779] == path.v[next]);
        (next,trace)
    } else {
        reveal(SlotsOnesTrace::probe_steps);
        assert(head.probe_steps(round,fs,id,neg));
        assert(head == (SlotsOnesTrace {code:head.code,no_top:head.no_top,no_gap:head.no_gap,
            no_second:head.no_second,..prefix}));
        (middle,head)
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_probe_stop_code(fs: Seq<Function>, id: usize, neg: usize)
    requires slots_probe_code(fs,id,neg),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() > 805
        &&& c[780].kind == Call(neg) && c[781].kind == If(785) && c[783].kind == Return
        &&& c[786].kind == Call(neg) && c[787].kind == If(791) && c[790].kind == Kind::Else(802)
        &&& c[792].kind == If(801) && c[796].kind == If(800)
        &&& c[799].kind == End(None) && c[800].kind == End(None) && c[801].kind == End(None)
        &&& c[804].kind == End(None)
        &&& forall |pc: int| pc == 779 || pc == 782 || pc == 785 || 788 <= pc < 790
            || pc == 791 || 793 <= pc < 796 || 797 <= pc < 799 || 802 <= pc < 804 ==> {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
    }),
{
    reveal(slots_probe_code);
    reveal(probe_op);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(10)),Call(0),If(785),L(Get(0)),Return,End(None),
        L(Get(15)),Call(0),If(791),L(Get(16)),L(Set(15)),Kind::Else(802),
        L(Get(16)),If(801),L(Get(16)),L(Get(15)),Op(11),If(800),
        L(Get(16)),L(Set(15)),End(None),End(None),End(None),L(Get(15)),L(Set(17)),End(None),
    ];
    assert(SLOTS_PROBE@.subrange(135,161) == instructions) by(compute);
    assert forall |pc: int| pc == 779 || pc == 782 || pc == 785 || 788 <= pc < 790
        || pc == 791 || 793 <= pc < 796 || 797 <= pc < 799 || 802 <= pc < 804 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[pc].kind == instructions[pc-779]);
    }
}

spec fn ordinary_short_probe_stop_tail_steps(fs: Seq<Function>, id: usize, code: SumPart) -> bool {
    let z = code.at;
    &&& code.trial_start_if(fs,id,787,791)
    &&& if code.trial_start_taken(787) {
        code.steps(fs,id,788,790) && string_dispatch(fs,id,z[790],z[802])
    } else {
        &&& code.steps(fs,id,791,792) && code.trial_start_if(fs,id,792,801)
        &&& code.trial_start_taken(792) ==> {
            &&& code.steps(fs,id,793,796) && code.trial_start_if(fs,id,796,800)
            &&& code.trial_start_taken(796) ==> code.steps(fs,id,797,799) && string_dispatch(fs,id,z[799],z[800])
            &&& string_dispatch(fs,id,z[800],z[801])
        }
        &&& string_dispatch(fs,id,z[801],z[802])
    }
    &&& code.steps(fs,id,802,804) && string_dispatch(fs,id,z[804],z[805])
}

/// Preserve the actual gap/stop selection across its nested conditions.
#[verifier::spinoff_prover]
proof fn ordinary_short_probe_stop_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_probe_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 787,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next, code) = out;
        let v = path.v;
        &&& first < next <= limit && code.at.len() == 806 && code.ready.len() == 806
        &&& code.at[787] == v[first] && code.at[805] == v[next] && ordinary_short_probe_stop_tail_steps(fs,id,code)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 805 && v[next].callers == v[first].callers
    }),
{
    ordinary_short_probe_stop_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    let take787 = a.active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,first,limit);
    let branch = first+1;
    let mut q792 = branch;
    let mut q793 = branch;
    let mut q796 = branch;
    let mut q797 = branch;
    let mut q800 = branch;
    let mut q801 = branch;
    let mut take792 = false;
    let mut take796 = false;
    let q802 = if take787 {
        ordinary_proper_scalar_run(fs,bytes,path,branch,limit,id,788,790);
        let q790 = branch+2;
        assert(v[q790].active.kind(fs) == Kind::Else(802) && q790 < limit);
        RowTrace::launch_vm_step(fs,bytes,v,q790);
        q790+1
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,branch,limit,id,791,792);
        q792 = branch+1;
        take792 = v[q792].active.vm.stack.last().value != 0;
        RowTrace::parse_recover_line_control(fs,bytes,v,q792,limit);
        q793 = q792+1;
        q801 = if take792 {
            ordinary_proper_scalar_run(fs,bytes,path,q793,limit,id,793,796);
            q796 = q793+3;
            take796 = v[q796].active.vm.stack.last().value != 0;
            RowTrace::parse_recover_line_control(fs,bytes,v,q796,limit);
            q797 = q796+1;
            q800 = if take796 {
                ordinary_proper_scalar_run(fs,bytes,path,q797,limit,id,797,799);
                RowTrace::parse_recover_line_control(fs,bytes,v,q797+2,limit);
                q797+3
            } else {q797};
            RowTrace::parse_recover_line_control(fs,bytes,v,q800,limit);
            q800+1
        } else {q793};
        RowTrace::parse_recover_line_control(fs,bytes,v,q801,limit);
        q801+1
    };
    ordinary_proper_scalar_run(fs,bytes,path,q802,limit,id,802,804);
    RowTrace::parse_recover_line_control(fs,bytes,v,q802+2,limit);
    let next = q802+3;
    let at = Seq::new(806, |pc: int| {
        if pc == 787 {a}
        else if take787 && 788 <= pc <= 790 {v[branch+pc-788]}
        else if !take787 && 791 <= pc <= 792 {v[branch+pc-791]}
        else if !take787 && take792 && 793 <= pc <= 796 {v[q793+pc-793]}
        else if !take787 && take792 && take796 && 797 <= pc <= 799 {v[q797+pc-797]}
        else if !take787 && take792 && pc == 800 {v[q800]}
        else if !take787 && pc == 801 {v[q801]}
        else if 802 <= pc <= 805 {v[q802+pc-802]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(806, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| take787 && 788 <= pc < 790 || !take787 && pc == 791
        || !take787 && take792 && 793 <= pc < 796
        || !take787 && take792 && take796 && 797 <= pc < 799 || 802 <= pc < 804
        implies #[trigger] code.edge(fs,id,pc) by {
        let (start,lo) = if pc < 790 {(branch,788int)}
            else if pc == 791 {(branch,791int)}
            else if pc < 796 {(q793,793int)}
            else if pc < 799 {(q797,797int)}
            else {(q802,802int)};
        assert(ordinary_proper_scalar_edge(fs,v,start,id,lo,pc));
        let i = start+pc-lo;
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert(ordinary_short_probe_stop_tail_steps(fs,id,code));
    (next,code)
}

/// Complete the original probe certificate, binding the no-bits return or PC805.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_probe_stop(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, prefix: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_probe_code(fs,id,neg), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        visit.call+1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 779,
        path.v[first].callers == round.entered.callers,
        prefix.code.at.len() == 806 && prefix.code.ready.len() == 806,
        prefix.code.at[779] == path.v[first], prefix.code.trial_start_taken(658),
        ordinary_short_probe_head_steps(prefix,fs,id,neg),
        prefix.filter_steps(fs,id,neg,724,prefix.no_gap),
        prefix.filter_steps(fs,id,neg,753,prefix.no_second),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        &&& first < next <= visit.back-1
        &&& trace.probe_steps(round,fs,id,neg)
        &&& trace.code.at.len() == 806 && trace.code.ready.len() == 806
        &&& trace.code.at.take(780) == prefix.code.at.take(780)
        &&& trace.code.ready.take(779) == prefix.code.ready.take(779)
        &&& trace == (SlotsOnesTrace {code: trace.code, done: trace.done, gap_empty: trace.gap_empty, ..prefix})
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& if trace.probe_more() {
            trace.code.at[805] == v[next] && v[next].active.vm.frame.pc == 805
        } else {
            next == visit.back-1 && v[next].active.vm.frame.pc == 783
        }
    }),
{
    ordinary_short_probe_stop_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    let limit = visit.back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,779,780);
    let q780 = first+1;
    let done = ordinary_short_child_not(fs,bytes,path,q780,limit,neg);
    done.advance(fs,neg);
    let q781 = q780+5;
    let take = v[q781].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q781,limit);
    let target = q781+1;
    let mut q786 = target;
    let mut q787 = target;
    let mut gap_empty = done;
    let mut stop = prefix.code;
    let next = if take {
        ordinary_proper_scalar_run(fs,bytes,path,target,limit,id,782,783);
        assert(ordinary_proper_scalar_edge(fs,v,target,id,782,782));
        let exit = target+1;
        if exit < limit {
            assert(v[exit].active.kind(fs) == Return && v[exit].callers == round.entered.callers);
            assert(false);
        }
        exit
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,target,limit,id,785,786);
        q786 = target+1;
        gap_empty = ordinary_short_child_not(fs,bytes,path,q786,limit,neg);
        gap_empty.advance(fs,neg);
        q787 = q786+5;
        let (end, body) = ordinary_short_probe_stop_tail(fs,bytes,path,q787,limit,id,neg);
        stop = body;
        end
    };
    let at = Seq::new(806, |pc: int| {
        if pc < 780 {prefix.code.at[pc]}
        else if pc == 780 {v[q780]}
        else if pc == 781 {v[q781]}
        else if take && 782 <= pc <= 783 {v[target+pc-782]}
        else if !take && pc == 785 {v[target]}
        else if !take && pc == 786 {v[q786]}
        else if !take && pc >= 787 {stop.at[pc]}
        else {a}
    });
    let code = SumPart {at, ready: Seq::new(806, |pc: int| {
        if pc < 779 {prefix.code.ready[pc]}
        else if !take && pc >= 787 {stop.ready[pc]} else {at[pc].active.vm}
    })};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 644 <= pc < 779 && prefix.code.edge(fs,id,pc)
        || !take && 787 <= pc < 805 && stop.edge(fs,id,pc) implies #[trigger] code.edge(fs,id,pc) by {
        if pc < 779 {
            assert(code.at[pc] == prefix.code.at[pc] && code.at[pc+1] == prefix.code.at[pc+1]);
            assert(code.ready[pc] == prefix.code.ready[pc]);
        } else {
            assert(code.at[pc] == stop.at[pc] && code.at[pc+1] == stop.at[pc+1]);
            assert(code.ready[pc] == stop.ready[pc]);
        }
    }
    assert(ordinary_proper_scalar_edge(fs,v,first,id,779,779));
    assert(code.edge(fs,id,779));
    let trace = SlotsOnesTrace {code,done,gap_empty,..prefix};
    if !take {
        assert(ordinary_proper_scalar_edge(fs,v,target,id,785,785));
        assert(code.edge(fs,id,785));
        assert(ordinary_short_probe_stop_tail_steps(fs,id,code));
        reveal(SlotsOnesTrace::stop_steps);
        assert(trace.stop_steps(fs,id,neg));
    }
    assert(ordinary_short_probe_head_steps(trace,fs,id,neg));
    assert(trace.filter_steps(fs,id,neg,724,trace.no_gap) && trace.filter_steps(fs,id,neg,753,trace.no_second));
    reveal(SlotsOnesTrace::probe_steps);
    assert(trace.probe_steps(round,fs,id,neg));
    (next,trace)
}


// The boundary point belongs to both projections. The incoming segment
// may use at[cut] as a destination and leaves ready[cut] to the next one.
spec fn ordinary_short_ones_kept_prefix(before: SumPart, after: SumPart, cut: int) -> bool {
    &&& 0 <= cut < before.at.len() && cut < after.at.len()
    &&& cut <= before.ready.len() && cut <= after.ready.len()
    &&& forall |pc: int| 0 <= pc <= cut ==> (#[trigger] after.at[pc]) == before.at[pc]
    &&& forall |pc: int| 0 <= pc < cut ==> (#[trigger] after.ready[pc]) == before.ready[pc]
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_prefix_edges(fs: Seq<Function>, id: usize, before: SumPart, after: SumPart,
    cut: int)
    requires ordinary_short_ones_kept_prefix(before,after,cut),
    ensures forall |pc: int| 0 <= pc < cut && before.edge(fs,id,pc) ==> #[trigger] after.edge(fs,id,pc),
{
    reveal(SumPart::edge);
    assert forall |pc: int| 0 <= pc < cut && before.edge(fs,id,pc)
        implies #[trigger] after.edge(fs,id,pc) by {
        assert(before.at[pc] == after.at[pc] && before.at[pc+1] == after.at[pc+1]);
        assert(before.ready[pc] == after.ready[pc]);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_keep_guard(fs: Seq<Function>, id: usize, neg: usize,
    before: SlotsOnesTrace, after: SlotsOnesTrace)
    requires before.guard_steps(fs,id,neg), !before.code.trial_start_taken(346),
        before.run == after.run && before.nonzero == after.nonzero,
        ordinary_short_ones_kept_prefix(before.code,after.code,392),
    ensures after.guard_steps(fs,id,neg), !after.code.trial_start_taken(346),
        after.code.at[331] == before.code.at[331],
{
    ordinary_short_ones_prefix_edges(fs,id,before.code,after.code,392);
    reveal(SumPart::steps);
    assert(after.guard_steps(fs,id,neg));
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_keep_shifted(fs: Seq<Function>, round: TrialDispatch, id: usize, neg: usize,
    before: SlotsOnesTrace, after: SlotsOnesTrace)
    requires before.shifted_steps(round,fs,id,neg), before.scans_more(),
        before.contiguous == after.contiguous && before.ordered == after.ordered && before.reached == after.reached,
        ordinary_short_ones_kept_prefix(before.code,after.code,501),
    ensures after.shifted_steps(round,fs,id,neg), after.scans_more(),
{
    ordinary_short_ones_prefix_edges(fs,id,before.code,after.code,501);
    reveal(SumPart::steps);
    reveal(SlotsOnesTrace::shifted_steps);
    assert(after.scans_more());
    assert(after.shifted_steps(round,fs,id,neg));
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_keep_top(fs: Seq<Function>, round: TrialDispatch, id: usize, neg: usize,
    before: SlotsOnesTrace, after: SlotsOnesTrace)
    requires before.top_steps(round,fs,id,neg), !before.direct(),
        before.large == after.large && before.power == after.power && before.tail == after.tail,
        ordinary_short_ones_kept_prefix(before.code,after.code,540),
    ensures after.top_steps(round,fs,id,neg), !after.direct(),
{
    ordinary_short_ones_prefix_edges(fs,id,before.code,after.code,540);
    reveal(SumPart::steps);
    reveal(SlotsOnesTrace::top_steps);
    assert(!after.direct());
    assert(after.top_steps(round,fs,id,neg));
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_keep_band(fs: Seq<Function>, round: TrialDispatch, id: usize, neg: usize,
    before: SlotsOnesTrace, after: SlotsOnesTrace)
    requires before.band_steps(round,fs,id,neg), before.band_more(),
        before.band_test == after.band_test && before.not_max == after.not_max
            && before.within == after.within && before.solid == after.solid,
        ordinary_short_ones_kept_prefix(before.code,after.code,644),
    ensures after.band_steps(round,fs,id,neg), after.band_more(),
{
    ordinary_short_ones_prefix_edges(fs,id,before.code,after.code,644);
    reveal(SumPart::steps);
    reveal(SlotsOnesTrace::band_steps);
    reveal(SlotsOnesTrace::wide_band_steps);
    assert(after.band_more());
    assert(after.band_steps(round,fs,id,neg));
}

pub(super) open spec fn ordinary_short_ones_forward_out(fs: Seq<Function>, path: DrivePath, round: TrialDispatch,
    visit: ShortTrialVisit, first: int, id: usize, neg: usize, used: usize,
    next: int, trace: SlotsOnesTrace) -> bool {
    &&& first < next < visit.back
    &&& trace.steps(round,fs,id,neg,used) && trace.code.at[331] == path.v[first]
    &&& if trace.past_band() && trace.probe_more() {
        next < visit.back-1 && trace.code.at[805] == path.v[next]
            && path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 805
            && path.v[next].callers == round.entered.callers
    } else {
        &&& next == visit.back-1 && path.v[next] == round.exit
        &&& path.v[next].resume(fs,path.v[visit.back])
        &&& trace.remaining(round,fs,id,neg)
    }
}

/// The forward scan reaches the actual first return or the input to SingleScan.
/// A preserved sequence prefix supplies the same reached points and ready states.
#[verifier::spinoff_prover]
proof fn ordinary_short_ones_kept_from_take(before: SumPart, after: SumPart, cut: int)
    requires 0 <= cut < before.at.len() && cut < after.at.len(),
        cut <= before.ready.len() && cut <= after.ready.len(),
        before.at.take(cut+1) == after.at.take(cut+1),
        before.ready.take(cut) == after.ready.take(cut),
    ensures ordinary_short_ones_kept_prefix(before,after,cut),
{
    assert forall |pc:int| 0 <= pc <= cut implies
        (#[trigger] after.at[pc]) == before.at[pc] by {
        assert(before.at.take(cut+1)[pc] == before.at[pc]);
        assert(after.at.take(cut+1)[pc] == after.at[pc]);
    }
    assert forall |pc:int| 0 <= pc < cut implies
        (#[trigger] after.ready[pc]) == before.ready[pc] by {
        assert(before.ready.take(cut)[pc] == before.ready[pc]);
        assert(after.ready.take(cut)[pc] == after.ready[pc]);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_kept_from_full_take(before: SumPart, after: SumPart, cut: int)
    requires 0 <= cut < before.at.len() && cut < after.at.len(),
        cut < before.ready.len() && cut < after.ready.len(),
        before.at.take(cut+1) == after.at.take(cut+1),
        before.ready.take(cut+1) == after.ready.take(cut+1),
    ensures ordinary_short_ones_kept_prefix(before,after,cut),
{
    assert(before.ready.take(cut) =~= after.ready.take(cut)) by {
        assert forall |pc:int| 0 <= pc < cut implies
            before.ready.take(cut)[pc] == after.ready.take(cut)[pc] by {
            assert(before.ready.take(cut+1)[pc] == before.ready[pc]);
            assert(after.ready.take(cut+1)[pc] == after.ready[pc]);
        }
    }
    ordinary_short_ones_kept_from_take(before,after,cut);
}

spec fn ordinary_short_ones_probe_context(fs: Seq<Function>, round: TrialDispatch,
    id: usize, neg: usize, trace: SlotsOnesTrace) -> bool {
    &&& trace.guard_steps(fs,id,neg) && !trace.code.trial_start_taken(346)
    &&& trace.shifted_steps(round,fs,id,neg) && trace.scans_more()
    &&& trace.top_steps(round,fs,id,neg) && !trace.direct()
    &&& trace.band_steps(round,fs,id,neg) && trace.band_more()
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_probe_keep(fs: Seq<Function>, round: TrialDispatch,
    id: usize, neg: usize, before: SlotsOnesTrace, after: SlotsOnesTrace)
    requires ordinary_short_ones_probe_context(fs,round,id,neg,before),
        ordinary_short_ones_kept_prefix(before.code,after.code,644),
        before.run == after.run && before.nonzero == after.nonzero,
        before.contiguous == after.contiguous && before.ordered == after.ordered && before.reached == after.reached,
        before.large == after.large && before.power == after.power && before.tail == after.tail,
        before.band_test == after.band_test && before.not_max == after.not_max
            && before.within == after.within && before.solid == after.solid,
    ensures ordinary_short_ones_probe_context(fs,round,id,neg,after),
        after.code.at[331] == before.code.at[331],
{
    assert(ordinary_short_ones_kept_prefix(before.code,after.code,392));
    assert(ordinary_short_ones_kept_prefix(before.code,after.code,501));
    assert(ordinary_short_ones_kept_prefix(before.code,after.code,540));
    ordinary_short_ones_keep_guard(fs,id,neg,before,after);
    ordinary_short_ones_keep_shifted(fs,round,id,neg,before,after);
    ordinary_short_ones_keep_top(fs,round,id,neg,before,after);
    ordinary_short_ones_keep_band(fs,round,id,neg,before,after);
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_pc805(fs: Seq<Function>, id: usize, neg: usize, used: usize)
    requires slots_ones_code(fs,id,neg,used),
    ensures id < fs.len() && fs[id as int].code@.len() > 805
        && fs[id as int].code@[805].kind == L(Get(10)),
{
    reveal(slots_ones_code);
    reveal(slots_single_code);
    assert(SLOTS_SINGLE@[0] == L(Get(10))) by(compute);
    assert(fs[id as int].code@[805].kind == single_op(805,neg));
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_forward_probe_finish(fs: Seq<Function>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, original: int, finish: int,
    id: usize, neg: usize, used: usize, next: int, trace: SlotsOnesTrace)
    requires visit.on_path(fs,path.v,root,finish,round), slots_ones_code(fs,id,neg,used),
        0 <= original < next <= visit.back-1,
        ({ let limit = visit.back-1; matches!(path.v.index(limit).active.kind(fs), Return | Finish) }),
        trace.code.at.len() == 806 && trace.code.at[331] == path.v[original],
        ordinary_short_ones_probe_context(fs,round,id,neg,trace),
        trace.probe_steps(round,fs,id,neg),
        if trace.probe_more() {
            trace.code.at[805] == path.v[next] && path.v[next].active.id == id
                && path.v[next].active.vm.frame.pc == 805 && path.v[next].callers == round.entered.callers
        } else { next == visit.back-1 },
    ensures ordinary_short_ones_forward_out(fs,path,round,visit,original,id,neg,used,next,trace),
{
    reveal(SlotsOnesTrace::past_band);
    reveal(SlotsOnesTrace::steps);
    reveal(SlotsOnesTrace::remaining);
    if trace.probe_more() {
        ordinary_short_ones_pc805(fs,id,neg,used);
        assert(path.v[next].active.kind(fs) == L(Get(10)));
        assert(next < visit.back-1);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_forward_probe_resume(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, original: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, prefix: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        visit.call+1 <= original < first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 779,
        path.v[first].callers == round.entered.callers,
        prefix.code.at.len() == 806 && prefix.code.ready.len() == 806,
        prefix.code.at[331] == path.v[original] && prefix.code.at[779] == path.v[first],
        prefix.code.trial_start_taken(658), ordinary_short_probe_head_steps(prefix,fs,id,neg),
        prefix.filter_steps(fs,id,neg,724,prefix.no_gap), prefix.filter_steps(fs,id,neg,753,prefix.no_second),
        ordinary_short_ones_probe_context(fs,round,id,neg,prefix),
    ensures ({
        let (next,trace) = out;
        ordinary_short_ones_forward_out(fs,path,round,visit,original,id,neg,used,next,trace)
    }),
{
    ordinary_short_ones_limit(fs,bytes,path.v,round,visit,root,finish);
    assert(slots_probe_code(fs,id,neg)) by { reveal(slots_ones_code); }
    let (next,trace) = ordinary_short_ones_probe_stop(fs,bytes,path,round,visit,root,first,finish,id,neg,prefix);
    ordinary_short_ones_kept_from_take(prefix.code,trace.code,779);
    assert(ordinary_short_ones_kept_prefix(prefix.code,trace.code,644));
    ordinary_short_ones_probe_keep(fs,round,id,neg,prefix,trace);
    ordinary_short_ones_forward_probe_finish(fs,path,round,visit,root,original,finish,id,neg,used,next,trace);
    (next,trace)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_forward_probe(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, original: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, band: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        round.entered.active.id == id, visit.call+1 <= original < first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 644,
        path.v[first].callers == round.entered.callers,
        band.code.at.len() == 645 && band.code.ready.len() == 645,
        band.code.at[331] == path.v[original] && band.code.at[644] == path.v[first],
        band.guard_steps(fs,id,neg), !band.code.trial_start_taken(346),
        band.shifted_steps(round,fs,id,neg), band.scans_more(),
        band.top_steps(round,fs,id,neg), !band.direct(), band.band_steps(round,fs,id,neg), band.band_more(),
    ensures ({
        let (next,trace) = out;
        ordinary_short_ones_forward_out(fs,path,round,visit,original,id,neg,used,next,trace)
    }),
{
    let v = path.v;
    let limit = visit.back-1;
    ordinary_short_ones_limit(fs,bytes,v,round,visit,root,finish);
    assert(slots_probe_code(fs,id,neg)) by { reveal(slots_ones_code); }
    let (next,probe) = ordinary_short_ones_probe_prefix(fs,bytes,path,first,limit,id,neg,round,band);
    ordinary_short_ones_kept_from_full_take(band.code,probe.code,644);
    ordinary_short_ones_probe_keep(fs,round,id,neg,band,probe);
    if !probe.code.trial_start_taken(658) {
        assert(probe.probe_more());
        ordinary_short_ones_forward_probe_finish(fs,path,round,visit,root,original,finish,id,neg,used,next,probe);
        return (next,probe);
    }
    ordinary_short_ones_forward_probe_resume(fs,bytes,path,round,visit,root,original,next,finish,id,neg,used,probe)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_forward_band(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, original: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, top: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        round.entered.active.id == id, visit.call+1 <= original < first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 540,
        path.v[first].callers == round.entered.callers,
        top.code.at.len() == 541 && top.code.ready.len() == 541,
        top.code.at[331] == path.v[original] && top.code.at[540] == path.v[first],
        top.guard_steps(fs,id,neg), !top.code.trial_start_taken(346),
        top.shifted_steps(round,fs,id,neg), top.scans_more(),
        top.top_steps(round,fs,id,neg), !top.direct(),
    ensures ({
        let (next,trace) = out;
        ordinary_short_ones_forward_out(fs,path,round,visit,original,id,neg,used,next,trace)
    }),
{
    reveal(slots_ones_code);
    reveal(SlotsOnesTrace::past_band);
    let (q644,band) = ordinary_short_ones_band(fs,bytes,path,round,visit,root,first,finish,id,neg,top);
    assert(ordinary_short_ones_kept_prefix(top.code,band.code,540));
    ordinary_short_ones_keep_guard(fs,id,neg,top,band);
    ordinary_short_ones_keep_shifted(fs,round,id,neg,top,band);
    ordinary_short_ones_keep_top(fs,round,id,neg,top,band);
    if !band.band_more() {
        reveal(SlotsOnesTrace::steps);
        reveal(SlotsOnesTrace::remaining);
        return (q644,band);
    }
    ordinary_short_ones_forward_probe(fs,bytes,path,round,visit,root,original,q644,finish,id,neg,used,band)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_ones_forward_top(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, original: int, first: int, finish: int,
    id: usize, neg: usize, used: usize, shifted: SlotsOnesTrace) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        round.entered.active.id == id, visit.call+1 <= original < first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 501,
        path.v[first].callers == round.entered.callers,
        shifted.code.at.len() == 502 && shifted.code.ready.len() == 502,
        shifted.code.at[331] == path.v[original] && shifted.code.at[501] == path.v[first],
        shifted.guard_steps(fs,id,neg), !shifted.code.trial_start_taken(346),
        shifted.shifted_steps(round,fs,id,neg), shifted.scans_more(),
    ensures ({
        let (next,trace) = out;
        ordinary_short_ones_forward_out(fs,path,round,visit,original,id,neg,used,next,trace)
    }),
{
    reveal(SlotsOnesTrace::past_band);
    let (q540,top) = ordinary_short_ones_top(fs,bytes,path,round,visit,root,first,finish,id,neg,used,shifted);
    ordinary_short_ones_kept_from_full_take(shifted.code,top.code,501);
    ordinary_short_ones_keep_guard(fs,id,neg,shifted,top);
    ordinary_short_ones_keep_shifted(fs,round,id,neg,shifted,top);
    if top.direct() {
        reveal(SlotsOnesTrace::steps);
        reveal(SlotsOnesTrace::remaining);
        return (q540,top);
    }
    ordinary_short_ones_forward_band(fs,bytes,path,round,visit,root,original,q540,finish,id,neg,used,top)
}

/// The forward scan reaches the actual first return or the input to SingleScan.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_forward(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize) -> (out: (int, SlotsOnesTrace))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg), visit.on_path(fs,path.v,root,finish,round),
        round.entered.active.id == id, visit.call+1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 331,
        path.v[first].active.slots.len() == 19 && path.v[first].callers == round.entered.callers,
    ensures ({
        let (next, trace) = out;
        ordinary_short_ones_forward_out(fs,path,round,visit,first,id,neg,used,next,trace)
    }),
{
    reveal(SlotsOnesTrace::past_band);
    let v = path.v;
    let limit = visit.back-1;
    ordinary_short_ones_limit(fs,bytes,v,round,visit,root,finish);
    let (q392,guard) = ordinary_short_ones_guard(fs,bytes,path,first,limit,id,neg,used);
    if guard.code.trial_start_taken(346) {
        let (next,trace,_) = ordinary_short_child_ones_trace(fs,bytes,path,round,visit,root,first,finish,id,neg,used);
        assert(trace.code.trial_start_taken(346));
        return (next,trace);
    }
    let (q501,shifted) = ordinary_short_ones_shifted(fs,bytes,path,round,visit,root,q392,finish,id,neg,used,guard);
    assert(ordinary_short_ones_kept_prefix(guard.code,shifted.code,392));
    ordinary_short_ones_keep_guard(fs,id,neg,guard,shifted);
    if !shifted.scans_more() {
        reveal(SlotsOnesTrace::steps);
        reveal(SlotsOnesTrace::remaining);
        return (q501,shifted);
    }
    ordinary_short_ones_forward_top(fs,bytes,path,round,visit,root,first,q501,finish,id,neg,used,shifted)
}

// Insert inside leaf_clock_hard.rs's verus! block with the ordinary short-slot proofs.

#[verifier::spinoff_prover]
proof fn ordinary_short_single_head_code(fs: Seq<Function>, id: usize, neg: usize)
    requires slots_single_code(fs,id,neg),
    ensures id < fs.len(), fs[id as int].code@.len() == 985,
        ({
            let c = fs[id as int].code@;
            &&& c[810].kind == Call(neg) && c[811].kind == If(909)
            &&& c[815].kind == If(819) && c[818].kind == Kind::Else(824)
            &&& c[823].kind == End(None) && c[827].kind == Call(neg)
            &&& c[828].kind == If(832) && c[831].kind == End(None)
            &&& c[835].kind == Call(neg) && c[836].kind == If(840)
            &&& c[839].kind == End(None) && c[843].kind == If(874)
            &&& c[844].kind == Loop && c[874].kind == Loop
        }),
        forall |pc: int| 805 <= pc < 810 || 812 <= pc < 815 || 816 <= pc < 818
            || 819 <= pc < 823 || 824 <= pc < 827 || 829 <= pc < 831
            || 832 <= pc < 835 || 837 <= pc < 839 || 840 <= pc < 843 ==> {
            let kind = (#[trigger] fs[id as int].code@[pc]).kind;
            matches!(kind, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(slots_single_code);
    reveal(single_op);
    let c = fs[id as int].code@;
    let instructions = seq![
        L(Get(10)),L(Get(10)),L(Push(1)),Op(1),Op(7),Call(0),If(909),
        L(Get(10)),L(Push(52224)),Op(7),If(819),L(Get(2)),L(Set(11)),Kind::Else(824),
        L(Get(2)),L(Push(u64::MAX)),Op(9),L(Set(11)),End(None),
        L(Get(10)),L(Push(61440)),Op(7),Call(0),If(832),
        L(Push(u64::MAX)),L(Set(18)),End(None),
        L(Get(10)),L(Push(38400)),Op(7),Call(0),If(840),
        L(Push(u64::MAX)),L(Set(12)),End(None),
        L(Get(10)),L(Push(36864)),Op(7),If(874),Loop,L(Get(13)),L(Get(17)),
        Op(11),If(851),Break(873),End(None),L(Get(13)),L(Get(5)),Op(4),
        L(Set(6)),L(Get(6)),L(Get(11)),Op(7),L(Get(6)),L(Get(2)),Op(1),
        Op(7),If(868),L(Get(0)),L(Get(10)),Op(8),Return,End(None),
        L(Get(13)),L(Push(1)),Op(6),L(Set(13)),End(Some(844)),Kind::Else(908),Loop,
        L(Get(13)),L(Get(17)),Op(11),If(881),Break(907),End(None),L(Get(13)),
        L(Get(5)),Op(4),L(Set(6)),L(Get(6)),L(Get(18)),Op(9),L(Get(11)),
        Op(7),L(Get(6)),L(Get(2)),Op(1),L(Get(12)),Op(9),Op(7),
        If(902),L(Get(0)),L(Get(10)),Op(8),Return,End(None),L(Get(13)),
        L(Push(1)),Op(6),L(Set(13)),End(Some(874)),End(None),Kind::Else(974),
    ];
    assert(SLOTS_SINGLE@ == instructions) by(compute);
    assert forall |pc: int| 805 <= pc < 810 || 812 <= pc < 815 || 816 <= pc < 818
        || 819 <= pc < 823 || 824 <= pc < 827 || 829 <= pc < 831
        || 832 <= pc < 835 || 837 <= pc < 839 || 840 <= pc < 843 implies {
        let kind = (#[trigger] c[pc]).kind;
        matches!(kind, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[pc].kind == instructions[pc-805]);
    }
}

/// Read the setup of SingleScan from the production path at PC805.
/// The taken arm stops at the first loop instruction (PC844 or PC874),
/// supplying the head snapshot for the first SumPart::single_steps visit.
/// The other arm stops at PC909, before the shared easy-mask test.
// Replace ordinary_short_single_head, keeping ordinary_short_single_head_code.
// Insert all helpers below at the same location in leaf_clock_hard's verus!.

spec fn ordinary_short_single_head_table(z: Seq<RowPoint>) -> SumPart {
    SumPart {at: z, ready: Seq::new(z.len(), |p: int| z[p].active.vm)}
}

spec fn ordinary_short_single_head_common_steps(fs: Seq<Function>, id: usize, neg: usize,
    z: Seq<RowPoint>, few: NegCall) -> bool
{
    let code = ordinary_short_single_head_table(z);
    &&& z.len() == 910 && code.steps(fs,id,805,810)
    &&& few.caller == z[810] && few.steps(fs,neg) && few.next == z[811]
    &&& code.trial_start_if(fs,id,811,909)
}

spec fn ordinary_short_single_head_mask_steps(fs: Seq<Function>, id: usize, z: Seq<RowPoint>) -> bool {
    let code = ordinary_short_single_head_table(z);
    &&& z.len() == 910 && code.steps(fs,id,812,815) && code.trial_start_if(fs,id,815,819)
    &&& if code.trial_start_taken(815) {
        code.steps(fs,id,816,818) && string_dispatch(fs,id,z[818],z[824])
    } else {
        code.steps(fs,id,819,823) && string_dispatch(fs,id,z[823],z[824])
    }
}

spec fn ordinary_short_single_head_flag_steps(fs: Seq<Function>, id: usize, neg: usize,
    z: Seq<RowPoint>, flag: NegCall, lo: int) -> bool
{
    let code = ordinary_short_single_head_table(z);
    let test = lo+4;
    &&& z.len() == 910 && code.steps(fs,id,lo,lo+3)
    &&& flag.caller == z[lo+3] && flag.steps(fs,neg) && flag.next == z[test]
    &&& code.trial_start_if(fs,id,test,lo+8)
    &&& code.trial_start_taken(test) ==> {
        code.steps(fs,id,test+1,test+3) && string_dispatch(fs,id,z[test+3],z[lo+8])
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_single_head_common(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, Seq<RowPoint>, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_single_code(fs,id,neg), neg_code(fs,neg),
        id < fs.len(), fs[id as int].code@[909].kind == L(Get(0)),
        0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 805,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
    ensures ({
        let (next,z,few) = out;
        let v = path.v;
        let code = ordinary_short_single_head_table(z);
        let dst = if code.trial_start_taken(811) {812int} else {909int};
        &&& next == first+11 && next <= limit
        &&& dst == 909 ==> next < limit
        &&& ordinary_short_single_head_common_steps(fs,id,neg,z,few)
        &&& z[805] == v[first] && z[dst] == v[next]
        &&& few.caller == v[first+5] && few.next == v[first+10]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == dst
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_single_head_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,805,810);
    let call = first+5;
    assert(v[call].active.kind(fs) == Call(neg) && call < limit);
    let few = ordinary_short_child_not(fs,bytes,path,call,limit,neg);
    few.advance(fs,neg);
    let test = call+5;
    let take = v[test].active.vm.stack.last().value != 0;
    ordinary_short_single_loop_control(fs,bytes,v,test,limit,id,811);
    let next = test+1;
    let dst = if take {812int} else {909int};
    assert(v[next].active.vm.frame.pc == dst);
    if !take {
        assert(v[next].active.kind(fs) == L(Get(0)));
        assert(next < limit);
    }
    let z = Seq::new(910, |p: int| {
        if 805 <= p <= 810 {v[first+p-805]}
        else if p == 811 {v[test]}
        else if p == dst {v[next]}
        else {a}
    });
    let code = ordinary_short_single_head_table(z);
    ordinary_short_shifted_line(fs,v,code,first,id,805,810);
    assert(code.trial_start_taken(811) == take && code.trial_start_if(fs,id,811,909));
    assert(ordinary_short_single_head_common_steps(fs,id,neg,z,few));
    (next,z,few)
}

/// PC815's taken arm reaches Else, its other arm reaches End. Both land at PC824.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_head_mask(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, Seq<RowPoint>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_single_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 812,
    ensures ({
        let (next,z) = out;
        let v = path.v;
        &&& first < next <= limit && ordinary_short_single_head_mask_steps(fs,id,z)
        &&& z[812] == v[first] && z[824] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 824
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_single_head_code(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,812,815);
    let test = first+3;
    let take = v[test].active.vm.stack.last().value != 0;
    ordinary_short_single_loop_control(fs,bytes,v,test,limit,id,815);
    let arm = test+1;
    let (lo,hi) = if take {(816int,818int)} else {(819int,823int)};
    assert(v[arm].active.vm.frame.pc == lo);
    ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,lo,hi);
    let edge = arm+hi-lo;
    ordinary_short_single_loop_control(fs,bytes,v,edge,limit,id,hi);
    let next = edge+1;
    assert(v[next].active.vm.frame.pc == 824);
    let z = Seq::new(910, |p: int| {
        if 812 <= p <= 815 {v[first+p-812]}
        else if lo <= p <= hi {v[arm+p-lo]}
        else if p == 824 {v[next]}
        else {v[first]}
    });
    let code = ordinary_short_single_head_table(z);
    ordinary_short_shifted_line(fs,v,code,first,id,812,815);
    ordinary_short_shifted_line(fs,v,code,arm,id,lo,hi);
    assert(code.trial_start_taken(815) == take && code.trial_start_if(fs,id,815,819));
    assert(string_dispatch(fs,id,z[hi],z[824]));
    assert(ordinary_short_single_head_mask_steps(fs,id,z));
    (next,z)
}

/// The digit and flip projections share the same real not/If/End layout.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_head_flag(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, lo: int) -> (out: (int, Seq<RowPoint>, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_single_code(fs,id,neg), neg_code(fs,neg), lo == 824 || lo == 832,
        0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == lo,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
    ensures ({
        let (next,z,flag) = out;
        let v = path.v;
        &&& first < next <= limit && ordinary_short_single_head_flag_steps(fs,id,neg,z,flag,lo)
        &&& z[lo] == v[first] && z[lo+8] == v[next]
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == lo+8
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_single_head_code(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,lo,lo+3);
    let call = first+3;
    assert(v[call].active.kind(fs) == Call(neg) && call < limit);
    let flag = ordinary_short_child_not(fs,bytes,path,call,limit,neg);
    flag.advance(fs,neg);
    let test = call+5;
    let pc = lo+4;
    let take = v[test].active.vm.stack.last().value != 0;
    ordinary_short_single_loop_control(fs,bytes,v,test,limit,id,pc);
    let arm = test+1;
    let next = if take {
        assert(v[arm].active.vm.frame.pc == pc+1);
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,pc+1,pc+3);
        ordinary_short_single_loop_control(fs,bytes,v,arm+2,limit,id,pc+3);
        arm+3
    } else {
        arm
    };
    assert(v[next].active.vm.frame.pc == lo+8);
    let z = Seq::new(910, |p: int| {
        if lo <= p <= lo+3 {v[first+p-lo]}
        else if p == pc {v[test]}
        else if take && pc+1 <= p <= pc+3 {v[arm+p-pc-1]}
        else if p == lo+8 {v[next]}
        else {v[first]}
    });
    let code = ordinary_short_single_head_table(z);
    ordinary_short_shifted_line(fs,v,code,first,id,lo,lo+3);
    assert(code.trial_start_taken(pc) == take && code.trial_start_if(fs,id,pc,lo+8));
    if take {
        ordinary_short_shifted_line(fs,v,code,arm,id,pc+1,pc+3);
        assert(string_dispatch(fs,id,z[pc+3],z[lo+8]));
    }
    assert(ordinary_short_single_head_flag_steps(fs,id,neg,z,flag,lo));
    (next,z,flag)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_single_head_loop_start(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, Seq<RowPoint>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_single_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 840,
    ensures ({
        let (next,z) = out;
        let v = path.v;
        let c = ordinary_short_single_head_table(z);
        let head = if c.trial_start_taken(843) {844int} else {874int};
        &&& next == first+4 && next < limit && z.len() == 910
        &&& z[840] == v[first] && z[head] == v[next]
        &&& c.steps(fs,id,840,843) && c.trial_start_if(fs,id,843,874)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == head
        &&& v[next].active.kind(fs) == Loop
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_single_head_code(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,840,843);
    let test = first+3;
    let take = v[test].active.vm.stack.last().value != 0;
    ordinary_short_single_loop_control(fs,bytes,v,test,limit,id,843);
    let next = test+1;
    let head = if take {844int} else {874int};
    assert(v[next].active.vm.frame.pc == head && v[next].active.kind(fs) == Loop);
    assert(next < limit);
    let z = Seq::new(910, |p: int| {
        if 840 <= p <= 843 {v[first+p-840]}
        else if p == head {v[next]}
        else {v[first]}
    });
    let code = ordinary_short_single_head_table(z);
    ordinary_short_shifted_line(fs,v,code,first,id,840,843);
    assert(code.trial_start_taken(843) == take && code.trial_start_if(fs,id,843,874));
    (next,z)
}

/// Transfer a scalar range whose row points survive the splice.
proof fn ordinary_short_single_head_copy(fs: Seq<Function>, id: usize,
    from: Seq<RowPoint>, to: Seq<RowPoint>, lo: int, hi: int)
    requires from.len() == 910 && to.len() == 910, 0 <= lo <= hi < 910,
        ordinary_short_single_head_table(from).steps(fs,id,lo,hi),
        forall |p: int| lo <= p <= hi ==> (#[trigger] to[p]) == from[p],
    ensures ordinary_short_single_head_table(to).steps(fs,id,lo,hi),
{
    let src = ordinary_short_single_head_table(from);
    let dst = ordinary_short_single_head_table(to);
    assert forall |p: int| lo <= p <= hi implies (#[trigger] dst.at[p]) == src.at[p] by {
        assert(to[p] == from[p]);
    }
    assert forall |p: int| lo <= p < hi implies (#[trigger] dst.ready[p]) == src.ready[p] by {
        assert(to[p] == from[p]);
    }
    ordinary_short_ones_copy_steps(fs,id,src,dst,lo,hi);
}

#[verifier::spinoff_prover]
proof fn ordinary_short_single_head_copy_flag(fs: Seq<Function>, id: usize, neg: usize,
    from: Seq<RowPoint>, to: Seq<RowPoint>, flag: NegCall, lo: int)
    requires lo == 824 || lo == 832, to.len() == 910,
        ordinary_short_single_head_flag_steps(fs,id,neg,from,flag,lo),
        forall |p: int| lo <= p <= lo+8 ==> (#[trigger] to[p]) == from[p],
    ensures ordinary_short_single_head_flag_steps(fs,id,neg,to,flag,lo),
{
    let test = lo+4;
    let src = ordinary_short_single_head_table(from);
    let dst = ordinary_short_single_head_table(to);
    assert(to[lo+3] == from[lo+3] && to[test] == from[test]);
    assert(to[test+1] == from[test+1] && to[lo+8] == from[lo+8]);
    ordinary_short_single_head_copy(fs,id,from,to,lo,lo+3);
    if src.trial_start_taken(test) {
        ordinary_short_single_head_copy(fs,id,from,to,test+1,test+3);
        assert(to[test+3] == from[test+3]);
    }
    assert(dst.trial_start_if(fs,id,test,lo+8));
}

spec fn ordinary_short_single_head_seed(z: Seq<RowPoint>, few: NegCall) -> SingleScan {
    let code = ordinary_short_single_head_table(z);
    let tail = ClockTailTrace {code, short: few, high: few, holes: few};
    let mixed = MixedScan {code, high: few, zeros: few, visits: Seq::empty(), tail};
    SingleScan {code, few, easy: few, mixed, ones: code, tail,
        digit: few, flip: few, visits: Seq::empty(), hit: false, after: z[805]}
}

/// Bind the false-PC811 setup using the original consumer predicate.
proof fn ordinary_short_single_head_many(fs: Seq<Function>, id: usize, neg: usize,
    z: Seq<RowPoint>, few: NegCall) -> (trace: SingleScan)
    requires ordinary_short_single_head_common_steps(fs,id,neg,z,few),
        !ordinary_short_single_head_table(z).trial_start_taken(811),
    ensures trace.setup_steps(fs,id,neg), trace.code == ordinary_short_single_head_table(z),
        trace.few == few,
{
    reveal(SingleScan::setup_steps);
    ordinary_short_single_head_seed(z,few)
}

/// Assemble the taken-PC811 witnesses separately from replaying the actual edges.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_head_assemble(fs: Seq<Function>, id: usize, neg: usize,
    common: Seq<RowPoint>, mask: Seq<RowPoint>, digit_rows: Seq<RowPoint>,
    flip_rows: Seq<RowPoint>, tail: Seq<RowPoint>, few: NegCall, digit: NegCall, flip: NegCall)
    -> (trace: SingleScan)
    requires ordinary_short_single_head_common_steps(fs,id,neg,common,few),
        ordinary_short_single_head_table(common).trial_start_taken(811),
        ordinary_short_single_head_mask_steps(fs,id,mask),
        ordinary_short_single_head_flag_steps(fs,id,neg,digit_rows,digit,824),
        ordinary_short_single_head_flag_steps(fs,id,neg,flip_rows,flip,832),
        tail.len() == 910, ordinary_short_single_head_table(tail).steps(fs,id,840,843),
        ordinary_short_single_head_table(tail).trial_start_if(fs,id,843,874),
        common[812] == mask[812] && mask[824] == digit_rows[824],
        digit_rows[832] == flip_rows[832] && flip_rows[840] == tail[840],
    ensures trace.setup_steps(fs,id,neg), trace.code.trial_start_taken(811),
        trace.code.at.len() == 910 && trace.code.ready.len() == 910,
        trace.code.at[805] == common[805] && trace.few == few,
        trace.fast() == ordinary_short_single_head_table(tail).trial_start_taken(843),
        trace.code.at[trace.head()] == tail[trace.head()],
        trace.digit.caller == trace.code.at[827] && trace.digit.next == trace.code.at[828],
        trace.flip.caller == trace.code.at[835] && trace.flip.next == trace.code.at[836],
{
    let z = Seq::new(910, |p: int| {
        if p < 812 {common[p]}
        else if p < 824 {mask[p]}
        else if p < 832 {digit_rows[p]}
        else if p < 840 {flip_rows[p]}
        else {tail[p]}
    });
    assert forall |p: int| 805 <= p <= 812 implies (#[trigger] z[p]) == common[p] by {
        if p == 812 { assert(z[p] == mask[p]); }
    }
    assert forall |p: int| 812 <= p <= 824 implies (#[trigger] z[p]) == mask[p] by {
        if p == 824 { assert(z[p] == digit_rows[p]); }
    }
    assert forall |p: int| 824 <= p <= 832 implies (#[trigger] z[p]) == digit_rows[p] by {
        if p == 832 { assert(z[p] == flip_rows[p]); }
    }
    assert forall |p: int| 832 <= p <= 840 implies (#[trigger] z[p]) == flip_rows[p] by {
        if p == 840 { assert(z[p] == tail[p]); }
    }
    assert forall |p: int| 840 <= p < 910 implies (#[trigger] z[p]) == tail[p] by { }
    ordinary_short_single_head_copy(fs,id,common,z,805,810);
    ordinary_short_single_head_copy(fs,id,mask,z,812,815);
    let m = ordinary_short_single_head_table(mask);
    if m.trial_start_taken(815) {
        ordinary_short_single_head_copy(fs,id,mask,z,816,818);
    } else {
        ordinary_short_single_head_copy(fs,id,mask,z,819,823);
    }
    ordinary_short_single_head_copy_flag(fs,id,neg,digit_rows,z,digit,824);
    ordinary_short_single_head_copy_flag(fs,id,neg,flip_rows,z,flip,832);
    ordinary_short_single_head_copy(fs,id,tail,z,840,843);
    let seed = ordinary_short_single_head_seed(z,few);
    let trace = SingleScan {digit,flip,..seed};
    assert(ordinary_short_single_head_common_steps(fs,id,neg,z,few));
    assert(ordinary_short_single_head_mask_steps(fs,id,z));
    assert(trace.code.trial_start_if(fs,id,843,874));
    assert(trace.setup_steps(fs,id,neg)) by { reveal(SingleScan::setup_steps); }
    trace
}

/// Read the setup of SingleScan from the production path at PC805.
/// The taken arm stops at the first loop instruction (PC844 or PC874),
/// supplying the head snapshot for the first SumPart::single_steps visit.
/// The other arm stops at PC909, before the shared easy-mask test.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round),
        slots_single_code(fs,id,neg), accum_code(fs,id,neg), neg_code(fs,neg),
        visit.call+1 <= first < visit.back,
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 805
            &&& a.callers == round.entered.callers
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let a = v[first];
        let z = trace.code.at;
        &&& first < next < visit.back-1 && trace.setup_steps(fs,id,neg)
        &&& z.len() == 910 && trace.code.ready.len() == 910 && z[805] == a
        &&& trace.few.caller == v[first+5] && trace.few.next == v[first+10]
        &&& v[next].active.id == id && v[next].callers == a.callers && v[next].heaps == a.heaps
        &&& if trace.code.trial_start_taken(811) {
            let head = trace.head();
            &&& head == if trace.fast() {844int} else {874int}
            &&& z[head] == v[next] && v[next].active.vm.frame.pc == head
            &&& v[next].active.kind(fs) == Loop
            &&& trace.digit.caller == z[827] && trace.digit.next == z[828]
            &&& trace.flip.caller == z[835] && trace.flip.next == z[836]
        } else {
            &&& next == first+11 && z[909] == v[next]
            &&& v[next].active.vm.frame.pc == 909
        }
    }),
{
    let v = path.v;
    let limit = visit.back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    assert(v[limit].callers.len() == v[first].callers.len());
    assert(v[limit].resume(fs,v[visit.back]));
    assert(matches!(v.index(limit).active.kind(fs), Return | Finish));
    assert(id < fs.len() && fs[id as int].code@[909].kind == L(Get(0))) by { reveal(accum_code); }

    let (target,common,few) = ordinary_short_single_head_common(fs,bytes,path,first,limit,id,neg);
    if !ordinary_short_single_head_table(common).trial_start_taken(811) {
        let trace = ordinary_short_single_head_many(fs,id,neg,common,few);
        return (target,trace);
    }

    let (q824,mask) = ordinary_short_single_head_mask(fs,bytes,path,target,limit,id,neg);
    let (q832,digit_rows,digit) = ordinary_short_single_head_flag(fs,bytes,path,q824,limit,id,neg,824);
    let (q840,flip_rows,flip) = ordinary_short_single_head_flag(fs,bytes,path,q832,limit,id,neg,832);
    let (next,tail) = ordinary_short_single_head_loop_start(fs,bytes,path,q840,limit,id,neg);
    let trace = ordinary_short_single_head_assemble(fs,id,neg,common,mask,digit_rows,flip_rows,tail,few,digit,flip);
    (next,trace)
}

/// The common prefix of many_steps, up to the mixed or accumulating entry.
pub(super) open spec fn ordinary_short_single_many_entry_steps(fs: Seq<Function>, id: usize, neg: usize, trace: SingleScan) -> bool {
    let c = trace.code;
    let z = c.at;
    &&& z.len() > 933 && c.steps(fs,id,909,914)
    &&& trace.easy.caller == z[914] && trace.easy.steps(fs,neg) && trace.easy.next == z[915]
    &&& c.trial_start_if(fs,id,915,933)
}

/// Extend the false-PC811 setup through the actual PC915 edge.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_many_entry(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, prefix: SingleScan) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        accum_code(fs,id,neg), mixed_code(fs,id,neg), neg_code(fs,neg),
        prefix.setup_steps(fs,id,neg), !prefix.code.trial_start_taken(811),
        prefix.code.at.len() == 910 && prefix.code.ready.len() == 910,
        prefix.code.at[909] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 909
            &&& a.callers == round.entered.callers
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let pc = if trace.code.trial_start_taken(915) {916int} else {933int};
        &&& next == first+11 && next < visit.back-1
        &&& trace.code.at.take(910) == prefix.code.at && trace.code.ready.take(910) == prefix.code.ready
        &&& trace == (SingleScan {code: trace.code, easy: trace.easy, ..prefix})
        &&& trace.setup_steps(fs,id,neg) && !trace.code.trial_start_taken(811)
        &&& ordinary_short_single_many_entry_steps(fs,id,neg,trace)
        &&& trace.code.trial_start_taken(915) ==> trace.many_steps(fs,id,neg,round)
        &&& trace.easy.caller == v[first+5] && trace.easy.next == v[first+10]
        &&& trace.code.at[pc] == v[next] && v[next].active.vm.frame.pc == pc
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& v[next].heaps == v[first].heaps
    }),
{
    reveal(accum_code);
    reveal(mixed_code);
    let v = path.v;
    let a = v[first];
    let limit = visit.back-1;
    let c = fs[id as int].code@;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    assert(v[limit].callers.len() == a.callers.len());
    assert(v[limit].resume(fs,v[visit.back]));
    assert(matches!(v.index(limit).active.kind(fs), Return | Finish));

    assert forall |pc: int| 909 <= pc < 914 implies {
        let kind = (#[trigger] c[pc]).kind;
        matches!(kind, Kind::Local(_) | Kind::Op(0..=11))
    } by {}
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,909,914);
    let q914 = first+5;
    assert(v[q914].active.kind(fs) == Call(neg) && q914 < limit);
    let easy = ordinary_short_child_not(fs,bytes,path,q914,limit,neg);
    easy.advance(fs,neg);
    let q915 = q914+5;
    let mixed = v[q915].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q915,limit);
    let next = q915+1;
    let target = if mixed {916int} else {933int};
    assert(SLOTS_ACCUM@[0] == Loop) by(compute);
    assert(v[next].active.id == id && v[next].active.vm.frame.pc == target);
    assert(v[next].active.kind(fs) == if mixed {L(Push(1))} else {Loop});
    assert(next < limit);

    let suffix = Seq::new(74, |i: int| {
        let pc = 910+i;
        if 910 <= pc <= 914 {v[first+pc-909]}
        else if pc == 915 {v[q915]}
        else if pc == target {v[next]}
        else {a}
    });
    let at = prefix.code.at + suffix;
    let ready = prefix.code.ready + Seq::new(74, |i: int| suffix[i].active.vm);
    let code = SumPart {at,ready};
    assert(at.take(910) =~= prefix.code.at && ready.take(910) =~= prefix.code.ready);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 909 <= pc < 914 implies #[trigger] code.edge(fs,id,pc) by {
        assert(ordinary_proper_scalar_edge(fs,v,first,id,909,pc));
        assert(at[pc] == v[first+pc-909] && at[pc+1] == v[first+pc-908]);
    }
    reveal(SingleScan::setup_steps);
    assert forall |pc: int| 805 <= pc < 810 implies #[trigger] code.edge(fs,id,pc) by {
        assert(prefix.code.edge(fs,id,pc));
        assert(at[pc] == prefix.code.at[pc] && at[pc+1] == prefix.code.at[pc+1]);
        assert(ready[pc] == prefix.code.ready[pc]);
    }
    assert(code.steps(fs,id,805,810) && code.trial_start_if(fs,id,811,909));
    let trace = SingleScan {code,easy,..prefix};
    assert(trace.setup_steps(fs,id,neg) && !code.trial_start_taken(811));
    assert(code.steps(fs,id,909,914) && code.trial_start_if(fs,id,915,933));
    assert(code.trial_start_taken(915) == mixed);
    assert(ordinary_short_single_many_entry_steps(fs,id,neg,trace));
    if mixed {
        assert(trace.many_steps(fs,id,neg,round)) by { reveal(SingleScan::many_steps); }
    }
    (next,trace)
}

// Insert inside leaf_clock_hard.rs's verus! block with the ordinary short-slot proofs.
// The input index and prefix come from the taken PC811 arm of ordinary_short_single_head.

#[verifier::spinoff_prover]
proof fn ordinary_short_single_loop_code(fs: Seq<Function>, id: usize, neg: usize, fast: bool)
    requires slots_single_code(fs,id,neg),
    ensures id < fs.len(), fs[id as int].code@.len() == 985,
        ({
            let c = fs[id as int].code@;
            let head = if fast {844int} else {874int};
            let gate = if fast {862int} else {896int};
            &&& c[head].kind == Loop && c[head+4].kind == If((head+7) as usize)
            &&& c[head+5].kind == Break((gate+11) as usize)
            &&& c[gate].kind == If((gate+6) as usize) && c[gate+4].kind == Return
            &&& c[gate+10].kind == End(Some(head as usize))
            &&& c[gate+11].kind == (if fast {Kind::Else(908)} else {End(None)})
            &&& c[908].kind == Kind::Else(974) && c[974].kind == L(Get(14))
        }),
        forall |pc: int| {
            let head = if fast {844int} else {874int};
            let gate = if fast {862int} else {896int};
            (head+1 <= pc < head+4 || head+7 <= pc < gate
                || gate+1 <= pc < gate+4 || gate+6 <= pc < gate+10)
                ==> {
                    let op = (#[trigger] fs[id as int].code@[pc]).kind;
                    matches!(op, Kind::Local(_) | Kind::Op(0..=11))
                }
        },
{
    reveal(slots_single_code);
    reveal(single_op);
    let c = fs[id as int].code@;
    let head = if fast {844int} else {874int};
    let gate = if fast {862int} else {896int};
    let instructions = seq![
        L(Get(10)),L(Get(10)),L(Push(1)),Op(1),Op(7),Call(0),If(909),
        L(Get(10)),L(Push(52224)),Op(7),If(819),L(Get(2)),L(Set(11)),Kind::Else(824),
        L(Get(2)),L(Push(u64::MAX)),Op(9),L(Set(11)),End(None),
        L(Get(10)),L(Push(61440)),Op(7),Call(0),If(832),
        L(Push(u64::MAX)),L(Set(18)),End(None),
        L(Get(10)),L(Push(38400)),Op(7),Call(0),If(840),
        L(Push(u64::MAX)),L(Set(12)),End(None),
        L(Get(10)),L(Push(36864)),Op(7),If(874),Loop,L(Get(13)),L(Get(17)),
        Op(11),If(851),Break(873),End(None),L(Get(13)),L(Get(5)),Op(4),
        L(Set(6)),L(Get(6)),L(Get(11)),Op(7),L(Get(6)),L(Get(2)),Op(1),
        Op(7),If(868),L(Get(0)),L(Get(10)),Op(8),Return,End(None),
        L(Get(13)),L(Push(1)),Op(6),L(Set(13)),End(Some(844)),Kind::Else(908),Loop,
        L(Get(13)),L(Get(17)),Op(11),If(881),Break(907),End(None),L(Get(13)),
        L(Get(5)),Op(4),L(Set(6)),L(Get(6)),L(Get(18)),Op(9),L(Get(11)),
        Op(7),L(Get(6)),L(Get(2)),Op(1),L(Get(12)),Op(9),Op(7),
        If(902),L(Get(0)),L(Get(10)),Op(8),Return,End(None),L(Get(13)),
        L(Push(1)),Op(6),L(Set(13)),End(Some(874)),End(None),Kind::Else(974),
    ];
    assert(SLOTS_SINGLE@ == instructions) by(compute);
    assert forall |pc: int| head+1 <= pc < head+4 || head+7 <= pc < gate
        || gate+1 <= pc < gate+4 || gate+6 <= pc < gate+10
        implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == instructions[pc-805]);
    }
}

/// Read one successful control edge and its decoded successor PC.
proof fn ordinary_short_single_loop_control(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    i: int, limit: int, id: usize, pc: int)
    requires vm_prefix(fs,bytes,v), 0 <= i <= limit < v.len(),
        matches!(v.index(limit).active.kind(fs), Return | Finish),
        id < fs.len(), 0 <= pc < fs[id as int].code@.len(),
        v[i].active.id == id && v[i].active.vm.frame.pc == pc,
        ({
            let op = fs[id as int].code@[pc].kind;
            matches!(op, Loop | If(_) | Break(_) | End(_) | Kind::Else(_))
        }),
    ensures i < limit, string_dispatch(fs,id,v[i],v[i+1]),
        v[i+1].active.id == id && v[i+1].active.vm.frame.pc == crate::control::selected_pc(
            v[i].active.vm.frame.pc,
            crate::procedure::chosen(v[i].active.kind(fs),v[i].active.vm.stack.last().value != 0)),
{
    let kind = v[i].active.kind(fs);
    if matches!(kind, Kind::Else(_)) {
        assert(i < limit);
        RowTrace::launch_vm_step(fs,bytes,v,i);
    } else {
        RowTrace::parse_recover_line_control(fs,bytes,v,i,limit);
    }
    assert(string_dispatch(fs,id,v[i],v[i+1]));
    if kind is If {
        assert(v[i].active.vm.stack.len() > 0);
    }
}

/// Project one visit, stopping at the actual next head, Return, or PC974.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_visit(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, fast: bool) -> (out: (int, SumPart, bool, bool))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_single_code(fs,id,neg),
        0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == (if fast {844int} else {874int}),
    ensures ({
        let (next, part, last, hit) = out;
        let v = path.v;
        let head = if fast {844int} else {874int};
        let gate = if fast {862int} else {896int};
        &&& first < next <= limit && part.at[head] == v[first]
        &&& part.single_steps(fs,id,fast,v[next],last,hit)
        &&& (!last ==> part.single_steps(fs,id,fast,v[next],false,true))
        &&& v[next].active.id == id && v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& if last && hit {
            &&& v[next].active.vm.frame.pc == gate+4 && v[next].active.kind(fs) == Return
        } else {
            &&& !hit && next < limit
            &&& v[next].active.vm.frame.pc == if last {974int} else {head}
        }
    }),
{
    ordinary_short_single_loop_code(fs,id,neg,fast);
    let v = path.v;
    let a = v[first];
    let head = if fast {844int} else {874int};
    let gate = if fast {862int} else {896int};
    ordinary_short_single_loop_control(fs,bytes,v,first,limit,id,head);
    ordinary_proper_scalar_run(fs,bytes,path,first+1,limit,id,head+1,head+4);
    let stop = v[first+4].active.vm.stack.last().value != 0;
    ordinary_short_single_loop_control(fs,bytes,v,first+4,limit,id,head+4);
    let arm = first+5;
    let test = arm+gate-(head+7);
    let (next,last,hit) = if stop {
        assert(v[arm].active.vm.frame.pc == head+5);
        ordinary_short_single_loop_control(fs,bytes,v,arm,limit,id,head+5);
        assert(v[arm+1].active.vm.frame.pc == gate+11);
        ordinary_short_single_loop_control(fs,bytes,v,arm+1,limit,id,gate+11);
        assert(v[arm+2].active.vm.frame.pc == 908);
        ordinary_short_single_loop_control(fs,bytes,v,arm+2,limit,id,908);
        assert(v[arm+3].active.vm.frame.pc == 974 && v[arm+3].active.kind(fs) == L(Get(14)));
        assert(arm+3 < limit);
        (arm+3,true,false)
    } else {
        assert(v[arm].active.vm.frame.pc == head+7);
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,head+7,gate);
        let found = v[test].active.vm.stack.last().value != 0;
        ordinary_short_single_loop_control(fs,bytes,v,test,limit,id,gate);
        if found {
            assert(v[test+1].active.vm.frame.pc == gate+1);
            ordinary_proper_scalar_run(fs,bytes,path,test+1,limit,id,gate+1,gate+4);
            assert(v[test+4].active.kind(fs) == Return);
            (test+4,true,true)
        } else {
            assert(v[test+1].active.vm.frame.pc == gate+6);
            ordinary_proper_scalar_run(fs,bytes,path,test+1,limit,id,gate+6,gate+10);
            ordinary_short_single_loop_control(fs,bytes,v,test+5,limit,id,gate+10);
            assert(v[test+6].active.vm.frame.pc == head && v[test+6].active.kind(fs) == Loop);
            assert(test+6 < limit);
            (test+6,false,false)
        }
    };
    assert(v[next].callers == a.callers && v[next].heaps == a.heaps);
    let at = Seq::new(909, |pc: int| {
        if head <= pc <= head+4 {v[first+pc-head]}
        else if stop && pc == head+5 {v[arm]}
        else if stop && pc == gate+11 {v[arm+1]}
        else if stop && pc == 908 {v[arm+2]}
        else if !stop && head+7 <= pc <= gate {v[arm+pc-head-7]}
        else if hit && gate+1 <= pc <= gate+4 {v[test+pc-gate]}
        else if !stop && !hit && gate+6 <= pc <= gate+10 {v[test+1+pc-gate-6]}
        else {a}
    });
    let part = SumPart {at,ready: Seq::new(909, |pc: int| at[pc].active.vm)};
    reveal(SumPart::edge);
    reveal(SumPart::steps);
    assert forall |pc: int| head+1 <= pc < head+4
        || !stop && head+7 <= pc < gate
        || hit && gate+1 <= pc < gate+4
        || !stop && !hit && gate+6 <= pc < gate+10
        implies #[trigger] part.edge(fs,id,pc) by {
        let (start, lo) = if pc < head+4 {(first+1,head+1)}
            else if pc < gate {(arm,head+7)}
            else {(test+1,if hit {gate+1} else {gate+6})};
        let i = start+pc-lo;
        assert(ordinary_proper_scalar_edge(fs,v,start,id,lo,pc));
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
    }
    assert(part.steps(fs,id,head+1,head+4) && part.trial_start_taken(head+4) == stop);
    assert(part.trial_start_if(fs,id,head+4,head+7));
    if stop {
        assert(string_dispatch(fs,id,at[head+5],at[gate+11]));
        assert(string_dispatch(fs,id,at[gate+11],at[908]));
        assert(string_dispatch(fs,id,at[908],v[next]));
    } else {
        assert(part.steps(fs,id,head+7,gate) && part.trial_start_taken(gate) == hit);
        assert(part.trial_start_if(fs,id,gate,gate+6));
        if hit {
            assert(part.steps(fs,id,gate+1,gate+4) && at[gate+4] == v[next]);
        } else {
            assert(part.steps(fs,id,gate+6,gate+10) && string_dispatch(fs,id,at[gate+10],v[next]));
        }
    }
    reveal(SumPart::single_steps);
    assert(part.single_steps(fs,id,fast,v[next],last,hit));
    // The original consumer passes the final hit bit to every visit.
    // A back edge satisfies single_steps for either final hit bit.
    assert(!last ==> part.single_steps(fs,id,fast,v[next],false,true));
    (next,part,last,hit)
}

pub(super) open spec fn ordinary_short_single_indexed(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    fast: bool, first: int, next: int, visits: Seq<SumPart>, indices: Seq<int>, hit: bool, j: int) -> bool
{
    let part = visits[j];
    let start = indices[j];
    let stop = indices[j+1];
    let head = if fast {844int} else {874int};
    &&& first <= start < stop <= next
    &&& part.at[head] == v[start]
    &&& part.single_steps(fs,id,fast,v[stop],j+1 == visits.len(),hit)
}

/// The indices are consecutive visit starts, followed by the actual final endpoint.
pub(super) open spec fn ordinary_short_single_visits_on_path(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    fast: bool, first: int, next: int, visits: Seq<SumPart>, indices: Seq<int>, hit: bool) -> bool
{
    &&& visits.len() > 0 && indices.len() == visits.len()+1
    &&& indices[0] == first && indices[visits.len() as int] == next
    &&& forall |j: int| 0 <= j < visits.len() ==>
        #[trigger] ordinary_short_single_indexed(fs,v,id,fast,first,next,visits,indices,hit,j)
}

// Replace ordinary_short_single_loop_path in the existing verus! block.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_loop_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, fast: bool)
    -> (out: (int, Seq<SumPart>, Seq<int>, bool))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_single_code(fs,id,neg),
        0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == (if fast {844int} else {874int}),
    ensures ({
        let (next, visits, indices, hit) = out;
        let v = path.v;
        &&& first < next <= limit
        &&& ordinary_short_single_visits_on_path(fs,v,id,fast,first,next,visits,indices,hit)
        &&& v[next].active.id == id && v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& if hit {
            &&& v[next].active.vm.frame.pc == if fast {866int} else {900int}
            &&& v[next].active.kind(fs) == Return
        } else {
            &&& next < limit && v[next].active.vm.frame.pc == 974
        }
    }),
    decreases limit-first,
{
    let v = path.v;
    let head = if fast {844int} else {874int};
    let (after,part,last,visit_hit) = ordinary_short_single_visit(fs,bytes,path,first,limit,id,neg,fast);
    if last {
        let visits = seq![part];
        let indices = seq![first,after];
        assert forall |j:int| 0 <= j < visits.len() implies
            #[trigger] ordinary_short_single_indexed(fs,v,id,fast,first,after,visits,indices,visit_hit,j) by {}
        assert(ordinary_short_single_visits_on_path(fs,v,id,fast,first,after,visits,indices,visit_hit));
        return (after,visits,indices,visit_hit);
    }

    let (next,rest,rest_indices,hit) = ordinary_short_single_loop_path(fs,bytes,path,after,limit,id,neg,fast);
    let visits = seq![part] + rest;
    let indices = seq![first] + rest_indices;
    assert(rest.len() > 0 && rest_indices.len() == rest.len()+1);
    assert(rest_indices[0] == after && rest_indices[rest.len() as int] == next);
    assert(visits.len() == rest.len()+1 && indices.len() == visits.len()+1);
    let end = visits.len() as int;
    assert(indices[0] == first && indices[end] == rest_indices[end-1]);
    assert(indices[end] == next);

    assert forall |j: int| 0 <= j < visits.len() implies
        #[trigger] ordinary_short_single_indexed(fs,v,id,fast,first,next,visits,indices,hit,j) by {
        let projected = visits[j];
        if j == 0 {
            assert(projected == part && indices[0] == first && indices[1] == after);
            assert(j+1 < visits.len());
            if hit {
                assert(part.single_steps(fs,id,fast,v[after],false,true));
            } else {
                assert(!visit_hit && part.single_steps(fs,id,fast,v[after],false,false));
            }
        } else {
            let k = j-1;
            assert(0 <= k < rest.len() && k+1 == j);
            assert(projected == rest[k]);
            assert(ordinary_short_single_indexed(fs,v,id,fast,after,next,rest,rest_indices,hit,k));
            assert(indices[j] == rest_indices[k] && indices[j+1] == rest_indices[k+1]);
            assert(after <= rest_indices[k] < rest_indices[k+1] <= next);
            assert((j+1 == visits.len()) == (k+1 == rest.len()));
            assert(rest[k].single_steps(fs,id,fast,v[rest_indices[k+1]],k+1 == rest.len(),hit));
        }
        assert(projected.single_steps(fs,id,fast,v[indices[j+1]],j+1 == visits.len(),hit));
        assert(head < projected.at.len()) by { reveal(SumPart::single_steps); }
        if j == 0 {
            assert(projected.at[head] == v[first]);
        } else {
            assert(projected.at[head] == v[rest_indices[j-1]]);
        }
    }
    assert(ordinary_short_single_visits_on_path(fs,v,id,fast,first,next,visits,indices,hit));
    (next,visits,indices,hit)
}

/// Attach the visits to the existing SingleScan. The stop arm leaves the
/// original PC974 snapshot for finish_steps. The hit arm uses round.exit.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_loop(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, prefix: SingleScan) -> (out: (int, SingleScan, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        slots_single_code(fs,id,neg),
        prefix.setup_steps(fs,id,neg), prefix.code.trial_start_taken(811),
        prefix.code.at[prefix.head()] == path.v[first],
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == prefix.head(),
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (next,trace,indices) = out;
        let v = path.v;
        &&& first < next < visit.back
        &&& trace == (SingleScan {visits: trace.visits, hit: trace.hit, after: trace.after, ..prefix})
        &&& trace.setup_steps(fs,id,neg) && trace.code.trial_start_taken(811)
        &&& trace.loop_steps(fs,id,round)
        &&& ordinary_short_single_visits_on_path(fs,v,id,trace.fast(),first,next,trace.visits,indices,trace.hit)
        &&& v[next].active.id == id && v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& if trace.hit {
            &&& next == visit.back-1 && v[next] == round.exit && v[next].resume(fs,v[visit.back])
            &&& v[next].active.vm.frame.pc == if trace.fast() {866int} else {900int}
        } else {
            &&& next < visit.back-1 && trace.after == v[next] && v[next].active.vm.frame.pc == 974
        }
    }),
{
    let v = path.v;
    let limit = visit.back-1;
    let fast = prefix.fast();
    let head = prefix.head();
    assert(head == (if fast {844int} else {874int}));
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    assert(v[limit].resume(fs,v[visit.back]));
    assert(matches!(v.index(limit).active.kind(fs), Return | Finish));
    let (next,visits,indices,hit) = ordinary_short_single_loop_path(fs,bytes,path,first,limit,id,neg,fast);
    if hit {
        if next < limit {
            assert(v[next].callers.len() == v[visit.call+1].callers.len());
            assert(!matches!(v.index(next).active.kind(fs), Return | Finish));
            assert(false);
        }
        assert(next == limit && v[next] == round.exit);
    }
    let trace = SingleScan {visits,hit,after: v[next],..prefix};
    assert(trace.setup_steps(fs,id,neg)) by { reveal(SingleScan::setup_steps); }
    assert(trace.point(0) == trace.code.at[head]) by {
        assert(ordinary_short_single_indexed(fs,v,id,fast,first,next,visits,indices,hit,0));
        assert(visits[0].at[head] == v[indices[0]]);
    }
    reveal(SingleScan::loop_steps);
    assert forall |j: int| 0 <= j < visits.len() implies {
        let last = j+1 == visits.len();
        let end = if last {if hit {round.exit} else {trace.after}} else {trace.point(j+1)};
        (#[trigger] trace.visits[j]).single_steps(fs,id,fast,end,last,hit)
    } by {
        let part = visits[j];
        assert(ordinary_short_single_indexed(fs,v,id,fast,first,next,visits,indices,hit,j));
        assert(part.single_steps(fs,id,fast,v[indices[j+1]],j+1 == visits.len(),hit));
        if j+1 < visits.len() {
            assert(ordinary_short_single_indexed(fs,v,id,fast,first,next,visits,indices,hit,j+1));
            assert(trace.point(j+1) == v[indices[j+1]]);
        } else {
            assert(indices[j+1] == next);
        }
    }
    assert(trace.loop_steps(fs,id,round));
    (next,trace,indices)
}

// Insert inside leaf_clock_hard.rs's verus! block with the ordinary short-slot proofs.
// The false PC915 edge supplies first. The combiner receives PC967 before argument loads.

#[verifier::spinoff_prover]
proof fn ordinary_short_aggregate_loop_code(fs: Seq<Function>, id: usize, neg: usize)
    requires accum_code(fs,id,neg),
    ensures id < fs.len(), fs[id as int].code@.len() == 985,
        ({
            let c = fs[id as int].code@;
            &&& c[933].kind == Loop && c[937].kind == If(940)
            &&& c[938].kind == Break(967) && c[966].kind == End(Some(933))
            &&& c[967].kind == L(Get(0))
        }),
        forall |pc: int| (934 <= pc < 937 || 940 <= pc < 966) ==> {
            let op = (#[trigger] fs[id as int].code@[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(accum_code);
    let c = fs[id as int].code@;
    let instructions = seq![
        Loop,L(Get(13)),L(Get(17)),Op(11),If(940),Break(967),End(None),
        L(Get(13)),L(Get(5)),Op(4),L(Set(6)),L(Get(6)),L(Get(2)),Op(1),
        L(Set(7)),L(Get(6)),L(Get(7)),Op(7),L(Set(11)),L(Get(8)),L(Get(11)),
        Op(8),L(Set(8)),L(Get(9)),L(Get(6)),L(Get(11)),Op(9),Op(8),L(Set(9)),
        L(Get(13)),L(Push(1)),Op(6),L(Set(13)),End(Some(933)),
        L(Get(0)),L(Get(2)),L(Get(8)),L(Get(9)),
    ];
    assert(SLOTS_ACCUM@ == instructions) by(compute);
    assert forall |pc: int| 934 <= pc < 937 || 940 <= pc < 966
        implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == instructions[pc-933]);
    }
}

/// The two lengths count instructions from the actual PC933 snapshot.
pub(super) open spec fn ordinary_short_aggregate_visit_on_path(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    start: int, end: int, part: SumPart, last: bool) -> bool
{
    &&& end == start + if last {6int} else {32int}
    &&& part.at[933] == v[start] && v[start].active.vm.frame.pc == 933
    &&& part.at[937] == v[start+4] && part.trial_start_taken(937) == last
    &&& if last {
        &&& part.at[938] == v[start+5] && v[start+5].active.vm.frame.pc == 938
        &&& v[end].active.vm.frame.pc == 967
    } else {
        &&& part.at[966] == v[start+31] && v[start+31].active.vm.frame.pc == 966
        &&& v[end].active.vm.frame.pc == 933
    }
    &&& part.accum_steps(fs,id,v[end],last)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_aggregate_visit(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart, bool))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        accum_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 933,
    ensures ({
        let (next,part,last) = out;
        let v = path.v;
        &&& first < next < limit
        &&& ordinary_short_aggregate_visit_on_path(fs,v,id,first,next,part,last)
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_aggregate_loop_code(fs,id,neg);
    let v = path.v;
    let a = v[first];
    assert(a.active.kind(fs) == Loop);
    RowTrace::parse_recover_line_control(fs,bytes,v,first,limit);
    assert(string_dispatch(fs,id,a,v[first+1]));
    assert(v[first+1].active.vm.frame.pc == 934);
    ordinary_proper_scalar_run(fs,bytes,path,first+1,limit,id,934,937);
    let test = first+4;
    let arm = test+1;
    assert(v[test].active.kind(fs) == If(940));
    RowTrace::parse_recover_line_control(fs,bytes,v,test,limit);
    let guard = v[test].active.vm.stack;
    assert(guard.len() > 0);
    let last = guard.last().value != 0;
    assert(string_dispatch(fs,id,v[test],v[arm]));
    assert(v[arm].active.vm.frame.pc == if last {938int} else {940int});

    let next = if last {
        assert(v[arm].active.kind(fs) == Break(967));
        RowTrace::parse_recover_line_control(fs,bytes,v,arm,limit);
        assert(string_dispatch(fs,id,v[arm],v[arm+1]));
        assert(v[arm+1].active.vm.frame.pc == 967 && v[arm+1].active.kind(fs) == L(Get(0)));
        assert(arm+1 < limit);
        arm+1
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,940,966);
        let back = arm+26;
        assert(v[back].active.kind(fs) == End(Some(933)));
        RowTrace::parse_recover_line_control(fs,bytes,v,back,limit);
        assert(string_dispatch(fs,id,v[back],v[back+1]));
        assert(v[back+1].active.vm.frame.pc == 933 && v[back+1].active.kind(fs) == Loop);
        assert(back+1 < limit);
        back+1
    };
    assert(v[next].active.id == id && v[next].callers == a.callers && v[next].heaps == a.heaps);

    let at = Seq::new(967, |pc: int| {
        if 933 <= pc <= 937 {v[first+pc-933]}
        else if last && pc == 938 {v[arm]}
        else if !last && 940 <= pc <= 966 {v[arm+pc-940]}
        else {a}
    });
    let part = SumPart {at, ready: Seq::new(967, |pc: int| at[pc].active.vm)};
    reveal(SumPart::edge);
    reveal(SumPart::steps);
    assert forall |pc: int| 934 <= pc < 937 || !last && 940 <= pc < 966
        implies #[trigger] part.edge(fs,id,pc) by {
        let (start,lo) = if pc < 937 {(first+1,934int)} else {(arm,940int)};
        let i = start+pc-lo;
        assert(ordinary_proper_scalar_edge(fs,v,start,id,lo,pc));
        assert(at[pc] == v[i] && at[pc+1] == v[i+1]);
        assert(v[i].active.kind(fs) == fs[id as int].code@[pc].kind);
    }
    assert(at[933] == a && at[934] == v[first+1] && at[937] == v[test]);
    assert(part.steps(fs,id,934,937) && part.trial_start_taken(937) == last);
    if last {
        assert(at[938] == v[arm]);
        assert(string_dispatch(fs,id,at[938],v[next]));
    } else {
        assert(at[940] == v[arm] && at[966] == v[arm+26]);
        assert(part.steps(fs,id,940,966) && string_dispatch(fs,id,at[966],v[next]));
    }
    assert(part.trial_start_if(fs,id,937,940));
    reveal(SumPart::accum_steps);
    assert(part.accum_steps(fs,id,v[next],last));
    (next,part,last)
}

/// Each start follows the previous step. The extra index is the real PC967.
pub(super) open spec fn ordinary_short_aggregate_indexed(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    first: int, next: int, visits: Seq<SumPart>, indices: Seq<int>, j: int) -> bool
{
    let part = visits[j];
    let start = indices[j];
    let end = indices[j+1];
    &&& first <= start < end <= next
    &&& ordinary_short_aggregate_visit_on_path(fs,v,id,start,end,part,j+1 == visits.len())
}

pub(super) open spec fn ordinary_short_aggregate_visits_on_path(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    first: int, next: int, visits: Seq<SumPart>, indices: Seq<int>) -> bool
{
    &&& visits.len() > 0 && indices.len() == visits.len()+1
    &&& indices[0] == first && indices[visits.len() as int] == next
    &&& forall |j: int| 0 <= j < visits.len() ==>
        #[trigger] ordinary_short_aggregate_indexed(fs,v,id,first,next,visits,indices,j)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_aggregate_loop_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, Seq<SumPart>, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        accum_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 933,
    ensures ({
        let (next,visits,indices) = out;
        let v = path.v;
        &&& first < next < limit
        &&& ordinary_short_aggregate_visits_on_path(fs,v,id,first,next,visits,indices)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 967
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
    decreases limit-first,
{
    let v = path.v;
    let (after,part,last) = ordinary_short_aggregate_visit(fs,bytes,path,first,limit,id,neg);
    if last {
        let visits = seq![part];
        let indices = seq![first,after];
        assert forall |j:int| 0 <= j < visits.len() implies
            #[trigger] ordinary_short_aggregate_indexed(fs,v,id,first,after,visits,indices,j) by {}
        assert(ordinary_short_aggregate_visits_on_path(fs,v,id,first,after,visits,indices));
        return (after,visits,indices);
    }

    let (next,rest,rest_indices) = ordinary_short_aggregate_loop_path(fs,bytes,path,after,limit,id,neg);
    let visits = seq![part] + rest;
    let indices = seq![first] + rest_indices;
    let n = rest.len() as int;
    assert(n > 0 && rest_indices.len() == n+1);
    assert(rest_indices[0] == after && rest_indices[n] == next);
    assert(visits.len() == n+1 && indices.len() == n+2);
    assert(indices[0] == first && indices[visits.len() as int] == next);
    assert forall |j: int| 0 <= j < visits.len() implies
        #[trigger] ordinary_short_aggregate_indexed(fs,v,id,first,next,visits,indices,j) by {
        if j == 0 {
            assert(visits[0] == part && indices[0] == first && indices[1] == after);
            assert(1 < visits.len());
        } else {
            assert(visits[j] == rest[j-1]);
            assert(ordinary_short_aggregate_indexed(fs,v,id,after,next,rest,rest_indices,j-1));
            assert(indices[j] == rest_indices[j-1] && indices[j+1] == rest_indices[j]);
            assert(ordinary_short_aggregate_visit_on_path(fs,v,id,
                rest_indices[j-1],rest_indices[j],rest[j-1],j == rest.len()));
        }
    }
    assert(indices[visits.len() as int] == next);
    assert(ordinary_short_aggregate_visits_on_path(fs,v,id,first,next,visits,indices));
    (next,visits,indices)
}

/// Keep the original call and first-return interval established by ShortTrialVisit.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_aggregate_loop(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int, id: usize, neg: usize)
    -> (out: (int, Seq<SumPart>, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        accum_code(fs,id,neg),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 933,
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (next,visits,indices) = out;
        let v = path.v;
        &&& first < next < visit.back-1
        &&& ordinary_short_aggregate_visits_on_path(fs,v,id,first,next,visits,indices)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == 967
        &&& v[next].callers == round.entered.callers && v[next].heaps == v[first].heaps
    }),
{
    let v = path.v;
    let limit = visit.back-1;
    assert(v[limit].resume(fs,v[visit.back]));
    assert(matches!(v.index(limit).active.kind(fs), Return | Finish));
    ordinary_short_aggregate_loop_path(fs,bytes,path,first,limit,id,neg)
}

/// Attach the ordered visits after the existing prefix and the combiner
/// have supplied code.at[933] and code.at[967] from the original path.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_aggregate_steps(fs: Seq<Function>, v: Seq<RowPoint>,
    id: usize, first: int, next: int, trace: SingleScan, indices: Seq<int>)
    requires ordinary_short_aggregate_visits_on_path(fs,v,id,first,next,trace.visits,indices),
        trace.code.at[933] == v[first], trace.code.at[967] == v[next],
    ensures trace.aggregate_steps(fs,id),
{
    let visits = trace.visits;
    assert(visits[0].at[933] == trace.code.at[933]) by {
        assert(ordinary_short_aggregate_indexed(fs,v,id,first,next,visits,indices,0));
        assert(ordinary_short_aggregate_visit_on_path(fs,v,id,indices[0],indices[1],
            visits[0],1 == visits.len()));
    }
    reveal(SingleScan::aggregate_steps);
    assert forall |j: int| 0 <= j < visits.len() implies {
        let last = j+1 == visits.len();
        let end = if last {trace.code.at[967]} else {visits[j+1].at[933]};
        (#[trigger] trace.visits[j]).accum_steps(fs,id,end,last)
    } by {
        let last = j+1 == visits.len();
        assert(ordinary_short_aggregate_indexed(fs,v,id,first,next,visits,indices,j));
        assert(ordinary_short_aggregate_visit_on_path(fs,v,id,indices[j],indices[j+1],visits[j],last));
        if last {
            assert(indices[j+1] == next);
        } else {
            assert(ordinary_short_aggregate_indexed(fs,v,id,first,next,visits,indices,j+1));
            assert(ordinary_short_aggregate_visit_on_path(fs,v,id,indices[j+1],indices[j+2],
                visits[j+1],j+2 == visits.len()));
            assert(visits[j+1].at[933] == v[indices[j+1]]);
        }
    }
}

// Insert in leaf_clock_hard.rs's verus! block with the other ordinary short-slot proofs.
// Uses ordinary_short_ones_finish_flag and ordinary_short_clock_tail_call.

spec fn single_tail_scalar_kind(op: Kind) -> bool {
    matches!(op, Kind::Local(_) | Kind::Op(0..=11))
}

#[verifier::spinoff_prover]
proof fn ordinary_short_clock_ones_code(fs: Seq<Function>, id: usize, neg: usize)
    requires accum_code(fs,id,neg),
    ensures ({
        let t = accum_id(fs,id);
        let f = fs[t as int];
        let c = f.code@;
        &&& t < fs.len() && f.slots == 5 && c.len() == 33
        &&& c[7].kind == If(13) && c[12].kind == End(None)
        &&& c[14].kind == If(20) && c[19].kind == End(None)
        &&& c[25].kind == If(31) && c[30].kind == End(None) && c[32].kind == Finish
        &&& forall |pc: int| 0 <= pc < 7 || 8 <= pc < 12 || pc == 13 || 15 <= pc < 19
            || 20 <= pc < 25 || 26 <= pc < 30 || pc == 31 ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    reveal(accum_code);
    assert(CLOCK_ONES@[7] == If(13) && CLOCK_ONES@[12] == End(None)) by (compute);
    assert(CLOCK_ONES@[14] == If(20) && CLOCK_ONES@[19] == End(None)) by (compute);
    assert(CLOCK_ONES@[25] == If(31) && CLOCK_ONES@[30] == End(None)) by (compute);
    assert(single_tail_scalar_kind(CLOCK_ONES@[0]) && single_tail_scalar_kind(CLOCK_ONES@[1])
        && single_tail_scalar_kind(CLOCK_ONES@[2]) && single_tail_scalar_kind(CLOCK_ONES@[3])
        && single_tail_scalar_kind(CLOCK_ONES@[4]) && single_tail_scalar_kind(CLOCK_ONES@[5])
        && single_tail_scalar_kind(CLOCK_ONES@[6])) by (compute);
    assert(single_tail_scalar_kind(CLOCK_ONES@[8]) && single_tail_scalar_kind(CLOCK_ONES@[9])
        && single_tail_scalar_kind(CLOCK_ONES@[10]) && single_tail_scalar_kind(CLOCK_ONES@[11])) by (compute);
    assert(single_tail_scalar_kind(CLOCK_ONES@[13])) by (compute);
    assert(single_tail_scalar_kind(CLOCK_ONES@[15]) && single_tail_scalar_kind(CLOCK_ONES@[16])
        && single_tail_scalar_kind(CLOCK_ONES@[17]) && single_tail_scalar_kind(CLOCK_ONES@[18])) by (compute);
    assert(single_tail_scalar_kind(CLOCK_ONES@[20]) && single_tail_scalar_kind(CLOCK_ONES@[21])
        && single_tail_scalar_kind(CLOCK_ONES@[22]) && single_tail_scalar_kind(CLOCK_ONES@[23])
        && single_tail_scalar_kind(CLOCK_ONES@[24])) by (compute);
    assert(single_tail_scalar_kind(CLOCK_ONES@[26]) && single_tail_scalar_kind(CLOCK_ONES@[27])
        && single_tail_scalar_kind(CLOCK_ONES@[28]) && single_tail_scalar_kind(CLOCK_ONES@[29])) by (compute);
    assert(single_tail_scalar_kind(CLOCK_ONES@[31])) by (compute);
    let c = fs[accum_id(fs,id) as int].code@;
    assert forall |pc: int| 0 <= pc < 7 || 8 <= pc < 12 || pc == 13 || 15 <= pc < 19
        || 20 <= pc < 25 || 26 <= pc < 30 || pc == 31 implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == CLOCK_ONES@[pc]);
        assert(single_tail_scalar_kind(CLOCK_ONES@[pc]));
    }
}

/// The combined table keeps the exact ordinary conditional evidence.
proof fn ordinary_short_clock_ones_copy_flag(fs: Seq<Function>, t: usize,
    from: SumPart, to: SumPart, p: int)
    requires 0 <= p && p+6 < to.at.len() && p+6 <= to.ready.len(),
        ordinary_short_early_flag_steps(fs,t,from,p),
        forall |pc: int| p <= pc <= p+6 ==> (#[trigger] to.at[pc]) == from.at[pc],
        forall |pc: int| p+1 <= pc < p+5 ==> (#[trigger] to.ready[pc]) == from.ready[pc],
    ensures to.ones_flag_steps(fs,t,p),
{
    assert(to.trial_start_taken(p) == from.trial_start_taken(p));
    if to.trial_start_taken(p) {
        ordinary_short_ones_copy_steps(fs,t,from,to,p+1,p+5);
    }
}

// GeneralPrefix and SingleScan clock_ones calls.
/// Project clock_ones from any actual caller of the checked accumulator.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_ones_call_at(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, call: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        accum_code(fs,id,neg), 0 <= call < limit < path.v.len(),
        path.v[call].active.id < fs.len(),
        path.v[call].active.vm.frame.pc < fs[path.v[call].active.id as int].code@.len(),
        path.v[call].active.kind(fs) == Call(accum_id(fs,id)),
        path.v[limit].callers.len() <= path.v[call].callers.len(),
    ensures ({
        let (back, code) = out;
        let v = path.v;
        let t = accum_id(fs,id);
        let y = code.at;
        &&& call+1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& y[0] == v[call+1] && v[call].call(fs,y[0])
        &&& y[0].active.id == t && y[0].active.vm.frame.pc == 0 && y[0].active.slots.len() == 5
        &&& code.ones_steps(fs,t)
        &&& y[32] == v[back-1] && y[32].active.id == t && y[32].active.vm.frame.pc == 32
        &&& y[32].active.kind(fs) == Finish
        &&& y[32].callers == y[0].callers && y[32].heaps == y[0].heaps
        &&& y[32].resume(fs,v[back])
        &&& v[back].active.id == v[call].active.id
        &&& v[back].active.vm.frame.pc == v[call].active.vm.frame.pc+1
        &&& v[back].active.slots == v[call].active.slots
        &&& v[back].callers == v[call].callers && v[back].heaps == v[call].heaps
    }),
{
    reveal(accum_code);
    ordinary_short_clock_ones_code(fs,id,neg);
    let v = path.v;
    let t = accum_id(fs,id);
    assert(fs[v[call].active.id as int].code@.len() <= usize::MAX);
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    let start = call+1;
    let last = back-1;
    assert(v[call].call(fs,v[start]));
    assert(v[start].active.id == t && v[start].active.vm.frame.pc == 0);
    assert(v[start].active.slots.len() == 5);
    assert(matches!(v.index(last).active.kind(fs), Kind::Return | Kind::Finish));

    let (q13,a) = ordinary_short_ones_finish_flag(fs,bytes,path,start,last,t,0,7,13);
    let (q20,b) = ordinary_short_ones_finish_flag(fs,bytes,path,q13,last,t,13,14,20);
    let (q31,c) = ordinary_short_ones_finish_flag(fs,bytes,path,q20,last,t,20,25,31);
    ordinary_proper_scalar_run(fs,bytes,path,q31,last,t,31,32);
    let q32 = q31+1;
    assert(v[q32].active.kind(fs) == Finish);
    assert(v[q32].callers == v[start].callers && v[q32].heaps == v[start].heaps);
    assert(q32 == last) by {
        if q32 < last {
            assert(v[q32].callers.len() == v[call].callers.len()+1);
            assert(!matches!(v.index(q32).active.kind(fs), Kind::Return | Kind::Finish));
        }
    }

    let at = Seq::new(33, |pc: int| {
        if pc <= 13 {a.at[pc]}
        else if pc <= 20 {b.at[pc]}
        else if pc <= 31 {c.at[pc]}
        else {v[q32]}
    });
    let code = SumPart {at, ready: Seq::new(33, |pc: int| at[pc].active.vm)};
    assert(at[13] == b.at[13] && at[20] == c.at[20]);
    ordinary_short_ones_copy_steps(fs,t,a,code,0,7);
    ordinary_short_ones_copy_steps(fs,t,b,code,13,14);
    ordinary_short_ones_copy_steps(fs,t,c,code,20,25);
    ordinary_short_clock_ones_copy_flag(fs,t,a,code,7);
    ordinary_short_clock_ones_copy_flag(fs,t,b,code,14);
    ordinary_short_clock_ones_copy_flag(fs,t,c,code,25);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert(ordinary_proper_scalar_edge(fs,v,q31,t,31,31));
    assert(code.edge(fs,t,31));
    assert(code.steps(fs,t,31,32));
    reveal(SumPart::ones_steps);
    assert(code.ones_steps(fs,t));
    (back,code)
}

/// Original PC971 consumer. Its decoded caller and successor are unchanged.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_clock_ones_call(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, call: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        accum_code(fs,id,neg), 0 <= call < limit < path.v.len(),
        path.v[call].active.id == id && path.v[call].active.vm.frame.pc == 971,
        path.v[call].active.kind(fs) == Call(accum_id(fs,id)),
        path.v[limit].callers.len() <= path.v[call].callers.len(),
    ensures ({
        let (back,code) = out;
        let v = path.v;
        let t = accum_id(fs,id);
        let y = code.at;
        &&& call+1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& y[0] == v[call+1] && v[call].call(fs,y[0])
        &&& y[0].active.id == t && y[0].active.vm.frame.pc == 0 && y[0].active.slots.len() == 5
        &&& code.ones_steps(fs,t)
        &&& y[32] == v[back-1] && y[32].active.id == t && y[32].active.vm.frame.pc == 32
        &&& y[32].active.kind(fs) == Finish
        &&& y[32].callers == y[0].callers && y[32].heaps == y[0].heaps
        &&& y[32].resume(fs,v[back])
        &&& v[back].active.id == id && v[back].active.vm.frame.pc == 972
        &&& v[back].active.slots == v[call].active.slots
        &&& v[back].callers == v[call].callers && v[back].heaps == v[call].heaps
    }),
{
    reveal(accum_code);
    ordinary_clock_ones_call_at(fs,bytes,path,call,limit,id,neg)
}

/// From the last accumulation Break target, splice the real clock_ones result.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_combine(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int,
    finish: int, id: usize, neg: usize, prefix: SingleScan) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        accum_code(fs,id,neg), slots_single_code(fs,id,neg),
        prefix.code.at.len() > 967 && prefix.code.ready.len() > 967,
        prefix.code.at[967] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 967 && a.active.slots.len() == 19
            &&& a.callers == round.entered.callers
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let c = trace.code;
        &&& first < next < visit.back-1 && c.at.len() == 985 && c.ready.len() == 985
        &&& c.at.take(968) == prefix.code.at.take(968)
        &&& c.ready.take(968) == prefix.code.ready.take(968)
        &&& trace == (SingleScan {code: c, ones: trace.ones, ..prefix})
        &&& c.at[967] == v[first] && c.at[971] == v[first+4] && c.at[972] == v[next-2]
        &&& trace.ones.at[0] == v[first+5] && trace.ones.at[32] == v[next-3]
        &&& c.at[974] == v[next] && v[next].active.id == id && v[next].active.vm.frame.pc == 974
        &&& v[next].active.slots.len() == 19
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& trace.combine_steps(fs,id)
        &&& v[first].active.vm.fuel <= v[next].active.vm.fuel+59
    }),
{
    reveal(accum_code);
    reveal(slots_single_code);
    let v = path.v;
    let last = visit.back-1;
    let c = fs[id as int].code@;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    assert(v[last].callers.len() == v[first].callers.len());
    assert(v[last].resume(fs,v[visit.back]));
    assert(matches!(v.index(last).active.kind(fs), Return | Finish));

    assert(SLOTS_ACCUM@[34] == L(Get(0)) && SLOTS_ACCUM@[35] == L(Get(2))
        && SLOTS_ACCUM@[36] == L(Get(8)) && SLOTS_ACCUM@[37] == L(Get(9))) by (compute);
    assert forall |pc: int| 967 <= pc < 971 || pc == 972 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        if pc < 971 {
            assert(c[pc].kind == SLOTS_ACCUM@[pc-933]);
        }
    }
    ordinary_proper_scalar_run(fs,bytes,path,first,last,id,967,971);
    let call = first+4;
    assert(v[call].active.kind(fs) == Call(accum_id(fs,id)) && call < last);
    let (back,ones) = ordinary_short_clock_ones_call(fs,bytes,path,call,last,id,neg);
    ordinary_proper_scalar_run(fs,bytes,path,back,last,id,972,973);
    let end = back+1;
    RowTrace::parse_recover_line_control(fs,bytes,v,end,last);
    let next = end+1;
    assert(string_dispatch(fs,id,v[end],v[next]));
    assert(v[next].active.vm.frame.pc == 974);
    assert(v[next].active.kind(fs) == L(Get(14)) && next < last);

    let at = Seq::new(985, |pc: int| {
        if pc <= 967 {prefix.code.at[pc]}
        else if 968 <= pc <= 971 {v[first+pc-967]}
        else if 972 <= pc <= 974 {v[back+pc-972]}
        else if pc < prefix.code.at.len() {prefix.code.at[pc]}
        else {v[first]}
    });
    let code = SumPart {at, ready: Seq::new(985, |pc: int| {
        if pc <= 967 {prefix.code.ready[pc]}
        else if pc <= 974 {at[pc].active.vm}
        else if pc < prefix.code.ready.len() {prefix.code.ready[pc]}
        else {at[pc].active.vm}
    })};
    assert(code.at.take(968) =~= prefix.code.at.take(968));
    assert(code.ready.take(968) =~= prefix.code.ready.take(968));
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 967 <= pc < 971 implies #[trigger] code.edge(fs,id,pc) by {
        assert(ordinary_proper_scalar_edge(fs,v,first,id,967,pc));
    }
    assert(ordinary_proper_scalar_edge(fs,v,back,id,972,972));
    assert(code.edge(fs,id,972));
    let trace = SingleScan {code,ones,..prefix};
    reveal(SingleScan::combine_steps);
    assert(trace.combine_steps(fs,id));
    trace.combine(fs,id,neg);
    (next,trace)
}

/// Finish either the accumulation branch or an ordinary single scan at PC974.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_finish(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int,
    finish: int, id: usize, neg: usize, prefix: SingleScan) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        slots_single_code(fs,id,neg), accum_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg),
        prefix.code.at.len() > 974 && prefix.code.ready.len() > 974,
        prefix.code.at[974] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 974 && a.active.slots.len() == 19
            &&& a.callers == round.entered.callers
        }),
    ensures ({
        let (next, trace) = out;
        let v = path.v;
        let c = trace.code;
        &&& first < next && next == visit.back-1 && round.exit == v[next]
        &&& round.exit.resume(fs,v[visit.back])
        &&& c.at.len() == 985 && c.ready.len() == 985 && c.at[974] == v[first]
        &&& c.at.take(975) == prefix.code.at.take(975)
        &&& c.ready.take(975) == prefix.code.ready.take(975)
        &&& trace == (SingleScan {code: c, tail: trace.tail, ..prefix})
        &&& v[next].active.id == id && v[next].callers == v[first].callers
        &&& v[next].heaps == v[first].heaps
        &&& (if c.trial_start_taken(975) {
            &&& c.at[980] == v[first+6] && c.at[981] == v[next]
            &&& trace.tail.code.at[0] == v[first+7] && trace.tail.code.at[63] == v[next-1]
            &&& v[next].active.vm.frame.pc == 981 && v[next].active.kind(fs) == Return
        } else {
            &&& next == first+3 && c.at[983] == v[first+2] && c.at[984] == v[next]
            &&& v[next].active.vm.frame.pc == 984 && v[next].active.kind(fs) == Finish
        })
        &&& trace.finish_steps(fs,id,neg,round)
        &&& v[first].active.vm.fuel <= v[next].active.vm.fuel+136
        &&& (prefix.combine_steps(fs,id) ==> trace.combine_steps(fs,id))
    }),
{
    reveal(slots_single_code);
    reveal(accum_code);
    reveal(slots_top_code);
    let v = path.v;
    let last = visit.back-1;
    let c = fs[id as int].code@;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    assert(v[last].callers.len() == v[first].callers.len());
    assert(v[last].resume(fs,v[visit.back]));
    assert(matches!(v.index(last).active.kind(fs), Return | Finish));

    ordinary_proper_scalar_run(fs,bytes,path,first,last,id,974,975);
    let branch = first+1;
    let take = v[branch].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,branch,last);
    let arm = branch+1;
    assert(string_dispatch(fs,id,v[branch],v[arm]));
    if take {
        assert(v[branch].active.vm.stack.len() > 0);
    }
    assert(v[arm].active.vm.frame.pc == if take {976int} else {983int});

    let mut tail = prefix.tail;
    let next = if take {
        assert forall |pc: int| 976 <= pc < 980 implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {}
        ordinary_proper_scalar_run(fs,bytes,path,arm,last,id,976,980);
        let call = arm+4;
        let t = tail_id(fs,id);
        assert(v[call].active.kind(fs) == Call(t) && call < last);
        let (back, projected) = ordinary_short_clock_tail_call(fs,bytes,path,call,last,t,neg);
        tail = projected;
        assert(v[back].active.kind(fs) == Return);
        back
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,arm,last,id,983,984);
        assert(ordinary_proper_scalar_edge(fs,v,arm,id,983,983));
        assert(string_local(fs,id,v[arm],v[arm+1]));
        assert(v[arm+1].active.kind(fs) == Finish);
        arm+1
    };
    assert(v[next].callers == v[first].callers && v[next].heaps == v[first].heaps);
    assert(next == last) by {
        if next < last {
            assert(v[next].callers.len() == v[visit.call+1].callers.len());
            assert(!matches!(v.index(next).active.kind(fs), Kind::Return | Kind::Finish));
        }
    }

    let at = Seq::new(985, |pc: int| {
        if pc <= 974 {prefix.code.at[pc]}
        else if pc == 975 {v[branch]}
        else if take && 976 <= pc <= 980 {v[arm+pc-976]}
        else if take && pc == 981 {v[next]}
        else if !take && pc == 983 {v[arm]}
        else if !take && pc == 984 {v[next]}
        else {v[first]}
    });
    let code = SumPart {at, ready: Seq::new(985, |pc: int| {
        if pc <= 974 {prefix.code.ready[pc]} else {at[pc].active.vm}
    })};
    assert(code.at.take(975) =~= prefix.code.at.take(975));
    assert(code.ready.take(975) =~= prefix.code.ready.take(975));
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert(ordinary_proper_scalar_edge(fs,v,first,id,974,974));
    assert(code.edge(fs,id,974));
    assert(code.trial_start_taken(975) == take && code.trial_start_if(fs,id,975,983));
    let trace = SingleScan {code,tail,..prefix};
    if take {
        assert forall |pc: int| 976 <= pc < 980 implies #[trigger] code.edge(fs,id,pc) by {
            assert(ordinary_proper_scalar_edge(fs,v,arm,id,976,pc));
        }
        assert(trace.tail.after_steps(code,fs,id,neg,round));
    } else {
        assert(string_local(fs,id,at[983],round.exit));
    }
    assert(trace.finish_steps(fs,id,neg,round));
    trace.finish(fs,id,neg,round);

    if prefix.combine_steps(fs,id) {
        reveal(SingleScan::combine_steps);
        ordinary_short_ones_copy_steps(fs,id,prefix.code,code,967,971);
        ordinary_short_ones_copy_steps(fs,id,prefix.code,code,972,973);
        assert(trace.combine_steps(fs,id));
    }
    (next,trace)
}

// Insert inside leaf_clock_hard.rs's verus! block.

pub(super) open spec fn ordinary_short_mixed_parent_steps(fs: Seq<Function>, id: usize, code: SumPart,
    entry: RowPoint, child_exit: RowPoint, round: TrialDispatch) -> bool
{
    let z = code.at;
    &&& z.len() > 931
    &&& code.steps(fs,id,916,919) && code.trial_start_if(fs,id,919,923)
    &&& !code.trial_start_taken(919) && code.steps(fs,id,923,930)
    &&& z[930].call(fs,entry) && entry.active.id == mixed_id(fs,id)
    &&& child_exit.callers == entry.callers
    &&& child_exit.resume(fs,round.exit) && z[931] == round.exit
}

/// Read the branch at the actual PC919. Its true arm would execute the
/// diagnostic at PC921 before the enclosing frame could return.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_gate(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    q919: int, limit: int, id: usize, neg: usize)
    requires vm_prefix(fs,bytes,v), mixed_code(fs,id,neg), 0 <= q919 <= limit < v.len(),
        v[q919].active.id == id, v[q919].active.vm.frame.pc == 919,
        matches!(v.index(limit).active.kind(fs), Return | Finish),
    ensures q919+1 < limit, v[q919].active.vm.stack.last().value == 0,
        v[q919+1].active.vm.frame.pc == 923, string_dispatch(fs,id,v[q919],v[q919+1]),
{
    reveal(mixed_code);
    RowTrace::parse_recover_line_control(fs,bytes,v,q919,limit);
    assert(v[q919].active.vm.stack.len() > 0);
    if v[q919].active.vm.stack.last().value != 0 {
        let q920 = q919+1;
        assert(v[q920].active.vm.frame.pc == 920);
        assert(v[q920].active.kind(fs) is Text && q920 < limit);
        RowTrace::launch_vm_step(fs,bytes,v,q920);
        v[q920].launch_vm_data(fs,bytes,v[q920+1]);
        let q921 = q920+1;
        assert(v[q921].active.kind(fs) == Op(23) && q921 < limit);
        vm_project(fs,bytes,v,limit as nat);
        assert(v[q921].active.kind(fs) != Op(23));
    }
    assert(v[q919+1].active.vm.frame.pc == 923);
    assert(v[q919+1].active.kind(fs) == L(Get(0)));
}

/// Attach the PC930 call and its first resume to the PC916 arm of this visit.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_parent(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, prefix: SumPart) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        mixed_code(fs,id,neg),
        932 <= prefix.at.len() <= 985, prefix.ready.len() == prefix.at.len(),
        prefix.at[916] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 916
            &&& a.active.slots.len() == 19 && a.callers == round.entered.callers
        }),
    ensures ({
        let (call, code) = out;
        let v = path.v;
        let back = visit.back-1;
        let e = v[call+1];
        let l = v[first].active.slots;
        &&& call == first+11 && call+1 < back && back < v.len()
        &&& code.at.len() == 985 && code.ready.len() == 985
        &&& code.at[916] == v[first] && code.at[919] == v[first+3]
        &&& code.at[923] == v[first+4] && code.at[930] == v[call]
        &&& forall |pc: int| 0 <= pc < prefix.at.len()
            && !(916 <= pc <= 919 || 923 <= pc <= 931) ==>
                (#[trigger] code.at[pc]) == prefix.at[pc]
        &&& forall |pc: int| 0 <= pc < prefix.ready.len()
            && !(916 <= pc <= 919 || 923 <= pc <= 931) ==>
                (#[trigger] code.ready[pc]) == prefix.ready[pc]
        &&& ordinary_short_mixed_parent_steps(fs,id,code,e,v[back-1],round)
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& round.exit == v[back] && round.exit.active.id == id
        &&& round.exit.active.vm.frame.pc == 931
        &&& e.active.vm.frame.pc == 0 && e.active.slots.len() == 13
        &&& e.active.slots.take(7) == seq![l[0],l[1],l[2],l[13],l[17],l[5],l[14]]
        &&& e.active.vm.stack == v[first].active.vm.stack
    }),
{
    reveal(mixed_code);
    let v = path.v;
    let limit = visit.back-1;
    let a = v[first];
    let c = fs[id as int].code@;
    RowTrace::ordinary_first_shallow(fs,bytes,v,visit.call+1);
    assert(v[limit].callers.len() == a.callers.len());
    assert(v[limit].resume(fs,v[visit.back]));
    assert(matches!(v.index(limit).active.kind(fs), Return | Finish));

    assert forall |pc: int| 916 <= pc < 919 || 923 <= pc < 930 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {}
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,916,919);
    let q919 = first+3;
    ordinary_short_mixed_gate(fs,bytes,v,q919,limit,id,neg);
    let q923 = q919+1;
    ordinary_proper_scalar_run(fs,bytes,path,q923,limit,id,923,930);
    let call = q923+7;
    assert(v[call].active.kind(fs) == Call(mixed_id(fs,id)) && call < limit);
    assert(v[call].callers == a.callers);
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    assert(v[back].active.kind(fs) == Return && v[back].callers == a.callers);
    if back < limit {
        assert(visit.call+1 <= back < visit.back-1);
        assert(v[back].callers.len() == v[visit.call+1].callers.len());
        assert(!matches!(v.index(back).active.kind(fs), Return | Finish));
    }
    assert(back == limit);

    let at = Seq::new(985, |pc: int| {
        if 916 <= pc <= 919 {v[first+pc-916]}
        else if 923 <= pc <= 930 {v[q923+pc-923]}
        else if pc == 931 {v[back]}
        else if pc < prefix.at.len() {prefix.at[pc]}
        else {a}
    });
    let ready = Seq::new(985, |pc: int| {
        if 916 <= pc <= 919 || 923 <= pc <= 931 || pc >= prefix.ready.len() {at[pc].active.vm}
        else {prefix.ready[pc]}
    });
    let code = SumPart {at,ready};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 916 <= pc < 919 || 923 <= pc < 930
        implies #[trigger] code.edge(fs,id,pc) by {
        let (start, lo) = if pc < 919 {(first,916int)} else {(q923,923int)};
        assert(ordinary_proper_scalar_edge(fs,v,start,id,lo,pc));
        assert(at[pc] == v[start+pc-lo] && at[pc+1] == v[start+pc-lo+1]);
    }
    assert(code.steps(fs,id,916,919) && code.trial_start_if(fs,id,919,923));
    assert(!code.trial_start_taken(919) && code.steps(fs,id,923,930));

    code.execute(fs,id,916,L(Push(1)));
    code.execute(fs,id,917,L(Get(3)));
    code.execute(fs,id,918,Op(11));
    assert(at[923].active.vm.stack =~= a.active.vm.stack);
    assert(at[923].active.slots == a.active.slots);
    code.execute(fs,id,923,L(Get(0)));
    code.execute(fs,id,924,L(Get(1)));
    code.execute(fs,id,925,L(Get(2)));
    code.execute(fs,id,926,L(Get(13)));
    code.execute(fs,id,927,L(Get(17)));
    code.execute(fs,id,928,L(Get(5)));
    code.execute(fs,id,929,L(Get(14)));
    let l = a.active.slots;
    let args = seq![l[0],l[1],l[2],l[13],l[17],l[5],l[14]];
    assert(at[930].active.vm.stack =~= a.active.vm.stack + args);
    let e = v[call+1];
    assert(v[call].call(fs,e));
    assert(e.active.id == mixed_id(fs,id) && e.active.slots.len() == 13);
    assert(e.active.vm.frame.base == a.active.vm.stack.len());
    assert(e.active.vm.stack =~= a.active.vm.stack);
    assert forall |i: int| 0 <= i < 7 implies e.active.slots.take(7)[i] == args[i] by {
        let base = e.active.vm.frame.base as int;
        assert(e.active.slots[i] == v[call].active.vm.stack[base+i]);
        assert(v[call].active.vm.stack[base+i] == args[i]);
    }
    assert(e.active.slots.take(7) =~= args);
    assert(ordinary_short_mixed_parent_steps(fs,id,code,e,v[back-1],round));
    (call,code)
}

spec fn ordinary_short_mixed_scalar(op: Kind) -> bool {
    matches!(op, Kind::Local(_) | Kind::Op(0..=11))
}

/// Read the straight runs and the four control sites from the checked code.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_head_code(fs: Seq<Function>, id: usize, neg: usize)
    requires mixed_code(fs,id,neg),
    ensures ({
        let t = mixed_id(fs,id);
        let c = fs[t as int].code@;
        &&& t < fs.len() && c.len() == 145
        &&& c[10].kind == Call(neg) && c[20].kind == Call(neg)
        &&& c[12].kind == If(28) && c[21].kind == If(27)
        &&& c[26].kind == End(None) && c[27].kind == End(None) && c[30].kind == Loop
        &&& forall |pc: int| 0 <= pc < 10 || pc == 11 || 13 <= pc < 20
            || 22 <= pc < 26 || 28 <= pc < 30 ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    reveal(mixed_code);
    reveal(mixed_op);
    let c = fs[mixed_id(fs,id) as int].code@;
    assert(CLOCK_MIXED@[12] == If(28) && CLOCK_MIXED@[21] == If(27)
        && CLOCK_MIXED@[26] == End(None) && CLOCK_MIXED@[27] == End(None)
        && CLOCK_MIXED@[30] == Loop) by (compute);
    assert(ordinary_short_mixed_scalar(CLOCK_MIXED@[0])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[1])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[2])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[3])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[4])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[5])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[6])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[7])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[8])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[9])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[11])) by (compute);
    assert(ordinary_short_mixed_scalar(CLOCK_MIXED@[13])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[14])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[15])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[16])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[17])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[18])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[19])) by (compute);
    assert(ordinary_short_mixed_scalar(CLOCK_MIXED@[22])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[23])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[24])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[25])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[28])
        && ordinary_short_mixed_scalar(CLOCK_MIXED@[29])) by (compute);
    assert forall |pc: int| 0 <= pc < 10 || pc == 11 || 13 <= pc < 20
        || 22 <= pc < 26 || 28 <= pc < 30 implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == CLOCK_MIXED@[pc]);
        assert(ordinary_short_mixed_scalar(CLOCK_MIXED@[pc]));
    }
}

/// Project the child through its first loop head, using the two observed
/// flag decisions and the scalar negation calls on the same trace.
#[verifier::spinoff_prover]
proof fn ordinary_short_clock_mixed_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    call: int, back: int, id: usize, neg: usize, prefix: MixedScan) -> (out: (int, MixedScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        mixed_code(fs,id,neg), neg_code(fs,neg), 0 <= call < call+1 < back < path.v.len(),
        ({
            let v = path.v;
            &&& v[call].active.kind(fs) == Call(mixed_id(fs,id))
            &&& v[call].call(fs,v[call+1]) && v[back-1].resume(fs,v[back])
            &&& v[back-1].callers == v[call+1].callers
        }),
    ensures ({
        let (next, m) = out;
        let v = path.v;
        let a = v[call+1];
        let c = m.code;
        &&& call+1 < next < back-1
        &&& m.head_steps(fs,id,neg)
        &&& m.visits == prefix.visits && m.tail == prefix.tail
        &&& c.at.len() == 145 && c.ready.len() == 145
        &&& c.at[0] == a && c.at[30] == v[next]
        &&& c.at[12] == v[call+17]
        &&& c.trial_start_taken(12) ==> c.at[21] == v[call+30]
        &&& v[next].active.id == mixed_id(fs,id) && v[next].active.vm.frame.pc == 30
        &&& v[next].callers == a.callers && v[next].heaps == a.heaps
        &&& forall |pc: int| 31 <= pc < 145 && pc < prefix.code.at.len() ==>
            (#[trigger] c.at[pc]) == prefix.code.at[pc]
        &&& forall |pc: int| 31 <= pc < 145 && pc < prefix.code.ready.len() ==>
            (#[trigger] c.ready[pc]) == prefix.code.ready[pc]
    }),
{
    ordinary_short_mixed_head_code(fs,id,neg);
    let v = path.v;
    let first = call+1;
    let limit = back-1;
    let a = v[first];
    let t = mixed_id(fs,id);
    assert(a.active.id == t && a.active.vm.frame.pc == 0);
    assert(matches!(v.index(limit).active.kind(fs), Return | Finish));

    ordinary_proper_scalar_run(fs,bytes,path,first,limit,t,0,10);
    let q10 = first+10;
    assert(v[q10].active.kind(fs) == Call(neg) && q10 < limit);
    let high = ordinary_short_child_not(fs,bytes,path,q10,limit,neg);
    high.advance(fs,neg);
    let q11 = q10+5;
    ordinary_proper_scalar_run(fs,bytes,path,q11,limit,t,11,12);
    let q12 = q11+1;
    let take12 = v[q12].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q12,limit);
    let q13 = q12+1;
    let (zeros, q21, q27, q28) = if take12 {
        assert(v[q13].active.vm.frame.pc == 13);
        ordinary_proper_scalar_run(fs,bytes,path,q13,limit,t,13,20);
        let q20 = q13+7;
        assert(v[q20].active.kind(fs) == Call(neg) && q20 < limit);
        let zeros = ordinary_short_child_not(fs,bytes,path,q20,limit,neg);
        zeros.advance(fs,neg);
        let q21 = q20+5;
        let q27 = ordinary_short_flag(fs,bytes,path,q21,limit,t,21);
        ordinary_short_ones_flag_heap(fs,v,q21,q27,t,21);
        RowTrace::parse_recover_line_control(fs,bytes,v,q27,limit);
        assert(v[q27+1].active.vm.frame.pc == 28);
        assert(v[q27+1].callers == v[q13].callers && v[q27+1].heaps == v[q13].heaps);
        (zeros,q21,q27,q27+1)
    } else {
        (prefix.zeros,q13,q13,q13)
    };
    assert(v[q28].active.id == t && v[q28].active.vm.frame.pc == 28);
    assert(v[q28].callers == a.callers && v[q28].heaps == a.heaps);
    ordinary_proper_scalar_run(fs,bytes,path,q28,limit,t,28,30);
    let next = q28+2;
    assert(v[next].active.kind(fs) == Loop && next < limit);

    let take21 = take12 && v[q21].active.vm.stack.last().value != 0;
    let at = Seq::new(145, |pc: int| {
        if 0 <= pc <= 10 {v[first+pc]}
        else if 11 <= pc <= 12 {v[q11+pc-11]}
        else if take12 && 13 <= pc <= 20 {v[q13+pc-13]}
        else if take12 && pc == 21 || take21 && 22 <= pc <= 26 {v[q21+pc-21]}
        else if take12 && pc == 27 {v[q27]}
        else if 28 <= pc <= 30 {v[q28+pc-28]}
        else if pc < prefix.code.at.len() {prefix.code.at[pc]}
        else {a}
    });
    let ready = Seq::new(145, |pc: int| {
        if 0 <= pc <= 12 || take12 && (13 <= pc <= 21 || pc == 27)
            || take21 && 22 <= pc <= 26 || 28 <= pc <= 30 || pc >= prefix.code.ready.len() {at[pc].active.vm}
        else {prefix.code.ready[pc]}
    });
    let code = SumPart {at,ready};
    reveal(SumPart::edge);
    reveal(SumPart::steps);
    assert forall |pc: int| 0 <= pc < 10 || pc == 11 || take12 && 13 <= pc < 20
        || take21 && 22 <= pc < 26 || 28 <= pc < 30 implies #[trigger] code.edge(fs,t,pc) by {
        let (start,lo) = if pc < 10 {(first,0int)}
            else if pc == 11 {(q11,11int)}
            else if pc < 20 {(q13,13int)}
            else if pc < 26 {(q21+1,22int)}
            else {(q28,28int)};
        assert(ordinary_proper_scalar_edge(fs,v,start,t,lo,pc));
        assert(at[pc] == v[start+pc-lo] && at[pc+1] == v[start+pc-lo+1]);
    }
    assert(code.steps(fs,t,0,10) && code.steps(fs,t,11,12) && code.steps(fs,t,28,30));
    assert(code.trial_start_taken(12) == take12 && code.trial_start_if(fs,t,12,28));
    if take12 {
        assert(code.steps(fs,t,13,20) && code.trial_start_taken(21) == take21);
        assert(code.ones_flag_steps(fs,t,21) && string_dispatch(fs,t,at[27],at[28]));
    }
    let m = MixedScan {code,high,zeros,..prefix};
    assert(m.head_steps(fs,id,neg)) by { reveal(MixedScan::head_steps); }
    (next,m)
}

/// Preserve the rest of SingleScan while attaching the observed mixed head.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_mixed_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, prefix: SingleScan) -> (out: (int, int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        mixed_code(fs,id,neg), neg_code(fs,neg),
        932 <= prefix.code.at.len() <= 985, prefix.code.ready.len() == prefix.code.at.len(),
        prefix.code.at[916] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 916
            &&& a.active.slots.len() == 19 && a.callers == round.entered.callers
        }),
    ensures ({
        let (call, next, scan) = out;
        let v = path.v;
        let back = visit.back-1;
        let l = v[first].active.slots;
        let m = scan.mixed;
        let entry = m.code.at[0];
        &&& call == first+11 && call+1 < next < back-1 && back < v.len()
        &&& scan == (SingleScan {code: scan.code,mixed: m,..prefix})
        &&& scan.code.at.len() == 985 && scan.code.ready.len() == 985
        &&& scan.code.at.take(916) == prefix.code.at.take(916)
        &&& scan.code.ready.take(916) == prefix.code.ready.take(916)
        &&& scan.code.at[916] == v[first] && scan.code.at[919] == v[first+3]
        &&& scan.code.at[923] == v[first+4] && scan.code.at[930] == v[call]
        &&& ordinary_short_mixed_parent_steps(fs,id,scan.code,entry,v[back-1],round)
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& round.exit == v[back] && round.exit.active.vm.frame.pc == 931
        &&& entry == v[call+1] && entry.active.vm.frame.pc == 0 && entry.active.slots.len() == 13
        &&& entry.active.slots.take(7) == seq![l[0],l[1],l[2],l[13],l[17],l[5],l[14]]
        &&& entry.active.vm.stack == v[first].active.vm.stack
        &&& m.head_steps(fs,id,neg) && m.code.at[30] == v[next] && m.code.at.len() == 145
        &&& m.code.at[12] == v[call+17]
        &&& m.code.trial_start_taken(12) ==> m.code.at[21] == v[call+30]
        &&& v[next].active.id == mixed_id(fs,id) && v[next].active.vm.frame.pc == 30
        &&& v[next].callers == entry.callers && v[next].heaps == entry.heaps
        &&& m.visits == prefix.mixed.visits && m.tail == prefix.mixed.tail
    }),
{
    let (call, code) = ordinary_short_mixed_parent(fs,bytes,path,round,visit,root,first,finish,id,neg,prefix.code);
    reveal(ordinary_short_mixed_parent_steps);
    let (next, mixed) = ordinary_short_clock_mixed_head(fs,bytes,path,call,visit.back-1,id,neg,prefix.mixed);
    assert(code.at.take(916) =~= prefix.code.at.take(916));
    assert(code.ready.take(916) =~= prefix.code.ready.take(916));
    (call,next,SingleScan {code,mixed,..prefix})
}

/// Complete the original mixed_steps once the loop and suffix producer
/// binds its exit to the first return. The optional PC140 call uses the
/// existing ordinary_short_clock_tail_call contract in that suffix.
pub(super) proof fn ordinary_short_single_mixed_bind(fs: Seq<Function>, id: usize, neg: usize,
    round: TrialDispatch, scan: SingleScan, child_exit: RowPoint)
    requires ({
        let m = scan.mixed;
        let e = m.code.at[0];
        &&& ordinary_short_mixed_parent_steps(fs,id,scan.code,e,child_exit,round)
        &&& m.steps(fs,id,neg) && m.exit() == child_exit
        &&& child_exit.active.id == mixed_id(fs,id) && child_exit.heaps == e.heaps
    }),
    ensures scan.mixed_steps(fs,id,neg,round),
{
    reveal(ordinary_short_mixed_parent_steps);
    reveal(SingleScan::mixed_steps);
}

// Insert in leaf_clock_hard.rs's verus! block with the ordinary short-slot proofs.
// Uses ordinary_short_ones_finish_flag and the flag projection and tail call
// from ones-single-tail.part.rs and ones-clock-tail.part.rs.

spec fn mixed_body_scalar_kind(op: Kind) -> bool {
    matches!(op, Kind::Local(_) | Kind::Op(0..=11))
}

#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_body_code(fs: Seq<Function>, id: usize, neg: usize)
    requires mixed_code(fs,id,neg),
    ensures ({
        let t = mixed_id(fs,id);
        let c = fs[t as int].code@;
        &&& t < fs.len() && c.len() == 145
        &&& c[30].kind == Loop && c[34].kind == If(37) && c[35].kind == Break(70)
        &&& c[69].kind == End(Some(30)) && c[70].kind == L(Get(10))
        &&& c[79].kind == If(85) && c[84].kind == End(None)
        &&& c[88].kind == If(94) && c[93].kind == End(None)
        &&& c[99].kind == If(105) && c[104].kind == End(None)
        &&& c[108].kind == If(114) && c[113].kind == End(None)
        &&& c[119].kind == If(125) && c[124].kind == End(None)
        &&& c[128].kind == If(134) && c[133].kind == End(None)
        &&& c[134].kind == L(Get(6)) && c[135].kind == If(143) && c[140].kind == Call(tail_id(fs,id))
        &&& c[141].kind == Return && c[144].kind == Finish
        &&& forall |pc: int| 31 <= pc < 34 || 37 <= pc < 69 || 70 <= pc < 79 || 80 <= pc < 84
            || 85 <= pc < 88 || 89 <= pc < 93 || 94 <= pc < 99 || 100 <= pc < 104
            || 105 <= pc < 108 || 109 <= pc < 113 || 114 <= pc < 119 || 120 <= pc < 124
            || 125 <= pc < 128 || 129 <= pc < 133 || pc == 134 || 136 <= pc < 140 || pc == 143
            ==> {
                let op = (#[trigger] c[pc]).kind;
                matches!(op, Kind::Local(_) | Kind::Op(0..=11))
            }
    }),
{
    reveal(mixed_code);
    reveal(mixed_op);
    assert(CLOCK_MIXED@[30] == Loop && CLOCK_MIXED@[34] == If(37)
        && CLOCK_MIXED@[35] == Break(70) && CLOCK_MIXED@[69] == End(Some(30))) by (compute);
    assert(CLOCK_MIXED@[70] == L(Get(10)) && CLOCK_MIXED@[134] == L(Get(6))) by (compute);
    assert(CLOCK_MIXED@[79] == If(85) && CLOCK_MIXED@[84] == End(None)) by (compute);
    assert(CLOCK_MIXED@[88] == If(94) && CLOCK_MIXED@[93] == End(None)) by (compute);
    assert(CLOCK_MIXED@[99] == If(105) && CLOCK_MIXED@[104] == End(None)) by (compute);
    assert(CLOCK_MIXED@[108] == If(114) && CLOCK_MIXED@[113] == End(None)) by (compute);
    assert(CLOCK_MIXED@[119] == If(125) && CLOCK_MIXED@[124] == End(None)) by (compute);
    assert(CLOCK_MIXED@[128] == If(134) && CLOCK_MIXED@[133] == End(None)) by (compute);
    assert(CLOCK_MIXED@[135] == If(143) && CLOCK_MIXED@[141] == Return) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[31]) && mixed_body_scalar_kind(CLOCK_MIXED@[32])
        && mixed_body_scalar_kind(CLOCK_MIXED@[33])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[37]) && mixed_body_scalar_kind(CLOCK_MIXED@[38])
        && mixed_body_scalar_kind(CLOCK_MIXED@[39]) && mixed_body_scalar_kind(CLOCK_MIXED@[40])
        && mixed_body_scalar_kind(CLOCK_MIXED@[41]) && mixed_body_scalar_kind(CLOCK_MIXED@[42])
        && mixed_body_scalar_kind(CLOCK_MIXED@[43]) && mixed_body_scalar_kind(CLOCK_MIXED@[44])
        && mixed_body_scalar_kind(CLOCK_MIXED@[45]) && mixed_body_scalar_kind(CLOCK_MIXED@[46])
        && mixed_body_scalar_kind(CLOCK_MIXED@[47]) && mixed_body_scalar_kind(CLOCK_MIXED@[48])
        && mixed_body_scalar_kind(CLOCK_MIXED@[49]) && mixed_body_scalar_kind(CLOCK_MIXED@[50])
        && mixed_body_scalar_kind(CLOCK_MIXED@[51]) && mixed_body_scalar_kind(CLOCK_MIXED@[52])
        && mixed_body_scalar_kind(CLOCK_MIXED@[53]) && mixed_body_scalar_kind(CLOCK_MIXED@[54])
        && mixed_body_scalar_kind(CLOCK_MIXED@[55]) && mixed_body_scalar_kind(CLOCK_MIXED@[56])
        && mixed_body_scalar_kind(CLOCK_MIXED@[57]) && mixed_body_scalar_kind(CLOCK_MIXED@[58])
        && mixed_body_scalar_kind(CLOCK_MIXED@[59]) && mixed_body_scalar_kind(CLOCK_MIXED@[60])
        && mixed_body_scalar_kind(CLOCK_MIXED@[61]) && mixed_body_scalar_kind(CLOCK_MIXED@[62])
        && mixed_body_scalar_kind(CLOCK_MIXED@[63]) && mixed_body_scalar_kind(CLOCK_MIXED@[64])
        && mixed_body_scalar_kind(CLOCK_MIXED@[65]) && mixed_body_scalar_kind(CLOCK_MIXED@[66])
        && mixed_body_scalar_kind(CLOCK_MIXED@[67]) && mixed_body_scalar_kind(CLOCK_MIXED@[68])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[70]) && mixed_body_scalar_kind(CLOCK_MIXED@[71])
        && mixed_body_scalar_kind(CLOCK_MIXED@[72]) && mixed_body_scalar_kind(CLOCK_MIXED@[73])
        && mixed_body_scalar_kind(CLOCK_MIXED@[74]) && mixed_body_scalar_kind(CLOCK_MIXED@[75])
        && mixed_body_scalar_kind(CLOCK_MIXED@[76]) && mixed_body_scalar_kind(CLOCK_MIXED@[77])
        && mixed_body_scalar_kind(CLOCK_MIXED@[78])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[80]) && mixed_body_scalar_kind(CLOCK_MIXED@[81])
        && mixed_body_scalar_kind(CLOCK_MIXED@[82]) && mixed_body_scalar_kind(CLOCK_MIXED@[83])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[85]) && mixed_body_scalar_kind(CLOCK_MIXED@[86])
        && mixed_body_scalar_kind(CLOCK_MIXED@[87])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[89]) && mixed_body_scalar_kind(CLOCK_MIXED@[90])
        && mixed_body_scalar_kind(CLOCK_MIXED@[91]) && mixed_body_scalar_kind(CLOCK_MIXED@[92])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[94]) && mixed_body_scalar_kind(CLOCK_MIXED@[95])
        && mixed_body_scalar_kind(CLOCK_MIXED@[96]) && mixed_body_scalar_kind(CLOCK_MIXED@[97])
        && mixed_body_scalar_kind(CLOCK_MIXED@[98])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[100]) && mixed_body_scalar_kind(CLOCK_MIXED@[101])
        && mixed_body_scalar_kind(CLOCK_MIXED@[102]) && mixed_body_scalar_kind(CLOCK_MIXED@[103])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[105]) && mixed_body_scalar_kind(CLOCK_MIXED@[106])
        && mixed_body_scalar_kind(CLOCK_MIXED@[107])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[109]) && mixed_body_scalar_kind(CLOCK_MIXED@[110])
        && mixed_body_scalar_kind(CLOCK_MIXED@[111]) && mixed_body_scalar_kind(CLOCK_MIXED@[112])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[114]) && mixed_body_scalar_kind(CLOCK_MIXED@[115])
        && mixed_body_scalar_kind(CLOCK_MIXED@[116]) && mixed_body_scalar_kind(CLOCK_MIXED@[117])
        && mixed_body_scalar_kind(CLOCK_MIXED@[118])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[120]) && mixed_body_scalar_kind(CLOCK_MIXED@[121])
        && mixed_body_scalar_kind(CLOCK_MIXED@[122]) && mixed_body_scalar_kind(CLOCK_MIXED@[123])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[125]) && mixed_body_scalar_kind(CLOCK_MIXED@[126])
        && mixed_body_scalar_kind(CLOCK_MIXED@[127])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[129]) && mixed_body_scalar_kind(CLOCK_MIXED@[130])
        && mixed_body_scalar_kind(CLOCK_MIXED@[131]) && mixed_body_scalar_kind(CLOCK_MIXED@[132])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[134])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[136]) && mixed_body_scalar_kind(CLOCK_MIXED@[137])
        && mixed_body_scalar_kind(CLOCK_MIXED@[138]) && mixed_body_scalar_kind(CLOCK_MIXED@[139])) by (compute);
    assert(mixed_body_scalar_kind(CLOCK_MIXED@[143])) by (compute);
    let c = fs[mixed_id(fs,id) as int].code@;
    assert forall |pc: int| 31 <= pc < 34 || 37 <= pc < 69 || 70 <= pc < 79 || 80 <= pc < 84
        || 85 <= pc < 88 || 89 <= pc < 93 || 94 <= pc < 99 || 100 <= pc < 104
        || 105 <= pc < 108 || 109 <= pc < 113 || 114 <= pc < 119 || 120 <= pc < 124
        || 125 <= pc < 128 || 129 <= pc < 133 || pc == 134 || 136 <= pc < 140 || pc == 143
        implies {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        } by {
        assert(c[pc].kind == CLOCK_MIXED@[pc]);
        assert(mixed_body_scalar_kind(CLOCK_MIXED@[pc]));
    }
}

/// One actual loop visit. Only the stopping visit reaches PC70.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_visit(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart, bool))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        mixed_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == mixed_id(fs,id) && path.v[first].active.vm.frame.pc == 30,
    ensures ({
        let (next, part, last) = out;
        let v = path.v;
        let t = mixed_id(fs,id);
        &&& first < next < limit && next == first + (if last {6int} else {38int})
        &&& part.at.len() == 70
        &&& part.at[30] == v[first] && part.mix_steps(fs,t,v[next],last)
        &&& v[next].active.id == t && v[next].active.vm.frame.pc == (if last {70int} else {30int})
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_mixed_body_code(fs,id,neg);
    let v = path.v;
    let t = mixed_id(fs,id);
    RowTrace::parse_recover_line_control(fs,bytes,v,first,limit);
    assert(v[first+1].active.vm.frame.pc == 31 && string_dispatch(fs,t,v[first],v[first+1]));
    ordinary_proper_scalar_run(fs,bytes,path,first+1,limit,t,31,34);
    let branch = first+4;
    let last = v[branch].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,branch,limit);
    let arm = branch+1;
    assert(string_dispatch(fs,t,v[branch],v[arm]));
    if last {
        assert(v[branch].active.vm.stack.len() > 0);
    }
    assert(v[arm].active.vm.frame.pc == if last {35int} else {37int});
    let next = if last {
        RowTrace::parse_recover_line_control(fs,bytes,v,arm,limit);
        assert(string_dispatch(fs,t,v[arm],v[arm+1]));
        assert(v[arm+1].active.vm.frame.pc == 70);
        assert(v[arm+1].active.kind(fs) == L(Get(10)));
        arm+1
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,t,37,69);
        let end = arm+32;
        RowTrace::parse_recover_line_control(fs,bytes,v,end,limit);
        assert(string_dispatch(fs,t,v[end],v[end+1]));
        assert(v[end+1].active.vm.frame.pc == 30 && v[end+1].active.kind(fs) == Loop);
        end+1
    };
    assert(next < limit);
    let at = Seq::new(70, |pc: int| {
        if 30 <= pc <= 34 {v[first+pc-30]}
        else if last && pc == 35 {v[arm]}
        else if !last && 37 <= pc <= 69 {v[arm+pc-37]}
        else {v[first]}
    });
    let part = SumPart {at, ready: Seq::new(70, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 31 <= pc < 34 || !last && 37 <= pc < 69
        implies #[trigger] part.edge(fs,t,pc) by {
        if pc < 34 {
            assert(ordinary_proper_scalar_edge(fs,v,first+1,t,31,pc));
        } else {
            assert(ordinary_proper_scalar_edge(fs,v,arm,t,37,pc));
        }
    }
    assert(part.trial_start_taken(34) == last && part.trial_start_if(fs,t,34,37));
    reveal(SumPart::mix_steps);
    assert(part.mix_steps(fs,t,v[next],last));
    (next,part,last)
}

/// Each adjacent index pair names one visit in the original VM trace.
/// One visit binds both of its real path indices and the original loop contract.
pub(super) open spec fn ordinary_short_mixed_indexed(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    first: int, next: int, visits: Seq<SumPart>, indices: Seq<int>, j: int) -> bool
{
    let part = visits[j];
    let start = indices[j];
    let end = indices[j+1];
    &&& first <= start < end <= next
    &&& part.at.len() == 70
    &&& part.at[30] == v[start]
    &&& part.mix_steps(fs,mixed_id(fs,id),v[end],j+1 == visits.len())
}

pub(super) open spec fn ordinary_short_mixed_visits_on_path(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    first: int, next: int, visits: Seq<SumPart>, indices: Seq<int>) -> bool
{
    &&& visits.len() > 0 && indices.len() == visits.len()+1
    &&& indices[0] == first && indices[visits.len() as int] == next
    &&& forall |j: int| 0 <= j < visits.len() ==>
        #[trigger] ordinary_short_mixed_indexed(fs,v,id,first,next,visits,indices,j)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_loop_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, Seq<SumPart>, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        mixed_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == mixed_id(fs,id) && path.v[first].active.vm.frame.pc == 30,
    ensures ({
        let (next, visits, indices) = out;
        let v = path.v;
        &&& first < next < limit && ordinary_short_mixed_visits_on_path(fs,v,id,first,next,visits,indices)
        &&& v[next].active.id == mixed_id(fs,id) && v[next].active.vm.frame.pc == 70
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
    decreases limit-first,
{
    let v = path.v;
    let (after,part,last) = ordinary_short_mixed_visit(fs,bytes,path,first,limit,id,neg);
    if last {
        let visits = seq![part];
        let indices = seq![first,after];
        assert forall |j:int| 0 <= j < visits.len() implies
            #[trigger] ordinary_short_mixed_indexed(fs,v,id,first,after,visits,indices,j) by {}
        assert(ordinary_short_mixed_visits_on_path(fs,v,id,first,after,visits,indices));
        return (after,visits,indices);
    }

    let (next,rest,rest_indices) = ordinary_short_mixed_loop_path(fs,bytes,path,after,limit,id,neg);
    let visits = seq![part] + rest;
    let indices = seq![first] + rest_indices;
    let n = rest.len() as int;
    assert(n > 0 && rest_indices.len() == n+1);
    assert(rest_indices[0] == after && rest_indices[n] == next);
    assert(visits.len() == n+1 && indices.len() == n+2);
    assert(indices[0] == first && indices[visits.len() as int] == next);
    assert forall |j: int| 0 <= j < visits.len() implies
        #[trigger] ordinary_short_mixed_indexed(fs,v,id,first,next,visits,indices,j) by {
        if j == 0 {
            assert(visits[0] == part && indices[0] == first && indices[1] == after);
            assert(part.at.len() == 70);
            assert(part.at[30] == v[first]);
        } else {
            assert(visits[j] == rest[j-1]);
            assert(ordinary_short_mixed_indexed(fs,v,id,after,next,rest,rest_indices,j-1));
            assert(indices[j] == rest_indices[j-1] && indices[j+1] == rest_indices[j]);
            assert(rest[j-1].at.len() == 70);
            assert(rest[j-1].at[30] == v[rest_indices[j-1]]);
            assert(after <= rest_indices[j-1] < rest_indices[j] <= next);
            assert((j+1 == visits.len()) == (j == rest.len()));
            assert(rest[j-1].mix_steps(fs,mixed_id(fs,id),v[rest_indices[j]],j == rest.len()));
        }
    }
    assert(ordinary_short_mixed_visits_on_path(fs,v,id,first,next,visits,indices));
    (next,visits,indices)
}

/// Project one pair of adjacent flag blocks and splice their shared boundary.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_split_pair(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, p: int) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        mixed_code(fs,id,neg), p == 74 || p == 94 || p == 114,
        0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == mixed_id(fs,id) && path.v[first].active.vm.frame.pc == p,
    ensures ({
        let (next,code) = out;
        let v = path.v;
        let t = mixed_id(fs,id);
        &&& first < next <= limit && code.at.len() == p+21
        &&& code.ready == Seq::new((p+21) as nat, |pc: int| code.at[pc].active.vm)
        &&& code.at[p] == v[first] && code.at[p+20] == v[next]
        &&& code.steps(fs,t,p,p+5) && code.ones_flag_steps(fs,t,p+5)
        &&& code.steps(fs,t,p+11,p+14) && code.ones_flag_steps(fs,t,p+14)
        &&& v[next].active.id == t && v[next].active.vm.frame.pc == p+20
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_short_mixed_body_code(fs,id,neg);
    let t = mixed_id(fs,id);
    let (between,low) = ordinary_short_ones_finish_flag(fs,bytes,path,first,limit,t,p,p+5,p+11);
    let (next,high) = ordinary_short_ones_finish_flag(fs,bytes,path,between,limit,t,p+11,p+14,p+20);
    let at = Seq::new((p+21) as nat, |pc: int| if pc <= p+11 {low.at[pc]} else {high.at[pc]});
    let code = SumPart {at, ready: Seq::new((p+21) as nat, |pc: int| at[pc].active.vm)};
    assert(low.at[p+11] == high.at[p+11]);
    ordinary_short_ones_copy_steps(fs,t,low,code,p,p+5);
    ordinary_short_clock_ones_copy_flag(fs,t,low,code,p+5);
    ordinary_short_ones_copy_steps(fs,t,high,code,p+11,p+14);
    ordinary_short_clock_ones_copy_flag(fs,t,high,code,p+14);
    (next,code)
}

/// Extend the mixed head with the actual loop and all three split pairs.
// Insert in leaf_clock_hard's existing verus! block.
// Replace only ordinary_short_mixed_split. Keep split_pair and loop_path.

#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_copy_pair(fs: Seq<Function>, t: usize,
    from: SumPart, to: SumPart, p: int)
    requires 0 <= p && p+20 < to.at.len() && p+20 <= to.ready.len(),
        from.steps(fs,t,p,p+5) && from.ones_flag_steps(fs,t,p+5),
        from.steps(fs,t,p+11,p+14) && from.ones_flag_steps(fs,t,p+14),
        forall |pc: int| p <= pc <= p+20 ==> (#[trigger] to.at[pc]) == from.at[pc],
        forall |pc: int| p <= pc < p+20 ==> (#[trigger] to.ready[pc]) == from.ready[pc],
    ensures to.steps(fs,t,p,p+5) && to.ones_flag_steps(fs,t,p+5),
        to.steps(fs,t,p+11,p+14) && to.ones_flag_steps(fs,t,p+14),
{
    assert(ordinary_short_early_flag_steps(fs,t,from,p+5));
    assert(ordinary_short_early_flag_steps(fs,t,from,p+14));
    ordinary_short_ones_copy_steps(fs,t,from,to,p,p+5);
    ordinary_short_clock_ones_copy_flag(fs,t,from,to,p+5);
    ordinary_short_ones_copy_steps(fs,t,from,to,p+11,p+14);
    ordinary_short_clock_ones_copy_flag(fs,t,from,to,p+14);
}

/// Give the three observed pairs one PC-indexed table.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_splice_pairs(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    q70: int, prefix: MixedScan, visits: Seq<SumPart>,
    first_pair: SumPart, second_pair: SumPart, last_pair: SumPart)
    -> (out: MixedScan)
    requires 0 <= q70 && q70+4 < v.len(),
        prefix.code.at.len() == 145 && prefix.code.ready.len() >= 30,
        first_pair.at.len() == 95 && second_pair.at.len() == 115 && last_pair.at.len() == 135,
        first_pair.ready == Seq::new(95, |pc: int| first_pair.at[pc].active.vm),
        second_pair.ready == Seq::new(115, |pc: int| second_pair.at[pc].active.vm),
        last_pair.ready == Seq::new(135, |pc: int| last_pair.at[pc].active.vm),
        first_pair.at[74] == v[q70+4], first_pair.at[94] == second_pair.at[94],
        second_pair.at[114] == last_pair.at[114],
        ({
            let t = mixed_id(fs,id);
            &&& first_pair.steps(fs,t,74,79) && first_pair.ones_flag_steps(fs,t,79)
            &&& first_pair.steps(fs,t,85,88) && first_pair.ones_flag_steps(fs,t,88)
            &&& second_pair.steps(fs,t,94,99) && second_pair.ones_flag_steps(fs,t,99)
            &&& second_pair.steps(fs,t,105,108) && second_pair.ones_flag_steps(fs,t,108)
            &&& last_pair.steps(fs,t,114,119) && last_pair.ones_flag_steps(fs,t,119)
            &&& last_pair.steps(fs,t,125,128) && last_pair.ones_flag_steps(fs,t,128)
            &&& forall |pc: int| 70 <= pc < 74 ==> #[trigger]
                ordinary_proper_scalar_edge(fs,v,q70,t,70,pc)
        }),
    ensures out == (MixedScan {code:out.code,visits,..prefix}),
        out.code.at.len() == 145 && out.code.ready.len() == 145,
        ordinary_short_ones_kept_prefix(prefix.code,out.code,30),
        out.code.at.take(31) == prefix.code.at.take(31),
        out.code.ready.take(30) == prefix.code.ready.take(30),
        out.code.at[70] == v[q70] && out.code.at[134] == last_pair.at[134],
        out.split_steps(fs,id),
{
    let at = Seq::new(145, |pc: int| {
        if pc <= 30 {prefix.code.at[pc]}
        else if 70 <= pc < 74 {v[q70+pc-70]}
        else if 74 <= pc <= 94 {first_pair.at[pc]}
        else if 94 < pc <= 114 {second_pair.at[pc]}
        else if 114 < pc <= 134 {last_pair.at[pc]}
        else {prefix.code.at[30]}
    });
    let code = SumPart {at, ready: Seq::new(145, |pc: int| {
        if pc < 30 || pc == 30 && pc < prefix.code.ready.len() {prefix.code.ready[pc]}
        else {at[pc].active.vm}
    })};
    let t = mixed_id(fs,id);
    assert(at[94] == second_pair.at[94] && at[114] == last_pair.at[114]);
    ordinary_short_mixed_copy_pair(fs,t,first_pair,code,74);
    ordinary_short_mixed_copy_pair(fs,t,second_pair,code,94);
    ordinary_short_mixed_copy_pair(fs,t,last_pair,code,114);
    ordinary_short_shifted_line(fs,v,code,q70,t,70,74);
    assert(at.take(31) =~= prefix.code.at.take(31));
    assert(code.ready.take(30) =~= prefix.code.ready.take(30));
    let out = MixedScan {code,visits,..prefix};
    assert(out.split_steps(fs,id)) by { reveal(MixedScan::split_steps); }
    out
}

#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_keep_head(fs: Seq<Function>, id: usize, neg: usize,
    before: MixedScan, after: MixedScan)
    requires before.head_steps(fs,id,neg), after.code.at.len() == 145,
        after.high == before.high && after.zeros == before.zeros,
        ordinary_short_ones_kept_prefix(before.code,after.code,30),
    ensures after.head_steps(fs,id,neg),
{
    ordinary_short_ones_prefix_edges(fs,mixed_id(fs,id),before.code,after.code,30);
    reveal(SumPart::steps);
    reveal(MixedScan::head_steps);
    assert(after.head_steps(fs,id,neg));
}

/// Consume the existing visit-index contract, leaving loop recovery unchanged.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_bind_loop(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    first: int, q70: int, trace: MixedScan, indices: Seq<int>)
    requires ordinary_short_mixed_visits_on_path(fs,v,id,first,q70,trace.visits,indices),
        trace.code.at[30] == v[first] && trace.code.at[70] == v[q70],
    ensures trace.loop_steps(fs,id), indices.last() == q70,
{
    let visits = trace.visits;
    let n = visits.len() as int;
    assert(ordinary_short_mixed_indexed(fs,v,id,first,q70,visits,indices,0));
    assert(indices[n] == q70 && visits[0].at[30] == v[first]);
    assert forall |j: int| 0 <= j < n implies {
        let last = j+1 == n;
        let end = if last {trace.code.at[70]} else {visits[j+1].at[30]};
        (#[trigger] visits[j]).mix_steps(fs,mixed_id(fs,id),end,last)
    } by {
        assert(ordinary_short_mixed_indexed(fs,v,id,first,q70,visits,indices,j));
        assert(visits[j].mix_steps(fs,mixed_id(fs,id),v[indices[j+1]],j+1 == n));
        if j+1 < n {
            assert(ordinary_short_mixed_indexed(fs,v,id,first,q70,visits,indices,j+1));
            assert(visits[j+1].at[30] == v[indices[j+1]]);
        }
    }
    reveal(MixedScan::loop_steps);
    assert(trace.loop_steps(fs,id));
}

/// Extend the mixed head with the actual loop and all three split pairs.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_split(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, prefix: MixedScan)
    -> (out: (int, MixedScan, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        mixed_code(fs,id,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        prefix.head_steps(fs,id,neg),
        prefix.code.at[30] == path.v[first],
        path.v[first].active.id == mixed_id(fs,id) && path.v[first].active.vm.frame.pc == 30,
    ensures ({
        let (next,trace,indices) = out;
        let c = trace.code;
        let v = path.v;
        let t = mixed_id(fs,id);
        &&& first < next < limit && c.at.len() == 145 && c.ready.len() == 145
        &&& c.at.take(31) == prefix.code.at.take(31) && c.ready.take(30) == prefix.code.ready.take(30)
        &&& trace == (MixedScan {code: c, visits: trace.visits, ..prefix})
        &&& c.at[30] == v[first] && c.at[134] == v[next]
        &&& v[next].active.id == t && v[next].active.vm.frame.pc == 134
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& trace.head_steps(fs,id,neg) && trace.loop_steps(fs,id) && trace.split_steps(fs,id)
        &&& ordinary_short_mixed_visits_on_path(
            fs,v,id,first,indices.last(),trace.visits,indices)
        &&& first < indices.last() < next && c.at[70] == v[indices.last()]
    }),
{
    ordinary_short_mixed_body_code(fs,id,neg);
    let v = path.v;
    let t = mixed_id(fs,id);
    let (q70,visits,indices) = ordinary_short_mixed_loop_path(fs,bytes,path,first,limit,id,neg);
    ordinary_proper_scalar_run(fs,bytes,path,q70,limit,t,70,74);
    let q74 = q70+4;
    let (q94,first_pair) = ordinary_short_mixed_split_pair(fs,bytes,path,q74,limit,id,neg,74);
    let (q114,second_pair) = ordinary_short_mixed_split_pair(fs,bytes,path,q94,limit,id,neg,94);
    let (next,last_pair) = ordinary_short_mixed_split_pair(fs,bytes,path,q114,limit,id,neg,114);
    assert(v[next].active.kind(fs) == L(Get(6)) && next < limit);
    assert(prefix.code.at.len() == 145 && prefix.code.ready.len() >= 30) by {
        reveal(MixedScan::head_steps);
        reveal(SumPart::steps);
    }
    let trace = ordinary_short_mixed_splice_pairs(
        fs,v,id,q70,prefix,visits,first_pair,second_pair,last_pair);
    ordinary_short_mixed_keep_head(fs,id,neg,prefix,trace);
    ordinary_short_mixed_bind_loop(fs,v,id,first,q70,trace,indices);
    (next,trace,indices)
}

/// Stop at the mixed frame's original Return or Finish, before its outer resume.
/// mixed_entry is the audited PC0 index and limit is the audited first-return
/// snapshot of that same call. Neither entry nor the outer resume is replayed.
// Insert after mixed-split-fix.part.rs in leaf_clock_hard's existing verus! block.
// Replace only ordinary_short_mixed_body. The existing loop producer is unchanged.

/// Project the selected return arm without unfolding the head or loop.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_tail_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, split: MixedScan) -> (out: (int, MixedScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        mixed_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg),
        0 <= first < limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        split.code.at.len() == 145 && split.code.ready.len() == 145,
        split.code.at[134] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == mixed_id(fs,id) && a.active.vm.frame.pc == 134
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (exit,tail_trace) = out;
        let v = path.v;
        let c = tail_trace.code;
        &&& first < exit <= limit && c.at.len() == 145 && c.ready.len() == 145
        &&& c.at[134] == split.code.at[134] && c.at[134].active.kind(fs) == L(Get(6))
        &&& tail_trace.return_steps(fs,id,neg) && tail_trace.exit() == v[exit]
        &&& v[exit].active.id == mixed_id(fs,id)
        &&& v[exit].callers == v[first].callers && v[exit].heaps == v[first].heaps
        &&& if c.trial_start_taken(135) {
            &&& v[exit].active.vm.frame.pc == 141 && v[exit].active.kind(fs) == Return
            &&& tail_trace.tail.code.at[63] == v[exit-1]
            &&& tail_trace.tail.code.at[63].resume(fs,v[exit])
        } else {
            &&& v[exit].active.vm.frame.pc == 144 && v[exit].active.kind(fs) == Finish
        }
    }),
{
    ordinary_short_mixed_body_code(fs,id,neg);
    let v = path.v;
    let t = mixed_id(fs,id);
    let h = tail_id(fs,id);
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,t,134,135);
    let branch = first+1;
    let take = v[branch].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,branch,limit);
    let arm = branch+1;
    assert(string_dispatch(fs,t,v[branch],v[arm]));
    assert(v[branch].active.vm.stack.len() > 0);
    assert(v[arm].active.vm.frame.pc == if take {136int} else {143int});
    let (exit,tail) = if take {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,t,136,140);
        let call = arm+4;
        assert(v[call].active.kind(fs) == Call(h) && call < limit);
        assert(tail_code(fs,h,neg)) by { reveal(slots_top_code); }
        let (back,projected) = ordinary_short_clock_tail_call(fs,bytes,path,call,limit,h,neg);
        assert(v[back].active.vm.frame.pc == 141 && v[back].active.kind(fs) == Return);
        (back,projected)
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,t,143,144);
        assert(v[arm+1].active.kind(fs) == Finish);
        (arm+1,split.tail)
    };

    let at = Seq::new(145, |pc: int| {
        if pc == 134 {v[first]}
        else if pc == 135 {v[branch]}
        else if take && 136 <= pc <= 140 {v[arm+pc-136]}
        else if take && pc == 141 {v[exit]}
        else if !take && pc == 143 {v[arm]}
        else if !take && pc == 144 {v[exit]}
        else {split.code.at[pc]}
    });
    let code = SumPart {at,ready:Seq::new(145, |pc: int| at[pc].active.vm)};
    ordinary_short_shifted_line(fs,v,code,first,t,134,135);
    if take {
        ordinary_short_shifted_line(fs,v,code,arm,t,136,140);
    } else {
        ordinary_short_shifted_line(fs,v,code,arm,t,143,144);
    }
    let trace = MixedScan {code,tail,..split};
    assert(code.trial_start_taken(135) == take && code.trial_start_if(fs,t,135,143));
    assert(trace.return_steps(fs,id,neg)) by { reveal(MixedScan::return_steps); }
    (exit,trace)
}

/// Expose only the depth fact needed to bound the nested tail call.
proof fn ordinary_short_mixed_exit_depth(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    mixed_entry: int, limit: int)
    requires vm_prefix(fs,bytes,v), 0 <= mixed_entry <= limit < v.len(),
        RowTrace::ordinary_shallower(v,mixed_entry).index_of_first(true) == Some(limit+1-mixed_entry),
    ensures v[limit].callers.len() == v[mixed_entry].callers.len(),
{
    RowTrace::ordinary_first_shallow(fs,bytes,v,mixed_entry);
}

/// The terminator is the mixed frame's first exit, before its outer resume.
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_first_exit(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    mixed_entry: int, exit: int, limit: int)
    requires vm_prefix(fs,bytes,v), 0 <= mixed_entry <= exit <= limit < v.len(),
        RowTrace::ordinary_shallower(v,mixed_entry).index_of_first(true) == Some(limit+1-mixed_entry),
        v[exit].callers == v[mixed_entry].callers,
        matches!(v.index(exit).active.kind(fs), Return | Finish),
    ensures exit == limit,
{
    RowTrace::ordinary_first_shallow(fs,bytes,v,mixed_entry);
    if exit < limit {
        assert(v[exit].callers.len() == v[mixed_entry].callers.len());
        assert(!matches!(v.index(exit).active.kind(fs), Return | Finish));
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_keep_loop(fs: Seq<Function>, id: usize, before: MixedScan, after: MixedScan)
    requires before.loop_steps(fs,id), after.visits == before.visits,
        after.code.at[30] == before.code.at[30] && after.code.at[70] == before.code.at[70],
    ensures after.loop_steps(fs,id),
{
    reveal(MixedScan::loop_steps);
    assert(after.loop_steps(fs,id));
}

#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_keep_split(fs: Seq<Function>, id: usize, before: MixedScan, after: MixedScan)
    requires before.split_steps(fs,id), ordinary_short_ones_kept_prefix(before.code,after.code,134),
    ensures after.split_steps(fs,id),
{
    ordinary_short_ones_prefix_edges(fs,mixed_id(fs,id),before.code,after.code,134);
    reveal(SumPart::steps);
    reveal(MixedScan::split_steps);
    assert(after.split_steps(fs,id));
}

/// Copy the tail contract while retaining the original ready[134].
#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_keep_return(fs: Seq<Function>, id: usize, neg: usize,
    before: MixedScan, after: MixedScan)
    requires before.return_steps(fs,id,neg), after.tail == before.tail,
        before.code.at[134].active.kind(fs) == L(Get(6)),
        after.code.at.len() == 145 && after.code.ready.len() == 145,
        forall |pc: int| 134 <= pc < 145 ==> (#[trigger] after.code.at[pc]) == before.code.at[pc],
        forall |pc: int| 135 <= pc < 145 ==> (#[trigger] after.code.ready[pc]) == before.code.ready[pc],
    ensures after.return_steps(fs,id,neg), after.exit() == before.exit(),
        after.code.trial_start_taken(135) == before.code.trial_start_taken(135),
{
    let a = before.code;
    let b = after.code;
    let t = mixed_id(fs,id);
    reveal(MixedScan::return_steps);
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert(a.edge(fs,t,134));
    assert(b.at[134] == a.at[134] && b.at[135] == a.at[135]);
    assert(b.edge(fs,t,134) && b.steps(fs,t,134,135));
    assert(b.trial_start_taken(135) == a.trial_start_taken(135));
    if a.trial_start_taken(135) {
        ordinary_short_ones_copy_steps(fs,t,a,b,136,140);
    } else {
        ordinary_short_ones_copy_steps(fs,t,a,b,143,144);
    }
    assert(after.return_steps(fs,id,neg));
}

#[verifier::spinoff_prover]
proof fn ordinary_short_mixed_merge_return(fs: Seq<Function>, id: usize, neg: usize,
    split: MixedScan, returned: MixedScan) -> (trace: MixedScan)
    requires split.head_steps(fs,id,neg) && split.loop_steps(fs,id) && split.split_steps(fs,id),
        split.code.at.len() == 145 && split.code.ready.len() == 145,
        returned.return_steps(fs,id,neg),
        returned.code.at.len() == 145 && returned.code.ready.len() == 145,
        split.code.at[134] == returned.code.at[134],
        returned.code.at[134].active.kind(fs) == L(Get(6)),
    ensures ({
        let c = trace.code;
        &&& trace == (MixedScan {code:c,tail:returned.tail,..split})
        &&& c.at.len() == 145 && c.ready.len() == 145
        &&& c.at.take(31) == split.code.at.take(31) && c.ready.take(30) == split.code.ready.take(30)
        &&& c.at[70] == split.code.at[70] && c.at[134] == split.code.at[134]
        &&& c.trial_start_taken(135) == returned.code.trial_start_taken(135)
        &&& trace.exit() == returned.exit()
        &&& trace.head_steps(fs,id,neg) && trace.loop_steps(fs,id) && trace.split_steps(fs,id)
        &&& trace.return_steps(fs,id,neg) && trace.steps(fs,id,neg)
    }),
{
    let a = split.code;
    let b = returned.code;
    let at = a.at.take(135) + b.at.skip(135);
    let ready = a.ready.take(135) + b.ready.skip(135);
    let code = SumPart {at,ready};
    let trace = MixedScan {code,tail:returned.tail,..split};
    assert(ordinary_short_ones_kept_prefix(a,code,30));
    assert(ordinary_short_ones_kept_prefix(a,code,134));
    assert(at.take(31) =~= a.at.take(31));
    assert(ready.take(30) =~= a.ready.take(30));
    ordinary_short_mixed_keep_head(fs,id,neg,split,trace);
    ordinary_short_mixed_keep_loop(fs,id,split,trace);
    ordinary_short_mixed_keep_split(fs,id,split,trace);
    ordinary_short_mixed_keep_return(fs,id,neg,returned,trace);
    assert(trace.steps(fs,id,neg));
    trace
}

/// Stop at the mixed frame's original Return or Finish, before its outer resume.
/// mixed_entry is the audited PC0 index and limit is the audited first-return
/// snapshot of that same call. Neither entry nor the outer resume is replayed.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_mixed_body(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    mixed_entry: int, first: int, limit: int, id: usize, neg: usize, prefix: MixedScan)
    -> (out: (int, MixedScan, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        mixed_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg),
        0 <= mixed_entry < first <= limit < path.v.len(),
        RowTrace::ordinary_shallower(path.v,mixed_entry).index_of_first(true)
            == Some(limit+1-mixed_entry),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        prefix.head_steps(fs,id,neg),
        prefix.code.at[0] == path.v[mixed_entry] && prefix.code.at[30] == path.v[first],
        ({
            let a = path.v[first];
            &&& a.active.id == mixed_id(fs,id) && a.active.vm.frame.pc == 30
            &&& a.callers == path.v[mixed_entry].callers
        }),
    ensures ({
        let (exit,trace,indices) = out;
        let v = path.v;
        let c = trace.code;
        let t = mixed_id(fs,id);
        &&& first < exit && exit == limit && trace.exit() == v[limit]
        &&& c.at.len() == 145 && c.ready.len() == 145
        &&& c.at.take(31) == prefix.code.at.take(31) && c.ready.take(30) == prefix.code.ready.take(30)
        &&& trace == (MixedScan {code: c, visits: trace.visits, tail: trace.tail, ..prefix})
        &&& trace.head_steps(fs,id,neg) && trace.loop_steps(fs,id)
        &&& trace.split_steps(fs,id) && trace.return_steps(fs,id,neg)
        &&& trace.steps(fs,id,neg)
        &&& ordinary_short_mixed_visits_on_path(fs,v,id,first,indices.last(),trace.visits,indices)
        &&& first < indices.last() < exit && c.at[70] == v[indices.last()]
        &&& v[exit].active.id == t && v[exit].callers == v[first].callers && v[exit].heaps == v[first].heaps
        &&& (if c.trial_start_taken(135) {
            &&& v[exit].active.vm.frame.pc == 141 && v[exit].active.kind(fs) == Return
            &&& trace.tail.code.at[63] == v[exit-1]
            &&& trace.tail.code.at[63].resume(fs,v[exit])
        } else {
            &&& v[exit].active.vm.frame.pc == 144 && v[exit].active.kind(fs) == Finish
        })
    }),
{
    let v = path.v;
    let (q134,split,indices) = ordinary_short_mixed_split(fs,bytes,path,first,limit,id,neg,prefix);
    ordinary_short_mixed_exit_depth(fs,bytes,v,mixed_entry,limit);
    let (exit,returned) = ordinary_short_mixed_tail_path(fs,bytes,path,q134,limit,id,neg,split);
    ordinary_short_mixed_first_exit(fs,bytes,v,mixed_entry,exit,limit);
    let trace = ordinary_short_mixed_merge_return(fs,id,neg,split,returned);
    (exit,trace,indices)
}

// Insert inside leaf_clock_hard.rs's verus! block after the ordinary short-slot projections.
// Compose the four PC805 routes and stop before resuming the original PC146 caller.

/// The slots of the original child and its descendants have the declared size.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_frame_shape(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    entry: int, end: int)
    requires vm_prefix(fs,bytes,v), 0 < entry <= end < v.len(),
        v[entry-1].call(fs,v[entry]),
        forall |i: int| entry <= i <= end ==> v[entry].callers.len() <= (#[trigger] v[i]).callers.len(),
    ensures declared_slots(fs,v[end].active),
        forall |j: int| v[entry].callers.len() <= j < v[end].callers.len() ==>
            #[trigger] declared_slots(fs,v[end].callers[j]),
    decreases end-entry,
{
    if entry == end {
        assert(v[entry-1].call(fs,v[entry]));
        return;
    }
    let i = end-1;
    ordinary_short_single_frame_shape(fs,bytes,v,entry,i);
    RowTrace::launch_vm_step(fs,bytes,v,i);
    let p = v[i];
    let q = v[end];
    let a = p.active;
    let depth = v[entry].callers.len();
    let kind = a.kind(fs);
    match kind {
        Kind::Call(_) => {
            assert(p.call(fs,q));
            assert(q.callers == p.callers.push(a));
        },
        Kind::Return | Kind::Finish => {
            assert(p.resume(fs,q) && depth < p.callers.len());
            assert(q.callers == p.callers.drop_last());
            assert(p.callers.last() == p.callers[p.callers.len()-1]);
            assert(declared_slots(fs,p.callers[p.callers.len()-1]));
        },
        Kind::Local(_) | Kind::Op(_) | Kind::Text { .. } => {
            assert(kind != Kind::Op(23));
            p.launch_vm_data(fs,bytes,q);
            assert(p.data_done(fs,bytes,q,p.dispatch_input(fs,q)));
            if let Kind::Local(Local::Set(slot)) = kind {
                vm_project(fs,bytes,v,i as nat);
                vm_trace(fs,v,i as nat).nested_progress(fs,bytes,i as nat);
                assert(a.linked(fs,p.callers,v[0].active));
                assert(crate::procedure::arrived(fs,PRIMITIVES@,a.id as int,point(a.vm)));
                assert(slot < a.slots.len());
                assert(q.active.slots == a.slots.update(slot as int,a.vm.stack.last()));
            }
            assert(q.active.slots.len() == a.slots.len());
        },
        _ => {},
    }
    assert(declared_slots(fs,q.active));
    assert forall |j: int| depth <= j < q.callers.len() implies
        #[trigger] declared_slots(fs,q.callers[j]) by {
        if kind is Call && j == p.callers.len() {
            assert(q.callers[j] == a);
        } else {
            assert(j < p.callers.len() && q.callers[j] == p.callers[j]);
            assert(declared_slots(fs,p.callers[j]));
        }
    }
}

/// Keep existing points and ready states, and install one new actual anchor.
proof fn ordinary_short_single_compose_at(from: SumPart, pc: int, point: RowPoint) -> (to: SumPart)
    requires 0 <= pc < 985,
    ensures to.at.len() == 985 && to.ready.len() == 985,
        to.at[pc] == point && to.ready[pc] == point.active.vm,
        forall |j: int| 0 <= j < 985 && j < from.at.len() && j != pc ==>
            (#[trigger] to.at[j]) == from.at[j],
        forall |j: int| 0 <= j < 985 && j < from.ready.len() && j != pc ==>
            (#[trigger] to.ready[j]) == from.ready[j],
{
    let at = Seq::new(985, |j: int| {
        if j == pc {point}
        else if j < from.at.len() {from.at[j]}
        else {point}
    });
    let ready = Seq::new(985, |j: int| {
        if j == pc {point.active.vm}
        else if j < from.ready.len() {from.ready[j]}
        else {at[j].active.vm}
    });
    SumPart {at,ready}
}

/// Recover the original setup and loop or many-entry certificates after splicing a suffix.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_prefix(fs: Seq<Function>, id: usize, neg: usize,
    round: TrialDispatch, from: SingleScan, to: SingleScan)
    requires from.setup_steps(fs,id,neg),
        to == (SingleScan {code: to.code, visits: to.visits, ones: to.ones,
            tail: to.tail, mixed: to.mixed, ..from}),
        to.code.at.len() == 985 && to.code.ready.len() == 985,
        ({
            let a = from.code;
            let b = to.code;
            let few = a.trial_start_taken(811);
            let at_end = if few {910int} else if a.trial_start_taken(915) {917int} else {934int};
            let ready_end = if few {843int} else {914int};
            &&& forall |pc: int| 0 <= pc < at_end ==> (#[trigger] b.at[pc]) == a.at[pc]
            &&& forall |pc: int| 0 <= pc < ready_end ==> (#[trigger] b.ready[pc]) == a.ready[pc]
            &&& few ==> to.visits == from.visits
            &&& !few ==> ordinary_short_single_many_entry_steps(fs,id,neg,from)
        }),
    ensures to.setup_steps(fs,id,neg), to.code.at[805] == from.code.at[805],
        to.code.trial_start_taken(811) == from.code.trial_start_taken(811),
        from.code.trial_start_taken(811) && from.loop_steps(fs,id,round) ==> to.loop_steps(fs,id,round),
        !from.code.trial_start_taken(811) ==> {
            &&& to.code.trial_start_taken(915) == from.code.trial_start_taken(915)
            &&& ordinary_short_single_many_entry_steps(fs,id,neg,to)
        },
{
    let a = from.code;
    let b = to.code;
    reveal(SingleScan::setup_steps);
    ordinary_short_ones_copy_steps(fs,id,a,b,805,810);
    assert(b.trial_start_taken(811) == a.trial_start_taken(811));
    assert(b.trial_start_if(fs,id,811,909));
    if a.trial_start_taken(811) {
        ordinary_short_ones_copy_steps(fs,id,a,b,812,815);
        assert(b.trial_start_if(fs,id,815,819));
        if a.trial_start_taken(815) {
            ordinary_short_ones_copy_steps(fs,id,a,b,816,818);
        } else {
            ordinary_short_ones_copy_steps(fs,id,a,b,819,823);
        }
        ordinary_short_ones_copy_steps(fs,id,a,b,824,827);
        assert(b.trial_start_if(fs,id,828,832));
        if a.trial_start_taken(828) {
            ordinary_short_ones_copy_steps(fs,id,a,b,829,831);
        }
        ordinary_short_ones_copy_steps(fs,id,a,b,832,835);
        assert(b.trial_start_if(fs,id,836,840));
        if a.trial_start_taken(836) {
            ordinary_short_ones_copy_steps(fs,id,a,b,837,839);
        }
        ordinary_short_ones_copy_steps(fs,id,a,b,840,843);
        assert(b.trial_start_if(fs,id,843,874));
        reveal(SingleScan::loop_steps);
        assert(to.head() == from.head());
        assert(to.code.at[to.head()] == from.code.at[from.head()]);
    } else {
        ordinary_short_ones_copy_steps(fs,id,a,b,909,914);
        assert(b.trial_start_taken(915) == a.trial_start_taken(915));
        assert(b.trial_start_if(fs,id,915,933));
        assert(ordinary_short_single_many_entry_steps(fs,id,neg,to));
    }
    assert(to.setup_steps(fs,id,neg));
}

// Replace only ordinary_short_single_compose in the original group1 input
// with this block. Keep ordinary_short_single_frame_shape,
// ordinary_short_single_compose_at, ordinary_short_single_compose_prefix
// and ordinary_short_single_remaining at their current definitions.

#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_slots_at(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, finish: int, at: int, id: usize)
    requires vm_prefix(fs,bytes,v), visit.on_path(fs,v,root,finish,round),
        visit.call+1 <= at < visit.back, v[at].active.id == id, fs[id as int].slots == 19,
    ensures v[at].active.slots.len() == 19,
{
    let entry = visit.call+1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    assert forall |i: int| entry <= i <= at implies
        v[entry].callers.len() <= (#[trigger] v[i]).callers.len() by {}
    ordinary_short_single_frame_shape(fs,bytes,v,entry,at);
}

/// A few-loop miss reaches the same PC974 used by the explicit finish.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_few_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, scan: SingleScan) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        slots_single_code(fs,id,neg), accum_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg),
        fs[id as int].slots == 19, scan.setup_steps(fs,id,neg), scan.loop_steps(fs,id,round),
        scan.code.trial_start_taken(811) && !scan.hit,
        scan.code.at.len() == 910 && scan.code.ready.len() == 910,
        scan.after == path.v[first],
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 974,
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (exit,finished) = out;
        &&& first < exit && exit == visit.back-1 && path.v[exit] == round.exit
        &&& path.v[exit].resume(fs,path.v[visit.back])
        &&& finished.code.at[805] == scan.code.at[805] && finished.steps(fs,id,neg,round)
    }),
{
    let v = path.v;
    ordinary_short_single_compose_slots_at(fs,bytes,v,round,visit,root,finish,first,id);
    let code = ordinary_short_single_compose_at(scan.code,974,v[first]);
    let tail_entry = SingleScan {code,..scan};
    let (exit,finished) = ordinary_short_single_finish(fs,bytes,path,round,visit,root,first,finish,id,neg,tail_entry);
    assert forall |pc: int| 0 <= pc < 910 implies
        (#[trigger] finished.code.at[pc]) == scan.code.at[pc] by {
        assert(finished.code.at.take(975)[pc] == finished.code.at[pc]);
        assert(code.at.take(975)[pc] == code.at[pc]);
        assert(finished.code.at[pc] == code.at[pc]);
    }
    assert forall |pc: int| 0 <= pc < 843 implies
        (#[trigger] finished.code.ready[pc]) == scan.code.ready[pc] by {
        assert(finished.code.ready.take(975)[pc] == finished.code.ready[pc]);
        assert(code.ready.take(975)[pc] == code.ready[pc]);
        assert(finished.code.ready[pc] == code.ready[pc]);
    }
    ordinary_short_single_compose_prefix(fs,id,neg,round,scan,finished);
    assert(finished.code.at[974] == finished.after && finished.loop_steps(fs,id,round));
    assert(finished.steps(fs,id,neg,round));
    (exit,finished)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_few(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, head: SingleScan) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back,
        slots_single_code(fs,id,neg), accum_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg),
        fs[id as int].slots == 19, head.setup_steps(fs,id,neg), head.code.trial_start_taken(811),
        head.code.at.len() == 910 && head.code.ready.len() == 910,
        head.code.at[head.head()] == path.v[first],
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == head.head(),
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (exit,scan) = out;
        &&& first < exit && exit == visit.back-1 && path.v[exit] == round.exit
        &&& path.v[exit].resume(fs,path.v[visit.back])
        &&& scan.code.at[805] == head.code.at[805] && scan.steps(fs,id,neg,round)
    }),
{
    let (next,scan,_) = ordinary_short_single_loop(fs,bytes,path,round,visit,root,first,finish,id,neg,head);
    if scan.hit {
        assert(scan.steps(fs,id,neg,round));
        (next,scan)
    } else {
        ordinary_short_single_compose_few_tail(fs,bytes,path,round,visit,root,next,finish,id,neg,scan)
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_mixed(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, many: SingleScan) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back-1,
        mixed_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg), fs[id as int].slots == 19,
        many.setup_steps(fs,id,neg), ordinary_short_single_many_entry_steps(fs,id,neg,many),
        !many.code.trial_start_taken(811) && many.code.trial_start_taken(915),
        many.code.ready.len() >= 914 && many.code.at[916] == path.v[first],
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 916,
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (exit,scan) = out;
        &&& first < exit && exit == visit.back-1 && path.v[exit] == round.exit
        &&& path.v[exit].resume(fs,path.v[visit.back])
        &&& scan.code.at[805] == many.code.at[805] && scan.steps(fs,id,neg,round)
    }),
{
    let v = path.v;
    let last = visit.back-1;
    ordinary_short_single_compose_slots_at(fs,bytes,v,round,visit,root,finish,first,id);
    let code = ordinary_short_single_compose_at(many.code,916,v[first]);
    let mixed_entry = SingleScan {code,..many};
    let (call,body_start,head) = ordinary_short_single_mixed_head(
        fs,bytes,path,round,visit,root,first,finish,id,neg,mixed_entry);
    let child_last = last-1;
    assert(v[child_last].resume(fs,v[last])) by {
        reveal(ordinary_short_mixed_parent_steps);
    }
    assert(matches!(v.index(child_last).active.kind(fs), Return | Finish));
    let (child_exit,body,_) = ordinary_short_mixed_body(
        fs,bytes,path,call+1,body_start,child_last,id,neg,head.mixed);
    let scan = SingleScan {mixed:body,..head};
    assert(head.mixed.code.at[0] == v[call+1]);
    assert(body.code.at.take(31) == head.mixed.code.at.take(31));
    assert(body.code.at.take(31)[0] == body.code.at[0]);
    assert(head.mixed.code.at.take(31)[0] == head.mixed.code.at[0]);
    assert(scan.mixed.code.at[0] == v[call+1]);
    assert(v[child_exit].heaps == scan.mixed.code.at[0].heaps);
    ordinary_short_single_mixed_bind(fs,id,neg,round,scan,v[child_exit]);
    assert forall |pc: int| 0 <= pc < 917 implies
        (#[trigger] scan.code.at[pc]) == many.code.at[pc] by {
        if pc < 916 {
            assert(head.code.at.take(916)[pc] == head.code.at[pc]);
            assert(code.at.take(916)[pc] == code.at[pc]);
            assert(scan.code.at[pc] == code.at[pc]);
        } else {
            assert(scan.code.at[916] == v[first] && many.code.at[916] == v[first]);
        }
    }
    assert forall |pc: int| 0 <= pc < 914 implies
        (#[trigger] scan.code.ready[pc]) == many.code.ready[pc] by {
        assert(head.code.ready.take(916)[pc] == head.code.ready[pc]);
        assert(code.ready.take(916)[pc] == code.ready[pc]);
        assert(scan.code.ready[pc] == code.ready[pc]);
    }
    ordinary_short_single_compose_prefix(fs,id,neg,round,many,scan);
    assert(scan.many_steps(fs,id,neg,round)) by { reveal(SingleScan::many_steps); }
    assert(scan.steps(fs,id,neg,round));
    (last,scan)
}

/// Reattach the actual aggregate visits after combine and the PC974 suffix.
#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_aggregate_join(fs: Seq<Function>, v: Seq<RowPoint>,
    round: TrialDispatch, id: usize, neg: usize, first: int, stop: int, indices: Seq<int>,
    many: SingleScan, scan: SingleScan)
    requires many.setup_steps(fs,id,neg), ordinary_short_single_many_entry_steps(fs,id,neg,many),
        !many.code.trial_start_taken(811) && !many.code.trial_start_taken(915),
        scan == (SingleScan {code:scan.code,visits:scan.visits,ones:scan.ones,tail:scan.tail,..many}),
        scan.code.at.len() == 985 && scan.code.ready.len() == 985,
        scan.code.at.take(934) == many.code.at.take(934),
        scan.code.ready.take(914) == many.code.ready.take(914),
        scan.code.at[933] == v[first] && scan.code.at[967] == v[stop],
        ordinary_short_aggregate_visits_on_path(fs,v,id,first,stop,scan.visits,indices),
        scan.combine_steps(fs,id), scan.finish_steps(fs,id,neg,round),
    ensures scan.code.at[805] == many.code.at[805] && scan.steps(fs,id,neg,round),
{
    assert forall |pc: int| 0 <= pc < 934 implies
        (#[trigger] scan.code.at[pc]) == many.code.at[pc] by {
        assert(scan.code.at.take(934)[pc] == scan.code.at[pc]);
        assert(many.code.at.take(934)[pc] == many.code.at[pc]);
    }
    assert forall |pc: int| 0 <= pc < 914 implies
        (#[trigger] scan.code.ready[pc]) == many.code.ready[pc] by {
        assert(scan.code.ready.take(914)[pc] == scan.code.ready[pc]);
        assert(many.code.ready.take(914)[pc] == many.code.ready[pc]);
    }
    ordinary_short_single_compose_prefix(fs,id,neg,round,many,scan);
    ordinary_short_single_aggregate_steps(fs,v,id,first,stop,scan,indices);
    assert(scan.many_steps(fs,id,neg,round)) by { reveal(SingleScan::many_steps); }
    assert(scan.steps(fs,id,neg,round));
}

#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_aggregate_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, stop: int, finish: int,
    id: usize, neg: usize, many: SingleScan, visits: Seq<SumPart>, indices: Seq<int>)
    -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < stop < visit.back-1,
        slots_single_code(fs,id,neg), accum_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg),
        fs[id as int].slots == 19, many.setup_steps(fs,id,neg),
        ordinary_short_single_many_entry_steps(fs,id,neg,many),
        !many.code.trial_start_taken(811) && !many.code.trial_start_taken(915),
        many.code.ready.len() >= 914 && many.code.at[933] == path.v[first],
        ordinary_short_aggregate_visits_on_path(fs,path.v,id,first,stop,visits,indices),
        path.v[stop].active.id == id && path.v[stop].active.vm.frame.pc == 967,
        path.v[stop].callers == round.entered.callers,
    ensures ({
        let (exit,scan) = out;
        &&& first < exit && exit == visit.back-1 && path.v[exit] == round.exit
        &&& path.v[exit].resume(fs,path.v[visit.back])
        &&& scan.code.at[805] == many.code.at[805] && scan.steps(fs,id,neg,round)
    }),
{
    let v = path.v;
    ordinary_short_single_compose_slots_at(fs,bytes,v,round,visit,root,finish,stop,id);
    let code = ordinary_short_single_compose_at(many.code,967,v[stop]);
    let combine_entry = SingleScan {code,visits,..many};
    let (tail,combined) = ordinary_short_single_combine(
        fs,bytes,path,round,visit,root,stop,finish,id,neg,combine_entry);
    let (exit,scan) = ordinary_short_single_finish(
        fs,bytes,path,round,visit,root,tail,finish,id,neg,combined);
    assert(scan.code.at.take(934) =~= many.code.at.take(934)) by {
        assert forall |pc: int| 0 <= pc < 934 implies
            (#[trigger] scan.code.at[pc]) == many.code.at[pc] by {
            assert(scan.code.at.take(975)[pc] == scan.code.at[pc]);
            assert(combined.code.at.take(975)[pc] == combined.code.at[pc]);
            assert(combined.code.at.take(968)[pc] == combined.code.at[pc]);
            assert(code.at.take(968)[pc] == code.at[pc]);
            assert(scan.code.at[pc] == combined.code.at[pc] && combined.code.at[pc] == code.at[pc]);
        }
    }
    assert(scan.code.ready.take(914) =~= many.code.ready.take(914)) by {
        assert forall |pc: int| 0 <= pc < 914 implies
            (#[trigger] scan.code.ready[pc]) == many.code.ready[pc] by {
            assert(scan.code.ready.take(975)[pc] == scan.code.ready[pc]);
            assert(combined.code.ready.take(975)[pc] == combined.code.ready[pc]);
            assert(combined.code.ready.take(968)[pc] == combined.code.ready[pc]);
            assert(code.ready.take(968)[pc] == code.ready[pc]);
            assert(scan.code.ready[pc] == combined.code.ready[pc]
                && combined.code.ready[pc] == code.ready[pc]);
        }
    }
    assert(scan.code.at.take(975)[967] == scan.code.at[967]);
    assert(combined.code.at.take(975)[967] == combined.code.at[967]);
    assert(scan.code.at[967] == v[stop] && scan.visits == visits);
    assert(scan.code.at.take(934)[933] == scan.code.at[933]);
    assert(many.code.at.take(934)[933] == many.code.at[933]);
    assert(scan.code.at[933] == many.code.at[933] && many.code.at[933] == v[first]);
    ordinary_short_single_compose_aggregate_join(fs,v,round,id,neg,first,stop,indices,many,scan);
    (exit,scan)
}

#[verifier::spinoff_prover]
proof fn ordinary_short_single_compose_aggregate(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, many: SingleScan) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        visit.on_path(fs,path.v,root,finish,round), visit.call+1 <= first < visit.back-1,
        slots_single_code(fs,id,neg), accum_code(fs,id,neg), slots_top_code(fs,id,neg), neg_code(fs,neg),
        fs[id as int].slots == 19, many.setup_steps(fs,id,neg),
        ordinary_short_single_many_entry_steps(fs,id,neg,many),
        !many.code.trial_start_taken(811) && !many.code.trial_start_taken(915),
        many.code.ready.len() >= 914 && many.code.at[933] == path.v[first],
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 933,
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (exit,scan) = out;
        &&& first < exit && exit == visit.back-1 && path.v[exit] == round.exit
        &&& path.v[exit].resume(fs,path.v[visit.back])
        &&& scan.code.at[805] == many.code.at[805] && scan.steps(fs,id,neg,round)
    }),
{
    let (stop,visits,indices) = ordinary_short_single_aggregate_loop(
        fs,bytes,path,round,visit,root,first,finish,id,neg);
    ordinary_short_single_compose_aggregate_tail(
        fs,bytes,path,round,visit,root,first,stop,finish,id,neg,many,visits,indices)
}

#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_single_compose(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int, finish: int,
    id: usize, neg: usize, used: usize) -> (out: (int, SingleScan))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg),
        visit.on_path(fs,path.v,root,finish,round), round.entered.active.id == id,
        visit.call+1 <= first < visit.back,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 805,
        path.v[first].callers == round.entered.callers,
    ensures ({
        let (exit,scan) = out;
        let v = path.v;
        &&& first < exit && exit == visit.back-1 && v[exit] == round.exit
        &&& v[exit].resume(fs,v[visit.back])
        &&& scan.code.at[805] == v[first] && scan.steps(fs,id,neg,round)
    }),
{
    reveal(slots_ones_code);
    assert(fs[id as int].slots == 19) by {
        reveal(slots_early_code);
        reveal(slots_late_code);
        reveal(slots_power_code);
        reveal(slots_three_code);
    }
    let (start,head) = ordinary_short_single_head(fs,bytes,path,round,visit,root,first,finish,id,neg);
    if head.code.trial_start_taken(811) {
        return ordinary_short_single_compose_few(fs,bytes,path,round,visit,root,start,finish,id,neg,head);
    }
    let (next,many) = ordinary_short_single_many_entry(fs,bytes,path,round,visit,root,start,finish,id,neg,head);
    assert(914 <= many.code.ready.len()) by {
        reveal(SumPart::steps);
        assert(many.code.steps(fs,id,909,914));
    }
    if many.code.trial_start_taken(915) {
        ordinary_short_single_compose_mixed(fs,bytes,path,round,visit,root,next,finish,id,neg,many)
    } else {
        ordinary_short_single_compose_aggregate(fs,bytes,path,round,visit,root,next,finish,id,neg,many)
    }
}

/// Use the exact PC805 snapshot from the preceding probe certificate.
pub(super) proof fn ordinary_short_single_remaining(fs: Seq<Function>, id: usize, neg: usize,
    round: TrialDispatch, ones: SlotsOnesTrace, scan: SingleScan)
    requires scan.steps(fs,id,neg,round), scan.code.at[805] == ones.code.at[805],
    ensures ones.remaining(round,fs,id,neg),
{
    reveal(SlotsOnesTrace::remaining);
    if ones.past_band() && ones.probe_more() {
        assert(exists |t: SingleScan| #[trigger] t.steps(fs,id,neg,round)
            && t.code.at[805] == ones.code.at[805]) by {
            assert(scan.steps(fs,id,neg,round) && scan.code.at[805] == ones.code.at[805]);
        }
    }
}

// Insert in leaf_clock_hard.rs's verus! block after the forward and single-scan proofs.
// The early/late producer supplies its code and its actual PC331 index.
// ordinary_short_ones_forward_out appears in the pub(super) forward contract.
// Its declaration needs pub(super) open spec in the combined candidate.

/// While the selected child is live, calls to lower function IDs keep
/// a nested frame distinct from the selected child.
#[verifier::spinoff_prover]
proof fn ordinary_short_remaining_frame_ids(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    entry: int, end: int)
    requires vm_prefix(fs,bytes,v), 0 <= entry <= end < v.len(),
        forall |j: int| entry <= j <= end ==>
            v[entry].callers.len() <= (#[trigger] v[j]).callers.len(),
    ensures ({
        let depth = v[entry].callers.len();
        let id = v[entry].active.id;
        let q = v[end];
        &&& if q.callers.len() == depth {q.active.id == id} else {q.active.id < id}
        &&& forall |j: int| depth <= j < q.callers.len() ==> {
            let f = #[trigger] q.callers[j];
            if j == depth {f.id == id} else {f.id < id}
        }
    }),
    decreases end-entry,
{
    if entry == end {
        return;
    }
    let i = end-1;
    ordinary_short_remaining_frame_ids(fs,bytes,v,entry,i);
    RowTrace::launch_vm_step(fs,bytes,v,i);
    let p = v[i];
    let q = v[end];
    let depth = v[entry].callers.len();
    let id = v[entry].active.id;
    let kind = p.active.kind(fs);
    match kind {
        Kind::Call(_) => {
            assert(p.call(fs,q));
            assert(q.active.id < p.active.id);
            assert(q.callers == p.callers.push(p.active));
        },
        Kind::Return | Kind::Finish => {
            assert(p.resume(fs,q));
            let j = p.callers.len()-1;
            assert(q.callers == p.callers.drop_last() && depth <= j);
            assert(p.callers.last() == p.callers[j] && q.active.id == p.callers[j].id);
            assert(if j == depth {p.callers[j].id == id} else {p.callers[j].id < id});
        },
        _ => {
            assert(q.callers == p.callers && q.active.id == p.active.id);
        },
    }
    assert(if q.callers.len() == depth {q.active.id == id} else {q.active.id < id});
    assert forall |j: int| depth <= j < q.callers.len() implies {
        let f = #[trigger] q.callers[j];
        if j == depth {f.id == id} else {f.id < id}
    } by {
        if kind is Call && j == p.callers.len() {
            assert(q.callers[j] == p.active);
        } else {
            assert(j < p.callers.len() && q.callers[j] == p.callers[j]);
        }
    }
}

/// Attach the original shared continuation to the early or late certificate.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_ones_remaining(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, round: TrialDispatch, visit: ShortTrialVisit, root: int, first: int,
    finish: int, id: usize, neg: usize, used: usize, prefix: SumPart)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,id,neg,used), neg_code(fs,neg),
        visit.on_path(fs,path.v,root,finish,round), round.entered.active.id == id,
        prefix.short_return_steps(round,fs,id),
        !prefix.trial_start_taken(327) ==> {
            &&& visit.call+1 <= first < visit.back
            &&& prefix.at[331] == path.v[first]
            &&& path.v[first].active.vm.frame.pc == 331
        },
    ensures prefix.short_remaining(round,fs,id,neg,used),
{
    if prefix.trial_start_taken(327) {
        reveal(SumPart::short_remaining);
        return;
    }

    let v = path.v;
    let entry = visit.call+1;
    let depth = v[entry].callers.len();
    reveal(SumPart::short_return_steps);
    assert(prefix.trial_start_if(fs,id,327,331));
    assert(string_dispatch(fs,id,prefix.at[327],v[first]));
    assert(v[first].active.id == id);

    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    assert forall |j: int| entry <= j <= first implies
        depth <= (#[trigger] v[j]).callers.len() by {}
    ordinary_short_remaining_frame_ids(fs,bytes,v,entry,first);
    assert(v[first].callers.len() == depth);
    RowTrace::ordinary_walk_saved_callers(fs,bytes,v,entry,first,depth);
    assert(v[first].callers.take(depth as int) =~= v[first].callers);
    assert(v[entry].callers.take(depth as int) =~= v[entry].callers);
    assert(v[first].callers == round.entered.callers);
    ordinary_short_single_frame_shape(fs,bytes,v,entry,first);
    assert(fs[id as int].slots == 19) by {
        reveal(slots_ones_code);
        reveal(slots_early_code);
        reveal(slots_late_code);
        reveal(slots_power_code);
        reveal(slots_three_code);
    }
    assert(v[first].active.slots.len() == 19);

    let (next,trace) = ordinary_short_ones_forward(
        fs,bytes,path,round,visit,root,first,finish,id,neg,used);
    reveal(ordinary_short_ones_forward_out);
    assert(trace.steps(round,fs,id,neg,used) && trace.code.at[331] == prefix.at[331]);

    if trace.past_band() && trace.probe_more() {
        assert(trace.code.at[805] == v[next]);
        // Single-scan handoff: PC805 must be this RowPoint on this visit,
        // and the returned scan must certify the original first return.
        let (exit,scan) = ordinary_short_single_compose(
            fs,bytes,path,round,visit,root,next,finish,id,neg,used);
        assert(exit == visit.back-1 && v[exit] == round.exit && v[exit].resume(fs,v[visit.back]));
        assert(scan.steps(fs,id,neg,round) && scan.code.at[805] == trace.code.at[805]);
        ordinary_short_single_remaining(fs,id,neg,round,trace,scan);
    } else {
        assert(next == visit.back-1 && v[next] == round.exit && v[next].resume(fs,v[visit.back]));
        assert(trace.remaining(round,fs,id,neg));
    }
    ordinary_short_ones_join(fs,round,id,neg,used,prefix,trace);
}

// Insert inside leaf_clock_hard.rs's verus! block.
//
// The caller gets (finish, scan, visits) from ordinary_proper_short_scan on
// the actual clock_trials interval. For each j, use exactly visits[j] and
// scan.rounds[j], passing the PC132 trace index as first and the scan's
// returned finish index. Neither j nor visit.back is a bytecode PC.
//
// Before projecting, use ordinary_short_visits_aligned (or FinalScan::composed)
// with the checked receipts. This uses the real PC47 count/operands and the
// PC132 state. The count theorem belongs to the actual PC47 producer.
// TrialStart initializes slot 9 and FinalScan keeps it at zero up to PC132,
// keeping the original pair in parent slots 0, 1. FinalScan's first Euclidean
// loop changes slots 3, 4 instead. An interior PC132 has the same verified
// scan shape and can already carry a nonzero slot 9.
//
// The outer producer supplies select.entered == prefix.start(),
// final.start() == prefix.end(), and, on fallthrough, final.exit == scan.start()
// and scan.exit == select.exit. Anchor them to the same DrivePath, including
// the PC54 call and its actual first return. On FinalScan's PC121 early return
// the required equality is final.exit == select.exit and there are no proper
// child witnesses to construct. At ClockSelect::child_visits use the actual
// used, slots and hard IDs at the trial call sites PC75, PC146 and PC156.

/// Recover the short ordinal from the actual outer argument and prefix.
/// This can run before any per-child result is available.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_visits_aligned(fs: Seq<Function>, clock: usize, id: usize,
    guard: usize, neg: usize, used: usize, slots: usize, hard: usize, prefix: TrialStart,
    select: ClockSelect, final_scan: FinalScan, scan: ProperScan)
    requires select_clock_code(fs,clock,id,guard,neg), select.trial_steps(fs,clock,id),
        trial_graph(fs,id,neg,used,slots,hard), select.entered == prefix.start(),
        prefix.steps(fs,id,neg), final_scan.steps(fs,id,neg,used), final_scan.start() == prefix.end(),
        !final_scan.returns, scan.steps(fs,id,neg,slots,hard),
        scan.start() == final_scan.exit && scan.exit == select.exit,
        ({
            let a = select.start().active;
            let l = a.slots;
            &&& a.vm.frame.pc == 47 && l.len() == 15 && l[11].value < 4
            &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
        }),
    ensures ({
        let count = select.start().active.slots[11].value;
        &&& scan.outcome(0) && scan.rounds.len() <= count
        &&& scan.start().active.slots[2].value == count && scan.start().active.slots[9].value == 0
        &&& forall |j: int| 0 <= j < scan.rounds.len() ==> #[trigger] scan.aligned(j,slots,hard,count)
    }),
{
    reveal(trial_graph);
    final_scan.selected(fs,clock,id,guard,neg,used,prefix,select);
    scan.finish(fs,id,neg,slots,hard,select.start().active.slots[11].value);
}

pub(super) enum OrdinaryShortVisitProjection {
    Three(SlotsThreeTrace),
    Power(SlotsPowerTrace),
    Late(int, SlotsLateTrace),
    Early(int, SlotsEarlyTrace),
}

impl OrdinaryShortVisitProjection {
    pub(super) open spec fn continuation(self) -> Option<(int, SumPart)> {
        match self {
            Self::Late(next,t) => if t.code.trial_start_taken(327) {None} else {Some((next,t.code))},
            Self::Early(next,t) => if t.code.trial_start_taken(327) {None} else {Some((next,t.code))},
            _ => None,
        }
    }

    pub(super) open spec fn on_visit(self, fs: Seq<Function>, v: Seq<RowPoint>, r: TrialDispatch,
        visit: ShortTrialVisit, first: int, finish: int, slots: usize, neg: usize, used: usize,
        count: u64, j: int) -> bool
    {
        let b = r.entered.active.slots[2].value;
        &&& visit.on_path(fs,v,first,finish,r)
        &&& match self {
            Self::Three(t) => b == 3 && t.steps(r,fs,slots,neg)
                && t.entry.start() == v[visit.call+1] && t.ret.end() == v[visit.back-1],
            Self::Power(t) => b != 3 && b == b & 0u64.wrapping_sub(b) && t.steps(r,fs,slots,neg)
                && t.entry.start() == v[visit.call+1] && t.body.end() == v[visit.back-1],
            Self::Late(next,t) => r.late(count,j) && t.steps(r,fs,slots,neg)
                && t.entry.start() == v[visit.call+1]
                && (if t.code.trial_start_taken(327) {next == visit.back-1} else {
                    visit.call+1 < next < visit.back
                        && t.code.at[331] == v[next] && v[next].active.vm.frame.pc == 331
                }),
            Self::Early(next,t) => b != 3 && b != b & 0u64.wrapping_sub(b) && !r.late(count,j)
                && t.steps(r,fs,slots,neg,used) && t.entry.start() == v[visit.call+1]
                && (if t.code.trial_start_taken(327) {next == visit.back-1} else {
                    visit.call+1 < next < visit.back
                        && t.code.at[331] == v[next] && v[next].active.vm.frame.pc == 331
                }),
        }
    }
}

/// At the third position exactly one Euclidean division remains.
#[verifier::spinoff_prover]
proof fn ordinary_short_third_divisor(scan: ProperScan, slots: usize, hard: usize)
    requires 3 <= scan.rounds.len(), scan.aligned(1,slots,hard,3), scan.aligned(2,slots,hard,3),
    ensures ({
        let l = scan.rounds[2].entered.active.slots;
        &&& 0 < l[2].value < 9223372036854775808u64
        &&& l[1].value % l[2].value == 0
    }),
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod_converse, lemma_mod_bound};
    let h = scan.visits[1].head.active.slots;
    let l = scan.visits[2].head.active.slots;
    let e = scan.rounds[2].entered.active.slots;
    let a = e[1].value;
    let b = e[2].value;
    assert(l[0] == h[1] && l[1].value == h[0].value % h[1].value);
    lemma_mod_bound(h[0].value as int,h[1].value as int);
    assert(0 < b < a);
    assert(crate::native_k5::divisions(a,b) == 1);
    reveal_with_fuel(crate::native_k5::divisions,2);
    let rem = (a % b) as u64;
    assert(crate::native_k5::divisions(b,rem) == 0);
    if rem != 0 {
        remainder_length(rem,(b % rem) as u64);
        assert(crate::native_k5::divisions(b,rem) >= 1);
        assert(false);
    }
    if b >= 9223372036854775808u64 {
        assert(0 < a-b < b);
        lemma_fundamental_div_mod_converse(a as int,b as int,1,a-b);
        assert(rem == a-b);
        assert(false);
    }
}

/// Project the original child's trace. A PC331 continuation remains a
/// separate receipt, to be made on the same path after this projection.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_visit_project(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    scan: ProperScan, visit: ShortTrialVisit, first: int, finish: int,
    slots: usize, hard: usize, neg: usize, used: usize, count: u64, j: int)
    -> (projected: OrdinaryShortVisitProjection)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_run_code(fs,slots,neg), slots_ones_code(fs,slots,neg,used),
        0 <= j < scan.rounds.len() <= count < 4,
        forall |i: int| 0 <= i < scan.rounds.len() ==> #[trigger] scan.aligned(i,slots,hard,count),
        visit.on_path(fs,path.v,first,finish,scan.rounds[j]),
    ensures ({
        let r = scan.rounds[j];
        let l = r.entered.active.slots;
        &&& projected.on_visit(fs,path.v,r,visit,first,finish,slots,neg,used,count,j)
        &&& r.entered.active.id == slots && l[2].value > 0 && l[3].value == j
        &&& r.late(count,j) ==> l[2].value < 9223372036854775808u64
    }),
{
    reveal(slots_ones_code);
    reveal(slots_early_code);
    reveal(slots_late_code);
    let r = scan.rounds[j];
    let l = r.entered.active.slots;
    let b = l[2].value;
    assert(scan.aligned(j,slots,hard,count));
    assert(b > 0 && l[3].value == j && r.entered.active.id == slots);
    if b == 3 {
        let t = ordinary_short_child_three_trace(fs,bytes,path,r,visit,first,finish,slots,neg);
        OrdinaryShortVisitProjection::Three(t)
    } else if b == b & 0u64.wrapping_sub(b) {
        let t = ordinary_short_child_power_trace(fs,bytes,path,r,visit,first,finish,slots,neg);
        OrdinaryShortVisitProjection::Power(t)
    } else if r.late(count,j) {
        assert(count == 3 && j == 2 && scan.rounds.len() == 3);
        assert(scan.aligned(1,slots,hard,3) && scan.aligned(2,slots,hard,3));
        ordinary_short_third_divisor(scan,slots,hard);
        let (next,t) = ordinary_short_child_late_trace(fs,bytes,path,r,visit,first,finish,slots,neg);
        OrdinaryShortVisitProjection::Late(next,t)
    } else {
        assert(j < 2);
        let (next,t) = ordinary_short_child_early_trace(fs,bytes,path,r,visit,first,finish,slots,neg,used);
        OrdinaryShortVisitProjection::Early(next,t)
    }
}

/// The four branches of FinalScan::trial_visits when count is short.
pub(super) open spec fn ordinary_short_trial_visit_steps(fs: Seq<Function>, r: TrialDispatch,
    slots: usize, neg: usize, used: usize, count: u64, j: int) -> bool
{
    let b = r.entered.active.slots[2].value;
    if b == 3 {
        exists |t: SlotsThreeTrace| #[trigger] t.steps(r,fs,slots,neg)
    } else if b == b & 0u64.wrapping_sub(b) {
        exists |t: SlotsPowerTrace| #[trigger] t.steps(r,fs,slots,neg)
    } else if r.late(count,j) {
        exists |t: SlotsLateTrace| #[trigger] t.steps(r,fs,slots,neg) && t.code.short_remaining(r,fs,slots,neg,used)
    } else {
        exists |t: SlotsEarlyTrace| #[trigger] t.steps(r,fs,slots,neg,used) && t.code.short_remaining(r,fs,slots,neg,used)
    }
}

/// Discharge the continuation on the original visit at its recorded PC331.
/// ordinary_short_ones_remaining supplies the original short_remaining
/// predicate, including the same-point SingleScan handoff if PC805 is reached.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_visit_discharge(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    r: TrialDispatch, visit: ShortTrialVisit, root: int, finish: int, slots: usize, neg: usize, used: usize,
    count: u64, j: int, projected: OrdinaryShortVisitProjection)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_ones_code(fs,slots,neg,used), neg_code(fs,neg), r.entered.active.id == slots,
        0 <= j < count < 4,
        projected.on_visit(fs,path.v,r,visit,root,finish,slots,neg,used,count,j),
    ensures ordinary_short_trial_visit_steps(fs,r,slots,neg,used,count,j),
{
    if let Some((next, code)) = projected.continuation() {
        assert(visit.call+1 < next < visit.back);
        assert(code.at[331] == path.v[next] && path.v[next].active.vm.frame.pc == 331);
        assert(code.short_return_steps(r,fs,slots)) by {
            reveal(SlotsLateTrace::steps);
            reveal(SlotsEarlyTrace::steps);
        }
        ordinary_short_ones_remaining(fs,bytes,path,r,visit,root,next,finish,slots,neg,used,code);
    }
    reveal(SumPart::short_remaining);
    match projected {
        OrdinaryShortVisitProjection::Three(t) => {
            assert(exists |x: SlotsThreeTrace| #[trigger] x.steps(r,fs,slots,neg))
                by { assert(t.steps(r,fs,slots,neg)); }
        },
        OrdinaryShortVisitProjection::Power(t) => {
            assert(exists |x: SlotsPowerTrace| #[trigger] x.steps(r,fs,slots,neg))
                by { assert(t.steps(r,fs,slots,neg)); }
        },
        OrdinaryShortVisitProjection::Late(_,t) => {
            assert(t.code.short_remaining(r,fs,slots,neg,used));
            assert(exists |x: SlotsLateTrace| #[trigger] x.steps(r,fs,slots,neg)
                && x.code.short_remaining(r,fs,slots,neg,used))
                by { assert(t.steps(r,fs,slots,neg)); }
        },
        OrdinaryShortVisitProjection::Early(_,t) => {
            assert(t.code.short_remaining(r,fs,slots,neg,used));
            assert(exists |x: SlotsEarlyTrace| #[trigger] x.steps(r,fs,slots,neg,used)
                && x.code.short_remaining(r,fs,slots,neg,used))
                by { assert(t.steps(r,fs,slots,neg,used)); }
        },
    }
}

/// The outer receipt supplies the original phase joins and the universally
/// quantified result of ordinary_short_visit_discharge over scan.rounds.
pub(super) proof fn ordinary_short_visits_for_final(fs: Seq<Function>, id: usize, neg: usize,
    used: usize, slots: usize, hard: usize, prefix: TrialStart, select: ClockSelect,
    final_scan: FinalScan, scan: ProperScan)
    requires select.start().active.slots[11].value < 4, select.entered == prefix.start(),
        prefix.steps(fs,id,neg), final_scan.steps(fs,id,neg,used), final_scan.start() == prefix.end(),
        if final_scan.returns { final_scan.exit == select.exit } else {
            &&& scan.steps(fs,id,neg,slots,hard) && scan.start() == final_scan.exit && scan.exit == select.exit
            &&& forall |j: int| 0 <= j < scan.rounds.len() ==> #[trigger] ordinary_short_trial_visit_steps(
                fs,scan.rounds[j],slots,neg,used,select.start().active.slots[11].value,j)
        },
    ensures final_scan.trial_visits(fs,id,neg,used,slots,hard,prefix,select,scan),
{
    reveal(FinalScan::trial_visits);
    if !final_scan.returns {
        let count = select.start().active.slots[11].value;
        assert forall |j: int| 0 <= j < scan.rounds.len() implies {
            let r = #[trigger] scan.rounds[j];
            let b = r.entered.active.slots[2].value;
            if count < 4 && b == 3 {
                exists |t: SlotsThreeTrace| #[trigger] t.steps(r,fs,slots,neg)
            } else if count < 4 && b == b & 0u64.wrapping_sub(b) {
                exists |t: SlotsPowerTrace| #[trigger] t.steps(r,fs,slots,neg)
            } else if r.late(count,j) {
                exists |t: SlotsLateTrace| #[trigger] t.steps(r,fs,slots,neg)
                    && t.code.short_remaining(r,fs,slots,neg,used)
            } else {
                exists |t: SlotsEarlyTrace| #[trigger] t.steps(r,fs,slots,neg,used)
                    && t.code.short_remaining(r,fs,slots,neg,used)
            }
        } by {
            assert(ordinary_short_trial_visit_steps(fs,scan.rounds[j],slots,neg,used,count,j));
        }
    }
}

// Place after ordinary_short_visits_for_final in leaf_clock_hard's verus! module.

/// Project just the rounds of the proper scan reached on the selected call.
#[verifier::spinoff_prover]
proof fn ordinary_short_visit_rounds(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    scan: ProperScan, visits: Seq<ShortTrialVisit>, first: int, finish: int,
    slots: usize, hard: usize, neg: usize, used: usize, count: u64)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        slots_run_code(fs,slots,neg), slots_ones_code(fs,slots,neg,used), neg_code(fs,neg),
        visits.len() == scan.rounds.len() <= count < 4,
        forall |j: int| 0 <= j < visits.len() ==>
            (#[trigger] visits[j]).on_path(fs,path.v,first,finish,scan.rounds[j]),
        forall |j: int| 0 <= j < scan.rounds.len() ==> #[trigger] scan.aligned(j,slots,hard,count),
    ensures forall |j: int| 0 <= j < scan.rounds.len() ==> #[trigger] ordinary_short_trial_visit_steps(
        fs,scan.rounds[j],slots,neg,used,count,j),
{
    assert forall |j: int| 0 <= j < scan.rounds.len() implies #[trigger] ordinary_short_trial_visit_steps(
        fs,scan.rounds[j],slots,neg,used,count,j) by {
        let visit = visits[j];
        let r = scan.rounds[j];
        assert(visit.on_path(fs,path.v,first,finish,r));
        assert(scan.aligned(j,slots,hard,count));
        let projected = ordinary_short_visit_project(fs,bytes,path,scan,visit,first,finish,
            slots,hard,neg,used,count,j);
        ordinary_short_visit_discharge(fs,bytes,path,r,visit,first,finish,
            slots,neg,used,count,j,projected);
    }
}

/// The phase producers supply the original PC47, selected PC54 call and its
/// first return. Bind the per-round short consumers to those same results.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_short_selected_visits(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    clock: usize, id: usize, guard: usize, neg: usize, used: usize, slots: usize, hard: usize,
    prefix: TrialStart, select: ClockSelect, final_scan: FinalScan, scan: ProperScan,
    visits: Seq<ShortTrialVisit>, first: int, finish: int)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,id,guard,neg), select.trial_steps(fs,clock,id),
        trial_graph(fs,id,neg,used,slots,hard), neg_code(fs,neg),
        used == called_at(fs,id,75), slots == called_at(fs,id,146), hard == called_at(fs,id,156),
        select.entered == prefix.start(), prefix.steps(fs,id,neg),
        final_scan.steps(fs,id,neg,used), final_scan.start() == prefix.end(),
        ({
            let a = select.start().active;
            let l = a.slots;
            &&& a.vm.frame.pc == 47 && l.len() == 15 && l[11].value < 4
            &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
        }),
        if final_scan.returns {final_scan.exit == select.exit} else {
            &&& scan.steps(fs,id,neg,slots,hard) && scan.start() == final_scan.exit && scan.exit == select.exit
            &&& 0 <= first < finish < path.v.len()
            &&& scan.start() == path.v[first] && scan.exit == path.v[finish]
            &&& visits.len() == scan.rounds.len()
            &&& forall |j: int| 0 <= j < visits.len() ==>
                (#[trigger] visits[j]).on_path(fs,path.v,first,finish,scan.rounds[j])
        },
    ensures final_scan.trial_visits(fs,id,neg,used,slots,hard,prefix,select,scan),
        select.child_visits(fs,id,neg),
{
    if !final_scan.returns {
        let count = select.start().active.slots[11].value;
        ordinary_short_visits_aligned(fs,clock,id,guard,neg,used,slots,hard,prefix,select,final_scan,scan);
        assert(slots_run_code(fs,slots,neg) && slots_ones_code(fs,slots,neg,used)) by {
            reveal(trial_graph);
        }
        ordinary_short_visit_rounds(fs,bytes,path,scan,visits,first,finish,slots,hard,neg,used,count);
    }
    ordinary_short_visits_for_final(fs,id,neg,used,slots,hard,prefix,select,final_scan,scan);
    reveal(ClockSelect::child_visits);
    assert(exists |p:TrialStart,t:FinalScan,s:ProperScan| #[trigger] t.trial_visits(
        fs,id,neg,used,slots,hard,p,select,s)) by {
        assert(final_scan.trial_visits(fs,id,neg,used,slots,hard,prefix,select,scan));
    }
}

// Long trial dispatch and Euclidean scan.
pub(super) struct LongTrialVisit {
    pub call: int,
    pub back: int,
}

impl LongTrialVisit {
    /// call+1 is the hard entry. back-1 is its first exit and back is PC157.
    pub(super) open spec fn on_path(self, fs: Seq<Function>, v: Seq<RowPoint>,
        first: int, finish: int, round: TrialDispatch) -> bool
    {
        let call = self.call;
        let back = self.back;
        &&& 0 <= first <= call < call+1 < back < finish < v.len()
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& round.code.at[156] == v[call] && round.code.at[157] == v[back]
        &&& round.entered == v[call+1] && round.exit == v[back-1]
        &&& v[call].active.vm.frame.pc == 156 && v[back].active.vm.frame.pc == 157
        &&& v[call].call(fs,round.entered) && round.exit.resume(fs,v[back])
    }
}

/// The input needed for TrialDispatch::steps at each actual long call site.
pub(super) open spec fn ordinary_long_heap_window(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, limit: int, trial: usize, hard: usize) -> bool
{
    forall |call: int| first <= call && call+1 < limit ==> {
        let p = #[trigger] v[call];
        let entry = call+1;
        p.active.id == trial && p.active.vm.frame.pc == 156 && p.active.kind(fs) == Call(hard)
            && p.callers == v[first].callers ==> {
            match RowTrace::ordinary_shallower(v,entry).index_of_first(true) {
                Some(k) => {
                    let back = entry+k;
                    entry < back <= limit ==> v[entry].heaps == v[back-1].heaps
                },
                None => true,
            }
        }
    }
}

/// An independently checked closure rooted at hard supplies the heap premise.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_long_heap_from_checked_graph(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, limit: int, trial: usize, hard: usize)
    requires vm_prefix(fs,bytes,v), 0 <= first <= limit < v.len(), clock_slots_closed(fs,hard),
    ensures ordinary_long_heap_window(fs,v,first,limit,trial,hard),
{
    reveal(clock_slots_closed);
    let members = choose |s: Seq<bool>| #[trigger] ordinary_slot_call_graph(fs,hard,s);
    assert forall |call: int| first <= call && call+1 < limit implies {
        let p = #[trigger] v[call];
        let entry = call+1;
        p.active.id == trial && p.active.vm.frame.pc == 156 && p.active.kind(fs) == Call(hard)
            && p.callers == v[first].callers ==> {
            match RowTrace::ordinary_shallower(v,entry).index_of_first(true) {
                Some(k) => {
                    let back = entry+k;
                    entry < back <= limit ==> v[entry].heaps == v[back-1].heaps
                },
                None => true,
            }
        }
    } by {
        let p = v[call];
        let entry = call+1;
        if p.active.id == trial && p.active.vm.frame.pc == 156 && p.active.kind(fs) == Call(hard)
            && p.callers == v[first].callers {
            if let Some(k) = RowTrace::ordinary_shallower(v,entry).index_of_first(true) {
                let back = entry+k;
                if entry < back <= limit {
                    RowTrace::launch_vm_step(fs,bytes,v,call);
                    assert(p.call(fs,v[entry]) && v[entry].active.id == hard);
                    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
                    let last = back-1;
                    assert(v[last].resume(fs,v[back]));
                    assert(matches!(v.index(last).active.kind(fs), Return | Finish));
                    assert forall |i: int| entry <= i <= last implies
                        v[entry].callers.len() <= (#[trigger] v[i]).callers.len() by {}
                    ordinary_slot_graph_no_buffer(fs,bytes,v,entry,last,hard,members);
                    ordinary_slot_child_context(fs,bytes,v,entry,last);
                    assert(v[entry].heaps == v[last].heaps);
                }
            }
        }
    }
}

/// Follow the count comparison's false branch and build the actual three arguments.
#[verifier::spinoff_prover]
proof fn ordinary_trial_long_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, trial: usize, slots: usize, hard: usize)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_dispatch_code(fs,trial,slots,hard), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        path.v[first].active.id == trial && path.v[first].active.vm.frame.pc == 138,
        path.v[first].active.slots.len() == 14 && path.v[first].active.slots[2].value >= 4,
    ensures ({
        let v = path.v;
        let a = v[first];
        let b = v[first+4];
        let p = v[first+7];
        let l = a.active.slots;
        &&& first+7 < limit && p.active.id == trial && p.active.vm.frame.pc == 156
        &&& p.active.kind(fs) == Call(hard) && p.callers == a.callers && p.heaps == a.heaps
        &&& p.active.slots == l && p.active.vm.stack == b.active.vm.stack.push(l[8]).push(l[0]).push(l[1])
        &&& v[first+3].active.vm.stack.last().value == 0
        &&& string_dispatch(fs,trial,v[first+3],b) && b.active.vm.frame.pc == 153
        &&& forall |pc: int| 138 <= pc < 141 ==>
            #[trigger] ordinary_proper_scalar_edge(fs,v,first,trial,138,pc)
        &&& forall |pc: int| 153 <= pc < 156 ==>
            #[trigger] ordinary_proper_scalar_edge(fs,v,first+4,trial,153,pc)
    }),
{
    reveal(trial_dispatch_code);
    let v = path.v;
    let a = v[first];
    let c = fs[trial as int].code@;
    assert(TRIAL_DISPATCH@[0] == L(Get(2)) && TRIAL_DISPATCH@[1] == L(Push(4))
        && TRIAL_DISPATCH@[2] == Op(11) && TRIAL_DISPATCH@[3] == If(153)
        && TRIAL_DISPATCH@[15] == L(Get(8)) && TRIAL_DISPATCH@[16] == L(Get(0))
        && TRIAL_DISPATCH@[17] == L(Get(1))) by (compute);
    assert(c[138].kind == L(Get(2)) && c[139].kind == L(Push(4))
        && c[140].kind == Op(11) && c[141].kind == If(153));
    assert(c[153].kind == L(Get(8)) && c[154].kind == L(Get(0)) && c[155].kind == L(Get(1)));
    assert forall |pc: int| 138 <= pc < 141 || 153 <= pc < 156 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {}
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,trial,138,141);
    assert(ordinary_proper_scalar_edge(fs,v,first,trial,138,138));
    assert(ordinary_proper_scalar_edge(fs,v,first,trial,138,139));
    assert(ordinary_proper_scalar_edge(fs,v,first,trial,138,140));
    let test = v[first+3];
    assert(v[first+2].active.vm.stack == a.active.vm.stack.push(a.active.slots[2]).push(arg(4)));
    reveal(blank_op);
    assert(crate::audit_rules::word_result(11,a.active.slots[2].value,4,test.active.vm.stack.last().value));
    assert(test.active.vm.stack.last().value == 0);
    RowTrace::parse_recover_line_control(fs,bytes,v,first+3,limit);
    assert(v[first+4].active.vm.frame.pc == 153);
    ordinary_proper_scalar_run(fs,bytes,path,first+4,limit,trial,153,156);
    assert(ordinary_proper_scalar_edge(fs,v,first+4,trial,153,153));
    assert(ordinary_proper_scalar_edge(fs,v,first+4,trial,153,154));
    assert(ordinary_proper_scalar_edge(fs,v,first+4,trial,153,155));
    assert(v[first+7].active.kind(fs) == Call(hard));
}

/// Recover the hard frame's first exit and its actual returned word.
#[verifier::spinoff_prover]
proof fn ordinary_trial_long_return(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    call: int, limit: int, trial: usize, slots: usize, hard: usize) -> (back: int)
    requires vm_prefix(fs,bytes,v), trial_dispatch_code(fs,trial,slots,hard),
        0 <= call < limit < v.len(), v[call].active.id == trial && v[call].active.vm.frame.pc == 156,
        v[limit].callers.len() <= v[call].callers.len(),
    ensures ({
        let e = v[call+1];
        let z = v[back-1];
        let q = v[back];
        &&& call+1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& v[call].call(fs,e) && z.resume(fs,q)
        &&& e.active.id == hard && e.active.vm.frame.pc == 0 && e.active.slots.len() == 16
        &&& e.active.vm.frame.base == e.active.vm.stack.len()
        &&& e.active.vm.frame.depth == v[call].active.vm.frame.depth+1
        &&& e.callers == v[call].callers.push(v[call].active)
        &&& z.active.id == hard && z.callers == e.callers
        &&& z.active.vm.frame.base == e.active.vm.frame.base && z.active.vm.frame.depth == e.active.vm.frame.depth
        &&& z.active.vm.stack == e.active.vm.stack.push(z.active.vm.stack.last())
        &&& z.active.vm.fuel <= e.active.vm.fuel
        &&& q.active.id == trial && q.active.vm.frame.pc == 157 && q.callers == v[call].callers
        &&& q.active.slots == v[call].active.slots && q.active.vm.stack == z.active.vm.stack
        &&& q.active.vm.fuel == z.active.vm.fuel
        &&& (forall |i: int| call+1 <= i < back-1 ==>
            !crate::procedure::buffer_kind((#[trigger] v[i]).active.kind(fs))) ==> z.heaps == e.heaps
    }),
{
    reveal(trial_dispatch_code);
    reveal(last_code);
    assert(fs[trial as int].code@.len() <= usize::MAX);
    assert(v[call].active.kind(fs) == Call(hard));
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    let e = v[call+1];
    let z = v[back-1];
    let q = v[back];
    let saved = v[call].active;
    assert(v[call].call(fs,e) && e.active.id == hard);
    assert(e.callers == v[call].callers.push(saved) && z.callers == e.callers);
    assert(z.callers.last() == saved);
    let n = (back-1) as nat;
    vm_project(fs,bytes,v,n);
    vm_trace(fs,v,n).nested_progress(fs,bytes,n);
    assert(z.active.linked(fs,z.callers,v[0].active));
    assert(z.active.id == hard);
    assert(z.active.vm.frame.base+3 == saved.vm.stack.len());
    assert(z.active.vm.frame.base == e.active.vm.frame.base);
    vm_project(fs,bytes,v,(call+1) as nat);
    assert(z.active.vm.frame.depth == e.active.vm.frame.depth);
    assert forall |i: int| call+1 <= i <= back-1 implies
        e.callers.len() <= (#[trigger] v[i]).callers.len() by {}
    ordinary_slot_child_context(fs,bytes,v,call+1,back-1);
    assert(step_result::<()>(fs,hard as int,z.active.vm,z.active.vm,Ok(ReplayProgress::Returned)));
    assert(z.active.vm.stack.len() == z.active.vm.frame.base+1);
    assert(z.active.vm.stack.take(z.active.vm.frame.base as int) == e.active.vm.stack);
    assert(z.active.vm.stack =~= e.active.vm.stack.push(z.active.vm.stack.last()));
    RowTrace::ordinary_parse_fuel(fs,bytes,v,call+1,back-1);
    assert(q.active.vm.stack == z.active.vm.stack && q.active.vm.fuel == z.active.vm.fuel);
    back
}

/// The observed projection can be used to develop hard children before
/// the full heap equality has been supplied by their actual execution.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_long_span(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, trial: usize, slots: usize, hard: usize)
    -> (out: (LongTrialVisit, TrialDispatch))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_dispatch_code(fs,trial,slots,hard), 0 <= first <= limit < path.v.len(),
        ({
            let v = path.v;
            let a = v[first];
            &&& a.active.id == trial && a.active.vm.frame.pc == 138 && a.active.slots.len() == 14
            &&& a.active.slots[2].value >= 4 && v[limit].callers.len() <= a.callers.len()
            &&& matches!(v.index(limit).active.kind(fs), Return | Finish)
        }),
    ensures ({
        let (visit,r) = out;
        let v = path.v;
        let l = v[first].active.slots;
        let back = visit.back;
        &&& visit.call == first+7 && back+2 <= limit
        &&& visit.on_path(fs,v,first,back+2,r)
        &&& r.code.at.len() == 160 && r.code.ready.len() == 160
        &&& r.start() == v[first] && r.end() == v[back+2]
        &&& r.end().active.id == trial && r.end().active.vm.frame.pc == 159
        &&& r.entered.active.id == hard && r.entered.active.vm.frame.pc == 0
        &&& r.entered.active.slots.len() == 16
        &&& r.entered.active.slots.take(3) == seq![l[8],l[0],l[1]]
        &&& r.exit.active.id == hard && r.exit.callers == r.entered.callers
        &&& r.exit.active.vm.frame.base == r.entered.active.vm.frame.base
        &&& r.exit.active.vm.frame.depth == r.entered.active.vm.frame.depth
        &&& r.exit.active.vm.stack == r.entered.active.vm.stack.push(r.exit.active.vm.stack.last())
        &&& r.exit.active.vm.fuel <= r.entered.active.vm.fuel
        &&& v[visit.call].active.id == trial && v[visit.call].active.kind(fs) == Call(hard)
        &&& v[visit.call].callers == v[first].callers
        &&& r.end().active.slots == l.update(8,r.exit.active.vm.stack.last())
        &&& (forall |i: int| visit.call+1 <= i < back-1 ==>
            !crate::procedure::buffer_kind((#[trigger] v[i]).active.kind(fs))) ==> r.exit.heaps == r.entered.heaps
        &&& r.exit.heaps == r.entered.heaps ==> r.steps(fs,trial,slots,hard)
    }),
{
    let v = path.v;
    let a = v[first];
    let l = a.active.slots;
    ordinary_trial_long_head(fs,bytes,path,first,limit,trial,slots,hard);
    let call = first+7;
    let back = ordinary_trial_long_return(fs,bytes,v,call,limit,trial,slots,hard);
    let entered = v[call+1];
    let exit = v[back-1];
    let c = fs[trial as int].code@;
    reveal(trial_dispatch_code);
    assert(TRIAL_DISPATCH@[19] == L(Set(8)) && TRIAL_DISPATCH@[20] == End(None)) by (compute);
    assert(c[157].kind == L(Set(8)) && c[158].kind == End(None));
    assert forall |pc: int| pc == 157 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {}
    ordinary_proper_scalar_run(fs,bytes,path,back,limit,trial,157,158);
    RowTrace::parse_recover_line_control(fs,bytes,v,back+1,limit);
    assert(v[back+2].active.vm.frame.pc == 159);
    assert(ordinary_proper_scalar_edge(fs,v,back,trial,157,157));
    assert(v[back+2].active.slots == l.update(8,exit.active.vm.stack.last()));

    let args = seq![l[8],l[0],l[1]];
    assert(entered.active.vm.frame.base == v[first+4].active.vm.stack.len());
    assert forall |i: int| 0 <= i < 3 implies entered.active.slots.take(3)[i] == args[i] by {
        let base = entered.active.vm.frame.base as int;
        assert(entered.active.slots[i] == v[call].active.vm.stack[base+i]);
    }
    assert(entered.active.slots.take(3) =~= args);

    let at = Seq::new(160, |pc: int| {
        if 138 <= pc <= 141 {v[first+pc-138]}
        else if 153 <= pc <= 156 {v[first+4+pc-153]}
        else if 157 <= pc <= 159 {v[back+pc-157]}
        else {a}
    });
    let code = SumPart {at,ready:Seq::new(160, |pc: int| at[pc].active.vm)};
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 138 <= pc < 141 || 153 <= pc < 156 || pc == 157
        implies #[trigger] code.edge(fs,trial,pc) by {
        let (start,lo) = if pc < 141 {(first,138int)}
            else if pc < 156 {(first+4,153int)} else {(back,157int)};
        assert(ordinary_proper_scalar_edge(fs,v,start,trial,lo,pc));
        assert(at[pc] == v[start+pc-lo] && at[pc+1] == v[start+pc-lo+1]);
    }
    let r = TrialDispatch {code,entered,exit};
    let visit = LongTrialVisit {call,back};
    assert(visit.on_path(fs,v,first,back+2,r));
    if exit.heaps == entered.heaps {
        assert(code.steps(fs,trial,138,141) && code.steps(fs,trial,153,156)
            && code.steps(fs,trial,157,158));
        assert(at[141].active.vm.stack.last().value == 0);
        assert(string_dispatch(fs,trial,at[141],at[153]) && string_dispatch(fs,trial,at[158],at[159]));
        assert(r.steps(fs,trial,slots,hard)) by { reveal(TrialDispatch::steps); }
    }
    (visit,r)
}

/// Certify the long dispatch using the actual heap history of its hard frame.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_long_dispatch(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, trial: usize, slots: usize, hard: usize)
    -> (out: (LongTrialVisit, TrialDispatch))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_dispatch_code(fs,trial,slots,hard), 0 <= first <= limit < path.v.len(),
        ordinary_long_heap_window(fs,path.v,first,limit,trial,hard),
        ({
            let v = path.v;
            let a = v[first];
            &&& a.active.id == trial && a.active.vm.frame.pc == 138 && a.active.slots.len() == 14
            &&& a.active.slots[2].value >= 4 && v[limit].callers.len() <= a.callers.len()
            &&& matches!(v.index(limit).active.kind(fs), Return | Finish)
        }),
    ensures ({
        let (visit,r) = out;
        let v = path.v;
        let back = visit.back;
        let l = v[first].active.slots;
        &&& visit.call == first+7 && back+2 <= limit && visit.on_path(fs,v,first,back+2,r)
        &&& r.code.at.len() == 160 && r.code.ready.len() == 160
        &&& r.steps(fs,trial,slots,hard) && r.start() == v[first] && r.end() == v[back+2]
        &&& v[visit.call].active.id == trial
        &&& r.end().active.id == trial && r.end().active.vm.frame.pc == 159
        &&& r.end().active.slots == l.update(8,r.exit.active.vm.stack.last())
        &&& r.end().callers == v[first].callers && r.end().heaps == v[first].heaps
        &&& r.entered.active.id == hard && r.entered.active.vm.frame.pc == 0
        &&& r.entered.active.slots.len() == 16
        &&& r.entered.active.slots.take(3) == seq![l[8],l[0],l[1]]
        &&& r.entered.active.vm.stack == v[first].active.vm.stack
        &&& r.exit.active.id == hard && r.exit.callers == r.entered.callers && r.exit.heaps == r.entered.heaps
        &&& r.cost() == 14 + r.entered.active.vm.fuel - r.exit.active.vm.fuel
        &&& sum_frame(v[first],v[back+2],159,r.cost())
    }),
{
    let v = path.v;
    let (visit,r) = ordinary_trial_long_span(fs,bytes,path,first,limit,trial,slots,hard);
    let call = visit.call;
    let back = visit.back;
    assert(v[call].active.id == trial && v[call].active.kind(fs) == Call(hard));
    assert(v[call+1].heaps == v[back-1].heaps);
    assert(r.steps(fs,trial,slots,hard));
    r.advance(fs,trial,slots,hard);
    (visit,r)
}

#[verifier::spinoff_prover]
proof fn ordinary_long_heap_window_suffix(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, next: int, limit: int, trial: usize, hard: usize)
    requires 0 <= first <= next <= limit < v.len(), v[next].callers == v[first].callers,
        ordinary_long_heap_window(fs,v,first,limit,trial,hard),
    ensures ordinary_long_heap_window(fs,v,next,limit,trial,hard),
{
}

#[verifier::spinoff_prover]
proof fn ordinary_proper_long_prepend_steps(fs: Seq<Function>, id: usize, neg: usize,
    slots: usize, hard: usize, guard: EuclidGuard, round: TrialDispatch,
    rest: ProperScan, scan: ProperScan)
    requires rest.steps(fs,id,neg,slots,hard),
        guard.scan_steps(fs,id,neg,round.start(),false,132),
        round.steps(fs,id,slots,hard), round.tail_steps(fs,id,rest.start(),false),
        scan == (ProperScan {visits:seq![guard]+rest.visits, rounds:seq![round]+rest.rounds,..rest}),
    ensures scan.steps(fs,id,neg,slots,hard),
{
    reveal(ProperScan::steps);
    let n = scan.rounds.len() as int;
    assert forall |j: int| 0 <= j < n implies {
        let r = #[trigger] scan.rounds[j];
        let done = scan.full && j+1 == n;
        let to = if done {scan.returned} else {scan.visits[j+1].head};
        &&& scan.visits[j].scan_steps(fs,id,neg,r.start(),false,132)
        &&& r.steps(fs,id,slots,hard) && r.tail_steps(fs,id,to,done)
    } by {
        if j == 0 {
            assert(scan.rounds[0] == round && scan.visits[0] == guard);
            assert(!(scan.full && n == 1) && scan.visits[1].head == rest.start());
        } else {
            assert(scan.rounds[j] == rest.rounds[j-1] && scan.visits[j] == rest.visits[j-1]);
            let r = rest.rounds[j-1];
            let done = rest.full && j == rest.rounds.len();
            let to = if done {rest.returned} else {rest.visits[j].head};
            assert(rest.visits[j-1].scan_steps(fs,id,neg,r.start(),false,132));
            assert(r.steps(fs,id,slots,hard) && r.tail_steps(fs,id,to,done));
            if !done { assert(scan.visits[j+1] == rest.visits[j]); }
        }
    }
}

spec fn ordinary_long_adjacent(visits: Seq<LongTrialVisit>, j: int) -> bool {
    visits[j].back < visits[j+1].call
}

spec fn ordinary_long_scan_rounds(fs: Seq<Function>, v: Seq<RowPoint>, first: int, finish: int,
    id: usize, hard: usize, scan: ProperScan, visits: Seq<LongTrialVisit>) -> bool {
    &&& visits.len() == scan.rounds.len()
    &&& forall |j: int| 0 <= j < visits.len() ==> {
        let visit = #[trigger] visits[j];
        let r = scan.rounds[j];
        &&& visit.on_path(fs,v,first,finish,r)
        &&& v[visit.call].active.id == id
        &&& r.entered.active.id == hard && r.exit.active.id == hard
        &&& r.entered.active.vm.frame.pc == 0 && r.entered.active.slots.len() == 16
        &&& r.exit.callers == r.entered.callers && r.exit.heaps == r.entered.heaps
    }
    &&& forall |j: int| 0 <= j < visits.len()-1 ==>
        #[trigger] ordinary_long_adjacent(visits,j)
}

#[verifier::spinoff_prover]
proof fn ordinary_proper_long_prepend_visits(fs: Seq<Function>, v: Seq<RowPoint>, first: int,
    next: int, finish: int, id: usize, hard: usize, visit: LongTrialVisit, round: TrialDispatch,
    rest: ProperScan, rest_visits: Seq<LongTrialVisit>, scan: ProperScan, visits: Seq<LongTrialVisit>)
    requires 0 <= first < next < finish < v.len(),
        visit.on_path(fs,v,first,next,round), v[visit.call].active.id == id,
        round.entered.active.id == hard && round.exit.active.id == hard,
        round.entered.active.vm.frame.pc == 0 && round.entered.active.slots.len() == 16,
        round.exit.callers == round.entered.callers && round.exit.heaps == round.entered.heaps,
        ordinary_long_scan_rounds(fs,v,next,finish,id,hard,rest,rest_visits),
        scan.rounds == seq![round]+rest.rounds, visits == seq![visit]+rest_visits,
    ensures ordinary_long_scan_rounds(fs,v,first,finish,id,hard,scan,visits),
{
    assert forall |j: int| 0 <= j < visits.len() implies {
        let stored = #[trigger] visits[j];
        let r = scan.rounds[j];
        &&& stored.on_path(fs,v,first,finish,r)
        &&& v[stored.call].active.id == id
        &&& r.entered.active.id == hard && r.exit.active.id == hard
        &&& r.entered.active.vm.frame.pc == 0 && r.entered.active.slots.len() == 16
        &&& r.exit.callers == r.entered.callers && r.exit.heaps == r.entered.heaps
    } by {
        if j == 0 {
            assert(visits[0] == visit && scan.rounds[0] == round);
        } else {
            assert(visits[j] == rest_visits[j-1] && scan.rounds[j] == rest.rounds[j-1]);
            assert(rest_visits[j-1].on_path(fs,v,next,finish,rest.rounds[j-1]));
        }
    }
    assert forall |j: int| 0 <= j < visits.len()-1 implies
        #[trigger] ordinary_long_adjacent(visits,j) by {
        if j == 0 {
            assert(rest_visits[0].on_path(fs,v,next,finish,rest.rounds[0]));
            assert(visits[0] == visit && visits[1] == rest_visits[0]);
            assert(visit.back < next && next <= rest_visits[0].call);
        } else {
            assert(visits[j] == rest_visits[j-1] && visits[j+1] == rest_visits[j]);
            assert(0 <= j-1 < rest_visits.len()-1);
            let k = j-1;
            assert(k+1 == j);
            assert(ordinary_long_adjacent(rest_visits,k));
        }
    }
}


/// Follow the next nonzero long round until the output entry or the next guard.
// Replace ordinary_proper_long_round and its preceding attribute/comment.
// These helpers stay in leaf_clock_hard's existing verus! block.

/// Read only the two call/resume snapshots from the preserved 160-point table.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_round_call_points(fs: Seq<Function>, id: usize,
    slots: usize, hard: usize, dispatch: TrialDispatch, round: TrialDispatch)
    requires round.steps(fs,id,slots,hard),
        round.code.at.take(160) == dispatch.code.at,
    ensures round.code.at[156] == dispatch.code.at[156],
        round.code.at[157] == dispatch.code.at[157],
{
    let at = round.code.at;
    assert(at.len() >= 160) by { reveal(TrialDispatch::steps); }
    assert(at.take(160)[156] == at[156]);
    assert(at.take(160)[157] == at[157]);
}

/// Keep the original hard entry, first exit and PC157 resume across the tail.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_round_transfer(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, target: int, next: int, visit: LongTrialVisit,
    dispatch: TrialDispatch, round: TrialDispatch)
    requires 0 <= first <= target, visit.back+2 < next < v.len(),
        visit.on_path(fs,v,target,visit.back+2,dispatch),
        round.code.at[156] == dispatch.code.at[156] && round.code.at[157] == dispatch.code.at[157],
        round.entered == dispatch.entered && round.exit == dispatch.exit,
    ensures visit.on_path(fs,v,first,next,round),
{
    assert(round.code.at[156] == v[visit.call] && round.code.at[157] == v[visit.back]);
    assert(round.entered == v[visit.call+1] && round.exit == v[visit.back-1]);
    assert(round.exit.resume(fs,v[visit.back]));
}

/// The parent keeps slot2 and its saved frame on both decoded tail arms.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_round_endpoint(a: RowPoint, b: RowPoint, full: bool)
    requires a.active.slots.len() == 14, b.heaps == a.heaps,
        if full {
            sum_frame(a,b,174,7) && b.active.slots == a.active.slots
        } else {
            let l = a.active.slots;
            let m = b.active.slots;
            &&& sum_frame(a,b,132,18) && m.len() == 14
            &&& m == l.update(0,l[1]).update(1,m[5]).update(5,m[5])
        },
    ensures b.active.id == a.active.id && b.callers == a.callers && b.heaps == a.heaps,
        b.active.slots.len() == 14 && b.active.slots[2] == a.active.slots[2],
        b.active.vm.frame.pc == (if full {174int} else {132int}),
{
    if !full {
        let l = a.active.slots;
        let m = b.active.slots;
        let updated = l.update(0,l[1]).update(1,m[5]).update(5,m[5]);
        assert(updated[2] == l[2]);
    }
}

#[verifier::opaque]
spec fn ordinary_proper_long_round_ready(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, target: int, limit: int, id: usize, slots: usize, hard: usize,
    visit: LongTrialVisit, dispatch: TrialDispatch) -> bool
{
    let end = visit.back+2;
    let a = v[first];
    let b = v[end];
    &&& 0 <= first < target < end <= limit < v.len()
    &&& matches!(v.index(limit).active.kind(fs), Return | Finish)
    &&& visit.on_path(fs,v,target,end,dispatch) && v[visit.call].active.id == id
    &&& dispatch.code.at.len() == 160 && dispatch.code.ready.len() == 160
    &&& dispatch.steps(fs,id,slots,hard)
    &&& dispatch.start() == v[target] && dispatch.end() == b
    &&& dispatch.entered.active.id == hard && dispatch.exit.active.id == hard
    &&& dispatch.entered.active.vm.frame.pc == 0 && dispatch.entered.active.slots.len() == 16
    &&& dispatch.exit.callers == dispatch.entered.callers && dispatch.exit.heaps == dispatch.entered.heaps
    &&& b.active.id == id && b.active.vm.frame.pc == 159 && b.active.slots.len() == 14
    &&& b.active.slots[1].value > 0 && b.active.slots[2] == a.active.slots[2]
    &&& b.callers == a.callers && b.heaps == a.heaps
}

/// Isolate the dispatch and its slot8 write from the PC159 tail.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_round_prepare(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, target: int, limit: int, id: usize, slots: usize, hard: usize)
    -> (out: (LongTrialVisit, TrialDispatch))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_dispatch_code(fs,id,slots,hard),
        0 <= first < target <= limit < path.v.len(),
        ordinary_long_heap_window(fs,path.v,first,limit,id,hard),
        ({
            let v = path.v;
            let a = v[first];
            let t = v[target];
            &&& a.active.id == id && a.active.slots.len() == 14
            &&& a.active.slots[1].value > 0 && a.active.slots[2].value >= 4
            &&& t.active.id == id && t.active.vm.frame.pc == 138 && t.active.slots == a.active.slots
            &&& t.callers == a.callers && t.heaps == a.heaps
            &&& v[limit].callers.len() <= a.callers.len()
            &&& matches!(v.index(limit).active.kind(fs), Return | Finish)
        }),
    ensures ordinary_proper_long_round_ready(fs,path.v,first,target,limit,id,slots,hard,out.0,out.1),
{
    let v = path.v;
    ordinary_long_heap_window_suffix(fs,v,first,target,limit,id,hard);
    let (visit,dispatch) = ordinary_trial_long_dispatch(fs,bytes,path,target,limit,id,slots,hard);
    let l = v[target].active.slots;
    let updated = l.update(8,dispatch.exit.active.vm.stack.last());
    assert(updated.len() == l.len() && updated[1] == l[1] && updated[2] == l[2]);
    assert(ordinary_proper_long_round_ready(fs,v,first,target,limit,id,slots,hard,visit,dispatch))
        by { reveal(ordinary_proper_long_round_ready); }
    (visit,dispatch)
}

/// Project the original PC159 tail and consume the independent transfers.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_round_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, target: int, limit: int, id: usize, neg: usize, slots: usize, hard: usize,
    visit: LongTrialVisit, dispatch: TrialDispatch)
    -> (out: (int, bool, LongTrialVisit, TrialDispatch))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        proper_scan_code(fs,id,neg),
        ordinary_proper_long_round_ready(fs,path.v,first,target,limit,id,slots,hard,visit,dispatch),
    ensures ({
        let (next,full,visit,round) = out;
        let v = path.v;
        let p = v[next];
        &&& target < next <= limit && round.start() == v[target]
        &&& visit.on_path(fs,v,first,next,round) && v[visit.call].active.id == id
        &&& round.entered.active.id == hard && round.exit.active.id == hard
        &&& round.entered.active.vm.frame.pc == 0 && round.entered.active.slots.len() == 16
        &&& round.exit.callers == round.entered.callers && round.exit.heaps == round.entered.heaps
        &&& round.steps(fs,id,slots,hard) && round.tail_steps(fs,id,p,full)
        &&& p.active.id == id && p.callers == v[first].callers && p.heaps == v[first].heaps
        &&& p.active.slots.len() == 14 && p.active.slots[2] == v[first].active.slots[2]
        &&& p.active.vm.frame.pc == (if full {174int} else {132int})
    }),
{
    reveal(ordinary_proper_long_round_ready);
    let v = path.v;
    let end = visit.back+2;
    let full = v[end].active.slots[8].value == 65280;
    let (next,round) = ordinary_proper_trial_tail(fs,bytes,path,end,limit,id,neg,slots,hard,dispatch);
    assert(end < next);
    ordinary_proper_long_round_call_points(fs,id,slots,hard,dispatch,round);
    ordinary_proper_long_round_transfer(fs,v,first,target,next,visit,dispatch,round);
    ordinary_proper_long_round_endpoint(v[end],v[next],full);
    (next,full,visit,round)
}

/// Follow the next nonzero long round until the output entry or the next guard.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_round(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, target: int, limit: int, id: usize, neg: usize, slots: usize, hard: usize)
    -> (out: (int, bool, LongTrialVisit, TrialDispatch))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        proper_scan_code(fs,id,neg), trial_dispatch_code(fs,id,slots,hard),
        0 <= first < target <= limit < path.v.len(),
        ordinary_long_heap_window(fs,path.v,first,limit,id,hard),
        ({
            let v = path.v;
            let a = v[first];
            let t = v[target];
            &&& a.active.id == id && a.active.slots.len() == 14
            &&& a.active.slots[1].value > 0 && a.active.slots[2].value >= 4
            &&& t.active.id == id && t.active.vm.frame.pc == 138 && t.active.slots == a.active.slots
            &&& t.callers == a.callers && t.heaps == a.heaps
            &&& v[limit].callers.len() <= a.callers.len()
            &&& matches!(v.index(limit).active.kind(fs), Return | Finish)
        }),
    ensures ({
        let (next,full,visit,round) = out;
        let v = path.v;
        let p = v[next];
        &&& target < next <= limit && round.start() == v[target]
        &&& visit.on_path(fs,v,first,next,round) && v[visit.call].active.id == id
        &&& round.entered.active.id == hard && round.exit.active.id == hard
        &&& round.entered.active.vm.frame.pc == 0 && round.entered.active.slots.len() == 16
        &&& round.exit.callers == round.entered.callers && round.exit.heaps == round.entered.heaps
        &&& round.steps(fs,id,slots,hard) && round.tail_steps(fs,id,p,full)
        &&& p.active.id == id && p.callers == v[first].callers && p.heaps == v[first].heaps
        &&& p.active.slots.len() == 14 && p.active.slots[2] == v[first].active.slots[2]
        &&& p.active.vm.frame.pc == (if full {174int} else {132int})
    }),
{
    let (visit,dispatch) = ordinary_proper_long_round_prepare(fs,bytes,path,first,target,limit,id,slots,hard);
    ordinary_proper_long_round_tail(fs,bytes,path,first,target,limit,id,neg,slots,hard,visit,dispatch)
}

/// The zero-divisor guard already reaches the shared actual output.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_empty(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, target: int, limit: int, id: usize, neg: usize, slots: usize, hard: usize,
    guard: EuclidGuard) -> (out: (int, ProperScan, Seq<LongTrialVisit>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        proper_scan_code(fs,id,neg), 0 <= first < target <= limit < path.v.len(),
        path.v[target].active.id == id && path.v[target].active.vm.frame.pc == 174,
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        guard.head == path.v[first], guard.scan_steps(fs,id,neg,path.v[target],true,132),
    ensures ({
        let (finish,scan,visits) = out;
        let v = path.v;
        &&& first < finish <= limit && scan.visits.len() > 0
        &&& scan.start() == v[first] && scan.exit == v[finish]
        &&& scan.exit.active.id == id && scan.exit.active.vm.frame.pc == 177
        &&& scan.steps(fs,id,neg,slots,hard) && visits.len() == 0 && scan.rounds.len() == 0
    }),
{
    let v = path.v;
    let output = ordinary_proper_output(fs,bytes,path,target,limit,id,neg);
    let scan = ProperScan {
        visits: seq![guard], rounds: seq![], returned: v[target],
        output, exit: v[target+3], full: false,
    };
    reveal(ProperScan::steps);
    (target+3,scan,seq![])
}

/// The saturated final round carries its original visit and reaches output.
#[verifier::spinoff_prover]
proof fn ordinary_proper_long_full(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, target: int, limit: int, id: usize, neg: usize, slots: usize, hard: usize,
    guard: EuclidGuard, visit: LongTrialVisit, round: TrialDispatch) -> (out: (int, ProperScan, Seq<LongTrialVisit>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        proper_scan_code(fs,id,neg), 0 <= first < target <= limit < path.v.len(),
        path.v[target].active.id == id && path.v[target].active.vm.frame.pc == 174,
        matches!(path.v.index(limit).active.kind(fs), Return | Finish),
        guard.head == path.v[first], guard.scan_steps(fs,id,neg,round.start(),false,132),
        visit.on_path(fs,path.v,first,target,round), path.v[visit.call].active.id == id,
        round.steps(fs,id,slots,hard) && round.tail_steps(fs,id,path.v[target],true),
        round.entered.active.id == hard && round.exit.active.id == hard,
        round.entered.active.vm.frame.pc == 0 && round.entered.active.slots.len() == 16,
        round.exit.callers == round.entered.callers && round.exit.heaps == round.entered.heaps,
    ensures ({
        let (finish,scan,visits) = out;
        let v = path.v;
        &&& first < finish <= limit && scan.visits.len() > 0
        &&& scan.start() == v[first] && scan.exit == v[finish]
        &&& scan.exit.active.id == id && scan.exit.active.vm.frame.pc == 177
        &&& scan.steps(fs,id,neg,slots,hard)
        &&& visits.len() == 1 && scan.rounds.len() == 1
        &&& visits[0] == visit && scan.rounds[0] == round
        &&& visit.on_path(fs,v,first,finish,round)
    }),
{
    let v = path.v;
    let output = ordinary_proper_output(fs,bytes,path,target,limit,id,neg);
    let scan = ProperScan {
        visits: seq![guard], rounds: seq![round], returned: v[target],
        output, exit: v[target+3], full: true,
    };
    reveal(ProperScan::steps);
    (target+3,scan,seq![visit])
}

/// Recover every actual long PC156 visit and the enclosing ProperScan.
/// The PC132 guard, PC159 tail and PC174 output use the existing proofs.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_proper_long_scan(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, slots: usize, hard: usize)
    -> (out: (int, ProperScan, Seq<LongTrialVisit>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        proper_scan_code(fs,id,neg), trial_dispatch_code(fs,id,slots,hard),
        0 <= first <= limit < path.v.len(), ordinary_long_heap_window(fs,path.v,first,limit,id,hard),
        ({
            let a = path.v[first];
            let end = path.v[limit];
            &&& a.active.id == id && a.active.vm.frame.pc == 132 && a.active.slots.len() == 14
            &&& a.active.slots[2].value >= 4 && end.callers.len() <= a.callers.len()
            &&& matches!(end.active.kind(fs), Return | Finish)
        }),
    ensures ({
        let (finish,scan,visits) = out;
        let v = path.v;
        &&& first < finish <= limit && scan.visits.len() > 0
        &&& scan.start() == v[first] && scan.exit == v[finish]
        &&& scan.exit.active.id == id && scan.exit.active.vm.frame.pc == 177
        &&& scan.steps(fs,id,neg,slots,hard)
        &&& visits.len() == scan.rounds.len()
        &&& forall |j: int| 0 <= j < visits.len() ==> {
            let visit = #[trigger] visits[j];
            let r = scan.rounds[j];
            &&& visit.on_path(fs,v,first,finish,r)
            &&& v[visit.call].active.id == id
            &&& r.entered.active.id == hard && r.exit.active.id == hard
            &&& r.entered.active.vm.frame.pc == 0 && r.entered.active.slots.len() == 16
            &&& r.exit.callers == r.entered.callers && r.exit.heaps == r.entered.heaps
        }
        &&& forall |j: int| 0 <= j < visits.len()-1 ==>
            (#[trigger] visits[j]).back < (#[trigger] visits[j+1]).call
    }),
    decreases limit-first,
{
    let v = path.v;
    let a = v[first];
    let (target,guard) = ordinary_proper_guard(fs,bytes,path,first,limit,id,neg,132,1,174);
    if a.active.slots[1].value == 0 {
        return ordinary_proper_long_empty(fs,bytes,path,first,target,limit,id,neg,slots,hard,guard);
    }

    let (next,full,visit,round) = ordinary_proper_long_round(
        fs,bytes,path,first,target,limit,id,neg,slots,hard);
    assert(guard.scan_steps(fs,id,neg,round.start(),false,132));
    if full {
        return ordinary_proper_long_full(fs,bytes,path,first,next,limit,id,neg,slots,hard,guard,visit,round);
    }

    assert(first < next <= limit && v[next].callers == a.callers);
    assert(v[next].active.slots[2] == a.active.slots[2]);
    ordinary_long_heap_window_suffix(fs,v,first,next,limit,id,hard);
    let (finish,rest,rest_visits) = ordinary_proper_long_scan(fs,bytes,path,next,limit,id,neg,slots,hard);
    let scan = ProperScan {
        visits: seq![guard] + rest.visits,
        rounds: seq![round] + rest.rounds,
        ..rest
    };
    let visits = seq![visit] + rest_visits;
    assert forall |j: int| 0 <= j < rest_visits.len()-1 implies
        #[trigger] ordinary_long_adjacent(rest_visits,j) by {
        assert(rest_visits[j].back < rest_visits[j+1].call);
    }
    ordinary_proper_long_prepend_steps(fs,id,neg,slots,hard,guard,round,rest,scan);
    ordinary_proper_long_prepend_visits(fs,v,first,next,finish,id,hard,visit,round,
        rest,rest_visits,scan,visits);
    assert forall |j: int| 0 <= j < visits.len()-1 implies
        (#[trigger] visits[j]).back < (#[trigger] visits[j+1]).call by {
        assert(ordinary_long_adjacent(visits,j));
    }
    (finish,scan,visits)
}


// Insert in the existing leaf_clock_hard verus! block, beside the ordinary
// scalar and child-call projection helpers. The caller supplies actual trial PC0.
// Only executed PCs are used by the path contracts; unused indices are fillers.

spec fn ordinary_trial_start_part(at: Seq<RowPoint>) -> SumPart {
    SumPart { at, ready: Seq::new(at.len(), |pc: int| at[pc].active.vm) }
}

#[verifier::spinoff_prover]
proof fn ordinary_trial_start_table(fs: Seq<Function>, id: usize, neg: usize)
    requires trial_start_code(fs,id,neg),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() > 46 && neg_code(fs,neg)
        &&& c[5].kind == Kind::Call(neg) && c[6].kind == Kind::If(42)
        &&& c[7].kind == Kind::Local(Local::Push(20224)) && c[9].kind == Kind::Local(Local::Push(18))
        &&& c[12].kind == Kind::If(16) && c[15].kind == Kind::End(None)
        &&& c[19].kind == Kind::If(23) && c[22].kind == Kind::End(None)
        &&& c[16].kind == Kind::Local(Local::Push(21)) && c[23].kind == Kind::Local(Local::Get(2))
        &&& c[26].kind == Kind::If(41) && c[36].kind == Kind::If(40)
        &&& c[39].kind == Kind::End(None) && c[40].kind == Kind::End(None) && c[41].kind == Kind::End(None)
        &&& c[42].kind == Kind::Local(Local::Get(0)) && c[46].kind == Kind::Loop
        &&& forall |pc: int| 0 <= pc < 5 || 7 <= pc < 12 || 13 <= pc < 15
            || 16 <= pc < 19 || 20 <= pc < 22 || 23 <= pc < 26 || 27 <= pc < 36
            || 37 <= pc < 39 || 42 <= pc < 46 ==> {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
    }),
{
    use Kind::{Local as L, Op, Call, If, End};
    use Local::{Get, Push, Set};
    reveal(trial_start_code);
    let c = fs[id as int].code@;
    let head = seq![L(Get(2)), L(Push(4)), Op(11), L(Set(10)), L(Get(10)), Call(0), If(42)];
    let preset = seq![
        L(Push(20224)), L(Set(8)), L(Push(18)), L(Get(2)), Op(11), If(16),
        L(Push(24320)), L(Set(8)), End(None), L(Push(21)), L(Get(2)), Op(11), If(23),
        L(Push(57088)), L(Set(8)), End(None),
    ];
    let tail = seq![
        L(Get(2)), L(Push(4)), Op(10), If(41),
        L(Get(1)), L(Push(9223372036854775809)), Op(10),
        L(Get(0)), L(Get(1)), Op(1), L(Push(4611686018427387905)), Op(10), Op(7), If(40),
        L(Push(18176)), L(Set(8)), End(None), End(None), End(None),
        L(Get(0)), L(Set(3)), L(Get(1)), L(Set(4)),
    ];
    assert(TRIAL_START@.subrange(0,7) == head) by (compute);
    assert(TRIAL_START@.subrange(7,23) == preset) by (compute);
    assert(TRIAL_START@.subrange(23,46) == tail) by (compute);
    assert forall |pc: int| 0 <= pc < 5 || 7 <= pc < 12 || 13 <= pc < 15
        || 16 <= pc < 19 || 20 <= pc < 22 || 23 <= pc < 26 || 27 <= pc < 36
        || 37 <= pc < 39 || 42 <= pc < 46 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[pc].kind == if pc < 7 {head[pc]} else if pc < 23 {preset[pc-7]} else {tail[pc-23]});
    }
}

proof fn ordinary_trial_start_copy_edges(fs: Seq<Function>, id: usize, source: SumPart,
    target: SumPart, lo: int, hi: int)
    requires forall |pc: int| lo <= pc <= hi ==> (#[trigger] target.at[pc]) == source.at[pc],
        forall |pc: int| lo <= pc < hi ==> (#[trigger] target.ready[pc]) == source.ready[pc],
    ensures forall |pc: int| lo <= pc < hi && source.edge(fs,id,pc) ==> #[trigger] target.edge(fs,id,pc),
{
    reveal(SumPart::edge);
    assert forall |pc: int| lo <= pc < hi && source.edge(fs,id,pc)
        implies #[trigger] target.edge(fs,id,pc) by {
        assert(target.at[pc] == source.at[pc] && target.at[pc+1] == source.at[pc+1]);
        assert(target.ready[pc] == source.ready[pc]);
    }
}

/// One actual threshold at PC12 or PC19. A taken arm includes its End.
#[verifier::spinoff_prover]
proof fn ordinary_trial_start_threshold_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, pc: int) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_start_code(fs,id,neg), 0 <= first < limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        pc == 9 || pc == 16,
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == pc,
    ensures ({
        let (next,part) = out;
        &&& first < next < limit && part.at.len() == 47
        &&& part == ordinary_trial_start_part(part.at)
        &&& part.at[pc] == path.v[first] && part.at[pc+7] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == pc+7
        &&& part.trial_start_threshold(fs,id,pc)
    }),
{
    ordinary_trial_start_table(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,pc,pc+3);
    let test = first+3;
    let take = v[test].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,test,limit);
    let arm = test+1;
    let next = if take {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,pc+4,pc+6);
        RowTrace::parse_recover_line_control(fs,bytes,v,arm+2,limit);
        arm+3
    } else { arm };
    assert(v[next].active.vm.frame.pc == pc+7);
    assert(v[next].active.kind(fs) is Local && next < limit);
    let at = Seq::new(47, |p: int| {
        if pc <= p <= pc+3 {v[first+p-pc]}
        else if take && pc+4 <= p <= pc+6 {v[arm+p-(pc+4)]}
        else if p == pc+7 {v[next]}
        else {v[first]}
    });
    let part = ordinary_trial_start_part(at);
    ordinary_short_shifted_line(fs,v,part,first,id,pc,pc+3);
    assert(part.trial_start_if(fs,id,pc+3,pc+7));
    if take {
        ordinary_short_shifted_line(fs,v,part,arm,id,pc+4,pc+6);
        assert(string_dispatch(fs,id,at[pc+6],at[pc+7]));
        assert(part.trial_start_write(fs,id,pc+4));
    }
    assert(part.trial_start_threshold(fs,id,pc));
    (next,part)
}

spec fn ordinary_trial_start_exception_steps(fs: Seq<Function>, id: usize, part: SumPart) -> bool {
    &&& part.steps(fs,id,23,26) && part.trial_start_if(fs,id,26,41)
    &&& part.trial_start_taken(26) ==> part.trial_start_four(fs,id)
    &&& string_dispatch(fs,id,part.at[41],part.at[42])
}

/// The actual PC26 and PC36 choices. All paths traverse the End at PC41.
#[verifier::spinoff_prover]
proof fn ordinary_trial_start_exception_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_start_code(fs,id,neg), 0 <= first < limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 23,
    ensures ({
        let (next,part) = out;
        &&& first < next < limit && part.at.len() == 47
        &&& part == ordinary_trial_start_part(part.at)
        &&& part.at[23] == path.v[first] && part.at[42] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 42
        &&& ordinary_trial_start_exception_steps(fs,id,part)
    }),
{
    ordinary_trial_start_table(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,23,26);
    let q26 = first+3;
    let four = v[q26].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q26,limit);
    let q27 = q26+1;
    let q36 = q27+9;
    let q37 = q36+1;
    let (q41,hit,q40) = if four {
        ordinary_proper_scalar_run(fs,bytes,path,q27,limit,id,27,36);
        let hit = v[q36].active.vm.stack.last().value != 0;
        RowTrace::parse_recover_line_control(fs,bytes,v,q36,limit);
        let q40 = if hit {
            ordinary_proper_scalar_run(fs,bytes,path,q37,limit,id,37,39);
            RowTrace::parse_recover_line_control(fs,bytes,v,q37+2,limit);
            q37+3
        } else { q37 };
        assert(v[q40].active.vm.frame.pc == 40);
        RowTrace::parse_recover_line_control(fs,bytes,v,q40,limit);
        (q40+1,hit,q40)
    } else { (q27,false,q27) };
    assert(v[q41].active.vm.frame.pc == 41);
    RowTrace::parse_recover_line_control(fs,bytes,v,q41,limit);
    let next = q41+1;
    assert(v[next].active.vm.frame.pc == 42 && v[next].active.kind(fs) is Local);
    assert(next < limit);

    let at = Seq::new(47, |pc: int| {
        if 23 <= pc <= 26 {v[first+pc-23]}
        else if four && 27 <= pc <= 36 {v[q27+pc-27]}
        else if four && hit && 37 <= pc <= 39 {v[q37+pc-37]}
        else if four && pc == 40 {v[q40]}
        else if pc == 41 {v[q41]}
        else if pc == 42 {v[next]}
        else {v[first]}
    });
    let part = ordinary_trial_start_part(at);
    ordinary_short_shifted_line(fs,v,part,first,id,23,26);
    assert(part.trial_start_if(fs,id,26,41));
    if four {
        ordinary_short_shifted_line(fs,v,part,q27,id,27,36);
        assert(part.trial_start_if(fs,id,36,40));
        if hit {
            ordinary_short_shifted_line(fs,v,part,q37,id,37,39);
            assert(string_dispatch(fs,id,at[39],at[40]));
            assert(part.trial_start_write(fs,id,37));
        }
        assert(string_dispatch(fs,id,at[40],at[41]));
        assert(part.trial_start_four(fs,id));
    }
    assert(ordinary_trial_start_exception_steps(fs,id,part));
    (next,part)
}

spec fn ordinary_trial_start_preset_steps(fs: Seq<Function>, id: usize, part: SumPart) -> bool {
    &&& part.steps(fs,id,7,9)
    &&& part.trial_start_threshold(fs,id,9) && part.trial_start_threshold(fs,id,16)
    &&& ordinary_trial_start_exception_steps(fs,id,part)
}

#[verifier::spinoff_prover]
proof fn ordinary_trial_start_preset_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_start_code(fs,id,neg), 0 <= first < limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 7,
    ensures ({
        let (next,part) = out;
        &&& first < next < limit && part.at.len() == 47
        &&& part == ordinary_trial_start_part(part.at)
        &&& part.at[7] == path.v[first] && part.at[42] == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 42
        &&& ordinary_trial_start_preset_steps(fs,id,part)
    }),
{
    ordinary_trial_start_table(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,7,9);
    let q9 = first+2;
    assert(v[q9].active.kind(fs) == Kind::Local(Local::Push(18)) && q9 < limit);
    let (q16,a) = ordinary_trial_start_threshold_path(fs,bytes,path,q9,limit,id,neg,9);
    let (q23,b) = ordinary_trial_start_threshold_path(fs,bytes,path,q16,limit,id,neg,16);
    let (next,c) = ordinary_trial_start_exception_path(fs,bytes,path,q23,limit,id,neg);
    let at = Seq::new(47, |pc: int| {
        if 7 <= pc < 9 {v[first+pc-7]}
        else if 9 <= pc < 16 {a.at[pc]}
        else if 16 <= pc < 23 {b.at[pc]}
        else if 23 <= pc <= 42 {c.at[pc]}
        else {v[first]}
    });
    let part = ordinary_trial_start_part(at);
    assert(at[16] == a.at[16] && at[23] == b.at[23]);
    assert forall |pc: int| 9 <= pc <= 16 implies (#[trigger] part.at[pc]) == a.at[pc] by {}
    assert forall |pc: int| 16 <= pc <= 23 implies (#[trigger] part.at[pc]) == b.at[pc] by {}
    assert forall |pc: int| 23 <= pc <= 42 implies (#[trigger] part.at[pc]) == c.at[pc] by {}
    ordinary_short_shifted_line(fs,v,part,first,id,7,9);
    ordinary_trial_start_copy_edges(fs,id,a,part,9,16);
    ordinary_trial_start_copy_edges(fs,id,b,part,16,23);
    ordinary_trial_start_copy_edges(fs,id,c,part,23,42);
    reveal(SumPart::steps);
    assert(part.trial_start_threshold(fs,id,9));
    assert(part.trial_start_threshold(fs,id,16));
    assert(ordinary_trial_start_exception_steps(fs,id,part));
    (next,part)
}

/// Project the original TrialStart from the actual entry through the first loop.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_start_path(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize) -> (out: (int, TrialStart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_start_code(fs,id,neg), 0 <= first < limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 0,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next,start) = out;
        &&& first < next < limit && start.steps(fs,id,neg)
        &&& start.start() == path.v[first] && start.end() == path.v[next]
        &&& path.v[next].active.id == id && path.v[next].active.vm.frame.pc == 46
    }),
{
    ordinary_trial_start_table(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,0,5);
    let q5 = first+5;
    assert(v[q5].active.kind(fs) == Kind::Call(neg) && q5 < limit);
    let negation = ordinary_short_child_not(fs,bytes,path,q5,limit,neg);
    let q6 = q5+5;
    negation.advance(fs,neg);
    assert(v[q6].active.vm.frame.pc == 6 && v[q6].active.id == id);
    RowTrace::parse_recover_line_control(fs,bytes,v,q6,limit);
    let arm = q6+1;
    let take = v[q6].active.vm.stack.last().value != 0;
    let (q42,preset) = if take {
        assert(v[arm].active.vm.frame.pc == 7);
        assert(v[arm].active.kind(fs) == Kind::Local(Local::Push(20224)) && arm < limit);
        ordinary_trial_start_preset_path(fs,bytes,path,arm,limit,id,neg)
    } else {
        assert(v[arm].active.vm.frame.pc == 42);
        assert(v[arm].active.kind(fs) is Local && arm < limit);
        (arm,ordinary_trial_start_part(Seq::new(47, |pc: int| v[arm])))
    };
    ordinary_proper_scalar_run(fs,bytes,path,q42,limit,id,42,46);
    let next = q42+4;
    assert(v[next].active.kind(fs) == Kind::Loop && next < limit);
    let at = Seq::new(47, |pc: int| {
        if 0 <= pc <= 5 {v[first+pc]}
        else if pc == 6 {v[q6]}
        else if take && 7 <= pc < 42 {preset.at[pc]}
        else if 42 <= pc <= 46 {v[q42+pc-42]}
        else {v[first]}
    });
    let code = ordinary_trial_start_part(at);
    ordinary_short_shifted_line(fs,v,code,first,id,0,5);
    ordinary_short_shifted_line(fs,v,code,q42,id,42,46);
    assert(code.trial_start_if(fs,id,6,42));
    if take {
        assert(at[42] == preset.at[42]);
        assert forall |pc: int| 7 <= pc <= 42 implies (#[trigger] code.at[pc]) == preset.at[pc] by {}
        ordinary_trial_start_copy_edges(fs,id,preset,code,7,42);
        reveal(SumPart::steps);
        assert(ordinary_trial_start_preset_steps(fs,id,code));
    }
    let start = TrialStart {code,negation};
    reveal(TrialStart::steps);
    assert(start.steps(fs,id,neg));
    (next,start)
}

// Insert in leaf_clock_hard.rs's existing verus! block.
// Call ordinary_clock_select_trial_head with the original clock PC47 index and
// an enclosing Return/Finish bound at clock depth or shallower. For Some(visit),
// project the trial body on [visit.call + 1, visit.back - 1] in the same path.
// The actual child terminal is v[visit.back - 1]. The caller supplies equality
// of its heaps with v[visit.call + 1].heaps to ordinary_clock_select_trial_close.
// FinalScan::from_entry supplies this on the PC121 arm; on the PC177 arm,
// compose it with ProperScan::finish. A no-buffer interval also suffices.
// The saturating arm returns None and has no child obligation.
// The close seed supplies the later guard/parity witnesses and code storage.
// Existing code and ready entries beyond PC60 are retained.
// The selector uses the count in the actual PC47 slot 11. Consumers that
// need its mathematical value can bind PC47 to EuclidPrefix::counted.

pub(super) struct ClockTrialVisit {
    pub call: int,
    pub back: int,
}

impl ClockTrialVisit {
    pub(super) open spec fn on_path(self, fs: Seq<Function>, v: Seq<RowPoint>, first: int,
        limit: int, clock: usize, trial: usize) -> bool
    {
        let call = self.call;
        let back = self.back;
        let entered = v[call+1];
        let exit = v[back-1];
        let a = entered.active.vm;
        let b = exit.active.vm;
        &&& 0 <= first && call == first+7 && call+1 < back < limit < v.len()
        &&& v[call].active.id == clock && v[call].active.vm.frame.pc == 54
        &&& v[call].call(fs,entered) && entered.active.id == trial && a.frame.pc == 0
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& exit.resume(fs,v[back]) && exit.active.id == trial && exit.callers == entered.callers
        &&& b.frame.base == a.frame.base && b.frame.depth == a.frame.depth && b.fuel <= a.fuel
        &&& b.stack == a.stack.push(b.stack.last())
        &&& v[back].active.id == clock && v[back].active.vm.frame.pc == 55
        &&& v[back].callers == v[call].callers && v[back].active.slots == v[call].active.slots
        &&& (forall |j: int| call+1 <= j < back ==>
            entered.callers.len() <= (#[trigger] v[j]).callers.len())
        &&& ((forall |j: int| call+1 <= j < back-1 ==>
            !crate::procedure::buffer_kind((#[trigger] v[j]).active.kind(fs)))
            ==> exit.heaps == entered.heaps)
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_select_trial_table(fs: Seq<Function>, clock: usize, trial: usize,
    guard: usize, neg: usize)
    requires select_clock_code(fs,clock,trial,guard,neg),
    ensures ({
        let c = fs[clock as int].code@;
        &&& trial < clock < fs.len() && c.len() > 93
        &&& fs[trial as int].args == 3
        &&& c[50].kind == Kind::If(57) && c[51].kind == Kind::Local(Local::Get(0))
        &&& c[54].kind == Kind::Call(trial) && c[55].kind == Kind::Local(Local::Set(8))
        &&& c[56].kind == Kind::Else(60) && c[57].kind == Kind::Local(Local::Push(65280))
        &&& c[59].kind == Kind::End(None) && c[60].kind == Kind::Local(Local::Get(11))
        &&& forall |pc: int| 47 <= pc < 50 || 51 <= pc < 54 || pc == 55 || 57 <= pc < 59 ==> {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
    }),
{
    use Kind::{Local as L, Op, If, Call, Else, End};
    use Local::{Get, Push, Set};
    reveal(select_clock_code);
    let c = fs[clock as int].code@;
    let ops = seq![
        L(Get(11)), L(Push(28)), Op(11), If(57),
        L(Get(0)), L(Get(1)), L(Get(11)), Call(0),
        L(Set(8)), Else(60), L(Push(65280)), L(Set(8)), End(None), L(Get(11)),
    ];
    assert(CLOCK_SELECT@.subrange(0,14) == ops) by (compute);
    assert forall |pc: int| 47 <= pc < 50 || 51 <= pc < 54 || pc == 55 || 57 <= pc < 59 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[pc].kind == ops[pc-47]);
    }
}

/// Derive the physical single-word result without a heap-preservation premise.
#[verifier::spinoff_prover]
proof fn ordinary_clock_select_trial_return(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize)
    -> (visit: ClockTrialVisit)
    requires vm_prefix(fs,bytes,v), select_clock_code(fs,clock,trial,guard,neg),
        0 <= first && first+7 < limit < v.len(),
        v[first+7].active.id == clock && v[first+7].active.vm.frame.pc == 54,
        v[limit].callers.len() <= v[first+7].callers.len(),
        matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures visit.on_path(fs,v,first,limit,clock,trial),
{
    ordinary_clock_select_trial_table(fs,clock,trial,guard,neg);
    let call = first+7;
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    let entry = call+1;
    let last = back-1;
    let a = v[entry].active.vm;
    let b = v[last].active.vm;
    assert(v[back].active.kind(fs) == Kind::Local(Local::Set(8)) && back < limit);
    vm_project(fs,bytes,v,last as nat);
    vm_trace(fs,v,last as nat).nested_progress(fs,bytes,last as nat);
    assert(v[last].active.linked(fs,v[last].callers,v[0].active));
    assert(v[last].active.id == trial && v[last].callers == v[entry].callers);
    assert(b.frame.base == a.frame.base);
    vm_project(fs,bytes,v,entry as nat);
    assert(b.frame.depth == a.frame.depth);
    assert forall |j: int| entry <= j < back implies
        v[entry].callers.len() <= (#[trigger] v[j]).callers.len() by {
        assert(v[entry].callers.len() == v[call].callers.len()+1);
    }
    ordinary_slot_child_context(fs,bytes,v,entry,last);
    RowTrace::ordinary_parse_fuel(fs,bytes,v,entry,last);
    assert(step_result::<()>(fs,trial as int,b,b,Ok(ReplayProgress::Returned)));
    assert(b.stack.len() == b.frame.base+1 && a.frame.base == a.stack.len());
    assert(b.stack.take(b.frame.base as int) == a.stack);
    assert(b.stack =~= a.stack.push(b.stack.last()));
    ClockTrialVisit {call,back}
}

pub(super) closed spec fn ordinary_clock_select_trial_head_on_path(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, limit: int, clock: usize, trial: usize, code: SumPart, visit: Option<ClockTrialVisit>) -> bool
{
    let z = code.at;
    let l = v[first].active.slots;
    let take = l[11].value < 28;
    &&& 0 <= first && first+4 < limit < v.len()
    &&& v[first].active.id == clock && v[first].active.vm.frame.pc == 47 && l.len() == 15
    &&& z.len() == 94 && code.ready.len() == 94 && code.steps(fs,clock,47,50)
    &&& (forall |pc: int| 47 <= pc <= 50 ==> (#[trigger] z[pc]) == v[first+pc-47])
    &&& take == (z[50].active.vm.stack.last().value != 0)
    &&& string_dispatch(fs,clock,z[50],z[if take {51int} else {57int}])
    &&& match visit {
        Some(span) => {
            let c = v[span.call];
            let e = v[span.call+1].active;
            &&& take && span.on_path(fs,v,first,limit,clock,trial)
            &&& code.steps(fs,clock,51,54)
            &&& (forall |pc: int| 51 <= pc <= 54 ==> (#[trigger] z[pc]) == v[first+pc-47])
            &&& e.slots[0] == l[0] && e.slots[1] == l[1] && e.slots[2] == l[11]
            &&& e.vm.stack == v[first].active.vm.stack && e.vm.fuel+3 == c.active.vm.fuel
        },
        None => {
            &&& !take && z[57] == v[first+4]
            &&& z[57].active.id == clock && z[57].active.vm.frame.pc == 57
        },
    }
}

/// Recover the selector and its actual child interval, if the comparison calls trial.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_trial_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize)
    -> (out: (SumPart, Option<ClockTrialVisit>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first < limit < path.v.len(),
        path.v[first].active.id == clock && path.v[first].active.vm.frame.pc == 47,
        path.v[first].active.slots.len() == 15,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ordinary_clock_select_trial_head_on_path(fs,path.v,first,limit,clock,trial,out.0,out.1),
{
    ordinary_clock_select_trial_table(fs,clock,trial,guard,neg);
    let v = path.v;
    let test = first+3;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,clock,47,50);
    let take = v[test].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,test,limit);
    let arm = first+4;
    assert(v[arm].active.vm.frame.pc == if take {51int} else {57int});
    assert(v[arm].active.kind(fs) is Local && arm < limit);
    let at = Seq::new(94, |pc: int| {
        if 47 <= pc <= 50 || take && 51 <= pc <= 54 {v[first+pc-47]}
        else if !take && pc == 57 {v[arm]}
        else {v[first]}
    });
    let code = SumPart {at, ready: Seq::new(94, |pc: int| at[pc].active.vm)};
    ordinary_short_shifted_line(fs,v,code,first,clock,47,50);
    assert(string_dispatch(fs,clock,at[50],at[if take {51int} else {57int}]));
    code.select_limit(fs,clock,trial,guard,neg,47,28,57);
    let visit = if take {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,clock,51,54);
        let call = first+7;
        assert(v[call].active.kind(fs) == Kind::Call(trial) && call < limit);
        assert(v[call].callers == v[first].callers);
        let span = ordinary_clock_select_trial_return(fs,bytes,v,first,limit,clock,trial,guard,neg);
        ordinary_short_shifted_line(fs,v,code,arm,clock,51,54);
        code.select_op(fs,clock,trial,guard,neg,51);
        code.select_op(fs,clock,trial,guard,neg,52);
        code.select_op(fs,clock,trial,guard,neg,53);
        let s = v[first].active.vm.stack;
        let l = v[first].active.slots;
        assert(v[call].active.vm.stack == s.push(l[0]).push(l[1]).push(l[11]));
        let e = v[call+1].active;
        assert(e.vm.frame.base == s.len() && e.vm.stack =~= s);
        assert(e.slots[0] == l[0] && e.slots[1] == l[1] && e.slots[2] == l[11]);
        Some(span)
    } else { None };
    assert(ordinary_clock_select_trial_head_on_path(fs,v,first,limit,clock,trial,code,visit));
    (code,visit)
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_select_keep_trial_head(fs: Seq<Function>, clock: usize, head: SumPart,
    code: SumPart, take: bool)
    requires head.steps(fs,clock,47,50), take ==> head.steps(fs,clock,51,54),
        code.at.len() > 93 && code.ready.len() > 93,
        forall |pc: int| 47 <= pc <= 50 || take && 51 <= pc <= 54 ==>
            (#[trigger] code.at[pc]) == head.at[pc],
        forall |pc: int| 47 <= pc < 50 || take && 51 <= pc < 54 ==>
            (#[trigger] code.ready[pc]) == head.ready[pc],
    ensures code.steps(fs,clock,47,50), take ==> code.steps(fs,clock,51,54),
{
    reveal(SumPart::steps);
    reveal(SumPart::edge);
    assert forall |pc: int| 47 <= pc < 50 || take && 51 <= pc < 54
        implies #[trigger] code.edge(fs,clock,pc) by {
        assert(head.edge(fs,clock,pc));
        assert(code.at[pc] == head.at[pc] && code.at[pc+1] == head.at[pc+1]);
        assert(code.ready[pc] == head.ready[pc]);
    }
}

/// Close the two selector arms through actual PC60. Only the taken arm needs
/// the heap equality for the child endpoints in this visit.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_trial_close(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize,
    head: SumPart, visit: Option<ClockTrialVisit>, seed: ClockSelect) -> (out: (int, ClockSelect))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg),
        ordinary_clock_select_trial_head_on_path(fs,path.v,first,limit,clock,trial,head,visit),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        seed.code.at.len() > 93 && seed.code.ready.len() > 93,
        match visit {
            Some(span) => path.v[span.call+1].heaps == path.v[span.back-1].heaps,
            None => true,
        },
    ensures ({
        let (next,select) = out;
        let v = path.v;
        let a = v[first];
        let end = v[next];
        let x = select.code;
        &&& first < next < limit && select.trial_steps(fs,clock,trial)
        &&& select.start() == a && x.at[60] == end
        &&& select.first == seed.first && select.second == seed.second && select.parity == seed.parity
        &&& x.at.len() == seed.code.at.len() && x.ready.len() == seed.code.ready.len()
        &&& forall |pc: int| 60 < pc < x.at.len() ==> (#[trigger] x.at[pc]) == seed.code.at[pc]
        &&& forall |pc: int| 60 < pc < x.ready.len() ==> (#[trigger] x.ready[pc]) == seed.code.ready[pc]
        &&& sum_frame(a,end,60,select.trial_cost()) && end.heaps == a.heaps
        &&& end.active.slots == a.active.slots.update(8,end.active.slots[8])
        &&& end.active.slots[8].value == select.trial_mask()
        &&& match visit {
            Some(span) => {
                &&& next == span.back+2 && x.at[54] == v[span.call] && x.at[55] == v[span.back]
                &&& select.entered == v[span.call+1] && select.exit == v[span.back-1]
                &&& end.active.slots[8] == select.exit.active.vm.stack.last()
                &&& select.trial_cost() == 14 + select.entered.active.vm.fuel - select.exit.active.vm.fuel
            },
            None => {
                &&& next == first+7 && select.trial_cost() == 9 && select.trial_mask() == 65280
            },
        }
    }),
{
    reveal(ordinary_clock_select_trial_head_on_path);
    ordinary_clock_select_trial_table(fs,clock,trial,guard,neg);
    let v = path.v;
    let take = visit is Some;
    let (tail,lo,hi,entered,exit) = match visit {
        Some(span) => (span.back,55int,56int,v[span.call+1],v[span.back-1]),
        None => (first+4,57int,59int,seed.entered,seed.exit),
    };
    assert(v[tail].active.id == clock && v[tail].active.vm.frame.pc == lo);
    ordinary_proper_scalar_run(fs,bytes,path,tail,limit,clock,lo,hi);
    let edge = tail+hi-lo;
    // The checked row at hi is Else(60) or End(None). Both have the same
    // parent stack and no data operation. Else uses launch_vm_step directly.
    assert(v[edge].active.kind(fs) == if take {Kind::Else(60)} else {Kind::End(None)});
    assert(edge < limit);
    RowTrace::launch_vm_step(fs,bytes,v,edge);
    let next = edge+1;
    assert(string_dispatch(fs,clock,v[edge],v[next]));
    assert(v[next].active.vm.frame.pc == 60 && v[next].active.kind(fs) is Local);
    assert(next < limit);

    let at = Seq::new(seed.code.at.len(), |pc: int| {
        if 47 <= pc <= 50 || take && 51 <= pc <= 54 {head.at[pc]}
        else if lo <= pc <= hi {v[tail+pc-lo]}
        else if pc == 60 {v[next]}
        else {seed.code.at[pc]}
    });
    let ready = Seq::new(seed.code.ready.len(), |pc: int| {
        if 47 <= pc <= 50 || take && 51 <= pc <= 54 {head.ready[pc]}
        else if lo <= pc <= hi || pc == 60 {at[pc].active.vm}
        else {seed.code.ready[pc]}
    });
    let code = SumPart {at,ready};
    ordinary_clock_select_keep_trial_head(fs,clock,head,code,take);
    ordinary_short_shifted_line(fs,v,code,tail,clock,lo,hi);
    assert(string_dispatch(fs,clock,at[hi],at[60]));
    assert(at[50] == head.at[50]);
    assert(take == (at[50].active.vm.stack.last().value != 0));
    if take {
        assert(at[51] == head.at[51] && at[54] == v[visit.unwrap().call]);
        assert(at[55] == v[visit.unwrap().back]);
    } else {
        assert(at[57] == head.at[57]);
    }
    let select = ClockSelect {code,entered,exit,..seed};
    reveal(ClockSelect::trial_steps);
    assert(select.trial_steps(fs,clock,trial));
    select.trials(fs,clock,trial,guard,neg);
    if take {
        code.select_op(fs,clock,trial,guard,neg,55);
        assert(v[tail].active.vm.stack == exit.active.vm.stack);
        assert(at[55] == v[tail] && at[56] == v[tail+1]);
        assert(v[tail].active.kind(fs) == L(Set(8)));
        assert(v[tail+1].active.slots == crate::control::local_slots(Set(8),
            v[tail].active.vm.stack,v[tail].active.slots));
        code.select_limit(fs,clock,trial,guard,neg,47,28,57);
        code.select_op(fs,clock,trial,guard,neg,51);
        code.select_op(fs,clock,trial,guard,neg,52);
        code.select_op(fs,clock,trial,guard,neg,53);
        assert(at[54].active.slots == at[47].active.slots);
        assert(v[tail].active.slots == at[54].active.slots);
        assert(v[tail].active.slots.len() == 15);
        assert(v[tail+1].active.slots == v[tail].active.slots.update(8,exit.active.vm.stack.last()));
        assert(v[tail+1].active.slots[8] == exit.active.vm.stack.last());
        assert(v[next].active.slots == v[tail+1].active.slots);
    }
    (next,select)
}

/// First-pass Euclidean guard. This edge is shared by short and long rounds.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_final_guard(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, EuclidGuard))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 46,
        path.v[first].active.slots.len() == 14,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
    ensures ({
        let (next,g) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        let zero = a.active.slots[4].value == 0;
        &&& next == first + if zero {9int} else {8int}
        &&& next < limit && g.head == a && g.load == v[first+1]
        &&& b.active.kind(fs) ==
            if zero {Kind::Loop} else {Kind::Local(Local::Get(3))}
        &&& g.negation.caller == v[first+2] && g.negation.next == v[first+7]
        &&& g.branch == v[first+8] && g.scan_steps(fs,id,neg,b,zero,46)
        &&& b.active.slots == a.active.slots && b.heaps == a.heaps
        &&& sum_frame(a,b,if zero {132int} else {52int},10)
    }),
{
    reveal(final_scan_code);
    reveal(clock_final_code);
    let (next,g) = ordinary_euclid_guard_decoded(fs,bytes,path,first,limit,id,neg,46,4,132);
    let v = path.v;
    assert(v[next].active.kind(fs) ==
        if v[first].active.slots[4].value == 0 {Kind::Loop} else {Kind::Local(Local::Get(3))}) by {
        assert(CLOCK_FINAL@[0] == Kind::Local(Local::Get(3))) by (compute);
    }
    assert(next < limit);
    (next,g)
}

spec fn ordinary_final_scalar(op: Kind) -> bool {
    matches!(op, Kind::Local(_) | Kind::Op(0..=11))
}

#[verifier::spinoff_prover]
proof fn ordinary_trial_final_short_code(fs: Seq<Function>, id: usize, neg: usize, used: usize)
    requires final_scan_code(fs,id,neg,used),
    ensures ({
        let c = fs[id as int].code@;
        &&& id < fs.len() && c.len() > 132 && used_code(fs,used)
        &&& c[68].kind == Kind::Local(Local::Get(10)) && c[69].kind == Kind::If(78)
        &&& c[70].kind == Kind::Local(Local::Get(8)) && c[71].kind == Kind::Local(Local::Get(6))
        &&& c[72].kind == Kind::Local(Local::Get(4)) && c[73].kind == Kind::Local(Local::Get(7))
        &&& c[74].kind == Kind::Local(Local::Push(8)) && c[75].kind == Kind::Call(used)
        &&& c[76].kind == Kind::Local(Local::Set(8)) && c[77].kind == Kind::Else(116)
        &&& c[116].kind == Kind::Local(Local::Get(8))
        &&& c[119].kind == Kind::If(123) && c[121].kind == Kind::Return
        &&& c[131].kind == Kind::End(Some(46)) && c[46].kind == Kind::Loop
        &&& forall |pc: int| 52 <= pc < 69 || 70 <= pc < 75 || pc == 76
            || 116 <= pc < 119 || pc == 120 || 123 <= pc < 131 ==> {
            let op = (#[trigger] c[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
        &&& forall |pc: int| 52 <= pc < 68 ==> (#[trigger] c[pc]).kind != Kind::Local(Local::Set(10))
    }),
{
    reveal(final_scan_code);
    reveal(clock_final_code);
    assert(CLOCK_FINAL@[16] == Kind::Local(Local::Get(10)) && CLOCK_FINAL@[17] == Kind::If(78)
        && CLOCK_FINAL@[18] == Kind::Local(Local::Get(8)) && CLOCK_FINAL@[19] == Kind::Local(Local::Get(6))
        && CLOCK_FINAL@[20] == Kind::Local(Local::Get(4)) && CLOCK_FINAL@[21] == Kind::Local(Local::Get(7))
        && CLOCK_FINAL@[22] == Kind::Local(Local::Push(8)) && CLOCK_FINAL@[24] == Kind::Local(Local::Set(8))
        && CLOCK_FINAL@[25] == Kind::Else(116)) by (compute);
    assert(ordinary_final_scalar(CLOCK_FINAL@[0])
        && ordinary_final_scalar(CLOCK_FINAL@[1])
        && ordinary_final_scalar(CLOCK_FINAL@[2])
        && ordinary_final_scalar(CLOCK_FINAL@[3])
        && ordinary_final_scalar(CLOCK_FINAL@[4])
        && ordinary_final_scalar(CLOCK_FINAL@[5])
        && ordinary_final_scalar(CLOCK_FINAL@[6])
        && ordinary_final_scalar(CLOCK_FINAL@[7])
        && ordinary_final_scalar(CLOCK_FINAL@[8])
        && ordinary_final_scalar(CLOCK_FINAL@[9])
        && ordinary_final_scalar(CLOCK_FINAL@[10])
        && ordinary_final_scalar(CLOCK_FINAL@[11])
        && ordinary_final_scalar(CLOCK_FINAL@[12])
        && ordinary_final_scalar(CLOCK_FINAL@[13])
        && ordinary_final_scalar(CLOCK_FINAL@[14])
        && ordinary_final_scalar(CLOCK_FINAL@[15])
        && ordinary_final_scalar(CLOCK_FINAL@[16])) by (compute);
    assert(ordinary_final_scalar(CLOCK_FINAL@[18])
        && ordinary_final_scalar(CLOCK_FINAL@[19])
        && ordinary_final_scalar(CLOCK_FINAL@[20])
        && ordinary_final_scalar(CLOCK_FINAL@[21])
        && ordinary_final_scalar(CLOCK_FINAL@[22])) by (compute);
    assert(ordinary_final_scalar(CLOCK_FINAL@[24])) by (compute);
    assert(CLOCK_FINAL@[0] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[1] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[2] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[3] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[4] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[5] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[6] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[7] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[8] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[9] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[10] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[11] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[12] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[13] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[14] != Kind::Local(Local::Set(10))
        && CLOCK_FINAL@[15] != Kind::Local(Local::Set(10))) by (compute);
    let c = fs[id as int].code@;
    assert forall |pc: int| 52 <= pc < 69 || 70 <= pc < 75 || pc == 76
        || 116 <= pc < 119 || pc == 120 || 123 <= pc < 131 implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        if pc <= 76 { assert(ordinary_final_scalar(CLOCK_FINAL@[pc-52])); }
    }
}

proof fn ordinary_trial_final_keep_flag(fs: Seq<Function>, v: Seq<RowPoint>, first: int,
    id: usize, hi: int)
    requires 52 <= hi <= 68 && 0 <= first <= first+hi-52 < v.len(),
        v[first].active.slots.len() == 14,
        forall |pc: int| 52 <= pc < hi ==>
            #[trigger] ordinary_proper_scalar_edge(fs,v,first,id,52,pc),
        forall |pc: int| 52 <= pc < hi ==>
            (#[trigger] fs[id as int].code@[pc]).kind != Kind::Local(Local::Set(10)),
    ensures v[first+hi-52].active.slots.len() == 14,
        v[first+hi-52].active.slots[10] == v[first].active.slots[10],
    decreases hi-52,
{
    if hi > 52 {
        ordinary_trial_final_keep_flag(fs,v,first,id,hi-1);
        let pc = hi-1;
        let q = first+pc-52;
        assert(ordinary_proper_scalar_edge(fs,v,first,id,52,pc));
        assert(v[q].active.kind(fs) == fs[id as int].code@[pc].kind);
        if v[q].active.kind(fs) is Local {
            assert(string_local(fs,id,v[q],v[q+1]));
            assert(v[q+1].active.slots[10] == v[q].active.slots[10]);
        }
    }
}


/// Read just the actual PC52–116 short body and PC75 child receipt.
#[verifier::spinoff_prover]
proof fn ordinary_trial_final_short_body(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, int, ClockFinal))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 52 && a.active.slots.len() == 14
            &&& a.active.slots[4].value > 0 && a.active.slots[2].value < 4
            &&& a.active.slots[10].value != 0
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,back,round) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        let call = first+23;
        let l = v[first+18].active.slots;
        let s = v[call].active.vm.stack;
        let n = v[first+18].active.vm.stack.len() as int;
        let child = round.used;
        &&& call+1 < back && next == back+2 && next < limit
        &&& round.code.at.len() == 132 && round.code.ready.len() == 132
        &&& round.start() == a && round.end() == b && round.steps(fs,id,used)
        &&& round.code.at[70] == v[first+18] && round.code.at[75] == v[call]
        &&& round.code.at[76] == v[back] && round.code.at[77] == v[back+1]
        &&& v[call].active.kind(fs) == Kind::Call(used) && v[call].active.vm.frame.pc == 75
        &&& v[back].active.vm.frame.pc == 76
        &&& s == v[first+18].active.vm.stack + seq![l[8],l[6],l[4],l[7],arg(8)]
        &&& s.len() == n+5 && child.caller == v[call] && child.entered == v[call+1]
        &&& child.entered.active.slots.take(5) == seq![l[8],l[6],l[4],l[7],arg(8)]
        &&& child.exit == v[back-1] && child.next == v[back]
        &&& child.exit.resume(fs,child.next) && child.exit.active.vm.frame.pc == 109
        &&& child.exit.active.kind(fs) == Kind::Finish
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& b.active.id == id && b.active.vm.frame.pc == 116 && b.active.slots.len() == 14
        &&& b.active.slots[2] == a.active.slots[2] && b.active.slots[4] == a.active.slots[4]
        &&& b.active.slots[10] == a.active.slots[10]
        &&& b.callers == a.callers && b.heaps == a.heaps
    }),
{
    ordinary_trial_final_short_code(fs,id,neg,used);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,52,69);
    ordinary_trial_final_keep_flag(fs,v,first,id,68);
    let q68 = first+16;
    let q69 = first+17;
    assert(ordinary_proper_scalar_edge(fs,v,first,id,52,68));
    assert(string_local(fs,id,v[q68],v[q69]));
    assert(v[q69].active.vm.stack.last() == v[q68].active.slots[10]);
    assert(v[q69].active.vm.stack.last().value != 0);
    RowTrace::parse_recover_line_control(fs,bytes,v,q69,limit);
    let arm = q69+1;
    assert(v[arm].active.vm.frame.pc == 70 && v[arm].active.slots.len() == 14);
    ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,70,75);
    let call = arm+5;
    assert(v[call].active.kind(fs) == Kind::Call(used) && call < limit);
    let (back,child) = ordinary_short_used_call(fs,bytes,path,call,limit,used);
    child.advance(fs,used);
    assert(v[back].active.vm.frame.pc == 76);
    ordinary_proper_scalar_run(fs,bytes,path,back,limit,id,76,77);
    let q77 = back+1;
    assert(v[q77].active.kind(fs) == Kind::Else(116) && q77 < limit);
    RowTrace::launch_vm_step(fs,bytes,v,q77);
    let next = q77+1;
    assert(string_dispatch(fs,id,v[q77],v[next]));
    assert(v[next].active.vm.frame.pc == 116 && v[next].active.kind(fs) == Kind::Local(Local::Get(8)));
    assert(next < limit);

    let at = Seq::new(132, |pc: int| {
        if 52 <= pc <= 69 {v[first+pc-52]}
        else if 70 <= pc <= 75 {v[arm+pc-70]}
        else if 76 <= pc <= 77 {v[back+pc-76]}
        else if pc == 116 {v[next]}
        else {v[first]}
    });
    let code = SumPart {at,ready: Seq::new(132, |pc: int| at[pc].active.vm)};
    let round = ClockFinal {code,used:child};
    ordinary_short_shifted_line(fs,v,code,first,id,52,69);
    ordinary_short_shifted_line(fs,v,code,arm,id,70,75);
    ordinary_short_shifted_line(fs,v,code,back,id,76,77);
    reveal(ClockFinal::short_steps);
    reveal(ClockFinal::steps);
    assert(round.steps(fs,id,used));
    reveal(final_scan_code);
    round.advance(fs,id,used,0);

    let l = v[arm].active.slots;
    let stk = v[arm].active.vm.stack;
    code.execute(fs,id,70,Kind::Local(Local::Get(8)));
    code.execute(fs,id,71,Kind::Local(Local::Get(6)));
    code.execute(fs,id,72,Kind::Local(Local::Get(4)));
    code.execute(fs,id,73,Kind::Local(Local::Get(7)));
    code.execute(fs,id,74,Kind::Local(Local::Push(8)));
    assert(v[call].active.vm.stack =~= stk + seq![l[8],l[6],l[4],l[7],arg(8)]);
    reveal(UsedCall::steps);
    reveal(used_code);
    assert(v[call].call(fs,child.entered));
    assert(child.entered.active.slots.take(5) =~= seq![l[8],l[6],l[4],l[7],arg(8)]);
    (next,back,round)
}

/// Make the original round-tail witness for either the real PC121 or the next PC46.
#[verifier::spinoff_prover]
proof fn ordinary_trial_final_round_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize, prefix: ClockFinal)
    -> (out: (int, bool, ClockFinal))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.steps(fs,id,used), prefix.code.at.len() == 132 && prefix.code.ready.len() == 132,
        ({
            let a = path.v[first];
            &&& prefix.end() == a && a.active.id == id && a.active.vm.frame.pc == 116
            &&& a.active.slots.len() == 14 && a.active.slots[4].value > 0
        }),
    ensures ({
        let (next,full,round) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        &&& first < next <= limit && round == (ClockFinal {code:round.code,..prefix})
        &&& round.code.at.len() == 132 && round.code.ready.len() == 132
        &&& round.start() == prefix.start() && round.end() == a && round.steps(fs,id,used)
        &&& round.code.at.take(117) == prefix.code.at.take(117)
        &&& round.code.at[70] == prefix.code.at[70] && round.code.at[75] == prefix.code.at[75]
        &&& round.code.at[76] == prefix.code.at[76] && round.code.at[77] == prefix.code.at[77]
        &&& round.tail_steps(fs,id,b,full) && full == (a.active.slots[8].value == 65280)
        &&& b.active.id == id && b.active.slots.len() == 14 && b.heaps == a.heaps
        &&& b.callers == a.callers && b.active.slots[2] == a.active.slots[2]
        &&& b.active.slots[10] == a.active.slots[10]
        &&& if full {
            b.active.vm.frame.pc == 121 && b.active.kind(fs) == Kind::Return && round.code.at[121] == b
        } else {next < limit && b.active.vm.frame.pc == 46 && b.active.kind(fs) == Kind::Loop}
    }),
{
    ordinary_trial_final_short_code(fs,id,neg,used);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,116,119);
    let q119 = first+3;
    let full = v[q119].active.vm.stack.last().value != 0;
    RowTrace::parse_recover_line_control(fs,bytes,v,q119,limit);
    let arm = q119+1;
    let next = if full {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,120,121);
        arm+1
    } else {
        ordinary_proper_scalar_run(fs,bytes,path,arm,limit,id,123,131);
        RowTrace::parse_recover_line_control(fs,bytes,v,arm+8,limit);
        assert(v[arm+9].active.vm.frame.pc == 46);
        assert(v[arm+9].active.kind(fs) == Kind::Loop && arm+9 < limit);
        arm+9
    };
    let old = prefix.code;
    let at = Seq::new(132, |pc: int| {
        if 116 <= pc <= 119 {v[first+pc-116]}
        else if full && 120 <= pc <= 121 {v[arm+pc-120]}
        else if !full && 123 <= pc <= 131 {v[arm+pc-123]}
        else {old.at[pc]}
    });
    let code = SumPart {at,ready: Seq::new(132, |pc: int| {
        if pc < 116 {old.ready[pc]} else {at[pc].active.vm}
    })};
    let round = ClockFinal {code,..prefix};
    assert forall |pc: int| 0 <= pc <= 116 implies (#[trigger] code.at[pc]) == old.at[pc] by {
        if pc == 116 { assert(old.at[116] == v[first]); }
    }
    assert(code.at.take(117) =~= old.at.take(117));
    reveal(SumPart::edge);
    reveal(SumPart::steps);
    assert forall |pc: int| 0 <= pc < 116 && old.edge(fs,id,pc)
        implies #[trigger] code.edge(fs,id,pc) by {
        assert(code.at[pc] == old.at[pc] && code.at[pc+1] == old.at[pc+1]);
        assert(code.ready[pc] == old.ready[pc]);
    }
    ordinary_short_shifted_line(fs,v,code,first,id,116,119);
    if full {
        ordinary_short_shifted_line(fs,v,code,arm,id,120,121);
    } else {
        ordinary_short_shifted_line(fs,v,code,arm,id,123,131);
    }
    reveal(ClockFinal::steps);
    reveal(ClockFinal::short_steps);
    reveal(ClockFinal::long_steps);
    reveal(ClockFinal::write_steps);
    reveal(ClockFinal::tail_steps);
    assert(round.steps(fs,id,used) && round.tail_steps(fs,id,v[next],full));
    round.tail(fs,id,neg,used,v[next],full);
    (next,full,round)
}


/// A single PC46 visit. Some records a short body and the two PC75/76 indices.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_final_short_visit(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize)
    -> (out: (int, EuclidGuard, Option<(ClockFinal,int,int)>, bool))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 46 && a.active.slots.len() == 14
            &&& a.active.slots[2].value < 4 && a.active.slots[10].value != 0
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,g,body,full) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        &&& first < next <= limit && g.head == a && b.active.id == id
        &&& b.callers == a.callers && b.heaps == a.heaps && b.active.slots.len() == 14
        &&& b.active.slots[2] == a.active.slots[2] && b.active.slots[10] == a.active.slots[10]
        &&& match body {
            None => {
                &&& !full && next == first+9 && next < limit && b.active.vm.frame.pc == 132
                &&& b.active.kind(fs) == Kind::Loop
                &&& a.active.slots[4].value == 0 && g.scan_steps(fs,id,neg,b,true,46)
            },
            Some((round,call,back)) => {
                let l = v[first+8+18].active.slots;
                &&& a.active.slots[4].value > 0 && round.start() == v[first+8]
                &&& g.scan_steps(fs,id,neg,round.start(),false,46)
                &&& round.steps(fs,id,used) && round.tail_steps(fs,id,b,full)
                &&& call == first+8+23 && call+1 < back && back+2 < next
                &&& round.code.at[75] == v[call] && round.code.at[76] == v[back]
                &&& round.used.caller == v[call] && v[call].active.kind(fs) == Kind::Call(used)
                &&& round.used.entered == v[call+1] && round.used.exit == v[back-1]
                &&& round.used.next == v[back] && v[back-1].resume(fs,v[back])
                &&& v[call].active.vm.frame.pc == 75 && v[back].active.vm.frame.pc == 76
                &&& v[back-1].active.vm.frame.pc == 109 && v[back-1].active.kind(fs) == Kind::Finish
                &&& round.used.entered.active.slots.take(5) == seq![l[8],l[6],l[4],l[7],arg(8)]
                &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
                &&& if full {b.active.vm.frame.pc == 121 && b.active.kind(fs) == Kind::Return
                    && round.code.at[121] == b}
                    else {next < limit && b.active.vm.frame.pc == 46}
            },
        }
    }),
{
    let v = path.v;
    let (body,g) = ordinary_trial_final_guard(fs,bytes,path,first,limit,id,neg,used);
    if v[first].active.slots[4].value == 0 {
        return (body,g,None,false);
    }
    let (tail,back,pre) = ordinary_trial_final_short_body(fs,bytes,path,body,limit,id,neg,used);
    let (next,full,round) = ordinary_trial_final_round_tail(fs,bytes,path,tail,limit,id,neg,used,pre);
    assert(round.used == pre.used);
    (next,g,Some((round,body+23,back)),full)
}

/// Keep the original trace index of each guard, followed by the terminal cut.
/// calls[j] and resumes[j] are the PC75 and PC76 indices of rounds[j].
pub(super) closed spec fn ordinary_trial_final_indices(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, next: int, scan: FinalScan, idx: Seq<int>, calls: Seq<int>, resumes: Seq<int>) -> bool
{
    let n = scan.rounds.len() as int;
    &&& 0 <= first < next < v.len() && scan.exit == v[next]
    &&& idx.len() == scan.visits.len()+1 && idx[0] == first && idx[scan.visits.len() as int] == next
    &&& calls.len() == n && resumes.len() == n
    &&& forall |j: int| 0 <= j < scan.visits.len() ==> {
        let i = #[trigger] idx[j];
        &&& first <= i < idx[j+1] <= next && scan.visits[j].head == v[i]
    }
    &&& !scan.returns ==> next == idx[n]+9
    &&& forall |j: int| 0 <= j < n ==> {
        let r = #[trigger] scan.rounds[j];
        let c = calls[j];
        let b = resumes[j];
        let l = v[idx[j]+26].active.slots;
        &&& c == idx[j]+31 && c+1 < b < idx[j+1]
        &&& r.start() == v[idx[j]+8] && r.code.at[75] == v[c] && r.code.at[76] == v[b]
        &&& r.used.caller == v[c] && r.used.entered == v[c+1]
        &&& r.used.exit == v[b-1] && r.used.next == v[b] && r.used.exit.resume(fs,r.used.next)
        &&& v[c].active.vm.frame.pc == 75 && v[b].active.vm.frame.pc == 76
        &&& v[b-1].active.vm.frame.pc == 109 && v[b-1].active.kind(fs) == Kind::Finish
        &&& r.used.entered.active.slots.take(5) == seq![l[8],l[6],l[4],l[7],arg(8)]
        &&& RowTrace::ordinary_shallower(v,c+1).index_of_first(true) == Some(b-c-1)
    }
}

/// Assemble FinalScan over the observed first pass, including a final zero guard.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_final_short_scan(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize)
    -> (out: (int, FinalScan, Seq<int>, Seq<int>, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 46 && a.active.slots.len() == 14
            &&& a.active.slots[2].value < 4 && a.active.slots[10].value != 0
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,scan,idx,calls,resumes) = out;
        let a = path.v[first];
        let b = path.v[next];
        &&& first < next <= limit && scan.start() == a && scan.exit == b
        &&& scan.steps(fs,id,neg,used)
        &&& ordinary_trial_final_indices(fs,path.v,first,next,scan,idx,calls,resumes)
        &&& b.active.id == id && b.callers == a.callers && b.heaps == a.heaps
        &&& if scan.returns {
            b.active.vm.frame.pc == 121 && b.active.kind(fs) == Kind::Return
        } else {next < limit && b.active.vm.frame.pc == 132 && b.active.kind(fs) == Kind::Loop}
    }),
    decreases limit-first,
{
    let v = path.v;
    reveal(FinalScan::steps);
    reveal(ordinary_trial_final_indices);
    let (after,g,body,full) = ordinary_trial_final_short_visit(fs,bytes,path,first,limit,id,neg,used);
    match body {
        None => {
            let scan = FinalScan {visits:seq![g],rounds:Seq::empty(),exit:v[after],returns:false};
            let idx = seq![first,after];
            assert(scan.steps(fs,id,neg,used));
            assert(ordinary_trial_final_indices(fs,v,first,after,scan,idx,Seq::empty(),Seq::empty()));
            (after,scan,idx,Seq::empty(),Seq::empty())
        },
        Some((round,call,back)) => {
            if full {
                let scan = FinalScan {visits:seq![g],rounds:seq![round],exit:v[after],returns:true};
                let idx = seq![first,after];
                assert(scan.steps(fs,id,neg,used));
                assert(ordinary_trial_final_indices(fs,v,first,after,scan,idx,seq![call],seq![back]));
                return (after,scan,idx,seq![call],seq![back]);
            }
            let (next,rest,rest_idx,rest_calls,rest_resumes) =
                ordinary_trial_final_short_scan(fs,bytes,path,after,limit,id,neg,used);
            let scan = FinalScan {visits:seq![g]+rest.visits,rounds:seq![round]+rest.rounds,..rest};
            let idx = seq![first]+rest_idx;
            let calls = seq![call]+rest_calls;
            let resumes = seq![back]+rest_resumes;
            let n = scan.rounds.len() as int;
            assert forall |j: int| 0 <= j < n implies {
                let r = #[trigger] scan.rounds[j];
                let full = scan.returns && j+1 == n;
                let to = if full {scan.exit} else {scan.visits[j+1].head};
                &&& scan.visits[j].scan_steps(fs,id,neg,r.start(),false,46)
                &&& r.steps(fs,id,used) && r.tail_steps(fs,id,to,full)
            } by {
                if j == 0 {
                    assert(scan.visits[0] == g && scan.rounds[0] == round);
                    assert(scan.visits[1].head == rest.start() && rest.start() == v[after]);
                    assert(!scan.returns || rest.rounds.len() > 0);
                } else {
                    let i = j-1;
                    assert(scan.visits[j] == rest.visits[i] && scan.rounds[j] == rest.rounds[i]);
                    let full = rest.returns && i+1 == rest.rounds.len();
                    let to = if full {rest.exit} else {rest.visits[i+1].head};
                    assert(rest.visits[i].scan_steps(fs,id,neg,rest.rounds[i].start(),false,46));
                    assert(rest.rounds[i].steps(fs,id,used) && rest.rounds[i].tail_steps(fs,id,to,full));
                    if !full { assert(scan.visits[j+1] == rest.visits[i+1]); }
                }
            }
            assert forall |j: int| 0 <= j < scan.visits.len() implies {
                let i = #[trigger] idx[j];
                &&& first <= i < idx[j+1] <= next && scan.visits[j].head == v[i]
            } by {
                if j > 0 {
                    assert(idx[j] == rest_idx[j-1] && idx[j+1] == rest_idx[j]);
                    assert(scan.visits[j] == rest.visits[j-1]);
                    assert(after <= rest_idx[j-1] < rest_idx[j] <= next);
                    assert(rest.visits[j-1].head == v[rest_idx[j-1]]);
                }
            }
            assert forall |j: int| 0 <= j < n implies {
                let r = #[trigger] scan.rounds[j];
                let c = calls[j];
                let b = resumes[j];
                let l = v[idx[j]+26].active.slots;
                &&& c == idx[j]+31 && c+1 < b < idx[j+1]
                &&& r.start() == v[idx[j]+8] && r.code.at[75] == v[c] && r.code.at[76] == v[b]
                &&& r.used.caller == v[c] && r.used.entered == v[c+1]
                &&& r.used.exit == v[b-1] && r.used.next == v[b] && r.used.exit.resume(fs,r.used.next)
                &&& v[c].active.vm.frame.pc == 75 && v[b].active.vm.frame.pc == 76
                &&& v[b-1].active.vm.frame.pc == 109 && v[b-1].active.kind(fs) == Kind::Finish
                &&& r.used.entered.active.slots.take(5) == seq![l[8],l[6],l[4],l[7],arg(8)]
                &&& RowTrace::ordinary_shallower(v,c+1).index_of_first(true) == Some(b-c-1)
            } by {
                if j > 0 {
                    let i = j-1;
                    assert(scan.rounds[j] == rest.rounds[i]);
                    assert(idx[j] == rest_idx[i] && idx[j+1] == rest_idx[i+1]);
                    assert(calls[j] == rest_calls[i] && resumes[j] == rest_resumes[i]);
                    assert(rest.rounds[i].used.caller == v[rest_calls[i]]);
                }
            }
            if !rest.returns {
                assert(scan.visits[n] == rest.visits[n-1]);
                assert(scan.visits[n].scan_steps(fs,id,neg,scan.exit,true,46));
            }
            assert(scan.steps(fs,id,neg,used));
            assert(ordinary_trial_final_indices(fs,v,first,next,scan,idx,calls,resumes));
            (next,scan,idx,calls,resumes)
        },
    }
}

/// Bind an observed first-pass result to the enclosing PC54 call interval.
/// If the first pass exits at PC132, the caller can now start ProperScan.
pub(super) proof fn ordinary_trial_final_bind_exit(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    entry: int, next: int, back: int, scan: FinalScan)
    requires vm_prefix(fs,bytes,v), 0 <= entry <= next < back < v.len(),
        RowTrace::ordinary_shallower(v,entry).index_of_first(true) == Some(back-entry),
        scan.exit == v[next], scan.start().callers == v[entry].callers,
        scan.exit.callers == scan.start().callers,
        if scan.returns {v[next].active.kind(fs) == Kind::Return && v[next].active.vm.frame.pc == 121}
        else {v[next].active.kind(fs) == Kind::Loop && v[next].active.vm.frame.pc == 132},
    ensures if scan.returns {next == back-1 && scan.exit.resume(fs,v[back])}
        else {next < back-1},
{
    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    let last = back-1;
    assert(v[last].resume(fs,v[back]));
    if scan.returns {
        if next < last {
            assert(!matches!(v.index(next).active.kind(fs), Kind::Return | Kind::Finish));
        }
    } else {
        assert(matches!(v.index(last).active.kind(fs), Kind::Return | Kind::Finish));
    }
}

/// Consume the existing TrialStart receipt for the actual PC54 child.
/// The result supplies the first pass's original from_entry contract.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_final_short_from_entry(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, call: int, first: int, back: int, id: usize, neg: usize, used: usize,
    prefix: TrialStart) -> (out: (int, FinalScan, Seq<int>, Seq<int>, Seq<int>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_start_code(fs,id,neg), final_scan_code(fs,id,neg,used), prefix.steps(fs,id,neg),
        0 <= call < call+1 <= first < back-1 < back < path.v.len(),
        ({
            let v = path.v;
            &&& v[call].active.vm.frame.pc == 54 && v[back].active.vm.frame.pc == 55
            &&& v[call].call(fs,v[call+1]) && prefix.start() == v[call+1]
            &&& prefix.end() == v[first] && prefix.start().active.slots[2].value < 4
            &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        }),
    ensures ({
        let (next,scan,idx,calls,resumes) = out;
        let v = path.v;
        let a = prefix.start();
        let b = scan.exit;
        let l = a.active.slots;
        let m = b.active.slots;
        &&& scan.start() == prefix.end() && scan.steps(fs,id,neg,used)
        &&& b == v[next] && first < next <= back-1
        &&& ordinary_trial_final_indices(fs,v,first,next,scan,idx,calls,resumes)
        &&& b.active.id == id && m.len() == 14 && b.callers == a.callers && b.heaps == a.heaps
        &&& b.active.vm.frame.base == a.active.vm.frame.base
        &&& b.active.vm.frame.depth == a.active.vm.frame.depth
        &&& m[0] == l[0] && m[1] == l[1] && m[2] == l[2] && m[9].value == 0
        &&& if scan.returns {
            &&& next == back-1 && b.active.vm.frame.pc == 121 && b.resume(fs,v[back])
            &&& b.active.vm.stack == a.active.vm.stack.push(m[8]) && m[8].value == 65280
        } else {
            &&& next < back-1 && b.active.vm.frame.pc == 132 && m[4].value == 0
            &&& b.active.vm.stack == a.active.vm.stack
        }
    }),
{
    let v = path.v;
    let entry = call+1;
    let limit = back-1;
    prefix.advance(fs,id,neg,v[call]);
    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    assert(v[limit].resume(fs,v[back]) && v[limit].callers.len() == v[first].callers.len());
    let (next,scan,idx,calls,resumes) =
        ordinary_trial_final_short_scan(fs,bytes,path,first,limit,id,neg,used);
    scan.from_entry(fs,id,neg,used,prefix,v[call]);
    ordinary_trial_final_bind_exit(fs,bytes,v,entry,next,back,scan);
    (next,scan,idx,calls,resumes)
}

// Insert with trial-final-scan-ordinary.part.rs in leaf_clock_hard's verus! block.
// Reuse ordinary_trial_final_short_code, ordinary_trial_final_keep_flag and
// ordinary_trial_final_guard from that fragment. For a nonzero guard, the returned
// PC116 index and ClockFinal are the inputs to ordinary_trial_final_round_tail.
// Scope: one long round on the original DrivePath. Full long-mode acceptance still
// needs the ordered FinalScan, the outer first resume and the PC132 long dispatch.

spec fn ordinary_trial_final_long_scalar_table(lo: int, hi: int) -> bool
    decreases hi-lo,
{
    if lo < hi {
        ordinary_final_scalar(CLOCK_FINAL@[lo-52]) && ordinary_trial_final_long_scalar_table(lo+1,hi)
    } else {
        true
    }
}

proof fn ordinary_trial_final_long_scalar_at(lo: int, hi: int, pc: int)
    requires 52 <= lo <= pc < hi <= 116, ordinary_trial_final_long_scalar_table(lo,hi),
    ensures ordinary_final_scalar(CLOCK_FINAL@[pc-52]),
    decreases pc-lo,
{
    if lo < pc {
        ordinary_trial_final_long_scalar_at(lo+1,hi,pc);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_trial_final_long_code(fs: Seq<Function>, id: usize, neg: usize, used: usize)
    requires final_scan_code(fs,id,neg,used),
    ensures id < fs.len(), fs[id as int].code@.len() > 132,
        ({
            let c = fs[id as int].code@;
            &&& c[78].kind == Kind::Local(Local::Get(6))
            &&& c[91].kind == Kind::If(97) && c[96].kind == Kind::End(None)
            &&& c[100].kind == Kind::If(106) && c[105].kind == Kind::End(None)
            &&& c[109].kind == Kind::If(115) && c[114].kind == Kind::End(None)
            &&& c[115].kind == Kind::End(None) && c[116].kind == Kind::Local(Local::Get(8))
        }),
        forall |p: int| 78 <= p < 91 || 92 <= p < 96 || 97 <= p < 100
            || 101 <= p < 105 || 106 <= p < 109 || 110 <= p < 114 ==> {
            let op = (#[trigger] fs[id as int].code@[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(final_scan_code);
    reveal(clock_final_code);
    assert(CLOCK_FINAL@[78-52] == Kind::Local(Local::Get(6))
        && CLOCK_FINAL@[91-52] == Kind::If(97) && CLOCK_FINAL@[96-52] == Kind::End(None)
        && CLOCK_FINAL@[100-52] == Kind::If(106) && CLOCK_FINAL@[105-52] == Kind::End(None)
        && CLOCK_FINAL@[109-52] == Kind::If(115) && CLOCK_FINAL@[114-52] == Kind::End(None)
        && CLOCK_FINAL@[115-52] == Kind::End(None)) by(compute);
    assert(ordinary_trial_final_long_scalar_table(78,91) && ordinary_trial_final_long_scalar_table(92,96)
        && ordinary_trial_final_long_scalar_table(97,100) && ordinary_trial_final_long_scalar_table(101,105)
        && ordinary_trial_final_long_scalar_table(106,109) && ordinary_trial_final_long_scalar_table(110,114)) by(compute);
    let c = fs[id as int].code@;
    assert forall |p: int| 78 <= p < 91 || 92 <= p < 96 || 97 <= p < 100
        || 101 <= p < 105 || 106 <= p < 109 || 110 <= p < 114 implies {
        let op = (#[trigger] c[p]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        let (lo,hi) = if p < 92 {(78int,91int)} else if p < 97 {(92int,96int)}
            else if p < 101 {(97int,100int)} else if p < 106 {(101int,105int)}
            else if p < 110 {(106int,109int)} else {(110int,114int)};
        ordinary_trial_final_long_scalar_at(lo,hi,p);
        assert(c[p].kind == CLOCK_FINAL@[p-52]);
    }
}

spec fn ordinary_trial_final_long_table(at: Seq<RowPoint>) -> SumPart {
    SumPart {at, ready: Seq::new(at.len(), |p: int| at[p].active.vm)}
}

spec fn ordinary_trial_final_long_head_rows(v: Seq<RowPoint>, first: int, arm: int, code: SumPart) -> bool {
    &&& 0 <= first && arm == first+18 && arm < v.len() && code.at.len() > 78
    &&& forall |p: int| 52 <= p <= 69 ==> (#[trigger] code.at[p]) == v[first+p-52]
    &&& code.at[78] == v[arm] && !code.trial_start_taken(69)
}

/// PC68 loads the still-zero slot 10. Project the actual false edge at PC69.
#[verifier::spinoff_prover]
proof fn ordinary_trial_final_long_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == 52,
        path.v[first].active.slots.len() == 14 && path.v[first].active.slots[10].value == 0,
    ensures ({
        let (arm,code) = out;
        let v = path.v;
        &&& first < arm < limit && ordinary_trial_final_long_head_rows(v,first,arm,code)
        &&& code.at.len() == 132 && code == ordinary_trial_final_long_table(code.at)
        &&& code.steps(fs,id,52,69) && string_dispatch(fs,id,code.at[69],code.at[78])
        &&& v[arm].active.id == id && v[arm].active.vm.frame.pc == 78
        &&& v[arm].callers == v[first].callers && v[arm].heaps == v[first].heaps
    }),
{
    ordinary_trial_final_short_code(fs,id,neg,used);
    ordinary_trial_final_long_code(fs,id,neg,used);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,52,69);
    ordinary_trial_final_keep_flag(fs,v,first,id,68);
    let q68 = first+16;
    let q69 = first+17;
    assert(ordinary_proper_scalar_edge(fs,v,first,id,52,68));
    assert(string_local(fs,id,v[q68],v[q69]));
    assert(v[q69].active.vm.stack.last() == v[q68].active.slots[10]);
    assert(v[q69].active.vm.stack.last().value == 0);
    assert(v[q69].active.kind(fs) == Kind::If(78));
    RowTrace::parse_recover_line_control(fs,bytes,v,q69,limit);
    let arm = q69+1;
    assert(v[arm].active.vm.frame.pc == 78 && v[arm].active.kind(fs) == Kind::Local(Local::Get(6)));
    assert(arm < limit);
    let at = Seq::new(132, |p: int| {
        if 52 <= p <= 69 {v[first+p-52]}
        else if p == 78 {v[arm]}
        else {v[first]}
    });
    let code = ordinary_trial_final_long_table(at);
    ordinary_short_shifted_line(fs,v,code,first,id,52,69);
    assert(ordinary_trial_final_long_head_rows(v,first,arm,code));
    (arm,code)
}

spec fn ordinary_trial_final_long_flag_rows(v: Seq<RowPoint>, first: int, next: int,
    lo: int, pc: int, code: SumPart) -> bool
{
    let test = first+pc-lo;
    let take = code.trial_start_taken(pc);
    &&& 0 <= first <= test < next < v.len() && 0 <= lo <= pc && pc+6 < code.at.len()
    &&& next == test + if take {6int} else {1int}
    &&& code.at[pc+6] == v[next]
    &&& forall |p: int| lo <= p <= pc || take && pc < p < pc+6
        ==> (#[trigger] code.at[p]) == v[first+p-lo]
}

/// One scalar run followed by the actual selected four-op update and its join.
#[verifier::spinoff_prover]
proof fn ordinary_trial_final_long_flag(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize, lo: int, pc: int)
    -> (out: (int, SumPart))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        (lo == 78 && pc == 91) || (lo == 97 && pc == 100) || (lo == 106 && pc == 109),
        path.v[first].active.id == id && path.v[first].active.vm.frame.pc == lo,
    ensures ({
        let (next,code) = out;
        let v = path.v;
        &&& first < next <= limit && ordinary_trial_final_long_flag_rows(v,first,next,lo,pc,code)
        &&& code.at.len() == 132 && code == ordinary_trial_final_long_table(code.at)
        &&& code.steps(fs,id,lo,pc) && ordinary_short_early_flag_steps(fs,id,code,pc)
        &&& v[next].active.id == id && v[next].active.vm.frame.pc == pc+6
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_trial_final_long_code(fs,id,neg,used);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,id,lo,pc);
    let test = first+pc-lo;
    let take = v[test].active.vm.stack.last().value != 0;
    let next = ordinary_short_flag(fs,bytes,path,test,limit,id,pc);
    ordinary_short_ones_flag_heap(fs,v,test,next,id,pc);
    let at = Seq::new(132, |p: int| {
        if lo <= p <= pc || take && pc < p < pc+6 {v[first+p-lo]}
        else if p == pc+6 {v[next]}
        else {v[first]}
    });
    let code = ordinary_trial_final_long_table(at);
    ordinary_short_shifted_line(fs,v,code,first,id,lo,pc);
    assert(code.trial_start_taken(pc) == take && code.trial_start_if(fs,id,pc,pc+6));
    if take {
        ordinary_short_shifted_line(fs,v,code,test+1,id,pc+1,pc+5);
        assert(string_dispatch(fs,id,at[pc+5],at[pc+6]));
    }
    assert(ordinary_short_early_flag_steps(fs,id,code,pc));
    assert(ordinary_trial_final_long_flag_rows(v,first,next,lo,pc,code));
    (next,code)
}

spec fn ordinary_trial_final_long_join(head: SumPart, a: SumPart, b: SumPart, c: SumPart,
    end: RowPoint) -> SumPart
{
    let at = Seq::new(132, |p: int| {
        if p < 78 {head.at[p]}
        else if p < 97 {a.at[p]}
        else if p < 106 {b.at[p]}
        else if p < 116 {c.at[p]}
        else if p == 116 {end}
        else {head.at[52]}
    });
    ordinary_trial_final_long_table(at)
}

/// Copy only the already proved long blocks into the original consumer.
#[verifier::spinoff_prover]
proof fn ordinary_trial_final_long_assemble(fs: Seq<Function>, id: usize, used: usize,
    head: SumPart, a: SumPart, b: SumPart, c: SumPart, end: RowPoint) -> (r: ClockFinal)
    requires head.at.len() == 132 && head == ordinary_trial_final_long_table(head.at),
        a.at.len() == 132 && a == ordinary_trial_final_long_table(a.at),
        b.at.len() == 132 && b == ordinary_trial_final_long_table(b.at),
        c.at.len() == 132 && c == ordinary_trial_final_long_table(c.at),
        head.steps(fs,id,52,69) && !head.trial_start_taken(69),
        string_dispatch(fs,id,head.at[69],head.at[78]),
        a.steps(fs,id,78,91) && ordinary_short_early_flag_steps(fs,id,a,91),
        b.steps(fs,id,97,100) && ordinary_short_early_flag_steps(fs,id,b,100),
        c.steps(fs,id,106,109) && ordinary_short_early_flag_steps(fs,id,c,109),
        head.at[78] == a.at[78] && a.at[97] == b.at[97] && b.at[106] == c.at[106],
        string_dispatch(fs,id,c.at[115],end),
    ensures r.code == ordinary_trial_final_long_join(head,a,b,c,end),
        r.steps(fs,id,used), r.long_steps(fs,id),
        forall |p: int| 52 <= p <= 69 ==> (#[trigger] r.code.at[p]) == head.at[p],
        forall |p: int| 78 <= p <= 97 ==> (#[trigger] r.code.at[p]) == a.at[p],
        forall |p: int| 97 <= p <= 106 ==> (#[trigger] r.code.at[p]) == b.at[p],
        forall |p: int| 106 <= p <= 115 ==> (#[trigger] r.code.at[p]) == c.at[p],
{
    let code = ordinary_trial_final_long_join(head,a,b,c,end);
    assert forall |p: int| 52 <= p <= 69 implies (#[trigger] code.at[p]) == head.at[p] by { }
    assert forall |p: int| 52 <= p < 69 implies (#[trigger] code.ready[p]) == head.ready[p] by { }
    ordinary_short_ones_copy_steps(fs,id,head,code,52,69);

    assert forall |p: int| 78 <= p <= 97 implies (#[trigger] code.at[p]) == a.at[p] by {
        if p == 97 { assert(code.at[p] == b.at[p]); }
    }
    assert forall |p: int| 78 <= p < 97 implies (#[trigger] code.ready[p]) == a.ready[p] by { }
    ordinary_short_ones_copy_flag(fs,id,a,code,78,91,97);
    assert forall |p: int| 97 <= p <= 106 implies (#[trigger] code.at[p]) == b.at[p] by {
        if p == 106 { assert(code.at[p] == c.at[p]); }
    }
    assert forall |p: int| 97 <= p < 106 implies (#[trigger] code.ready[p]) == b.ready[p] by { }
    ordinary_short_ones_copy_flag(fs,id,b,code,97,100,106);
    assert forall |p: int| 106 <= p <= 115 implies (#[trigger] code.at[p]) == c.at[p] by { }
    assert forall |p: int| 106 <= p < 115 implies (#[trigger] code.ready[p]) == c.ready[p] by { }
    ordinary_short_ones_copy_flag(fs,id,c,code,106,109,115);

    // The long arm has no div_used call. ClockFinal's unused field has empty tables.
    let point = head.at[52];
    let unused = UsedCall {caller:point, entered:point, at:Seq::empty(), locals:Seq::empty(),
        exit:point, next:point};
    let r = ClockFinal {code,used:unused};
    reveal(ClockFinal::write_steps);
    assert(r.write_steps(fs,id,91) && r.write_steps(fs,id,100) && r.write_steps(fs,id,109));
    reveal(ClockFinal::long_steps);
    assert(r.long_steps(fs,id));
    assert(!code.trial_start_taken(69) && string_dispatch(fs,id,code.at[69],code.at[78]));
    reveal(ClockFinal::steps);
    assert(r.steps(fs,id,used));
    r
}

/// Within a single round, bind every visited flag row to the same DrivePath.
pub(super) closed spec fn ordinary_trial_final_long_on_path(v: Seq<RowPoint>, first: int,
    next: int, r: ClockFinal) -> bool
{
    let z = r.code;
    let q78 = first+18;
    let q91 = q78+13;
    let q97 = q91 + if z.trial_start_taken(91) {6int} else {1int};
    let q100 = q97+3;
    let q106 = q100 + if z.trial_start_taken(100) {6int} else {1int};
    let q109 = q106+3;
    let q115 = q109 + if z.trial_start_taken(109) {6int} else {1int};
    // This is 41 trace transitions from PC52, plus five for each taken flag.
    &&& ordinary_trial_final_long_head_rows(v,first,q78,z)
    &&& ordinary_trial_final_long_flag_rows(v,q78,q97,78,91,z)
    &&& ordinary_trial_final_long_flag_rows(v,q97,q106,97,100,z)
    &&& ordinary_trial_final_long_flag_rows(v,q106,q115,106,109,z)
    &&& next == q115+1 && next < v.len() && z.at.len() > 116 && z.at[116] == v[next]
}

proof fn ordinary_trial_final_long_move_flag_rows(v: Seq<RowPoint>, first: int, next: int,
    lo: int, pc: int, from: SumPart, to: SumPart)
    requires ordinary_trial_final_long_flag_rows(v,first,next,lo,pc,from),
        pc+6 < to.at.len(),
        forall |p: int| lo <= p <= pc+6 ==> (#[trigger] to.at[p]) == from.at[p],
    ensures ordinary_trial_final_long_flag_rows(v,first,next,lo,pc,to),
{
    assert(to.at[pc] == from.at[pc] && to.at[pc+6] == from.at[pc+6]);
    let take = to.trial_start_taken(pc);
    assert(take == from.trial_start_taken(pc));
    assert forall |p: int| lo <= p <= pc || take && pc < p < pc+6
        implies (#[trigger] to.at[p]) == v[first+p-lo] by {
        assert(to.at[p] == from.at[p]);
        assert(from.at[p] == v[first+p-lo]);
    }
}

/// Project just one PC52→116 long body. Its end is the original round-tail input.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_final_long_body(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize) -> (out: (int, ClockFinal))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first].active;
            &&& a.id == id && a.vm.frame.pc == 52 && a.slots.len() == 14 && a.slots[4].value > 0
            &&& 4 <= a.slots[2].value && a.slots[10].value == 0
        }),
    ensures ({
        let (next,r) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        &&& first < next < limit && r.start() == a && r.end() == b && r.steps(fs,id,used)
        &&& r.long_steps(fs,id) && !r.code.trial_start_taken(69)
        &&& ordinary_trial_final_long_on_path(v,first,next,r)
        &&& r.code.at.len() == 132 && r.code.ready.len() == 132
        &&& b.active.id == id && b.active.vm.frame.pc == 116 && b.active.slots.len() == 14
        &&& b.active.slots[2] == a.active.slots[2] && b.active.slots[4] == a.active.slots[4]
        &&& b.active.slots[10] == a.active.slots[10] && b.callers == a.callers && b.heaps == a.heaps
    }),
{
    let v = path.v;
    let (q78,head) = ordinary_trial_final_long_head(fs,bytes,path,first,limit,id,neg,used);
    let (q97,a) = ordinary_trial_final_long_flag(fs,bytes,path,q78,limit,id,neg,used,78,91);
    let (q106,b) = ordinary_trial_final_long_flag(fs,bytes,path,q97,limit,id,neg,used,97,100);
    let (q115,c) = ordinary_trial_final_long_flag(fs,bytes,path,q106,limit,id,neg,used,106,109);
    ordinary_trial_final_long_code(fs,id,neg,used);
    assert(v[q115].active.kind(fs) == Kind::End(None));
    RowTrace::parse_recover_line_control(fs,bytes,v,q115,limit);
    let next = q115+1;
    assert(v[next].active.vm.frame.pc == 116 && v[next].active.kind(fs) == Kind::Local(Local::Get(8)));
    assert(next < limit && string_dispatch(fs,id,v[q115],v[next]));

    let r = ordinary_trial_final_long_assemble(fs,id,used,head,a,b,c,v[next]);
    assert(r.start() == v[first] && r.end() == v[next]);
    reveal(ordinary_trial_final_long_on_path);
    assert forall |p: int| 52 <= p <= 69 implies (#[trigger] r.code.at[p]) == v[first+p-52] by {
        assert(r.code.at[p] == head.at[p]);
        assert(head.at[p] == v[first+p-52]);
    }
    assert(ordinary_trial_final_long_head_rows(v,first,q78,r.code));
    ordinary_trial_final_long_move_flag_rows(v,q78,q97,78,91,a,r.code);
    ordinary_trial_final_long_move_flag_rows(v,q97,q106,97,100,b,r.code);
    ordinary_trial_final_long_move_flag_rows(v,q106,q115,106,109,c,r.code);
    assert(ordinary_trial_final_long_on_path(v,first,next,r));
    reveal(final_scan_code);
    r.advance(fs,id,used,0);
    (next,r)
}

/// The shared PC46 guard either exhausts the pass at PC132 or supplies this one long body.
/// On Some, pass (next, r) directly to the existing ordinary_trial_final_round_tail.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_final_long_guarded_body(fs: Seq<Function>, bytes: Seq<u8>,
    path: DrivePath, first: int, limit: int, id: usize, neg: usize, used: usize)
    -> (out: (int, EuclidGuard, Option<ClockFinal>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 46 && a.active.slots.len() == 14
            &&& 4 <= a.active.slots[2].value && a.active.slots[10].value == 0
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,g,body) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        &&& first < next < limit && g.head == a && b.active.id == id && b.active.slots.len() == 14
        &&& b.callers == a.callers && b.heaps == a.heaps
        &&& b.active.slots[2] == a.active.slots[2] && b.active.slots[4] == a.active.slots[4]
        &&& b.active.slots[10] == a.active.slots[10]
        &&& match body {
            None => {
                &&& a.active.slots[4].value == 0 && next == first+9
                &&& b.active.vm.frame.pc == 132 && b.active.kind(fs) == Kind::Loop
                &&& g.scan_steps(fs,id,neg,b,true,46)
            },
            Some(r) => {
                &&& a.active.slots[4].value > 0 && b.active.vm.frame.pc == 116
                &&& r.start() == v[first+8] && g.scan_steps(fs,id,neg,r.start(),false,46)
                &&& r.end() == b && r.code.at.len() == 132 && r.code.ready.len() == 132
                &&& r.steps(fs,id,used) && r.long_steps(fs,id)
                &&& ordinary_trial_final_long_on_path(v,first+8,next,r)
            },
        }
    }),
{
    let v = path.v;
    let (start,g) = ordinary_trial_final_guard(fs,bytes,path,first,limit,id,neg,used);
    if v[first].active.slots[4].value == 0 {
        return (start,g,None);
    }
    let (next,r) = ordinary_trial_final_long_body(fs,bytes,path,start,limit,id,neg,used);
    (next,g,Some(r))
}

// Insert in leaf_clock_hard's existing verus! block after the trial and selector
// fragments. The visit producers and their original contracts are dependencies.

pub(super) enum OrdinaryFinalBodyPath {
    Short(int, int),
    Long(int, ClockFinal),
}

/// The short pair is PC75/76. The long pair retains the original PC116 cut
/// and the pre-tail body table used by ordinary_trial_final_long_on_path.
pub(super) closed spec fn ordinary_final_body_on_path(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, next: int, r: ClockFinal, body: OrdinaryFinalBodyPath, short: bool) -> bool
{
    &&& 0 <= first && first+8 < next < v.len() && r.start() == v[first+8]
    &&& match body {
        OrdinaryFinalBodyPath::Short(call,back) => {
            let l = v[first+26].active.slots;
            &&& short && call == first+31 && call+1 < back && back+2 < next
            &&& r.code.at[75] == v[call] && r.code.at[76] == v[back]
            &&& r.used.caller == v[call] && r.used.entered == v[call+1]
            &&& r.used.exit == v[back-1] && r.used.next == v[back]
            &&& r.used.exit.resume(fs,r.used.next)
            &&& r.used.entered.active.slots.take(5) == seq![l[8],l[6],l[4],l[7],arg(8)]
            &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        },
        OrdinaryFinalBodyPath::Long(q116,source) => {
            &&& !short && first+8 < q116 < next && source.start() == r.start()
            &&& source.end() == r.end() && r.end() == v[q116]
            &&& r.code.at.take(117) == source.code.at.take(117)
            &&& ordinary_trial_final_long_on_path(v,first+8,q116,source)
        },
    }
}

/// Use the same PC46 guard and PC116 tail for both decoded body routes.
#[verifier::spinoff_prover]
proof fn ordinary_trial_final_shared_visit(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize)
    -> (out: (int, EuclidGuard, Option<(ClockFinal,OrdinaryFinalBodyPath)>, bool))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 46 && a.active.slots.len() == 14
            &&& (a.active.slots[10].value != 0) == (a.active.slots[2].value < 4)
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,g,body,full) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        &&& first < next <= limit && g.head == a && b.active.id == id
        &&& b.callers == a.callers && b.heaps == a.heaps && b.active.slots.len() == 14
        &&& b.active.slots[2] == a.active.slots[2] && b.active.slots[10] == a.active.slots[10]
        &&& match body {
            None => {
                &&& !full && next == first+9 && next < limit && g.scan_steps(fs,id,neg,b,true,46)
                &&& b.active.vm.frame.pc == 132 && b.active.kind(fs) == Kind::Loop
            },
            Some((r,observed)) => {
                &&& g.scan_steps(fs,id,neg,r.start(),false,46)
                &&& r.steps(fs,id,used) && r.tail_steps(fs,id,b,full)
                &&& ordinary_final_body_on_path(fs,v,first,next,r,observed,a.active.slots[2].value < 4)
                &&& if full {b.active.vm.frame.pc == 121 && b.active.kind(fs) == Kind::Return}
                    else {next < limit && b.active.vm.frame.pc == 46}
            },
        }
    }),
{
    let v = path.v;
    let (body,g) = ordinary_trial_final_guard(fs,bytes,path,first,limit,id,neg,used);
    if v[first].active.slots[4].value == 0 {
        return (body,g,None,false);
    }
    let short = v[first].active.slots[2].value < 4;
    let (q116,source,observed) = if short {
        let (q116,back,r) = ordinary_trial_final_short_body(fs,bytes,path,body,limit,id,neg,used);
        (q116,r,OrdinaryFinalBodyPath::Short(body+23,back))
    } else {
        let (q116,r) = ordinary_trial_final_long_body(fs,bytes,path,body,limit,id,neg,used);
        (q116,r,OrdinaryFinalBodyPath::Long(q116,r))
    };
    let (next,full,r) = ordinary_trial_final_round_tail(fs,bytes,path,q116,limit,id,neg,used,source);
    if short {
        assert(r.used == source.used && r.code.at[75] == source.code.at[75]
            && r.code.at[76] == source.code.at[76]);
    } else {
        assert(r.code.at.take(117) == source.code.at.take(117));
    }
    reveal(ordinary_final_body_on_path);
    assert(ordinary_final_body_on_path(fs,v,first,next,r,observed,short));
    (next,g,Some((r,observed)),full)
}

pub(super) closed spec fn ordinary_trial_first_indices(fs: Seq<Function>, v: Seq<RowPoint>,
    first: int, next: int, scan: FinalScan, idx: Seq<int>, bodies: Seq<OrdinaryFinalBodyPath>) -> bool
{
    let n = scan.rounds.len() as int;
    &&& 0 <= first < next < v.len() && scan.exit == v[next]
    &&& idx.len() == scan.visits.len()+1 && idx[0] == first && idx[scan.visits.len() as int] == next
    &&& n == bodies.len() && (!scan.returns ==> next == idx[n]+9)
    &&& forall |j: int| 0 <= j < scan.visits.len() ==> {
        let head = #[trigger] idx[j];
        &&& first <= head < idx[j+1] <= next && scan.visits[j].head == v[head]
    }
    &&& forall |j: int| 0 <= j < n ==> ordinary_final_body_on_path(
        fs,v,idx[j],idx[j+1],(#[trigger] scan.rounds[j]),bodies[j],v[first].active.slots[2].value < 4)
}

/// Assemble the first loop once. The mode bit and count survive each visit.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_trial_final_shared_scan(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, used: usize)
    -> (out: (int, FinalScan, Seq<int>, Seq<OrdinaryFinalBodyPath>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        final_scan_code(fs,id,neg,used), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first];
            &&& a.active.id == id && a.active.vm.frame.pc == 46 && a.active.slots.len() == 14
            &&& (a.active.slots[10].value != 0) == (a.active.slots[2].value < 4)
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,scan,idx,bodies) = out;
        let a = path.v[first];
        let b = path.v[next];
        &&& first < next <= limit && scan.start() == a && scan.exit == b && scan.steps(fs,id,neg,used)
        &&& ordinary_trial_first_indices(fs,path.v,first,next,scan,idx,bodies)
        &&& b.active.id == id && b.callers == a.callers && b.heaps == a.heaps
        &&& if scan.returns {b.active.vm.frame.pc == 121 && b.active.kind(fs) == Kind::Return}
                else {next < limit && b.active.vm.frame.pc == 132 && b.active.kind(fs) == Kind::Loop}
    }),
    decreases limit-first,
{
    let v = path.v;
    let short = v[first].active.slots[2].value < 4;
    reveal(FinalScan::steps);
    reveal(ordinary_trial_first_indices);
    let (after,g,body,full) = ordinary_trial_final_shared_visit(fs,bytes,path,first,limit,id,neg,used);
    match body {
        None => {
            let scan = FinalScan {visits:seq![g],rounds:Seq::empty(),exit:v[after],returns:false};
            (after,scan,seq![first,after],Seq::empty())
        },
        Some((round,observed)) => {
            if full {
                let scan = FinalScan {visits:seq![g],rounds:seq![round],exit:v[after],returns:true};
                return (after,scan,seq![first,after],seq![observed]);
            }
            let (next,rest,rest_idx,rest_bodies) =
                ordinary_trial_final_shared_scan(fs,bytes,path,after,limit,id,neg,used);
            let scan = FinalScan {visits:seq![g]+rest.visits,rounds:seq![round]+rest.rounds,..rest};
            let idx = seq![first]+rest_idx;
            let bodies = seq![observed]+rest_bodies;
            let n = scan.rounds.len() as int;
            assert((v[after].active.slots[2].value < 4) == short);
            assert forall |j: int| 0 <= j < n implies {
                let r = #[trigger] scan.rounds[j];
                let full = scan.returns && j+1 == n;
                let to = if full {scan.exit} else {scan.visits[j+1].head};
                &&& scan.visits[j].scan_steps(fs,id,neg,r.start(),false,46)
                &&& r.steps(fs,id,used) && r.tail_steps(fs,id,to,full)
            } by {
                if j == 0 {
                    assert(scan.visits[1].head == rest.start() && rest.start() == v[after]);
                    assert(!scan.returns || rest.rounds.len() > 0);
                } else {
                    let i = j-1;
                    assert(scan.visits[j] == rest.visits[i] && scan.rounds[j] == rest.rounds[i]);
                    let full = rest.returns && i+1 == rest.rounds.len();
                    let to = if full {rest.exit} else {rest.visits[i+1].head};
                    assert(rest.visits[i].scan_steps(fs,id,neg,rest.rounds[i].start(),false,46));
                    assert(rest.rounds[i].steps(fs,id,used) && rest.rounds[i].tail_steps(fs,id,to,full));
                    if !full { assert(scan.visits[j+1] == rest.visits[i+1]); }
                }
            }
            assert forall |j: int| 0 <= j < scan.visits.len() implies {
                let head = #[trigger] idx[j];
                &&& first <= head < idx[j+1] <= next && scan.visits[j].head == v[head]
            } by {
                if j > 0 {
                    assert(idx[j] == rest_idx[j-1] && idx[j+1] == rest_idx[j]);
                    assert(scan.visits[j] == rest.visits[j-1]);
                    assert(after <= rest_idx[j-1] < rest_idx[j] <= next);
                    assert(rest.visits[j-1].head == v[rest_idx[j-1]]);
                }
            }
            assert forall |j: int| 0 <= j < n implies ordinary_final_body_on_path(
                fs,v,idx[j],idx[j+1],(#[trigger] scan.rounds[j]),bodies[j],short) by {
                if j == 0 {
                    assert(idx[0] == first && idx[1] == after && bodies[0] == observed);
                } else {
                    let i = j-1;
                    assert(scan.rounds[j] == rest.rounds[i] && bodies[j] == rest_bodies[i]);
                    assert(idx[j] == rest_idx[i] && idx[j+1] == rest_idx[i+1]);
                    assert(ordinary_final_body_on_path(
                        fs,v,rest_idx[i],rest_idx[i+1],rest.rounds[i],rest_bodies[i],short));
                }
            }
            if !rest.returns {
                assert(scan.visits[n] == rest.visits[n-1] && idx[n] == rest_idx[n-1]);
                assert(scan.visits[n].scan_steps(fs,id,neg,scan.exit,true,46));
            }
            assert(scan.steps(fs,id,neg,used));
            assert(ordinary_trial_first_indices(fs,v,first,next,scan,idx,bodies));
            (next,scan,idx,bodies)
        },
    }
}


pub(super) enum OrdinaryTrialProperVisits {
    Short(ProperScan, Seq<ShortTrialVisit>),
    Long(ProperScan, Seq<LongTrialVisit>),
}

impl OrdinaryTrialProperVisits {
    pub(super) open spec fn scan(self) -> ProperScan {
        match self {
            Self::Short(scan,_) => scan,
            Self::Long(scan,_) => scan,
        }
    }

    pub(super) closed spec fn on_path(self, fs: Seq<Function>, v: Seq<RowPoint>,
        first: int, last: int, id: usize, neg: usize, slots: usize, hard: usize, count: u64) -> bool
    {
        let scan = self.scan();
        &&& 0 <= first < last < v.len() && count < 28
        &&& scan.start() == v[first] && scan.exit == v[last]
        &&& scan.start().active.slots[2].value == count
        &&& v[last].active.id == id && v[last].active.vm.frame.pc == 177
        &&& v[last].active.kind(fs) == Kind::Finish
        &&& v[last].heaps == v[first].heaps && v[last].callers == v[first].callers
        &&& scan.steps(fs,id,neg,slots,hard) && scan.outcome(0) && scan.rounds.len() <= count
        &&& forall |j: int| 0 <= j < scan.rounds.len() ==> #[trigger] scan.aligned(j,slots,hard,count)
        &&& match self {
            Self::Short(_,visits) => {
                &&& count < 4 && visits.len() == scan.rounds.len()
                &&& forall |j: int| 0 <= j < visits.len() ==>
                    (#[trigger] visits[j]).on_path(fs,v,first,last,scan.rounds[j])
            },
            Self::Long(_,visits) => {
                &&& 4 <= count && visits.len() == scan.rounds.len()
                &&& forall |j: int| 0 <= j < visits.len() ==> {
                    let visit = #[trigger] visits[j];
                    let r = scan.rounds[j];
                    &&& visit.on_path(fs,v,first,last,r)
                    &&& v[visit.call].active.id == id
                    &&& r.entered.active.id == hard && r.exit.active.id == hard
                    &&& r.entered.active.vm.frame.pc == 0 && r.entered.active.slots.len() == 16
                    &&& r.exit.callers == r.entered.callers && r.exit.heaps == r.entered.heaps
                }
            },
        }
    }
}

/// ProperScan::finish gives heap equality before ClockSelect::trial_steps
/// exists. First shallow then identifies PC177 with the audited trial exit.
#[verifier::spinoff_prover]
proof fn ordinary_trial_proper_bind_exit(fs: Seq<Function>, bytes: Seq<u8>, v: Seq<RowPoint>,
    entry: int, first: int, finish: int, back: int, id: usize, neg: usize,
    slots: usize, hard: usize, count: u64, scan: ProperScan)
    requires vm_prefix(fs,bytes,v), 0 <= entry <= first < finish < back < v.len(),
        RowTrace::ordinary_shallower(v,entry).index_of_first(true) == Some(back-entry),
        v[first].callers == v[entry].callers, scan.start() == v[first] && scan.exit == v[finish],
        proper_scan_code(fs,id,neg), trial_dispatch_code(fs,id,slots,hard),
        scan.steps(fs,id,neg,slots,hard), count < 28, ({
            let a = v[first].active;
            let l = a.slots;
            &&& a.vm.frame.pc == 132 && l.len() == 14 && l[2].value == count
            &&& crate::native_k5::divisions(l[0].value,l[1].value) == count && l[9].value == 0
        }),
    ensures finish == back-1, scan.exit == v[back-1], scan.exit.resume(fs,v[back]),
        v[finish].active.id == id && v[finish].active.vm.frame.pc == 177
            && v[finish].active.kind(fs) == Kind::Finish,
        scan.exit.heaps == scan.start().heaps && scan.exit.callers == scan.start().callers,
        scan.outcome(0) && scan.rounds.len() <= count,
        forall |j: int| 0 <= j < scan.rounds.len() ==> #[trigger] scan.aligned(j,slots,hard,count),
{
    scan.finish(fs,id,neg,slots,hard,count);
    reveal(proper_scan_code);
    assert(v[finish].active.kind(fs) == Kind::Finish);
    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    if finish < back-1 {
        assert(!matches!(v.index(finish).active.kind(fs), Kind::Return | Kind::Finish));
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_trial_proper_visits_on_call(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    entry: int, first: int, back: int, id: usize, neg: usize,
    slots: usize, hard: usize, count: u64) -> (observed: OrdinaryTrialProperVisits)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        0 <= entry <= first < back-1 < back < path.v.len(),
        RowTrace::ordinary_shallower(path.v,entry).index_of_first(true) == Some(back-entry),
        proper_scan_code(fs,id,neg), trial_dispatch_code(fs,id,slots,hard),
        count < 28,
        if count < 4 {clock_slots_closed(fs,slots)} else {clock_slots_closed(fs,hard)},
        ({
            let v = path.v;
            let a = v[first];
            let l = a.active.slots;
            &&& a.active.id == id && a.active.vm.frame.pc == 132 && l.len() == 14
            &&& l[2].value == count && l[9].value == 0
            &&& crate::native_k5::divisions(l[0].value,l[1].value) == count
            &&& a.callers == v[entry].callers
        }),
    ensures observed.on_path(fs,path.v,first,back-1,id,neg,slots,hard,count),
        observed.scan().exit.resume(fs,path.v[back]),
{
    let v = path.v;
    let last = back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    assert(v[last].resume(fs,v[back]) && v[last].callers.len() == v[first].callers.len());
    reveal(OrdinaryTrialProperVisits::on_path);
    if count < 4 {
        let (finish,scan,visits) = ordinary_proper_short_scan(fs,bytes,path,first,last,id,neg,slots,hard);
        ordinary_trial_proper_bind_exit(fs,bytes,v,entry,first,finish,back,id,neg,slots,hard,count,scan);
        OrdinaryTrialProperVisits::Short(scan,visits)
    } else {
        ordinary_long_heap_from_checked_graph(fs,bytes,v,first,last,id,hard);
        let (finish,scan,visits) = ordinary_proper_long_scan(fs,bytes,path,first,last,id,neg,slots,hard);
        ordinary_trial_proper_bind_exit(fs,bytes,v,entry,first,finish,back,id,neg,slots,hard,count,scan);
        OrdinaryTrialProperVisits::Long(scan,visits)
    }
}

pub(super) struct OrdinaryClockTrialPasses {
    pub span: ClockTrialVisit,
    pub prefix: TrialStart,
    pub final_scan: FinalScan,
    pub cut: int,
    pub first_indices: Seq<int>,
    pub first_bodies: Seq<OrdinaryFinalBodyPath>,
    pub proper: Option<OrdinaryTrialProperVisits>,
}

impl OrdinaryClockTrialPasses {
    pub(super) closed spec fn on_path(self, fs: Seq<Function>, v: Seq<RowPoint>,
        first: int, limit: int, clock: usize, trial: usize, neg: usize,
        used: usize, slots: usize, hard: usize) -> bool
    {
        let span = self.span;
        let exit = v[span.back-1];
        let clock_slots = v[first].active.slots;
        let entered = self.prefix.start().active.slots;
        let final_slots = self.final_scan.exit.active.slots;
        let count = clock_slots[11].value;
        &&& span.on_path(fs,v,first,limit,clock,trial) && clock_slots.len() == 15 && count < 28
        &&& self.prefix.start() == v[span.call+1] && self.prefix.steps(fs,trial,neg)
        &&& entered.len() == 14 && entered[0] == clock_slots[0]
        &&& entered[1] == clock_slots[1] && entered[2] == clock_slots[11]
        &&& self.final_scan.start() == self.prefix.end() && self.final_scan.steps(fs,trial,neg,used)
        &&& final_slots.len() == 14 && final_slots[0] == entered[0] && final_slots[1] == entered[1]
        &&& final_slots[2] == entered[2] && final_slots[9].value == 0
        &&& self.final_scan.start() == v[self.first_indices[0]] && self.final_scan.exit == v[self.cut]
        &&& ordinary_trial_first_indices(fs,v,self.first_indices[0],self.cut,
            self.final_scan,self.first_indices,self.first_bodies)
        &&& exit.heaps == v[span.call+1].heaps
        &&& match self.proper {
            None => self.final_scan.returns && self.cut == span.back-1 && self.final_scan.exit == exit
                && exit.active.vm.frame.pc == 121,
            Some(observed) => {
                &&& !self.final_scan.returns && self.cut < span.back-1
                &&& self.final_scan.exit.active.vm.frame.pc == 132
                &&& observed.on_path(fs,v,self.cut,span.back-1,trial,neg,slots,hard,count)
            },
        }
    }
}


#[verifier::spinoff_prover]
proof fn ordinary_clock_trial_project_passes(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, neg: usize,
    used: usize, slots: usize, hard: usize, head: SumPart, span: ClockTrialVisit)
    -> (passes: OrdinaryClockTrialPasses)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        ordinary_clock_select_trial_head_on_path(fs,path.v,first,limit,clock,trial,head,Some(span)),
        trial_graph(fs,trial,neg,used,slots,hard), ({
            let l = path.v[first].active.slots;
            &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
            &&& if l[11].value < 4 {clock_slots_closed(fs,slots)} else {clock_slots_closed(fs,hard)}
        }),
    ensures passes.span == span && passes.on_path(fs,path.v,first,limit,clock,trial,neg,used,slots,hard),
{
    reveal(ordinary_clock_select_trial_head_on_path);
    reveal(trial_graph);
    let v = path.v;
    let entry = span.call+1;
    let last = span.back-1;
    let count = v[first].active.slots[11].value;
    assert(v[last].resume(fs,v[span.back]));
    assert(matches!(v.index(last).active.kind(fs), Kind::Return | Kind::Finish));
    let (q46,prefix) = ordinary_trial_start_path(fs,bytes,path,entry,last,trial,neg);
    prefix.advance(fs,trial,neg,v[span.call]);
    let (cut,final_scan,idx,bodies) = ordinary_trial_final_shared_scan(
        fs,bytes,path,q46,last,trial,neg,used);
    final_scan.from_entry(fs,trial,neg,used,prefix,v[span.call]);
    ordinary_trial_final_bind_exit(fs,bytes,v,entry,cut,span.back,final_scan);
    let proper = if final_scan.returns {
        assert(final_scan.exit == v[last] && v[last].heaps == v[entry].heaps);
        None
    } else {
        let observed = ordinary_trial_proper_visits_on_call(
            fs,bytes,path,entry,cut,span.back,trial,neg,slots,hard,count);
        assert(observed.scan().exit.heaps == final_scan.exit.heaps) by {
            reveal(OrdinaryTrialProperVisits::on_path);
        }
        assert(v[last].heaps == v[entry].heaps) by { reveal(OrdinaryTrialProperVisits::on_path); }
        Some(observed)
    };
    let passes = OrdinaryClockTrialPasses {span,prefix,final_scan,cut,
        first_indices:idx,first_bodies:bodies,proper};
    reveal(OrdinaryClockTrialPasses::on_path);
    reveal(ordinary_trial_first_indices);
    assert(passes.on_path(fs,v,first,limit,clock,trial,neg,used,slots,hard));
    passes
}

/// Close clock PC47 through PC60. The actual per-child result obligations
/// are consumed separately after both physical scan intervals are fixed.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_trial_composed(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize,
    seed: ClockSelect) -> (out: (int, ClockSelect, Option<OrdinaryClockTrialPasses>))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first < limit < path.v.len(),
        path.v[first].active.id == clock && path.v[first].active.vm.frame.pc == 47,
        path.v[first].active.slots.len() == 15,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        seed.code.at.len() > 93 && seed.code.ready.len() > 93,
        ({
            let l = path.v[first].active.slots;
            let used = called_at(fs,trial,75);
            let slots = called_at(fs,trial,146);
            let hard = called_at(fs,trial,156);
            l[11].value < 28 ==> {
                &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
                &&& trial_graph(fs,trial,neg,used,slots,hard)
                &&& if l[11].value < 4 {clock_slots_closed(fs,slots)} else {clock_slots_closed(fs,hard)}
            }
        }),
    ensures ({
        let (next,select,taken) = out;
        let v = path.v;
        let a = v[first];
        let end = v[next];
        let x = select.code;
        &&& first < next < limit && select.start() == a && x.at[60] == end
        &&& select.trial_steps(fs,clock,trial) && sum_frame(a,end,60,select.trial_cost())
        &&& end.heaps == a.heaps && end.active.slots == a.active.slots.update(8,end.active.slots[8])
        &&& end.active.slots[8].value == select.trial_mask()
        &&& select.first == seed.first && select.second == seed.second && select.parity == seed.parity
        &&& x.at.len() == seed.code.at.len() && x.ready.len() == seed.code.ready.len()
        &&& forall |pc: int| 60 < pc < x.at.len() ==> (#[trigger] x.at[pc]) == seed.code.at[pc]
        &&& forall |pc: int| 60 < pc < x.ready.len() ==> (#[trigger] x.ready[pc]) == seed.code.ready[pc]
        &&& match taken {
            None => a.active.slots[11].value >= 28 && next == first+7
                && select.trial_cost() == 9 && select.trial_mask() == 65280,
            Some(p) => {
                let span = p.span;
                &&& p.on_path(fs,v,first,limit,clock,trial,neg,
                    called_at(fs,trial,75),called_at(fs,trial,146),called_at(fs,trial,156))
                &&& next == span.back+2 && x.at[54] == v[span.call] && x.at[55] == v[span.back]
                &&& select.entered == p.prefix.start() && select.exit == v[span.back-1]
                &&& end.active.slots[8] == select.exit.active.vm.stack.last()
                &&& select.trial_cost() == 14 + select.entered.active.vm.fuel - select.exit.active.vm.fuel
            },
        }
    }),
{
    let (head,visit) = ordinary_clock_select_trial_head(fs,bytes,path,first,limit,clock,trial,guard,neg);
    reveal(ordinary_clock_select_trial_head_on_path);
    let taken = match visit {
        None => None,
        Some(span) => {
            let p = ordinary_clock_trial_project_passes(fs,bytes,path,first,limit,clock,trial,neg,
                called_at(fs,trial,75),called_at(fs,trial,146),called_at(fs,trial,156),head,span);
            assert(path.v[span.call+1].heaps == path.v[span.back-1].heaps) by {
                reveal(OrdinaryClockTrialPasses::on_path);
            }
            Some(p)
        },
    };
    let (next,select) = ordinary_clock_select_trial_close(
        fs,bytes,path,first,limit,clock,trial,guard,neg,head,visit,seed);
    reveal(OrdinaryClockTrialPasses::on_path);
    (next,select,taken)
}

impl OrdinaryClockTrialPasses {
    pub(super) open spec fn proper_for_contract(self) -> ProperScan {
        match self.proper {
            Some(observed) => observed.scan(),
            None => ProperScan {
                visits:Seq::empty(),rounds:Seq::empty(),returned:self.final_scan.exit,
                output:self.prefix.code,exit:self.final_scan.exit,full:false,
            },
        }
    }
}


spec fn ordinary_general_prefix_seed(anchor: RowPoint) -> GeneralPrefix {
    let blank = SumPart {
        at: Seq::<RowPoint>::empty(),
        ready: Seq::<ReplayState>::empty(),
    };
    let unused_not = NegCall {
        caller: anchor,
        entered: anchor,
        read: anchor.active.vm,
        zero: anchor.active.vm,
        exit: anchor,
        next: anchor,
    };
    GeneralPrefix {
        code: blank,
        neg: unused_not,
        visits: Seq::<SumPart>::empty(),
        ones: blank,
        outside: unused_not,
        broken: unused_not,
        last: LastCall {
            code: blank,
            visits: Seq::<SumPart>::empty(),
            hit: false,
            tail: blank,
            packed: PackedLast {code: blank, visits: Seq::<SumPart>::empty(), hit: false},
            sparse: SparseLast {visits: Seq::<SumPart>::empty(), hit: false},
            returned: anchor,
        },
        narrow_test: unused_not,
        wide: Seq::<SumPart>::empty(),
        paired: Seq::<SumPart>::empty(),
        narrow: Seq::<SumPart>::empty(),
    }
}
/// The long arm of the original per-round existential.
pub(super) open spec fn ordinary_long_trial_visit_steps(fs: Seq<Function>, r: TrialDispatch,
    slots: usize, hard: usize, neg: usize) -> bool
{
    let mask = r.entered.active.slots[0].value;
    if mask == 32512 {
        exists |t: HardLast| #[trigger] t.steps(r,fs,hard)
    } else if mask == 61184 {
        exists |t: HardZero| #[trigger] t.steps(r,fs,hard)
    } else {
        exists |t: GeneralPrefix| #[trigger] t.steps(r,fs,hard,slots,neg)
    }
}

/// Bind the original FinalScan and ClockSelect contracts once all visited
/// rounds supply their selected steps witness. The early PC121 arm needs none.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_long_visits_for_final(fs: Seq<Function>, id: usize, neg: usize,
    used: usize, slots: usize, hard: usize, prefix: TrialStart, select: ClockSelect,
    final_scan: FinalScan, scan: ProperScan)
    requires 4 <= select.start().active.slots[11].value < 28,
        used == called_at(fs,id,75), slots == called_at(fs,id,146), hard == called_at(fs,id,156),
        select.entered == prefix.start(), prefix.steps(fs,id,neg),
        final_scan.steps(fs,id,neg,used), final_scan.start() == prefix.end(),
        if final_scan.returns { final_scan.exit == select.exit } else {
            &&& scan.steps(fs,id,neg,slots,hard) && scan.start() == final_scan.exit
            &&& scan.exit == select.exit
            &&& forall |j: int| 0 <= j < scan.rounds.len() ==> ordinary_long_trial_visit_steps(
                fs, (#[trigger] scan.rounds[j]), slots, hard, neg)
        },
    ensures final_scan.trial_visits(fs,id,neg,used,slots,hard,prefix,select,scan),
        select.child_visits(fs,id,neg),
{
    reveal(FinalScan::trial_visits);
    if !final_scan.returns {
        let count = select.start().active.slots[11].value;
        assert forall |j: int| 0 <= j < scan.rounds.len() implies {
            let r = #[trigger] scan.rounds[j];
            &&& !r.late(count,j)
            &&& ordinary_long_trial_visit_steps(fs,r,slots,hard,neg)
        } by {
            assert(!scan.rounds[j].late(count,j));
            assert(ordinary_long_trial_visit_steps(fs,scan.rounds[j],slots,hard,neg));
        }
    }
    assert(final_scan.trial_visits(fs,id,neg,used,slots,hard,prefix,select,scan));
    reveal(ClockSelect::child_visits);
    assert(exists |p: TrialStart, t: FinalScan, s: ProperScan| #[trigger]
        t.trial_visits(fs,id,neg,called_at(fs,id,75),called_at(fs,id,146),called_at(fs,id,156),
            p,select,s)) by {
        assert(final_scan.trial_visits(fs,id,neg,called_at(fs,id,75),called_at(fs,id,146),
            called_at(fs,id,156),prefix,select,scan));
    }
}

/// Dispatch the original long round on the complete incoming mask word.
#[verifier::spinoff_prover]
proof fn ordinary_long_trial_visit_project(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    r: TrialDispatch, visit: LongTrialVisit, first: int, finish: int,
    trial: usize, slots: usize, hard: usize, neg: usize)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        trial_dispatch_code(fs,trial,slots,hard), called_at(fs,trial,5) == neg,
        neg_code(fs,neg), accum_code(fs,slots,neg),
        visit.on_path(fs,path.v,first,finish,r), r.code.at[156].active.id == trial,
        r.entered.active.id == hard && r.exit.callers == r.entered.callers,
    ensures ordinary_long_trial_visit_steps(fs,r,slots,hard,neg),
{
    reveal(trial_dispatch_code);
    let mask = r.entered.active.slots[0].value;
    if mask == 32512 {
        assert(super::single_missing::ordinary_hard_last_on_path(
            fs,path.v,r,visit.call,visit.back,hard));
        let trace = super::single_missing::ordinary_hard_last_project(
            fs,bytes,path,r,visit.call,visit.back,hard);
        assert(exists |t: HardLast| #[trigger] t.steps(r,fs,hard))
            by { assert(trace.steps(r,fs,hard)); }
    } else if mask == 61184 {
        let trace = super::single_missing::ordinary_long_hard_zero(
            fs,bytes,path,r,visit,first,finish,hard);
        assert(exists |t: HardZero| #[trigger] t.steps(r,fs,hard))
            by { assert(trace.steps(r,fs,hard)); }
    } else {
        let seed = ordinary_general_prefix_seed(r.entered);
        let (_,trace) = super::general_prefix::ordinary_general_prefix_complete(
            fs,bytes,path,r,visit,first,finish,trial,hard,slots,neg,seed);
        assert(exists |t: GeneralPrefix| #[trigger] t.steps(r,fs,hard,slots,neg))
            by { assert(trace.steps(r,fs,hard,slots,neg)); }
    }
}

/// Attach the visited long children to the same outer trial execution.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_long_visits_on_trace(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    id: usize, neg: usize, used: usize, slots: usize, hard: usize, prefix: TrialStart,
    select: ClockSelect, final_scan: FinalScan, scan: ProperScan, visits: Seq<LongTrialVisit>,
    first: int, finish: int)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        4 <= select.start().active.slots[11].value < 28,
        trial_graph(fs,id,neg,used,slots,hard),
        used == called_at(fs,id,75), slots == called_at(fs,id,146), hard == called_at(fs,id,156),
        select.entered == prefix.start(), prefix.steps(fs,id,neg),
        final_scan.steps(fs,id,neg,used), final_scan.start() == prefix.end(),
        if final_scan.returns { final_scan.exit == select.exit } else {
            &&& scan.steps(fs,id,neg,slots,hard) && scan.start() == final_scan.exit
            &&& scan.exit == select.exit
            &&& 0 <= first < finish < path.v.len()
            &&& scan.start() == path.v[first] && scan.exit == path.v[finish]
            &&& visits.len() == scan.rounds.len()
            &&& forall |j: int| 0 <= j < visits.len() ==> {
                let visit = #[trigger] visits[j];
                let r = scan.rounds[j];
                &&& visit.on_path(fs,path.v,first,finish,r)
                &&& path.v[visit.call].active.id == id
                &&& r.entered.active.id == hard && r.exit.callers == r.entered.callers
            }
        },
    ensures final_scan.trial_visits(fs,id,neg,used,slots,hard,prefix,select,scan),
        select.child_visits(fs,id,neg),
{
    reveal(trial_graph);
    reveal(trial_start_code);
    reveal(slots_ones_code);
    assert(fs[id as int].code@[5].kind == Kind::Call(neg));
    if !final_scan.returns {
        assert forall |j: int| 0 <= j < scan.rounds.len() implies
            ordinary_long_trial_visit_steps(fs,(#[trigger] scan.rounds[j]),slots,hard,neg) by {
            let r = scan.rounds[j];
            let visit = visits[j];
            assert(visit.on_path(fs,path.v,first,finish,r));
            assert(r.code.at[156] == path.v[visit.call] && r.code.at[156].active.id == id);
            ordinary_long_trial_visit_project(fs,bytes,path,r,visit,first,finish,id,slots,hard,neg);
        }
    }
    ordinary_long_visits_for_final(fs,id,neg,used,slots,hard,prefix,select,final_scan,scan);
}
// Place in leaf_clock_hard's existing verus! block with the composed selector.
// Use the Some(p) returned with select and the original PC47 path and bounds.

/// Attach the short child certificates for the selected PC54 call.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_short_children(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize,
    select: ClockSelect, p: OrdinaryClockTrialPasses)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), select.trial_steps(fs,clock,trial),
        trial_graph(fs,trial,neg,called_at(fs,trial,75),called_at(fs,trial,146),called_at(fs,trial,156)),
        p.on_path(fs,path.v,first,limit,clock,trial,neg,
            called_at(fs,trial,75),called_at(fs,trial,146),called_at(fs,trial,156)),
        path.v[first].active.vm.frame.pc == 47,
        select.start() == path.v[first],
        select.entered == p.prefix.start() && select.exit == path.v[p.span.back-1],
        ({
            let l = select.start().active.slots;
            &&& l[11].value < 4
            &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
        }),
    ensures p.final_scan.trial_visits(fs,trial,neg,called_at(fs,trial,75),
            called_at(fs,trial,146),called_at(fs,trial,156),p.prefix,select,p.proper_for_contract()),
        select.child_visits(fs,trial,neg),
{
    reveal(OrdinaryClockTrialPasses::on_path);
    reveal(OrdinaryTrialProperVisits::on_path);
    let used = called_at(fs,trial,75);
    let slots = called_at(fs,trial,146);
    let hard = called_at(fs,trial,156);
    assert(neg_code(fs,neg)) by {
        reveal(trial_graph);
        reveal(trial_start_code);
    }

    let v = path.v;
    let count = v[first].active.slots[11].value;
    let scan = p.proper_for_contract();
    let finish = p.span.back-1;
    let visits = match p.proper {
        None => {
            assert(p.final_scan.returns && p.cut == finish && p.final_scan.exit == select.exit);
            Seq::<ShortTrialVisit>::empty()
        },
        Some(observed) => {
            assert(!p.final_scan.returns);
            assert(observed.on_path(fs,v,p.cut,finish,trial,neg,slots,hard,count));
            match observed {
                OrdinaryTrialProperVisits::Short(s,visits) => {
                    assert(scan == s && scan.start() == p.final_scan.exit && scan.exit == select.exit);
                    assert(visits.len() == scan.rounds.len());
                    visits
                },
                OrdinaryTrialProperVisits::Long(_,_) => {
                    assert(4 <= count);
                    assert(false);
                    Seq::<ShortTrialVisit>::empty()
                },
            }
        },
    };
    ordinary_short_selected_visits(fs,bytes,path,clock,trial,guard,neg,used,slots,hard,
        p.prefix,select,p.final_scan,scan,visits,p.cut,finish);
}
/// Attach the long child certificates for the selected PC54 call.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_long_children(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize,
    select: ClockSelect, p: OrdinaryClockTrialPasses)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), select.trial_steps(fs,clock,trial),
        trial_graph(fs,trial,neg,called_at(fs,trial,75),called_at(fs,trial,146),called_at(fs,trial,156)),
        p.on_path(fs,path.v,first,limit,clock,trial,neg,
            called_at(fs,trial,75),called_at(fs,trial,146),called_at(fs,trial,156)),
        path.v[first].active.vm.frame.pc == 47, select.start() == path.v[first],
        select.entered == p.prefix.start() && select.exit == path.v[p.span.back-1],
        ({
            let l = select.start().active.slots;
            &&& 4 <= l[11].value < 28
            &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
        }),
    ensures p.final_scan.trial_visits(fs,trial,neg,called_at(fs,trial,75),
            called_at(fs,trial,146),called_at(fs,trial,156),p.prefix,select,p.proper_for_contract()),
        select.child_visits(fs,trial,neg),
{
    reveal(OrdinaryClockTrialPasses::on_path);
    reveal(OrdinaryTrialProperVisits::on_path);
    let used = called_at(fs,trial,75);
    let slots = called_at(fs,trial,146);
    let hard = called_at(fs,trial,156);
    let v = path.v;
    let count = v[first].active.slots[11].value;
    let scan = p.proper_for_contract();
    let finish = p.span.back-1;
    let visits = match p.proper {
        None => {
            assert(p.final_scan.returns && p.cut == finish && p.final_scan.exit == select.exit);
            Seq::<LongTrialVisit>::empty()
        },
        Some(observed) => {
            assert(!p.final_scan.returns);
            assert(observed.on_path(fs,v,p.cut,finish,trial,neg,slots,hard,count));
            match observed {
                OrdinaryTrialProperVisits::Long(s,visits) => {
                    assert(scan == s && scan.start() == p.final_scan.exit && scan.exit == select.exit);
                    assert(visits.len() == scan.rounds.len());
                    visits
                },
                OrdinaryTrialProperVisits::Short(_,_) => {
                    assert(count < 4);
                    assert(false);
                    Seq::<LongTrialVisit>::empty()
                },
            }
        },
    };
    ordinary_long_visits_on_trace(fs,bytes,path,trial,neg,used,slots,hard,
        p.prefix,select,p.final_scan,scan,visits,p.cut,finish);
}
/// Project the two physical scans and install the original visited-child certificate
/// at the same PC47/54/55/60 selection boundary.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_with_visits(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize,
    seed: ClockSelect) -> (out: (int, ClockSelect))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first < limit < path.v.len(),
        path.v[first].active.id == clock && path.v[first].active.vm.frame.pc == 47,
        path.v[first].active.slots.len() == 15,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        seed.code.at.len() > 93 && seed.code.ready.len() > 93,
        ({
            let l = path.v[first].active.slots;
            let used = called_at(fs,trial,75);
            let slots = called_at(fs,trial,146);
            let hard = called_at(fs,trial,156);
            l[11].value < 28 ==> {
                &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
                &&& trial_graph(fs,trial,neg,used,slots,hard)
                &&& if l[11].value < 4 {clock_slots_closed(fs,slots)} else {clock_slots_closed(fs,hard)}
            }
        }),
    ensures ({
        let (next,select) = out;
        let v = path.v;
        let a = v[first];
        let end = v[next];
        let x = select.code;
        &&& first < next < limit && select.start() == a && x.at[60] == end
        &&& select.trial_steps(fs,clock,trial) && sum_frame(a,end,60,select.trial_cost())
        &&& end.heaps == a.heaps && end.active.slots == a.active.slots.update(8,end.active.slots[8])
        &&& end.active.slots[8].value == select.trial_mask()
        &&& select.first == seed.first && select.second == seed.second && select.parity == seed.parity
        &&& x.at.len() == seed.code.at.len() && x.ready.len() == seed.code.ready.len()
        &&& forall |pc: int| 60 < pc < x.at.len() ==> (#[trigger] x.at[pc]) == seed.code.at[pc]
        &&& forall |pc: int| 60 < pc < x.ready.len() ==> (#[trigger] x.ready[pc]) == seed.code.ready[pc]
        &&& if a.active.slots[11].value < 28 {
            select.child_visits(fs,trial,neg)
        } else {
            &&& next == first+7 && select.trial_cost() == 9 && select.trial_mask() == 65280
        }
    }),
{
    let (next,select,taken) = ordinary_clock_select_trial_composed(
        fs,bytes,path,first,limit,clock,trial,guard,neg,seed);
    let count = path.v[first].active.slots[11].value;
    match taken {
        None => { assert(count >= 28); },
        Some(p) => {
            reveal(OrdinaryClockTrialPasses::on_path);
            assert(count < 28);
            if count < 4 {
                ordinary_clock_select_short_children(fs,bytes,path,first,limit,clock,trial,guard,neg,select,p);
            } else {
                ordinary_clock_select_long_children(fs,bytes,path,first,limit,clock,trial,guard,neg,select,p);
            }
        },
    }
    (next,select)
}
// Insert inside the existing verus! block in front_guard/leaf_clock_hard.rs.

spec fn ordinary_clock_guard_scalar_pc(pc: int) -> bool {
    pc == 0 || 6 <= pc < 29 || 31 <= pc < 35 || 36 <= pc < 39
        || 41 <= pc < 45 || pc == 46 || 48 <= pc < 52 || pc == 53
}

spec fn ordinary_clock_guard_scalar_table(lo: int, hi: int) -> bool
    decreases hi-lo,
{
    if lo < hi {
        let op = GUARD@[lo];
        matches!(op, Kind::Local(_) | Kind::Op(0..=11)) && ordinary_clock_guard_scalar_table(lo+1,hi)
    } else {true}
}

proof fn ordinary_clock_guard_scalar_at(lo: int, hi: int, pc: int)
    requires 0 <= lo <= pc < hi <= 55, ordinary_clock_guard_scalar_table(lo,hi),
    ensures ({
        let op = GUARD@[pc];
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    }),
    decreases pc-lo,
{
    if lo < pc {
        ordinary_clock_guard_scalar_at(lo+1,hi,pc);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_guard_table(fs: Seq<Function>, id: usize, neg: usize)
    requires guard_code(fs,id,neg),
    ensures id < fs.len(), fs[id as int].args == 2, fs[id as int].slots == 5,
        neg_code(fs,neg), fs[id as int].code@.len() == 55,
        ({
            let c = fs[id as int].code@;
            &&& c[0].kind == Kind::Local(Local::Get(1))
            &&& c[1].kind == Kind::Call(neg) && c[2].kind == Kind::If(6)
            &&& c[29].kind == Kind::Call(neg) && c[39].kind == Kind::Call(neg)
            &&& c[30].kind == Kind::If(36) && c[35].kind == Kind::End(None)
            &&& c[40].kind == Kind::If(46) && c[45].kind == Kind::End(None)
            &&& c[47].kind == Kind::If(53) && c[52].kind == Kind::End(None)
            &&& c[54].kind == Kind::Finish
        }),
        forall |pc: int| ordinary_clock_guard_scalar_pc(pc) ==> {
            let op = (#[trigger] fs[id as int].code@[pc]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
{
    reveal(guard_code);
    let c = fs[id as int].code@;
    assert(GUARD@[0] == Kind::Local(Local::Get(1)) && GUARD@[1] == Kind::Call(0)
        && GUARD@[2] == Kind::If(6) && GUARD@[29] == Kind::Call(0)
        && GUARD@[39] == Kind::Call(0) && GUARD@[30] == Kind::If(36)
        && GUARD@[35] == Kind::End(None) && GUARD@[40] == Kind::If(46)
        && GUARD@[45] == Kind::End(None) && GUARD@[47] == Kind::If(53)
        && GUARD@[52] == Kind::End(None) && GUARD@[54] == Kind::Finish) by(compute);
    assert(ordinary_clock_guard_scalar_table(0,1) && ordinary_clock_guard_scalar_table(6,29)
        && ordinary_clock_guard_scalar_table(31,35) && ordinary_clock_guard_scalar_table(36,39)
        && ordinary_clock_guard_scalar_table(41,45) && ordinary_clock_guard_scalar_table(46,47)
        && ordinary_clock_guard_scalar_table(48,52) && ordinary_clock_guard_scalar_table(53,54)) by(compute);
    assert forall |pc: int| ordinary_clock_guard_scalar_pc(pc) implies {
        let op = (#[trigger] c[pc]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        let (lo,hi) = if pc == 0 {(0int,1int)} else if pc < 29 {(6int,29int)}
            else if pc < 35 {(31int,35int)} else if pc < 39 {(36int,39int)}
            else if pc < 45 {(41int,45int)} else if pc == 46 {(46int,47int)}
            else if pc < 52 {(48int,52int)} else {(53int,54int)};
        ordinary_clock_guard_scalar_at(lo,hi,pc);
        assert(c[pc].kind == GUARD@[pc]);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_guard_head(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    entry: int, limit: int, id: usize, neg: usize) -> (n: NegCall)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        guard_code(fs,id,neg), 0 <= entry <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        path.v[limit].callers.len() == path.v[entry].callers.len(),
        path.v[entry].active.id == id && path.v[entry].active.vm.frame.pc == 0,
        path.v[entry].active.slots.len() == 5 && path.v[entry].active.slots[1].value > 0,
    ensures ({
        let v = path.v;
        let first = v[entry];
        let after = v[entry+7];
        &&& entry+7 <= limit
        &&& ordinary_proper_scalar_edge(fs,v,entry,id,0,0)
        &&& n.caller == v[entry+1] && n.next == v[entry+6] && n.steps(fs,neg)
        &&& n.caller.callers == first.callers && n.caller.heaps == first.heaps
        &&& n.next.callers == first.callers && n.next.heaps == first.heaps
        &&& n.caller.files == first.files && n.next.files == first.files
        &&& string_dispatch(fs,id,v[entry+6],after)
        &&& after.active.id == id && after.active.vm.frame.pc == 6
        &&& after.callers == first.callers && after.heaps == first.heaps
        &&& after.files == first.files
    }),
{
    ordinary_clock_guard_table(fs,id,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,entry,limit,id,0,1);
    let call = entry+1;
    let resume = call+5;
    let before = v[entry].active;
    assert(ordinary_proper_scalar_edge(fs,v,entry,id,0,0));
    assert(string_local(fs,id,v[entry],v[call]));
    assert(v[call].active.vm.stack == before.vm.stack.push(before.slots[1]));
    assert(v[call].active.kind(fs) == Kind::Call(neg) && call < limit);
    let n = ordinary_short_child_not(fs,bytes,path,call,limit,neg);
    n.advance(fs,neg);
    assert(v[resume].active.vm.frame.pc == 2 && v[resume].active.vm.stack.last().value == 0);
    assert(v[resume].active.kind(fs) == Kind::If(6));
    RowTrace::parse_recover_line_control(fs,bytes,v,resume,limit);
    RowTrace::launch_vm_step(fs,bytes,v,resume);
    assert(v[resume+1].files == v[resume].files);
    assert(v[resume+1].active.vm.frame.pc == 6);
    n
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_guard_bind_line(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    g: GuardCall, rows: Seq<RowPoint>, first: int, lo: int, hi: int)
    requires 0 <= lo < hi < 55, rows.len() == 55,
        0 <= first && first+hi-lo < v.len(),
        id < fs.len() && hi < fs[id as int].code@.len(),
        g.at == Seq::new(55, |p: int| rows[p].active.vm),
        g.locals == Seq::new(55, |p: int| rows[p].active.slots),
        forall |p: int| lo <= p <= hi ==> (#[trigger] rows[p]) == v[first+p-lo],
        forall |p: int| lo <= p < hi ==> #[trigger] ordinary_proper_scalar_edge(fs,v,first,id,lo,p),
    ensures forall |p: int| lo <= p < hi ==> #[trigger] g.edge(fs,id,p),
{
    reveal(GuardCall::edge);
    assert forall |p: int| lo <= p < hi implies #[trigger] g.edge(fs,id,p) by {
        assert(rows[p] == v[first+p-lo] && rows[p+1] == v[first+p+1-lo]);
        assert(ordinary_proper_scalar_edge(fs,v,first,id,lo,p));
        assert(g.at[p].frame.pc == p);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_guard_bind_branch(fs: Seq<Function>, v: Seq<RowPoint>, id: usize,
    g: GuardCall, rows: Seq<RowPoint>, first: int, next: int, pc: int)
    requires 0 <= pc && pc+6 < 55, rows.len() == 55,
        0 <= first < next < v.len(),
        id < fs.len() && pc+6 < fs[id as int].code@.len(),
        g.at == Seq::new(55, |p: int| rows[p].active.vm),
        g.locals == Seq::new(55, |p: int| rows[p].active.slots),
        rows[pc] == v[first] && rows[pc+6] == v[next],
        fs[id as int].code@[pc+5].kind == Kind::End(None),
        string_dispatch(fs,id,v[first],v[first+1]),
        ({
            let take = v[first].active.vm.stack.last().value != 0;
            &&& next == first + if take {6int} else {1int}
            &&& take ==> {
                &&& forall |p: int| pc < p < pc+6 ==> (#[trigger] rows[p]) == v[first+p-pc]
                &&& forall |p: int| pc < p < pc+5 ==>
                    #[trigger] ordinary_proper_scalar_edge(fs,v,first+1,id,pc+1,p)
                &&& string_dispatch(fs,id,v[first+5],v[next])
            }
        }),
    ensures g.branch(fs,id,pc),
{
    reveal(GuardCall::branch);
    let take = v[first].active.vm.stack.last().value != 0;
    assert((g.at[pc].stack.last().value != 0) == take);
    if take {
        assert(rows[pc+1] == v[first+1] && rows[pc+5] == v[first+5]);
        ordinary_clock_guard_bind_line(fs,v,id,g,rows,first+1,pc+1,pc+5);
        assert(ordinary_proper_scalar_edge(fs,v,first+1,id,pc+1,pc+4));
        assert(g.at[pc+5].frame.pc == pc+5);
        assert(g.edge(fs,id,pc+5)) by { reveal(GuardCall::edge); }
        assert forall |p: int| pc < p < pc+6 implies #[trigger] g.edge(fs,id,p) by {
            if p < pc+5 { assert(g.edge(fs,id,p)); }
        }
    } else {
        assert(rows[pc+6] == v[first+1]);
    }
    assert(g.branch(fs,id,pc));
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_guard_bind_point(g: GuardCall, row: RowPoint, pc: int)
    requires 0 <= pc < g.at.len() && pc < g.locals.len(),
        g.at[pc] == row.active.vm && g.locals[pc] == row.active.slots,
        row.active.id == g.entered.active.id,
        row.callers == g.entered.callers && row.heaps == g.entered.heaps,
        row.files == g.entered.files,
    ensures g.point(pc) == row,
{
    assert(g.point(pc).active == row.active);
    assert(g.point(pc).callers == row.callers && g.point(pc).heaps == row.heaps);
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_guard_body(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    call: int, back: int, id: usize, neg: usize) -> (g: GuardCall)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        guard_code(fs,id,neg), 0 <= call && call+1 < back < path.v.len(),
        path.v[call].call(fs,path.v[call+1]) && path.v[call+1].active.id == id,
        path.v[call+1].active.slots.len() == 5 && path.v[call+1].active.slots[1].value > 0,
        RowTrace::ordinary_shallower(path.v,call+1).index_of_first(true) == Some(back-call-1),
    ensures g.steps(fs,id,neg), g.caller == path.v[call], g.entered == path.v[call+1],
        g.exit == path.v[back-1], g.next == path.v[back], g.exit.active.id == id,
        g.exit.active.vm.frame.pc == 54,
        g.exit.resume(fs,g.next),
        g.exit.callers == g.entered.callers && g.exit.heaps == g.entered.heaps,
{
    ordinary_clock_guard_table(fs,id,neg);
    let v = path.v;
    let entry = call+1;
    let limit = back-1;
    RowTrace::ordinary_first_shallow(fs,bytes,v,entry);
    assert(v[limit].resume(fs,v[back]) && v[limit].callers.len() == v[entry].callers.len());
    assert(matches!(v.index(limit).active.kind(fs), Kind::Return | Kind::Finish));
    let n0 = ordinary_clock_guard_head(fs,bytes,path,entry,limit,id,neg);
    let q6 = entry+7;
    ordinary_proper_scalar_run(fs,bytes,path,q6,limit,id,6,29);
    let q29 = q6+23;
    assert(v[q29].active.kind(fs) == Kind::Call(neg) && q29 < limit);
    let n1 = ordinary_short_child_not(fs,bytes,path,q29,limit,neg);
    n1.advance(fs,neg);
    let q30 = q29+5;
    assert(v[q30].active.vm.frame.pc == 30 && v[q30].active.id == id);
    let q36 = ordinary_short_flag(fs,bytes,path,q30,limit,id,30);
    ordinary_short_ones_flag_heap(fs,v,q30,q36,id,30);

    ordinary_proper_scalar_run(fs,bytes,path,q36,limit,id,36,39);
    let q39 = q36+3;
    assert(v[q39].active.kind(fs) == Kind::Call(neg) && q39 < limit);
    let n2 = ordinary_short_child_not(fs,bytes,path,q39,limit,neg);
    n2.advance(fs,neg);
    let q40 = q39+5;
    assert(v[q40].active.vm.frame.pc == 40 && v[q40].active.id == id);
    let q46 = ordinary_short_flag(fs,bytes,path,q40,limit,id,40);
    ordinary_short_ones_flag_heap(fs,v,q40,q46,id,40);

    ordinary_proper_scalar_run(fs,bytes,path,q46,limit,id,46,47);
    let q47 = q46+1;
    let q53 = ordinary_short_flag(fs,bytes,path,q47,limit,id,47);
    ordinary_short_ones_flag_heap(fs,v,q47,q53,id,47);
    ordinary_proper_scalar_run(fs,bytes,path,q53,limit,id,53,54);
    let q54 = q53+1;
    assert(q54 <= limit && v[q54].active.kind(fs) == Kind::Finish);
    assert(v[q54].callers == v[entry].callers && v[q54].heaps == v[entry].heaps);
    assert(q54 == limit) by {
        if q54 < limit {
            assert(!matches!(v.index(q54).active.kind(fs), Kind::Return | Kind::Finish));
        }
    }

    let take30 = v[q30].active.vm.stack.last().value != 0;
    let take40 = v[q40].active.vm.stack.last().value != 0;
    let take47 = v[q47].active.vm.stack.last().value != 0;
    let rows = Seq::new(55, |pc: int| {
        if pc == 0 || pc == 1 {v[entry+pc]}
        else if pc == 2 {n0.next}
        else if 6 <= pc <= 29 {v[q6+pc-6]}
        else if pc == 30 || take30 && 30 < pc < 36 {v[q30+pc-30]}
        else if 36 <= pc <= 39 {v[q36+pc-36]}
        else if pc == 40 || take40 && 40 < pc < 46 {v[q40+pc-40]}
        else if 46 <= pc <= 47 {v[q46+pc-46]}
        else if take47 && 47 < pc < 53 {v[q47+pc-47]}
        else if 53 <= pc <= 54 {v[q53+pc-53]}
        else {v[entry]}
    });
    let g = GuardCall {
        caller: v[call], entered: v[entry], exit: v[limit], next: v[back],
        at: Seq::new(55, |pc: int| rows[pc].active.vm),
        locals: Seq::new(55, |pc: int| rows[pc].active.slots),
        nots: seq![n0,n1,n2],
    };

    assert(rows[0] == v[entry] && rows[1] == v[entry+1]);
    assert forall |p: int| 6 <= p <= 29 implies (#[trigger] rows[p]) == v[q6+p-6] by {}
    assert forall |p: int| 36 <= p <= 39 implies (#[trigger] rows[p]) == v[q36+p-36] by {}
    assert(rows[46] == v[q46] && rows[47] == v[q47]);
    assert(rows[53] == v[q53] && rows[54] == v[q54]);
    ordinary_clock_guard_bind_line(fs,v,id,g,rows,entry,0,1);
    ordinary_clock_guard_bind_line(fs,v,id,g,rows,q6,6,29);
    ordinary_clock_guard_bind_line(fs,v,id,g,rows,q36,36,39);
    ordinary_clock_guard_bind_line(fs,v,id,g,rows,q46,46,47);
    ordinary_clock_guard_bind_line(fs,v,id,g,rows,q53,53,54);
    assert(rows[30] == v[q30] && rows[40] == v[q40]);
    if take30 {
        assert forall |p: int| 30 < p < 36 implies (#[trigger] rows[p]) == v[q30+p-30] by {}
    }
    if take40 {
        assert forall |p: int| 40 < p < 46 implies (#[trigger] rows[p]) == v[q40+p-40] by {}
    }
    if take47 {
        assert forall |p: int| 47 < p < 53 implies (#[trigger] rows[p]) == v[q47+p-47] by {}
    }
    ordinary_clock_guard_bind_branch(fs,v,id,g,rows,q30,q36,30);
    ordinary_clock_guard_bind_branch(fs,v,id,g,rows,q40,q46,40);
    ordinary_clock_guard_bind_branch(fs,v,id,g,rows,q47,q53,47);

    assert(rows[2] == n0.next && rows[29] == n1.caller && rows[30] == n1.next);
    assert(rows[39] == n2.caller && rows[40] == n2.next);
    assert(n0.caller.active.id == id && n0.next.active.id == id);
    assert(n1.caller.active.id == id && n1.next.active.id == id);
    assert(n2.caller.active.id == id && n2.next.active.id == id);
    assert(n1.caller.callers == g.entered.callers && n1.caller.heaps == g.entered.heaps);
    assert(n1.next.callers == g.entered.callers && n1.next.heaps == g.entered.heaps);
    assert(n2.caller.callers == g.entered.callers && n2.caller.heaps == g.entered.heaps);
    assert(n2.next.callers == g.entered.callers && n2.next.heaps == g.entered.heaps);
    assert(v[limit].files == v[entry].files);
    assert(n1.caller.files == g.entered.files && n1.next.files == g.entered.files);
    assert(n2.caller.files == g.entered.files && n2.next.files == g.entered.files);
    ordinary_clock_guard_bind_point(g,v[entry],0);
    ordinary_clock_guard_bind_point(g,v[limit],54);
    ordinary_clock_guard_bind_point(g,n0.caller,1);
    ordinary_clock_guard_bind_point(g,n0.next,2);
    ordinary_clock_guard_bind_point(g,n1.caller,29);
    ordinary_clock_guard_bind_point(g,n1.next,30);
    ordinary_clock_guard_bind_point(g,n2.caller,39);
    ordinary_clock_guard_bind_point(g,n2.next,40);
    assert(g.point(0) == v[entry] && g.point(54) == v[limit]);
    assert(g.point(1) == n0.caller && g.point(2) == n0.next);
    assert(g.point(29) == n1.caller && g.point(30) == n1.next);
    assert(g.point(39) == n2.caller && g.point(40) == n2.next);
    assert(g.via(fs,neg,1,0) && g.via(fs,neg,29,1) && g.via(fs,neg,39,2));
    assert(string_dispatch(fs,id,rows[2],rows[6]));
    assert forall |p: int| 6 <= p <= 28 || 36 <= p <= 38 || p == 46 || p == 53
        implies #[trigger] g.edge(fs,id,p) by {
        if p < 29 {
            assert(g.edge(fs,id,p));
        } else if p <= 38 {
            assert(g.edge(fs,id,p));
        } else if p == 46 {
            assert(g.edge(fs,id,46));
        } else {
            assert(g.edge(fs,id,53));
        }
    }
    assert(g.steps(fs,id,neg)) by { reveal(GuardCall::steps); }
    g
}

/// Project the actual guard_set child of clock PC66 or PC76 at its first resume.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_guard_call(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    clock: usize, trial: usize, guard: usize, neg: usize, call: int, back: int) -> (g: GuardCall)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg),
        0 <= call && call+1 < back < path.v.len(),
        path.v[call].active.id == clock,
        path.v[call].active.vm.frame.pc == 66 || path.v[call].active.vm.frame.pc == 76,
        path.v[call].active.vm.stack.len() >= 2 && path.v[call].active.vm.stack.last().value > 0,
        RowTrace::ordinary_shallower(path.v,call+1).index_of_first(true) == Some(back-call-1),
    ensures ({
        let v = path.v;
        let stack = v[call].active.vm.stack;
        &&& g.steps(fs,guard,neg)
        &&& g.caller == v[call] && g.entered == v[call+1]
        &&& g.exit == v[back-1] && g.next == v[back]
        &&& g.entered.active.id == guard && g.entered.active.vm.frame.pc == 0
        &&& g.entered.active.slots.len() == 5
        &&& g.entered.active.slots[0] == stack[stack.len()-2]
        &&& g.entered.active.slots[1] == stack.last()
        &&& g.exit.active.id == guard && g.exit.active.vm.frame.pc == 54
        &&& g.exit.resume(fs,g.next)
        &&& g.exit.callers == g.entered.callers && g.exit.heaps == g.entered.heaps
        &&& g.next.active.id == clock && g.next.active.vm.frame.pc == v[call].active.vm.frame.pc+1
        &&& g.next.active.vm.stack == stack.take(stack.len()-2).push(g.exit.active.slots[0])
        &&& g.next.callers == g.caller.callers && g.next.heaps == g.caller.heaps
    }),
{
    reveal(select_clock_code);
    let v = path.v;
    let caller = v[call];
    let entry = v[call+1];
    let pc = caller.active.vm.frame.pc as int;
    assert(fs[clock as int].code@[pc].kind == Kind::Call(guard));
    assert(caller.active.kind(fs) == Kind::Call(guard));
    RowTrace::launch_vm_step(fs,bytes,v,call);
    assert(caller.call(fs,entry));
    assert(entry.active.id == guard);
    ordinary_clock_guard_table(fs,guard,neg);
    let stack = caller.active.vm.stack;
    let base = entry.active.vm.frame.base as int;
    assert(base == stack.len()-2);
    assert(entry.active.slots[0] == stack[base] && entry.active.slots[1] == stack.last());

    let g = ordinary_clock_guard_body(fs,bytes,path,call,back,guard,neg);
    g.advance(fs,guard,neg);
    g
}
// Insert in the existing leaf_clock_hard verus! block, with the separate
// clock-guard-call.part.rs producer. The entry is the original clock PC60.

#[verifier::spinoff_prover]
proof fn ordinary_clock_select_short_code(fs: Seq<Function>, clock: usize,
    trial: usize, guard: usize, neg: usize)
    requires select_clock_code(fs,clock,trial,guard,neg),
    ensures ({
        let c = fs[clock as int].code@;
        &&& clock < fs.len() && c.len() > 93
        &&& c[63].kind == Kind::If(80) && c[66].kind == Kind::Call(guard)
        &&& c[73].kind == Kind::If(79) && c[76].kind == Kind::Call(guard)
        &&& c[78].kind == Kind::End(None) && c[79].kind == Kind::Else(93)
        &&& forall |p: int| 60 <= p < 63 || 64 <= p < 66 || 67 <= p < 73
                || 74 <= p < 76 || p == 77 ==> {
            let op = (#[trigger] c[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
    }),
{
    reveal(select_clock_code);
    use Kind::{Local as L, Call, Else, End, If, Op};
    use Local::{Get, Push, Set};
    let code = fs[clock as int].code@;
    let table = seq![
        L(Get(11)), L(Push(3)), Op(11), If(80),
        L(Get(8)), L(Get(1)), Call(0), L(Set(8)),
        L(Get(0)), L(Get(1)), Op(4), L(Set(9)), L(Get(9)), If(79),
        L(Get(8)), L(Get(9)), Call(0), L(Set(8)), End(None), Else(93),
    ];
    assert(CLOCK_SELECT@.subrange(13,33) == table) by (compute);
    assert forall |p: int| 60 <= p < 63 || 64 <= p < 66 || 67 <= p < 73
            || 74 <= p < 76 || p == 77 implies {
        let op = (#[trigger] code[p]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(code[p].kind == CLOCK_SELECT@[p-47] && code[p].kind == table[p-60]);
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_clock_select_short_line(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, lo: int, hi: int) -> (line: SumPart)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        0 <= first <= limit < path.v.len(), clock < fs.len(),
        60 <= lo <= hi <= 93 && hi < fs[clock as int].code@.len(),
        path.v[first].active.id == clock && path.v[first].active.vm.frame.pc == lo,
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        forall |p: int| lo <= p < hi ==> {
            let op = (#[trigger] fs[clock as int].code@[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        },
    ensures ({
        let v = path.v;
        let end = first+hi-lo;
        &&& end <= limit && v[end].active.id == clock && v[end].active.vm.frame.pc == hi
        &&& v[end].callers == v[first].callers && v[end].heaps == v[first].heaps
        &&& line.at.len() == 94 && line.ready == Seq::new(94, |p: int| line.at[p].active.vm)
        &&& line.steps(fs,clock,lo,hi)
        &&& forall |p: int| lo <= p <= hi ==> (#[trigger] line.at[p]) == v[first+p-lo]
        &&& forall |p: int| lo <= p < hi ==> #[trigger]
            ordinary_proper_scalar_edge(fs,v,first,clock,lo,p)
    }),
{
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,clock,lo,hi);
    let at = Seq::new(94, |p: int| if lo <= p <= hi {v[first+p-lo]} else {v[first]});
    let line = SumPart {at,ready:Seq::new(94, |p: int| at[p].active.vm)};
    ordinary_short_shifted_line(fs,v,line,first,clock,lo,hi);
    line
}

/// The two load sites differ only in the source slot for the positive divisor.
#[verifier::spinoff_prover]
proof fn ordinary_clock_select_short_guard(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize, pc: int)
    -> (out: (int, GuardCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        pc == 64 || pc == 74,
        ({
            let a = path.v[first];
            let divisor = if pc == 64 {1int} else {9int};
            &&& a.active.id == clock && a.active.vm.frame.pc == pc && a.active.slots.len() == 15
            &&& a.active.slots[divisor].value > 0
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (back,g) = out;
        let v = path.v;
        let a = v[first];
        let divisor = if pc == 64 {1int} else {9int};
        let call = first+2;
        &&& call+1 < back <= limit
        &&& RowTrace::ordinary_shallower(v,call+1).index_of_first(true) == Some(back-call-1)
        &&& g.steps(fs,guard,neg) && g.caller == v[call] && g.entered == v[call+1]
        &&& g.exit == v[back-1] && g.next == v[back] && g.exit.resume(fs,g.next)
        &&& g.entered.active.slots[0] == a.active.slots[8]
        &&& g.entered.active.slots[1] == a.active.slots[divisor]
        &&& v[back].active.id == clock && v[back].active.vm.frame.pc == pc+3
        &&& v[back].active.slots == a.active.slots && v[back].callers == a.callers
        &&& v[back].heaps == a.heaps
        &&& forall |p: int| pc <= p < pc+2 ==> #[trigger]
            ordinary_proper_scalar_edge(fs,v,first,clock,pc,p)
    }),
{
    let v = path.v;
    let a = v[first];
    let c = fs[clock as int].code@;
    ordinary_clock_select_short_code(fs,clock,trial,guard,neg);
    let line = ordinary_clock_select_short_line(fs,bytes,path,first,limit,clock,pc,pc+2);
    let call = first+2;
    let d = if pc == 64 {1usize} else {9usize};
    assert(CLOCK_SELECT@[17] == Kind::Local(Get(8))
        && CLOCK_SELECT@[18] == Kind::Local(Get(1))
        && CLOCK_SELECT@[27] == Kind::Local(Get(8))
        && CLOCK_SELECT@[28] == Kind::Local(Get(9))) by (compute);
    reveal(SumPart::steps);
    line.select_op(fs,clock,trial,guard,neg,pc);
    line.select_op(fs,clock,trial,guard,neg,pc+1);
    assert(line.executed(fs,clock,pc,Kind::Local(Get(8))));
    assert(line.executed(fs,clock,pc+1,Kind::Local(Get(d))));
    assert(v[call].active.slots == a.active.slots);
    assert(v[call].active.vm.stack == a.active.vm.stack.push(a.active.slots[8]).push(a.active.slots[d as int]));
    assert(v[call].active.vm.stack.len() >= 2
        && v[call].active.vm.stack.last() == a.active.slots[d as int]);

    assert(v[call].active.kind(fs) == Kind::Call(guard) && call < limit);
    assert(c.len() <= usize::MAX);
    let back = RowTrace::ordinary_walk_call_return(fs,bytes,v,call,limit);
    let g = ordinary_clock_guard_call(fs,bytes,path,clock,trial,guard,neg,call,back);
    assert(g.exit.resume(fs,g.next));
    (back,g)
}

/// Carry the existing trial and visited-child witnesses through an unchanged PC0..60 table.
#[verifier::spinoff_prover]
proof fn ordinary_clock_select_keep_trial_and_children(fs: Seq<Function>, clock: usize, trial: usize,
    neg: usize, before: ClockSelect, after: ClockSelect)
    requires before.trial_steps(fs,clock,trial),
        before.code.at.len() > 93 && before.code.ready.len() > 93,
        after.code.at.len() > 93 && after.code.ready.len() > 93,
        after.code.at.take(61) == before.code.at.take(61),
        after.code.ready.take(61) == before.code.ready.take(61),
        after.entered == before.entered && after.exit == before.exit,
    ensures after.trial_steps(fs,clock,trial),
        before.child_visits(fs,trial,neg) ==> after.child_visits(fs,trial,neg),
{
    let old = before.code;
    let code = after.code;
    assert forall |p: int| 0 <= p <= 60 implies (#[trigger] code.at[p]) == old.at[p] by {
        assert(code.at.take(61)[p] == code.at[p] && old.at.take(61)[p] == old.at[p]);
    }
    assert forall |p: int| 0 <= p <= 60 implies (#[trigger] code.ready[p]) == old.ready[p] by {
        assert(code.ready.take(61)[p] == code.ready[p] && old.ready.take(61)[p] == old.ready[p]);
    }
    reveal(ClockSelect::trial_steps);
    ordinary_short_ones_copy_steps(fs,clock,old,code,47,50);
    assert(code.at[50] == old.at[50]);
    if old.trial_start_taken(50) {
        ordinary_short_ones_copy_steps(fs,clock,old,code,51,54);
        ordinary_short_ones_copy_steps(fs,clock,old,code,55,56);
    } else {
        ordinary_short_ones_copy_steps(fs,clock,old,code,57,59);
    }
    assert(after.trial_steps(fs,clock,trial));
    assert(after.start() == before.start());
    if before.child_visits(fs,trial,neg) {
        reveal(ClockSelect::child_visits);
        let used = called_at(fs,trial,75);
        let slots = called_at(fs,trial,146);
        let hard = called_at(fs,trial,156);
        let (p,f,s) = choose |p: TrialStart,f: FinalScan,s: ProperScan| #[trigger]
            f.trial_visits(fs,trial,neg,used,slots,hard,p,before,s);
        assert(f.trial_visits(fs,trial,neg,used,slots,hard,p,after,s)) by {
            reveal(FinalScan::trial_visits);
        }
        assert(after.child_visits(fs,trial,neg));
    }
}

/// Project the short guard route and attach it to the existing trial selector.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_short_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize,
    prefix: ClockSelect) -> (out: (int, ClockSelect))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), prefix.trial_steps(fs,clock,trial),
        prefix.code.at.len() > 93 && prefix.code.ready.len() > 93,
        0 <= first < limit < path.v.len(), prefix.code.at[60] == path.v[first],
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first];
            &&& a.active.id == clock && a.active.vm.frame.pc == 60 && a.active.slots.len() == 15
            &&& a.active.slots[11].value < 3 && a.active.slots[1].value > 0
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,select) = out;
        let v = path.v;
        let x = select.code;
        let again = x.trial_start_taken(73);
        &&& first < next <= limit && select.end() == v[next]
        &&& v[next].active.id == clock && v[next].active.vm.frame.pc == 93
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
        &&& select.trial_steps(fs,clock,trial) && select.steps(fs,clock,trial,guard,neg)
        &&& !again ==> select.second == prefix.second
        &&& select.entered == prefix.entered && select.exit == prefix.exit && select.parity == prefix.parity
        &&& select.start() == prefix.start() && x.at[60] == v[first]
        &&& x.at.len() == prefix.code.at.len() && x.ready.len() == prefix.code.ready.len()
        &&& x.at.take(61) == prefix.code.at.take(61)
        &&& x.ready.take(61) == prefix.code.ready.take(61)
        &&& prefix.child_visits(fs,trial,neg) ==> select.child_visits(fs,trial,neg)
    }),
{
    ordinary_clock_select_short_code(fs,clock,trial,guard,neg);
    let v = path.v;
    let gate = ordinary_clock_select_short_line(fs,bytes,path,first,limit,clock,60,63);
    let q63 = first+3;
    ordinary_short_single_loop_control(fs,bytes,v,q63,limit,clock,63);
    let q64 = q63+1;
    let take = v[q63].active.vm.stack.last().value != 0;
    let target = if take {64int} else {80int};
    let gate_code = SumPart {at:gate.at.update(target,v[q64]),..gate};
    ordinary_short_ones_copy_steps(fs,clock,gate,gate_code,60,63);
    assert(gate_code.trial_start_if(fs,clock,63,80));
    gate_code.select_limit(fs,clock,trial,guard,neg,60,3,80);
    assert(take && v[q64].active.vm.frame.pc == 64);

    let (q67,g1) = ordinary_clock_select_short_guard(
        fs,bytes,path,q64,limit,clock,trial,guard,neg,64);
    let mid = ordinary_clock_select_short_line(fs,bytes,path,q67,limit,clock,67,73);
    let q73 = q67+6;
    assert(v[q67].active.slots.len() == 15);
    assert(v[q73].active.slots.len() == 15 && v[q73].active.vm.stack.last() == v[q73].active.slots[9]) by {
        reveal(SumPart::steps);
        mid.select_op(fs,clock,trial,guard,neg,67);
        mid.select_op(fs,clock,trial,guard,neg,68);
        mid.select_op(fs,clock,trial,guard,neg,69);
        mid.select_op(fs,clock,trial,guard,neg,70);
        mid.select_op(fs,clock,trial,guard,neg,71);
        mid.select_op(fs,clock,trial,guard,neg,72);
        assert(CLOCK_SELECT@[25] == Kind::Local(Get(9))) by (compute);
        assert(v[q73].active.slots == mid.at[72].active.slots);
        assert(v[q73].active.vm.stack == mid.at[72].active.vm.stack.push(mid.at[72].active.slots[9]));
    }
    ordinary_short_single_loop_control(fs,bytes,v,q73,limit,clock,73);
    let again = v[q73].active.vm.stack.last().value != 0;
    let arm = q73+1;
    let (q79,q77,g2) = if again {
        assert(v[arm].active.vm.frame.pc == 74 && v[arm].active.slots == v[q73].active.slots);
        let (q77,g2) = ordinary_clock_select_short_guard(
            fs,bytes,path,arm,limit,clock,trial,guard,neg,74);
        ordinary_proper_scalar_run(fs,bytes,path,q77,limit,clock,77,78);
        let q78 = q77+1;
        ordinary_short_single_loop_control(fs,bytes,v,q78,limit,clock,78);
        (q78+1,q77,g2)
    } else {(arm,arm,prefix.second)};
    assert(v[q79].active.vm.frame.pc == 79);
    ordinary_short_single_loop_control(fs,bytes,v,q79,limit,clock,79);
    let next = q79+1;

    let at = Seq::new(prefix.code.at.len(), |p: int| {
        if 61 <= p <= 63 {v[first+p-60]}
        else if 64 <= p <= 66 {v[q64+p-64]}
        else if 67 <= p <= 73 {v[q67+p-67]}
        else if again && 74 <= p <= 76 {v[arm+p-74]}
        else if again && 77 <= p <= 78 {v[q77+p-77]}
        else if p == 79 {v[q79]}
        else if p == 93 {v[next]}
        else {prefix.code.at[p]}
    });
    let ready = Seq::new(prefix.code.ready.len(), |p: int| {
        if 61 <= p <= 73 || again && 74 <= p <= 78 || p == 79 || p == 93 {at[p].active.vm}
        else {prefix.code.ready[p]}
    });
    let code = SumPart {at,ready};
    ordinary_short_shifted_line(fs,v,code,first,clock,60,63);
    ordinary_short_shifted_line(fs,v,code,q64,clock,64,66);
    ordinary_short_shifted_line(fs,v,code,q67,clock,67,73);
    assert(code.trial_start_taken(73) == again && code.trial_start_if(fs,clock,73,79));
    if again {
        ordinary_short_shifted_line(fs,v,code,arm,clock,74,76);
        ordinary_short_shifted_line(fs,v,code,q77,clock,77,78);
        assert(g2.caller == at[76] && g2.next == at[77]);
        assert(string_dispatch(fs,clock,at[78],at[79]));
    }
    assert(string_dispatch(fs,clock,at[79],at[93]));
    assert(code.at.take(61) =~= prefix.code.at.take(61));
    assert(code.ready.take(61) =~= prefix.code.ready.take(61));
    let select = ClockSelect {code,first:g1,second:g2,..prefix};
    ordinary_clock_select_keep_trial_and_children(fs,clock,trial,neg,prefix,select);
    assert(select.short_steps(fs,clock,guard,neg)) by { reveal(ClockSelect::short_steps); }
    assert(select.steps(fs,clock,trial,guard,neg)) by {
        reveal(ClockSelect::steps);
        assert(code.trial_start_taken(63) && code.trial_start_if(fs,clock,63,80));
    }
    (next,select)
}
// Insert in leaf_clock_hard's existing verus! block, with the ordinary clock selectors.
// This producer starts at the actual PC60. The upstream child_visits proof is attached
// separately, and its certificate can be carried through the splice.

#[verifier::spinoff_prover]
proof fn ordinary_clock_select_long_tail_code(fs: Seq<Function>, clock: usize, trial: usize,
    guard: usize, neg: usize)
    requires select_clock_code(fs,clock,trial,guard,neg),
    ensures ({
        let c = fs[clock as int].code@;
        &&& clock < fs.len() && c.len() > 93 && neg_code(fs,neg)
        &&& c[63].kind == Kind::If(80) && c[85].kind == Kind::Call(neg)
        &&& c[86].kind == Kind::If(92) && c[91].kind == Kind::End(None)
        &&& c[92].kind == Kind::End(None)
        &&& forall |p: int| 60 <= p < 63 || 80 <= p < 85 || 87 <= p < 91 ==> {
            let op = (#[trigger] c[p]).kind;
            matches!(op, Kind::Local(_) | Kind::Op(0..=11))
        }
    }),
{
    use Kind::{Local as L, Op, If, Call, End};
    use Local::{Get, Push, Set};
    reveal(select_clock_code);
    reveal(guard_code);
    let c = fs[clock as int].code@;
    let gate = seq![L(Get(11)),L(Push(3)),Op(11),If(80)];
    let tail = seq![
        L(Get(8)),L(Push(917504)),Op(8),L(Set(8)),L(Get(12)),Call(0),If(92),
        L(Get(8)),L(Push(65536)),Op(8),L(Set(8)),End(None),End(None),
    ];
    assert(CLOCK_SELECT@.subrange(13,17) == gate) by(compute);
    assert(CLOCK_SELECT@.subrange(33,46) == tail) by(compute);
    assert forall |p: int| 60 <= p < 63 || 80 <= p < 85 || 87 <= p < 91 implies {
        let op = (#[trigger] c[p]).kind;
        matches!(op, Kind::Local(_) | Kind::Op(0..=11))
    } by {
        assert(c[p].kind == if p < 63 {gate[p-60]} else {tail[p-80]});
    }
}

/// Recover PC63's actual false dispatch. The original select_limit proves the count test.
#[verifier::spinoff_prover]
proof fn ordinary_clock_select_long_tail_gate(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize)
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        ({
            let a = path.v[first].active;
            &&& a.id == clock && a.vm.frame.pc == 60 && a.slots.len() == 15
            &&& a.slots[11].value >= 3
        }),
    ensures ({
        let v = path.v;
        let a = v[first];
        let b = v[first+4];
        &&& first+4 <= limit && b.active.id == clock && b.active.vm.frame.pc == 80
        &&& b.callers == a.callers && b.heaps == a.heaps && b.active.slots == a.active.slots
        &&& v[first+3].active.vm.stack.last().value == 0
        &&& string_dispatch(fs,clock,v[first+3],b)
        &&& forall |p: int| 60 <= p < 63 ==>
            #[trigger] ordinary_proper_scalar_edge(fs,v,first,clock,60,p)
    }),
{
    ordinary_clock_select_long_tail_code(fs,clock,trial,guard,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,clock,60,63);
    let test = first+3;
    ordinary_short_single_loop_control(fs,bytes,v,test,limit,clock,63);
    let take = v[test].active.vm.stack.last().value != 0;
    let arm = test+1;
    let dst = if take {64int} else {80int};
    let at = Seq::new(94, |p: int| {
        if 60 <= p <= 63 {v[first+p-60]}
        else if p == dst {v[arm]}
        else {v[first]}
    });
    let code = SumPart {at,ready:Seq::new(94, |p: int| at[p].active.vm)};
    ordinary_short_shifted_line(fs,v,code,first,clock,60,63);
    assert(code.trial_start_taken(63) == take && string_dispatch(fs,clock,at[63],at[dst]));
    code.select_limit(fs,clock,trial,guard,neg,60,3,80);
    assert(!take);
}

/// Project the long arm's actual PC85 call, PC86 resume, and PC92 join.
#[verifier::spinoff_prover]
proof fn ordinary_clock_select_long_tail_body(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize)
    -> (out: (int, SumPart, NegCall))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        path.v[first].active.id == clock && path.v[first].active.vm.frame.pc == 80,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
    ensures ({
        let (next,code,parity) = out;
        let v = path.v;
        let test = first+10;
        let more = code.trial_start_taken(86);
        let join = test + if more {6int} else {1int};
        &&& first < next <= limit && next == join+1
        &&& code.at.len() == 94 && code.ready.len() == 94
        &&& forall |p: int| 80 <= p <= 85 ==> (#[trigger] code.at[p]) == v[first+p-80]
        &&& code.at[86] == v[test] && code.at[92] == v[join] && code.at[93] == v[next]
        &&& more ==> (forall |p: int| 87 <= p <= 91 ==> (#[trigger] code.at[p]) == v[test+p-86])
        &&& parity.caller == code.at[85] && parity.next == code.at[86] && parity.steps(fs,neg)
        &&& code.steps(fs,clock,80,85) && ordinary_short_early_flag_steps(fs,clock,code,86)
        &&& string_dispatch(fs,clock,code.at[92],code.at[93])
        &&& v[next].active.id == clock && v[next].active.vm.frame.pc == 93
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    ordinary_clock_select_long_tail_code(fs,clock,trial,guard,neg);
    let v = path.v;
    ordinary_proper_scalar_run(fs,bytes,path,first,limit,clock,80,85);
    let call = first+5;
    assert(call < limit && v[call].active.kind(fs) == Kind::Call(neg));
    let parity = ordinary_short_child_not(fs,bytes,path,call,limit,neg);
    parity.advance(fs,neg);
    let test = call+5;
    assert(v[test].active.vm.frame.pc == 86);
    let more = v[test].active.vm.stack.last().value != 0;
    let join = ordinary_short_flag(fs,bytes,path,test,limit,clock,86);
    ordinary_short_ones_flag_heap(fs,v,test,join,clock,86);
    assert(v[join].active.kind(fs) == Kind::End(None));
    ordinary_short_single_loop_control(fs,bytes,v,join,limit,clock,92);
    let next = join+1;
    assert(v[next].active.vm.frame.pc == 93);

    let at = Seq::new(94, |p: int| {
        if 80 <= p <= 85 {v[first+p-80]}
        else if p == 86 {v[test]}
        else if more && 87 <= p <= 91 {v[test+p-86]}
        else if p == 92 {v[join]}
        else if p == 93 {v[next]}
        else {v[first]}
    });
    let code = SumPart {at,ready:Seq::new(94, |p: int| at[p].active.vm)};
    ordinary_short_shifted_line(fs,v,code,first,clock,80,85);
    assert(code.trial_start_taken(86) == more && code.trial_start_if(fs,clock,86,92));
    if more {
        ordinary_short_shifted_line(fs,v,code,test+1,clock,87,91);
        assert(string_dispatch(fs,clock,at[91],at[92]));
    }
    assert(ordinary_short_early_flag_steps(fs,clock,code,86));
    assert(string_dispatch(fs,clock,at[92],at[93]));
    (next,code,parity)
}

/// Extend the checked prefix on the actual long clock route and stop at the actual PC93.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_long_tail(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize, prefix: ClockSelect)
    -> (out: (int, ClockSelect))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first <= limit < path.v.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        prefix.trial_steps(fs,clock,trial), prefix.code.at.len() > 93 && prefix.code.ready.len() > 93,
        ({
            let a = path.v[first];
            &&& prefix.code.at[60] == a && a.active.id == clock && a.active.vm.frame.pc == 60
            &&& a.active.slots.len() == 15 && a.active.slots[11].value >= 3
            &&& path.v[limit].callers.len() <= a.callers.len()
        }),
    ensures ({
        let (next,select) = out;
        let v = path.v;
        let x = select.code;
        let more = x.trial_start_taken(86);
        &&& first < next <= limit && next == first + if more {21int} else {16int}
        &&& select == (ClockSelect {code:x,parity:select.parity,..prefix})
        &&& x.at.len() == prefix.code.at.len() && x.ready.len() == prefix.code.ready.len()
        &&& x.at.take(61) == prefix.code.at.take(61) && x.ready.take(61) == prefix.code.ready.take(61)
        &&& select.start() == prefix.start() && select.end() == v[next]
        &&& select.trial_steps(fs,clock,trial) && select.long_steps(fs,clock,neg)
        &&& select.steps(fs,clock,trial,guard,neg) && !x.trial_start_taken(63)
        &&& prefix.child_visits(fs,trial,neg) ==> select.child_visits(fs,trial,neg)
        &&& x.at[60] == v[first] && x.at[63] == v[first+3] && x.at[80] == v[first+4]
        &&& forall |p: int| 60 <= p <= 63 ==> (#[trigger] x.at[p]) == v[first+p-60]
        &&& forall |p: int| 80 <= p <= 85 ==> (#[trigger] x.at[p]) == v[first+4+p-80]
        &&& select.parity.caller == v[first+9] && select.parity.next == v[first+14]
        &&& x.at[86] == v[first+14] && x.at[92] == v[next-1]
        &&& more ==> (forall |p: int| 87 <= p <= 91 ==> (#[trigger] x.at[p]) == v[first+14+p-86])
        &&& v[next].active.id == clock && v[next].active.vm.frame.pc == 93
        &&& v[next].callers == v[first].callers && v[next].heaps == v[first].heaps
    }),
{
    let v = path.v;
    ordinary_clock_select_long_tail_gate(fs,bytes,path,first,limit,clock,trial,guard,neg);
    let arm = first+4;
    let (next,body,parity) = ordinary_clock_select_long_tail_body(
        fs,bytes,path,arm,limit,clock,trial,guard,neg);
    let more = body.trial_start_taken(86);
    let at = Seq::new(prefix.code.at.len(), |p: int| {
        if 61 <= p <= 63 {v[first+p-60]}
        else if 80 <= p <= 86 || more && 87 <= p <= 91 || p == 92 || p == 93 {body.at[p]}
        else {prefix.code.at[p]}
    });
    let ready = Seq::new(prefix.code.ready.len(), |p: int| {
        if 61 <= p <= 63 {at[p].active.vm}
        else if 80 <= p <= 86 || more && 87 <= p <= 91 || p == 92 || p == 93 {body.ready[p]}
        else {prefix.code.ready[p]}
    });
    let code = SumPart {at,ready};
    let select = ClockSelect {code,parity,..prefix};
    assert(at.take(61) =~= prefix.code.at.take(61));
    assert(ready.take(61) =~= prefix.code.ready.take(61));
    ordinary_clock_select_keep_trial_and_children(fs,clock,trial,neg,prefix,select);
    ordinary_short_shifted_line(fs,v,code,first,clock,60,63);
    ordinary_short_ones_copy_steps(fs,clock,body,code,80,85);
    if more {
        ordinary_short_ones_copy_steps(fs,clock,body,code,87,91);
    }
    assert(code.trial_start_taken(86) == more);
    assert(string_dispatch(fs,clock,at[92],at[93]));
    assert(select.long_steps(fs,clock,neg)) by { reveal(ClockSelect::long_steps); }
    assert(!code.trial_start_taken(63) && string_dispatch(fs,clock,at[63],at[80]));
    assert(select.steps(fs,clock,trial,guard,neg)) by { reveal(ClockSelect::steps); }
    (next,select)
}
/// Recover the complete selected ordinary clock path from PC47 to PC93.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_clock_select_complete(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, clock: usize, trial: usize, guard: usize, neg: usize,
    seed: ClockSelect) -> (out: (int, ClockSelect))
    requires vm_prefix(fs,bytes,path.v), RowTrace::ordinary_edges(fs,bytes,path.v,path.seg),
        select_clock_code(fs,clock,trial,guard,neg), 0 <= first < limit < path.v.len(),
        path.v[first].active.id == clock && path.v[first].active.vm.frame.pc == 47,
        path.v[first].active.slots.len() == 15,
        path.v[limit].callers.len() <= path.v[first].callers.len(),
        matches!(path.v.index(limit).active.kind(fs), Kind::Return | Kind::Finish),
        seed.code.at.len() > 93 && seed.code.ready.len() > 93,
        ({
            let l = path.v[first].active.slots;
            let used = called_at(fs,trial,75);
            let slots = called_at(fs,trial,146);
            let hard = called_at(fs,trial,156);
            &&& l[1].value > 0
            &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
            &&& l[12].value == divisor_mask(l[0].value,l[1].value,1)
            &&& l[11].value < 28 ==> {
                &&& trial_graph(fs,trial,neg,used,slots,hard)
                &&& if l[11].value < 4 {clock_slots_closed(fs,slots)} else {clock_slots_closed(fs,hard)}
            }
        }),
    ensures ({
        let (next,select) = out;
        let v = path.v;
        let a = v[first];
        let b = v[next];
        let l = a.active.slots;
        let m = b.active.slots;
        &&& first < next <= limit && select.start() == a && select.end() == b
        &&& select.steps(fs,clock,trial,guard,neg)
        &&& l[11].value < 28 ==> select.child_visits(fs,trial,neg)
        &&& sum_frame(a,b,93,select.trial_cost()+select.guard_cost())
        &&& b.heaps == a.heaps && m.len() == 15
        &&& forall |j: int| 0 <= j < 15 && j != 8 && j != 9 ==> (#[trigger] m[j]) == l[j]
        &&& m[8].value == clock_guards(l[0].value,l[1].value,select.trial_mask())
    }),
{
    let v = path.v;
    let (middle,prefix) = ordinary_clock_select_with_visits(fs,bytes,path,first,limit,clock,trial,guard,neg,seed);
    let l = v[first].active.slots;
    assert(v[middle].active.slots.len() == 15 && v[middle].active.slots[11] == l[11]);
    let (next,select) = if l[11].value < 3 {
        ordinary_clock_select_short_tail(fs,bytes,path,middle,limit,clock,trial,guard,neg,prefix)
    } else {
        ordinary_clock_select_long_tail(fs,bytes,path,middle,limit,clock,trial,guard,neg,prefix)
    };
    assert(select.start() == prefix.start());
    select.selected(fs,clock,trial,guard,neg);
    (next,select)
}
/// Read every short scan round and the final output from the same path.
/// Each continuing round starts the recursion at its actual PC132 edge.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_proper_short_scan(fs: Seq<Function>, bytes: Seq<u8>, path: DrivePath,
    first: int, limit: int, id: usize, neg: usize, slots: usize, hard: usize)
    -> (out: (int, ProperScan, Seq<ShortTrialVisit>))
    requires vm_prefix(fs, bytes, path.v), RowTrace::ordinary_edges(fs, bytes, path.v, path.seg),
        proper_scan_code(fs, id, neg), trial_dispatch_code(fs, id, slots, hard),
        clock_slots_closed(fs, slots), 0 <= first <= limit < path.v.len(),
        ({
            let a = path.v[first];
            let end = path.v[limit];
            &&& a.active.id == id && a.active.vm.frame.pc == 132 && a.active.slots.len() == 14
            &&& a.active.slots[2].value < 4 && end.callers.len() <= a.callers.len()
            &&& matches!(end.active.kind(fs), Kind::Return | Kind::Finish)
        }),
    ensures ({
        let (finish, scan, visits) = out;
        &&& first < finish <= limit && scan.visits.len() > 0
        &&& scan.start() == path.v[first] && scan.exit == path.v[finish]
        &&& scan.exit.active.id == id && scan.exit.active.vm.frame.pc == 177
        &&& scan.steps(fs, id, neg, slots, hard)
        &&& visits.len() == scan.rounds.len()
        &&& forall |j: int| 0 <= j < visits.len() ==>
            (#[trigger] visits[j]).on_path(fs, path.v, first, finish, scan.rounds[j])
        &&& forall |j: int| 0 <= j < visits.len() - 1 ==>
            (#[trigger] visits[j]).back < (#[trigger] visits[j + 1]).call
    }),
    decreases limit - first,
{
    reveal(ProperScan::steps);
    let v = path.v;
    let a = v[first];
    let (target, guard) = ordinary_proper_guard(fs, bytes, path, first, limit, id, neg, 132, 1, 174);
    if a.active.slots[1].value == 0 {
        let output = ordinary_proper_output(fs, bytes, path, target, limit, id, neg);
        let scan = ProperScan {
            visits: seq![guard],
            rounds: seq![],
            returned: v[target],
            output,
            exit: v[target + 3],
            full: false,
        };
        return (target + 3, scan, seq![]);
    }
    let (back, dispatch) = ordinary_trial_short_dispatch(fs, bytes, path, target, limit, id, slots, hard);
    let full = dispatch.end().active.slots[8].value == 65280;
    let (next, round) = ordinary_proper_trial_tail(fs, bytes, path, back + 6, limit, id, neg, slots, hard, dispatch);
    let visit = ShortTrialVisit { call: target + 8, back };
    assert(visit.on_path(fs, v, first, next, round));
    assert(guard.scan_steps(fs, id, neg, round.start(), false, 132));
    if full {
        let output = ordinary_proper_output(fs, bytes, path, next, limit, id, neg);
        let scan = ProperScan {
            visits: seq![guard],
            rounds: seq![round],
            returned: v[next],
            output,
            exit: v[next + 3],
            full: true,
        };
        assert(scan.steps(fs, id, neg, slots, hard));
        return (next + 3, scan, seq![visit]);
    }
    assert(first < next <= limit);
    assert(v[next].callers == a.callers);
    assert(v[next].active.slots[2] == a.active.slots[2]);
    let (finish, rest, rest_visits) = ordinary_proper_short_scan(fs, bytes, path, next, limit, id, neg, slots, hard);
    let scan = ProperScan {
        visits: seq![guard] + rest.visits,
        rounds: seq![round] + rest.rounds,
        ..rest
    };
    let visits = seq![visit] + rest_visits;
    let n = scan.rounds.len() as int;
    assert forall |j: int| 0 <= j < n implies {
        let r = #[trigger] scan.rounds[j];
        let done = scan.full && j + 1 == n;
        let to = if done { scan.returned } else { scan.visits[j + 1].head };
        &&& scan.visits[j].scan_steps(fs, id, neg, r.start(), false, 132)
        &&& r.steps(fs, id, slots, hard)
        &&& r.tail_steps(fs, id, to, done)
    } by {
        if j == 0 {
            assert(scan.rounds[0] == round && scan.visits[0] == guard);
            assert(!(scan.full && n == 1) && scan.visits[1].head == rest.start());
            assert(rest.start() == v[next]);
        } else {
            assert(scan.rounds[j] == rest.rounds[j - 1]);
            assert(scan.visits[j] == rest.visits[j - 1]);
            let r = rest.rounds[j - 1];
            let done = rest.full && j == rest.rounds.len();
            let to = if done { rest.returned } else { rest.visits[j].head };
            assert(rest.visits[j - 1].scan_steps(fs, id, neg, r.start(), false, 132));
            assert(r.steps(fs, id, slots, hard) && r.tail_steps(fs, id, to, done));
            if !done { assert(scan.visits[j + 1] == rest.visits[j]); }
        }
    }
    assert(scan.steps(fs, id, neg, slots, hard));
    assert forall |j: int| 0 <= j < visits.len() implies
        (#[trigger] visits[j]).on_path(fs, v, first, finish, scan.rounds[j]) by {
        if j == 0 {
            assert(visits[j] == visit && scan.rounds[j] == round);
        } else {
            assert(visits[j] == rest_visits[j - 1] && scan.rounds[j] == rest.rounds[j - 1]);
            assert(rest_visits[j - 1].on_path(fs, v, next, finish, rest.rounds[j - 1]));
        }
    }
    assert forall |j: int| 0 <= j < visits.len() - 1 implies
        (#[trigger] visits[j]).back < (#[trigger] visits[j + 1]).call by {
        if j == 0 {
            assert(rest_visits[0].on_path(fs, v, next, finish, rest.rounds[0]));
            assert(visits[0] == visit && visits[1] == rest_visits[0]);
        } else {
            assert(visits[j] == rest_visits[j - 1] && visits[j + 1] == rest_visits[j]);
        }
    }
    (finish, scan, visits)
}

/// Fetch the two actual table indices and build the six digit-sum arguments.
#[verifier::spinoff_prover]
proof fn short_board_digits_entry(fs: Seq<Function>, bytes: Seq<u8>, reader: usize, board: usize,
    p: Plain) -> (q: Plain)
    requires clock_sum_code(fs, p.id, reader, board), p.pc == 97, p.l.len() == 15,
        p.x == Words::Empty, p.l[11] == 3,
    ensures ({
        let args = piled(seq![p.l[2], p.l[4], 2, 1, 0, 8], Words::Empty);
        &&& p.run(fs, bytes, 14) == Turn::Go(q) && p.safe(fs, bytes, 14)
        &&& q == (Plain { pc: 111, x: args, l: p.l.update(10, 2), paid: p.paid + 23, ..p })
    }),
{
    reveal(clock_sum_code);
    let e = Words::Empty;
    let saved = kept_by(fs, bytes, p, 11, 1, 1, 10);
    let a = load(fs, bytes, saved, 2);
    let b = load(fs, bytes, a, 4);
    let c = load(fs, bytes, b, 10);
    let d = literal(fs, bytes, c, 1);
    let k = d.x;
    let lhs = load(fs, bytes, d, 10);
    let rhs = literal(fs, bytes, lhs, 1);
    assert(2u64 ^ 1u64 == 3u64 && 3u64 ^ 3u64 == 0u64) by (bit_vector);
    let first = combine(fs, bytes, rhs, 9, 2, 1, k);
    let last = load(fs, bytes, first, 11);
    let v = combine(fs, bytes, last, 9, 3, 3, k);
    let q = literal(fs, bytes, v, 8);
    goes_on(fs, bytes, p, 4, saved, 1, a);
    goes_on(fs, bytes, p, 5, a, 1, b);
    goes_on(fs, bytes, p, 6, b, 1, c);
    goes_on(fs, bytes, p, 7, c, 1, d);
    goes_on(fs, bytes, p, 8, d, 1, lhs);
    goes_on(fs, bytes, p, 9, lhs, 1, rhs);
    goes_on(fs, bytes, p, 10, rhs, 1, first);
    goes_on(fs, bytes, p, 11, first, 1, last);
    goes_on(fs, bytes, p, 12, last, 1, v);
    goes_on(fs, bytes, p, 13, v, 1, q);
    assert(q.x == piled(seq![p.l[2], p.l[4], 2, 1, 0, 8], e)) by {
        reveal_with_fuel(piled, 7);
    }
    goes_walks(fs, bytes, p, 14, q);
    walks_run(fs, bytes, p, 14, q);
    q
}

/// The board emits the first eight digits using the existing sums routine.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_digits(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (q: Plain)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 97,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, p.l[11] == 3,
        supplied(p.h, p.l[2], p.l[4], sum_slots(2, 1, 0, 8)),
    ensures ({
        let s = sources(p.h, p.l[4], sum_slots(2, 1, 0, 8));
        &&& p.run(fs, bytes, 171) == Turn::Go(q) && p.safe(fs, bytes, 171)
        &&& q.live() == p.live() + poured_cells(p.h, p.l[2], s)
        &&& q == (Plain { pc: 112, l: p.l.update(10, 2), x: one(0), paid: p.paid + 358,
            h: poured(p.h, p.l[2], s), used: p.used + poured_cells(p.h, p.l[2], s), ..p })
    }),
{
    reveal(clock_graph);
    reveal(clock_sum_code);
    let call = short_board_digits_entry(fs, bytes, reader, board, p);
    let goal = p.l[2];
    let sums = p.l[4];
    let e = Words::Empty;
    let slots = sum_slots(2, 1, 0, 8);
    let s = sources(p.h, sums, slots);
    assert(crate::procedure::valid_function(fs, ops, clock as int));
    assert(crate::procedure::valid_row(fs, ops, clock as int, 111));
    assert(reader < clock);
    let tables = Words::Put(sums, Box::new(Words::Put(goal, Box::new(e))));
    let terms = Words::Put(0, Box::new(Words::Put(1, Box::new(Words::Put(2, Box::new(tables))))));
    assert(call.x == Words::Put(8, Box::new(terms))) by {
        reveal_with_fuel(piled, 7);
    }
    super::leaf_bound::graph_sums_call(fs, bytes, clock, neg, word, trial, guard,
        inc, reader, board, call, e, goal, sums, 2, 1, 0, 8);
    let q = Plain { h: poured(p.h, goal, s), used: p.used + poured_cells(p.h, goal, s),
        ..gave(call, 0, e, call.paid + 335) };
    p.chain(fs, bytes, 14, call, 157);
    safe_chain(fs, bytes, p, 14, call, 157);
    q
}

/// Append the actual padding buffer and pass the original sound and pair handles.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_digits_padding(fs: Seq<Function>, bytes: Seq<u8>, reader: usize, board: usize,
    p: Plain) -> (q: Plain)
    requires clock_sum_code(fs, p.id, reader, board), p.pc == 112, p.l.len() == 15,
        p.x == one(0), 112 < p.h[p.l[4] as int].len(),
        held(p.h, p.l[4]), joins_buffer(p.h, p.l[2], p.h[p.l[4] as int][112]),
    ensures ({
        let args = Words::Put(p.l[5], Box::new(Words::Put(p.l[8],
            Box::new(Words::Put(p.l[3], Box::new(Words::Empty))))));
        let padding = p.h[p.h[p.l[4] as int][112] as int];
        &&& p.run(fs, bytes, 9) == Turn::Go(q) && p.safe(fs, bytes, 9)
        &&& q.live() == p.live() + padding.len()
        &&& q == moved(grown(p, p.l[2], padding), 9, args, p.l, 15)
    }),
{
    reveal(clock_sum_code);
    let e = Words::Empty;
    let start = drop_word(fs, bytes, p, 0, e);
    let goal = load(fs, bytes, start, 2);
    let sums = load(fs, bytes, goal, 4);
    let index = literal(fs, bytes, sums, 112);
    let padding = read_cell(fs, bytes, index, p.l[4], 112, one(p.l[2]));
    let copied = write_buffer(fs, bytes, padding, p.l[2], p.h[p.l[4] as int][112], e);
    let sound = load(fs, bytes, copied, 3);
    let mask = load(fs, bytes, sound, 8);
    let q = load(fs, bytes, mask, 5);
    walks_goes(fs, bytes, p, 1, start, 1, goal);
    walks_goes(fs, bytes, p, 2, goal, 1, sums);
    walks_goes(fs, bytes, p, 3, sums, 1, index);
    walks_on(fs, bytes, p, 4, index, 1, padding);
    walks_on(fs, bytes, p, 5, padding, 1, copied);
    walks_goes(fs, bytes, p, 6, copied, 1, sound);
    walks_goes(fs, bytes, p, 7, sound, 1, mask);
    walks_goes(fs, bytes, p, 8, mask, 1, q);
    walks_run(fs, bytes, p, 9, q);
    q
}

proof fn short_board_column_budget(sel: u64, count: nat)
    requires count <= 20,
    ensures sum(per_board_tick(sel), count) as int
        <= if count <= 16 { 48 * (count as int) } else { 16 * 48 + 63 * (count - 16) },
    decreases count,
{
    if count > 0 {
        short_board_column_budget(sel, (count - 1) as nat);
    }
}

/// Emit the checked twenty columns and the fixed tail, then return to the saved caller.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_finish(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (out: (Plain, nat, Plain, Plain))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 121,
        p.l.len() == 15, 0 <= p.depth, p.depth + p.id < 128, p.rest is Above,
        p.x == Words::Put(p.l[5], Box::new(Words::Put(p.l[8], Box::new(Words::Put(p.l[3],
            Box::new(Words::Empty)))))),
        supplied(p.h, p.l[3], p.l[5], board_slots(p.l[8])),
    ensures ({
        let (q, n, cat, push) = out;
        let s = sources(p.h, p.l[5], board_slots(p.l[8]));
        let src = p.h[p.l[5] as int][41];
        &&& p.run(fs, bytes, n) == Turn::Go(q) && p.safe(fs, bytes, n)
        &&& q == (Plain { h: poured(p.h, p.l[3], s), used: p.used + poured_cells(p.h, p.l[3], s),
            ..leaves(p, 0, p.paid + 22 + sum(per_board_tick(p.l[8]), 20) as int) })
        &&& q.paid - p.paid <= 1042
        &&& n > 4 && p.run(fs, bytes, (n - 4) as nat) == Turn::Go(cat)
        &&& p.run(fs, bytes, (n - 3) as nat) == Turn::Go(push)
        &&& cat.id == board && cat.pc == 49 && at(fs, cat, 0) == Kind::Op(17)
        &&& cat.pc + 1 < fs[board as int].code@.len()
        &&& cat.x == Words::Put(src, Box::new(one(p.l[3])))
        &&& cat.h == poured(p.h, p.l[3], s.take(20))
        &&& cat.used == p.used + poured_cells(p.h, p.l[3], s.take(20))
        &&& cat.live() == p.live() + poured_cells(p.h, p.l[3], s.take(20))
        &&& cat.turn(fs, bytes) == Turn::Go(push) && push.paid == cat.paid + 3
        &&& push.pc == 50 && at(fs, push, 0) == Kind::Local(Local::Push(0))
        &&& push.turn(fs, bytes) is Go && push.turn(fs, bytes)->Go_0.paid == push.paid + 1
        &&& push.paid + 1 == q.paid && push.h == q.h && push.used == q.used
        &&& push.live() == p.live() + poured_cells(p.h, p.l[3], s)
        &&& push.used == cat.used + cat.h[src as int].len()
    }),
{
    reveal(clock_graph);
    reveal(clock_sum_code);
    let (dst, sel, pairs) = (p.l[3], p.l[8], p.l[5]);
    let s = sources(p.h, pairs, board_slots(sel));
    let e = Words::Empty;
    let n = 14 + sum(board_steps(sel), 20);
    let paid = p.paid + 22 + sum(per_board_tick(sel), 20) as int;
    assert(crate::procedure::valid_function(fs, ops, clock as int));
    assert(crate::procedure::valid_row(fs, ops, clock as int, 121));
    assert(board < clock);
    assert(fs[board as int].code@.len() > 50) by {
        reveal(board_edges_code);
    }
    let (cat, push) = super::leaf_bound::graph_board_call(fs, bytes, clock, neg, word, trial, guard,
        inc, reader, board, p, e, dst, sel, pairs);
    let resumed = Plain { h: poured(p.h, dst, s), used: p.used + poured_cells(p.h, dst, s),
        ..gave(p, 0, e, paid) };
    let q = result(fs, bytes, resumed, 0);
    goes_walks(fs, bytes, resumed, 1, q);
    walks_run(fs, bytes, resumed, 1, q);
    p.chain(fs, bytes, n, resumed, 1);
    safe_chain(fs, bytes, p, n, resumed, 1);
    short_board_column_budget(sel, 20);
    (q, n + 1, cat, push)
}

/// Three divisions use the packed guard update selected by the actual divisor mask.
#[verifier::spinoff_prover]
proof fn short_board_three_guards(fs: Seq<Function>, bytes: Seq<u8>,
    trial: usize, guard: usize, neg: usize, p: Plain) -> (out: (Plain, nat))
    requires select_clock_code(fs, p.id, trial, guard, neg), p.pc == 60,
        p.x == Words::Empty, p.l.len() == 15, 0 <= p.depth, p.depth + p.id < 128,
        p.l[11] == 3, crate::native_k5::divisions(p.l[0], p.l[1]) == 3,
        p.l[12] == divisor_mask(p.l[0], p.l[1], 1),
    ensures ({
        let (q, n) = out;
        let extra = p.l[12] == 0;
        let sel = clock_guards(p.l[0], p.l[1], p.l[8]);
        &&& n == if extra { 21nat } else { 16nat }
        &&& p.run(fs, bytes, n) == Turn::Go(q) && p.safe(fs, bytes, n)
        &&& q == (Plain { pc: 93, l: p.l.update(8, sel), paid: p.paid + 23 + when(extra, 7), ..p })
    }),
{
    reveal(select_clock_code);
    reveal(guard_code);
    let e = Words::Empty;
    let cmp = binary_by(fs, bytes, p, 11, 3, 11);
    let ready = branch(fs, bytes, cmp, 80, 0, e);
    let marked = kept_by(fs, bytes, ready, 8, 917504, 8, 8);
    let mask = load(fs, bytes, marked, 12);
    let extra = p.l[12] == 0;
    neg_goes(fs, bytes, neg, mask, e, p.l[12]);
    let test = gave(mask, bit(extra), e, mask.paid + 7);
    let tail = mark(fs, bytes, test, 8, 65536, bit(extra), e);
    let q = close(fs, bytes, tail);
    let n = (16 + when(extra, 5)) as nat;
    goes_on(fs, bytes, p, 3, cmp, 1, ready);
    goes_on(fs, bytes, p, 4, ready, 4, marked);
    goes_on(fs, bytes, p, 8, marked, 1, mask);
    goes_on(fs, bytes, p, 9, mask, 5, test);
    goes_on(fs, bytes, p, 14, test, (1 + when(extra, 5)) as nat, tail);
    goes_on(fs, bytes, p, (n - 1) as nat, tail, 1, q);
    goes_walks(fs, bytes, p, n, q);
    walks_run(fs, bytes, p, n, q);
    clock_guard_mask(p.l[0], p.l[1], p.l[8]);
    let before = p.l[8] | 917504u64;
    assert(before | 0u64 == before) by (bit_vector);
    assert(q.l =~= p.l.update(8, clock_guards(p.l[0], p.l[1], p.l[8])));
    (q, n)
}

/// The guard and increment after the three-division trial reach the digits stage.
#[verifier::spinoff_prover]
proof fn short_board_three_controls(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (out: (Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 60,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        p.l[11] == 3, crate::native_k5::divisions(p.l[0], p.l[1]) == 3,
        p.l[12] == divisor_mask(p.l[0], p.l[1], 1),
    ensures ({
        let (q, n) = out;
        &&& p.run(fs, bytes, n) == Turn::Go(q) && p.safe(fs, bytes, n)
        &&& q == (Plain { pc: 97, l: p.l.update(8, q.l[8]), paid: q.paid, ..p })
        &&& q.paid - p.paid <= 87
    }),
{
    reveal(clock_graph);
    let (guard_end, g) = short_board_three_guards(fs, bytes, trial, guard, neg, p);
    let sel = guard_end.l[8];
    let loaded = load(fs, bytes, guard_end, 8);
    let rise = load(fs, bytes, loaded, 11);
    let e = Words::Empty;
    assert(crate::procedure::valid_function(fs, ops, clock as int));
    assert(crate::procedure::valid_row(fs, ops, clock as int, 95));
    assert(inc < clock);
    super::leaf_bound::graph_rise_call(fs, bytes, clock, neg, word, trial, guard, inc, reader, board, rise, e, sel, 3);
    let n = rise_steps(3);
    let value = increment_bits(sel, 3);
    let resumed = gave(rise, value, e, rise.paid + increment_ticks(3));
    let q = store(fs, bytes, resumed, 8, value, e);
    goes_on(fs, bytes, guard_end, 1, loaded, 1, rise);
    goes_walks(fs, bytes, guard_end, 2, rise);
    walks_run(fs, bytes, guard_end, 2, rise);
    goes_walks(fs, bytes, resumed, 1, q);
    walks_run(fs, bytes, resumed, 1, q);
    p.chain(fs, bytes, g, guard_end, 2);
    p.chain(fs, bytes, g + 2, rise, n);
    p.chain(fs, bytes, g + 2 + n, resumed, 1);
    safe_chain(fs, bytes, p, g, guard_end, 2);
    safe_chain(fs, bytes, p, g + 2, rise, n);
    safe_chain(fs, bytes, p, g + 2 + n, resumed, 1);
    assert(q.l =~= p.l.update(8, value));
    (q, g + 3 + n)
}

/// Run the three-division selector and emit its first eight digits.
#[verifier::spinoff_prover]
proof fn short_board_three_through_digits(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain) -> (out: (Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 60,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        p.l[11] == 3, crate::native_k5::divisions(p.l[0], p.l[1]) == 3,
        p.l[12] == divisor_mask(p.l[0], p.l[1], 1),
        supplied(p.h, p.l[2], p.l[4], sum_slots(2, 1, 0, 8)),
    ensures ({
        let (q, steps) = out;
        let s = sources(p.h, p.l[4], sum_slots(2, 1, 0, 8));
        &&& steps > 0 && p.run(fs, bytes, steps) == Turn::Go(q) && p.safe(fs, bytes, steps)
        &&& q.live() == p.live() + poured_cells(p.h, p.l[2], s)
        &&& q == (Plain { pc: 112, l: p.l.update(8, q.l[8]).update(10, 2), x: one(0),
            h: poured(p.h, p.l[2], s), used: p.used + poured_cells(p.h, p.l[2], s), paid: q.paid, ..p })
        &&& q.paid - p.paid <= 445
    }),
{
    let (head, n) = short_board_three_controls(fs, bytes, ops, clock, neg, word, trial,
        guard, inc, reader, board, p);
    let digits = short_board_digits(fs, bytes, ops, clock, neg, word, trial, guard, inc, reader, board, head);
    p.chain(fs, bytes, n, head, 171);
    safe_chain(fs, bytes, p, n, head, 171);
    (digits, n + 171)
}

#[verifier::opaque]
spec fn short_sum_sources(h: Seq<Seq<u64>>, t: u64) -> bool {
    forall |k: int| 48 <= k < 113 ==> {
        &&& k < h[t as int].len()
        &&& t < #[trigger] h[t as int][k] < h.len()
    }
}

/// Transfer the checked source tables to the actual heap projection.
/// Proof strings are read from the table's real handles, all beyond
/// the two output buffers.
proof fn short_board_table_inputs(p: Plain, h: ReplayHeap, tables: ColumnCall, tail: SumSuffix)
    requires p.l.len() == 15, tables.clock_tables(tail),
        tail.start().heaps.len() > 0, tail.exit().heaps.len() > 0, tables.next.active.slots.len() > 26,
        h.valid(), h.words().len() == p.h.len(),
        forall |i: int| 0 <= i < p.h.len() ==> (#[trigger] h.words()[i])@ == p.h[i],
        ({
            let t = tables.next.active.slots;
            let original = tail.exit().heaps.last();
            &&& p.l[2] == t[23].value && p.l[3] == t[24].value
            &&& p.l[4] == t[25].value && p.l[5] == t[26].value
            &&& p.l[2] > 5 && retains(&original, &h, p.l[4], original.words().len())
            &&& original.words().len() <= h.words().len()
        }),
    ensures ({
        let t = p.l[4];
        let u = p.l[5];
        let g = p.l[2];
        let sound = p.l[3];
        &&& 5 < g < sound < t < u < p.h.len()
        &&& short_sum_sources(p.h, t)
        &&& forall |k: u64| #[trigger] div_key(k, true) ==> {
            &&& k < p.h[u as int].len()
            &&& u < p.h[u as int][k as int] < p.h.len()
        }
    }),
{
    reveal(short_sum_sources);
    let original = tail.exit().heaps.last();
    let start = tail.start().heaps.last();
    let (g, sound, t, u) = (p.l[2], p.l[3], p.l[4], p.l[5]);
    let n = start.words().len() as int;
    assert(t < u < original.words().len() <= h.words().len());
    assert(retains(&original, &h, t, original.words().len()));
    assert(h.words()[t as int] == original.words()[t as int]);
    assert(h.words()[u as int] == original.words()[u as int]);
    assert(h.words()[t as int]@ == p.h[t as int]);
    assert(h.words()[u as int]@ == p.h[u as int]);
    assert(p.h[t as int] == original.words()[t as int]@);
    assert(p.h[u as int] == original.words()[u as int]@);
    assert forall |k: int| 48 <= k < 113 implies {
        &&& k < p.h[t as int].len()
        &&& t < #[trigger] p.h[t as int][k] < p.h.len()
    } by {
        assert(original.words()[t as int]@[k] == n+k-48);
    }
    assert forall |k: u64| #[trigger] div_key(k, true) implies {
        &&& k < p.h[u as int].len()
        &&& u < p.h[u as int][k as int] < p.h.len()
    } by {
        assert(k < original.words()[u as int]@.len());
    }
}

/// The three-division digits and pair tables share no output handles.
/// Once their actual table entries are known, all reads remain valid
/// through the digits and padding append.
#[verifier::spinoff_prover]
proof fn short_board_table_ready(p: Plain)
    requires p.l.len() == 15,
        5 < p.l[2] < p.l[3] < p.l[4] < p.l[5] < p.h.len(),
        short_sum_sources(p.h, p.l[4]),
        forall |k: u64| #[trigger] div_key(k, true) ==> {
            &&& k < p.h[p.l[5] as int].len()
            &&& p.l[5] < p.h[p.l[5] as int][k as int] < p.h.len()
        },
    ensures ({
        let (g, sound, t, pairs) = (p.l[2], p.l[3], p.l[4], p.l[5]);
        let ds = sum_slots(2, 1, 0, 8);
        let s = sources(p.h, t, ds);
        let h = poured(p.h, g, s);
        let pad = h[h[t as int][112] as int];
        let next = h.update(g as int, h[g as int] + pad);
        &&& supplied(p.h, g, t, ds)
        &&& held(h, t) && 112 < h[t as int].len()
        &&& joins_buffer(h, g, h[t as int][112])
        &&& forall |sel: u64| #[trigger] supplied(next, sound, pairs, board_slots(sel))
    }),
{
    reveal(short_sum_sources);
    let (g, sound, t, pairs) = (p.l[2], p.l[3], p.l[4], p.l[5]);
    let ds = sum_slots(2, 1, 0, 8);
    assert forall |i: int| 0 <= i < ds.len() implies 48 <= #[trigger] ds[i] < 112 by {
        reveal(super::leaf_loops::sum_slots);
        reveal(super::leaf_loops::sum_slot);
        let col = (2*i) as u64;
        let (a, b, c) = (super::leaf_scalars::right(2, col),
            super::leaf_scalars::right(1, col), super::leaf_scalars::right(0, col));
        let packed = ((a & 3) << 4) | ((b & 3) << 2) | (c & 3);
        assert(packed < 64) by (bit_vector)
            requires packed == ((a & 3) << 4) | ((b & 3) << 2) | (c & 3);
        assert(ds[i] == (packed + 48) as u64);
    }
    assert forall |i: int| 0 <= i < ds.len() implies {
        &&& held(p.h, t) && #[trigger] ds[i] < p.h[t as int].len()
        &&& joins_buffer(p.h, g, p.h[t as int][ds[i] as int])
    } by {
        assert(48 <= ds[i] < 113);
        assert(t < p.h[t as int][ds[i] as int] < p.h.len());
    }
    let s = sources(p.h, t, ds);
    assert forall |i: int| 0 <= i < s.len() implies held(p.h, #[trigger] s[i]) && s[i] != g by {
        assert(s[i] == p.h[t as int][ds[i] as int]);
    }
    poured_apart(p.h, g, s);
    let h = poured(p.h, g, s);
    assert(h[t as int] == p.h[t as int]);
    let pad = h[h[t as int][112] as int];
    let next = h.update(g as int, h[g as int] + pad);
    assert(next[pairs as int] == p.h[pairs as int]);
    assert forall |sel: u64| #[trigger] supplied(next, sound, pairs, board_slots(sel)) by {
        let slots = board_slots(sel);
        assert forall |i: int| 0 <= i < slots.len() implies {
            &&& held(next, pairs) && #[trigger] slots[i] < next[pairs as int].len()
            &&& joins_buffer(next, sound, next[pairs as int][slots[i] as int])
        } by {
            assert(slots[i] == board_slot(sel, i));
            assert(div_key(slots[i], true));
            assert(pairs < p.h[pairs as int][slots[i] as int] < p.h.len());
        }
    }
}

/// Read the same table entries in a projected heap and in the producer.
proof fn short_board_retained_text(h: Seq<Seq<u64>>, z: ReplayHeap, t: u64,
    keys: Seq<u64>, n: nat)
    requires 0 < t < z.words().len() <= h.len(), n <= keys.len(),
        forall |j: int| t <= j < z.words().len() ==> #[trigger] h[j] == z.words()[j]@,
        forall |i: int| 0 <= i < keys.len() ==> {
            let k = #[trigger] keys[i];
            &&& k < z.words()[t as int]@.len()
            &&& t < z.words()[t as int]@[k as int] < z.words().len()
        },
    ensures joined_text(h, sources(h, t, keys).take(n as int)) == cat_words(&z, t, keys, n),
    decreases n,
{
    let s = sources(h, t, keys);
    if n > 0 {
        short_board_retained_text(h, z, t, keys, (n - 1) as nat);
        assert(s.take(n as int).drop_last() =~= s.take(n - 1));
        let k = keys[n - 1];
        let src = z.words()[t as int]@[k as int];
        assert(h[t as int] == z.words()[t as int]@);
        assert(s.take(n as int).last() == src);
        assert(h[src as int] == z.words()[src as int]@);
    }
}

/// The fixed three-division digit suffix appends 144 cells before
/// reading the producer's 1008-cell padding at table position 112.
#[verifier::spinoff_prover]
proof fn short_board_digit_text(h: Seq<Seq<u64>>, start: ReplayHeap, z: ReplayHeap, g: u64, t: u64)
    requires 0 < g < t < start.words().len(), z.words().len() <= h.len(), built_pairs(start, z, t),
        forall |j: int| t <= j < z.words().len() ==> #[trigger] h[j] == z.words()[j]@,
    ensures ({
        let s = sources(h, t, sum_slots(2, 1, 0, 8));
        let digits = poured(h, g, s);
        let pad = digits[digits[t as int][112] as int];
        &&& digits == h.update(g as int, h[g as int] + sum_text(2, 1, 0, 8))
        &&& poured_cells(h, g, s) == 144
        &&& pad == sum_text(0, 0, 0, 56) && pad.len() == 1008
    }),
{
    let keys = sum_keys(2, 1, 0, 4);
    let slots = sum_slots(2, 1, 0, 8);
    assert forall |i: int| 0 <= i < 4 implies #[trigger] slots[i] == keys[i] by {
        let col = (2*i) as u64;
        assert(col < 64);
    }
    assert(slots =~= keys);
    pair_text(z, t, 2, 1, 0, 4, 4);
    let s = sources(h, t, keys);
    let base = start.words().len() as int;
    let entries = z.words()[t as int]@;
    assert(h[t as int] == entries);
    assert forall |i: int| 0 <= i < keys.len() implies {
        let k = #[trigger] keys[i];
        &&& k < entries.len() && t < entries[k as int] < z.words().len()
    } by {
        assert(48 <= keys[i] < 112);
        assert(entries[keys[i] as int] == base + keys[i] - 48);
    }
    assert forall |i: int| 0 <= i < s.len() implies held(h, #[trigger] s[i]) && s[i] != g by {
        assert(s[i] == entries[keys[i] as int]);
    }
    assert(s.take(4) =~= s);
    short_board_retained_text(h, z, t, keys, 4);
    poured_apart(h, g, s);
    sum_size(2, 1, 0, 8);
    sum_size(0, 0, 0, 56);
    assert(entries[112] == base + 64);
    assert(t < base + 64 < z.words().len());
    assert(h[base + 64] == z.words()[base + 64]@);
}

/// Bound the text appended by the board from the same producer as the digits.
#[verifier::spinoff_prover]
proof fn short_board_sound_text(h: Seq<Seq<u64>>, tables: ColumnCall, tail: SumSuffix,
    sound: u64, sel: u64)
    requires tables.next.active.slots.len() > 26, tail.start().heaps.len() > 0,
        tail.exit().heaps.len() > 0, tables.clock_tables(tail),
        ({
            let u = tables.next.active.slots[26].value;
            let z = tail.exit().heaps.last();
            &&& 0 < sound < u < z.words().len() <= h.len()
            &&& board_suffix(&tail.start().heaps.last(), u)
            &&& forall |j: int| u <= j < z.words().len() ==> #[trigger] h[j] == z.words()[j]@
        }),
    ensures ({
        let u = tables.next.active.slots[26].value;
        let s = sources(h, u, board_slots(sel));
        let text = board_text(board_flags(sel), 21);
        &&& poured(h, sound, s) == h.update(sound as int, h[sound as int] + text)
        &&& poured_cells(h, sound, s) <= 624
    }),
{
    let u = tables.next.active.slots[26].value;
    let z = tail.exit().heaps.last();
    let keys = board_flags(sel);
    let slots = board_slots(sel);
    assert forall |i: int| 0 <= i < 21 implies #[trigger] slots[i] == keys[i] by {
        assert(slots[i] == board_slot(sel, i));
        if i < 20 {
            assert(keys[i] == board_index(sel, i as u64));
            assert(super::leaf_scalars::right(sel, i as u64) == sel >> (i as u64));
        } else {
            assert(i == 20 && slots[i] == 41 && keys[i] == 41);
        }
    }
    assert(slots =~= keys);
    tables.proof_entries(tail);
    proof_text(z, u, sel, 21);
    clock_keys(sel);
    let entries = z.words()[u as int]@;
    assert(h[u as int] == entries);
    assert forall |i: int| 0 <= i < keys.len() implies {
        let k = #[trigger] keys[i];
        &&& k < entries.len() && u < entries[k as int] < z.words().len()
    } by {
        assert(div_key(keys[i], true));
        assert(board_entry(z, u, keys[i]));
    }
    let s = sources(h, u, keys);
    assert forall |i: int| 0 <= i < s.len() implies held(h, #[trigger] s[i]) && s[i] != sound by {
        assert(s[i] == entries[keys[i] as int]);
    }
    assert(s.take(21) =~= s);
    short_board_retained_text(h, z, u, keys, 21);
    poured_apart(h, sound, s);
}

/// The last selected proof item is the retained key 41. Reading the
/// first twenty items can change the output buffer only.
#[verifier::spinoff_prover]
proof fn short_board_proof_tail(h: Seq<Seq<u64>>, tables: ColumnCall, tail: SumSuffix,
    sound: u64, sel: u64)
    requires tables.next.active.slots.len() > 26, tail.start().heaps.len() > 0,
        tail.exit().heaps.len() > 0, tables.clock_tables(tail),
        ({
            let u = tables.next.active.slots[26].value;
            let z = tail.exit().heaps.last();
            &&& 5 < sound < u < z.words().len() <= h.len()
            &&& board_suffix(&tail.start().heaps.last(), u)
            &&& forall |j: int| u <= j < z.words().len() ==> #[trigger] h[j] == z.words()[j]@
        }),
    ensures ({
        let u = tables.next.active.slots[26].value;
        let rows = sources(h, u, board_slots(sel));
        let before = poured(h, sound, rows.take(20));
        let src = h[u as int][41];
        &&& before.len() == h.len() && before[4] == h[4] && before[5] == h[5]
        &&& before[u as int][41] == src && sound < src < h.len()
        &&& before[src as int].len() == 132
    }),
{
    let u = tables.next.active.slots[26].value;
    let z = tail.exit().heaps.last();
    let keys = board_slots(sel);
    let rows = sources(h, u, keys);
    let prefix = rows.take(20);
    tables.proof_entries(tail);
    assert(div_key(41, true)) by (compute_only);
    assert(h[u as int] == z.words()[u as int]@ && board_entry(z, u, 41));
    let src = h[u as int][41];
    assert(h[src as int] == z.words()[src as int]@);
    assert(h[src as int] == board_fragment(41) && board_fragment(41).len() == 132);
    assert forall |i: int| 0 <= i < prefix.len() implies held(h, #[trigger] prefix[i])
        && prefix[i] != sound by {
        assert(keys[i] == board_slot(sel, i) && div_key(keys[i], true));
        assert(board_entry(z, u, keys[i]));
        assert(prefix[i] == rows[i] && rows[i] == h[u as int][keys[i] as int]);
        assert(u < rows[i] < h.len());
    }
    poured_apart(h, sound, prefix);
}

/// Transport a retained region to the plain projection used by the clock.
proof fn short_board_project_retained(z: ReplayHeap, h: ReplayHeap, p: Plain, t: u64)
    requires h.words().len() == p.h.len(), retains(&z, &h, t, z.words().len()),
        forall |i: int| 0 <= i < p.h.len() ==> (#[trigger] h.words()[i])@ == p.h[i],
    ensures z.words().len() <= p.h.len(),
        forall |j: int| t <= j < z.words().len() ==> #[trigger] p.h[j] == z.words()[j]@,
{
    assert forall |j: int| t <= j < z.words().len() implies #[trigger] p.h[j] == z.words()[j]@ by {
        assert(h.words()[j] == z.words()[j]);
        assert(h.words()[j]@ == p.h[j]);
    }
}

/// Run the selector, digits and padding up to the final board call.
#[verifier::spinoff_prover]
proof fn short_board_table_prefix(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain,
    h: ReplayHeap, tables: ColumnCall, suffix: SumSuffix) -> (out: (Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 47,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, p.rest is Above,
        p.l[11] == 3, crate::native_k5::divisions(p.l[0], p.l[1]) == 3,
        p.l[12] == divisor_mask(p.l[0], p.l[1], 1),
        tables.clock_tables(suffix), suffix.start().heaps.len() > 0, suffix.exit().heaps.len() > 0,
        tables.next.active.slots.len() > 26, h.valid(), h.words().len() == p.h.len(),
        forall |i: int| 0 <= i < p.h.len() ==> (#[trigger] h.words()[i])@ == p.h[i],
        ({
            let t = tables.next.active.slots;
            let original = suffix.exit().heaps.last();
            &&& p.l[2] == t[23].value && p.l[3] == t[24].value
            &&& p.l[4] == t[25].value && p.l[5] == t[26].value && p.l[2] > 5
            &&& retains(&original, &h, p.l[4], original.words().len())
        }),
    ensures ({
        let (q, steps) = out;
        let g = p.l[2] as int;
        let text = (p.h[g] + sum_text(2, 1, 0, 8)) + sum_text(0, 0, 0, 56);
        let args = Words::Put(p.l[5], Box::new(Words::Put(q.l[8],
            Box::new(Words::Put(p.l[3], Box::new(Words::Empty))))));
        &&& p.run(fs, bytes, steps) == Turn::Go(q) && p.safe(fs, bytes, steps)
        &&& q == (Plain { pc: 121, x: args, l: p.l.update(8, q.l[8]).update(10, 2),
            h: p.h.update(g, text), used: p.used + 1152, paid: q.paid, ..p })
        &&& q.live() == p.live() + 1152 && q.paid - p.paid <= 17118
        &&& supplied(q.h, p.l[3], p.l[5], board_slots(q.l[8]))
    }),
{
    short_board_table_inputs(p, h, tables, suffix);
    let (g, sound, t, pairs) = (p.l[2], p.l[3], p.l[4], p.l[5]);
    short_board_table_ready(p);
    let (entered, entry_steps) = short_board_trial(fs, bytes, ops, clock, neg, word,
        trial, guard, inc, reader, board, p);
    let (digits, digits_steps) = short_board_three_through_digits(fs, bytes, ops, clock, neg, word,
        trial, guard, inc, reader, board, entered);
    let n = entry_steps + digits_steps;
    p.chain(fs, bytes, entry_steps, entered, digits_steps);
    assert(clock_sum_code(fs, clock, reader, board)) by { reveal(clock_graph); }
    let call = short_board_digits_padding(fs, bytes, reader, board, digits);
    let sums = sources(p.h, t, sum_slots(2, 1, 0, 8));
    let sums_heap = poured(p.h, g, sums);
    let pad = sums_heap[sums_heap[t as int][112] as int];
    let next = sums_heap.update(g as int, sums_heap[g as int] + pad);
    assert(digits.h == sums_heap && digits.l[2] == g && digits.l[4] == t);
    assert(call.h == next && call.l[3] == sound && call.l[5] == pairs);
    assert(supplied(next, sound, pairs, board_slots(call.l[8])));
    p.chain(fs, bytes, n, digits, 9);
    safe_chain(fs, bytes, entered, digits_steps, digits, 9);
    safe_chain(fs, bytes, p, entry_steps, entered, digits_steps + 9);
    let original = suffix.exit().heaps.last();
    short_board_project_retained(original, h, p, t);
    short_board_digit_text(p.h, suffix.start().heaps.last(), original, g, t);
    assert(p.run(fs, bytes, n + 9) == Turn::Go(call) && p.safe(fs, bytes, n + 9));
    assert(call.live() == p.live() + 1152 && call.paid - p.paid <= 17118);
    assert(call.used == p.used + 1152);
    assert(call.l == p.l.update(8, call.l[8]).update(10, 2));
    assert(call.x == Words::Put(p.l[5], Box::new(Words::Put(call.l[8], Box::new(one(p.l[3]))))));
    assert(call.pc == 121 && call.id == p.id && call.rest == p.rest && call.depth == p.depth);
    assert(call.h =~= p.h.update(g as int,
        (p.h[g as int] + sum_text(2, 1, 0, 8)) + sum_text(0, 0, 0, 56)));
    (call, n + 9)
}

/// Carry the original column-table producer through to the board return.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_table_returns(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain,
    h: ReplayHeap, tables: ColumnCall, suffix: SumSuffix) -> (out: (Plain, nat, Plain, Plain))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 47,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, p.rest is Above,
        p.l[11] == 3, crate::native_k5::divisions(p.l[0], p.l[1]) == 3,
        p.l[12] == divisor_mask(p.l[0], p.l[1], 1),
        tables.clock_tables(suffix), suffix.start().heaps.len() > 0, suffix.exit().heaps.len() > 0,
        tables.next.active.slots.len() > 26, h.valid(), h.words().len() == p.h.len(),
        forall |i: int| 0 <= i < p.h.len() ==> (#[trigger] h.words()[i])@ == p.h[i],
        ({
            let t = tables.next.active.slots;
            let original = suffix.exit().heaps.last();
            &&& p.l[2] == t[23].value && p.l[3] == t[24].value
            &&& p.l[4] == t[25].value && p.l[5] == t[26].value && p.l[2] > 5
            &&& retains(&original, &h, p.l[4], original.words().len())
        }),
    ensures ({
        let (q, steps, cat, push) = out;
        &&& steps > 4 && p.run(fs, bytes, steps) == Turn::Go(q)
        &&& q == (Plain { h: q.h, used: q.used, ..leaves(p, 0, q.paid) })
        &&& q.paid - p.paid <= 18160
        &&& p.safe(fs, bytes, steps)
        &&& p.run(fs, bytes, (steps - 4) as nat) == Turn::Go(cat)
        &&& p.run(fs, bytes, (steps - 3) as nat) == Turn::Go(push)
        &&& cat.id == board && cat.pc == 49 && at(fs, cat, 0) == Kind::Op(17)
        &&& cat.pc + 1 < fs[board as int].code@.len()
        &&& cat.x == Words::Put(cat.h[p.l[5] as int][41], Box::new(one(p.l[3])))
        &&& cat.live() == p.live() + (cat.used - p.used)
        &&& cat.turn(fs, bytes) == Turn::Go(push) && push.paid == cat.paid + 3
        &&& push.pc == 50 && at(fs, push, 0) == Kind::Local(Local::Push(0))
        &&& push.turn(fs, bytes) is Go && push.turn(fs, bytes)->Go_0.paid == push.paid + 1
        &&& push.paid + 1 == q.paid && push.h == q.h && push.used == q.used
        &&& push.live() == p.live() + (push.used - p.used)
        &&& (board_suffix(&suffix.start().heaps.last(), p.l[5]) ==> {
            let g = p.l[2] as int;
            let s = p.l[3] as int;
            let src = cat.h[p.l[5] as int][41];
            &&& q.used - p.used <= 1776 && q.h.len() == p.h.len()
            &&& cat.h.len() == p.h.len() && cat.h[4] == p.h[4] && cat.h[5] == p.h[5]
            &&& 5 < s < src < cat.h.len() && cat.h[src as int].len() == 132
            &&& q.used == cat.used + 132 && p.used <= cat.used
            &&& q.h[g] == (p.h[g] + sum_text(2, 1, 0, 8)) + sum_text(0, 0, 0, 56)
            &&& forall |i: int| 0 <= i < p.h.len() && i != g && i != s ==> #[trigger] q.h[i] == p.h[i]
        })
    }),
{
    let (g, sound, t, pairs) = (p.l[2], p.l[3], p.l[4], p.l[5]);
    let (call, n) = short_board_table_prefix(fs, bytes, ops, clock, neg, word, trial, guard, inc,
        reader, board, p, h, tables, suffix);
    let (q, tail, cat, push) = short_board_finish(fs, bytes, ops, clock, neg, word, trial, guard, inc,
        reader, board, call);
    p.chain(fs, bytes, n, call, tail);
    p.chain(fs, bytes, n, call, (tail - 4) as nat);
    p.chain(fs, bytes, n, call, (tail - 3) as nat);
    safe_chain(fs, bytes, p, n, call, tail);
    assert(cat.x == Words::Put(cat.h[pairs as int][41], Box::new(one(sound)))) by {
        let slots = board_slots(call.l[8]);
        let prefix = sources(call.h, pairs, slots).take(20);
        super::leaf_loops::poured_keeps(call.h, sound, prefix);
        assert(cat.h[pairs as int] == call.h[pairs as int]);
    }
    if board_suffix(&suffix.start().heaps.last(), pairs) {
        let original = suffix.exit().heaps.last();
        short_board_project_retained(original, h, p, t);
        assert(call.h.len() == p.h.len() && call.used == p.used + 1152);
        assert forall |i: int| pairs <= i < original.words().len() implies
            #[trigger] call.h[i] == original.words()[i]@ by {
            assert(i != g && call.h[i] == p.h[i]);
        }
        short_board_sound_text(call.h, tables, suffix, sound, call.l[8]);
        short_board_proof_tail(call.h, tables, suffix, sound, call.l[8]);
        let rows = sources(call.h, pairs, board_slots(call.l[8]));
        assert(cat.h[4] == p.h[4] && cat.h[5] == p.h[5] && cat.h.len() == p.h.len());
        assert(q.h == poured(call.h, sound, rows));
        assert(q.used == call.used + poured_cells(call.h, sound, rows));
        assert(q.h[g as int] == call.h[g as int]);
        assert forall |i: int| 0 <= i < p.h.len() && i != g && i != sound implies
            #[trigger] q.h[i] == p.h[i] by {
            assert(q.h[i] == call.h[i] && call.h[i] == p.h[i]);
        }
    }
    (q, n + tail, cat, push)
}

/// Carry the same bounded return on the live runtime heap. The caller
/// supplies the original table receipt and the remaining fuel and space.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_table_on_mode(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, p: Plain,
    m: super::replay_link::ModeMachine, total: int, tables: ColumnCall, suffix: SumSuffix)
    -> (out: (Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), p.id == clock, p.pc == 47,
        p.l.len() == 15, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, p.rest is Above,
        p.l[11] == 3, crate::native_k5::divisions(p.l[0], p.l[1]) == 3,
        p.l[12] == divisor_mask(p.l[0], p.l[1], 1),
        super::replay_link::mode_poised(fs, total, m, p), p.paid + 18160 <= total,
        p.live() + 1776 <= crate::mode_transfer::quota(), p.h.len() <= 2_000_001,
        tables.clock_tables(suffix), suffix.start().heaps.len() > 0, suffix.exit().heaps.len() > 0,
        tables.next.active.slots.len() > 26,
        board_suffix(&suffix.start().heaps.last(), p.l[5]),
        ({
            let t = tables.next.active.slots;
            let original = suffix.exit().heaps.last();
            let live = crate::mode_transfer::rebased(&m.heap);
            &&& p.l[2] == t[23].value && p.l[3] == t[24].value
            &&& p.l[4] == t[25].value && p.l[5] == t[26].value && p.l[2] > 5
            &&& retains(&original, &live, p.l[4], original.words().len())
        }),
    ensures ({
        let (q, n) = out;
        &&& n > 0 && p.run(fs, bytes, n) == Turn::Go(q)
        &&& q == (Plain { h: q.h, used: q.used, ..leaves(p, 0, q.paid) })
        &&& q.paid - p.paid <= 18160 && q.used - p.used <= 1776
        &&& q.h.len() == p.h.len()
        &&& p.safe(fs, bytes, n)
        &&& super::replay_link::mode_surely(fs, bytes, total, m, p, n)
    }),
{
    super::replay_link::poised_live(fs, total, m, p);
    let h = crate::mode_transfer::rebased(&m.heap);
    assert forall |i: int| 0 <= i < p.h.len() implies (#[trigger] h.words()[i])@ == p.h[i] by {
        assert(h.words()[i] == m.heap.words()[i]);
        assert(m.heap.words()[i]@ == p.h[i]);
    }
    let (q, n, _, _) = short_board_table_returns(fs, bytes, ops, clock, neg, word, trial, guard, inc,
        reader, board, p, h, tables, suffix);
    super::replay_link::segment_fits(fs, bytes, p, n);
    super::replay_link::mode_carry(fs, bytes, total, m, p, n);
    (q, n)
}

/// Compare the observed board tail with the exact paid planned prefix.
/// The final cat pays before it writes; the following push pays separately.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_observed_tail(fs: Seq<Function>, bytes: Seq<u8>, total: int,
    p: Plain, n: nat, q: Plain, cat: Plain, push: Plain, dst: u64, src: u64,
    v: Seq<ModeMachine>, answers: Seq<ModeAnswer>, k: nat)
    requires n > 4, k == n || k == n - 3 || k == n - 4,
        p.run(fs, bytes, n) == Turn::Go(q), p.safe(fs, bytes, n),
        p.run(fs, bytes, (n - 3) as nat) == Turn::Go(push),
        p.run(fs, bytes, (n - 4) as nat) == Turn::Go(cat),
        p.live() + ((if k == n - 4 { cat.used } else { q.used }) - p.used)
            <= crate::mode_transfer::quota(),
        q.h.len() == p.h.len() <= 2_000_001 && cat.h.len() == p.h.len() && push.h == q.h,
        cat.h[4] == p.h[4] && cat.h[5] == p.h[5] && q.h[4] == p.h[4] && q.h[5] == p.h[5],
        cat.live() == p.live() + (cat.used - p.used),
        q.live() == p.live() + (q.used - p.used), push.live() == q.live(), push.used == q.used,
        q.paid == push.paid + 1 && push.paid == cat.paid + 3 && cat.turn(fs, bytes) == Turn::Go(push),
        push.pc == 50 && at(fs, push, 0) == Kind::Local(Push(0)) && push.turn(fs, bytes) is Go,
        push.turn(fs, bytes)->Go_0.paid == q.paid,
        cat.pc == 49 && at(fs, cat, 0) == Kind::Op(17) && cat.pc + 1 < fs[cat.id as int].code@.len(),
        cat.x == Words::Put(src, Box::new(one(dst))), 5 < dst < src < cat.h.len(),
        cat.h[src as int].len() == 132 && q.used == cat.used + 132,
        v.len() == answers.len() + 1, k <= answers.len(), mode_poised(fs, total, v[0], p),
        forall |i: int| 0 <= i < answers.len() ==> #[trigger] mode_host(fs, bytes, v[i], v[i + 1], answers[i]),
        ({
            let free = v[0].heap.free() as int;
            let charge = 8 * (q.used - p.used);
            &&& (k == n ==> total == q.paid && free == charge && answers.len() == n)
            &&& (k == n - 3 ==> total + 1 == q.paid && free >= charge && answers.len() == k + 1)
            &&& (k == n - 4 ==> q.paid <= total + 1 && (free + 1 == charge || free + 8 == charge)
                && answers.len() == k + 1)
        }),
    ensures forall |i: int| 0 <= i < k ==> #[trigger] answers[i] == (ModeAnswer { told: Answer::Moved, fault: None }),
        ({
            let end = v[k as int];
            if k == n {
                &&& mode_poised(fs, total, end, q)
                &&& end.vm.fuel == 0 && end.heap.free() == 0
            } else if k == n - 3 {
                &&& end.vm.frame.pc == 50 && end.vm.fuel == 0
                &&& answers[k as int] == (ModeAnswer { told: Answer::Stopped, fault: None })
            } else {
                let failed = v[k as int + 1];
                &&& end.vm.frame.pc == 49
                &&& answers[k as int] == (ModeAnswer {
                    told: Answer::Stopped, fault: Some(crate::mode_heap::MEMORY) })
                &&& failed.vm.frame == end.vm.frame && failed.vm.fuel + 3 == end.vm.fuel
                &&& failed.heap.words()[dst as int]@
                    == cat.h[dst as int] + cat.h[src as int].take(131)
            }
        }),
{
    let funded = if k == n { q } else if k == n - 3 { push } else { cat };
    let observed = v.take(k as int + 1);
    let moved = answers.take(k as int);
    assert forall |i: int| 0 <= i < k implies
        #[trigger] mode_host(fs, bytes, observed[i], observed[i + 1], moved[i]) by {
        assert(observed[i] == v[i] && observed[i + 1] == v[i + 1] && moved[i] == answers[i]);
    }
    mode_exact_paid_prefix(fs, bytes, total, p, n, k, funded, observed, moved);
    assert forall |i: int| 0 <= i < k implies
        #[trigger] answers[i] == (ModeAnswer { told: Answer::Moved, fault: None }) by {
        assert(moved[i] == answers[i]);
    }
    let start = v[0];
    let end = v[k as int];
    assert(observed[0] == start && observed[k as int] == end);
    super::replay_link::poised_live(fs, total, start, p);
    super::replay_link::poised_live(fs, total, end, funded);
    let rebased = crate::mode_transfer::rebased(&end.heap);
    assert(super::replay_link::agrees(fs, total, end.on(rebased), funded.counted(end.heap.active() as int)));
    assert(end.vm.frame.pc == funded.pc && end.vm.fuel + funded.paid == total);
    assert(start.heap.words()[4]@ == end.heap.words()[4]@ && start.heap.words()[5]@ == end.heap.words()[5]@);
    mode_free_delta(&start.heap, &end.heap);
    if k == n {
        assert(end.heap.free() == 0 && end.vm.fuel == 0);
    } else {
        let i = k as int;
        let next = v[i + 1];
        let answer = answers[i];
        assert(mode_host(fs, bytes, end, next, answer));
        if k == n - 3 {
            assert(end.vm.frame.pc == 50 && end.vm.fuel == 0);
            mode_unfunded_scalar(fs, bytes, total, end, next, push, push.turn(fs, bytes)->Go_0, answer);
        } else {
            assert(cat.pc == 49);
            assert(end.vm.frame.pc == 49);
            assert(end.heap.free() < 8 * cat.h[src as int].len());
            mode_cat_capacity_edge(fs, bytes, total, end, next, cat, push, answer, dst, src, Words::Empty);
            assert(cat.h[src as int].drop_last() =~= cat.h[src as int].take(131));
        }
    }
}

/// The ordinary three-division caller pays the eight arguments and the
/// actual Euclidean prefix before budgeting the board at PC47.
#[verifier::spinoff_prover]
pub(super) proof fn short_board_after_euclid(fs: Seq<Function>, bytes: Seq<u8>,
    ops: Seq<(&str, usize, usize)>, clock: usize, neg: usize, word: usize, trial: usize,
    guard: usize, inc: usize, reader: usize, board: usize, caller: RowPoint, prefix: EuclidPrefix,
    p: Plain, m: super::replay_link::ModeMachine, total: int, tables: ColumnCall, suffix: SumSuffix)
    -> (out: (Plain, nat))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
        crate::procedure::valid_program(fs, ops), prefix.steps(fs, clock, neg, word),
        prefix.start.at.len() > 12, caller.heaps.len() > 0,
        caller.call(fs, prefix.start.at[0]), caller.active.vm.fuel >= 18363,
        super::replay_link::mode_poised(fs, total, m, p),
        m.id == prefix.next.active.id && m.vm == prefix.next.active.vm
            && m.slots == prefix.next.active.slots,
        m.callers.len() > 0 && m.callers.last() == (super::replay_link::Waiting {
            id: caller.active.id, vm: caller.active.vm, slots: caller.active.slots,
        }),
        prefix.next.heaps.len() > 0 && m.heap.words() == prefix.next.heaps.last().words(),
        m.vm.frame.depth + clock < 128,
        tables.clock_tables(suffix), suffix.start().heaps.len() > 0, suffix.exit().heaps.len() > 0,
        tables.next.active.slots.len() > 26,
        ({
            let a = prefix.start.at[0];
            let l = a.active.slots;
            let t = tables.next.active.slots;
            let h = caller.heaps.last();
            let z = suffix.exit().heaps.last();
            &&& a.active.id == clock && h.valid() && l[1].value > 0 && l[6].value == 3
            &&& 0 < l[7].value < l[2].value && l[2].value > 5
            &&& l[2].value == t[23].value && l[3].value == t[24].value
            &&& l[4].value == t[25].value && l[5].value == t[26].value
            &&& retains(&z, &h, t[25].value, z.words().len())
            &&& board_suffix(&suffix.start().heaps.last(), t[26].value)
            &&& h.active() + crate::business_bounds::clock_bytes(l[0].value, l[1].value) + 1776
                <= crate::mode_transfer::quota()
        }),
    ensures ({
        let (q, n) = out;
        &&& m.vm.fuel + 203 == caller.active.vm.fuel
        &&& p.pc == 47 && p.l[11] == 3 && n > 0 && p.run(fs, bytes, n) == Turn::Go(q)
        &&& q == (Plain { h: q.h, used: q.used, ..leaves(p, 0, q.paid) })
        &&& q.paid - (total - caller.active.vm.fuel) <= 18363
        &&& q.used - p.used <= 1776 && q.h.len() == p.h.len()
        &&& p.safe(fs, bytes, n)
        &&& super::replay_link::mode_surely(fs, bytes, total, m, p, n)
    }),
{
    reveal(clock_graph);
    let a = prefix.start.at[0];
    let e = prefix.next;
    let orig = caller.heaps.last();
    let initial = suffix.exit().heaps.last();
    let after = e.heaps.last();
    let h = crate::mode_transfer::rebased(&m.heap);
    let l = a.active.slots;
    let table = tables.next.active.slots[25].value;
    assert(0 < l[7].value < l[2].value < table < initial.words().len() <= orig.words().len());
    prefix.counted(fs, clock, neg, word, caller);
    assert(a.active.vm.fuel + 8 == caller.active.vm.fuel);
    assert(e.active.vm.stack.len() == e.active.vm.frame.base);
    super::replay_link::poised_live(fs, total, m, p);
    assert(h.words() == after.words());
    assert(h.active() == after.active());
    assert(super::replay_link::agrees(fs, total, m.on(h), p.counted(m.heap.active() as int)));
    assert(p.pc == 47 && p.x == Words::Empty && p.rest is Above);
    assert(super::replay_link::valued(m.slots, p.l));
    assert(p.l.len() == 15 && m.slots.len() == 15);
    assert forall |j: int| 0 <= j < 8 implies #[trigger] p.l[j] == l[j].value by {
        assert(e.active.slots[j] == l[j]);
        assert(m.slots[j] == e.active.slots[j]);
        assert(p.l[j] == m.slots[j].value);
    }
    assert(p.l[0] == l[0].value && p.l[1] == l[1].value && p.l[11] == 3);
    assert(h.valid() && h.words().len() == p.h.len());
    crate::buffer_rules::replay_limits();
    assert(p.h.len() <= 2_000_001);
    assert(retains(&initial, &h, table, initial.words().len())) by {
        assert forall |j: int| table <= j < initial.words().len() implies
            #[trigger] h.words()[j] == initial.words()[j] by {
            assert(j != l[7].value);
            assert(h.words()[j] == after.words()[j] && after.words()[j] == orig.words()[j]);
        }
    }
    short_board_table_on_mode(fs, bytes, ops, clock, neg, word, trial, guard, inc,
        reader, board, p, m, total, tables, suffix)
}

}
