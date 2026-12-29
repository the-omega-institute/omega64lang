//! The audit compares every instruction of twelve helper functions while
//! it checks a compiler source. check_clock_graph states the result as
//! clock_graph and check_ordered_publication as ordered_publication_code.
//! The lemmas here derive from either fact the code premises of the return
//! theorems, and then restate each theorem on that fact alone. A function
//! number is a parameter that the audit finds by name, a call target read
//! from the program, or a number that the check itself fixes.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::calls;
use super::leaf_buffers::{word_call, word_cells};
use super::leaf_clock::{last_body, last_call, prefix_body, prefix_call, small_body, small_call};
use super::leaf_clock_code::{clock_audited, clock_code, last_id, prefix_id, small_id};
use super::leaf_code::{bound, ones_code, tail_shape};
use super::leaf_loops::{board_call, board_slots, board_steps, board_ticks, poured, poured_cells, sources, sum_slots,
    sums_call, supplied};
use super::leaf_loops_code::{board_code, sums_code, DIV_BOARD, SUM_DIGITS};
use super::leaf_scalars::{bit_call, bit_value, one, ones_call, ones_hits, rise_call, rise_steps, tail_call, tail_steps,
    tail_ticks, used_call, used_steps, used_ticks, yields};
use super::leaf_text::{five, step_call, step_cells};
use super::leaf_text_code::{line_code, spells, step_code, LINE, STEP};
use super::leaf_walks::{joins_buffer, stores, sum, writes};

verus! {
// Functions that the audit reaches through a call. trial is clock_trials.

/// 72 div_used.
pub(super) open spec fn used_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, trial, 75) }

/// 84 clock_slots.
pub(super) open spec fn slots_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, trial, 146) }

/// 89 clock_hard.
pub(super) open spec fn hard_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, trial, 156) }

/// 81 clock_ones.
pub(super) open spec fn ones_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, slots_at(fs, trial), 971) }

/// 82 clock_tail.
pub(super) open spec fn tail_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, slots_at(fs, trial), 533) }

/// 87 clock_last.
pub(super) open spec fn last_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, hard_at(fs, trial), 18) }

/// 86 clock_111.
pub(super) open spec fn prefix_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, last_at(fs, trial), 12) }

/// 85 clock_111_small.
pub(super) open spec fn small_at(fs: Seq<Function>, trial: usize) -> usize { called_at(fs, prefix_at(fs, trial), 6) }

// From clock_graph to the code premises.

/// not, append_word, increments and sel_bit: both sides use one predicate.
pub(super) proof fn graph_same(fs: Seq<Function>, clock: usize, neg: usize, word: usize, trial: usize, guard: usize,
    inc: usize, reader: usize, board: usize)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
    ensures neg_code(fs, neg), append_code(fs, word), increments_code(fs, inc), sel_bit_code(fs, 53),
{
    reveal(clock_graph);
}

/// sum_digits.
pub(super) proof fn graph_sums(fs: Seq<Function>, clock: usize, neg: usize, word: usize, trial: usize, guard: usize,
    inc: usize, reader: usize, board: usize)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
    ensures sums_code(fs, reader),
{
    reveal(clock_graph);
    let c = fs[reader as int].code@;
    let t = SUM_DIGITS@;
    assert forall |i: int| 0 <= i < t.len() implies (#[trigger] c[i]).kind == bound(t[i], 0) by {
        if 7 <= i < 34 { assert(c[i].kind == DIGIT_OPS@[i - 7]); }
    }
}

/// div_board. The check fixes the number of its callee sel_bit to 53.
pub(super) proof fn graph_board(fs: Seq<Function>, clock: usize, neg: usize, word: usize, trial: usize, guard: usize,
    inc: usize, reader: usize, board: usize)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
    ensures board_code(fs, board, 53),
{
    reveal(clock_graph);
    let c = fs[board as int].code@;
    let t = DIV_BOARD@;
    assert forall |i: int| 0 <= i < t.len() implies (#[trigger] c[i]).kind == bound(t[i], 53) by {
        if 7 <= i < 44 { assert(c[7 + (i - 7)].kind == BOARD_BODY@[i - 7]); }
    }
}

/// div_used and the clock functions under clock_hard.
pub(super) proof fn graph_trial(fs: Seq<Function>, clock: usize, neg: usize, word: usize, trial: usize, guard: usize,
    inc: usize, reader: usize, board: usize)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
    ensures used_code(fs, used_at(fs, trial)), clock_code(fs, hard_at(fs, trial)),
        last_id(fs, hard_at(fs, trial)) == last_at(fs, trial),
        prefix_id(fs, hard_at(fs, trial)) == prefix_at(fs, trial),
        small_id(fs, hard_at(fs, trial)) == small_at(fs, trial),
{
    reveal(clock_graph);
    clock_audited(fs, hard_at(fs, trial));
}

/// clock_ones, called near the end of clock_slots.
pub(super) proof fn graph_ones(fs: Seq<Function>, clock: usize, neg: usize, word: usize, trial: usize, guard: usize,
    inc: usize, reader: usize, board: usize)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
    ensures ones_code(fs, ones_at(fs, trial)),
{
    reveal(clock_graph);
    let slots = slots_at(fs, trial);
    assert(accum_code(fs, slots, neg) && accum_id(fs, slots) == ones_at(fs, trial));
    let c = fs[ones_at(fs, trial) as int].code@;
    assert forall |i: int| 0 <= i < CLOCK_ONES@.len() implies (#[trigger] c[i]).kind == bound(CLOCK_ONES@[i], 0) by {
        assert(c[i].kind == CLOCK_ONES@[i]);
    }
}

/// clock_tail. The check fixes its three calls to not.
pub(super) proof fn graph_tail(fs: Seq<Function>, clock: usize, neg: usize, word: usize, trial: usize, guard: usize,
    inc: usize, reader: usize, board: usize)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board),
    ensures tail_shape(fs, tail_at(fs, trial), neg),
{
    graph_same(fs, clock, neg, word, trial, guard, inc, reader, board);
    reveal(clock_graph);
    let slots = slots_at(fs, trial);
    assert(slots_top_code(fs, slots, neg) && tail_id(fs, slots) == tail_at(fs, trial));
    let c = fs[tail_at(fs, trial) as int].code@;
    assert forall |i: int| 0 <= i < CLOCK_TAIL@.len() implies (#[trigger] c[i]).kind == bound(CLOCK_TAIL@[i], neg) by {
        assert(c[i].kind == tail_op(i, neg));
    }
}

// From ordered_publication_code to the code premises.

/// append_word and nl. The check fixes their numbers to 7 and 5.
pub(super) proof fn published_helpers(fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, ordered: usize,
    render: usize)
    requires ordered_publication_code(fs, bytes, main, names, ordered, render),
    ensures append_code(fs, 7), line_code(fs, bytes, 5),
{
    let c = fs[5].code@;
    let t = LINE@;
    assert forall |i: int| 0 <= i < t.len() implies spells((#[trigger] c[i]).kind, t[i], bytes, 0, 0) by {
        if i < 4 { assert(c[i].kind == NL_CODE@[i]); }
    }
}

/// transition stands directly before ordered.
pub(super) proof fn published_step(fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, ordered: usize,
    render: usize)
    requires ordered_publication_code(fs, bytes, main, names, ordered, render),
    ensures step_code(fs, bytes, (ordered - 1) as usize, 7, 5),
{
    published_helpers(fs, bytes, main, names, ordered, render);
    let c = fs[ordered - 1].code@;
    let t = STEP@;
    assert forall |i: int| 0 <= i < t.len() implies spells((#[trigger] c[i]).kind, t[i], bytes, 7, 5) by {
        if i < 18 { assert(c[i].kind == ORDERED_TRANSITION@[i]); }
    }
}

// The return theorems on the program that check_clock_graph accepted.

/// 7 append_word.
pub(super) proof fn graph_word_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, b: u64, n: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, word),
        p.x == Words::Put(n, Box::new(Words::Put(b, Box::new(x)))), held(p.h, b),
    ensures stores(fs, bytes, p, x, 0, 9, 13, p.h.update(b as int, p.h[b as int] + word_cells(n)),
        word_cells(n).len()),
{
    graph_same(fs, clock, neg, word, trial, guard, inc, reader, board);
    word_call(fs, bytes, word, p, x, b, n);
}

/// 53 sel_bit.
pub(super) proof fn graph_bit_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, w: u64, pos: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, 53),
        p.x == Words::Put(pos, Box::new(Words::Put(w, Box::new(x)))),
    ensures yields(fs, bytes, p, x, bit_value(w, pos), 7, 13),
{
    graph_same(fs, clock, neg, word, trial, guard, inc, reader, board);
    bit_call(fs, bytes, 53, p, x, w, pos);
}

/// 80 increments.
pub(super) proof fn graph_rise_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, sel: u64, count: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, inc),
        p.x == Words::Put(count, Box::new(Words::Put(sel, Box::new(x)))),
    ensures yields(fs, bytes, p, x, increment_bits(sel, count), rise_steps(count), increment_ticks(count)),
        increment_ticks(count) <= 61, rise_steps(count) <= 41,
{
    graph_same(fs, clock, neg, word, trial, guard, inc, reader, board);
    rise_call(fs, bytes, inc, p, x, sel, count);
}

/// 75 sum_digits.
pub(super) proof fn graph_sums_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, goal: u64, sums: u64,
    a: u64, b: u64, c: u64, width: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, reader),
        width % 2 == 0,
        p.x == Words::Put(width, Box::new(Words::Put(c, Box::new(Words::Put(b, Box::new(Words::Put(a,
            Box::new(Words::Put(sums, Box::new(Words::Put(goal, Box::new(x)))))))))))),
        supplied(p.h, goal, sums, sum_slots(a, b, c, width)),
    ensures ({
        let s = sources(p.h, sums, sum_slots(a, b, c, width));
        stores(fs, bytes, p, x, 0, (9 + 37 * (width / 2)) as nat, 15 + 80 * (width / 2), poured(p.h, goal, s),
            poured_cells(p.h, goal, s))
    }),
{
    graph_sums(fs, clock, neg, word, trial, guard, inc, reader, board);
    sums_call(fs, bytes, reader, p, x, goal, sums, a, b, c, width);
}

/// 77 div_board.
pub(super) proof fn graph_board_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, dst: u64, sel: u64,
    pairs: u64) -> (cuts: (Plain, Plain))
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, board),
        p.x == Words::Put(pairs, Box::new(Words::Put(sel, Box::new(Words::Put(dst, Box::new(x)))))),
        supplied(p.h, dst, pairs, board_slots(sel)),
    ensures ({
        let s = sources(p.h, pairs, board_slots(sel));
        let (cat, push) = cuts;
        let n = 14 + sum(board_steps(sel), 20);
        let prefix = poured_cells(p.h, dst, s.take(20));
        let src = p.h[pairs as int][41];
        &&& stores(fs, bytes, p, x, 0, n, 22 + sum(board_ticks(sel), 20) as int,
            poured(p.h, dst, s), poured_cells(p.h, dst, s))
        &&& p.run(fs, bytes, (n - 3) as nat) == Turn::Go(cat)
        &&& p.run(fs, bytes, (n - 2) as nat) == Turn::Go(push)
        &&& cat.id == board && cat.pc == 49 && cat.x == Words::Put(src, Box::new(one(dst)))
        &&& super::leaf_scalars::at(fs, cat, 0) == Kind::Op(17)
        &&& cat.h == poured(p.h, dst, s.take(20)) && writes(fs, bytes, p, (n - 3) as nat, cat, prefix)
        &&& cat.turn(fs, bytes) == Turn::Go(push) && push.paid == cat.paid + 3
        &&& push.pc == 50 && super::leaf_scalars::at(fs, push, 0) == Kind::Local(Local::Push(0))
        &&& push.used == p.used + poured_cells(p.h, dst, s)
        &&& push.h == poured(p.h, dst, s) && push.live() == p.live() + poured_cells(p.h, dst, s)
        &&& push.turn(fs, bytes) is Go && push.turn(fs, bytes)->Go_0.paid == push.paid + 1
        &&& push.paid + 1 == p.paid + 22 + sum(board_ticks(sel), 20) as int
        &&& writes(fs, bytes, cat, 1, push, cat.h[src as int].len())
    }),
{
    graph_board(fs, clock, neg, word, trial, guard, inc, reader, board);
    board_call(fs, bytes, board, 53, p, x, dst, sel, pairs)
}

/// 72 div_used.
pub(super) proof fn graph_used_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, sel: u64, a: u64,
    b: u64, r: u64, o: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, used_at(fs, trial)),
        p.x == Words::Put(o, Box::new(Words::Put(r, Box::new(Words::Put(b, Box::new(Words::Put(a,
            Box::new(Words::Put(sel, Box::new(x)))))))))),
    ensures yields(fs, bytes, p, x, used_bits(sel, a, b, r, o), used_steps(a, b, r), used_ticks(a, b, r)),
        0 < used_ticks(a, b, r) <= 190, used_steps(a, b, r) <= 111,
{
    graph_trial(fs, clock, neg, word, trial, guard, inc, reader, board);
    used_call(fs, bytes, used_at(fs, trial), p, x, sel, a, b, r, o);
}

/// 81 clock_ones.
pub(super) proof fn graph_ones_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, sel: u64, b: u64,
    kept: u64, changed: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, ones_at(fs, trial)),
        p.x == Words::Put(changed, Box::new(Words::Put(kept, Box::new(Words::Put(b, Box::new(Words::Put(sel,
            Box::new(x)))))))),
    ensures yields(fs, bytes, p, x, accum_bits(sel, b, kept, changed),
            (19 + 5 * ones_hits(b, kept, changed)) as nat, 33 + 7 * ones_hits(b, kept, changed)),
        0 <= ones_hits(b, kept, changed) <= 3,
{
    graph_ones(fs, clock, neg, word, trial, guard, inc, reader, board);
    ones_call(fs, bytes, ones_at(fs, trial), p, x, sel, b, kept, changed);
}

/// 82 clock_tail.
pub(super) proof fn graph_tail_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, sel: u64, a: u64,
    h: u64, prefix: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, tail_at(fs, trial)),
        p.x == Words::Put(prefix, Box::new(Words::Put(h, Box::new(Words::Put(a, Box::new(Words::Put(sel,
            Box::new(x)))))))),
    ensures yields(fs, bytes, p, x, tail_word(sel, a, h, prefix), tail_steps(a, h, prefix), tail_ticks(a, h, prefix)),
        0 < tail_ticks(a, h, prefix) <= 128, tail_steps(a, h, prefix) <= 77,
{
    graph_tail(fs, clock, neg, word, trial, guard, inc, reader, board);
    tail_call(fs, bytes, tail_at(fs, trial), neg, p, x, sel, a, h, prefix);
}

/// 85 clock_111_small.
pub(super) proof fn graph_small_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, a: u64, b: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, small_at(fs, trial)),
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))),
    ensures stores(fs, bytes, p, x, small_body(a, b).value, 1 + small_body(a, b).steps, 2 + small_body(a, b).ticks,
        p.h, 0),
{
    graph_trial(fs, clock, neg, word, trial, guard, inc, reader, board);
    small_call(fs, bytes, hard_at(fs, trial), p, x, a, b);
}

/// 86 clock_111.
pub(super) proof fn graph_prefix_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, a: u64, b: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, prefix_at(fs, trial)),
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))),
    ensures stores(fs, bytes, p, x, prefix_body(a, b).value, 1 + prefix_body(a, b).steps,
        2 + prefix_body(a, b).ticks, p.h, 0),
{
    graph_trial(fs, clock, neg, word, trial, guard, inc, reader, board);
    prefix_call(fs, bytes, hard_at(fs, trial), p, x, a, b);
}

/// 87 clock_last. The divisor b is not zero, as in last_call.
pub(super) proof fn graph_last_call(fs: Seq<Function>, bytes: Seq<u8>, clock: usize, neg: usize, word: usize,
    trial: usize, guard: usize, inc: usize, reader: usize, board: usize, p: Plain, x: Words, a: u64, b: u64)
    requires clock_graph(fs, clock, neg, word, trial, guard, inc, reader, board), calls(fs, p, last_at(fs, trial)),
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))), b != 0,
    ensures stores(fs, bytes, p, x, last_body(a, b).value, 1 + last_body(a, b).steps, 2 + last_body(a, b).ticks,
        p.h, 0),
{
    graph_trial(fs, clock, neg, word, trial, guard, inc, reader, board);
    last_call(fs, bytes, hard_at(fs, trial), p, x, a, b);
}

// The return theorems on the program that check_ordered_publication accepted.

/// 7 append_word.
pub(super) proof fn published_word_call(fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, ordered: usize,
    render: usize, p: Plain, x: Words, b: u64, n: u64)
    requires ordered_publication_code(fs, bytes, main, names, ordered, render), calls(fs, p, 7),
        p.x == Words::Put(n, Box::new(Words::Put(b, Box::new(x)))), held(p.h, b),
    ensures stores(fs, bytes, p, x, 0, 9, 13, p.h.update(b as int, p.h[b as int] + word_cells(n)),
        word_cells(n).len()),
{
    published_helpers(fs, bytes, main, names, ordered, render);
    word_call(fs, bytes, 7, p, x, b, n);
}

/// 103 transition.
pub(super) proof fn published_step_call(fs: Seq<Function>, bytes: Seq<u8>, main: usize, names: usize, ordered: usize,
    render: usize, p: Plain, x: Words, src: u64, op: u64, operand: u64, a: u64, d: u64)
    requires ordered_publication_code(fs, bytes, main, names, ordered, render),
        calls(fs, p, (ordered - 1) as usize), p.x == five(src, op, operand, a, d, x),
        op != src, operand != src, joins_buffer(p.h, src, op), joins_buffer(p.h, src, operand),
    ensures ({
            let s = step_cells(p.h[op as int], p.h[operand as int], a, d);
            stores(fs, bytes, p, x, 0, 41, 60, p.h.update(src as int, p.h[src as int] + s), s.len())
        }),
{
    published_step(fs, bytes, main, names, ordered, render);
    step_call(fs, bytes, (ordered - 1) as usize, 7, 5, p, x, src, op, operand, a, d);
}
}
