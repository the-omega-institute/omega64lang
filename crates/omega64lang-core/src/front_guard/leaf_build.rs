//! table and sel_column_tables build lists of texts in a loop of 16 rounds.
//! Both return for every call state that meets the stated condition. The
//! theorems give the value, the exact number of steps and the exact price,
//! the whole heap after the call and both numbers of cells.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{calls, gave};
use super::leaf_buffers::{choice_call, digits_call, pair_choice};
use super::leaf_build_code::*;
use super::leaf_scalars::{at, binary_by, binary_of, bit_call, bit_value, branch, close, combine, enter, inner, last,
    load, moved, one, result, store};
use super::leaf_text::{laid_live, laid_more, laid_none, roomy, total, total_pushed, Stretch};
use super::leaf_walks::{counted, cut_buffer, drop_word, goes_walks, grown, grown_live, head_length, head_literal,
    literal, made, made_live, make_buffer, place_text, read_cell, read_length, repeat, reshapes, reshapes_back,
    segment, stores, stores_walks, sum, sum_same, walks, walks_back, walks_goes, walks_on, write_buffer, write_word,
    yields_walks};
use super::replay_link::{live, stream};
use crate::business_render::decimal;

verus! {
// Blocks that both functions share.

/// Room for a call from the function that p runs.
spec fn deep(p: Plain) -> bool { 0 <= p.depth && p.depth + p.id < 128 }

/// local i, len, c, op, >local j
proof fn length_to(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, k: usize, j: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), k <= 11, k != 3, k != 4, held(p.h, p.l[i as int]),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Op(13),
        at(fs, p, 2) == Kind::Local(Local::Push(c)), at(fs, p, 3) == Kind::Op(k),
        at(fs, p, 4) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 5, q), q == moved(p, 5, p.x, p.l.update(j as int,
        numeric(k, p.h[p.l[i as int] as int].len() as u64, c).unwrap()), 10),
{
    let v = p.h[p.l[i as int] as int].len() as u64;
    let w = numeric(k, v, c).unwrap();
    let a = load(fs, bytes, p, i);
    let b = read_length(fs, bytes, a, p.l[i as int], p.x);
    let d = literal(fs, bytes, b, c);
    let f = combine(fs, bytes, d, k, v, c, p.x);
    let q = store(fs, bytes, f, j, w, p.x);
    goes_walks(fs, bytes, p, 1, a);
    walks_on(fs, bytes, p, 1, a, 1, b);
    walks_goes(fs, bytes, p, 2, b, 1, d);
    walks_goes(fs, bytes, p, 3, d, 1, f);
    walks_goes(fs, bytes, p, 4, f, 1, q);
    q
}

/// c, sel_bit, >local j with the word on the stack
proof fn bit_to(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64, x: Words, c: u64, bit: usize, j: usize)
    -> (q: Plain)
    requires p.pc < 950, j < p.l.len(), p.x == Words::Put(v, Box::new(x)), deep(p), bit < p.id,
        sel_bit_code(fs, bit), at(fs, p, 0) == Kind::Local(Local::Push(c)), at(fs, p, 1) == Kind::Call(bit),
        at(fs, p, 2) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 9, q), q == moved(p, 3, x, p.l.update(j as int, bit_value(v, c)), 15),
{
    let a = literal(fs, bytes, p, c);
    bit_call(fs, bytes, bit, a, x, v, c);
    yields_walks(fs, bytes, a, x, bit_value(v, c), 7, 13);
    let b = gave(a, bit_value(v, c), x, a.paid + 13);
    let q = store(fs, bytes, b, j, bit_value(v, c), x);
    goes_walks(fs, bytes, p, 1, a);
    walks_on(fs, bytes, p, 1, a, 7, b);
    walks_goes(fs, bytes, p, 8, b, 1, q);
    q
}

/// local i, len, c, sel_bit, >local j
proof fn length_bit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, bit: usize, j: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), held(p.h, p.l[i as int]), deep(p), bit < p.id,
        sel_bit_code(fs, bit), at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Op(13),
        at(fs, p, 2) == Kind::Local(Local::Push(c)), at(fs, p, 3) == Kind::Call(bit),
        at(fs, p, 4) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 11, q), q == moved(p, 5, p.x, p.l.update(j as int,
        bit_value(p.h[p.l[i as int] as int].len() as u64, c)), 19),
{
    let a = load(fs, bytes, p, i);
    let b = read_length(fs, bytes, a, p.l[i as int], p.x);
    let q = bit_to(fs, bytes, b, p.h[p.l[i as int] as int].len() as u64, p.x, c, bit, j);
    goes_walks(fs, bytes, p, 1, a);
    walks_on(fs, bytes, p, 1, a, 1, b);
    walks_on(fs, bytes, p, 2, b, 9, q);
    q
}

/// local i, c, sel_bit, >local j
proof fn local_bit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, bit: usize, j: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), deep(p), bit < p.id, sel_bit_code(fs, bit),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Push(c)),
        at(fs, p, 2) == Kind::Call(bit), at(fs, p, 3) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 10, q), q == moved(p, 4, p.x, p.l.update(j as int, bit_value(p.l[i as int], c)), 16),
{
    let a = load(fs, bytes, p, i);
    let q = bit_to(fs, bytes, a, p.l[i as int], p.x, c, bit, j);
    goes_walks(fs, bytes, p, 1, a);
    walks_on(fs, bytes, p, 1, a, 9, q);
    q
}

/// local i, c, op, >local j
proof fn local_to(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, k: usize, j: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), k <= 11, k != 3, k != 4,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Push(c)),
        at(fs, p, 2) == Kind::Op(k), at(fs, p, 3) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 4, q),
        q == moved(p, 4, p.x, p.l.update(j as int, numeric(k, p.l[i as int], c).unwrap()), 7),
{
    let a = binary_by(fs, bytes, p, i, c, k);
    let q = store(fs, bytes, a, j, numeric(k, p.l[i as int], c).unwrap(), p.x);
    goes_walks(fs, bytes, p, 3, a);
    walks_goes(fs, bytes, p, 3, a, 1, q);
    q
}

/// local i, local m, op, >local j
proof fn locals_to(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, m: usize, k: usize, j: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), m < p.l.len(), j < p.l.len(), k <= 11, k != 3, k != 4,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(m)),
        at(fs, p, 2) == Kind::Op(k), at(fs, p, 3) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 4, q),
        q == moved(p, 4, p.x, p.l.update(j as int, numeric(k, p.l[i as int], p.l[m as int]).unwrap()), 7),
{
    let a = binary_of(fs, bytes, p, i, m, k);
    let q = store(fs, bytes, a, j, numeric(k, p.l[i as int], p.l[m as int]).unwrap(), p.x);
    goes_walks(fs, bytes, p, 3, a);
    walks_goes(fs, bytes, p, 3, a, 1, q);
    q
}

/// A text constant, >local j
proof fn text_to(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, t: Seq<u64>, j: usize) -> (q: Plain)
    requires p.pc < 900, j < p.l.len(), shows(at(fs, p, 0), bytes, t), at(fs, p, 1) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 2, q), q.live() == p.live() + t.len(),
        q == (Plain { h: p.h.push(t), used: p.used + t.len(),
            ..moved(p, 2, p.x, p.l.update(j as int, p.h.len() as u64), 2) }),
{
    let (start, end) = match at(fs, p, 0) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let a = place_text(fs, bytes, p, start, end);
    let q = store(fs, bytes, a, j, p.h.len() as u64, p.x);
    made_live(p, t, 1);
    goes_walks(fs, bytes, a, 1, q);
    walks_on(fs, bytes, p, 1, a, 1, q);
    q
}

/// local i, local j, cat
proof fn join_local(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), held(p.h, p.l[i as int]), held(p.h, p.l[j as int]),
        !stream(p.l[i as int]), !stream(p.l[j as int]),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Op(17),
    ensures walks(fs, bytes, p, 3, q), q.live() == p.live() + p.h[p.l[j as int] as int].len(),
        q == moved(grown(p, p.l[i as int], p.h[p.l[j as int] as int]), 3, p.x, p.l, 5),
{
    let a = load(fs, bytes, p, i);
    let b = load(fs, bytes, a, j);
    let q = write_buffer(fs, bytes, b, p.l[i as int], p.l[j as int], p.x);
    grown_live(p, p.l[i as int], p.h[p.l[j as int] as int]);
    goes_walks(fs, bytes, p, 1, a);
    walks_goes(fs, bytes, p, 1, a, 1, b);
    walks_on(fs, bytes, p, 2, b, 1, q);
    q
}

/// local i, local j, push
proof fn push_local(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), held(p.h, p.l[i as int]), !stream(p.l[i as int]),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Op(16),
    ensures walks(fs, bytes, p, 3, q), q.live() == p.live() + 1,
        q == moved(grown(p, p.l[i as int], seq![p.l[j as int]]), 3, p.x, p.l, 5),
{
    let a = load(fs, bytes, p, i);
    let b = load(fs, bytes, a, j);
    let q = write_word(fs, bytes, b, p.l[i as int], p.l[j as int], p.x);
    grown_live(p, p.l[i as int], seq![p.l[j as int]]);
    goes_walks(fs, bytes, p, 1, a);
    walks_goes(fs, bytes, p, 1, a, 1, b);
    walks_on(fs, bytes, p, 2, b, 1, q);
    q
}

/// buffer >local j
proof fn buffer_to(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, j: usize) -> (q: Plain)
    requires p.pc < 900, j < p.l.len(), at(fs, p, 0) == Kind::Op(12), at(fs, p, 1) == Kind::Local(Local::Set(j)),
    ensures walks(fs, bytes, p, 2, q), q.live() == p.live(),
        q == (Plain { h: p.h.push(seq![]), ..moved(p, 2, p.x, p.l.update(j as int, p.h.len() as u64), 3) }),
{
    let a = make_buffer(fs, bytes, p);
    let q = store(fs, bytes, a, j, p.h.len() as u64, p.x);
    made_live(p, seq![], 2);
    walks_goes(fs, bytes, p, 1, a, 1, q);
    q
}

/// Local i, a text constant, cat.
proof fn add_text(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize,
    t: Seq<u64>) -> (q: Plain)
    requires w.stands(c, n, pc, ticks, s, e), i < w.l.len(), w.l[i as int] == w.a, pc < 900,
        w.code(pc) == Kind::Local(Local::Get(i)), w.code(pc + 2) == Kind::Op(17), shows(w.code(pc + 1), w.bytes, t),
        !stream(w.a), 5 < w.b.h.len(), w.b.h.len() + e.len() <= u64::MAX,
    ensures w.stands(q, n + 3, pc + 3, ticks + 5, s + t, e.push(t)),
{
    let (start, end) = match w.code(pc + 1) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let h = c.h.len() as u64;
    let c1 = load(w.fs, w.bytes, c, i);
    let c2 = place_text(w.fs, w.bytes, c1, start, end);
    laid_more(w.b, c, w.a, s, e, t);
    assert(c2.h[w.a as int] == c.h[w.a as int]);
    assert(c2.h[h as int] == t);
    let q = write_buffer(w.fs, w.bytes, c2, w.a, h, Words::Empty);
    walks_goes(w.fs, w.bytes, w.o, n, c, 1, c1);
    walks_on(w.fs, w.bytes, w.o, n + 1, c1, 1, c2);
    walks_on(w.fs, w.bytes, w.o, n + 2, c2, 1, q);
    total_pushed(e, t);
    assert(q.h =~= c.h.update(w.a as int, c.h[w.a as int] + t).push(t));
    assert(q.h =~= w.b.h.update(w.a as int, w.b.h[w.a as int] + (s + t)) + e.push(t));
    q
}

/// Local i, a text constant, push. The buffer gets the new handle.
proof fn add_handle(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize,
    t: Seq<u64>) -> (q: Plain)
    requires w.stands(c, n, pc, ticks, s, e), i < w.l.len(), w.l[i as int] == w.a, pc < 900,
        w.code(pc) == Kind::Local(Local::Get(i)), w.code(pc + 2) == Kind::Op(16), shows(w.code(pc + 1), w.bytes, t),
        !stream(w.a), w.b.h.len() + e.len() <= u64::MAX,
    ensures w.stands(q, n + 3, pc + 3, ticks + 5, s + seq![(w.b.h.len() + e.len()) as u64], e.push(t)),
{
    let (start, end) = match w.code(pc + 1) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let h = c.h.len() as u64;
    let c1 = load(w.fs, w.bytes, c, i);
    let c2 = place_text(w.fs, w.bytes, c1, start, end);
    laid_more(w.b, c, w.a, s, e, seq![h]);
    assert(c2.h[w.a as int] == c.h[w.a as int]);
    let q = write_word(w.fs, w.bytes, c2, w.a, h, Words::Empty);
    walks_goes(w.fs, w.bytes, w.o, n, c, 1, c1);
    walks_on(w.fs, w.bytes, w.o, n + 1, c1, 1, c2);
    walks_on(w.fs, w.bytes, w.o, n + 2, c2, 1, q);
    total_pushed(e, t);
    assert(q.h =~= c.h.update(w.a as int, c.h[w.a as int] + seq![h]).push(t));
    assert(q.h =~= w.b.h.update(w.a as int, w.b.h[w.a as int] + (s + seq![h])) + e.push(t));
    q
}

/// r stands at pc inside the call that p makes, with an empty stack.
spec fn inside(p: Plain, id: usize, x: Words, pc: int, r: Plain) -> bool {
    r == (Plain { h: r.h, used: r.used, ..inner(p, id, x, pc as usize, Words::Empty, r.l, r.paid - p.paid) })
}

// Both functions begin with the four argument lists: a buffer with four
// handles, the four texts, then a second buffer.

/// The text of argument list k: " ok bad bad bad )" with ok at place k.
pub(super) open spec fn list_text(k: int) -> Seq<u64> { piece(17 * k, 17 * k + 17) }

pub(super) open spec fn list_handles(n: nat) -> Seq<u64> { Seq::new(4, |i: int| (n + 1 + i) as u64) }

pub(super) open spec fn list_buffers(n: nat) -> Seq<Seq<u64>> {
    seq![list_handles(n), list_text(0), list_text(1), list_text(2), list_text(3)]
}

spec fn starts(k: Seq<crate::procedure::Instruction>, bytes: Seq<u8>, i: usize, j: usize) -> bool {
    &&& k[0].kind == Kind::Op(12) && k[1].kind == Kind::Local(Local::Set(i))
    &&& k[2].kind == Kind::Local(Local::Get(i)) && shows(k[3].kind, bytes, list_text(0)) && k[4].kind == Kind::Op(16)
    &&& k[5].kind == Kind::Local(Local::Get(i)) && shows(k[6].kind, bytes, list_text(1)) && k[7].kind == Kind::Op(16)
    &&& k[8].kind == Kind::Local(Local::Get(i)) && shows(k[9].kind, bytes, list_text(2)) && k[10].kind == Kind::Op(16)
    &&& k[11].kind == Kind::Local(Local::Get(i)) && shows(k[12].kind, bytes, list_text(3))
    &&& k[13].kind == Kind::Op(16) && k[14].kind == Kind::Op(12) && k[15].kind == Kind::Local(Local::Set(j))
}

proof fn start_lists(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, r: Plain, i: usize, j: usize)
    -> (q: Plain)
    requires inside(p, id, x, 0, r), starts(fs[id as int].code@, bytes, i, j), i < r.l.len(), j < r.l.len(),
        roomy(r.h, 6),
    ensures walks(fs, bytes, r, 16, q), inside(p, id, x, 16, q), q.paid == r.paid + 26, q.used == r.used + 72,
        q.live() == r.live() + 72, q.h == (r.h + list_buffers(r.h.len())).push(seq![]),
        q.l == r.l.update(i as int, r.h.len() as u64).update(j as int, (r.h.len() + 5) as u64),
{
    piece_sizes();
    let n = r.h.len();
    let a = n as u64;
    let t0 = r.paid - p.paid;
    let c0 = buffer_to(fs, bytes, r, i);
    let w = Stretch { fs, bytes, p, id, x, l: c0.l, o: r, b: c0, a };
    laid_none(c0, a);
    let s0 = Seq::<u64>::empty();
    let e0 = Seq::<Seq<u64>>::empty();
    let c1 = add_handle(w, c0, 2, 2, t0 + 3, s0, e0, i, list_text(0));
    let (s1, e1) = (s0 + seq![(n + 1) as u64], e0.push(list_text(0)));
    let c2 = add_handle(w, c1, 5, 5, t0 + 8, s1, e1, i, list_text(1));
    let (s2, e2) = (s1 + seq![(n + 2) as u64], e1.push(list_text(1)));
    let c3 = add_handle(w, c2, 8, 8, t0 + 13, s2, e2, i, list_text(2));
    let (s3, e3) = (s2 + seq![(n + 3) as u64], e2.push(list_text(2)));
    let c4 = add_handle(w, c3, 11, 11, t0 + 18, s3, e3, i, list_text(3));
    let (s4, e4) = (s3 + seq![(n + 4) as u64], e3.push(list_text(3)));
    laid_live(c0, c4, a, s4, e4);
    assert(total(e4) == 68) by { reveal_with_fuel(live, 5); }
    assert(Seq::<u64>::empty() + s4 =~= list_handles(n));
    assert(c4.h =~= r.h + list_buffers(n));
    let q = buffer_to(fs, bytes, c4, j);
    walks_on(fs, bytes, r, 14, c4, 2, q);
    q
}

// 68 table

/// The three parts of row k and the two words of its sum.
pub(super) open spec fn row_x(k: nat) -> u64 { k as u64 >> 3 }
pub(super) open spec fn row_y(k: nat) -> u64 { bit_value(k as u64, 2) }
pub(super) open spec fn row_a(k: nat) -> u64 { bit_value(k as u64, 1) }
pub(super) open spec fn row_c(k: nat) -> u64 { k as u64 & 1 }
pub(super) open spec fn row_sum(k: nat) -> u64 { ((row_x(k) & row_y(k)) + row_a(k) + row_c(k)) as u64 }
/// The low bit of the sum comes first, so this picks an argument list.
pub(super) open spec fn row_list(k: nat) -> u64 { ((row_sum(k) & 1) << 1) | (row_sum(k) >> 1) }

/// The cells of row k after " ( meet".
pub(super) open spec fn row_rest(k: nat) -> Seq<u64> {
    let (a, c, t) = (cells(decimal(row_a(k))), cells(decimal(row_c(k))), list_text(row_list(k) as int));
    cells(decimal(row_x(k))) + cells(decimal(row_y(k))) + piece(75, 81) + a + seq![48u64] + c + t + piece(75, 81) + a
        + seq![49u64] + c + t + piece(81, 83)
}

pub(super) open spec fn row_text(k: nat) -> Seq<u64> { piece(68, 75) + row_rest(k) }

/// Each round makes four buffers. The first one is the row.
pub(super) open spec fn row_buffers(k: nat) -> Seq<Seq<u64>> {
    seq![row_text(k), piece(75, 81), piece(75, 81), piece(81, 83)]
}

pub(super) open spec fn all_rows(k: nat) -> Seq<Seq<u64>>
    decreases k,
{
    if k == 0 { seq![] } else { all_rows((k - 1) as nat) + row_buffers((k - 1) as nat) }
}

/// Handles m, m + 4, m + 8 and so on: one buffer of each round.
pub(super) open spec fn every_fourth(m: nat, k: nat) -> Seq<u64> { Seq::new(k, |i: int| (m + 4 * i) as u64) }

/// k times " ok".
pub(super) open spec fn many_ok(k: nat) -> Seq<u64>
    decreases k,
{
    if k == 0 { seq![] } else { many_ok((k - 1) as nat) + piece(83, 86) }
}

/// The heap after k rounds of the first loop.
pub(super) open spec fn table_rows(h: Seq<Seq<u64>>, k: nat) -> Seq<Seq<u64>> {
    (h + list_buffers(h.len())).push(every_fourth(h.len() + 6, k)) + all_rows(k)
}

/// The heap after the call. The result is the buffer with 18 handles: the
/// 16 rows, " ok", and 48 times " ok".
pub(super) open spec fn table_heap(h: Seq<Seq<u64>>) -> Seq<Seq<u64>> {
    let n = h.len();
    (h + list_buffers(n)).push(every_fourth(n + 6, 16) + seq![(n + 70) as u64, (n + 71) as u64]) + all_rows(16)
        + seq![piece(83, 86), many_ok(48)]
}

proof fn rows_len(k: nat)
    ensures all_rows(k).len() == 4 * k,
    decreases k,
{
    hide(row_text);
    if k > 0 { rows_len((k - 1) as nat); }
}

/// Buffer j of round i, for callers that read one row.
pub(super) proof fn rows_at(k: nat, i: nat, j: int)
    requires i < k, 0 <= j < 4,
    ensures all_rows(k)[4 * i + j] == row_buffers(i)[j], all_rows(k).len() == 4 * k,
    decreases k,
{
    hide(row_text);
    rows_len(k);
    rows_len((k - 1) as nat);
    if i + 1 < k { rows_at((k - 1) as nat, i, j); }
}

proof fn many_len(k: nat)
    ensures many_ok(k).len() == 3 * k,
    decreases k,
{
    piece_sizes();
    if k > 0 { many_len((k - 1) as nat); }
}

/// Every part of a row is one bit, and the sum picks one of four lists.
proof fn row_facts(k: nat)
    requires k < 16,
    ensures row_x(k) <= 1, row_y(k) <= 1, row_a(k) <= 1, row_c(k) <= 1, row_sum(k) <= 3, row_list(k) < 4,
        (row_x(k) & row_y(k)) <= 1,
{
    let v = k as u64;
    assert(v >> 3 <= 1) by (bit_vector) requires v < 16;
    assert((v >> 2) & 1 <= 1 && (v >> 1) & 1 <= 1 && v & 1 <= 1) by (bit_vector);
    let (x, y) = (row_x(k), row_y(k));
    assert(x & y <= 1) by (bit_vector) requires x <= 1;
    let t = row_sum(k);
    assert(((t & 1) << 1) | (t >> 1) < 4) by (bit_vector) requires t <= 3;
}

/// The head of the first loop before round k.
spec fn row_head(p: Plain, id: usize, x: Words, k: nat, r: Plain) -> bool {
    &&& inside(p, id, x, 16, r) && r.h == table_rows(p.h, k) && r.live() == p.live() + 72 + 78 * k
    &&& r.l.len() == 9 && r.l[0] == p.h.len() + 5 && r.l[8] == p.h.len()
}

/// Up to the text of the row: the length of the result gives all parts.
proof fn row_parts(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), r.id == w.table, r.pc == 16, deep(r), k < 16, r.l.len() == 9,
        held(r.h, r.l[0]), r.h[r.l[0] as int].len() == k, held(r.h, r.l[8]), r.l[8] < u64::MAX - 5,
        r.h[r.l[8] as int] == list_handles(r.l[8] as nat),
    ensures walks(fs, bytes, r, 58, q), q == moved(r, 48, r.x, q.l, 113), q.l.len() == 9, q.l[0] == r.l[0],
        q.l[8] == r.l[8], q.l[1] == row_x(k), q.l[2] == row_y(k), q.l[3] == row_a(k), q.l[4] == row_c(k),
        q.l[7] == r.l[8] + 1 + row_list(k),
{
    row_facts(k);
    let c0 = head_length(fs, bytes, r, 0, 16, 109);
    let c1 = length_to(fs, bytes, c0, 0, 3, 6, 1);
    let c2 = length_bit(fs, bytes, c1, 0, 2, w.bit, 2);
    let c3 = length_bit(fs, bytes, c2, 0, 1, w.bit, 3);
    let c4 = length_to(fs, bytes, c3, 0, 1, 7, 4);
    walks_on(fs, bytes, r, 6, c0, 5, c1);
    walks_on(fs, bytes, r, 11, c1, 11, c2);
    walks_on(fs, bytes, r, 22, c2, 11, c3);
    walks_on(fs, bytes, r, 33, c3, 5, c4);
    let c5 = row_total(fs, bytes, w, c4, k);
    walks_on(fs, bytes, r, 38, c4, 8, c5);
    let q = row_pick(fs, bytes, w, c5, k);
    walks_on(fs, bytes, r, 46, c5, 12, q);
    q
}

/// x y meet a add c add >t
proof fn row_total(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), r.id == w.table, r.pc == 44, k < 16, r.l.len() == 9, r.l[1] == row_x(k),
        r.l[2] == row_y(k), r.l[3] == row_a(k), r.l[4] == row_c(k),
    ensures walks(fs, bytes, r, 8, q), q == moved(r, 8, r.x, r.l.update(5, row_sum(k)), 17),
{
    row_facts(k);
    let v = row_x(k) & row_y(k);
    let u = (v + row_a(k)) as u64;
    let c1 = binary_of(fs, bytes, r, 1, 2, 7);
    let c2 = load(fs, bytes, c1, 3);
    let c3 = combine(fs, bytes, c2, 0, v, row_a(k), r.x);
    let c4 = load(fs, bytes, c3, 4);
    let c5 = combine(fs, bytes, c4, 0, u, row_c(k), r.x);
    let q = store(fs, bytes, c5, 5, row_sum(k), r.x);
    goes_walks(fs, bytes, r, 3, c1);
    walks_goes(fs, bytes, r, 3, c1, 1, c2);
    walks_goes(fs, bytes, r, 4, c2, 1, c3);
    walks_goes(fs, bytes, r, 5, c3, 1, c4);
    walks_goes(fs, bytes, r, 6, c4, 1, c5);
    walks_goes(fs, bytes, r, 7, c5, 1, q);
    q
}

/// args t 1 and 1 shl t 1 shr or get >s
proof fn row_pick(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), r.id == w.table, r.pc == 52, k < 16, r.l.len() == 9, r.l[5] == row_sum(k),
        held(r.h, r.l[8]), r.l[8] < u64::MAX - 5, r.h[r.l[8] as int] == list_handles(r.l[8] as nat),
    ensures walks(fs, bytes, r, 12, q), q == moved(r, 12, r.x, r.l.update(7, (r.l[8] + 1 + row_list(k)) as u64), 27),
{
    row_facts(k);
    let t = row_sum(k);
    let x1 = Words::Put(r.l[8], Box::new(r.x));
    let x2 = Words::Put((t & 1) << 1, Box::new(x1));
    let v = (r.l[8] + 1 + row_list(k)) as u64;
    let c1 = load(fs, bytes, r, 8);
    let c2 = binary_by(fs, bytes, c1, 5, 1, 7);
    let c3 = literal(fs, bytes, c2, 1);
    let c4 = combine(fs, bytes, c3, 5, t & 1, 1, x1);
    let c5 = binary_by(fs, bytes, c4, 5, 1, 6);
    let c6 = combine(fs, bytes, c5, 8, (t & 1) << 1, t >> 1, x1);
    let c7 = read_cell(fs, bytes, c6, r.l[8], row_list(k), r.x);
    let q = store(fs, bytes, c7, 7, v, r.x);
    goes_walks(fs, bytes, r, 1, c1);
    walks_goes(fs, bytes, r, 1, c1, 3, c2);
    walks_goes(fs, bytes, r, 4, c2, 1, c3);
    walks_goes(fs, bytes, r, 5, c3, 1, c4);
    walks_goes(fs, bytes, r, 6, c4, 3, c5);
    walks_goes(fs, bytes, r, 9, c5, 1, c6);
    walks_on(fs, bytes, r, 10, c6, 1, c7);
    walks_goes(fs, bytes, r, 11, c7, 1, q);
    q
}

/// The locals that the text of a row reads.
spec fn row_locals(l: Seq<u64>, k: nat) -> bool {
    l.len() == 9 && l[1] == row_x(k) && l[2] == row_y(k) && l[3] == row_a(k) && l[4] == row_c(k)
}

spec fn half_one(k: nat) -> Seq<u64> {
    let (a, c, t) = (cells(decimal(row_a(k))), cells(decimal(row_c(k))), list_text(row_list(k) as int));
    cells(decimal(row_x(k))) + cells(decimal(row_y(k))) + piece(75, 81) + a + seq![48u64] + c + t
}

/// The first half of a row, up to the first argument list.
proof fn row_first(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, z: Stretch, c0: Plain, m: int, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), z.fs == fs, z.bytes == bytes, z.id == w.table, row_locals(z.l, k),
        z.stands(c0, 2, 66, m, seq![], seq![]), z.l[6] == z.a, !stream(z.a), roomy(z.b.h, 3), held(z.b.h, z.l[7]),
        !stream(z.l[7]), z.l[7] != z.a, z.b.h[z.l[7] as int] == list_text(row_list(k) as int),
    ensures z.stands(q, 23, 87, m + 35, half_one(k), seq![piece(75, 81)]),
{
    let (a, c, t) = (cells(decimal(row_a(k))), cells(decimal(row_c(k))), list_text(row_list(k) as int));
    let e = Seq::<Seq<u64>>::empty();
    let c1 = z.number(c0, 2, 66, m, seq![], e, 6, 1);
    let s1 = cells(decimal(row_x(k)));
    assert(seq![] + s1 =~= s1);
    let c2 = z.number(c1, 5, 69, m + 5, s1, e, 6, 2);
    let s2 = s1 + cells(decimal(row_y(k)));
    let c3 = add_text(z, c2, 8, 72, m + 10, s2, e, 6, piece(75, 81));
    let (s3, e1) = (s2 + piece(75, 81), seq![piece(75, 81)]);
    assert(e.push(piece(75, 81)) =~= e1);
    let c4 = z.number(c3, 11, 75, m + 15, s3, e1, 6, 3);
    let s4 = s3 + a;
    let c5 = z.word(c4, 14, 78, m + 20, s4, e1, 6, 48);
    let s5 = s4 + seq![48u64];
    let c6 = z.number(c5, 17, 81, m + 25, s5, e1, 6, 4);
    z.buffer(c6, 20, 84, m + 30, s5 + c, e1, 6, 7)
}

/// The second half of a row.
proof fn row_second(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, z: Stretch, c0: Plain, m: int, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), z.fs == fs, z.bytes == bytes, z.id == w.table, row_locals(z.l, k),
        z.stands(c0, 23, 87, m, half_one(k), seq![piece(75, 81)]), z.l[6] == z.a, !stream(z.a), roomy(z.b.h, 3),
        held(z.b.h, z.l[7]), !stream(z.l[7]), z.l[7] != z.a, z.b.h[z.l[7] as int] == list_text(row_list(k) as int),
    ensures z.stands(q, 41, 105, m + 30, row_rest(k), seq![piece(75, 81), piece(75, 81), piece(81, 83)]),
{
    let (a, c, t) = (cells(decimal(row_a(k))), cells(decimal(row_c(k))), list_text(row_list(k) as int));
    let e1 = seq![piece(75, 81)];
    let c1 = add_text(z, c0, 23, 87, m, half_one(k), e1, 6, piece(75, 81));
    let (s1, e2) = (half_one(k) + piece(75, 81), seq![piece(75, 81), piece(75, 81)]);
    assert(e1.push(piece(75, 81)) =~= e2);
    let c2 = z.number(c1, 26, 90, m + 5, s1, e2, 6, 3);
    let s2 = s1 + a;
    let c3 = z.word(c2, 29, 93, m + 10, s2, e2, 6, 49);
    let s3 = s2 + seq![49u64];
    let c4 = z.number(c3, 32, 96, m + 15, s3, e2, 6, 4);
    let c5 = z.buffer(c4, 35, 99, m + 20, s3 + c, e2, 6, 7);
    let q = add_text(z, c5, 38, 102, m + 25, s3 + c + t, e2, 6, piece(81, 83));
    assert(e2.push(piece(81, 83)) =~= seq![piece(75, 81), piece(75, 81), piece(81, 83)]);
    q
}

proof fn row_len(k: nat)
    requires k < 16,
    ensures row_rest(k).len() == 56, row_text(k).len() == 63,
        total(seq![piece(75, 81), piece(75, 81), piece(81, 83)]) == 14,
{
    piece_sizes();
    row_facts(k);
    let e = seq![piece(75, 81), piece(75, 81), piece(81, 83)];
    assert(total(e) == 14) by { reveal_with_fuel(live, 4); }
}

/// The text of the row: a constant, then the rest.
proof fn row_write(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), inside(p, w.table, x, 64, r), row_locals(r.l, k), k < 16, roomy(r.h, 4),
        held(r.h, r.l[7]), !stream(r.l[7]), r.h[r.l[7] as int] == list_text(row_list(k) as int),
    ensures walks(fs, bytes, r, 41, q), inside(p, w.table, x, 105, q), q.paid == r.paid + 67, q.used == r.used + 77,
        q.live() == r.live() + 77, q.l == r.l.update(6, r.h.len() as u64), q.h == r.h + row_buffers(k),
{
    piece_sizes();
    let a = r.h.len() as u64;
    let m = r.paid - p.paid;
    let c0 = text_to(fs, bytes, r, piece(68, 75), 6);
    let z = Stretch { fs, bytes, p, id: w.table, x, l: c0.l, o: r, b: c0, a };
    laid_none(c0, a);
    let c1 = row_first(fs, bytes, w, z, c0, m + 2, k);
    let q = row_second(fs, bytes, w, z, c1, m + 37, k);
    let e = seq![piece(75, 81), piece(75, 81), piece(81, 83)];
    laid_live(c0, q, a, row_rest(k), e);
    row_len(k);
    assert(q.h =~= r.h + row_buffers(k));
    q
}

proof fn row_round(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), row_head(p, w.table, x, k, r), k < 16, roomy(p.h, 71), 0 <= p.depth,
        p.depth + 1 + w.table < 128,
    ensures walks(fs, bytes, r, 103, q), row_head(p, w.table, x, k + 1, q), q.paid == r.paid + 185,
        q.used == r.used + 78,
{
    let n = p.h.len();
    let g = (p.h + list_buffers(n)).push(every_fourth(n + 6, k));
    rows_len(k);
    row_facts(k);
    assert(r.h[n as int] == list_handles(n));
    assert(r.h[n as int + 5] == every_fourth(n + 6, k));
    assert(r.h[n + 1 + row_list(k)] == list_text(row_list(k) as int));
    let c1 = row_parts(fs, bytes, w, r, k);
    let c2 = row_write(fs, bytes, w, p, x, c1, k);
    let c3 = push_local(fs, bytes, c2, 0, 6);
    let q = repeat(fs, bytes, c3, 16);
    walks_on(fs, bytes, r, 58, c1, 41, c2);
    walks_on(fs, bytes, r, 99, c2, 3, c3);
    walks_goes(fs, bytes, r, 102, c3, 1, q);
    let b = every_fourth(n + 6, k + 1);
    assert(every_fourth(n + 6, k) + seq![(n + 6 + 4 * k) as u64] =~= b);
    assert(c2.h[n as int + 5] == every_fourth(n + 6, k));
    assert(all_rows(k + 1) =~= all_rows(k) + row_buffers(k));
    assert(q.h =~= table_rows(p.h, k + 1));
    q
}

proof fn row_end(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain) -> (q: Plain)
    requires table_code(fs, bytes, w), row_head(p, w.table, x, 16, r), roomy(p.h, 71),
    ensures walks(fs, bytes, r, 7, q), inside(p, w.table, x, 109, q), q.h == r.h, q.l == r.l, q.used == r.used,
        q.paid == r.paid + 11, q.live() == r.live(),
{
    rows_len(16);
    assert(r.h[p.h.len() as int + 5] == every_fourth(p.h.len() + 6, 16));
    head_length(fs, bytes, r, 0, 16, 109)
}

/// The 16 rounds and the last head.
proof fn row_loop(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain) -> (q: Plain)
    requires table_code(fs, bytes, w), row_head(p, w.table, x, 0, r), roomy(p.h, 71), 0 <= p.depth,
        p.depth + 1 + w.table < 128,
    ensures walks(fs, bytes, r, 1655, q), inside(p, w.table, x, 109, q), q.paid == r.paid + 2971,
        q.used == r.used + 1248, q.live() == p.live() + 1320, q.h == table_rows(p.h, 16), q.l.len() == 9,
        q.l[0] == p.h.len() + 5,
{
    hide(table_code);
    hide(table_rows);
    let inv = |i: nat, s: Plain| row_head(p, w.table, x, i, s);
    let (steps, ticks, more) = (|i: nat| 103nat, |i: nat| 185nat, |i: nat| 78nat);
    assert forall |i: nat, s: Plain| i < 16 && #[trigger] inv(i, s) implies
        segment(fs, bytes, s, steps(i), ticks(i), more(i), |u: Plain| inv(i + 1, u)) by {
        let u = row_round(fs, bytes, w, p, x, s, i);
        assert(inv(i + 1, u));
    }
    let end = |s: Plain| inside(p, w.table, x, 109, s) && s.h == table_rows(p.h, 16) && s.live() == p.live() + 1320
        && s.l.len() == 9 && s.l[0] == p.h.len() + 5;
    assert forall |s: Plain| #[trigger] inv(16, s) implies segment(fs, bytes, s, 7, 11, 0, end) by {
        let u = row_end(fs, bytes, w, p, x, s);
        assert(end(u));
    }
    let q = counted(fs, bytes, inv, steps, ticks, more, 16, 7, 11, 0, end, r);
    sum_same(103, 16);
    sum_same(185, 16);
    sum_same(78, 16);
    q
}

/// The heap while the last text grows. It holds k times " ok".
spec fn table_fill(h: Seq<Seq<u64>>, k: nat) -> Seq<Seq<u64>> {
    (h + list_buffers(h.len())).push(every_fourth(h.len() + 6, 16) + seq![(h.len() + 70) as u64]) + all_rows(16)
        + seq![piece(83, 86), many_ok(k)]
}

/// The head of the second loop before round k.
spec fn fill_head(p: Plain, id: usize, x: Words, k: nat, r: Plain) -> bool {
    &&& inside(p, id, x, 114, r) && r.h == table_fill(p.h, k) && r.live() == p.live() + 1324 + 3 * k
    &&& r.l.len() == 9 && r.l[0] == p.h.len() + 5 && r.l[6] == p.h.len() + 71
}

/// What the second loop reads.
proof fn fill_facts(h: Seq<Seq<u64>>, k: nat)
    requires h.len() + 72 <= u64::MAX,
    ensures ({
            let (n, g) = (h.len() as int, table_fill(h, k));
            &&& g.len() == n + 72 && g[n + 5].len() == 17 && g[n + 5][16] == n + 70 && g[n + 70] == piece(83, 86)
            &&& g[n + 71] == many_ok(k) && many_ok(k).len() == 3 * k
        }),
{
    hide(row_buffers);
    rows_len(16);
    many_len(k);
}

/// The 17th handle, " ok", and the last buffer.
proof fn fill_start(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain) -> (q: Plain)
    requires table_code(fs, bytes, w), inside(p, w.table, x, 109, r), r.h == table_rows(p.h, 16), r.l.len() == 9,
        r.live() == p.live() + 1320, r.l[0] == p.h.len() + 5, roomy(p.h, 71),
    ensures walks(fs, bytes, r, 5, q), fill_head(p, w.table, x, 0, q), q.paid == r.paid + 8, q.used == r.used + 4,
{
    piece_sizes();
    let n = p.h.len();
    let a = (n + 5) as u64;
    let m = r.paid - p.paid;
    rows_len(16);
    assert(r.h[n as int + 5] == every_fourth(n + 6, 16));
    let z = Stretch { fs, bytes, p, id: w.table, x, l: r.l, o: r, b: r, a };
    laid_none(r, a);
    assert(walks(fs, bytes, r, 0, r)) by { reveal_with_fuel(walks, 1); }
    let t = piece(83, 86);
    let c1 = add_handle(z, r, 0, 109, m, seq![], seq![], 0, t);
    let (s, e) = (seq![] + seq![(n + 70) as u64], Seq::<Seq<u64>>::empty().push(t));
    laid_live(r, c1, a, s, e);
    total_pushed(seq![], t);
    let q = buffer_to(fs, bytes, c1, 6);
    walks_on(fs, bytes, r, 3, c1, 2, q);
    assert(every_fourth(n + 6, 16) + s =~= every_fourth(n + 6, 16) + seq![(n + 70) as u64]);
    assert(q.h =~= table_fill(p.h, 0));
    q
}

proof fn fill_round(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain, k: nat) -> (q: Plain)
    requires table_code(fs, bytes, w), fill_head(p, w.table, x, k, r), k < 48, roomy(p.h, 72),
    ensures walks(fs, bytes, r, 12, q), fill_head(p, w.table, x, k + 1, q), q.paid == r.paid + 21,
        q.used == r.used + 3,
{
    piece_sizes();
    let n = p.h.len();
    let (a, b, c) = ((n + 5) as u64, (n + 71) as u64, (n + 70) as u64);
    fill_facts(p.h, k);
    let e1 = Words::Put(b, Box::new(r.x));
    let c1 = head_length(fs, bytes, r, 6, 144, 128);
    let c2 = load(fs, bytes, c1, 6);
    let c3 = load(fs, bytes, c2, 0);
    let c4 = literal(fs, bytes, c3, 16);
    let c5 = read_cell(fs, bytes, c4, a, 16, e1);
    let c6 = write_buffer(fs, bytes, c5, b, c, r.x);
    let q = repeat(fs, bytes, c6, 114);
    grown_live(r, b, piece(83, 86));
    walks_goes(fs, bytes, r, 6, c1, 1, c2);
    walks_goes(fs, bytes, r, 7, c2, 1, c3);
    walks_goes(fs, bytes, r, 8, c3, 1, c4);
    walks_on(fs, bytes, r, 9, c4, 1, c5);
    walks_on(fs, bytes, r, 10, c5, 1, c6);
    walks_goes(fs, bytes, r, 11, c6, 1, q);
    assert(q.h =~= table_fill(p.h, k + 1));
    q
}

/// The end: the last handle, then the result.
proof fn fill_end(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain) -> (q: Plain)
    requires table_code(fs, bytes, w), fill_head(p, w.table, x, 48, r), roomy(p.h, 72),
    ensures walks(fs, bytes, r, 12, q), q == (Plain { h: table_heap(p.h), used: r.used + 1,
            ..gave(p, (p.h.len() + 5) as u64, x, r.paid + 17) }), q.live() == p.live() + 1469,
{
    let n = p.h.len();
    fill_facts(p.h, 48);
    let c1 = head_length(fs, bytes, r, 6, 144, 128);
    let c2 = push_local(fs, bytes, c1, 0, 6);
    let q = last(fs, bytes, c2, 0);
    walks_on(fs, bytes, r, 7, c1, 3, c2);
    walks_goes(fs, bytes, r, 10, c2, 2, q);
    assert(every_fourth(n + 6, 16) + seq![(n + 70) as u64] + seq![(n + 71) as u64]
        =~= every_fourth(n + 6, 16) + seq![(n + 70) as u64, (n + 71) as u64]);
    assert(q.h =~= table_heap(p.h));
    q
}

proof fn fill_loop(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain) -> (q: Plain)
    requires table_code(fs, bytes, w), fill_head(p, w.table, x, 0, r), roomy(p.h, 72),
    ensures walks(fs, bytes, r, 588, q), q == (Plain { h: table_heap(p.h), used: r.used + 145,
            ..gave(p, (p.h.len() + 5) as u64, x, r.paid + 1025) }), q.live() == p.live() + 1469,
{
    hide(table_code);
    hide(table_fill);
    hide(table_heap);
    let inv = |i: nat, s: Plain| fill_head(p, w.table, x, i, s);
    let (steps, ticks, more) = (|i: nat| 12nat, |i: nat| 21nat, |i: nat| 3nat);
    assert forall |i: nat, s: Plain| i < 48 && #[trigger] inv(i, s) implies
        segment(fs, bytes, s, steps(i), ticks(i), more(i), |u: Plain| inv(i + 1, u)) by {
        let u = fill_round(fs, bytes, w, p, x, s, i);
        assert(inv(i + 1, u));
    }
    let end = |s: Plain| s.live() == p.live() + 1469
        && s == (Plain { h: table_heap(p.h), used: s.used, ..gave(p, (p.h.len() + 5) as u64, x, s.paid) });
    assert forall |s: Plain| #[trigger] inv(48, s) implies segment(fs, bytes, s, 12, 17, 1, end) by {
        let u = fill_end(fs, bytes, w, p, x, s);
        assert(end(u));
    }
    let q = counted(fs, bytes, inv, steps, ticks, more, 48, 12, 17, 1, end, r);
    sum_same(12, 48);
    sum_same(21, 48);
    sum_same(3, 48);
    q
}

/// Without a round the first list is empty.
proof fn rows_none(h: Seq<Seq<u64>>)
    ensures (h + list_buffers(h.len())).push(seq![]) == table_rows(h, 0),
{
    hide(list_buffers);
    assert(every_fourth(h.len() + 6, 0) =~= seq![]);
    assert((h + list_buffers(h.len())).push(seq![]) =~= table_rows(h, 0));
}

proof fn table_start(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain) -> (q: Plain)
    requires table_code(fs, bytes, w), calls(fs, p, w.table), roomy(p.h, 72),
    ensures walks(fs, bytes, p, 17, q), row_head(p, w.table, p.x, 0, q), q.paid == p.paid + 26,
        q.used == p.used + 72,
{
    hide(table_rows);
    hide(list_buffers);
    let x = p.x;
    let l = Seq::new(9, |i: int| 0u64);
    assert(top(p.x, 0) == Some((Seq::<u64>::empty(), x)));
    let c0 = enter(fs, bytes, p, x, w.table, seq![], l);
    assert(starts(fs[w.table as int].code@, bytes, 8, 0));
    let q = start_lists(fs, bytes, p, w.table, x, c0, 8, 0);
    rows_none(p.h);
    goes_walks(fs, bytes, p, 1, c0);
    walks_on(fs, bytes, p, 1, c0, 16, q);
    q
}

/// table returns a new buffer with 18 handles.
pub(super) proof fn table_call(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain)
    requires build_code(fs, bytes, w), calls(fs, p, w.table), roomy(p.h, 72),
    ensures stores(fs, bytes, p, p.x, (p.h.len() + 5) as u64, 2265, 4030, table_heap(p.h), 1469),
{
    hide(table_code);
    hide(table_rows);
    hide(table_fill);
    hide(table_heap);
    build_facts(fs, bytes, w);
    let x = p.x;
    let c1 = table_start(fs, bytes, w, p);
    let c2 = row_loop(fs, bytes, w, p, x, c1);
    let c3 = fill_start(fs, bytes, w, p, x, c2);
    let q = fill_loop(fs, bytes, w, p, x, c3);
    walks_on(fs, bytes, p, 17, c1, 1655, c2);
    walks_on(fs, bytes, p, 1672, c2, 5, c3);
    walks_on(fs, bytes, p, 1677, c3, 588, q);
    walks_back(fs, bytes, p, x, (p.h.len() + 5) as u64, 2265, 4030, table_heap(p.h), 1469);
}

// 61 sel_column_tables

/// The bits of round k: the operation, the two address bits and the carry.
pub(super) open spec fn col_kind(k: nat) -> u64 { k as u64 >> 3 }
pub(super) open spec fn col_a(k: nat) -> u64 { bit_value(k as u64, 2) }
pub(super) open spec fn col_b(k: nat) -> u64 { bit_value(k as u64, 1) }
pub(super) open spec fn col_carry(k: nat) -> u64 { k as u64 & 1 }
pub(super) open spec fn col_odd(k: nat) -> u64 { col_a(k) ^ col_b(k) }
/// The result bit and the next carry or borrow.
pub(super) open spec fn col_bit(k: nat) -> u64 { col_odd(k) ^ col_carry(k) }
pub(super) open spec fn col_next(k: nat) -> u64 {
    if col_kind(k) != 0 { ((col_a(k) ^ 1) & col_b(k)) | ((col_odd(k) ^ 1) & col_carry(k)) }
    else { (col_a(k) & col_b(k)) | (col_odd(k) & col_carry(k)) }
}

pub(super) open spec fn col_op(k: nat) -> Seq<u64> { if col_kind(k) != 0 { piece(86, 92) } else { piece(75, 81) } }

/// " ( sum", the round in three digits, then " bad ok )" or " ok bad )".
pub(super) open spec fn sum_text(k: nat) -> Seq<u64> {
    piece(92, 98) + sel_digits(k as u64, 3) + if col_bit(k) != 0 { piece(107, 116) } else { piece(98, 107) }
}

/// " ( sub" or " ( add", the digits, then an argument list.
pub(super) open spec fn sound_text(k: nat) -> Seq<u64> {
    col_op(k) + sel_digits(k as u64, 3) + list_text(2 * col_bit(k) + col_next(k))
}

/// Each round makes four buffers. The second goes to sums, the first to
/// pairs.
pub(super) open spec fn col_buffers(k: nat) -> Seq<Seq<u64>> {
    seq![sound_text(k), sum_text(k), piece(98, 107), piece(107, 116)]
}

pub(super) open spec fn all_cols(k: nat) -> Seq<Seq<u64>>
    decreases k,
{
    if k == 0 { seq![] } else { all_cols((k - 1) as nat) + col_buffers((k - 1) as nat) }
}

pub(super) open spec fn col_flag(k: nat) -> u64 { (col_bit(k) << 1) | col_next(k) }

pub(super) open spec fn col_flags(k: nat) -> Seq<u64> { Seq::new(k, |i: int| col_flag(i as nat)) }

/// The digits buffer holds the digits of the last round.
pub(super) open spec fn col_digits(k: nat) -> Seq<u64> {
    if k == 0 { seq![] } else { sel_digits((k - 1) as u64, 3) }
}

/// The three lists after k rounds. Each has gained k words.
pub(super) open spec fn col_lists(h: Seq<Seq<u64>>, sums: u64, pairs: u64, flags: u64, k: nat) -> Seq<Seq<u64>> {
    h.update(sums as int, h[sums as int] + every_fourth(h.len() + 7, k))
        .update(pairs as int, h[pairs as int] + every_fourth(h.len() + 6, k))
        .update(flags as int, h[flags as int] + col_flags(k))
}

/// The heap after k rounds.
pub(super) open spec fn col_heap(h: Seq<Seq<u64>>, sums: u64, pairs: u64, flags: u64, k: nat) -> Seq<Seq<u64>> {
    (col_lists(h, sums, pairs, flags, k) + list_buffers(h.len())).push(col_digits(k)) + all_cols(k)
}

/// Three separate lists. Handles go to the first two, so these two are no
/// streams.
pub(super) open spec fn col_targets(h: Seq<Seq<u64>>, sums: u64, pairs: u64, flags: u64) -> bool {
    &&& held(h, sums) && held(h, pairs) && held(h, flags) && sums != pairs && sums != flags && pairs != flags
    &&& !stream(sums) && !stream(pairs)
}

proof fn cols_len(k: nat)
    ensures all_cols(k).len() == 4 * k,
    decreases k,
{
    hide(sum_text);
    hide(sound_text);
    if k > 0 { cols_len((k - 1) as nat); }
}

/// Buffer j of round i, for callers that read one text.
pub(super) proof fn cols_at(k: nat, i: nat, j: int)
    requires i < k, 0 <= j < 4,
    ensures all_cols(k)[4 * i + j] == col_buffers(i)[j], all_cols(k).len() == 4 * k,
    decreases k,
{
    hide(sum_text);
    hide(sound_text);
    cols_len(k);
    cols_len((k - 1) as nat);
    if i + 1 < k { cols_at((k - 1) as nat, i, j); }
}

proof fn col_facts(k: nat)
    requires k < 16,
    ensures col_kind(k) <= 1, col_kind(k) != 0 <==> k >= 8, col_a(k) <= 1, col_b(k) <= 1, col_carry(k) <= 1,
        col_odd(k) <= 1, col_bit(k) <= 1, col_next(k) <= 1, col_flag(k) <= 3,
{
    let v = k as u64;
    assert(v >> 3 <= 1 && (v >> 3 != 0 <==> v >= 8)) by (bit_vector) requires v < 16;
    assert((v >> 2) & 1 <= 1 && (v >> 1) & 1 <= 1 && v & 1 <= 1) by (bit_vector);
    let (a, b, c) = (col_a(k), col_b(k), col_carry(k));
    assert(a ^ b <= 1) by (bit_vector) requires a <= 1, b <= 1;
    let o = col_odd(k);
    assert(o ^ c <= 1) by (bit_vector) requires o <= 1, c <= 1;
    assert(((a ^ 1) & b) | ((o ^ 1) & c) <= 1 && (a & b) | (o & c) <= 1) by (bit_vector) requires b <= 1, c <= 1;
    let (s, t) = (col_bit(k), col_next(k));
    assert((s << 1) | t <= 3) by (bit_vector) requires s <= 1, t <= 1;
}

/// The locals after the bits of round k are known.
spec fn col_locals(l: Seq<u64>, k: nat) -> bool {
    &&& l.len() == 15 && l[3] == k && l[4] == col_kind(k) && l[5] == col_a(k) && l[6] == col_b(k)
    &&& l[7] == col_carry(k) && l[8] == col_odd(k) && l[9] == col_bit(k)
}

/// The locals that hold handles stay the same in a round.
spec fn same_ends(l: Seq<u64>, m: Seq<u64>) -> bool {
    m.len() == l.len() == 15 && m[0] == l[0] && m[1] == l[1] && m[2] == l[2] && m[3] == l[3] && m[11] == l[11]
        && m[14] == l[14]
}

/// The loop head and the bits of the round.
proof fn col_bits(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 16, deep(r), k < 16, r.l.len() == 15,
        r.l[3] == k,
    ensures walks(fs, bytes, r, 41, q), q == moved(r, 31, r.x, q.l, 68), same_ends(r.l, q.l), col_locals(q.l, k),
{
    let c0 = head_literal(fs, bytes, r, 3, 16, 124);
    let c1 = local_to(fs, bytes, c0, 3, 3, 6, 4);
    let c2 = local_bit(fs, bytes, c1, 3, 2, w.bit, 5);
    let c3 = local_bit(fs, bytes, c2, 3, 1, w.bit, 6);
    let c4 = local_to(fs, bytes, c3, 3, 1, 7, 7);
    let c5 = locals_to(fs, bytes, c4, 5, 6, 9, 8);
    let q = locals_to(fs, bytes, c5, 8, 7, 9, 9);
    goes_walks(fs, bytes, r, 5, c0);
    walks_on(fs, bytes, r, 5, c0, 4, c1);
    walks_on(fs, bytes, r, 9, c1, 10, c2);
    walks_on(fs, bytes, r, 19, c2, 10, c3);
    walks_on(fs, bytes, r, 29, c3, 4, c4);
    walks_on(fs, bytes, r, 33, c4, 4, c5);
    walks_on(fs, bytes, r, 37, c5, 4, q);
    q
}

/// a 1 xor b meet odd 1 xor carry meet or >next
proof fn col_borrow(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 49, col_locals(r.l, k), col_kind(k) != 0,
    ensures walks(fs, bytes, r, 12, q), q == moved(r, 12, r.x, r.l.update(10, col_next(k)), 27),
{
    let (a, b, o, c) = (col_a(k), col_b(k), col_odd(k), col_carry(k));
    let u = (a ^ 1) & b;
    let x1 = Words::Put(u, Box::new(r.x));
    let c1 = binary_by(fs, bytes, r, 5, 1, 9);
    let c2 = load(fs, bytes, c1, 6);
    let c3 = combine(fs, bytes, c2, 7, a ^ 1, b, r.x);
    let c4 = binary_by(fs, bytes, c3, 8, 1, 9);
    let c5 = load(fs, bytes, c4, 7);
    let c6 = combine(fs, bytes, c5, 7, o ^ 1, c, x1);
    let c7 = combine(fs, bytes, c6, 8, u, (o ^ 1) & c, r.x);
    let q = store(fs, bytes, c7, 10, col_next(k), r.x);
    goes_walks(fs, bytes, r, 3, c1);
    walks_goes(fs, bytes, r, 3, c1, 1, c2);
    walks_goes(fs, bytes, r, 4, c2, 1, c3);
    walks_goes(fs, bytes, r, 5, c3, 3, c4);
    walks_goes(fs, bytes, r, 8, c4, 1, c5);
    walks_goes(fs, bytes, r, 9, c5, 1, c6);
    walks_goes(fs, bytes, r, 10, c6, 1, c7);
    walks_goes(fs, bytes, r, 11, c7, 1, q);
    q
}

/// a b meet odd carry meet or >next
proof fn col_carried(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 64, col_locals(r.l, k), col_kind(k) == 0,
    ensures walks(fs, bytes, r, 8, q), q == moved(r, 8, r.x, r.l.update(10, col_next(k)), 17),
{
    let (a, b, o, c) = (col_a(k), col_b(k), col_odd(k), col_carry(k));
    let c1 = binary_of(fs, bytes, r, 5, 6, 7);
    let c2 = binary_of(fs, bytes, c1, 8, 7, 7);
    let c3 = combine(fs, bytes, c2, 8, a & b, o & c, r.x);
    let q = store(fs, bytes, c3, 10, col_next(k), r.x);
    goes_walks(fs, bytes, r, 3, c1);
    walks_goes(fs, bytes, r, 3, c1, 3, c2);
    walks_goes(fs, bytes, r, 6, c2, 1, c3);
    walks_goes(fs, bytes, r, 7, c3, 1, q);
    q
}

spec fn next_steps(k: nat) -> nat { if k < 8 { 13 } else { 17 } }
spec fn next_ticks(k: nat) -> nat { if k < 8 { 21 } else { 31 } }

/// Both ways of the branch: the next carry and the name of the operation.
proof fn col_choice(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 47, col_locals(r.l, k), k < 16,
    ensures walks(fs, bytes, r, next_steps(k), q), q.live() == r.live() + 6,
        q == (Plain { h: r.h.push(col_op(k)), used: r.used + 6, ..moved(r, 28, r.x,
            r.l.update(10, col_next(k)).update(13, r.h.len() as u64), next_ticks(k) as int) }),
{
    piece_sizes();
    col_facts(k);
    let v = col_kind(k);
    let c1 = load(fs, bytes, r, 4);
    let c2 = branch(fs, bytes, c1, 64, v, r.x);
    goes_walks(fs, bytes, r, 1, c1);
    walks_goes(fs, bytes, r, 1, c1, 1, c2);
    if v != 0 {
        let c3 = col_borrow(fs, bytes, w, c2, k);
        let c4 = text_to(fs, bytes, c3, piece(86, 92), 13);
        let q = Plain { pc: 75, ..c4 };
        assert(at(fs, c4, 0) == Kind::Else(75));
        assert(super::leaf_scalars::goes(fs, bytes, c4, 1, q)) by { reveal_with_fuel(super::leaf_scalars::goes, 2); }
        walks_on(fs, bytes, r, 2, c2, 12, c3);
        walks_on(fs, bytes, r, 14, c3, 2, c4);
        walks_goes(fs, bytes, r, 16, c4, 1, q);
        q
    } else {
        let c3 = col_carried(fs, bytes, w, c2, k);
        let c4 = text_to(fs, bytes, c3, piece(75, 81), 13);
        let q = close(fs, bytes, c4);
        walks_on(fs, bytes, r, 2, c2, 8, c3);
        walks_on(fs, bytes, r, 10, c3, 2, c4);
        walks_goes(fs, bytes, r, 12, c4, 1, q);
        q
    }
}

/// digits 0 cut, digits round 3 sel_digits drop: the old digits leave the
/// buffer, so the live size changes by the difference.
proof fn col_count(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 75, deep(r), r.l.len() == 15, r.l[3] == k,
        k < 16, held(r.h, r.l[11]),
    ensures walks(fs, bytes, r, 85, q), q.live() == r.live() + 3 - r.h[r.l[11] as int].len(),
        q == (Plain { h: r.h.update(r.l[11] as int, sel_digits(k as u64, 3)), used: r.used + 3,
            ..moved(r, 8, r.x, r.l, 139) }),
{
    let d = r.l[11];
    let t = sel_digits(k as u64, 3);
    let x1 = Words::Put(d, Box::new(r.x));
    let c1 = load(fs, bytes, r, 11);
    let c2 = literal(fs, bytes, c1, 0);
    let c3 = cut_buffer(fs, bytes, c2, d, 0, r.x);
    assert(c3.h[d as int] =~= seq![]);
    let c4 = load(fs, bytes, c3, 11);
    let c5 = load(fs, bytes, c4, 3);
    let c6 = literal(fs, bytes, c5, 3);
    digits_call(fs, bytes, w.digits, w.bit, c6, r.x, d, k as u64, 3);
    let h = c6.h.update(d as int, c6.h[d as int] + t);
    stores_walks(fs, bytes, c6, r.x, 0, 78, 129, h, 3);
    let c7 = Plain { h, used: c6.used + 3, ..gave(c6, 0, r.x, c6.paid + 129) };
    let q = drop_word(fs, bytes, c7, 0, r.x);
    goes_walks(fs, bytes, r, 1, c1);
    walks_goes(fs, bytes, r, 1, c1, 1, c2);
    walks_on(fs, bytes, r, 2, c2, 1, c3);
    walks_goes(fs, bytes, r, 3, c3, 1, c4);
    walks_goes(fs, bytes, r, 4, c4, 1, c5);
    walks_goes(fs, bytes, r, 5, c5, 1, c6);
    walks_on(fs, bytes, r, 6, c6, 78, c7);
    walks_on(fs, bytes, r, 84, c7, 1, q);
    assert(seq![] + t =~= t);
    assert(h =~= r.h.update(d as int, t));
    q
}

/// sum bit two texts sel_pair drop: the verdict on the result bit.
proof fn col_verdict(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 88, deep(r), r.l.len() == 15,
        r.l[9] == col_bit(k), held(r.h, r.l[12]), !stream(r.l[12]), roomy(r.h, 2),
    ensures walks(fs, bytes, r, 14, q), q.live() == r.live() + 27, q.used == r.used + 27, ({
            let (a, t0, t1) = (r.l[12] as int, piece(98, 107), piece(107, 116));
            &&& q.h == r.h.update(a, r.h[a] + if col_bit(k) != 0 { t1 } else { t0 }).push(t0).push(t1)
            &&& q == (Plain { h: q.h, used: q.used, ..moved(r, 6, r.x, r.l, 18) })
        }),
{
    piece_sizes();
    let n = r.h.len();
    let (a, y, z) = (r.l[12], n as u64, (n + 1) as u64);
    let (t0, t1) = (piece(98, 107), piece(107, 116));
    let v = col_bit(k);
    let c1 = load(fs, bytes, r, 12);
    let c2 = load(fs, bytes, c1, 9);
    let (u0, v0) = match at(fs, c2, 0) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let c3 = place_text(fs, bytes, c2, u0, v0);
    let (u1, v1) = match at(fs, c3, 0) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let c4 = place_text(fs, bytes, c3, u1, v1);
    made_live(c2, t0, 1);
    made_live(c3, t1, 1);
    let s = if v != 0 { t1 } else { t0 };
    assert(c4.h[pair_choice(v, y, z) as int] == s);
    choice_call(fs, bytes, w.pair, c4, r.x, a, v, y, z);
    let h = c4.h.update(a as int, c4.h[a as int] + s);
    stores_walks(fs, bytes, c4, r.x, 0, 9, 12, h, 9);
    let c5 = Plain { h, used: c4.used + 9, ..gave(c4, 0, r.x, c4.paid + 12) };
    let q = drop_word(fs, bytes, c5, 0, r.x);
    goes_walks(fs, bytes, r, 1, c1);
    walks_goes(fs, bytes, r, 1, c1, 1, c2);
    walks_on(fs, bytes, r, 2, c2, 1, c3);
    walks_on(fs, bytes, r, 3, c3, 1, c4);
    walks_on(fs, bytes, r, 4, c4, 9, c5);
    walks_on(fs, bytes, r, 13, c5, 1, q);
    assert(h =~= r.h.update(a as int, r.h[a as int] + s).push(t0).push(t1));
    q
}

/// The text for sums: a constant, the digits and one of two constants.
proof fn col_sum(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 83, deep(r), col_locals(r.l, k), k < 16,
        held(r.h, r.l[11]), !stream(r.l[11]), r.h[r.l[11] as int] == sel_digits(k as u64, 3), roomy(r.h, 3),
    ensures walks(fs, bytes, r, 19, q), q.live() == r.live() + 36,
        q == (Plain { h: r.h + seq![sum_text(k), piece(98, 107), piece(107, 116)], used: r.used + 36,
            ..moved(r, 11, r.x, r.l.update(12, r.h.len() as u64), 25) }),
{
    piece_sizes();
    let c1 = text_to(fs, bytes, r, piece(92, 98), 12);
    let c2 = join_local(fs, bytes, c1, 12, 11);
    let q = col_verdict(fs, bytes, w, c2, k);
    walks_on(fs, bytes, r, 2, c1, 3, c2);
    walks_on(fs, bytes, r, 5, c2, 14, q);
    assert(q.h =~= r.h + seq![sum_text(k), piece(98, 107), piece(107, 116)]);
    q
}

/// args bit 2 mul next add get: the argument list of the round.
proof fn col_pick(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat, a: u64, x: Words) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 98, r.l.len() == 15, k < 16,
        r.l[9] == col_bit(k), r.l[10] == col_next(k), held(r.h, r.l[14]), r.l[14] < u64::MAX - 5,
        r.h[r.l[14] as int] == list_handles(r.l[14] as nat),
    ensures walks(fs, bytes, r, 7, q), q == moved(r, 7,
        Words::Put((r.l[14] + 1 + 2 * col_bit(k) + col_next(k)) as u64, Box::new(r.x)), r.l, 16),
{
    col_facts(k);
    let (v, t) = (col_bit(k), col_next(k));
    let x1 = Words::Put(r.l[14], Box::new(r.x));
    let c1 = load(fs, bytes, r, 14);
    let c2 = binary_by(fs, bytes, c1, 9, 2, 2);
    let c3 = load(fs, bytes, c2, 10);
    let c4 = combine(fs, bytes, c3, 0, (2 * v) as u64, t, x1);
    let q = read_cell(fs, bytes, c4, r.l[14], (2 * v + t) as u64, r.x);
    goes_walks(fs, bytes, r, 1, c1);
    walks_goes(fs, bytes, r, 1, c1, 3, c2);
    walks_goes(fs, bytes, r, 4, c2, 1, c3);
    walks_goes(fs, bytes, r, 5, c3, 1, c4);
    walks_on(fs, bytes, r, 6, c4, 1, q);
    q
}

/// The text for pairs gets the digits and the argument list.
proof fn col_sound(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 94, r.l.len() == 15, k < 16,
        r.l[9] == col_bit(k), r.l[10] == col_next(k), held(r.h, r.l[14]), 5 < r.l[14] < u64::MAX - 5,
        r.h[r.l[14] as int] == list_handles(r.l[14] as nat), held(r.h, r.l[11]), !stream(r.l[11]),
        r.h[r.l[11] as int] == sel_digits(k as u64, 3), held(r.h, r.l[13]), r.l[13] > r.l[14] + 5,
        r.h[r.l[13] as int] == col_op(k), r.l[11] != r.l[13],
        r.h[r.l[14] + 1 + 2 * col_bit(k) + col_next(k)] == list_text(2 * col_bit(k) + col_next(k)),
    ensures walks(fs, bytes, r, 12, q), q.live() == r.live() + 20,
        q == (Plain { h: r.h.update(r.l[13] as int, sound_text(k)), used: r.used + 20,
            ..moved(r, 12, r.x, r.l, 25) }),
{
    piece_sizes();
    col_facts(k);
    let a = r.l[13];
    let b = (r.l[14] + 1 + 2 * col_bit(k) + col_next(k)) as u64;
    let c1 = join_local(fs, bytes, r, 13, 11);
    let c2 = load(fs, bytes, c1, 13);
    let c3 = col_pick(fs, bytes, w, c2, k, a, r.x);
    let q = write_buffer(fs, bytes, c3, a, b, r.x);
    grown_live(c1, a, c1.h[b as int]);
    walks_goes(fs, bytes, r, 3, c1, 1, c2);
    walks_on(fs, bytes, r, 4, c2, 7, c3);
    walks_on(fs, bytes, r, 11, c3, 1, q);
    assert(q.h =~= r.h.update(a as int, sound_text(k)));
    q
}

/// flags bit 1 shl next or push
proof fn col_mark(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 112, r.l.len() == 15, k < 16,
        r.l[9] == col_bit(k), r.l[10] == col_next(k), held(r.h, r.l[2]),
    ensures walks(fs, bytes, r, 7, q), q.live() == r.live() + 1,
        q == moved(grown(r, r.l[2], seq![col_flag(k)]), 7, r.x, r.l, 15),
{
    col_facts(k);
    let x1 = Words::Put(r.l[2], Box::new(r.x));
    let c1 = load(fs, bytes, r, 2);
    let c2 = binary_by(fs, bytes, c1, 9, 1, 5);
    let c3 = load(fs, bytes, c2, 10);
    let c4 = combine(fs, bytes, c3, 8, col_bit(k) << 1, col_next(k), x1);
    let q = write_word(fs, bytes, c4, r.l[2], col_flag(k), r.x);
    grown_live(r, r.l[2], seq![col_flag(k)]);
    goes_walks(fs, bytes, r, 1, c1);
    walks_goes(fs, bytes, r, 1, c1, 3, c2);
    walks_goes(fs, bytes, r, 4, c2, 1, c3);
    walks_goes(fs, bytes, r, 5, c3, 1, c4);
    walks_on(fs, bytes, r, 6, c4, 1, q);
    q
}

/// The three lists gain one word each, and the counter goes on.
proof fn col_gain(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 106, r.l.len() == 15, k < 16, r.l[3] == k,
        r.l[9] == col_bit(k), r.l[10] == col_next(k), col_targets(r.h, r.l[0], r.l[1], r.l[2]),
    ensures walks(fs, bytes, r, 18, q), q.live() == r.live() + 3,
        q == (Plain { h: r.h.update(r.l[0] as int, r.h[r.l[0] as int] + seq![r.l[12]])
                .update(r.l[1] as int, r.h[r.l[1] as int] + seq![r.l[13]])
                .update(r.l[2] as int, r.h[r.l[2] as int] + seq![col_flag(k)]), used: r.used + 3, pc: 16,
            ..moved(r, 0, r.x, r.l.update(3, (k + 1) as u64), 32) }),
{
    let c1 = push_local(fs, bytes, r, 0, 12);
    let c2 = push_local(fs, bytes, c1, 1, 13);
    let c3 = col_mark(fs, bytes, w, c2, k);
    let c4 = local_to(fs, bytes, c3, 3, 1, 0, 3);
    let q = repeat(fs, bytes, c4, 16);
    walks_on(fs, bytes, r, 3, c1, 3, c2);
    walks_on(fs, bytes, r, 6, c2, 7, c3);
    walks_on(fs, bytes, r, 13, c3, 4, c4);
    walks_goes(fs, bytes, r, 17, c4, 1, q);
    q
}

/// The head of the loop before round k. The first cut removes nothing, and
/// every later one removes three cells.
spec fn col_head(p: Plain, id: usize, x: Words, sums: u64, pairs: u64, flags: u64, k: nat, r: Plain) -> bool {
    &&& inside(p, id, x, 16, r) && r.h == col_heap(p.h, sums, pairs, flags, k)
    &&& r.live() == p.live() + 72 + 65 * k + col_digits(k).len()
    &&& r.l.len() == 15 && r.l[0] == sums && r.l[1] == pairs && r.l[2] == flags && r.l[3] == k
    &&& r.l[11] == p.h.len() + 5 && r.l[14] == p.h.len()
}

/// The buffers that a round reads.
proof fn col_reads(h: Seq<Seq<u64>>, sums: u64, pairs: u64, flags: u64, k: nat)
    requires col_targets(h, sums, pairs, flags), k <= 16,
    ensures ({
            let (n, g) = (h.len() as int, col_heap(h, sums, pairs, flags, k));
            &&& g.len() == n + 6 + 4 * k && g[n] == list_handles(h.len()) && g[n + 5] == col_digits(k)
            &&& g[n + 1] == list_text(0) && g[n + 2] == list_text(1) && g[n + 3] == list_text(2)
            &&& g[n + 4] == list_text(3) && col_targets(g, sums, pairs, flags)
            &&& g[sums as int] == h[sums as int] + every_fourth(h.len() + 7, k)
            &&& g[pairs as int] == h[pairs as int] + every_fourth(h.len() + 6, k)
            &&& g[flags as int] == h[flags as int] + col_flags(k)
        }),
{
    hide(col_buffers);
    hide(col_digits);
    cols_len(k);
}

/// The heap of the next round from the heap of this one.
proof fn col_next_heap(h: Seq<Seq<u64>>, sums: u64, pairs: u64, flags: u64, k: nat, g: Seq<Seq<u64>>)
    requires col_targets(h, sums, pairs, flags), k < 16, ({
            let c = col_heap(h, sums, pairs, flags, k);
            g == (c.update(h.len() as int + 5, sel_digits(k as u64, 3)) + col_buffers(k))
                .update(sums as int, c[sums as int] + seq![(h.len() + 7 + 4 * k) as u64])
                .update(pairs as int, c[pairs as int] + seq![(h.len() + 6 + 4 * k) as u64])
                .update(flags as int, c[flags as int] + seq![col_flag(k)])
        }),
    ensures g == col_heap(h, sums, pairs, flags, k + 1),
{
    hide(sum_text);
    hide(sound_text);
    hide(list_text);
    hide(col_flag);
    let n = h.len();
    col_reads(h, sums, pairs, flags, k);
    col_reads(h, sums, pairs, flags, k + 1);
    cols_len(k);
    let (u, v, f) = (every_fourth(n + 7, k), every_fourth(n + 6, k), col_flags(k));
    assert(h[sums as int] + u + seq![(n + 7 + 4 * k) as u64] =~= h[sums as int] + every_fourth(n + 7, k + 1));
    assert(h[pairs as int] + v + seq![(n + 6 + 4 * k) as u64] =~= h[pairs as int] + every_fourth(n + 6, k + 1));
    assert(h[flags as int] + f + seq![col_flag(k)] =~= h[flags as int] + col_flags(k + 1));
    assert(all_cols(k + 1) == all_cols(k) + col_buffers(k));
    assert(g =~= col_heap(h, sums, pairs, flags, k + 1));
}

spec fn col_steps(k: nat) -> nat { 175 + next_steps(k) }
spec fn col_ticks(k: nat) -> nat { 289 + next_ticks(k) }

/// The two texts of a round, from the bits to the lists.
proof fn col_texts(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), r.id == w.columns, r.pc == 47, deep(r), col_locals(r.l, k), k < 16,
        roomy(r.h, 4), 5 < r.l[14], r.l[14] + 6 <= r.h.len(), r.l[11] == r.l[14] + 5,
        r.h[r.l[14] as int] == list_handles(r.l[14] as nat),
        r.h[r.l[14] + 1] == list_text(0), r.h[r.l[14] + 2] == list_text(1), r.h[r.l[14] + 3] == list_text(2),
        r.h[r.l[14] + 4] == list_text(3),
    ensures walks(fs, bytes, r, 116 + next_steps(k), q), q.l.len() == 15, same_ends(r.l, q.l),
        q.l[9] == col_bit(k), q.l[10] == col_next(k), q.l[12] == r.h.len() + 1, q.l[13] == r.h.len(),
        q.live() == r.live() + 65 - r.h[r.l[11] as int].len(),
        q == (Plain { h: r.h.update(r.l[11] as int, sel_digits(k as u64, 3)) + col_buffers(k), used: r.used + 65,
            ..moved(r, 59, r.x, q.l, 189 + next_ticks(k) as int) }),
{
    col_facts(k);
    let n = r.h.len();
    let (d, g) = (r.l[11], sel_digits(k as u64, 3));
    let (t0, t1) = (piece(98, 107), piece(107, 116));
    let c1 = col_choice(fs, bytes, w, r, k);
    let c2 = col_count(fs, bytes, w, c1, k);
    let c3 = col_sum(fs, bytes, w, c2, k);
    assert(c3.h =~= r.h.update(d as int, g) + seq![col_op(k), sum_text(k), t0, t1]);
    let q = col_sound(fs, bytes, w, c3, k);
    walks_on(fs, bytes, r, next_steps(k), c1, 85, c2);
    walks_on(fs, bytes, r, next_steps(k) + 85, c2, 19, c3);
    walks_on(fs, bytes, r, next_steps(k) + 104, c3, 12, q);
    assert(q.h =~= r.h.update(d as int, g) + col_buffers(k));
    q
}

proof fn col_round(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, sums: u64, pairs: u64,
    flags: u64, r: Plain, k: nat) -> (q: Plain)
    requires columns_code(fs, bytes, w), col_head(p, w.columns, x, sums, pairs, flags, k, r), k < 16,
        col_targets(p.h, sums, pairs, flags), roomy(p.h, 70), 0 <= p.depth, p.depth + 1 + w.columns < 128,
    ensures walks(fs, bytes, r, col_steps(k), q), col_head(p, w.columns, x, sums, pairs, flags, k + 1, q),
        q.paid == r.paid + col_ticks(k), q.used == r.used + 68,
{
    let n = p.h.len();
    col_reads(p.h, sums, pairs, flags, k);
    let c1 = col_bits(fs, bytes, w, r, k);
    let c2 = col_texts(fs, bytes, w, c1, k);
    let q = col_gain(fs, bytes, w, c2, k);
    walks_on(fs, bytes, r, 41, c1, 116 + next_steps(k), c2);
    walks_on(fs, bytes, r, 157 + next_steps(k), c2, 18, q);
    assert(c2.h[sums as int] == r.h[sums as int] && c2.h[pairs as int] == r.h[pairs as int]
        && c2.h[flags as int] == r.h[flags as int]);
    col_next_heap(p.h, sums, pairs, flags, k, q.h);
    q
}

proof fn col_sums()
    ensures sum(|i: nat| col_steps(i), 16) == 3040, sum(|i: nat| col_ticks(i), 16) == 5040,
{
    reveal_with_fuel(sum, 17);
}

proof fn col_end(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, r: Plain) -> (q: Plain)
    requires columns_code(fs, bytes, w), inside(p, w.columns, x, 16, r), r.l.len() == 15, r.l[3] == 16,
    ensures walks(fs, bytes, r, 8, q), q == (Plain { h: r.h, used: r.used, ..gave(p, 0, x, r.paid + 9) }),
{
    let c1 = head_literal(fs, bytes, r, 3, 16, 124);
    let c2 = literal(fs, bytes, c1, 0);
    let q = result(fs, bytes, c2, 0);
    goes_walks(fs, bytes, r, 6, c1);
    walks_goes(fs, bytes, r, 6, c1, 1, c2);
    walks_goes(fs, bytes, r, 7, c2, 1, q);
    q
}

/// The 16 rounds, the last head and the result 0.
proof fn col_loop(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, sums: u64, pairs: u64,
    flags: u64, r: Plain) -> (q: Plain)
    requires columns_code(fs, bytes, w), col_head(p, w.columns, x, sums, pairs, flags, 0, r),
        col_targets(p.h, sums, pairs, flags), roomy(p.h, 70), 0 <= p.depth, p.depth + 1 + w.columns < 128,
    ensures walks(fs, bytes, r, 3048, q), q.live() == p.live() + 1115,
        q == (Plain { h: col_heap(p.h, sums, pairs, flags, 16), used: r.used + 1088,
            ..gave(p, 0, x, r.paid + 5049) }),
{
    hide(columns_code);
    hide(col_heap);
    hide(col_targets);
    hide(col_steps);
    hide(col_ticks);
    let inv = |i: nat, s: Plain| col_head(p, w.columns, x, sums, pairs, flags, i, s);
    let (steps, ticks, more) = (|i: nat| col_steps(i), |i: nat| col_ticks(i), |i: nat| 68nat);
    assert forall |i: nat, s: Plain| i < 16 && #[trigger] inv(i, s) implies
        segment(fs, bytes, s, steps(i), ticks(i), more(i), |u: Plain| inv(i + 1, u)) by {
        let u = col_round(fs, bytes, w, p, x, sums, pairs, flags, s, i);
        assert(inv(i + 1, u));
    }
    let end = |s: Plain| s.live() == p.live() + 1115
        && s == (Plain { h: col_heap(p.h, sums, pairs, flags, 16), used: s.used, ..gave(p, 0, x, s.paid) });
    assert forall |s: Plain| #[trigger] inv(16, s) implies segment(fs, bytes, s, 8, 9, 0, end) by {
        let u = col_end(fs, bytes, w, p, x, s);
        assert(end(u));
    }
    let q = counted(fs, bytes, inv, steps, ticks, more, 16, 8, 9, 0, end, r);
    col_sums();
    sum_same(68, 16);
    q
}

pub(super) open spec fn three(a: u64, b: u64, c: u64, x: Words) -> Words {
    Words::Put(c, Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(x))))))
}

/// Without a round the lists are the ones of the call.
proof fn cols_none(h: Seq<Seq<u64>>, sums: u64, pairs: u64, flags: u64)
    requires col_targets(h, sums, pairs, flags),
    ensures (h + list_buffers(h.len())).push(seq![]) == col_heap(h, sums, pairs, flags, 0),
{
    hide(list_buffers);
    assert(h[sums as int] + every_fourth(h.len() + 7, 0) =~= h[sums as int]);
    assert(h[pairs as int] + every_fourth(h.len() + 6, 0) =~= h[pairs as int]);
    assert(h[flags as int] + col_flags(0) =~= h[flags as int]);
    assert(col_lists(h, sums, pairs, flags, 0) =~= h);
    assert((h + list_buffers(h.len())).push(seq![]) =~= col_heap(h, sums, pairs, flags, 0));
}

proof fn cols_start(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, sums: u64, pairs: u64,
    flags: u64) -> (q: Plain)
    requires columns_code(fs, bytes, w), calls(fs, p, w.columns), p.x == three(sums, pairs, flags, x),
        col_targets(p.h, sums, pairs, flags), roomy(p.h, 70),
    ensures walks(fs, bytes, p, 17, q), col_head(p, w.columns, x, sums, pairs, flags, 0, q), q.paid == p.paid + 29,
        q.used == p.used + 72,
{
    hide(col_heap);
    hide(list_buffers);
    let a = seq![sums, pairs, flags];
    let l = Seq::new(15, |i: int| if i < 3 { a[i] } else { 0u64 });
    assert(top(p.x, 3) == Some((a, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= a);
    }
    let c0 = enter(fs, bytes, p, x, w.columns, a, l);
    assert(starts(fs[w.columns as int].code@, bytes, 14, 11));
    let q = start_lists(fs, bytes, p, w.columns, x, c0, 14, 11);
    cols_none(p.h, sums, pairs, flags);
    goes_walks(fs, bytes, p, 1, c0);
    walks_on(fs, bytes, p, 1, c0, 16, q);
    q
}

/// sel_column_tables returns 0. Each of the three lists gains 16 words:
/// sums the handles n + 7 + 4 i, pairs the handles n + 6 + 4 i, and flags
/// the words col_flag(i), where n is the number of buffers at the call.
pub(super) proof fn columns_call(fs: Seq<Function>, bytes: Seq<u8>, w: Builds, p: Plain, x: Words, sums: u64,
    pairs: u64, flags: u64)
    requires build_code(fs, bytes, w), calls(fs, p, w.columns), p.x == three(sums, pairs, flags, x),
        col_targets(p.h, sums, pairs, flags), roomy(p.h, 70),
    ensures reshapes(fs, bytes, p, x, 0, 3065, 5078, col_heap(p.h, sums, pairs, flags, 16), 1160, 1115),
{
    hide(columns_code);
    hide(col_heap);
    build_facts(fs, bytes, w);
    let c1 = cols_start(fs, bytes, w, p, x, sums, pairs, flags);
    let q = col_loop(fs, bytes, w, p, x, sums, pairs, flags, c1);
    walks_on(fs, bytes, p, 17, c1, 3048, q);
    reshapes_back(fs, bytes, p, x, 0, 3065, 5078, col_heap(p.h, sums, pairs, flags, 16), 1160, 1115);
}
}
