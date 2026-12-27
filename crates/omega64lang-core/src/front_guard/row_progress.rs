//! parse_row on every list of fields. It appends one row, or it stops at
//! one named instruction with one message. The text decides which.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::row_code::*;
use super::helper_progress::*;
use super::number_progress::*;
use super::layout_progress::*;
use super::slot_progress::*;
use super::replay_link::*;
use crate::business_graph::row_domain;
use crate::business_input::{front_id, lookup_agrees};
use crate::{numeral, operand_prefix};

verus! {
/// A stop of the parser: the function, the instruction and the message.
pub(super) struct Refusal { pub id: usize, pub pc: int, pub text: Seq<u8> }

pub(super) open spec fn slot_stop(w: Parser, r: Row, k: int) -> Option<Refusal> {
    match slot_outcome(w, r, k) {
        Ok(_) => None,
        Err((id, pc)) => Some(Refusal { id, pc, text: slot_text(k as u64, r.line) }),
    }
}

pub(super) open spec fn slots_read(w: Parser, r: Row) -> Seq<Slot> {
    Seq::new(3, |k: int| slot_outcome(w, r, k)->Ok_0)
}

/// The eleven words of a complete row.
pub(super) open spec fn row_cells(r: Row, s: Seq<Slot>, view: u64) -> Seq<u64> {
    seq![r.op, marks(s), s[0].raw, s[1].raw, s[2].raw, s[0].value, s[1].value, s[2].value,
        row_value(r.op, s[0].value, s[1].value, s[2].value), view, r.line]
}

/// What parse_row does with a list of fields, in the order of its checks.
pub(super) open spec fn row_outcome(w: Parser, r: Row) -> Result<Seq<u64>, Refusal> {
    let s = slots_read(w, r);
    if r.base.len() == 45056 { Err(Refusal { id: w.row, pc: 10, text: located(ROW_LIMIT@, r.line) }) }
    else if r.op == 0 { Err(Refusal { id: w.row, pc: 25, text: located(UNKNOWN@, r.line) }) }
    else if slot_stop(w, r, 0) is Some { Err(slot_stop(w, r, 0)->Some_0) }
    else if slot_stop(w, r, 1) is Some { Err(slot_stop(w, r, 1)->Some_0) }
    else if slot_stop(w, r, 2) is Some { Err(slot_stop(w, r, 2)->Some_0) }
    else if r.f.len() != 4 { Err(Refusal { id: w.row, pc: 199, text: located(EXTRA@, r.line) }) }
    else { match row_view(r.op, s[0].view, s[1].view, s[2].view) {
        Err(i) => Err(Refusal { id: w.layout, pc: view_site(r.op, s[0].view, s[1].view, s[2].view),
            text: wrong_view(i as u64, r.line) }),
        Ok(v) => if !row_domain(r.op, s[0].value, s[1].value, s[2].value) {
            Err(Refusal { id: w.row, pc: 226, text: located(INVALID@ + r.f[0] + OPERANDS@, r.line) })
        } else { Ok(row_cells(r, s, view_word(Some(v)))) },
    } }
}

pub(super) open spec fn field_len(f: Seq<Seq<u8>>, j: int) -> int {
    if j < f.len() { f[j].len() as int } else { 0 }
}

pub(super) open spec fn row_ticks(f: Seq<Seq<u8>>) -> int {
    230 * (field_len(f, 1) + field_len(f, 2) + field_len(f, 3)) + 6000
}

/// Slots of parse_row right after its call.
pub(super) open spec fn row_slots(t: u64, rows: u64, names: u64, index: u64, line: u64) -> Seq<u64> {
    Seq::new(24, |i: int| if i == 0 { t } else if i == 1 { rows } else if i == 2 { names }
        else if i == 3 { index } else if i == 4 { line } else { 0 })
}

proof fn row_enter(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words, t: u64, rows: u64,
    names: u64, index: u64, line: u64) -> (o: Plain)
    requires row_code(fs, bytes, w), calls(fs, p, w.row),
        p.x == Words::Put(line, Box::new(Words::Put(index, Box::new(Words::Put(names, Box::new(Words::Put(rows,
            Box::new(Words::Put(t, Box::new(x)))))))))),
    ensures p.leads(fs, bytes, Turn::Go(o)), still(p, o), o.paid == p.paid + 5, o.x == Words::Empty,
        o.id == w.row, o.pc == 0, o.l == row_slots(t, rows, names, index, line), o.depth == p.depth + 1,
        o.rest == (Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }),
{
    let rest = Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) };
    let o = Plain { id: w.row, pc: 0, x: Words::Empty, l: row_slots(t, rows, names, index, line), rest,
        depth: p.depth + 1, paid: p.paid + 5, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(o)) by {
        reveal_with_fuel(top, 6);
        reveal_with_fuel(Plain::run, 2);
        assert(o.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    o
}

/// parse_row between its stages.
pub(super) open spec fn staged(p: Plain, w: Parser, pc: int) -> bool {
    p.id == w.row && p.pc == pc && p.l.len() == 24 && p.x == Words::Empty && p.rest is Above
        && 0 <= p.depth && p.depth + p.id < 128
}

proof fn row_limited(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, n: u64) -> (q: Plain)
    requires row_code(fs, bytes, w), staged(p, w, 0), held(p.h, p.l[1]), p.h[p.l[1] as int].len() == n,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: if n == 45056 { 7 } else { 12 },
        l: p.l.update(5, n), paid: p.paid + 12, ..p }),
{
    let q = Plain { pc: if n == 45056 { 7 } else { 12 }, l: p.l.update(5, n), paid: p.paid + 12, ..p };
    assert(p.run(fs, bytes, 7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 8); }
    q
}

/// The operation, or a stop for a word outside the table.
proof fn row_op(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>, word: u64,
    table: Seq<Seq<u8>>) -> (q: Plain)
    requires helper_code(fs, bytes, w), lookup_code(fs, bytes, w), row_code(fs, bytes, w), staged(p, w, 12),
        held(p.h, p.l[0]), 0 < p.h[p.l[0] as int].len(), p.h[p.l[0] as int][0] == word,
        held(p.h, word), p.h[word as int] == cells(s), s.len() <= u64::MAX,
        held(p.h, p.l[3]), p.h[p.l[3] as int] == cells(NAME_INDEX@),
        named_at(p.h, p.l[2], table), lookup_agrees(NAME_INDEX@, table, s),
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 120, ({
        let op = front_id(NAME_INDEX@, table, s);
        q == (Plain { pc: if op == 0 { 22 } else { 27 }, l: p.l.update(6, op), paid: q.paid, ..p })
    }),
{
    hide(front_id);
    let e = Words::Empty;
    let op = front_id(NAME_INDEX@, table, s);
    let a = Plain { pc: 17, x: Words::Put(word, Box::new(Words::Put(p.l[3], Box::new(Words::Put(p.l[2],
        Box::new(e)))))), paid: p.paid + 8, ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    let b = lookup_call(fs, bytes, w, a, e, s, p.l[2], p.l[3], word, table);
    p.follow(fs, bytes, a, Turn::Go(b));
    let c = Plain { pc: 20, l: p.l.update(6, op), paid: b.paid + 2, ..b };
    assert(b.run(fs, bytes, 2) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, b, Turn::Go(c));
    neg_call(fs, bytes, w, c, e, op);
    let d = gave(c, bit(op == 0), e, c.paid + 7);
    p.follow(fs, bytes, c, Turn::Go(d));
    let q = Plain { pc: if op == 0 { 22 } else { 27 }, x: e, paid: d.paid + 1, ..d };
    one_step(fs, bytes, d, q);
    p.follow(fs, bytes, d, Turn::Go(q));
    q
}

/// The call to width returns before any cells are appended to the row.
#[verifier::spinoff_prover]
proof fn row_width(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, op: u64) -> (c: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), staged(p, w, 27), p.l[6] == op, 1 <= op <= 33,
    ensures p.leads(fs, bytes, Turn::Go(c)), c.paid <= p.paid + WIDTH_TICKS + 2,
        c == (Plain { pc: 30, l: p.l.update(7, machine_arity(op)), paid: c.paid, ..p }),
{
    let e = Words::Empty;
    let n = machine_arity(op);
    let a = Plain { pc: 28, x: Words::Put(op, Box::new(e)), paid: p.paid + 1, ..p };
    one_step(fs, bytes, p, a);
    assert(width_fact(fs, w.width, op));
    pile_one(op, e);
    let t = computed(fs, bytes, a, e, w.width, seq![op], n);
    let b = gave(a, n, e, t);
    p.follow(fs, bytes, a, Turn::Go(b));
    let c = Plain { pc: 30, x: e, l: p.l.update(7, n), paid: b.paid + 1, ..b };
    one_step(fs, bytes, b, c);
    p.follow(fs, bytes, b, Turn::Go(c));
    c
}

/// Store the operation before reserving its mark cell.
#[verifier::spinoff_prover]
proof fn row_header(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (g: Plain)
    requires row_code(fs, bytes, w), staged(p, w, 30), held(p.h, p.l[1]),
    ensures p.leads(fs, bytes, Turn::Go(g)),
        g == (Plain { pc: 36, used: p.used + 2, paid: p.paid + 10,
            h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].push(p.l[6]).push(0)), ..p }),
{
    let d = appended(fs, bytes, p, 1, 6);
    let g = Plain { pc: 36, used: d.used + 1, h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].push(p.l[6]).push(0)),
        paid: d.paid + 5, ..d };
    assert(ext_equal(d.h.update(p.l[1] as int, d.h[p.l[1] as int].push(0)), g.h));
    assert(d.run(fs, bytes, 3) == Turn::Go(g)) by { reveal_with_fuel(Plain::run, 4); }
    p.follow(fs, bytes, d, Turn::Go(g));
    g
}

/// Store the operation and a place for the marks, then open the views.
proof fn row_opened(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, op: u64) -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), staged(p, w, 27), p.l[6] == op, 1 <= op <= 33,
        held(p.h, p.l[1]), p.h.len() < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 220, q == (Plain { pc: 38, paid: q.paid,
        l: p.l.update(7, machine_arity(op)).update(20, p.h.len() as u64), used: p.used + 2,
        h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].push(op).push(0)).push(seq![]), ..p }),
{
    let c = row_width(fs, bytes, w, p, op);
    assert(c.l[1] == p.l[1] && c.l[6] == op);
    let g = row_header(fs, bytes, w, c);
    p.follow(fs, bytes, c, Turn::Go(g));
    let q = Plain { pc: 38, h: g.h.push(seq![]), l: c.l.update(20, p.h.len() as u64), paid: g.paid + 3, ..g };
    assert(g.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, g, Turn::Go(q));
    q
}

/// A fifth field stops here.
proof fn row_counted(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, n: u64) -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), staged(p, w, 190), held(p.h, p.l[0]),
        p.h[p.l[0] as int].len() == n,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == went(p, if n == 4 { 201 } else { 196 }, 17),
{
    let e = Words::Empty;
    let a = Plain { pc: 194, x: Words::Put(bit(n == 4), Box::new(e)), paid: p.paid + 9, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 5); }
    neg_call(fs, bytes, w, a, e, bit(n == 4));
    let b = gave(a, bit(n != 4), e, a.paid + 7);
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = went(p, if n == 4 { 201 } else { 196 }, 17);
    one_step(fs, bytes, b, q);
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}

/// The view of the row, or the stop inside layout.
proof fn row_viewed(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, a: u64, b: u64, c: u64)
    -> (r: (u64, Plain))
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), row_code(fs, bytes, w), staged(p, w, 201),
        1 <= p.l[6] <= 33, viewed(p.h, p.l[20], a, b, c), p.h.len() + 2 < u64::MAX,
    ensures r.1.paid <= p.paid + 2410, match row_view(p.l[6], a, b, c) {
        Ok(v) => p.leads(fs, bytes, Turn::Go(r.1)) && r.1 == (Plain { pc: 206,
            l: p.l.update(19, view_word(Some(v))), paid: r.1.paid, ..p }),
        Err(i) => p.leads(fs, bytes, Turn::Fail(r.0, r.1))
            && refused(p, r.0, r.1, wrong_view(i as u64, p.l[4])) && r.1.used <= p.used + 100
            && r.1.h.len() == p.h.len() + 2 && r.1.id == w.layout && r.1.pc == view_site(p.l[6], a, b, c),
    },
{
    hide(row_view);
    hide(view_site);
    let e = Words::Empty;
    let g = Plain { pc: 204, x: Words::Put(p.l[4], Box::new(Words::Put(p.l[20], Box::new(Words::Put(p.l[6],
        Box::new(e)))))), paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(g)) by { reveal_with_fuel(Plain::run, 4); }
    let (u, d) = layout_call(fs, bytes, w, g, e, p.l[6], p.l[20], p.l[4], a, b, c);
    match row_view(p.l[6], a, b, c) {
        Ok(v) => {
            p.follow(fs, bytes, g, Turn::Go(d));
            let q = Plain { pc: 206, x: e, l: p.l.update(19, view_word(Some(v))), paid: d.paid + 1, ..d };
            one_step(fs, bytes, d, q);
            p.follow(fs, bytes, d, Turn::Go(q));
            (0, q)
        },
        Err(i) => { p.follow(fs, bytes, g, Turn::Fail(u, d)); (u, d) },
    }
}

proof fn row_judged(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), staged(p, w, 206),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == went(p, if row_domain(p.l[6], p.l[21], p.l[22], p.l[23]) { 228 } else { 213 }, 18),
{
    hide(row_domain);
    let e = Words::Empty;
    let ok = row_domain(p.l[6], p.l[21], p.l[22], p.l[23]);
    let a = Plain { pc: 211, x: Words::Put(bit(ok), Box::new(e)), paid: p.paid + 10, ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    neg_call(fs, bytes, w, a, e, bit(ok));
    let b = gave(a, bit(!ok), e, a.paid + 7);
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = went(p, if ok { 228 } else { 213 }, 18);
    one_step(fs, bytes, b, q);
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}

/// Save the prefix and append the operation name from the first field.
#[verifier::spinoff_prover]
proof fn row_outside_name(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, word: u64, s: Seq<u8>)
    -> (b: Plain)
    requires row_code(fs, bytes, w), staged(p, w, 213), held(p.h, p.l[0]),
        0 < p.h[p.l[0] as int].len(), p.h[p.l[0] as int][0] == word, held(p.h, word),
        p.h[word as int] == cells(s), p.h.len() < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(b)),
        b == (Plain { pc: 220, l: p.l.update(12, p.h.len() as u64), h: p.h.push(cells(INVALID@ + s)),
            used: p.used + 8 + s.len(), paid: p.paid + 12, ..p }),
{
    let v = p.h.len() as u64;
    assert(INVALID@.len() == 8 && cells(INVALID@).len() == 8 && cells(s).len() == s.len());
    cells_add(INVALID@, s);
    let one = INVALID@ + s;
    let a = Plain { pc: 215, l: p.l.update(12, v), h: p.h.push(cells(INVALID@)), used: p.used + 8,
        paid: p.paid + 2, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let b = Plain { pc: 220, h: p.h.push(cells(one)), used: a.used + s.len(), paid: a.paid + 10, ..a };
    assert(ext_equal(a.h.update(v as int, cells(one)), b.h));
    assert(a.run(fs, bytes, 5) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 6); }
    p.follow(fs, bytes, a, Turn::Go(b));
    b
}

/// Appending the suffix pays for both the literal and its copy.
#[verifier::spinoff_prover]
proof fn row_outside_suffix(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, b: Plain, s: Seq<u8>)
    -> (c: Plain)
    requires row_code(fs, bytes, w), staged(b, w, 220), held(b.h, b.l[12]),
        b.h[b.l[12] as int] == cells(s), b.h.len() < u64::MAX,
    ensures b.leads(fs, bytes, Turn::Go(c)), c == (Plain { pc: 223, paid: b.paid + 5, used: b.used + 28,
        h: b.h.push(cells(OPERANDS@)).update(b.l[12] as int, cells(s + OPERANDS@)), ..b }),
{
    assert(OPERANDS@.len() == 14 && cells(OPERANDS@).len() == 14);
    cells_add(s, OPERANDS@);
    let c = Plain { pc: 223, paid: b.paid + 5, used: b.used + 28,
        h: b.h.push(cells(OPERANDS@)).update(b.l[12] as int, cells(s + OPERANDS@)), ..b };
    assert(b.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
    c
}

/// The message that repeats the name of the operation.
#[verifier::spinoff_prover]
proof fn row_outside(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, word: u64, s: Seq<u8>)
    -> (r: (u64, Plain))
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), staged(p, w, 213), held(p.h, p.l[0]),
        0 < p.h[p.l[0] as int].len(), p.h[p.l[0] as int][0] == word, held(p.h, word),
        p.h[word as int] == cells(s), p.h.len() + 4 < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Fail(r.0, r.1)),
        refused(p, r.0, r.1, located(INVALID@ + s + OPERANDS@, p.l[4])), r.1.id == w.row, r.1.pc == 226,
        r.1.paid <= p.paid + 40, r.1.used <= p.used + s.len() + 80, r.1.h.len() == p.h.len() + 3,
{
    let e = Words::Empty;
    let v = p.h.len() as u64;
    let one = INVALID@ + s;
    let two = one + OPERANDS@;
    let b = row_outside_name(fs, bytes, w, p, word, s);
    let c = row_outside_suffix(fs, bytes, w, b, one);
    p.follow(fs, bytes, b, Turn::Go(c));
    let d = Plain { pc: 225, x: Words::Put(p.l[4], Box::new(Words::Put(v, Box::new(e)))), paid: c.paid + 2, ..c };
    assert(c.run(fs, bytes, 2) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, c, Turn::Go(d));
    let g = message_call(fs, bytes, w, d, e, v, two, p.l[4]);
    p.follow(fs, bytes, d, Turn::Go(g));
    let q = Plain { x: e, paid: g.paid + 2, ..g };
    assert(g.run(fs, bytes, 1) == Turn::Fail(v, q)) by { reveal_with_fuel(Plain::run, 2); }
    p.follow(fs, bytes, g, Turn::Fail(v, q));
    (v, q)
}

/// The marks and the value of the row.
proof fn row_marked(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires row_code(fs, bytes, w), staged(p, w, 228), held(p.h, p.l[1]),
        p.l[5] + 1 < p.h[p.l[1] as int].len() <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 234, paid: p.paid + 12,
        h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].update(p.l[5] + 1, p.l[8])), ..p }),
{
    let q = Plain { pc: 234, paid: p.paid + 12,
        h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].update(p.l[5] + 1, p.l[8])), ..p };
    let a = Plain { pc: 233, x: Words::Put(p.l[8], Box::new(Words::Put((p.l[5] + 1) as u64,
        Box::new(Words::Put(p.l[1], Box::new(p.x)))))), paid: p.paid + 8, ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    one_step(fs, bytes, a, q);
    p.follow(fs, bytes, a, Turn::Go(q));
    q
}

proof fn row_valued(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires row_code(fs, bytes, w), staged(p, w, 243), held(p.h, p.l[1]),
        row_domain(p.l[6], p.l[21], p.l[22], p.l[23]),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 250, paid: p.paid + 14, used: p.used + 1,
        h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].push(row_value(p.l[6], p.l[21], p.l[22], p.l[23]))), ..p }),
{
    hide(row_domain);
    hide(row_value);
    let v = row_value(p.l[6], p.l[21], p.l[22], p.l[23]);
    let a = Plain { pc: 249, paid: p.paid + 11, x: Words::Put(v, Box::new(Words::Put(p.l[1], Box::new(p.x)))), ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 7); }
    let q = Plain { pc: 250, paid: p.paid + 14, used: p.used + 1,
        h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].push(v)), ..p };
    one_step(fs, bytes, a, q);
    p.follow(fs, bytes, a, Turn::Go(q));
    q
}

/// The rest of the row, from the kept operands to the return.
proof fn row_stored(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires row_code(fs, bytes, w), staged(p, w, 228), held(p.h, p.l[1]),
        p.l[5] + 1 < p.h[p.l[1] as int].len() <= u64::MAX, row_domain(p.l[6], p.l[21], p.l[22], p.l[23]),
    ensures p.leads(fs, bytes, Turn::Go(q)), ({
        let c = p.h[p.l[1] as int].update(p.l[5] + 1, p.l[8]).push(p.l[21]).push(p.l[22]).push(p.l[23])
            .push(row_value(p.l[6], p.l[21], p.l[22], p.l[23])).push(p.l[19]).push(p.l[4]);
        q == leaves(Plain { h: p.h.update(p.l[1] as int, c), used: p.used + 6, ..p }, 0, p.paid + 52)
    }),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(row_domain);
    hide(row_value);
    let i = p.l[1] as int;
    let a = row_marked(fs, bytes, w, p);
    let b = appended(fs, bytes, a, 1, 21);
    p.follow(fs, bytes, a, Turn::Go(b));
    let c = appended(fs, bytes, b, 1, 22);
    p.follow(fs, bytes, b, Turn::Go(c));
    let d = appended(fs, bytes, c, 1, 23);
    p.follow(fs, bytes, c, Turn::Go(d));
    let g = row_valued(fs, bytes, w, d);
    p.follow(fs, bytes, d, Turn::Go(g));
    let m = appended(fs, bytes, g, 1, 19);
    p.follow(fs, bytes, g, Turn::Go(m));
    let n = appended(fs, bytes, m, 1, 4);
    p.follow(fs, bytes, m, Turn::Go(n));
    let q = say(fs, bytes, n, 0);
    p.follow(fs, bytes, n, Turn::Go(q));
    let s = p.h[i].update(p.l[5] + 1, p.l[8]).push(p.l[21]).push(p.l[22]).push(p.l[23])
        .push(row_value(p.l[6], p.l[21], p.l[22], p.l[23])).push(p.l[19]).push(p.l[4]);
    assert(n.h =~= p.h.update(i, s));
    q
}

/// One operand after another. The first bad one stops the row.
proof fn row_three(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, r: Row) -> (v: (u64, Plain))
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), row_code(fs, bytes, w),
        r.at(p, w, 38, seq![]), 0 < r.f.len(),
    ensures v.1.used <= p.used + 255, v.1.paid <= p.paid + row_ticks(r.f) - 3400,
        v.1.h.len() <= p.h.len() + 6, ({
            let a = slot_stop(w, r, 0);
            let b = slot_stop(w, r, 1);
            let c = slot_stop(w, r, 2);
            let stop = if a is Some { a } else if b is Some { b } else { c };
            match stop {
                None => p.leads(fs, bytes, Turn::Go(v.1)) && r.at(v.1, w, 190, slots_read(w, r))
                    && v.1.rest == p.rest && v.1.depth == p.depth && r.f.len() >= 4,
                Some(s) => p.leads(fs, bytes, Turn::Fail(v.0, v.1)) && refused(p, v.0, v.1, s.text)
                    && v.1.id == s.id && v.1.pc == s.pc,
            }
        }),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(slot_read);
    let a = slot_pass(fs, bytes, w, p, r, seq![]);
    if slot_stop(w, r, 0) is Some { return a; }
    let s0 = slot_outcome(w, r, 0)->Ok_0;
    let one = seq![s0];
    assert(Seq::<Slot>::empty().push(s0) =~= one);
    let b = slot_pass(fs, bytes, w, a.1, r, one);
    if slot_stop(w, r, 1) is Some { p.follow(fs, bytes, a.1, Turn::Fail(b.0, b.1)); return b; }
    p.follow(fs, bytes, a.1, Turn::Go(b.1));
    let two = one.push(slot_outcome(w, r, 1)->Ok_0);
    let c = slot_pass(fs, bytes, w, b.1, r, two);
    if slot_stop(w, r, 2) is Some { p.follow(fs, bytes, b.1, Turn::Fail(c.0, c.1)); return c; }
    p.follow(fs, bytes, b.1, Turn::Go(c.1));
    assert(two.push(slot_outcome(w, r, 2)->Ok_0) =~= slots_read(w, r));
    c
}

/// Every earlier view is a real one, so every slot shows a view up to 8.
proof fn views_small(w: Parser, r: Row, k: int)
    requires r.given(), 0 <= k < 3, slot_stop(w, r, k) is None,
    ensures slots_read(w, r)[k].view <= 8,
{
    let s = r.f[k + 1];
    let (edge, start, radix) = operand_prefix(s);
    let raw = numeral(s, start as int, s.len() as int, radix) as u64;
    if edge { assert(11 * raw + 10 < r.base.len()); assert(r.base[11 * raw + 9] <= 7); }
}

/// From the third kept operand to the return.
proof fn row_finish(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, r: Row, s: Seq<Slot>)
    -> (v: (u64, Plain))
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), row_code(fs, bytes, w),
        r.at(p, w, 190, s), s.len() == 3, r.f.len() >= 4,
        s[0].view <= 8, s[1].view <= 8, s[2].view <= 8, p.h.len() + 5 < u64::MAX,
    ensures v.1.used <= p.used + r.f[0].len() + 100, v.1.paid <= p.paid + 2560,
        v.1.h.len() <= p.h.len() + 3, ({
            let view = row_view(r.op, s[0].view, s[1].view, s[2].view);
            if r.f.len() != 4 { row_stops(fs, bytes, p, v, w.row, 199, located(EXTRA@, r.line)) }
            else if view is Err { row_stops(fs, bytes, p, v, w.layout,
                view_site(r.op, s[0].view, s[1].view, s[2].view), wrong_view(view->Err_0 as u64, r.line)) }
            else if !row_domain(r.op, s[0].value, s[1].value, s[2].value) {
                row_stops(fs, bytes, p, v, w.row, 226, located(INVALID@ + r.f[0] + OPERANDS@, r.line)) }
            else {
                &&& p.leads(fs, bytes, Turn::Go(v.1))
                &&& v.1 == leaves(Plain { h: v.1.h, used: v.1.used, ..p }, 0, v.1.paid)
                &&& v.1.h.len() == p.h.len()
                &&& v.1.h[r.rows as int] == r.base + row_cells(r, s, view_word(Some(view->Ok_0)))
                &&& forall |j: int| 0 <= j < r.old.len() && j != r.rows ==> #[trigger] v.1.h[j] == r.old[j]
            }
        }),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(row_domain);
    hide(row_value);
    hide(row_view);
    hide(view_site);
    let view = row_view(r.op, s[0].view, s[1].view, s[2].view);
    assert(p.h[r.t as int] == r.old[r.t as int]);
    assert(p.l[21 + 0int] == s[0].value && p.l[21 + 1int] == s[1].value && p.l[21 + 2int] == s[2].value);
    let a = row_counted(fs, bytes, w, p, r.f.len() as u64);
    if r.f.len() != 4 {
        assert(EXTRA@.len() == 15);
        let b = refuse(fs, bytes, w, a, 4, EXTRA@);
        p.follow(fs, bytes, a, Turn::Fail(b.0, b.1));
        return b;
    }
    assert(p.h[p.l[20] as int] =~= seq![s[0].view, s[1].view, s[2].view]);
    let b = row_viewed(fs, bytes, w, a, s[0].view, s[1].view, s[2].view);
    if view is Err { p.follow(fs, bytes, a, Turn::Fail(b.0, b.1)); return b; }
    p.follow(fs, bytes, a, Turn::Go(b.1));
    let c = row_judged(fs, bytes, w, b.1);
    p.follow(fs, bytes, b.1, Turn::Go(c));
    if !row_domain(r.op, s[0].value, s[1].value, s[2].value) {
        let word = r.token(0);
        assert(p.h[word as int] == r.old[word as int]);
        let d = row_outside(fs, bytes, w, c, word, r.f[0]);
        p.follow(fs, bytes, c, Turn::Fail(d.0, d.1));
        return d;
    }
    let q = row_stored(fs, bytes, w, c);
    p.follow(fs, bytes, c, Turn::Go(q));
    let x = view_word(Some(view->Ok_0));
    assert(q.h[r.rows as int] =~= r.base + row_cells(r, s, x));
    (0, q)
}

pub(super) open spec fn row_stops(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: (u64, Plain), id: usize,
    pc: int, text: Seq<u8>) -> bool {
    p.leads(fs, bytes, Turn::Fail(v.0, v.1)) && refused(p, v.0, v.1, text) && v.1.id == id && v.1.pc == pc
}

/// The heap at the head of the operand loop.
proof fn row_ready(p: Plain, q: Plain, w: Parser, r: Row)
    requires r.given(), r.old == p.h, 1 <= r.op <= 33, staged(q, w, 38), q.l.len() == 24,
        q.h == p.h.update(r.rows as int, p.h[r.rows as int].push(r.op).push(0)).push(seq![]),
        q.l[0] == r.t, q.l[1] == r.rows, q.l[4] == r.line, q.l[5] == r.base.len(), q.l[6] == r.op,
        q.l[7] == machine_arity(r.op), q.l[8] == 0, q.l[9] == 0, q.l[20] == p.h.len(),
    ensures r.at(q, w, 38, seq![]),
{
    let none = Seq::<Slot>::empty();
    assert(q.h[r.rows as int] =~= r.base + seq![r.op, 0u64] + raws(none));
    assert(q.h[r.views() as int] =~= codes(none));
}

/// A call of parse_row on any list of fields. It ends in every case.
pub(super) proof fn row_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words, r: Row,
    names: u64, index: u64, table: Seq<Seq<u8>>) -> (v: (u64, Plain))
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), lookup_code(fs, bytes, w),
        layout_code(fs, bytes, w), row_code(fs, bytes, w), calls(fs, p, w.row),
        p.x == Words::Put(r.line, Box::new(Words::Put(index, Box::new(Words::Put(names, Box::new(
            Words::Put(r.rows, Box::new(Words::Put(r.t, Box::new(x)))))))))),
        r.old == p.h, r.given(), 0 < r.f.len(),
        held(p.h, index), p.h[index as int] == cells(NAME_INDEX@), named_at(p.h, names, table),
        lookup_agrees(NAME_INDEX@, table, r.f[0]), r.op == front_id(NAME_INDEX@, table, r.f[0]), r.op <= 33,
    ensures v.1.paid <= p.paid + row_ticks(r.f), v.1.used <= p.used + r.f[0].len() + 400,
        v.1.h.len() <= p.h.len() + 10, match row_outcome(w, r) {
            Err(s) => row_stops(fs, bytes, p, v, s.id, s.pc, s.text),
            Ok(c) => {
                &&& p.leads(fs, bytes, Turn::Go(v.1))
                &&& v.1 == gave(Plain { h: v.1.h, used: v.1.used, ..p }, 0, x, v.1.paid)
                &&& v.1.h[r.rows as int] == r.base + c && c.len() == 11
                &&& p.h.len() <= v.1.h.len()
                &&& forall |j: int| 0 <= j < p.h.len() && j != r.rows ==> #[trigger] v.1.h[j] == p.h[j]
            },
        },
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(front_id);
    hide(row_domain);
    hide(row_value);
    hide(row_view);
    hide(view_site);
    hide(slot_read);
    let o = row_enter(fs, bytes, w, p, x, r.t, r.rows, names, index, r.line);
    let n = r.base.len() as u64;
    let a = row_limited(fs, bytes, w, o, n);
    p.follow(fs, bytes, o, Turn::Go(a));
    if n == 45056 {
        assert(ROW_LIMIT@.len() == 9);
        let b = refuse(fs, bytes, w, a, 4, ROW_LIMIT@);
        p.follow(fs, bytes, a, Turn::Fail(b.0, b.1));
        return b;
    }
    let word = r.token(0);
    let b = row_op(fs, bytes, w, a, r.f[0], word, table);
    p.follow(fs, bytes, a, Turn::Go(b));
    if r.op == 0 {
        assert(UNKNOWN@.len() == 17);
        let c = refuse(fs, bytes, w, b, 4, UNKNOWN@);
        p.follow(fs, bytes, b, Turn::Fail(c.0, c.1));
        return c;
    }
    let c = row_opened(fs, bytes, w, b, r.op);
    p.follow(fs, bytes, b, Turn::Go(c));
    row_ready(p, c, w, r);
    let d = row_three(fs, bytes, w, c, r);
    let s = slots_read(w, r);
    if slot_stop(w, r, 0) is Some || slot_stop(w, r, 1) is Some || slot_stop(w, r, 2) is Some {
        p.follow(fs, bytes, c, Turn::Fail(d.0, d.1));
        return d;
    }
    p.follow(fs, bytes, c, Turn::Go(d.1));
    views_small(w, r, 0);
    views_small(w, r, 1);
    views_small(w, r, 2);
    let g = row_finish(fs, bytes, w, d.1, r, s);
    match row_outcome(w, r) {
        Err(_) => { p.follow(fs, bytes, d.1, Turn::Fail(g.0, g.1)); },
        Ok(_) => { p.follow(fs, bytes, d.1, Turn::Go(g.1)); },
    }
    g
}

/// parse_row always ends in the replayer, with the outcome of row_call.
pub(super) proof fn row_always_returns(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, w: Parser,
    p: Plain, x: Words, r: Row, names: u64, index: u64, table: Seq<Seq<u8>>) -> (v: (nat, u64, Plain))
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), lookup_code(fs, bytes, w),
        layout_code(fs, bytes, w), row_code(fs, bytes, w), poised(fs, total, m, p), calls(fs, p, w.row),
        p.x == Words::Put(r.line, Box::new(Words::Put(index, Box::new(Words::Put(names, Box::new(
            Words::Put(r.rows, Box::new(Words::Put(r.t, Box::new(x)))))))))),
        r.old == p.h, r.given(), 0 < r.f.len(),
        held(p.h, index), p.h[index as int] == cells(NAME_INDEX@), named_at(p.h, names, table),
        lookup_agrees(NAME_INDEX@, table, r.f[0]), r.op == front_id(NAME_INDEX@, table, r.f[0]), r.op <= 33,
        p.paid + row_ticks(r.f) <= total, p.h.len() + 10 <= 2_000_001,
        p.used + r.f[0].len() + 400 <= 32_000_000,
    ensures match row_outcome(w, r) {
        Err(s) => surely(fs, bytes, total, m, v.0, Turn::Fail(v.1, v.2))
            && row_stops(fs, bytes, p, (v.1, v.2), s.id, s.pc, s.text),
        Ok(c) => surely(fs, bytes, total, m, v.0, Turn::Go(v.2)) && v.2.h[r.rows as int] == r.base + c
            && v.2 == gave(Plain { h: v.2.h, used: v.2.used, ..p }, 0, x, v.2.paid),
    },
{
    hide(row_outcome);
    let v = row_call(fs, bytes, w, p, x, r, names, index, table);
    let o = match row_outcome(w, r) { Ok(_) => Turn::Go(v.1), Err(_) => Turn::Fail(v.0, v.1) };
    (carried(fs, bytes, total, m, p, o), v.0, v.1)
}
}
