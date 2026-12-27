//! One operand of parse_row. Each token is either kept with its value and
//! view, or refused at one named instruction with the message for it.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::row_code::*;
use super::helper_progress::*;
use super::number_progress::*;
use super::layout_progress::*;
use crate::business_render::decimal;
use crate::{number_valid, numeral, operand_prefix};

verus! {
/// What parse_row keeps of one operand.
pub(super) struct Slot { pub raw: u64, pub value: u64, pub view: u64, pub edge: bool }

/// The operand k of an operation, read from its token and the rows so far.
/// A refusal names the function and the instruction that stops.
pub(super) open spec fn slot_read(w: Parser, op: u64, k: u64, s: Seq<u8>, c: Seq<u64>)
    -> Result<Slot, (usize, int)> {
    let (edge, start, radix) = operand_prefix(s);
    let raw = numeral(s, start as int, s.len() as int, radix) as u64;
    if !number_valid(s, start, radix) { Err((w.number, number_site(s, start as int, radix, start as int))) }
    else if edge && raw >= c.len() / 11 { Err((w.row, 118)) }
    else {
        let value = if edge { c[11 * raw + 8] } else { raw };
        let view = if edge { c[11 * raw + 9] } else { 8 };
        if accepts_slot(op, k, value, edge) { Ok(Slot { raw, value, view, edge }) } else { Err((w.row, 152)) }
    }
}

pub(super) open spec fn slot_text(k: u64, line: u64) -> Seq<u8> { located(BAD_OPERAND@ + decimal((k + 1) as u64), line) }

/// The parts of a call of parse_row that never change.
pub(super) struct Row {
    pub t: u64,
    pub rows: u64,
    pub line: u64,
    pub op: u64,
    pub f: Seq<Seq<u8>>,
    pub base: Seq<u64>,
    pub old: Seq<Seq<u64>>,
}

pub(super) open spec fn raws(got: Seq<Slot>) -> Seq<u64> { Seq::new(got.len(), |i: int| got[i].raw) }

pub(super) open spec fn codes(got: Seq<Slot>) -> Seq<u64> { Seq::new(got.len(), |i: int| got[i].view) }

pub(super) open spec fn marks(got: Seq<Slot>) -> u64
    decreases got.len(),
{
    if got.len() == 0 { 0 } else {
        let k = (got.len() - 1) as u64;
        if got.last().edge { marks(got.drop_last()) | (1u64 << k) } else { marks(got.drop_last()) }
    }
}

/// Rows so far: whole rows below the limit, each with a view code.
pub(super) open spec fn rows_shaped(c: Seq<u64>) -> bool {
    c.len() % 11 == 0 && c.len() <= 45056
        && forall |i: int| 0 <= i && 11 * i + 10 < c.len() ==> #[trigger] c[11 * i + 9] <= 7
}

impl Row {
    pub(super) open spec fn token(self, j: int) -> u64 { self.old[self.t as int][j] }

    /// The heap that parse_row starts from.
    pub(super) open spec fn given(self) -> bool {
        &&& held(self.old, self.t) && held(self.old, self.rows) && self.t != self.rows
        &&& self.old[self.rows as int] == self.base && rows_shaped(self.base)
        &&& self.f.len() <= u64::MAX && self.old[self.t as int].len() == self.f.len()
        &&& self.old.len() + 20 < u64::MAX
        &&& forall |j: int| 0 <= j < self.f.len() ==> {
            &&& held(self.old, #[trigger] self.token(j)) && self.token(j) != self.rows
            &&& self.old[self.token(j) as int] == cells(self.f[j]) && 0 < self.f[j].len() <= u64::MAX
        }
    }

    pub(super) open spec fn views(self) -> u64 { self.old.len() as u64 }

    pub(super) open spec fn heap(self, h: Seq<Seq<u64>>, got: Seq<Slot>) -> bool {
        &&& self.old.len() < h.len() <= self.old.len() + 1 + 2 * got.len()
        &&& h[self.rows as int] == self.base + seq![self.op, 0u64] + raws(got)
        &&& h[self.views() as int] == codes(got)
        &&& forall |j: int| 0 <= j < self.old.len() && j != self.rows ==> #[trigger] h[j] == self.old[j]
    }

    /// Slots of parse_row at the head of the loop, after k operands.
    pub(super) open spec fn slots(self, l: Seq<u64>, got: Seq<Slot>) -> bool {
        &&& l.len() == 24 && l[0] == self.t && l[1] == self.rows && l[4] == self.line
        &&& l[5] == self.base.len() && l[6] == self.op && l[7] == machine_arity(self.op)
        &&& l[8] == marks(got) && l[9] == got.len() && l[20] == self.views()
        &&& forall |j: int| 0 <= j < got.len() ==> #[trigger] l[21 + j] == got[j].value
    }

    pub(super) open spec fn at(self, p: Plain, w: Parser, pc: int, got: Seq<Slot>) -> bool {
        &&& p.id == w.row && p.pc == pc && p.x == Words::Empty && p.rest is Above
        &&& 0 <= p.depth && p.depth + p.id < 128 && 1 <= self.op <= 33
        &&& self.given() && self.heap(p.h, got) && self.slots(p.l, got) && got.len() < 4
    }
}

/// The state inside one pass, after the message is ready.
pub(super) open spec fn passing(p: Plain, q: Plain, pc: int) -> bool {
    q == Plain { pc: pc as usize, l: q.l, h: q.h, used: q.used, paid: q.paid, ..p }
}

/// Build the message for operand k, then ask whether the token exists.
proof fn slot_message(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, k: u64, line: u64)
    -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), p.id == w.row, p.pc == 38, p.l.len() == 24,
        p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, p.l[9] == k, k < 3, p.l[4] == line,
        0 < p.h.len(), p.h.len() + 3 < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 32, q.used <= p.used + 83, ({
        let err = p.h.len() as u64;
        &&& passing(p, q, 52)
        &&& q.l == p.l.update(10, (k + 1) as u64).update(12, err)
        &&& q.h == p.h.push(cells(slot_text(k, line))).push(cells(ON_LINE@))
    }),
{
    hide(Plain::turn);
    hide(Plain::run);
    let e = Words::Empty;
    let err = p.h.len() as u64;
    let n = (k + 1) as u64;
    let text = BAD_OPERAND@ + decimal(n);
    let c = slot_named(fs, bytes, w, p, k, line);
    let d = message_call(fs, bytes, w, c, e, err, text, line);
    p.follow(fs, bytes, c, Turn::Go(d));
    let q = Plain { pc: 52, x: e, paid: d.paid + 2, ..d };
    assert(d.run(fs, bytes, 1) == Turn::Go(q)) by {
        reveal_with_fuel(Plain::run, 2);
        reveal(Plain::turn);
    }
    p.follow(fs, bytes, d, Turn::Go(q));
    assert(q.h =~= p.h.push(cells(slot_text(k, line))).push(cells(ON_LINE@)));
    q
}

proof fn slot_named(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, k: u64, line: u64) -> (c: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 38, p.l.len() == 24,
        p.x == Words::Empty, p.l[9] == k, k < 3, p.l[4] == line, 0 < p.h.len(), p.h.len() + 3 < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(c)), c.used <= p.used + 36, ({
        let err = p.h.len() as u64;
        c == (Plain { pc: 50, l: p.l.update(10, (k + 1) as u64).update(12, err), used: c.used, paid: p.paid + 17,
            x: Words::Put(line, Box::new(Words::Put(err, Box::new(Words::Empty)))),
            h: p.h.push(cells(BAD_OPERAND@ + decimal((k + 1) as u64))), ..p })
    }),
{
    hide(numeric);
    let e = Words::Empty;
    let n = (k + 1) as u64;
    let err = p.h.len() as u64;
    after_one(k as int);
    assert(BAD_OPERAND@.len() == 16);
    assert(cells(BAD_OPERAND@).len() == 16);
    let a = Plain { pc: 43, l: p.l.update(10, n), paid: p.paid + 8, ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    let l = p.l.update(10, n).update(12, err);
    let b = Plain { pc: 47, l, x: Words::Put(n, Box::new(Words::Put(err, Box::new(e)))),
        h: p.h.push(cells(BAD_OPERAND@)), used: p.used + 16, paid: a.paid + 4, ..a };
    assert(a.run(fs, bytes, 4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 5); }
    p.follow(fs, bytes, a, Turn::Go(b));
    let text = BAD_OPERAND@ + decimal(n);
    cells_add(BAD_OPERAND@, decimal(n));
    crate::business_bounds::decimal_word(n);
    assert(cells(decimal(n)).len() == decimal(n).len());
    let c = Plain { pc: 50, x: Words::Put(line, Box::new(Words::Put(err, Box::new(e)))),
        h: p.h.push(cells(text)), used: b.used + decimal(n).len(), paid: b.paid + 5, ..b };
    assert(b.h.update(err as int, cells(text)) =~= c.h);
    assert(b.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
    p.follow(fs, bytes, b, Turn::Go(c));
    c
}

/// The end of the field list, or the token.
proof fn slot_missing(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 52, p.l.len() == 24, p.x == Words::Empty,
        held(p.h, p.l[0]), p.h[p.l[0] as int].len() <= u64::MAX,
    ensures if p.l[10] == p.h[p.l[0] as int].len() {
            p.leads(fs, bytes, Turn::Fail(p.l[12], q)) && q == went(p, 58, 13)
        } else { p.leads(fs, bytes, Turn::Go(q)) && q == went(p, 60, 10) },
{
    let last = p.l[10] == p.h[p.l[0] as int].len();
    let a = went(p, if last { 57 } else { 60 }, 10);
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    if last {
        let q = went(p, 58, 13);
        assert(a.run(fs, bytes, 2) == Turn::Fail(p.l[12], q)) by { reveal_with_fuel(Plain::run, 3); }
        p.follow(fs, bytes, a, Turn::Fail(p.l[12], q));
        q
    } else { a }
}

/// Load the token of operand k.
proof fn token_loaded(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 60, p.l.len() == 24,
        held(p.h, p.l[0]), p.l[10] < p.h[p.l[0] as int].len(),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 64,
        l: p.l.update(11, p.h[p.l[0] as int][p.l[10] as int]), paid: p.paid + 7, ..p }),
{
    let q = Plain { pc: 64, l: p.l.update(11, p.h[p.l[0] as int][p.l[10] as int]), paid: p.paid + 7, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 5); }
    q
}

/// The first byte decides whether the token is a reference.
proof fn token_marked(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 64, p.l.len() == 24,
        held(p.h, p.l[11]), 0 < p.h[p.l[11] as int].len(),
    ensures p.leads(fs, bytes, Turn::Go(q)), ({
        let m = bit(p.h[p.l[11] as int][0] == 36);
        q == (Plain { pc: 74, l: p.l.update(13, m).update(14, m).update(15, 10), paid: p.paid + 16, ..p })
    }),
{
    let c = p.h[p.l[11] as int];
    let m = bit(c[0] == 36);
    let l = p.l.update(13, m);
    let a = Plain { pc: 70, l, paid: p.paid + 12, ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 7); }
    let q = Plain { pc: 74, l: l.update(14, m).update(15, 10), paid: a.paid + 4, ..a };
    assert(a.run(fs, bytes, 4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 5); }
    p.follow(fs, bytes, a, Turn::Go(q));
    q
}

/// A token of one byte has no radix prefix.
proof fn token_sized(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), p.id == w.row, p.pc == 74, p.l.len() == 24,
        p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, held(p.h, p.l[11]),
        p.h[p.l[11] as int].len() <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == went(p, if p.h[p.l[11] as int].len() < 2 { 98 } else { 80 }, 17),
{
    let e = Words::Empty;
    let short = p.h[p.l[11] as int].len() < 2;
    let a = Plain { pc: 78, x: Words::Put(bit(short), Box::new(e)), paid: p.paid + 9, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 5); }
    neg_call(fs, bytes, w, a, e, bit(short));
    let b = gave(a, bit(!short), e, a.paid + 7);
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = went(p, if short { 98 } else { 80 }, 17);
    one_step(fs, bytes, b, q);
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}

/// Mark, start and radix of a token.
proof fn slot_prefixed(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, word: u64, s: Seq<u8>)
    -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), p.id == w.row, p.pc == 60, p.l.len() == 24,
        p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        held(p.h, p.l[0]), p.l[10] < p.h[p.l[0] as int].len(), p.h[p.l[0] as int][p.l[10] as int] == word,
        held(p.h, word), p.h[word as int] == cells(s), 0 < s.len() <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 80, ({
        let (edge, start, radix) = operand_prefix(s);
        q == (Plain { pc: 98, l: p.l.update(11, word).update(13, bit(edge)).update(14, start as u64)
            .update(15, radix), paid: q.paid, ..p })
    }),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(numeric);
    assert(cells(s).len() == s.len() && cells(s)[0] == s[0] as u64);
    let a = token_loaded(fs, bytes, w, p);
    let b = token_marked(fs, bytes, w, a);
    p.follow(fs, bytes, a, Turn::Go(b));
    let m = token_sized(fs, bytes, w, b);
    p.follow(fs, bytes, b, Turn::Go(m));
    if s.len() < 2 { return m; }
    let q = slot_radix(fs, bytes, w, m, word, s);
    p.follow(fs, bytes, m, Turn::Go(q));
    let (edge, start, radix) = operand_prefix(s);
    assert(q.l =~= p.l.update(11, word).update(13, bit(edge)).update(14, start as u64).update(15, radix));
    q
}

// Each five-instruction group reads one byte and leaves the comparison
// above the previous operands. The second group must retain the first bit.
#[verifier::spinoff_prover]
proof fn slot_radix_byte(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Plain, word: u64,
    s: Seq<u8>, index: int, expected: u8) -> (a: Plain)
    requires row_code(fs, bytes, w), m.id == w.row, m.l.len() == 24,
        m.l[11] == word, held(m.h, word), m.h[word as int] == cells(s), 2 <= s.len() <= u64::MAX,
        (m.pc == 80 && index == 0 && expected == 48) || (m.pc == 85 && index == 1 && expected == 120),
    ensures m.leads(fs, bytes, Turn::Go(a)), a == (Plain { pc: (m.pc + 5) as usize,
        x: Words::Put(bit(s[index] == expected), Box::new(m.x)), paid: m.paid + 11, ..m }),
{
    hide(numeric);
    let test = bit(s[index] == expected);
    assert(cells(s).len() == s.len() && cells(s)[index] == s[index] as u64);
    assert(numeric(10, s[index] as u64, expected as u64) == Some(test)) by { reveal(numeric); }
    let a = Plain { pc: (m.pc + 5) as usize, x: Words::Put(test, Box::new(m.x)), paid: m.paid + 11, ..m };
    if index == 0 {
        assert(m.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    } else {
        assert(m.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    }
    a
}

#[verifier::spinoff_prover]
proof fn slot_radix(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Plain, word: u64, s: Seq<u8>)
    -> (q: Plain)
    requires row_code(fs, bytes, w), m.id == w.row, m.pc == 80, m.l.len() == 24, m.x == Words::Empty,
        m.l[11] == word, held(m.h, word), m.h[word as int] == cells(s), 2 <= s.len() <= u64::MAX,
    ensures m.leads(fs, bytes, Turn::Go(q)), q.paid <= m.paid + 31,
        q == (Plain { pc: 98, l: if s[0] == 48 && s[1] == 120 { m.l.update(14, 2).update(15, 16) } else { m.l },
            paid: q.paid, ..m }),
{
    hide(numeric);
    let e = Words::Empty;
    let one = s[0] == 48;
    let two = s[1] == 120;
    let a = slot_radix_byte(fs, bytes, w, m, word, s, 0, 48);
    let b = slot_radix_byte(fs, bytes, w, a, word, s, 1, 120);
    m.follow(fs, bytes, a, Turn::Go(b));
    bits(one, two);
    let c = Plain { pc: if one && two { 92 } else { 97 }, x: e, paid: b.paid + 5, ..b };
    assert(b.run(fs, bytes, 2) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 3); }
    m.follow(fs, bytes, b, Turn::Go(c));
    let mut d = c;
    if one && two {
        d = Plain { pc: 97, l: m.l.update(14, 2).update(15, 16), paid: c.paid + 4, ..c };
        assert(c.run(fs, bytes, 5) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 6); }
        m.follow(fs, bytes, c, Turn::Go(d));
    }
    let q = went(d, 98, 0);
    assert(d.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    m.follow(fs, bytes, d, Turn::Go(q));
    q
}

/// Read the digits. A literal has view 8 until a reference replaces it.
proof fn slot_numbered(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>) -> (q: Plain)
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), row_code(fs, bytes, w),
        p.id == w.row, p.pc == 98, p.l.len() == 24, p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128,
        held(p.h, p.l[11]), p.h[p.l[11] as int] == cells(s), s.len() <= u64::MAX,
        p.l[14] == operand_prefix(s).1, p.l[15] == operand_prefix(s).2,
    ensures still(p, q), q.paid <= p.paid + 230 * s.len() + 50, ({
        let (edge, start, radix) = operand_prefix(s);
        let raw = numeral(s, start as int, s.len() as int, radix) as u64;
        if number_valid(s, start, radix) { p.leads(fs, bytes, Turn::Go(q)) && q == (Plain { pc: 108,
            l: p.l.update(16, raw).update(18, raw).update(19, 8), paid: q.paid, ..p }) }
        else { p.leads(fs, bytes, Turn::Fail(p.l[12], q)) && q.id == w.number
            && q.pc == number_site(s, start as int, radix, start as int) }
    }),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(numeral);
    hide(number_valid);
    let e = Words::Empty;
    let (edge, start, radix) = operand_prefix(s);
    let raw = numeral(s, start as int, s.len() as int, radix) as u64;
    let a = slot_asked(fs, bytes, w, p);
    let b = number_call(fs, bytes, w, a, e, s, p.l[11], start, radix, p.l[12]);
    if !number_valid(s, start, radix) { p.follow(fs, bytes, a, Turn::Fail(p.l[12], b)); return b; }
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = slot_literal(fs, bytes, w, b, raw);
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}

proof fn slot_asked(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (a: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 98, p.l.len() == 24, p.x == Words::Empty,
    ensures p.leads(fs, bytes, Turn::Go(a)), fs[p.id as int].code@[102].kind == Kind::Call(w.number),
        a == (Plain { pc: 102, x: Words::Put(p.l[12], Box::new(Words::Put(p.l[15],
            Box::new(Words::Put(p.l[14], Box::new(Words::Put(p.l[11], Box::new(Words::Empty)))))))),
            paid: p.paid + 4, ..p }),
{
    let a = Plain { pc: 102, x: Words::Put(p.l[12], Box::new(Words::Put(p.l[15], Box::new(Words::Put(p.l[14],
        Box::new(Words::Put(p.l[11], Box::new(Words::Empty)))))))), paid: p.paid + 4, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 5); }
    a
}

proof fn slot_literal(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, b: Plain, raw: u64) -> (q: Plain)
    requires row_code(fs, bytes, w), b.id == w.row, b.pc == 103, b.l.len() == 24,
        b.x == Words::Put(raw, Box::new(Words::Empty)),
    ensures b.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 108, x: Words::Empty,
        l: b.l.update(16, raw).update(18, raw).update(19, 8), paid: b.paid + 5, ..b }),
{
    let q = Plain { pc: 108, x: Words::Empty, l: b.l.update(16, raw).update(18, raw).update(19, 8),
        paid: b.paid + 5, ..b };
    assert(b.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    q
}

/// A literal skips the reference block.
proof fn slot_tested(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, edge: bool) -> (q: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 108, p.l.len() == 24, p.l[13] == bit(edge),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == went(p, if edge { 110 } else { 143 }, 2),
{
    let q = went(p, if edge { 110 } else { 143 }, 2);
    assert(p.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    q
}

/// Compare the ordinal with the number of rows.
proof fn slot_compared(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 110, p.l.len() == 24, p.x == Words::Empty,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 115, paid: p.paid + 11,
        x: Words::Put(bit(p.l[16] < p.l[5] / 11), Box::new(Words::Empty)), ..p }),
{
    let q = Plain { pc: 115, paid: p.paid + 11,
        x: Words::Put(bit(p.l[16] < p.l[5] / 11), Box::new(Words::Empty)), ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    q
}

/// A reference must name an earlier row. Its value and view replace those
/// of a literal.
proof fn slot_resolved(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, edge: bool, c: Seq<u64>,
    k: u64) -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), p.id == w.row, p.pc == 108, p.l.len() == 24,
        p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, p.l[13] == bit(edge), p.l[9] == k, k < 3,
        held(p.h, p.l[1]), p.l[5] == c.len(), c.len() % 11 == 0, c.len() <= 45056,
        c.len() <= p.h[p.l[1] as int].len(), forall |i: int| 0 <= i < c.len() ==> p.h[p.l[1] as int][i] == c[i],
    ensures still(p, q), q.paid <= p.paid + 65, ({
        let raw = p.l[16];
        if !edge { p.leads(fs, bytes, Turn::Go(q)) && q == went(p, 143, 2) }
        else if raw >= c.len() / 11 { p.leads(fs, bytes, Turn::Fail(p.l[12], q)) && q.id == w.row && q.pc == 118 }
        else { p.leads(fs, bytes, Turn::Go(q)) && q == (Plain { pc: 143, paid: q.paid,
            l: p.l.update(17, (raw * 11) as u64).update(18, c[11 * raw + 8]).update(19, c[11 * raw + 9])
                .update(8, p.l[8] | (1u64 << k)), ..p }) }
    }),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(numeric);
    let e = Words::Empty;
    let raw = p.l[16];
    let a = slot_tested(fs, bytes, w, p, edge);
    if !edge { return a; }
    let low = raw < c.len() / 11;
    let b = slot_compared(fs, bytes, w, a);
    p.follow(fs, bytes, a, Turn::Go(b));
    neg_call(fs, bytes, w, b, e, bit(low));
    let d = gave(b, bit(!low), e, b.paid + 7);
    p.follow(fs, bytes, b, Turn::Go(d));
    if !low {
        let q = stopped(fs, bytes, d, 120);
        p.follow(fs, bytes, d, Turn::Fail(p.l[12], q));
        return q;
    }
    let g = passed(fs, bytes, d, 120);
    p.follow(fs, bytes, d, Turn::Go(g));
    let q = slot_fetched(fs, bytes, w, g, raw, c, k);
    p.follow(fs, bytes, g, Turn::Go(q));
    q
}

/// Load one cell of an earlier row: rows[l[17] + offset] into a slot.
proof fn cell_fetched(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, offset: u64, to: usize) -> (q: Plain)
    requires ({
            let c = code_of(fs, p);
            &&& c[p.pc as int].kind == Kind::Local(Local::Get(1)) && c[p.pc + 1].kind == Kind::Local(Local::Get(17))
            &&& c[p.pc + 2].kind == Kind::Local(Local::Push(offset)) && c[p.pc + 3].kind == Kind::Op(0)
            &&& c[p.pc + 4].kind == Kind::Op(14) && c[p.pc + 5].kind == Kind::Local(Local::Set(to))
        }), p.l.len() == 24, to < 24, p.pc + 6 <= usize::MAX, held(p.h, p.l[1]),
        p.l[17] + offset < p.h[p.l[1] as int].len(), p.l[17] + offset <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: (p.pc + 6) as usize, paid: p.paid + 12,
        l: p.l.update(to as int, p.h[p.l[1] as int][p.l[17] + offset]), ..p }),
{
    let v = p.h[p.l[1] as int][p.l[17] + offset];
    let q = Plain { pc: (p.pc + 6) as usize, paid: p.paid + 12, l: p.l.update(to as int, v), ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 7); }
    q
}

proof fn slot_marked(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, d: Plain, k: u64) -> (q: Plain)
    requires row_code(fs, bytes, w), d.id == w.row, d.pc == 136, d.l.len() == 24, d.l[9] == k, k < 3,
    ensures d.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 143, paid: d.paid + 12,
        l: d.l.update(8, d.l[8] | (1u64 << k)), ..d }),
{
    hide(numeric);
    let m = 1u64 << k;
    let refs = d.l[8] | m;
    assert(numeric(5, 1, k) == Some(m) && numeric(8, d.l[8], m) == Some(refs)) by { reveal(numeric); }
    let q = Plain { pc: 143, paid: d.paid + 12, l: d.l.update(8, refs), ..d };
    assert(d.run(fs, bytes, 7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 8); }
    q
}

proof fn slot_scaled(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, g: Plain) -> (a: Plain)
    requires row_code(fs, bytes, w), g.id == w.row, g.pc == 120, g.l.len() == 24, g.l[16] <= 4096,
    ensures g.leads(fs, bytes, Turn::Go(a)),
        a == (Plain { pc: 124, l: g.l.update(17, (g.l[16] * 11) as u64), paid: g.paid + 7, ..g }),
{
    let a = Plain { pc: 124, l: g.l.update(17, (g.l[16] * 11) as u64), paid: g.paid + 7, ..g };
    assert(g.run(fs, bytes, 4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 5); }
    a
}

proof fn slot_fetched(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, g: Plain, raw: u64, c: Seq<u64>,
    k: u64) -> (q: Plain)
    requires row_code(fs, bytes, w), g.id == w.row, g.pc == 120, g.l.len() == 24, g.x == Words::Empty,
        g.l[16] == raw, g.l[9] == k, k < 3, held(g.h, g.l[1]), 11 * raw + 9 < c.len() <= 45056,
        c.len() <= g.h[g.l[1] as int].len(),
        forall |i: int| 0 <= i < c.len() ==> #[trigger] g.h[g.l[1] as int][i] == c[i],
    ensures g.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 143, paid: g.paid + 43,
        l: g.l.update(17, (raw * 11) as u64).update(18, c[11 * raw + 8]).update(19, c[11 * raw + 9])
            .update(8, g.l[8] | (1u64 << k)), ..g }),
{
    hide(Plain::turn);
    hide(Plain::run);
    let a = slot_scaled(fs, bytes, w, g);
    let b = cell_fetched(fs, bytes, a, 8, 18);
    g.follow(fs, bytes, a, Turn::Go(b));
    let d = cell_fetched(fs, bytes, b, 9, 19);
    g.follow(fs, bytes, b, Turn::Go(d));
    let q = slot_marked(fs, bytes, w, d, k);
    g.follow(fs, bytes, d, Turn::Go(q));
    q
}

proof fn pile_five(a: u64, b: u64, c: u64, d: u64, g: u64, x: Words)
    ensures piled(seq![a, b, c, d, g], x) == Words::Put(g, Box::new(Words::Put(d, Box::new(
        piled(seq![a, b, c], x))))),
{
    reveal_with_fuel(piled, 3);
    assert(seq![a, b, c, d, g].drop_last() =~= seq![a, b, c, d]);
    assert(seq![a, b, c, d].drop_last() =~= seq![a, b, c]);
}

/// Append a slot to a buffer: buffer, word, push.
pub(super) proof fn appended(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, b: usize, i: usize) -> (q: Plain)
    requires ({
            let c = code_of(fs, p);
            &&& c[p.pc as int].kind == Kind::Local(Local::Get(b)) && c[p.pc + 1].kind == Kind::Local(Local::Get(i))
            &&& c[p.pc + 2].kind == Kind::Op(16)
        }), p.pc + 3 <= usize::MAX, b < p.l.len(), i < p.l.len(), held(p.h, p.l[b as int]),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: (p.pc + 3) as usize, used: p.used + 1,
        h: p.h.update(p.l[b as int] as int, p.h[p.l[b as int] as int].push(p.l[i as int])),
        paid: p.paid + 5, ..p }),
{
    let q = Plain { pc: (p.pc + 3) as usize, used: p.used + 1,
        h: p.h.update(p.l[b as int] as int, p.h[p.l[b as int] as int].push(p.l[i as int])), paid: p.paid + 5, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
    q
}

proof fn slot_loaded(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (a: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 143, p.l.len() == 24, p.x == Words::Empty,
    ensures p.leads(fs, bytes, Turn::Go(a)), a == (Plain { pc: 148, paid: p.paid + 5,
        x: piled(seq![p.l[6], p.l[7], p.l[9], p.l[18], p.l[13]], Words::Empty), ..p }),
{
    pile_five(p.l[6], p.l[7], p.l[9], p.l[18], p.l[13], Words::Empty);
    pile_three(p.l[6], p.l[7], p.l[9], Words::Empty);
    let a = Plain { pc: 148, paid: p.paid + 5, x: Words::Put(p.l[13], Box::new(Words::Put(p.l[18],
        Box::new(Words::Put(p.l[9], Box::new(Words::Put(p.l[7], Box::new(Words::Put(p.l[6],
        Box::new(Words::Empty)))))))))), ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    a
}

/// A set flag stops at the message in slot 12: if, get 12, fail.
pub(super) proof fn stopped(fs: Seq<Function>, bytes: Seq<u8>, c: Plain, to: usize) -> (q: Plain)
    requires ({
            let d = code_of(fs, c);
            &&& d[c.pc as int].kind == Kind::If(to) && d[c.pc + 1].kind == Kind::Local(Local::Get(12))
            &&& d[c.pc + 2].kind == Kind::Op(23)
        }), c.pc + 3 <= usize::MAX, c.l.len() == 24, c.x == Words::Put(1, Box::new(Words::Empty)),
    ensures c.leads(fs, bytes, Turn::Fail(c.l[12], q)), still(c, q), q.id == c.id, q.pc == c.pc + 2,
        q.paid == c.paid + 4,
{
    let q = Plain { pc: (c.pc + 2) as usize, x: Words::Empty, paid: c.paid + 4, ..c };
    assert(c.run(fs, bytes, 3) == Turn::Fail(c.l[12], q)) by { reveal_with_fuel(Plain::run, 4); }
    q
}

pub(super) proof fn passed(fs: Seq<Function>, bytes: Seq<u8>, c: Plain, to: usize) -> (q: Plain)
    requires code_of(fs, c)[c.pc as int].kind == Kind::If(to), c.x == Words::Put(0, Box::new(Words::Empty)),
    ensures c.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: to, x: Words::Empty, paid: c.paid + 1, ..c }),
{
    let q = Plain { pc: to, x: Words::Empty, paid: c.paid + 1, ..c };
    one_step(fs, bytes, c, q);
    q
}

/// Check the value against the operation, then store raw word and view.
proof fn slot_accepted(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, op: u64, k: u64, value: u64,
    edge: bool) -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), p.id == w.row, p.pc == 143, p.l.len() == 24,
        p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, 1 <= op <= 33, k < 3,
        p.l[6] == op, p.l[7] == machine_arity(op), p.l[9] == k, p.l[18] == value, p.l[13] == bit(edge),
        held(p.h, p.l[1]), held(p.h, p.l[20]), p.l[1] != p.l[20],
    ensures q.paid <= p.paid + 525, if accepts_slot(op, k, value, edge) {
        p.leads(fs, bytes, Turn::Go(q)) && q == (Plain { pc: 160, used: p.used + 2, paid: q.paid,
            h: p.h.update(p.l[1] as int, p.h[p.l[1] as int].push(p.l[16]))
                .update(p.l[20] as int, p.h[p.l[20] as int].push(p.l[19])), ..p })
    } else { p.leads(fs, bytes, Turn::Fail(p.l[12], q)) && still(p, q) && q.id == w.row && q.pc == 152 },
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(accepts_slot);
    let e = Words::Empty;
    let ok = accepts_slot(op, k, value, edge);
    let n = machine_arity(op);
    let a = slot_loaded(fs, bytes, w, p);
    assert(slot_fact(fs, w.accepts, op, k, edge, value));
    let t = computed(fs, bytes, a, e, w.accepts, seq![op, n, k, value, edge as u64], bit(ok));
    let b = gave(a, bit(ok), e, t);
    p.follow(fs, bytes, a, Turn::Go(b));
    neg_call(fs, bytes, w, b, e, bit(ok));
    let c = gave(b, bit(!ok), e, b.paid + 7);
    p.follow(fs, bytes, b, Turn::Go(c));
    if !ok {
        let q = stopped(fs, bytes, c, 154);
        p.follow(fs, bytes, c, Turn::Fail(p.l[12], q));
        return q;
    }
    let d = passed(fs, bytes, c, 154);
    p.follow(fs, bytes, c, Turn::Go(d));
    let g = appended(fs, bytes, d, 1, 16);
    p.follow(fs, bytes, d, Turn::Go(g));
    let q = appended(fs, bytes, g, 20, 19);
    p.follow(fs, bytes, g, Turn::Go(q));
    q
}

/// Store the value under the name x, y or z.
proof fn slot_put(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, j: u64) -> (q: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 160 + 7 * j, j < 3, p.l.len() == 24,
        p.x == Words::Empty,
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 9, q == (Plain { pc: (167 + 7 * j) as usize,
        l: if p.l[9] == j { p.l.update(21 + j, p.l[18]) } else { p.l }, paid: q.paid, ..p }),
{
    let to = (167 + 7 * j) as usize;
    let a = test_slot(fs, bytes, p, 9, j, to);
    if p.l[9] != j { return a; }
    let q = Plain { pc: to, l: p.l.update(21 + j, p.l[18]), paid: a.paid + 2, ..a };
    assert(a.run(fs, bytes, 3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
    p.follow(fs, bytes, a, Turn::Go(q));
    q
}

/// Keep the operand and go back to the head, or leave after the third.
proof fn slot_closed(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, k: u64) -> (q: Plain)
    requires row_code(fs, bytes, w), p.id == w.row, p.pc == 160, p.l.len() == 24, p.x == Words::Empty,
        p.l[9] == k, k < 3, p.l[10] == k + 1,
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 40,
        q == (Plain { pc: if k == 2 { 190 } else { 38 },
            l: p.l.update(21 + k, p.l[18]).update(9, (k + 1) as u64), paid: q.paid, ..p }),
{
    hide(Plain::turn);
    hide(Plain::run);
    let a = slot_put(fs, bytes, w, p, 0);
    let b = slot_put(fs, bytes, w, a, 1);
    p.follow(fs, bytes, a, Turn::Go(b));
    let c = slot_put(fs, bytes, w, b, 2);
    p.follow(fs, bytes, b, Turn::Go(c));
    assert(c.l == p.l.update(21 + k, p.l[18]));
    let d = Plain { pc: 183, l: c.l.update(9, (k + 1) as u64), paid: c.paid + 2, ..c };
    assert(c.run(fs, bytes, 2) == Turn::Go(d)) by {
        reveal_with_fuel(Plain::run, 3);
        reveal(Plain::turn);
    }
    p.follow(fs, bytes, c, Turn::Go(d));
    let g = test_slot(fs, bytes, d, 9, 3, 189);
    p.follow(fs, bytes, d, Turn::Go(g));
    let q = went(g, if k == 2 { 190 } else { 38 }, 0);
    assert(g.run(fs, bytes, 1) == Turn::Go(q)) by {
        reveal_with_fuel(Plain::run, 2);
        reveal(Plain::turn);
    }
    p.follow(fs, bytes, g, Turn::Go(q));
    q
}

/// The first refusal of operand k, from the text and the earlier rows.
pub(super) open spec fn slot_outcome(w: Parser, r: Row, k: int) -> Result<Slot, (usize, int)> {
    if k + 1 >= r.f.len() { Err((w.row, 58)) } else { slot_read(w, r.op, k as u64, r.f[k + 1], r.base) }
}

pub(super) open spec fn slot_ticks(r: Row, k: int) -> int {
    if k + 1 < r.f.len() { (230 * r.f[k + 1].len() + 820) as int } else { 60 }
}

/// Both answers for one operand. Every token takes exactly one of them.
pub(super) proof fn slot_pass(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, r: Row, got: Seq<Slot>)
    -> (v: (u64, Plain))
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), row_code(fs, bytes, w),
        r.at(p, w, 38, got), got.len() < 3, got.len() < r.f.len(),
    ensures v.1.paid <= p.paid + slot_ticks(r, got.len() as int), v.1.used <= p.used + 85,
        match slot_outcome(w, r, got.len() as int) {
            Ok(s) => p.leads(fs, bytes, Turn::Go(v.1)) && v.1.rest == p.rest && v.1.depth == p.depth
                && r.at(v.1, w, if got.len() == 2 { 190 } else { 38 }, got.push(s)),
            Err(site) => p.leads(fs, bytes, Turn::Fail(v.0, v.1)) && v.1.id == site.0 && v.1.pc == site.1
                && refused(p, v.0, v.1, slot_text(got.len() as u64, r.line)) && v.1.h.len() == p.h.len() + 2,
        },
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(numeric);
    hide(accepts_slot);
    let k = got.len() as u64;
    let err = p.h.len() as u64;
    let text = slot_text(k, r.line);
    let a = slot_message(fs, bytes, w, p, k, r.line);
    assert(a.h[err as int] == cells(text));
    assert(a.h[r.t as int] == r.old[r.t as int]);
    let b = slot_missing(fs, bytes, w, a);
    if k + 1 == r.f.len() { p.follow(fs, bytes, a, Turn::Fail(err, b)); return (err, b); }
    p.follow(fs, bytes, a, Turn::Go(b));
    let s = r.f[k + 1];
    let word = r.token(k + 1);
    assert(a.h[word as int] == r.old[word as int]);
    let c = slot_prefixed(fs, bytes, w, b, word, s);
    p.follow(fs, bytes, b, Turn::Go(c));
    let d = slot_numbered(fs, bytes, w, c, s);
    let (edge, start, radix) = operand_prefix(s);
    if !number_valid(s, start, radix) { p.follow(fs, bytes, c, Turn::Fail(err, d)); return (err, d); }
    p.follow(fs, bytes, c, Turn::Go(d));
    let raw = d.l[16];
    let store = a.h[r.rows as int];
    assert(store == r.base + seq![r.op, 0u64] + raws(got));
    assert forall |i: int| 0 <= i < r.base.len() implies store[i] == r.base[i] by {}
    let g = slot_resolved(fs, bytes, w, d, edge, r.base, k);
    if edge && raw >= r.base.len() / 11 { p.follow(fs, bytes, d, Turn::Fail(err, g)); return (err, g); }
    p.follow(fs, bytes, d, Turn::Go(g));
    let value = if edge { r.base[11 * raw + 8] } else { raw };
    let view = if edge { r.base[11 * raw + 9] } else { 8 };
    let m = slot_accepted(fs, bytes, w, g, r.op, k, value, edge);
    if !accepts_slot(r.op, k, value, edge) { p.follow(fs, bytes, g, Turn::Fail(err, m)); return (err, m); }
    p.follow(fs, bytes, g, Turn::Go(m));
    let q = slot_closed(fs, bytes, w, m, k);
    p.follow(fs, bytes, m, Turn::Go(q));
    let one = Slot { raw, value, view, edge };
    let now = got.push(one);
    slot_kept(r, p, a, q, got, one);
    (0, q)
}

/// The invariant after an operand was kept.
proof fn slot_kept(r: Row, p: Plain, a: Plain, q: Plain, got: Seq<Slot>, one: Slot)
    requires r.given(), r.heap(p.h, got), r.slots(p.l, got), got.len() < 3, 1 <= r.op <= 33,
        a.h.len() == p.h.len() + 2, forall |j: int| 0 <= j < p.h.len() ==> #[trigger] a.h[j] == p.h[j],
        q.h == a.h.update(r.rows as int, a.h[r.rows as int].push(one.raw))
            .update(r.views() as int, a.h[r.views() as int].push(one.view)),
        q.l.len() == 24, forall |j: int| 0 <= j < 24 && j != 8 && j != 9 && !(10 <= j < 20) && j != 21 + got.len() as int
            ==> #[trigger] q.l[j] == p.l[j],
        q.l[9] == got.len() + 1, q.l[21 + got.len() as int] == one.value,
        q.l[8] == if one.edge { p.l[8] | (1u64 << got.len() as u64) } else { p.l[8] },
    ensures r.heap(q.h, got.push(one)), r.slots(q.l, got.push(one)),
{
    let now = got.push(one);
    assert(now.drop_last() =~= got);
    assert(raws(now) =~= raws(got).push(one.raw));
    assert(codes(now) =~= codes(got).push(one.view));
    assert(q.h[r.rows as int] =~= r.base + seq![r.op, 0u64] + raws(now));
    assert forall |j: int| 0 <= j < r.old.len() && j != r.rows implies #[trigger] q.h[j] == r.old[j] by {
        assert(a.h[j] == p.h[j]);
    }
    assert forall |j: int| 0 <= j < now.len() implies #[trigger] q.l[21 + j] == now[j].value by {
        if j < got.len() { assert(q.l[21 + j] == p.l[21 + j]); }
    }
}
}
