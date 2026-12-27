//! parse on every byte string within the input limit. It returns the packed
//! rows, or it stops at one named instruction. The text decides which.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::row_code::*;
use super::helper_progress::*;
use super::number_progress::*;
use super::layout_progress::*;
use super::slot_progress::*;
use super::row_progress::*;
use super::line_progress::*;
use super::field_progress::*;
use super::replay_link::*;
use crate::business_graph::row_domain;
use crate::business_input::{front_id, lookup_agrees};

verus! {
/// The number of fields that fields_of keeps from the line at p.
pub(super) open spec fn word_count(s: Seq<u8>, p: int) -> nat {
    if source_field(s, p, 0).len() == 0 { 0 }
    else if source_field(s, p, 1).len() == 0 { 1 }
    else if source_field(s, p, 2).len() == 0 { 2 }
    else if source_field(s, p, 3).len() == 0 { 3 }
    else if source_field(s, p, 4).len() == 0 { 4 }
    else { 5 }
}

pub(super) open spec fn words(s: Seq<u8>, p: int) -> Seq<Seq<u8>> {
    Seq::new(word_count(s, p), |j: int| source_field(s, p, j as nat))
}

/// What a row reads from the text. Handles do not matter for the outcome.
pub(super) open spec fn text_row(f: Seq<Seq<u8>>, table: Seq<Seq<u8>>, base: Seq<u64>, line: int) -> Row {
    Row { t: 0, rows: 0, line: line as u64, op: front_id(NAME_INDEX@, table, f[0]), f, base, old: seq![] }
}

proof fn stop_after(s: Seq<u8>, p: int, end: int, mode: Scan)
    ensures stop(s, p, end, mode) >= p, p <= end ==> stop(s, p, end, mode) <= end,
    decreases end - p,
{
    if p < end && crate::business_input::continues(s[p], mode) { stop_after(s, p + 1, end, mode); }
}

/// The result of parse from byte p on, with the rows so far and the number
/// of lines before p.
pub(super) open spec fn file_outcome(w: Parser, s: Seq<u8>, table: Seq<Seq<u8>>, base: Seq<u64>, p: int,
    line: int) -> Result<Seq<u64>, Refusal>
    decreases s.len() + 1 - p via file_shrinks
{
    if p >= s.len() {
        if base.len() == 0 { Err(Refusal { id: w.parse, pc: 48, text: NO_ROWS@ }) } else { Ok(base) }
    } else {
        let next = line_limit(s, p) + 1;
        let f = words(s, p);
        if f.len() == 0 { file_outcome(w, s, table, base, next, line + 1) } else {
            match row_outcome(w, text_row(f, table, base, line + 1)) {
                Err(e) => Err(e),
                Ok(c) => file_outcome(w, s, table, base + c, next, line + 1),
            }
        }
    }
}

#[via_fn]
proof fn file_shrinks(w: Parser, s: Seq<u8>, table: Seq<Seq<u8>>, base: Seq<u64>, p: int, line: int)
{
    stop_after(s, p, s.len() as int, Scan::Line);
}

/// Equal text gives equal outcomes for any handles.
proof fn row_same(w: Parser, a: Row, b: Row)
    requires a.line == b.line, a.op == b.op, a.f == b.f, a.base == b.base,
    ensures row_outcome(w, a) == row_outcome(w, b),
{
    hide(slot_read);
    hide(row_view);
    hide(row_domain);
    hide(row_value);
    hide(view_site);
    assert(slots_read(w, a) =~= slots_read(w, b));
}

/// Fields lie one after another inside the content of the line.
pub(super) proof fn fields_fit(s: Seq<u8>, p: int)
    requires 0 <= p <= s.len(),
    ensures p <= content_limit(s, p) <= line_limit(s, p) <= s.len(),
        source_field(s, p, 0).len() + source_field(s, p, 1).len() + source_field(s, p, 2).len()
            + source_field(s, p, 3).len() <= content_limit(s, p) - p,
        forall |k: nat| k < 4 ==> #[trigger] source_field(s, p, k).len() <= content_limit(s, p) - p,
{
    extent(s, p, s.len() as int, Scan::Line);
    extent(s, p, line_limit(s, p), Scan::Content);
    let end = content_limit(s, p);
    reveal_with_fuel(field_at, 5);
    let a = field_at(s, p, end, 0);
    extent(s, p, end, Scan::Blank);
    extent(s, a.0, end, Scan::Word);
    let b = field_at(s, p, end, 1);
    extent(s, a.1, end, Scan::Blank);
    extent(s, b.0, end, Scan::Word);
    let c = field_at(s, p, end, 2);
    extent(s, b.1, end, Scan::Blank);
    extent(s, c.0, end, Scan::Word);
    let d = field_at(s, p, end, 3);
    extent(s, c.1, end, Scan::Blank);
    extent(s, d.0, end, Scan::Word);
}

/// Budgets that a file still needs from byte p on.
pub(super) open spec fn ticks_left(s: Seq<u8>, base: Seq<u64>, p: int) -> int {
    460 * (s.len() + 1 - p) + 7200 * (4097 - base.len() / 11)
}

pub(super) open spec fn cells_left(s: Seq<u8>, base: Seq<u64>, p: int) -> int {
    3 * (s.len() + 1 - p) + 500 * (4097 - base.len() / 11)
}

pub(super) open spec fn handles_left(s: Seq<u8>, base: Seq<u64>, p: int) -> int {
    s.len() + 1 - p + 16 * (4097 - base.len() / 11)
}

/// The parts of a call of parse that never change.
pub(super) struct File {
    pub s: Seq<u8>,
    pub src: u64,
    pub names: u64,
    pub table: Seq<Seq<u8>>,
    pub old: Seq<Seq<u64>>,
}

impl File {
    pub(super) open spec fn rows(self) -> u64 { self.old.len() as u64 }

    pub(super) open spec fn given(self) -> bool {
        &&& self.s.len() <= 524288 && held(self.old, self.src) && self.old[self.src as int] == cells(self.s)
        &&& named_at(self.old, self.names, self.table) && self.table.len() <= 33
        &&& self.old.len() + 700_000 < u64::MAX
        &&& forall |word: Seq<u8>| #[trigger] lookup_agrees(NAME_INDEX@, self.table, word)
    }

    /// The heap between two lines.
    pub(super) open spec fn heap(self, h: Seq<Seq<u64>>, base: Seq<u64>) -> bool {
        &&& self.old.len() + 2 <= h.len() && h[self.old.len() as int] == base && rows_shaped(base)
        &&& h[self.old.len() as int + 1] == cells(NAME_INDEX@)
        &&& forall |j: int| 0 <= j < self.old.len() ==> #[trigger] h[j] == self.old[j]
    }

    /// parse at one instruction of its loop.
    pub(super) open spec fn at(self, p: Plain, w: Parser, pc: int, base: Seq<u64>) -> bool {
        &&& p.id == w.parse && p.pc == pc && p.x == Words::Empty && p.rest is Above && p.l.len() == 8
        &&& 0 <= p.depth && p.depth + p.id < 128
        &&& self.given() && self.heap(p.h, base)
        &&& p.l[0] == self.src && p.l[1] == self.names && p.l[2] == self.old.len()
        &&& p.l[7] == self.old.len() + 1
    }
}

/// The function table facts for a file.
pub(super) open spec fn reads(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    parser_code(fs, bytes, w) && field_sites(fs, w.parse, w.line, w.fields, w.row)
}

/// The loop test: another byte, or the end of the file.
proof fn file_test(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, n: u64) -> (q: Plain)
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), parse_code(fs, bytes, w), p.id == w.parse,
        p.pc == 5, p.l.len() == 8,
        p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, held(p.h, p.l[0]),
        p.h[p.l[0] as int].len() == n,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == went(p, if p.l[3] < n { 13 } else { 43 }, 17),
{
    let e = Words::Empty;
    let more = p.l[3] < n;
    let a = Plain { pc: 9, x: Words::Put(bit(more), Box::new(e)), paid: p.paid + 9, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 5); }
    neg_call(fs, bytes, w, a, e, bit(more));
    let b = gave(a, bit(!more), e, a.paid + 7);
    p.follow(fs, bytes, a, Turn::Go(b));
    if more {
        let q = went(p, 13, 17);
        one_step(fs, bytes, b, q);
        p.follow(fs, bytes, b, Turn::Go(q));
        q
    } else {
        let q = went(p, 43, 17);
        assert(b.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
        p.follow(fs, bytes, b, Turn::Go(q));
        q
    }
}

/// Count the line and ask for its end.
proof fn file_line(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires parse_code(fs, bytes, w), p.id == w.parse, p.pc == 13, p.l.len() == 8, p.x == Words::Empty,
        p.l[4] < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 19, l: p.l.update(4, (p.l[4] + 1) as u64),
        x: Words::Put(p.l[3], Box::new(Words::Put(p.l[0], Box::new(Words::Empty)))), paid: p.paid + 9, ..p }),
{
    let q = Plain { pc: 19, l: p.l.update(4, (p.l[4] + 1) as u64),
        x: Words::Put(p.l[3], Box::new(Words::Put(p.l[0], Box::new(Words::Empty)))), paid: p.paid + 9, ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 7); }
    q
}

/// Ask for the fields of the line.
proof fn file_fields(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, lf: u64) -> (q: Plain)
    requires parse_code(fs, bytes, w), p.id == w.parse, p.pc == 20, p.l.len() == 8,
        p.x == Words::Put(lf, Box::new(Words::Empty)),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 25, l: p.l.update(5, lf), paid: p.paid + 5,
        x: Words::Put(1, Box::new(Words::Put(lf, Box::new(Words::Put(p.l[3], Box::new(Words::Put(p.l[0],
            Box::new(Words::Empty)))))))), ..p }),
{
    let q = Plain { pc: 25, l: p.l.update(5, lf), paid: p.paid + 5,
        x: Words::Put(1, Box::new(Words::Put(lf, Box::new(Words::Put(p.l[3], Box::new(Words::Put(p.l[0],
            Box::new(Words::Empty)))))))), ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    q
}

/// A line without fields skips the row.
proof fn file_skip(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, t: u64, n: u64) -> (q: Plain)
    requires parse_code(fs, bytes, w), p.id == w.parse, p.pc == 26, p.l.len() == 8,
        p.x == Words::Put(t, Box::new(Words::Empty)), held(p.h, t), p.h[t as int].len() == n,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: if n == 0 { 38 } else { 30 },
        l: p.l.update(6, t), x: Words::Empty, paid: p.paid + 6, ..p }),
{
    let q = Plain { pc: if n == 0 { 38 } else { 30 }, l: p.l.update(6, t), x: Words::Empty,
        paid: p.paid + 6, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 5); }
    q
}

/// Pass the table, the rows and the line to parse_row.
proof fn file_row(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires parse_code(fs, bytes, w), p.id == w.parse, p.pc == 30, p.l.len() == 8, p.x == Words::Empty,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 35, paid: p.paid + 5,
        x: Words::Put(p.l[4], Box::new(Words::Put(p.l[7], Box::new(Words::Put(p.l[1], Box::new(Words::Put(p.l[2],
            Box::new(Words::Put(p.l[6], Box::new(Words::Empty)))))))))), ..p }),
{
    let q = Plain { pc: 35, paid: p.paid + 5,
        x: Words::Put(p.l[4], Box::new(Words::Put(p.l[7], Box::new(Words::Put(p.l[1], Box::new(Words::Put(p.l[2],
            Box::new(Words::Put(p.l[6], Box::new(Words::Empty)))))))))), ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    q
}

proof fn file_kept(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires parse_code(fs, bytes, w), p.id == w.parse, p.pc == 36, p.l.len() == 8,
        p.x == Words::Put(0, Box::new(Words::Empty)),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 38, x: Words::Empty, paid: p.paid + 2, ..p }),
{
    let q = Plain { pc: 38, x: Words::Empty, paid: p.paid + 2, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    q
}

/// Move the cursor behind the line and go back to the head.
proof fn file_next(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires parse_code(fs, bytes, w), p.id == w.parse, p.pc == 38, p.l.len() == 8, p.x == Words::Empty,
        p.l[5] < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 5, l: p.l.update(3, (p.l[5] + 1) as u64),
        paid: p.paid + 8, ..p }),
{
    let q = Plain { pc: 5, l: p.l.update(3, (p.l[5] + 1) as u64), paid: p.paid + 8, ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 7); }
    q
}

/// The end of the file: a program without rows stops here.
proof fn file_end(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, n: u64) -> (v: (u64, Plain))
    requires helper_code(fs, bytes, w), row_code(fs, bytes, w), parse_code(fs, bytes, w), p.id == w.parse,
        p.pc == 43, p.l.len() == 8,
        p.x == Words::Empty, 0 <= p.depth, p.depth + p.id < 128, held(p.h, p.l[2]), p.rest is Above,
        p.h[p.l[2] as int].len() == n, p.h.len() + 1 < u64::MAX,
    ensures v.1.paid <= p.paid + 16, v.1.used <= p.used + 13, v.1.h.len() <= p.h.len() + 1,
        if n == 0 { row_stops(fs, bytes, p, v, w.parse, 48, NO_ROWS@) }
        else { p.leads(fs, bytes, Turn::Go(v.1)) && v.1 == leaves(p, p.l[2], v.1.paid) },
{
    let e = Words::Empty;
    let a = Plain { pc: 45, x: Words::Put(n, Box::new(e)), paid: p.paid + 4, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    neg_call(fs, bytes, w, a, e, n);
    let b = gave(a, bit(n == 0), e, a.paid + 7);
    p.follow(fs, bytes, a, Turn::Go(b));
    if n == 0 {
        assert(NO_ROWS@.len() == 13);
        assert(cells(NO_ROWS@).len() == 13);
        let v = p.h.len() as u64;
        let q = Plain { pc: 48, x: e, h: p.h.push(cells(NO_ROWS@)), used: p.used + 13, paid: b.paid + 4, ..p };
        assert(b.run(fs, bytes, 3) == Turn::Fail(v, q)) by { reveal_with_fuel(Plain::run, 4); }
        p.follow(fs, bytes, b, Turn::Fail(v, q));
        (v, q)
    } else {
        let c = went(p, 50, 12);
        one_step(fs, bytes, b, c);
        p.follow(fs, bytes, b, Turn::Go(c));
        let q = leaves(p, p.l[2], p.paid + 13);
        assert(c.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
        p.follow(fs, bytes, c, Turn::Go(q));
        (0, q)
    }
}

/// The table of a line is its words, and parse_row may start from it.
proof fn line_table(c: File, h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, base: Seq<u64>, p: int, n: nat, line: u64)
    -> (r: Row)
    requires c.given(), c.heap(h, base), 0 <= p <= c.s.len(), n <= 5, h.len() + 60 < u64::MAX,
        g.len() == h.len() + 1 + n, grown(h, g), listed(g, h.len() as u64, c.s, p, n),
        n < 5 ==> source_field(c.s, p, n).len() == 0,
    ensures n == words(c.s, p).len(), named_at(g, c.names, c.table), c.heap(g, base),
        r == (Row { t: h.len() as u64, rows: c.old.len() as u64, line,
            op: front_id(NAME_INDEX@, c.table, words(c.s, p)[0]), f: words(c.s, p), base, old: g }),
        r.given(),
{
    let f = words(c.s, p);
    let t = h.len() as u64;
    let r = Row { t, rows: c.old.len() as u64, line, op: front_id(NAME_INDEX@, c.table, f[0]), f, base, old: g };
    assert forall |j: nat| j < n implies #[trigger] source_field(c.s, p, j).len() > 0 by {
        let w = g[t as int][j as int];
    }
    assert(n == word_count(c.s, p));
    fields_fit(c.s, p);
    assert(g[c.old.len() as int] == h[c.old.len() as int]);
    assert forall |j: int| 0 <= j < c.old.len() implies #[trigger] g[j] == c.old[j] by { assert(g[j] == h[j]); }
    assert(g[c.old.len() as int + 1] == h[c.old.len() as int + 1]);
    assert forall |j: int| 0 <= j < f.len() implies {
        &&& held(g, #[trigger] r.token(j)) && r.token(j) != r.rows
        &&& g[r.token(j) as int] == cells(f[j]) && 0 < f[j].len() <= u64::MAX
    } by {
        assert(g[t as int][j] == r.token(j));
        four_or_five(c.s, p, j as nat);
    }
    r
}

/// No field is longer than its line, the fifth one included.
proof fn four_or_five(s: Seq<u8>, p: int, k: nat)
    requires 0 <= p <= s.len(), k < 5,
    ensures source_field(s, p, k).len() <= s.len(),
{
    fields_fit(s, p);
    if k == 4 {
        reveal_with_fuel(field_at, 6);
        let end = content_limit(s, p);
        let a = field_at(s, p, end, 0);
        extent(s, p, end, Scan::Blank);
        extent(s, a.0, end, Scan::Word);
        let b = field_at(s, p, end, 1);
        extent(s, a.1, end, Scan::Blank);
        extent(s, b.0, end, Scan::Word);
        let c = field_at(s, p, end, 2);
        extent(s, b.1, end, Scan::Blank);
        extent(s, c.0, end, Scan::Word);
        let d = field_at(s, p, end, 3);
        extent(s, c.1, end, Scan::Blank);
        extent(s, d.0, end, Scan::Word);
        extent(s, d.1, end, Scan::Blank);
        extent(s, field_at(s, p, end, 4).0, end, Scan::Word);
    }
}

/// The two calls that read one line: its end, then its fields.
proof fn line_read(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: File, p: Plain, base: Seq<u64>, line: int)
    -> (r: (Plain, nat))
    requires reads(fs, bytes, w), c.at(p, w, 13, base), p.l[3] < c.s.len(), p.l[4] == line,
        0 <= line <= p.l[3], p.h.len() + 60 < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(r.0)), ({
        let from = p.l[3] as int;
        let q = r.0;
        &&& q.id == p.id && q.pc == 26 && q.x == Words::Put(p.h.len() as u64, Box::new(Words::Empty))
        &&& q.l == p.l.update(4, (line + 1) as u64).update(5, line_limit(c.s, from) as u64)
        &&& q.rest == p.rest && q.depth == p.depth && r.1 <= 5
        &&& q.h.len() == p.h.len() + 1 + r.1 && grown(p.h, q.h) && listed(q.h, p.h.len() as u64, c.s, from, r.1)
        &&& r.1 < 5 ==> source_field(c.s, from, r.1).len() == 0
        &&& q.used <= p.used + (content_limit(c.s, from) - from) + r.1
        &&& q.paid <= p.paid + 116 * (line_limit(c.s, from) - from) + 184 * r.1 + 80
    }),
{
    hide(Plain::turn);
    hide(Plain::run);
    parser_facts(fs, bytes, w);
    parse_calls(fs, w.parse, w.line, w.fields, w.row);
    let e = Words::Empty;
    let from = p.l[3] as int;
    fields_fit(c.s, from);
    let a = file_line(fs, bytes, w, p);
    line_returns(fs, bytes, w.line, a, e, c.s, c.src, from);
    let b = line_done(a, e, c.s, from);
    p.follow(fs, bytes, a, Turn::Go(b));
    let d = file_fields(fs, bytes, w, b, line_limit(c.s, from) as u64);
    p.follow(fs, bytes, b, Turn::Go(d));
    let (q, n) = fields_return(fs, bytes, w.fields, d, e, c.s, c.src, from);
    p.follow(fs, bytes, d, Turn::Go(q));
    (q, n)
}

/// One line of the file. It ends with the rows that the text determines.
proof fn line_pass(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: File, p: Plain, base: Seq<u64>, line: int)
    -> (v: (u64, Plain))
    requires reads(fs, bytes, w), c.at(p, w, 13, base), p.l[3] < c.s.len(), p.l[4] == line,
        0 <= line <= p.l[3], p.h.len() + 60 < u64::MAX,
    ensures v.1.used <= p.used + 3 * (line_limit(c.s, p.l[3] as int) - p.l[3]) + 500,
        p.l[3] <= line_limit(c.s, p.l[3] as int) <= c.s.len(), ({
        let from = p.l[3] as int;
        let next = line_limit(c.s, from) + 1;
        let f = words(c.s, from);
        let q = v.1;
        let out = row_outcome(w, text_row(f, c.table, base, line + 1));
        let now = if f.len() == 0 { base } else { base + out->Ok_0 };
        if f.len() > 0 && out is Err {
            &&& row_stops(fs, bytes, p, v, out->Err_0.id, out->Err_0.pc, out->Err_0.text)
            &&& q.paid <= p.paid + 460 * (next - from) + 7100 && q.h.len() <= p.h.len() + 16
        } else {
            &&& p.leads(fs, bytes, Turn::Go(q)) && c.at(Plain { h: q.h, ..q }, w, 5, now)
            &&& from < next <= c.s.len() + 1 && q.l[3] == next && q.l[4] == line + 1
            &&& q.rest == p.rest && q.depth == p.depth
            &&& if f.len() == 0 { q.paid <= p.paid + 460 * (next - from) - 20 && q.h.len() == p.h.len() + 1
                    && q.used <= p.used + 3 * (next - from) }
                else { now.len() == base.len() + 11 && q.paid <= p.paid + 460 * (next - from) + 7100
                    && q.h.len() <= p.h.len() + 16 }
        }
    }),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(row_outcome);
    hide(rows_shaped);
    parser_facts(fs, bytes, w);
    let e = Words::Empty;
    let from = p.l[3] as int;
    fields_fit(c.s, from);
    let (a, n) = line_read(fs, bytes, w, c, p, base, line);
    let t = p.h.len() as u64;
    let r = line_table(c, p.h, a.h, base, from, n, (line + 1) as u64);
    let b = file_skip(fs, bytes, w, a, t, n as u64);
    p.follow(fs, bytes, a, Turn::Go(b));
    let f = words(c.s, from);
    if n == 0 {
        let q = file_next(fs, bytes, w, b);
        p.follow(fs, bytes, b, Turn::Go(q));
        return (0, q);
    }
    let d = file_row(fs, bytes, w, b);
    p.follow(fs, bytes, b, Turn::Go(d));
    assert(lookup_agrees(NAME_INDEX@, c.table, f[0]));
    let g = row_call(fs, bytes, w, d, e, r, c.names, (c.old.len() + 1) as u64, c.table);
    let told = text_row(f, c.table, base, line + 1);
    row_same(w, r, told);
    row_weight(c.s, from);
    match row_outcome(w, told) {
        Err(_) => { p.follow(fs, bytes, d, Turn::Fail(g.0, g.1)); g },
        Ok(k) => {
            p.follow(fs, bytes, d, Turn::Go(g.1));
            let m = file_kept(fs, bytes, w, g.1);
            p.follow(fs, bytes, g.1, Turn::Go(m));
            let q = file_next(fs, bytes, w, m);
            p.follow(fs, bytes, m, Turn::Go(q));
            row_shaped(w, r, k);
            line_kept(c, a.h, q.h, base, k);
            (0, q)
        },
    }
}

/// parse_row leaves every old buffer but the rows.
proof fn line_kept(c: File, h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, base: Seq<u64>, k: Seq<u64>)
    requires c.heap(h, base), h.len() <= g.len(), g[c.old.len() as int] == base + k, rows_shaped(base + k),
        forall |j: int| 0 <= j < h.len() && j != c.old.len() ==> #[trigger] g[j] == h[j],
    ensures c.heap(g, base + k),
{
    assert(g[c.old.len() as int + 1] == h[c.old.len() as int + 1]);
    assert forall |j: int| 0 <= j < c.old.len() implies #[trigger] g[j] == c.old[j] by { assert(g[j] == h[j]); }
}

/// A complete row keeps the shape of the table.
proof fn row_shaped(w: Parser, r: Row, k: Seq<u64>)
    requires row_outcome(w, r) == Ok::<Seq<u64>, Refusal>(k), rows_shaped(r.base),
    ensures rows_shaped(r.base + k), k.len() == 11,
{
    hide(slot_read);
    hide(row_domain);
    hide(row_value);
    hide(row_view);
    let c = r.base + k;
    let n = r.base.len() as int;
    assert(c.len() == n + 11);
    assert(c[n + 9] == k[9]);
    assert(k[9] <= 7);
    assert forall |i: int| 0 <= i && 11 * i + 10 < c.len() implies #[trigger] c[11 * i + 9] <= 7 by {
        if 11 * i + 10 < n { assert(c[11 * i + 9] == r.base[11 * i + 9]); } else { assert(11 * i == n); }
    }
}

/// The price of a row in terms of its line.
proof fn row_weight(s: Seq<u8>, p: int)
    requires 0 <= p <= s.len(),
    ensures ({
        let f = words(s, p);
        let end = content_limit(s, p);
        row_ticks(f) <= 230 * (end - p) + 6000 && (f.len() > 0 ==> f[0].len() <= end - p)
    }),
{
    fields_fit(s, p);
    let f = words(s, p);
    assert(field_len(f, 1) <= source_field(s, p, 1).len());
    assert(field_len(f, 2) <= source_field(s, p, 2).len());
    assert(field_len(f, 3) <= source_field(s, p, 3).len());
}

pub(super) open spec fn file_stops(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: (u64, Plain), e: Refusal)
    -> bool {
    row_stops(fs, bytes, p, v, e.id, e.pc, e.text)
}

/// All lines from one cursor on.
proof fn file_run(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: File, p: Plain, base: Seq<u64>, line: int)
    -> (v: (u64, Plain))
    requires reads(fs, bytes, w), c.at(p, w, 5, base), p.l[3] <= c.s.len() + 1, p.l[4] == line,
        0 <= line <= p.l[3],
        p.h.len() + handles_left(c.s, base, p.l[3] as int) <= c.old.len() + 650_000,
    ensures v.1.paid <= p.paid + ticks_left(c.s, base, p.l[3] as int),
        v.1.used <= p.used + cells_left(c.s, base, p.l[3] as int),
        v.1.h.len() <= p.h.len() + handles_left(c.s, base, p.l[3] as int),
        match file_outcome(w, c.s, c.table, base, p.l[3] as int, line) {
            Err(e) => file_stops(fs, bytes, p, v, e),
            Ok(k) => p.leads(fs, bytes, Turn::Go(v.1))
                && v.1 == leaves(Plain { h: v.1.h, used: v.1.used, ..p }, c.rows(), v.1.paid)
                && v.1.h[c.old.len() as int] == k && k.len() > 0
                && c.old.len() < v.1.h.len()
                && forall |j: int| 0 <= j < c.old.len() ==> #[trigger] v.1.h[j] == c.old[j],
        },
    decreases c.s.len() + 1 - p.l[3],
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(row_outcome);
    parser_facts(fs, bytes, w);
    let from = p.l[3] as int;
    assert(cells(c.s).len() == c.s.len());
    let a = file_test(fs, bytes, w, p, c.s.len() as u64);
    if from >= c.s.len() {
        let b = file_end(fs, bytes, w, a, base.len() as u64);
        if base.len() == 0 { p.follow(fs, bytes, a, Turn::Fail(b.0, b.1)); }
        else { p.follow(fs, bytes, a, Turn::Go(b.1)); }
        return b;
    }
    let b = line_pass(fs, bytes, w, c, a, base, line);
    let f = words(c.s, from);
    let out = row_outcome(w, text_row(f, c.table, base, line + 1));
    if f.len() > 0 && out is Err { p.follow(fs, bytes, a, Turn::Fail(b.0, b.1)); return b; }
    p.follow(fs, bytes, a, Turn::Go(b.1));
    let now = if f.len() == 0 { base } else { base + out->Ok_0 };
    let q = b.1;
    assert(now.len() / 11 == base.len() / 11 + if f.len() == 0 { 0int } else { 1int });
    let v = file_run(fs, bytes, w, c, q, now, line + 1);
    match file_outcome(w, c.s, c.table, now, q.l[3] as int, line + 1) {
        Err(_) => { p.follow(fs, bytes, q, Turn::Fail(v.0, v.1)); },
        Ok(_) => { p.follow(fs, bytes, q, Turn::Go(v.1)); },
    }
    v
}

/// What the caller of parse finds. The rows are the first new buffer.
pub(super) open spec fn file_done(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: File, p: Plain, x: Words,
    v: (u64, Plain)) -> bool {
    match file_outcome(w, c.s, c.table, seq![], 0, 0) {
        Err(e) => file_stops(fs, bytes, p, v, e),
        Ok(k) => p.leads(fs, bytes, Turn::Go(v.1))
            && v.1 == gave(Plain { h: v.1.h, used: v.1.used, ..p }, c.rows(), x, v.1.paid)
            && c.old.len() < v.1.h.len() && v.1.h[c.old.len() as int] == k && k.len() > 0
            && forall |j: int| 0 <= j < c.old.len() ==> #[trigger] v.1.h[j] == c.old[j],
    }
}

/// Budgets of the whole parse for one input length.
pub(super) open spec fn file_ticks(n: nat) -> nat { 460 * n + 29_500_000 }

pub(super) open spec fn file_cells(n: nat) -> nat { 3 * n + 2_048_600 }

pub(super) open spec fn file_handles(n: nat) -> nat { n + 65_560 }

/// Every call of parse on a byte string within the input limit ends. There
/// is no condition on the bytes. The result is file_outcome of the text.
pub(super) proof fn parse_returns(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: File, p: Plain, x: Words)
    -> (v: (u64, Plain))
    requires reads(fs, bytes, w), calls(fs, p, w.parse), c.given(), c.old == p.h,
        p.x == Words::Put(c.names, Box::new(Words::Put(c.src, Box::new(x)))),
    ensures file_done(fs, bytes, w, c, p, x, v), v.1.paid <= p.paid + file_ticks(c.s.len()),
        v.1.used <= p.used + file_cells(c.s.len()), v.1.h.len() <= p.h.len() + file_handles(c.s.len()),
{
    hide(row_outcome);
    parser_facts(fs, bytes, w);
    let a = file_enter(fs, bytes, w, c, p, x);
    let v = file_run(fs, bytes, w, c, a, seq![], 0);
    match file_outcome(w, c.s, c.table, seq![], 0, 0) {
        Err(_) => { p.follow(fs, bytes, a, Turn::Fail(v.0, v.1)); },
        Ok(_) => { p.follow(fs, bytes, a, Turn::Go(v.1)); },
    }
    v
}

/// The call itself.
proof fn file_called(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words, src: u64, names: u64)
    -> (q: Plain)
    requires parse_code(fs, bytes, w), calls(fs, p, w.parse),
        p.x == Words::Put(names, Box::new(Words::Put(src, Box::new(x)))),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { id: w.parse, pc: 0, x: Words::Empty,
        l: seq![src, names, 0u64, 0, 0, 0, 0, 0], depth: p.depth + 1, paid: p.paid + 2,
        rest: Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }, ..p }),
{
    let q = Plain { id: w.parse, pc: 0, x: Words::Empty, l: seq![src, names, 0u64, 0, 0, 0, 0, 0],
        depth: p.depth + 1, paid: p.paid + 2,
        rest: Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(q)) by {
        reveal_with_fuel(top, 3);
        reveal_with_fuel(Plain::run, 2);
        assert(q.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    q
}

/// The name index comes from its own function.
proof fn file_index(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, b: Plain) -> (g: Plain)
    requires parse_code(fs, bytes, w), b.id == w.parse, b.pc == 2, b.l.len() == 8, b.x == Words::Empty,
        0 <= b.depth < 128, b.h.len() < u64::MAX,
    ensures b.leads(fs, bytes, Turn::Go(g)), g == gave(Plain { h: b.h.push(cells(NAME_INDEX@)),
        used: b.used + 64, ..b }, b.h.len() as u64, Words::Empty, b.paid + 1),
{
    let e = Words::Empty;
    let v = b.h.len() as u64;
    assert(NAME_INDEX@.len() == 64);
    assert(cells(NAME_INDEX@).len() == 64);
    let rest = Frames::Above { id: w.parse, pc: 2, x: e, l: b.l, rest: Box::new(b.rest) };
    let c = Plain { id: w.table, pc: 0, l: seq![], rest, depth: b.depth + 1, ..b };
    assert(b.run(fs, bytes, 1) == Turn::Go(c)) by {
        reveal_with_fuel(top, 1);
        reveal_with_fuel(Plain::run, 2);
        assert(c.l =~= b.turn(fs, bytes)->Go_0.l);
    }
    let d = Plain { pc: 1, x: Words::Put(v, Box::new(e)), h: b.h.push(cells(NAME_INDEX@)), used: b.used + 64,
        paid: b.paid + 1, ..c };
    one_step(fs, bytes, c, d);
    b.follow(fs, bytes, c, Turn::Go(d));
    let g = gave(Plain { h: d.h, used: d.used, ..b }, v, e, d.paid);
    one_step(fs, bytes, d, g);
    b.follow(fs, bytes, d, Turn::Go(g));
    g
}

/// Open the rows and the name index.
proof fn file_enter(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: File, p: Plain, x: Words) -> (q: Plain)
    requires parse_code(fs, bytes, w), calls(fs, p, w.parse), c.given(), c.old == p.h,
        p.x == Words::Put(c.names, Box::new(Words::Put(c.src, Box::new(x)))),
    ensures p.leads(fs, bytes, Turn::Go(q)), c.at(q, w, 5, seq![]), q.l[3] == 0, q.l[4] == 0,
        q.h.len() == p.h.len() + 2, q.used == p.used + 64, q.paid == p.paid + 8, q.depth == p.depth + 1,
        q.rest == (Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }),
{
    let e = Words::Empty;
    let v = p.h.len() as u64;
    let a = file_called(fs, bytes, w, p, x, c.src, c.names);
    let b = Plain { pc: 2, l: a.l.update(2, v), h: p.h.push(seq![]), paid: a.paid + 3, ..a };
    assert(a.run(fs, bytes, 2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, a, Turn::Go(b));
    let g = file_index(fs, bytes, w, b);
    p.follow(fs, bytes, b, Turn::Go(g));
    let q = Plain { pc: 5, x: e, l: b.l.update(7, (v + 1) as u64), paid: g.paid + 2, ..g };
    assert(g.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, g, Turn::Go(q));
    q
}

/// parse always ends in the replayer: every outcome that its contracts
/// allow is the one that the text determines.
pub(super) proof fn parse_always_returns(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, w: Parser,
    c: File, p: Plain, x: Words) -> (r: (nat, u64, Plain))
    requires reads(fs, bytes, w), poised(fs, total, m, p), calls(fs, p, w.parse), c.given(), c.old == p.h,
        p.x == Words::Put(c.names, Box::new(Words::Put(c.src, Box::new(x)))),
        p.paid + file_ticks(c.s.len()) <= total, p.h.len() + file_handles(c.s.len()) <= 2_000_001,
        p.used + file_cells(c.s.len()) <= 32_000_000,
    ensures file_done(fs, bytes, w, c, p, x, (r.1, r.2)),
        surely(fs, bytes, total, m, r.0, match file_outcome(w, c.s, c.table, seq![], 0, 0) {
            Ok(_) => Turn::Go(r.2),
            Err(_) => Turn::Fail(r.1, r.2),
        }),
{
    let v = parse_returns(fs, bytes, w, c, p, x);
    let o = match file_outcome(w, c.s, c.table, seq![], 0, 0) {
        Ok(_) => Turn::Go(v.1),
        Err(_) => Turn::Fail(v.0, v.1),
    };
    (carried(fs, bytes, total, m, p, o), v.0, v.1)
}
}
