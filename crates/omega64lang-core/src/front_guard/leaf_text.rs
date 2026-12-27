//! Seven functions that create buffers, use text constants or drop a word
//! return for every argument that meets the stated condition. A new handle
//! is the number of buffers at the call. A condition on that number says
//! that both streams exist and that the new handles are words.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{calls, gave};
use super::leaf_buffers::{word_call, word_cells};
use super::leaf_scalars::{at, binary_by, enter, goes, inner, last, load, moved, one, result, store};
use super::leaf_text_code::*;
use super::leaf_walks::{counted, drop_word, goes_walks, grown_live, head_literal, joins_buffer, literal, made,
    make_buffer, place_text, repeat, segment, stores, stores_walks, sum_same, walks, walks_back, walks_goes,
    walks_on, write_buffer, write_decimal, write_word};
use super::replay_link::{live, stream};
use crate::business_render::decimal;

verus! {
/// The words of a text constant. The range is in the table of strings.
pub(super) open spec fn part(a: int, b: int) -> Seq<u64> { cells(letters(a, b)) }

/// Both streams exist, and k more handles are words.
pub(super) open spec fn roomy(h: Seq<Seq<u64>>, k: nat) -> bool { 5 < h.len() && h.len() + k <= u64::MAX }

pub(super) open spec fn total(e: Seq<Seq<u64>>) -> nat { live(e, e.len()) }

/// c differs from b by the cells s at the end of the buffer a and by the
/// new buffers e. The running total counts both.
pub(super) open spec fn laid(b: Plain, c: Plain, a: u64, s: Seq<u64>, e: Seq<Seq<u64>>) -> bool {
    c.h == b.h.update(a as int, b.h[a as int] + s) + e && c.used == b.used + s.len() + total(e)
}

proof fn live_prefix(h: Seq<Seq<u64>>, e: Seq<Seq<u64>>, n: nat)
    requires n <= h.len(),
    ensures live(h + e, n) == live(h, n),
    decreases n,
{
    if n > 0 { live_prefix(h, e, (n - 1) as nat); }
}

pub(super) proof fn live_joined(h: Seq<Seq<u64>>, e: Seq<Seq<u64>>, n: nat)
    requires n <= e.len(),
    ensures live(h + e, h.len() + n) == live(h, h.len()) + live(e, n),
    decreases n,
{
    if n > 0 { live_joined(h, e, (n - 1) as nat); } else { live_prefix(h, e, h.len()); }
}

pub(super) proof fn laid_live(b: Plain, c: Plain, a: u64, s: Seq<u64>, e: Seq<Seq<u64>>)
    requires laid(b, c, a, s, e), held(b.h, a),
    ensures c.live() == b.live() + s.len() + total(e),
{
    let h = b.h.update(a as int, b.h[a as int] + s);
    grown_live(b, a, s);
    live_joined(h, e, e.len());
    assert((h + e).len() == h.len() + e.len());
}

pub(super) proof fn total_pushed(e: Seq<Seq<u64>>, t: Seq<u64>)
    ensures total(e.push(t)) == total(e) + t.len(),
{
    live_prefix(e, seq![t], e.len());
    assert(e + seq![t] =~= e.push(t));
}

/// The start of a stretch: nothing is added yet.
pub(super) proof fn laid_none(b: Plain, a: u64)
    requires held(b.h, a),
    ensures laid(b, b, a, seq![], seq![]),
{
    assert(b.h[a as int] + seq![] =~= b.h[a as int]);
    assert(b.h.update(a as int, b.h[a as int] + seq![]) + seq![] =~= b.h);
}

pub(super) proof fn laid_more(b: Plain, c: Plain, a: u64, s: Seq<u64>, e: Seq<Seq<u64>>, t: Seq<u64>)
    requires laid(b, c, a, s, e), held(b.h, a),
    ensures c.h[a as int] == b.h[a as int] + s, c.h.len() == b.h.len() + e.len(),
        c.h.update(a as int, c.h[a as int] + t) == b.h.update(a as int, b.h[a as int] + (s + t)) + e,
        forall |i: u64| i != a && held(b.h, i) ==> held(c.h, i) && #[trigger] c.h[i as int] == b.h[i as int],
{
    assert((b.h[a as int] + s) + t =~= b.h[a as int] + (s + t));
    assert(c.h.update(a as int, c.h[a as int] + t) =~= b.h.update(a as int, b.h[a as int] + (s + t)) + e);
}

/// A stretch of one function body that adds to one buffer. It starts at o
/// and runs inside the call that p makes. b is the state that the added
/// cells are compared with.
pub(super) struct Stretch {
    pub fs: Seq<Function>,
    pub bytes: Seq<u8>,
    pub p: Plain,
    pub id: usize,
    pub x: Words,
    pub l: Seq<u64>,
    pub o: Plain,
    pub b: Plain,
    pub a: u64,
}

impl Stretch {
    /// The state at pc with an empty stack, after the given ticks.
    pub(super) open spec fn seat(self, c: Plain, pc: int, ticks: int) -> Plain {
        Plain { h: c.h, used: c.used, ..inner(self.p, self.id, self.x, pc as usize, Words::Empty, self.l, ticks) }
    }

    pub(super) open spec fn stands(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>) -> bool {
        &&& walks(self.fs, self.bytes, self.o, n, c) && c == self.seat(c, pc, ticks) && 0 <= pc < 1000
        &&& laid(self.b, c, self.a, s, e) && held(self.b.h, self.a)
    }

    pub(super) open spec fn code(self, i: int) -> Kind { self.fs[self.id as int].code@[i].kind }

    /// Local i, a text constant, cat.
    proof fn text(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize, u: usize,
        v: usize) -> (q: Plain)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), self.l[i as int] == self.a, pc < 900,
            self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 2) == Kind::Op(17),
            spells(self.code(pc + 1), Kind::Text { start: u, end: v }, self.bytes, 0, 0),
            5 < self.b.h.len(), self.b.h.len() + e.len() <= u64::MAX,
        ensures self.stands(q, n + 3, pc + 3, ticks + 5, s + part(u as int, v as int),
            e.push(part(u as int, v as int))),
    {
        let t = part(u as int, v as int);
        let (start, end) = match self.code(pc + 1) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
        let h = c.h.len() as u64;
        let c1 = load(self.fs, self.bytes, c, i);
        let c2 = place_text(self.fs, self.bytes, c1, start, end);
        laid_more(self.b, c, self.a, s, e, t);
        assert(c2.h[self.a as int] == c.h[self.a as int]);
        assert(c2.h[h as int] == t);
        let q = write_buffer(self.fs, self.bytes, c2, self.a, h, Words::Empty);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_on(self.fs, self.bytes, self.o, n + 1, c1, 1, c2);
        walks_on(self.fs, self.bytes, self.o, n + 2, c2, 1, q);
        total_pushed(e, t);
        assert(q.h =~= c.h.update(self.a as int, c.h[self.a as int] + t).push(t));
        assert(q.h =~= self.b.h.update(self.a as int, self.b.h[self.a as int] + (s + t)) + e.push(t));
        q
    }

    /// Local i, a text constant, push. The buffer gets the new handle.
    proof fn handle(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize, u: usize,
        v: usize) -> (q: Plain)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), self.l[i as int] == self.a, pc < 900,
            self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 2) == Kind::Op(16),
            spells(self.code(pc + 1), Kind::Text { start: u, end: v }, self.bytes, 0, 0),
            !stream(self.a), self.b.h.len() + e.len() <= u64::MAX,
        ensures self.stands(q, n + 3, pc + 3, ticks + 5, s + seq![(self.b.h.len() + e.len()) as u64],
            e.push(part(u as int, v as int))),
    {
        let t = part(u as int, v as int);
        let (start, end) = match self.code(pc + 1) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
        let h = c.h.len() as u64;
        let c1 = load(self.fs, self.bytes, c, i);
        let c2 = place_text(self.fs, self.bytes, c1, start, end);
        laid_more(self.b, c, self.a, s, e, seq![h]);
        assert(c2.h[self.a as int] == c.h[self.a as int]);
        let q = write_word(self.fs, self.bytes, c2, self.a, h, Words::Empty);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_on(self.fs, self.bytes, self.o, n + 1, c1, 1, c2);
        walks_on(self.fs, self.bytes, self.o, n + 2, c2, 1, q);
        total_pushed(e, t);
        assert(q.h =~= c.h.update(self.a as int, c.h[self.a as int] + seq![h]).push(t));
        assert(q.h =~= self.b.h.update(self.a as int, self.b.h[self.a as int] + (s + seq![h])) + e.push(t));
        q
    }

    /// Local i, local j, cat. The source is another buffer.
    pub(super) proof fn buffer(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize, j: usize)
        -> (q: Plain)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), self.l[i as int] == self.a, j < self.l.len(),
            pc < 900, self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 1) == Kind::Local(Local::Get(j)),
            self.code(pc + 2) == Kind::Op(17), self.l[j as int] != self.a,
            joins_buffer(self.b.h, self.a, self.l[j as int]),
        ensures self.stands(q, n + 3, pc + 3, ticks + 5, s + self.b.h[self.l[j as int] as int], e),
    {
        let y = self.l[j as int];
        let c1 = load(self.fs, self.bytes, c, i);
        let c2 = load(self.fs, self.bytes, c1, j);
        laid_more(self.b, c, self.a, s, e, self.b.h[y as int]);
        assert(c.h[y as int] == self.b.h[y as int]);
        let q = write_buffer(self.fs, self.bytes, c2, self.a, y, Words::Empty);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_goes(self.fs, self.bytes, self.o, n + 1, c1, 1, c2);
        walks_on(self.fs, self.bytes, self.o, n + 2, c2, 1, q);
        q
    }

    /// Local i, local j, num.
    pub(super) proof fn number(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize, j: usize)
        -> (q: Plain)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), self.l[i as int] == self.a, j < self.l.len(),
            pc < 900, self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 1) == Kind::Local(Local::Get(j)),
            self.code(pc + 2) == Kind::Op(21),
        ensures self.stands(q, n + 3, pc + 3, ticks + 5, s + cells(decimal(self.l[j as int])), e),
    {
        let c1 = load(self.fs, self.bytes, c, i);
        let c2 = load(self.fs, self.bytes, c1, j);
        laid_more(self.b, c, self.a, s, e, cells(decimal(self.l[j as int])));
        let q = write_decimal(self.fs, self.bytes, c2, self.a, self.l[j as int], Words::Empty);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_goes(self.fs, self.bytes, self.o, n + 1, c1, 1, c2);
        walks_on(self.fs, self.bytes, self.o, n + 2, c2, 1, q);
        q
    }

    /// Local i, a literal, push.
    pub(super) proof fn word(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize, w: u64)
        -> (q: Plain)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), self.l[i as int] == self.a, pc < 900,
            self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 1) == Kind::Local(Local::Push(w)),
            self.code(pc + 2) == Kind::Op(16), stream(self.a) ==> w <= 255,
        ensures self.stands(q, n + 3, pc + 3, ticks + 5, s + seq![w], e),
    {
        let c1 = load(self.fs, self.bytes, c, i);
        let c2 = literal(self.fs, self.bytes, c1, w);
        laid_more(self.b, c, self.a, s, e, seq![w]);
        let q = write_word(self.fs, self.bytes, c2, self.a, w, Words::Empty);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_goes(self.fs, self.bytes, self.o, n + 1, c1, 1, c2);
        walks_on(self.fs, self.bytes, self.o, n + 2, c2, 1, q);
        q
    }

    /// Local i, local j, append_word, drop.
    proof fn spaced(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize, j: usize,
        callee: usize) -> (q: Plain)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), self.l[i as int] == self.a, j < self.l.len(),
            pc < 900, self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 1) == Kind::Local(Local::Get(j)),
            self.code(pc + 2) == Kind::Call(callee), self.code(pc + 3) == Kind::Op(22),
            append_code(self.fs, callee), callee < self.id, 0 <= self.p.depth, self.p.depth + 1 + self.id < 128,
        ensures self.stands(q, n + 12, pc + 4, ticks + 17, s + word_cells(self.l[j as int]), e),
    {
        let t = word_cells(self.l[j as int]);
        let c1 = load(self.fs, self.bytes, c, i);
        let c2 = load(self.fs, self.bytes, c1, j);
        laid_more(self.b, c, self.a, s, e, t);
        let h = c.h.update(self.a as int, c.h[self.a as int] + t);
        word_call(self.fs, self.bytes, callee, c2, Words::Empty, self.a, self.l[j as int]);
        stores_walks(self.fs, self.bytes, c2, Words::Empty, 0, 9, 13, h, t.len());
        let c3 = Plain { h, used: c2.used + t.len(), ..gave(c2, 0, Words::Empty, c2.paid + 13) };
        let q = drop_word(self.fs, self.bytes, c3, 0, Words::Empty);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_goes(self.fs, self.bytes, self.o, n + 1, c1, 1, c2);
        walks_on(self.fs, self.bytes, self.o, n + 2, c2, 9, c3);
        walks_on(self.fs, self.bytes, self.o, n + 11, c3, 1, q);
        q
    }

    /// Local i, nl, drop.
    proof fn newline(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize,
        callee: usize) -> (q: Plain)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), self.l[i as int] == self.a, pc < 900,
            self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 1) == Kind::Call(callee),
            self.code(pc + 2) == Kind::Op(22), line_code(self.fs, self.bytes, callee), callee < self.id,
            0 <= self.p.depth, self.p.depth + 1 + self.id < 128,
        ensures self.stands(q, n + 8, pc + 3, ticks + 10, s + seq![10], e),
    {
        let t = seq![10u64];
        let c1 = load(self.fs, self.bytes, c, i);
        laid_more(self.b, c, self.a, s, e, t);
        let h = c.h.update(self.a as int, c.h[self.a as int] + t);
        line_call(self.fs, self.bytes, callee, c1, Words::Empty, self.a);
        stores_walks(self.fs, self.bytes, c1, Words::Empty, 0, 6, 7, h, 1);
        let c2 = Plain { h, used: c1.used + 1, ..gave(c1, 0, Words::Empty, c1.paid + 7) };
        let q = drop_word(self.fs, self.bytes, c2, 0, Words::Empty);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_on(self.fs, self.bytes, self.o, n + 1, c1, 6, c2);
        walks_on(self.fs, self.bytes, self.o, n + 7, c2, 1, q);
        q
    }

    /// 0 at the end of the body.
    pub(super) proof fn zero(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>)
        requires self.stands(c, n, pc, ticks, s, e), self.code(pc) == Kind::Local(Local::Push(0)),
            self.code(pc + 1) == Kind::Finish, pc < 900,
        ensures walks(self.fs, self.bytes, self.o, n + 2,
            Plain { h: c.h, used: c.used, ..gave(self.p, 0, self.x, self.p.paid + ticks + 1) }),
    {
        let c1 = literal(self.fs, self.bytes, c, 0);
        let q = result(self.fs, self.bytes, c1, 0);
        walks_goes(self.fs, self.bytes, self.o, n, c, 1, c1);
        walks_goes(self.fs, self.bytes, self.o, n + 1, c1, 1, q);
    }

    /// Local i at the end of the body.
    proof fn local(self, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize)
        requires self.stands(c, n, pc, ticks, s, e), i < self.l.len(), pc < 900,
            self.code(pc) == Kind::Local(Local::Get(i)), self.code(pc + 1) == Kind::Finish,
        ensures walks(self.fs, self.bytes, self.o, n + 2,
            Plain { h: c.h, used: c.used, ..gave(self.p, self.l[i as int], self.x, self.p.paid + ticks + 1) }),
    {
        let q = last(self.fs, self.bytes, c, i);
        walks_goes(self.fs, self.bytes, self.o, n, c, 2, q);
    }
}

/// The first instruction of a call that adds to the buffer in local 0.
pub(super) proof fn begin(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, id: usize, l: Seq<u64>, a: u64) -> (r: (Stretch, Plain))
    requires calls(fs, p, id), top(p.x, fs[id as int].args as nat) == Some((l, x)),
        l.len() == fs[id as int].args == fs[id as int].slots, held(p.h, a),
    ensures r.0 == (Stretch { fs, bytes, p, id, x, l, o: p, b: p, a }),
        r.0.stands(r.1, 1, 0, l.len() as int, seq![], seq![]),
{
    let c = enter(fs, bytes, p, x, id, l, l);
    goes_walks(fs, bytes, p, 1, c);
    laid_none(p, a);
    (Stretch { fs, bytes, p, id, x, l, o: p, b: p, a }, c)
}

pub(super) open spec fn five(a: u64, b: u64, c: u64, d: u64, e: u64, x: Words) -> Words {
    Words::Put(e, Box::new(Words::Put(d, Box::new(Words::Put(c, Box::new(Words::Put(b,
        Box::new(Words::Put(a, Box::new(x))))))))))
}

pub(super) proof fn five_top(a: u64, b: u64, c: u64, d: u64, e: u64, x: Words)
    ensures top(five(a, b, c, d, e, x), 5) == Some((seq![a, b, c, d, e], x)),
{
    reveal_with_fuel(top, 6);
    assert(top(five(a, b, c, d, e, x), 5)->Some_0.0 =~= seq![a, b, c, d, e]);
}

// 5 nl: b 10 push 0

pub(super) proof fn line_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, b: u64)
    requires line_code(fs, bytes, id), calls(fs, p, id), p.x == Words::Put(b, Box::new(x)), held(p.h, b),
    ensures stores(fs, bytes, p, x, 0, 6, 7, p.h.update(b as int, p.h[b as int] + seq![10]), 1),
{
    let l = seq![b];
    assert(top(p.x, 1) == Some((l, x))) by {
        reveal_with_fuel(top, 2);
        assert(top(p.x, 1)->Some_0.0 =~= l);
    }
    let (w, c0) = begin(fs, bytes, p, x, id, l, b);
    let c1 = w.word(c0, 1, 0, 1, seq![], seq![], 0, 10);
    let s = seq![10u64];
    assert(seq![] + s =~= s);
    w.zero(c1, 4, 3, 6, s, seq![]);
    laid_live(p, c1, b, s, seq![]);
    let h = p.h.update(b as int, p.h[b as int] + s);
    assert(c1.h =~= h);
    walks_back(fs, bytes, p, x, 0, 6, 7, h, 1);
}

// 54 sel_tag: dest prefix cat dest row num dest field cat dest index num 0

pub(super) open spec fn tag_cells(prefix: Seq<u64>, row: u64, field: Seq<u64>, index: u64) -> Seq<u64> {
    prefix + cells(decimal(row)) + field + cells(decimal(index))
}

pub(super) proof fn tag_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, dest: u64, prefix: u64,
    row: u64, field: u64, index: u64)
    requires tag_code(fs, bytes, id), calls(fs, p, id), p.x == five(dest, prefix, row, field, index, x),
        prefix != dest, field != dest, joins_buffer(p.h, dest, prefix), joins_buffer(p.h, dest, field),
    ensures ({
            let s = tag_cells(p.h[prefix as int], row, p.h[field as int], index);
            stores(fs, bytes, p, x, 0, 15, 26, p.h.update(dest as int, p.h[dest as int] + s), s.len())
        }),
{
    five_top(dest, prefix, row, field, index, x);
    let l = seq![dest, prefix, row, field, index];
    let (w, c0) = begin(fs, bytes, p, x, id, l, dest);
    let c1 = w.buffer(c0, 1, 0, 5, seq![], seq![], 0, 1);
    let s1 = p.h[prefix as int];
    assert(seq![] + s1 =~= s1);
    let c2 = w.number(c1, 4, 3, 10, s1, seq![], 0, 2);
    let s2 = s1 + cells(decimal(row));
    let c3 = w.buffer(c2, 7, 6, 15, s2, seq![], 0, 3);
    let s3 = s2 + p.h[field as int];
    let c4 = w.number(c3, 10, 9, 20, s3, seq![], 0, 4);
    let s = s3 + cells(decimal(index));
    w.zero(c4, 13, 12, 25, s, seq![]);
    laid_live(p, c4, dest, s, seq![]);
    let h = p.h.update(dest as int, p.h[dest as int] + s);
    assert(c4.h =~= h);
    walks_back(fs, bytes, p, x, 0, 15, 26, h, s.len());
}

// 103 transition: src op cat src operand cat src a append_word drop
// src d append_word drop src nl drop 0

pub(super) open spec fn step_cells(op: Seq<u64>, operand: Seq<u64>, a: u64, d: u64) -> Seq<u64> {
    op + operand + word_cells(a) + word_cells(d) + seq![10]
}

pub(super) proof fn step_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, word: usize, line: usize, p: Plain,
    x: Words, src: u64, op: u64, operand: u64, a: u64, d: u64)
    requires step_code(fs, bytes, id, word, line), calls(fs, p, id), p.x == five(src, op, operand, a, d, x),
        op != src, operand != src, joins_buffer(p.h, src, op), joins_buffer(p.h, src, operand),
    ensures ({
            let s = step_cells(p.h[op as int], p.h[operand as int], a, d);
            stores(fs, bytes, p, x, 0, 41, 60, p.h.update(src as int, p.h[src as int] + s), s.len())
        }),
{
    five_top(src, op, operand, a, d, x);
    let l = seq![src, op, operand, a, d];
    let (w, c0) = begin(fs, bytes, p, x, id, l, src);
    let c1 = w.buffer(c0, 1, 0, 5, seq![], seq![], 0, 1);
    let s1 = p.h[op as int];
    assert(seq![] + s1 =~= s1);
    let c2 = w.buffer(c1, 4, 3, 10, s1, seq![], 0, 2);
    let s2 = s1 + p.h[operand as int];
    let c3 = w.spaced(c2, 7, 6, 15, s2, seq![], 0, 3, word);
    let s3 = s2 + word_cells(a);
    let c4 = w.spaced(c3, 19, 10, 32, s3, seq![], 0, 4, word);
    let s4 = s3 + word_cells(d);
    let c5 = w.newline(c4, 31, 14, 49, s4, seq![], 0, line);
    let s = s4 + seq![10];
    w.zero(c5, 39, 17, 59, s, seq![]);
    laid_live(p, c5, src, s, seq![]);
    let h = p.h.update(src as int, p.h[src as int] + s);
    assert(c5.h =~= h);
    walks_back(fs, bytes, p, x, 0, 41, 60, h, s.len());
}

// 58 sel_statement: the claim in the target and its proof

/// theorem NAME: HYP > GOAL;
pub(super) open spec fn claim_cells(name: Seq<u64>, hyp: Seq<u64>, goal: Seq<u64>) -> Seq<u64> {
    part(53, 61) + name + part(61, 63) + hyp + part(63, 66) + goal + seq![59] + seq![10]
}

/// pub theorem NAME (h: HYP): GOAL =
pub(super) open spec fn proof_cells(name: Seq<u64>, hyp: Seq<u64>, goal: Seq<u64>) -> Seq<u64> {
    part(66, 78) + name + part(78, 83) + hyp + part(83, 86) + goal + part(86, 89)
}

pub(super) open spec fn claim_texts() -> Seq<Seq<u64>> { seq![part(53, 61), part(61, 63), part(63, 66)] }

pub(super) open spec fn proof_texts() -> Seq<Seq<u64>> {
    seq![part(66, 78), part(78, 83), part(83, 86), part(86, 89)]
}

/// A source that differs from the target and may be added to it.
pub(super) open spec fn feeds(h: Seq<Seq<u64>>, a: u64, b: u64) -> bool { b != a && joins_buffer(h, a, b) }

proof fn text_totals()
    ensures total(claim_texts()) == 13, total(proof_texts()) == 23, total(name_texts()) == 53,
{
    reveal_with_fuel(live, 9);
}

proof fn claim_part(w: Stretch, c0: Plain) -> (q: Plain)
    requires statement_code(w.fs, w.bytes, w.id), w.stands(c0, 1, 0, 5, seq![], seq![]), w.l.len() == 5,
        w.l[0] == w.a, feeds(w.b.h, w.a, w.l[2]), feeds(w.b.h, w.a, w.l[3]), feeds(w.b.h, w.a, w.l[4]),
        roomy(w.b.h, 7),
    ensures w.stands(q, 25, 24, 45, claim_cells(w.b.h[w.l[2] as int], w.b.h[w.l[3] as int], w.b.h[w.l[4] as int]),
        claim_texts()),
{
    let (name, hyp, goal) = (w.b.h[w.l[2] as int], w.b.h[w.l[3] as int], w.b.h[w.l[4] as int]);
    let (t1, t2, t3) = (part(53, 61), part(61, 63), part(63, 66));
    let c1 = w.text(c0, 1, 0, 5, seq![], seq![], 0, 53, 61);
    assert(seq![] + t1 =~= t1);
    let e1 = seq![].push(t1);
    let c2 = w.buffer(c1, 4, 3, 10, t1, e1, 0, 2);
    let s2 = t1 + name;
    let c3 = w.text(c2, 7, 6, 15, s2, e1, 0, 61, 63);
    let (s3, e2) = (s2 + t2, e1.push(t2));
    let c4 = w.buffer(c3, 10, 9, 20, s3, e2, 0, 3);
    let s4 = s3 + hyp;
    let c5 = w.text(c4, 13, 12, 25, s4, e2, 0, 63, 66);
    let (s5, e3) = (s4 + t3, e2.push(t3));
    let c6 = w.buffer(c5, 16, 15, 30, s5, e3, 0, 4);
    let s6 = s5 + goal;
    let c7 = w.word(c6, 19, 18, 35, s6, e3, 0, 59);
    let s7 = s6 + seq![59];
    let c8 = w.word(c7, 22, 21, 40, s7, e3, 0, 10);
    assert(e3 =~= claim_texts());
    c8
}

proof fn proof_part(w: Stretch, c0: Plain) -> (q: Plain)
    requires statement_code(w.fs, w.bytes, w.id), w.stands(c0, 25, 24, 45, seq![], seq![]), w.l.len() == 5,
        w.l[1] == w.a, feeds(w.b.h, w.a, w.l[2]), feeds(w.b.h, w.a, w.l[3]), feeds(w.b.h, w.a, w.l[4]),
        roomy(w.b.h, 4),
    ensures w.stands(q, 46, 45, 80, proof_cells(w.b.h[w.l[2] as int], w.b.h[w.l[3] as int], w.b.h[w.l[4] as int]),
        proof_texts()),
{
    let (name, hyp, goal) = (w.b.h[w.l[2] as int], w.b.h[w.l[3] as int], w.b.h[w.l[4] as int]);
    let (t1, t2, t3, t4) = (part(66, 78), part(78, 83), part(83, 86), part(86, 89));
    let c1 = w.text(c0, 25, 24, 45, seq![], seq![], 1, 66, 78);
    assert(seq![] + t1 =~= t1);
    let e1 = seq![].push(t1);
    let c2 = w.buffer(c1, 28, 27, 50, t1, e1, 1, 2);
    let s2 = t1 + name;
    let c3 = w.text(c2, 31, 30, 55, s2, e1, 1, 78, 83);
    let (s3, e2) = (s2 + t2, e1.push(t2));
    let c4 = w.buffer(c3, 34, 33, 60, s3, e2, 1, 3);
    let s4 = s3 + hyp;
    let c5 = w.text(c4, 37, 36, 65, s4, e2, 1, 83, 86);
    let (s5, e3) = (s4 + t3, e2.push(t3));
    let c6 = w.buffer(c5, 40, 39, 70, s5, e3, 1, 4);
    let s6 = s5 + goal;
    let c7 = w.text(c6, 43, 42, 75, s6, e3, 1, 86, 89);
    assert(e3.push(t4) =~= proof_texts());
    c7
}

/// The heap after the call: two longer buffers and seven new ones.
pub(super) open spec fn statement_heap(h: Seq<Seq<u64>>, target: u64, script: u64, name: u64, hyp: u64, goal: u64)
    -> Seq<Seq<u64>> {
    let (n, y, g) = (h[name as int], h[hyp as int], h[goal as int]);
    h.update(target as int, h[target as int] + claim_cells(n, y, g))
        .update(script as int, h[script as int] + proof_cells(n, y, g)) + (claim_texts() + proof_texts())
}

pub(super) proof fn statement_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, target: u64,
    script: u64, name: u64, hyp: u64, goal: u64)
    requires statement_code(fs, bytes, id), calls(fs, p, id), p.x == five(target, script, name, hyp, goal, x),
        target != script, roomy(p.h, 7),
        feeds(p.h, target, name), feeds(p.h, target, hyp), feeds(p.h, target, goal),
        feeds(p.h, script, name), feeds(p.h, script, hyp), feeds(p.h, script, goal),
    ensures stores(fs, bytes, p, x, 0, 48, 81, statement_heap(p.h, target, script, name, hyp, goal),
        74 + 2 * (p.h[name as int].len() + p.h[hyp as int].len() + p.h[goal as int].len())),
{
    five_top(target, script, name, hyp, goal, x);
    let l = seq![target, script, name, hyp, goal];
    let (n, y, g) = (p.h[name as int], p.h[hyp as int], p.h[goal as int]);
    let (w, c0) = begin(fs, bytes, p, x, id, l, target);
    let m = claim_part(w, c0);
    let (s, r) = (claim_cells(n, y, g), proof_cells(n, y, g));
    laid_more(p, m, target, s, claim_texts(), seq![]);
    assert(m.h[script as int] == p.h[script as int] && m.h[name as int] == n && m.h[hyp as int] == y
        && m.h[goal as int] == g);
    let v = Stretch { b: m, a: script, ..w };
    laid_none(m, script);
    let q = proof_part(v, m);
    v.zero(q, 46, 45, 80, r, proof_texts());
    laid_live(p, m, target, s, claim_texts());
    laid_live(m, q, script, r, proof_texts());
    text_totals();
    let h = statement_heap(p.h, target, script, name, hyp, goal);
    assert(q.h =~= h);
    walks_back(fs, bytes, p, x, 0, 48, 81, h, 74 + 2 * (n.len() + y.len() + g.len()));
}

// 43 view_names and 64 sel_address_axes: a new buffer, then words

/// The state after buffer >local.
proof fn open_buffer(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, id: usize) -> (r: (Stretch, Plain))
    requires calls(fs, p, id), p.x == x, fs[id as int].args == 0, fs[id as int].slots == 1, roomy(p.h, 0),
        fs[id as int].code@[0].kind == Kind::Op(12), fs[id as int].code@[1].kind == Kind::Local(Local::Set(0)),
    ensures ({
            let (w, c) = r;
            let a = p.h.len() as u64;
            &&& w == (Stretch { fs, bytes, p, id, x, l: seq![a], o: p, b: w.b, a })
            &&& w.b.h == p.h.push(seq![]) && w.b.used == p.used
            &&& w.stands(c, 3, 2, 3, seq![], seq![])
        }),
{
    let a = p.h.len() as u64;
    assert(top(p.x, 0) == Some((Seq::<u64>::empty(), x)));
    let c1 = enter(fs, bytes, p, x, id, seq![], seq![0]);
    let c2 = make_buffer(fs, bytes, c1);
    let c3 = store(fs, bytes, c2, 0, a, Words::Empty);
    goes_walks(fs, bytes, p, 1, c1);
    walks_on(fs, bytes, p, 1, c1, 1, c2);
    walks_goes(fs, bytes, p, 2, c2, 1, c3);
    assert(c3.l =~= seq![a]);
    laid_none(c3, a);
    (Stretch { fs, bytes, p, id, x, l: seq![a], o: p, b: c3, a }, c3)
}

/// The return of the new buffer.
proof fn close_buffer(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>)
    requires w.stands(c, n, pc, ticks, s, e), pc < 900, w.l == seq![w.a], w.a == w.p.h.len(), w.o == w.p,
        w.code(pc) == Kind::Local(Local::Get(0)), w.code(pc + 1) == Kind::Finish,
        w.b.h == w.p.h.push(seq![]), w.b.used == w.p.used,
    ensures stores(w.fs, w.bytes, w.p, w.x, w.a, n + 2, ticks + 1, w.p.h.push(s) + e, s.len() + total(e)),
{
    w.local(c, n, pc, ticks, s, e, 0);
    laid_live(w.b, c, w.a, s, e);
    assert(w.p.h + seq![Seq::<u64>::empty()] =~= w.b.h);
    live_prefix(w.p.h, seq![Seq::<u64>::empty()], w.p.h.len());
    assert(live(w.b.h, w.b.h.len()) == live(w.b.h, w.p.h.len()) + 0);
    let h = w.p.h.push(s) + e;
    assert(Seq::<u64>::empty() + s =~= s);
    assert(c.h =~= h);
    walks_back(w.fs, w.bytes, w.p, w.x, w.a, n + 2, ticks + 1, h, s.len() + total(e));
}

pub(super) open spec fn name_texts() -> Seq<Seq<u64>> {
    seq![part(0, 6), part(6, 14), part(14, 21), part(21, 26), part(26, 33), part(33, 38), part(38, 46), part(46, 53)]
}

/// The handles of the eight names. They follow the handle of the list.
pub(super) open spec fn name_handles(n: nat) -> Seq<u64> { Seq::new(8, |i: int| (n + 1 + i) as u64) }

pub(super) proof fn names_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain)
    requires names_code(fs, bytes, id), calls(fs, p, id), roomy(p.h, 8),
    ensures stores(fs, bytes, p, p.x, p.h.len() as u64, 29, 44, p.h.push(name_handles(p.h.len())) + name_texts(), 61),
{
    let (w, c0) = open_buffer(fs, bytes, p, p.x, id);
    let k = w.b.h.len();
    let s0 = Seq::<u64>::empty();
    let e0 = Seq::<Seq<u64>>::empty();
    let c1 = w.handle(c0, 3, 2, 3, s0, e0, 0, 0, 6);
    let (s1, e1) = (s0 + seq![k as u64], e0.push(part(0, 6)));
    let c2 = w.handle(c1, 6, 5, 8, s1, e1, 0, 6, 14);
    let (s2, e2) = (s1 + seq![(k + 1) as u64], e1.push(part(6, 14)));
    let c3 = w.handle(c2, 9, 8, 13, s2, e2, 0, 14, 21);
    let (s3, e3) = (s2 + seq![(k + 2) as u64], e2.push(part(14, 21)));
    let c4 = w.handle(c3, 12, 11, 18, s3, e3, 0, 21, 26);
    let (s4, e4) = (s3 + seq![(k + 3) as u64], e3.push(part(21, 26)));
    let c5 = w.handle(c4, 15, 14, 23, s4, e4, 0, 26, 33);
    let (s5, e5) = (s4 + seq![(k + 4) as u64], e4.push(part(26, 33)));
    let c6 = w.handle(c5, 18, 17, 28, s5, e5, 0, 33, 38);
    let (s6, e6) = (s5 + seq![(k + 5) as u64], e5.push(part(33, 38)));
    let c7 = w.handle(c6, 21, 20, 33, s6, e6, 0, 38, 46);
    let (s7, e7) = (s6 + seq![(k + 6) as u64], e6.push(part(38, 46)));
    let c8 = w.handle(c7, 24, 23, 38, s7, e7, 0, 46, 53);
    let (s8, e8) = (s7 + seq![(k + 7) as u64], e7.push(part(46, 53)));
    assert(s8 =~= name_handles(p.h.len()));
    assert(e8 =~= name_texts());
    text_totals();
    close_buffer(w, c8, 27, 26, 43, s8, e8);
}

/// Six columns of address bits. Entry i has bit i of every address.
pub(super) open spec fn axis_words() -> Seq<u64> {
    seq![0xaaaa_aaaa_aaaa_aaaa, 0xcccc_cccc_cccc_cccc, 0xf0f0_f0f0_f0f0_f0f0, 0xff00_ff00_ff00_ff00,
        0xffff_0000_ffff_0000, 0xffff_ffff_0000_0000]
}

pub(super) proof fn axes_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain)
    requires axes_code(fs, bytes, id), calls(fs, p, id), roomy(p.h, 0),
    ensures stores(fs, bytes, p, p.x, p.h.len() as u64, 23, 34, p.h.push(axis_words()), 6),
{
    let (w, c0) = open_buffer(fs, bytes, p, p.x, id);
    let s0 = Seq::<u64>::empty();
    let e = Seq::<Seq<u64>>::empty();
    let c1 = w.word(c0, 3, 2, 3, s0, e, 0, 0xaaaa_aaaa_aaaa_aaaa);
    let s1 = s0 + seq![0xaaaa_aaaa_aaaa_aaaa];
    let c2 = w.word(c1, 6, 5, 8, s1, e, 0, 0xcccc_cccc_cccc_cccc);
    let s2 = s1 + seq![0xcccc_cccc_cccc_cccc];
    let c3 = w.word(c2, 9, 8, 13, s2, e, 0, 0xf0f0_f0f0_f0f0_f0f0);
    let s3 = s2 + seq![0xf0f0_f0f0_f0f0_f0f0];
    let c4 = w.word(c3, 12, 11, 18, s3, e, 0, 0xff00_ff00_ff00_ff00);
    let s4 = s3 + seq![0xff00_ff00_ff00_ff00];
    let c5 = w.word(c4, 15, 14, 23, s4, e, 0, 0xffff_0000_ffff_0000);
    let s5 = s4 + seq![0xffff_0000_ffff_0000];
    let c6 = w.word(c5, 18, 17, 28, s5, e, 0, 0xffff_ffff_0000_0000);
    let s6 = s5 + seq![0xffff_ffff_0000_0000];
    assert(s6 =~= axis_words());
    close_buffer(w, c6, 21, 20, 33, s6, e);
    assert(p.h.push(s6) + e =~= p.h.push(axis_words()));
}

// 60 sel_ok_board: "$ board", 64 times " ok", " $"

pub(super) open spec fn oks(n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] } else { oks((n - 1) as nat) + part(96, 99) }
}

pub(super) open spec fn board_cells() -> Seq<u64> { part(89, 96) + oks(64) + part(99, 101) }

/// The heap after the call: the hypothesis and the two short constants.
pub(super) open spec fn board_heap(h: Seq<Seq<u64>>) -> Seq<Seq<u64>> {
    h + seq![board_cells(), part(96, 99), part(99, 101)]
}

proof fn oks_len(n: nat)
    ensures oks(n).len() == 3 * n,
    decreases n,
{
    if n > 0 { oks_len((n - 1) as nat); }
}

/// The state before the loop. Both constants exist, and nothing is added.
spec fn board_base(p: Plain, id: usize, x: Words) -> Plain {
    let a = p.h.len() as u64;
    Plain { h: p.h + seq![part(89, 96), part(96, 99)], used: p.used + 10,
        ..inner(p, id, x, 4, Words::Empty, seq![a, 0, (a + 1) as u64], 4) }
}

/// The loop head before round i.
spec fn board_head(p: Plain, id: usize, x: Words, i: nat) -> Plain {
    let a = p.h.len() as u64;
    let b = board_base(p, id, x);
    Plain { h: b.h.update(a as int, b.h[a as int] + oks(i)), used: b.used + 3 * i,
        ..inner(p, id, x, 4, Words::Empty, seq![a, i as u64, (a + 1) as u64], 4 + 20 * i as int) }
}

proof fn board_round(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, i: nat)
    requires board_code(fs, bytes, id), roomy(p.h, 2), i < 64,
    ensures walks(fs, bytes, board_head(p, id, x, i), 13, board_head(p, id, x, i + 1)),
{
    let e = Words::Empty;
    let a = p.h.len() as u64;
    let b = board_base(p, id, x);
    let t = part(96, 99);
    let r = board_head(p, id, x, i);
    let q = board_head(p, id, x, i + 1);
    let c1 = head_literal(fs, bytes, r, 1, 64, 19);
    let c2 = load(fs, bytes, c1, 0);
    let c3 = load(fs, bytes, c2, 2);
    assert(c3.h[a + 1] == t);
    let c4 = write_buffer(fs, bytes, c3, a, (a + 1) as u64, e);
    let c5 = binary_by(fs, bytes, c4, 1, 1, 0);
    let c6 = store(fs, bytes, c5, 1, (i + 1) as u64, e);
    let c7 = repeat(fs, bytes, c6, 4);
    goes_walks(fs, bytes, r, 5, c1);
    walks_goes(fs, bytes, r, 5, c1, 1, c2);
    walks_goes(fs, bytes, r, 6, c2, 1, c3);
    walks_on(fs, bytes, r, 7, c3, 1, c4);
    walks_goes(fs, bytes, r, 8, c4, 3, c5);
    walks_goes(fs, bytes, r, 11, c5, 1, c6);
    walks_goes(fs, bytes, r, 12, c6, 1, c7);
    assert((b.h[a as int] + oks(i)) + t =~= b.h[a as int] + oks(i + 1));
    assert(c7.h =~= q.h);
    assert(c7.l =~= q.l);
}

/// The two constants before the loop.
proof fn board_start(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words)
    requires board_code(fs, bytes, id), calls(fs, p, id), p.x == x, roomy(p.h, 2),
    ensures walks(fs, bytes, p, 5, board_head(p, id, x, 0)), board_base(p, id, x).live() == p.live() + 10,
{
    let e = Words::Empty;
    let a = p.h.len() as u64;
    let k = fs[id as int].code@;
    let (u1, v1) = match k[0].kind { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let (u2, v2) = match k[2].kind { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    assert(spells(k[0].kind, BOARD@[0], bytes, 0, 0) && spells(k[2].kind, BOARD@[2], bytes, 0, 0));
    assert(top(p.x, 0) == Some((Seq::<u64>::empty(), x)));
    let c1 = enter(fs, bytes, p, x, id, seq![], seq![0, 0, 0]);
    let c2 = place_text(fs, bytes, c1, u1, v1);
    let c3 = store(fs, bytes, c2, 0, a, e);
    let c4 = place_text(fs, bytes, c3, u2, v2);
    let c5 = store(fs, bytes, c4, 2, (a + 1) as u64, e);
    goes_walks(fs, bytes, p, 1, c1);
    walks_on(fs, bytes, p, 1, c1, 1, c2);
    walks_goes(fs, bytes, p, 2, c2, 1, c3);
    walks_on(fs, bytes, p, 3, c3, 1, c4);
    walks_goes(fs, bytes, p, 4, c4, 1, c5);
    let b = board_base(p, id, x);
    let q = board_head(p, id, x, 0);
    assert(b.h[a as int] + oks(0) =~= b.h[a as int]);
    assert(c5.h =~= q.h);
    assert(c5.l =~= q.l);
    reveal_with_fuel(live, 3);
    live_joined(p.h, seq![part(89, 96), part(96, 99)], 2);
}

pub(super) proof fn board_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain)
    requires board_code(fs, bytes, id), calls(fs, p, id), roomy(p.h, 3),
    ensures stores(fs, bytes, p, p.x, p.h.len() as u64, 848, 1298, board_heap(p.h), 206),
{
    let x = p.x;
    let a = p.h.len() as u64;
    let b = board_base(p, id, x);
    let head = board_head(p, id, x, 0);
    board_start(fs, bytes, p, id, x);
    let inv = |i: nat, r: Plain| r == board_head(p, id, x, i);
    let (steps, ticks, more) = (|i: nat| 13nat, |i: nat| 20nat, |i: nat| 3nat);
    assert forall |i: nat, r: Plain| i < 64 && #[trigger] inv(i, r) implies
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |s: Plain| inv(i + 1, s)) by {
        board_round(fs, bytes, p, id, x, i);
        assert(inv(i + 1, board_head(p, id, x, i + 1)));
    }
    let h = board_heap(p.h);
    let q = Plain { h, used: p.used + 206, ..gave(p, a, x, p.paid + 1298) };
    let end = |s: Plain| s == q;
    let tail = part(99, 101);
    let e = seq![tail];
    let r = board_head(p, id, x, 64);
    let w = Stretch { fs, bytes, p, id, x, l: seq![a, 64, (a + 1) as u64], o: r, b, a };
    oks_len(64);
    assert(b.h.update(a as int, b.h[a as int] + oks(64)) + seq![] =~= r.h);
    let c1 = head_literal(fs, bytes, r, 1, 64, 19);
    goes_walks(fs, bytes, r, 6, c1);
    let c2 = w.text(c1, 6, 19, 1292, oks(64), seq![], 0, 99, 101);
    assert(seq![].push(tail) =~= e);
    w.local(c2, 9, 22, 1297, oks(64) + tail, e, 0);
    laid_live(b, c2, a, oks(64) + tail, e);
    total_pushed(seq![], tail);
    assert(b.h[a as int] + (oks(64) + tail) =~= board_cells());
    assert(c2.h =~= h);
    assert(walks(fs, bytes, r, 11, q));
    assert forall |r: Plain| #[trigger] inv(64, r) implies segment(fs, bytes, r, 11, 14, 4, end) by {
        assert(end(q));
    }
    let z = counted(fs, bytes, inv, steps, ticks, more, 64, 11, 14, 4, end, head);
    sum_same(13, 64);
    walks_on(fs, bytes, p, 5, head, 843, z);
    walks_back(fs, bytes, p, x, a, 848, 1298, h, 206);
}
}
