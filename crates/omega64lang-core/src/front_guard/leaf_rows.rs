//! Three functions that write one row of the business table as text return
//! for every argument that meets the stated condition, and so does the line
//! writer output_line for every target. The conditions are about the state
//! at the call: the row lies in the table, and the handles that the run
//! reads from it are valid.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{calls, gave};
use super::leaf_buffers::{word_call, word_cells};
use super::leaf_rows_code::*;
use super::leaf_scalars::{at, binary_by, branch, combine, enter, goes, inner, left, load, moved, one, result, store};
use super::leaf_text::{begin, feeds, five, five_top, laid, laid_live, laid_more, laid_none, line_call, live_joined,
    roomy, total, Stretch};
use super::leaf_walks::{drop_word, goes_walks, grown, grown_live, grown_twice, head_literal, joins_buffer, literal,
    place_text, read_cell, repeat, stores, stores_walks, walks, walks_back, walks_goes, walks_on, write_buffer};
use super::replay_link::live;
use crate::business_render::decimal;

verus! {
/// The words of a text constant. The range is in the table of quotes.
pub(super) open spec fn said(a: int, b: int) -> Seq<u64> { cells(quote(a, b)) }

/// The table t has n cells from position i on.
pub(super) open spec fn rowed(h: Seq<Seq<u64>>, t: u64, i: u64, n: nat) -> bool {
    held(h, t) && i + n <= h[t as int].len() && i + n <= u64::MAX
}

/// Cell k of the row that starts at i.
pub(super) open spec fn cell(h: Seq<Seq<u64>>, t: u64, i: u64, k: int) -> u64 { h[t as int][i + k] }

// Steps of a stretch.

/// Instructions that change neither a buffer nor a local.
proof fn passed(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, q: Plain, m: nat,
    to: int, dt: int)
    requires w.stands(c, n, pc, ticks, s, e), goes(w.fs, w.bytes, c, m, q), 0 <= to < 1000,
        q == (Plain { pc: to as usize, paid: c.paid + dt, ..c }),
    ensures w.stands(q, n + m, to, ticks + dt, s, e),
{
    walks_goes(w.fs, w.bytes, w.o, n, c, m, q);
}

/// Instructions that add the cells t to the target.
proof fn grew(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, q: Plain, m: nat,
    k: int, dt: int, t: Seq<u64>)
    requires w.stands(c, n, pc, ticks, s, e), walks(w.fs, w.bytes, c, m, q), 0 <= k, pc + k < 1000,
        q == moved(grown(c, w.a, t), k, Words::Empty, c.l, dt),
    ensures w.stands(q, n + m, pc + k, ticks + dt, s + t, e),
{
    laid_more(w.b, c, w.a, s, e, t);
    walks_on(w.fs, w.bytes, w.o, n, c, m, q);
}

/// Instructions that add the cells t to the target and create the buffers f.
proof fn spread(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, q: Plain, m: nat,
    k: int, dt: int, t: Seq<u64>, f: Seq<Seq<u64>>)
    requires w.stands(c, n, pc, ticks, s, e), walks(w.fs, w.bytes, c, m, q), 0 <= k, pc + k < 1000,
        q == (Plain { h: c.h.update(w.a as int, c.h[w.a as int] + t) + f, used: c.used + t.len() + total(f),
            ..moved(c, k, Words::Empty, c.l, dt) }),
    ensures w.stands(q, n + m, pc + k, ticks + dt, s + t, e + f),
{
    laid_more(w.b, c, w.a, s, e, t);
    walks_on(w.fs, w.bytes, w.o, n, c, m, q);
    live_joined(e, f, f.len());
    let g = w.b.h.update(w.a as int, w.b.h[w.a as int] + (s + t));
    assert((g + e) + f =~= g + (e + f));
}

/// The run only adds at the end of the target, so every cell of the start
/// is still there, also in the target.
proof fn kept(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, t: u64, k: int)
    requires w.stands(c, n, pc, ticks, s, e), held(w.b.h, t), 0 <= k < w.b.h[t as int].len(),
    ensures held(c.h, t), k < c.h[t as int].len(), c.h[t as int][k] == w.b.h[t as int][k],
{
    laid_more(w.b, c, w.a, s, e, seq![]);
}

/// Local i, a text constant, cat.
proof fn cited(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, i: usize, t: Seq<u8>)
    -> (q: Plain)
    requires w.stands(c, n, pc, ticks, s, e), i < w.l.len(), w.l[i as int] == w.a, pc < 900,
        w.code(pc) == Kind::Local(Local::Get(i)), quotes(w.code(pc + 1), w.bytes, t), w.code(pc + 2) == Kind::Op(17),
        5 < w.b.h.len(), w.b.h.len() + e.len() <= u64::MAX,
    ensures w.stands(q, n + 3, pc + 3, ticks + 5, s + cells(t), e + seq![cells(t)]),
{
    let r = cells(t);
    let f = seq![r];
    let (start, end) = match w.code(pc + 1) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let h = c.h.len() as u64;
    laid_more(w.b, c, w.a, s, e, r);
    let c1 = load(w.fs, w.bytes, c, i);
    let c2 = place_text(w.fs, w.bytes, c1, start, end);
    assert(c2.h[w.a as int] == c.h[w.a as int]);
    assert(c2.h[h as int] == r);
    let q = write_buffer(w.fs, w.bytes, c2, w.a, h, Words::Empty);
    goes_walks(w.fs, w.bytes, c, 1, c1);
    walks_on(w.fs, w.bytes, c, 1, c1, 1, c2);
    walks_on(w.fs, w.bytes, c, 2, c2, 1, q);
    assert(q.h =~= c.h.update(w.a as int, c.h[w.a as int] + r) + f);
    single(r);
    spread(w, c, n, pc, ticks, s, e, q, 3, 3, 5, r, f);
    q
}

proof fn single(t: Seq<u64>)
    ensures total(seq![t]) == t.len(),
{
    reveal_with_fuel(live, 2);
}

/// loop j c eq if break end, when the loop goes on or ends.
proof fn headed(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, j: usize, m: u64,
    out: usize) -> (q: Plain)
    requires w.stands(c, n, pc, ticks, s, e), j < w.l.len(), pc < 900, out < 900, w.code(pc) == Kind::Loop,
        w.code(pc + 1) == Kind::Local(Local::Get(j)), w.code(pc + 2) == Kind::Local(Local::Push(m)),
        w.code(pc + 3) == Kind::Op(10), w.code(pc + 4) == Kind::If((pc + 7) as usize),
        w.code(pc + 5) == Kind::Break(out),
    ensures w.l[j as int] == m ==> w.stands(q, n + 6, out as int, ticks + 8, s, e),
        w.l[j as int] != m ==> w.stands(q, n + 5, pc + 7, ticks + 8, s, e),
{
    let q = head_literal(w.fs, w.bytes, c, j, m, out);
    if w.l[j as int] == m { passed(w, c, n, pc, ticks, s, e, q, 6, out as int, 8); }
    else { passed(w, c, n, pc, ticks, s, e, q, 5, pc + 7, 8); }
    q
}

/// j 1 plus >j and the jump back to the head.
proof fn turned(w: Stretch, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>, e: Seq<Seq<u64>>, j: usize,
    head: usize, z: Stretch) -> (q: Plain)
    requires w.stands(c, n, pc, ticks, s, e), j < w.l.len(), w.l[j as int] < u64::MAX, pc < 900, head < 900,
        w.code(pc) == Kind::Local(Local::Get(j)), w.code(pc + 1) == Kind::Local(Local::Push(1)),
        w.code(pc + 2) == Kind::Op(0), w.code(pc + 3) == Kind::Local(Local::Set(j)),
        w.code(pc + 4) == Kind::End(Some(head)),
        z == (Stretch { l: w.l.update(j as int, (w.l[j as int] + 1) as u64), ..w }),
    ensures z.stands(q, n + 5, head as int, ticks + 7, s, e),
{
    let c1 = binary_by(w.fs, w.bytes, c, j, 1, 0);
    let c2 = store(w.fs, w.bytes, c1, j, (w.l[j as int] + 1) as u64, Words::Empty);
    let q = repeat(w.fs, w.bytes, c2, head);
    walks_goes(w.fs, w.bytes, w.o, n, c, 3, c1);
    walks_goes(w.fs, w.bytes, w.o, n + 3, c1, 1, c2);
    walks_goes(w.fs, w.bytes, w.o, n + 4, c2, 1, q);
    q
}

// Reads of a table row, on top of the words that are there.

/// t i get
proof fn first(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, t: usize, i: usize) -> (q: Plain)
    requires p.pc < 900, t < p.l.len(), i < p.l.len(), at(fs, p, 0) == Kind::Local(Local::Get(t)),
        at(fs, p, 1) == Kind::Local(Local::Get(i)), at(fs, p, 2) == Kind::Op(14),
        held(p.h, p.l[t as int]), p.l[i as int] < p.h[p.l[t as int] as int].len(),
    ensures walks(fs, bytes, p, 3, q),
        q == moved(p, 3, Words::Put(cell(p.h, p.l[t as int], p.l[i as int], 0), Box::new(p.x)), p.l, 6),
{
    let a = load(fs, bytes, p, t);
    let b = load(fs, bytes, a, i);
    let q = read_cell(fs, bytes, b, p.l[t as int], p.l[i as int], p.x);
    goes_walks(fs, bytes, p, 1, a);
    walks_goes(fs, bytes, p, 1, a, 1, b);
    walks_on(fs, bytes, p, 2, b, 1, q);
    q
}

/// The instruction pushes the word k: a constant or a local.
spec fn pushes(k: Kind, l: Seq<u64>, w: u64) -> bool {
    match k {
        Kind::Local(Local::Push(v)) => v == w,
        Kind::Local(Local::Get(j)) => j < l.len() && l[j as int] == w,
        _ => false,
    }
}

proof fn pushed(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, w: u64) -> (q: Plain)
    requires p.pc < 1000, pushes(at(fs, p, 0), p.l, w),
    ensures goes(fs, bytes, p, 1, q), q == moved(p, 1, Words::Put(w, Box::new(p.x)), p.l, 1),
{
    match at(fs, p, 0) {
        Kind::Local(Local::Get(j)) => load(fs, bytes, p, j),
        _ => literal(fs, bytes, p, w),
    }
}

/// t i k plus get
proof fn beyond(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, t: usize, i: usize, k: u64) -> (q: Plain)
    requires p.pc < 900, t < p.l.len(), i < p.l.len(), at(fs, p, 0) == Kind::Local(Local::Get(t)),
        at(fs, p, 1) == Kind::Local(Local::Get(i)), pushes(at(fs, p, 2), p.l, k), at(fs, p, 3) == Kind::Op(0),
        at(fs, p, 4) == Kind::Op(14), rowed(p.h, p.l[t as int], p.l[i as int], (k + 1) as nat),
    ensures walks(fs, bytes, p, 5, q),
        q == moved(p, 5, Words::Put(cell(p.h, p.l[t as int], p.l[i as int], k as int), Box::new(p.x)), p.l, 11),
{
    let (r, j) = (p.l[t as int], p.l[i as int]);
    let e = Words::Put(r, Box::new(p.x));
    let a = load(fs, bytes, p, t);
    let b = load(fs, bytes, a, i);
    let c = pushed(fs, bytes, b, k);
    let d = combine(fs, bytes, c, 0, j, k, e);
    let q = read_cell(fs, bytes, d, r, (j + k) as u64, p.x);
    goes_walks(fs, bytes, p, 1, a);
    walks_goes(fs, bytes, p, 1, a, 1, b);
    walks_goes(fs, bytes, p, 2, b, 1, c);
    walks_goes(fs, bytes, p, 3, c, 1, d);
    walks_on(fs, bytes, p, 4, d, 1, q);
    q
}

// 13 output_line: dst text cat dst nl drop 0

pub(super) proof fn output_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, line: usize, p: Plain, x: Words,
    dst: u64, text: u64)
    requires output_code(fs, bytes, id, line), calls(fs, p, id),
        p.x == Words::Put(text, Box::new(Words::Put(dst, Box::new(x)))), joins_buffer(p.h, dst, text),
    ensures ({
            let s = p.h[text as int] + seq![10];
            stores(fs, bytes, p, x, 0, 14, 18, p.h.update(dst as int, p.h[dst as int] + s), s.len())
        }),
{
    let e = Words::Empty;
    let l = seq![dst, text];
    assert(top(p.x, 2) == Some((l, x))) by {
        reveal_with_fuel(top, 3);
        assert(top(p.x, 2)->Some_0.0 =~= l);
    }
    let (w, c0) = begin(fs, bytes, p, x, id, l, dst);
    let t = p.h[text as int];
    let lf = seq![10u64];
    let c1 = load(fs, bytes, c0, 0);
    let c2 = load(fs, bytes, c1, 1);
    let c3 = write_buffer(fs, bytes, c2, dst, text, e);
    goes_walks(fs, bytes, c0, 1, c1);
    walks_goes(fs, bytes, c0, 1, c1, 1, c2);
    walks_on(fs, bytes, c0, 2, c2, 1, c3);
    assert(c0.h =~= p.h);
    grew(w, c0, 1, 0, 2, seq![], seq![], c3, 3, 3, 5, t);
    assert(seq![] + t =~= t);
    let c4 = load(fs, bytes, c3, 0);
    line_call(fs, bytes, line, c4, e, dst);
    let g = c4.h.update(dst as int, c4.h[dst as int] + lf);
    stores_walks(fs, bytes, c4, e, 0, 6, 7, g, 1);
    let c5 = Plain { h: g, used: c4.used + 1, ..gave(c4, 0, e, c4.paid + 7) };
    let c6 = drop_word(fs, bytes, c5, 0, e);
    goes_walks(fs, bytes, c3, 1, c4);
    walks_on(fs, bytes, c3, 1, c4, 6, c5);
    walks_on(fs, bytes, c3, 7, c5, 1, c6);
    grew(w, c3, 4, 3, 7, t, seq![], c6, 8, 3, 10, lf);
    w.zero(c6, 12, 6, 17, t + lf, seq![]);
    laid_live(p, c6, dst, t + lf, seq![]);
    let h = p.h.update(dst as int, p.h[dst as int] + (t + lf));
    assert(c6.h =~= h);
    walks_back(fs, bytes, p, x, 0, 14, 18, h, (t + lf).len());
}

// 98 argument: v and the number of a row, or a number and u64

/// Bit slot of refs says that the operand is the number of a row.
pub(super) open spec fn refers(refs: u64, slot: u64) -> bool { refs & left(1, slot) != 0 }

pub(super) open spec fn argument_cells(refs: u64, slot: u64, n: u64) -> Seq<u64> {
    if refers(refs, slot) { seq![118u64] + cells(decimal(n)) } else { cells(decimal(n)) + said(0, 3) }
}

/// A plain number needs the constant u64 in a new buffer.
pub(super) open spec fn argument_texts(refs: u64, slot: u64) -> Seq<Seq<u64>> {
    if refers(refs, slot) { seq![] } else { seq![said(0, 3)] }
}

pub(super) open spec fn four(a: u64, b: u64, c: u64, d: u64, x: Words) -> Words {
    Words::Put(d, Box::new(Words::Put(c, Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(x))))))))
}

/// The condition and the branch.
proof fn argument_choice(w: Stretch, c: Plain, refs: u64, slot: u64) -> (q: Plain)
    requires argument_code(w.fs, w.bytes, w.id), w.l.len() == 4, w.l[1] == refs, w.l[2] == slot,
        w.stands(c, 1, 0, 4, seq![], seq![]),
    ensures w.stands(q, 7, if refers(refs, slot) { 6 } else { 13 }, 16, seq![], seq![]),
{
    let e = Words::Empty;
    let c1 = load(w.fs, w.bytes, c, 1);
    let c2 = literal(w.fs, w.bytes, c1, 1);
    let c3 = load(w.fs, w.bytes, c2, 2);
    let c4 = combine(w.fs, w.bytes, c3, 5, 1, slot, one(refs));
    let c5 = combine(w.fs, w.bytes, c4, 7, refs, left(1, slot), e);
    let q = branch(w.fs, w.bytes, c5, 13, refs & left(1, slot), e);
    walks_goes(w.fs, w.bytes, w.o, 1, c, 1, c1);
    walks_goes(w.fs, w.bytes, w.o, 2, c1, 1, c2);
    walks_goes(w.fs, w.bytes, w.o, 3, c2, 1, c3);
    walks_goes(w.fs, w.bytes, w.o, 4, c3, 1, c4);
    walks_goes(w.fs, w.bytes, w.o, 5, c4, 1, c5);
    walks_goes(w.fs, w.bytes, w.o, 6, c5, 1, q);
    q
}

/// Both branches write their text and meet again at pc 20.
proof fn argument_text(w: Stretch, c: Plain, dst: u64, refs: u64, slot: u64, n: u64) -> (q: Plain)
    requires argument_code(w.fs, w.bytes, w.id), w.l == seq![dst, refs, slot, n], w.a == dst,
        w.stands(c, 7, if refers(refs, slot) { 6 } else { 13 }, 16, seq![], seq![]),
        !refers(refs, slot) ==> roomy(w.b.h, 1),
    ensures w.stands(q, 14, 20, 26, argument_cells(refs, slot, n), argument_texts(refs, slot)),
{
    let d = cells(decimal(n));
    let none = Seq::<Seq<u64>>::empty();
    if refers(refs, slot) {
        let c1 = w.word(c, 7, 6, 16, seq![], none, 0, 118);
        assert(seq![] + seq![118u64] =~= seq![118u64]);
        let c2 = w.number(c1, 10, 9, 21, seq![118], none, 0, 3);
        let q = Plain { pc: 20, ..c2 };
        assert(goes(w.fs, w.bytes, c2, 1, q)) by { reveal_with_fuel(goes, 2); }
        passed(w, c2, 13, 12, 26, seq![118u64] + d, none, q, 1, 20, 0);
        q
    } else {
        let c1 = w.number(c, 7, 13, 16, seq![], none, 0, 3);
        assert(seq![] + d =~= d);
        let c2 = cited(w, c1, 10, 16, 21, d, none, 0, quote(0, 3));
        assert(none + seq![said(0, 3)] =~= seq![said(0, 3)]);
        let q = Plain { pc: 20, ..c2 };
        assert(goes(w.fs, w.bytes, c2, 1, q)) by { reveal_with_fuel(goes, 2); }
        passed(w, c2, 13, 19, 26, d + said(0, 3), argument_texts(refs, slot), q, 1, 20, 0);
        q
    }
}

pub(super) proof fn argument_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, dst: u64,
    refs: u64, slot: u64, n: u64)
    requires argument_code(fs, bytes, id), calls(fs, p, id), p.x == four(dst, refs, slot, n, x), held(p.h, dst),
        !refers(refs, slot) ==> roomy(p.h, 1),
    ensures ({
            let (s, e) = (argument_cells(refs, slot, n), argument_texts(refs, slot));
            stores(fs, bytes, p, x, 0, 16, 27, p.h.update(dst as int, p.h[dst as int] + s) + e, s.len() + total(e))
        }),
{
    let l = seq![dst, refs, slot, n];
    assert(top(p.x, 4) == Some((l, x))) by {
        reveal_with_fuel(top, 5);
        assert(top(p.x, 4)->Some_0.0 =~= l);
    }
    let (s, e) = (argument_cells(refs, slot, n), argument_texts(refs, slot));
    let (w, c0) = begin(fs, bytes, p, x, id, l, dst);
    let c1 = argument_choice(w, c0, refs, slot);
    let c2 = argument_text(w, c1, dst, refs, slot, n);
    w.zero(c2, 14, 20, 26, s, e);
    laid_live(p, c2, dst, s, e);
    walks_back(fs, bytes, p, x, 0, 16, 27, p.h.update(dst as int, p.h[dst as int] + s) + e, s.len() + total(e));
}

// 99 rust_row: let vI=m_row("NAME",Iu64?,...); as one line

/// The arguments of rust_row.
pub(super) struct RustRow { pub rust: u64, pub i: u64, pub name: u64, pub rows: u64, pub at: u64 }

/// A comma and one operand for each of the first n operands. The operands
/// are cells 2 to 4 of the row, and cell 1 tells which are rows.
pub(super) open spec fn operand_cells(h: Seq<Seq<u64>>, a: RustRow, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] } else {
        let k = (n - 1) as nat;
        operand_cells(h, a, k) + (seq![44u64]
            + argument_cells(cell(h, a.rows, a.at, 1), k as u64, cell(h, a.rows, a.at, 2 + k as int)))
    }
}

pub(super) open spec fn operand_texts(refs: u64, n: nat) -> Seq<Seq<u64>>
    decreases n,
{
    if n == 0 { seq![] } else { operand_texts(refs, (n - 1) as nat) + argument_texts(refs, (n - 1) as u64) }
}

/// let vI=m_row("NAME",I,OP
pub(super) open spec fn opening_cells(h: Seq<Seq<u64>>, a: RustRow) -> Seq<u64> {
    said(3, 8) + cells(decimal(a.i)) + said(8, 16) + h[a.name as int] + said(16, 18) + cells(decimal(a.i))
        + seq![44u64] + cells(decimal(cell(h, a.rows, a.at, 0)))
}

pub(super) open spec fn opening_texts() -> Seq<Seq<u64>> { seq![said(3, 8), said(8, 16), said(16, 18)] }

/// The whole line.
pub(super) open spec fn rust_cells(h: Seq<Seq<u64>>, a: RustRow) -> Seq<u64> {
    opening_cells(h, a) + operand_cells(h, a, 3) + (said(18, 20) + seq![10u64])
}

/// The buffers that hold the text constants after the call.
pub(super) open spec fn rust_texts(refs: u64) -> Seq<Seq<u64>> {
    opening_texts() + operand_texts(refs, 3) + seq![said(18, 20)]
}

impl RustRow {
    /// What the run needs at the call. It reads five cells of the row and
    /// the name, and it creates at most seven buffers.
    pub(super) open spec fn ready(self, h: Seq<Seq<u64>>) -> bool {
        rowed(h, self.rows, self.at, 5) && feeds(h, self.rust, self.name) && roomy(h, 7)
    }

    /// The run inside the call at p, in round k.
    spec fn walk(self, fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, k: nat) -> Stretch {
        let refs = cell(p.h, self.rows, self.at, 1);
        Stretch { fs, bytes, p, id, x, o: p, b: p, a: self.rust,
            l: seq![self.rust, self.i, self.name, self.rows, self.at, refs, k as u64] }
    }
}

proof fn operand_count(refs: u64, n: nat)
    ensures operand_texts(refs, n).len() <= n,
    decreases n,
{
    if n > 0 { operand_count(refs, (n - 1) as nat); }
}

/// The call and the local with the kinds of the operands.
proof fn rust_enter(fs: Seq<Function>, bytes: Seq<u8>, id: usize, g: usize, o: usize, line: usize, p: Plain, x: Words,
    a: RustRow) -> (q: Plain)
    requires rust_code(fs, bytes, id, g, o, line), calls(fs, p, id), p.x == five(a.rust, a.i, a.name, a.rows, a.at, x),
        a.ready(p.h),
    ensures a.walk(fs, bytes, p, id, x, 0).stands(q, 7, 6, 17, seq![], seq![]),
{
    five_top(a.rust, a.i, a.name, a.rows, a.at, x);
    let l = seq![a.rust, a.i, a.name, a.rows, a.at];
    let w = a.walk(fs, bytes, p, id, x, 0);
    let refs = cell(p.h, a.rows, a.at, 1);
    let c0 = enter(fs, bytes, p, x, id, l, seq![a.rust, a.i, a.name, a.rows, a.at, 0, 0]);
    let c1 = beyond(fs, bytes, c0, 3, 4, 1);
    let q = store(fs, bytes, c1, 5, refs, Words::Empty);
    goes_walks(fs, bytes, p, 1, c0);
    walks_on(fs, bytes, p, 1, c0, 5, c1);
    walks_goes(fs, bytes, p, 6, c1, 1, q);
    laid_none(p, a.rust);
    assert(q.l =~= w.l);
    q
}

/// The text up to the second number of the row.
proof fn rust_name(w: Stretch, g: usize, o: usize, line: usize, a: RustRow, c: Plain) -> (q: Plain)
    requires rust_code(w.fs, w.bytes, w.id, g, o, line), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, 0),
        a.ready(w.p.h), w.stands(c, 7, 6, 17, seq![], seq![]),
    ensures w.stands(q, 25, 24, 47, said(3, 8) + cells(decimal(a.i)) + said(8, 16) + w.p.h[a.name as int]
        + said(16, 18) + cells(decimal(a.i)), opening_texts()),
{
    let i = cells(decimal(a.i));
    let none = Seq::<Seq<u64>>::empty();
    let code = w.fs[w.id as int].code@;
    let c1 = cited(w, c, 7, 6, 17, seq![], none, 0, quote(3, 8));
    let (s1, e1) = (said(3, 8), seq![said(3, 8)]);
    assert(seq![] + s1 =~= s1);
    assert(none + e1 =~= e1);
    let c2 = w.number(c1, 10, 9, 22, s1, e1, 0, 1);
    let c3 = cited(w, c2, 13, 12, 27, s1 + i, e1, 0, quote(8, 16));
    let (s3, e3) = (s1 + i + said(8, 16), e1 + seq![said(8, 16)]);
    let c4 = w.buffer(c3, 16, 15, 32, s3, e3, 0, 2);
    let s4 = s3 + w.p.h[a.name as int];
    let c5 = cited(w, c4, 19, 18, 37, s4, e3, 0, quote(16, 18));
    assert(e3 + seq![said(16, 18)] =~= opening_texts());
    w.number(c5, 22, 21, 42, s4 + said(16, 18), opening_texts(), 0, 1)
}

/// The operation number, up to the head of the loop.
proof fn rust_opening(w: Stretch, g: usize, o: usize, line: usize, a: RustRow, c: Plain, s: Seq<u64>) -> (q: Plain)
    requires rust_code(w.fs, w.bytes, w.id, g, o, line), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, 0),
        a.ready(w.p.h), w.stands(c, 25, 24, 47, s, opening_texts()),
    ensures w.stands(q, 33, 32, 62, s + seq![44u64] + cells(decimal(cell(w.p.h, a.rows, a.at, 0))), opening_texts()),
{
    let e = opening_texts();
    let v = cell(w.p.h, a.rows, a.at, 0);
    let c1 = w.word(c, 25, 24, 47, s, e, 0, 44);
    kept(w, c1, 28, 27, 52, s + seq![44u64], e, a.rows, a.at as int);
    laid_more(w.b, c1, w.a, s + seq![44u64], e, seq![]);
    let c2 = load(w.fs, w.bytes, c1, 0);
    let c3 = first(w.fs, w.bytes, c2, 3, 4);
    let q = super::leaf_walks::write_decimal(w.fs, w.bytes, c3, a.rust, v, Words::Empty);
    goes_walks(w.fs, w.bytes, c1, 1, c2);
    walks_on(w.fs, w.bytes, c1, 1, c2, 3, c3);
    walks_on(w.fs, w.bytes, c1, 4, c3, 1, q);
    grew(w, c1, 28, 27, 52, s + seq![44u64], e, q, 5, 5, 10, cells(decimal(v)));
    q
}

/// rows at 2 plus k plus get, above the other three arguments.
proof fn rust_operand(w: Stretch, g: usize, o: usize, line: usize, a: RustRow, k: nat, c: Plain, n: nat, ticks: int,
    s: Seq<u64>, e: Seq<Seq<u64>>) -> (q: Plain)
    requires rust_code(w.fs, w.bytes, w.id, g, o, line), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, k),
        a.ready(w.p.h), w.stands(c, n, 42, ticks, s, e), k < 3,
    ensures walks(w.fs, w.bytes, c, 10, q), q == moved(c, 10,
        four(a.rust, cell(w.p.h, a.rows, a.at, 1), k as u64, cell(w.p.h, a.rows, a.at, 2 + k as int), Words::Empty),
        w.l, 19),
{
    let (fs, bytes) = (w.fs, w.bytes);
    let refs = cell(w.p.h, a.rows, a.at, 1);
    let i = (a.at + 2) as u64;
    let j = (i + k) as u64;
    kept(w, c, n, 42, ticks, s, e, a.rows, j as int);
    let x = Words::Put(k as u64, Box::new(Words::Put(refs, Box::new(one(a.rust)))));
    let y = Words::Put(a.rows, Box::new(x));
    let c1 = load(fs, bytes, c, 0);
    let c2 = load(fs, bytes, c1, 5);
    let c3 = load(fs, bytes, c2, 6);
    let c4 = load(fs, bytes, c3, 3);
    let c5 = binary_by(fs, bytes, c4, 4, 2, 0);
    let c6 = load(fs, bytes, c5, 6);
    let c7 = combine(fs, bytes, c6, 0, i, k as u64, y);
    let q = read_cell(fs, bytes, c7, a.rows, j, x);
    goes_walks(fs, bytes, c, 1, c1);
    walks_goes(fs, bytes, c, 1, c1, 1, c2);
    walks_goes(fs, bytes, c, 2, c2, 1, c3);
    walks_goes(fs, bytes, c, 3, c3, 1, c4);
    walks_goes(fs, bytes, c, 4, c4, 3, c5);
    walks_goes(fs, bytes, c, 7, c5, 1, c6);
    walks_goes(fs, bytes, c, 8, c6, 1, c7);
    walks_on(fs, bytes, c, 9, c7, 1, q);
    q
}

/// rust refs k OPERAND argument drop
proof fn rust_argument(w: Stretch, g: usize, o: usize, line: usize, a: RustRow, k: nat, c: Plain, n: nat, ticks: int,
    s: Seq<u64>, e: Seq<Seq<u64>>) -> (q: Plain)
    requires rust_code(w.fs, w.bytes, w.id, g, o, line), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, k),
        a.ready(w.p.h), calls(w.fs, w.p, w.id), w.stands(c, n, 42, ticks, s, e), k < 3, e.len() <= 3 + k,
    ensures w.stands(q, n + 27, 54, ticks + 48,
        s + argument_cells(cell(w.p.h, a.rows, a.at, 1), k as u64, cell(w.p.h, a.rows, a.at, 2 + k as int)),
        e + argument_texts(cell(w.p.h, a.rows, a.at, 1), k as u64)),
{
    let (fs, bytes) = (w.fs, w.bytes);
    let refs = cell(w.p.h, a.rows, a.at, 1);
    let v = cell(w.p.h, a.rows, a.at, 2 + k as int);
    let (t, f) = (argument_cells(refs, k as u64, v), argument_texts(refs, k as u64));
    laid_more(w.b, c, w.a, s, e, t);
    let c1 = rust_operand(w, g, o, line, a, k, c, n, ticks, s, e);
    argument_call(fs, bytes, g, c1, Words::Empty, a.rust, refs, k as u64, v);
    let h = c1.h.update(a.rust as int, c1.h[a.rust as int] + t) + f;
    stores_walks(fs, bytes, c1, Words::Empty, 0, 16, 27, h, t.len() + total(f));
    let c2 = Plain { h, used: c1.used + (t.len() + total(f)), ..gave(c1, 0, Words::Empty, c1.paid + 27) };
    let q = drop_word(fs, bytes, c2, 0, Words::Empty);
    walks_on(fs, bytes, c, 10, c1, 16, c2);
    walks_on(fs, bytes, c, 26, c2, 1, q);
    spread(w, c, n, 42, ticks, s, e, q, 27, 12, 48, t, f);
    q
}

/// One round: a comma and one operand.
proof fn rust_round(w: Stretch, g: usize, o: usize, line: usize, a: RustRow, k: nat, c: Plain, n: nat, ticks: int,
    s: Seq<u64>, e: Seq<Seq<u64>>) -> (q: Plain)
    requires rust_code(w.fs, w.bytes, w.id, g, o, line), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, k),
        a.ready(w.p.h), calls(w.fs, w.p, w.id), w.stands(c, n, 32, ticks, s, e), k < 3, e.len() <= 3 + k,
    ensures a.walk(w.fs, w.bytes, w.p, w.id, w.x, k + 1).stands(q, n + 40, 32, ticks + 68, s + (seq![44u64]
            + argument_cells(cell(w.p.h, a.rows, a.at, 1), k as u64, cell(w.p.h, a.rows, a.at, 2 + k as int))),
        e + argument_texts(cell(w.p.h, a.rows, a.at, 1), k as u64)),
{
    let refs = cell(w.p.h, a.rows, a.at, 1);
    let v = cell(w.p.h, a.rows, a.at, 2 + k as int);
    let (t, f) = (argument_cells(refs, k as u64, v), argument_texts(refs, k as u64));
    let s1 = s + seq![44u64];
    let c1 = headed(w, c, n, 32, ticks, s, e, 6, 3, 59);
    let c2 = w.word(c1, n + 5, 39, ticks + 8, s, e, 0, 44);
    let c3 = rust_argument(w, g, o, line, a, k, c2, n + 8, ticks + 13, s1, e);
    assert(s1 + t =~= s + (seq![44u64] + t));
    let z = a.walk(w.fs, w.bytes, w.p, w.id, w.x, k + 1);
    assert(w.l.update(6, (k + 1) as u64) =~= z.l);
    turned(w, c3, n + 35, 54, ticks + 61, s1 + t, e + f, 6, 32, z)
}

/// The state at the head after n rounds.
proof fn rust_rounds(w: Stretch, g: usize, o: usize, line: usize, a: RustRow, n: nat, c: Plain, s: Seq<u64>)
    -> (q: Plain)
    requires rust_code(w.fs, w.bytes, w.id, g, o, line), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, 0),
        a.ready(w.p.h), calls(w.fs, w.p, w.id), w.stands(c, 33, 32, 62, s, opening_texts()), n <= 3,
    ensures a.walk(w.fs, w.bytes, w.p, w.id, w.x, n).stands(q, 33 + 40 * n, 32, 62 + 68 * n as int,
        s + operand_cells(w.p.h, a, n), opening_texts() + operand_texts(cell(w.p.h, a.rows, a.at, 1), n)),
    decreases n,
{
    let refs = cell(w.p.h, a.rows, a.at, 1);
    if n == 0 {
        assert(s + operand_cells(w.p.h, a, 0) =~= s);
        assert(opening_texts() + operand_texts(refs, 0) =~= opening_texts());
        c
    } else {
        let k = (n - 1) as nat;
        let r = rust_rounds(w, g, o, line, a, k, c, s);
        let (s1, e1) = (s + operand_cells(w.p.h, a, k), opening_texts() + operand_texts(refs, k));
        operand_count(refs, k);
        let z = a.walk(w.fs, w.bytes, w.p, w.id, w.x, k);
        let q = rust_round(z, g, o, line, a, k, r, 33 + 40 * k, 62 + 68 * k as int, s1, e1);
        assert(s1 + (seq![44u64] + argument_cells(refs, k as u64, cell(w.p.h, a.rows, a.at, 2 + k as int)))
            =~= s + operand_cells(w.p.h, a, n));
        assert(e1 + argument_texts(refs, k as u64) =~= opening_texts() + operand_texts(refs, n));
        q
    }
}

/// The end of the line, from the head after the last round.
proof fn rust_close(w: Stretch, g: usize, o: usize, line: usize, a: RustRow, c: Plain, n: nat, ticks: int,
    s: Seq<u64>, e: Seq<Seq<u64>>) -> (q: Plain)
    requires rust_code(w.fs, w.bytes, w.id, g, o, line), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, 3),
        a.ready(w.p.h), calls(w.fs, w.p, w.id), w.stands(c, n, 32, ticks, s, e), e.len() <= 6,
    ensures w.stands(q, n + 23, 63, ticks + 30, s + (said(18, 20) + seq![10u64]), e + seq![said(18, 20)]),
{
    let (fs, bytes) = (w.fs, w.bytes);
    let t = said(18, 20);
    let f = seq![t];
    let r = t + seq![10u64];
    let c1 = headed(w, c, n, 32, ticks, s, e, 6, 3, 59);
    laid_more(w.b, c1, w.a, s, e, r);
    let (start, end) = match w.code(60) { Kind::Text { start, end } => (start, end), _ => (0, 0) };
    let y = c1.h.len() as u64;
    assert(suits(w.fs[w.id as int].code@[60].kind, RUST@[60], bytes, g, o));
    let c2 = load(fs, bytes, c1, 0);
    let c3 = place_text(fs, bytes, c2, start, end);
    assert(c3.h[a.rust as int] == c1.h[a.rust as int]);
    assert(c3.h[y as int] == t);
    output_call(fs, bytes, o, line, c3, Words::Empty, a.rust, y);
    let h = c3.h.update(a.rust as int, c3.h[a.rust as int] + r);
    stores_walks(fs, bytes, c3, Words::Empty, 0, 14, 18, h, r.len());
    let c4 = Plain { h, used: c3.used + r.len(), ..gave(c3, 0, Words::Empty, c3.paid + 18) };
    let q = drop_word(fs, bytes, c4, 0, Words::Empty);
    goes_walks(fs, bytes, c1, 1, c2);
    walks_on(fs, bytes, c1, 1, c2, 1, c3);
    walks_on(fs, bytes, c1, 2, c3, 14, c4);
    walks_on(fs, bytes, c1, 16, c4, 1, q);
    assert(h =~= c1.h.update(a.rust as int, c1.h[a.rust as int] + r) + f);
    single(t);
    spread(w, c1, n + 6, 59, ticks + 8, s, e, q, 17, 4, 22, r, f);
    q
}

pub(super) proof fn rust_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, argument: usize, output: usize,
    line: usize, p: Plain, x: Words, a: RustRow)
    requires rust_code(fs, bytes, id, argument, output, line), calls(fs, p, id),
        p.x == five(a.rust, a.i, a.name, a.rows, a.at, x), a.ready(p.h),
    ensures ({
            let (s, e) = (rust_cells(p.h, a), rust_texts(cell(p.h, a.rows, a.at, 1)));
            stores(fs, bytes, p, x, 0, 178, 297, p.h.update(a.rust as int, p.h[a.rust as int] + s) + e,
                s.len() + total(e))
        }),
{
    let refs = cell(p.h, a.rows, a.at, 1);
    let (s, e) = (rust_cells(p.h, a), rust_texts(refs));
    let w = a.walk(fs, bytes, p, id, x, 0);
    let z = a.walk(fs, bytes, p, id, x, 3);
    let c1 = rust_enter(fs, bytes, id, argument, output, line, p, x, a);
    let c2 = rust_name(w, argument, output, line, a, c1);
    let s2 = said(3, 8) + cells(decimal(a.i)) + said(8, 16) + p.h[a.name as int] + said(16, 18) + cells(decimal(a.i));
    let c3 = rust_opening(w, argument, output, line, a, c2, s2);
    let c4 = rust_rounds(w, argument, output, line, a, 3, c3, opening_cells(p.h, a));
    operand_count(refs, 3);
    let (s4, e4) = (opening_cells(p.h, a) + operand_cells(p.h, a, 3), opening_texts() + operand_texts(refs, 3));
    let c5 = rust_close(z, argument, output, line, a, c4, 153, 266, s4, e4);
    z.zero(c5, 176, 63, 296, s, e);
    laid_live(p, c5, a.rust, s, e);
    walks_back(fs, bytes, p, x, 0, 178, 297, p.h.update(a.rust as int, p.h[a.rust as int] + s) + e,
        s.len() + total(e));
}

/// The number of decimal digits.
pub(super) open spec fn digits(n: u64) -> nat { decimal(n).len() }

/// What operand k adds: its digits, and v or twice u64.
pub(super) open spec fn operand_size(h: Seq<Seq<u64>>, a: RustRow, k: int) -> nat {
    digits(cell(h, a.rows, a.at, 2 + k)) + if refers(cell(h, a.rows, a.at, 1), k as u64) { 1nat } else { 6 }
}

proof fn total_joined(e: Seq<Seq<u64>>, f: Seq<Seq<u64>>)
    ensures total(e + f) == total(e) + total(f),
{
    live_joined(e, f, f.len());
}

/// The cells of rust_call as one number.
pub(super) proof fn rust_size(h: Seq<Seq<u64>>, a: RustRow)
    ensures rust_cells(h, a).len() + total(rust_texts(cell(h, a.rows, a.at, 1)))
        == 39 + h[a.name as int].len() + 2 * digits(a.i) + digits(cell(h, a.rows, a.at, 0))
            + operand_size(h, a, 0) + operand_size(h, a, 1) + operand_size(h, a, 2),
{
    let refs = cell(h, a.rows, a.at, 1);
    reveal_with_fuel(operand_cells, 4);
    reveal_with_fuel(operand_texts, 4);
    total_joined(opening_texts() + operand_texts(refs, 3), seq![said(18, 20)]);
    total_joined(opening_texts(), operand_texts(refs, 3));
    total_joined(operand_texts(refs, 2), argument_texts(refs, 2));
    total_joined(operand_texts(refs, 1), argument_texts(refs, 1));
    total_joined(operand_texts(refs, 0), argument_texts(refs, 0));
    single(said(18, 20));
    single(said(0, 3));
    assert(total(opening_texts()) == 15) by { reveal_with_fuel(live, 4); }
    assert(total(Seq::<Seq<u64>>::empty()) == 0);
}

// 96 node_fields: the twelve fixed fields of one node

/// The arguments of node_fields.
pub(super) struct NodeRow { pub nodes: u64, pub names: u64, pub views: u64, pub rows: u64, pub row: u64, pub at: u64 }

impl NodeRow {
    /// Cell 0 counts the names from 1.
    pub(super) open spec fn name(self, h: Seq<Seq<u64>>) -> u64 {
        h[self.names as int][cell(h, self.rows, self.at, 0) - 1]
    }

    /// Cell 9 is the position of the view.
    pub(super) open spec fn view(self, h: Seq<Seq<u64>>) -> u64 {
        h[self.views as int][cell(h, self.rows, self.at, 9) as int]
    }

    /// What the run needs at the call. All eleven cells of the row are read,
    /// and two of them lead to the handles of the name and the view.
    pub(super) open spec fn ready(self, h: Seq<Seq<u64>>) -> bool {
        &&& rowed(h, self.rows, self.at, 11)
        &&& held(h, self.names) && 1 <= cell(h, self.rows, self.at, 0) <= h[self.names as int].len()
        &&& held(h, self.views) && cell(h, self.rows, self.at, 9) < h[self.views as int].len()
        &&& feeds(h, self.nodes, self.name(h)) && feeds(h, self.nodes, self.view(h))
    }

    spec fn walk(self, fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, x: Words, k: nat) -> Stretch {
        Stretch { fs, bytes, p, id, x, o: p, b: p, a: self.nodes,
            l: seq![self.nodes, self.names, self.views, self.rows, self.row, self.at, k as u64] }
    }
}

/// The number of the row, cell 10, the name and the view.
pub(super) open spec fn node_opening(h: Seq<Seq<u64>>, a: NodeRow) -> Seq<u64> {
    cells(decimal(a.row)) + word_cells(cell(h, a.rows, a.at, 10)) + seq![32u64] + h[a.name(h) as int]
        + seq![32u64] + h[a.view(h) as int]
}

/// Cells 1 to n, each after a blank.
pub(super) open spec fn node_words(h: Seq<Seq<u64>>, a: NodeRow, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] } else { node_words(h, a, (n - 1) as nat) + word_cells(cell(h, a.rows, a.at, n as int)) }
}

pub(super) open spec fn node_cells(h: Seq<Seq<u64>>, a: NodeRow) -> Seq<u64> {
    node_opening(h, a) + node_words(h, a, 8)
}

/// nodes rows at k plus get append_word drop, where k is a constant or the
/// loop counter.
proof fn node_word(w: Stretch, word: usize, a: NodeRow, j: nat, c: Plain, n: nat, pc: int, ticks: int, s: Seq<u64>,
    k: u64) -> (q: Plain)
    requires fields_code(w.fs, w.bytes, w.id, word), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, j),
        a.ready(w.p.h), calls(w.fs, w.p, w.id), w.stands(c, n, pc, ticks, s, seq![]), k <= 10, pc == 3 || pc == 44,
        pushes(w.code(pc + 3), w.l, k),
    ensures w.stands(q, n + 16, pc + 8, ticks + 27, s + word_cells(cell(w.p.h, a.rows, a.at, k as int)), seq![]),
{
    let (fs, bytes) = (w.fs, w.bytes);
    let e = Words::Empty;
    let v = cell(w.p.h, a.rows, a.at, k as int);
    let t = word_cells(v);
    kept(w, c, n, pc, ticks, s, seq![], a.rows, a.at + k);
    laid_more(w.b, c, w.a, s, seq![], t);
    let c1 = load(fs, bytes, c, 0);
    let c2 = beyond(fs, bytes, c1, 3, 5, k);
    word_call(fs, bytes, word, c2, e, a.nodes, v);
    let h = c2.h.update(a.nodes as int, c2.h[a.nodes as int] + t);
    stores_walks(fs, bytes, c2, e, 0, 9, 13, h, t.len());
    let c3 = Plain { h, used: c2.used + t.len(), ..gave(c2, 0, e, c2.paid + 13) };
    let q = drop_word(fs, bytes, c3, 0, e);
    goes_walks(fs, bytes, c, 1, c1);
    walks_on(fs, bytes, c, 1, c1, 5, c2);
    walks_on(fs, bytes, c, 6, c2, 9, c3);
    walks_on(fs, bytes, c, 15, c3, 1, q);
    grew(w, c, n, pc, ticks, s, seq![], q, 16, 8, 27, t);
    q
}

/// nodes names rows at get 1 minus get cat
proof fn node_name(w: Stretch, word: usize, a: NodeRow, c: Plain, s: Seq<u64>) -> (q: Plain)
    requires fields_code(w.fs, w.bytes, w.id, word), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, 0),
        a.ready(w.p.h), w.stands(c, 23, 14, 43, s, seq![]),
    ensures w.stands(q, 32, 23, 63, s + w.p.h[a.name(w.p.h) as int], seq![]),
{
    let (fs, bytes) = (w.fs, w.bytes);
    let v = cell(w.p.h, a.rows, a.at, 0);
    let y = a.name(w.p.h);
    let e = Words::Put(a.names, Box::new(one(a.nodes)));
    kept(w, c, 23, 14, 43, s, seq![], a.rows, a.at as int);
    kept(w, c, 23, 14, 43, s, seq![], a.names, v - 1);
    laid_more(w.b, c, w.a, s, seq![], w.p.h[y as int]);
    let c1 = load(fs, bytes, c, 0);
    let c2 = load(fs, bytes, c1, 1);
    let c3 = first(fs, bytes, c2, 3, 5);
    let c4 = literal(fs, bytes, c3, 1);
    let c5 = combine(fs, bytes, c4, 1, v, 1, e);
    let c6 = read_cell(fs, bytes, c5, a.names, (v - 1) as u64, one(a.nodes));
    let q = write_buffer(fs, bytes, c6, a.nodes, y, Words::Empty);
    goes_walks(fs, bytes, c, 1, c1);
    walks_goes(fs, bytes, c, 1, c1, 1, c2);
    walks_on(fs, bytes, c, 2, c2, 3, c3);
    walks_goes(fs, bytes, c, 5, c3, 1, c4);
    walks_goes(fs, bytes, c, 6, c4, 1, c5);
    walks_on(fs, bytes, c, 7, c5, 1, c6);
    walks_on(fs, bytes, c, 8, c6, 1, q);
    grew(w, c, 23, 14, 43, s, seq![], q, 9, 9, 20, w.p.h[y as int]);
    q
}

/// nodes views rows at 9 plus get get cat
proof fn node_view(w: Stretch, word: usize, a: NodeRow, c: Plain, s: Seq<u64>) -> (q: Plain)
    requires fields_code(w.fs, w.bytes, w.id, word), w == a.walk(w.fs, w.bytes, w.p, w.id, w.x, 0),
        a.ready(w.p.h), w.stands(c, 35, 26, 68, s, seq![]),
    ensures w.stands(q, 44, 35, 88, s + w.p.h[a.view(w.p.h) as int], seq![]),
{
    let (fs, bytes) = (w.fs, w.bytes);
    let v = cell(w.p.h, a.rows, a.at, 9);
    let y = a.view(w.p.h);
    kept(w, c, 35, 26, 68, s, seq![], a.rows, a.at + 9);
    kept(w, c, 35, 26, 68, s, seq![], a.views, v as int);
    laid_more(w.b, c, w.a, s, seq![], w.p.h[y as int]);
    let c1 = load(fs, bytes, c, 0);
    let c2 = load(fs, bytes, c1, 2);
    let c3 = beyond(fs, bytes, c2, 3, 5, 9);
    let c4 = read_cell(fs, bytes, c3, a.views, v, one(a.nodes));
    let q = write_buffer(fs, bytes, c4, a.nodes, y, Words::Empty);
    goes_walks(fs, bytes, c, 1, c1);
    walks_goes(fs, bytes, c, 1, c1, 1, c2);
    walks_on(fs, bytes, c, 2, c2, 5, c3);
    walks_on(fs, bytes, c, 7, c3, 1, c4);
    walks_on(fs, bytes, c, 8, c4, 1, q);
    grew(w, c, 35, 26, 68, s, seq![], q, 9, 9, 20, w.p.h[y as int]);
    q
}

/// From the call to the head of the loop.
proof fn node_start(fs: Seq<Function>, bytes: Seq<u8>, id: usize, word: usize, p: Plain, x: Words, a: NodeRow)
    -> (q: Plain)
    requires fields_code(fs, bytes, id, word), calls(fs, p, id), a.ready(p.h), p.x == Words::Put(a.at,
            Box::new(Words::Put(a.row, Box::new(four(a.nodes, a.names, a.views, a.rows, x))))),
    ensures a.walk(fs, bytes, p, id, x, 1).stands(q, 46, 37, 90, node_opening(p.h, a), seq![]),
{
    let l = seq![a.nodes, a.names, a.views, a.rows, a.row, a.at];
    assert(top(p.x, 6) == Some((l, x))) by {
        reveal_with_fuel(top, 7);
        assert(top(p.x, 6)->Some_0.0 =~= l);
    }
    let w = a.walk(fs, bytes, p, id, x, 0);
    let z = a.walk(fs, bytes, p, id, x, 1);
    let c0 = enter(fs, bytes, p, x, id, l, w.l);
    goes_walks(fs, bytes, p, 1, c0);
    laid_none(p, a.nodes);
    let blank = seq![32u64];
    let c1 = w.number(c0, 1, 0, 6, seq![], seq![], 0, 4);
    let s1 = cells(decimal(a.row));
    assert(seq![] + s1 =~= s1);
    let c2 = node_word(w, word, a, 0, c1, 4, 3, 11, s1, 10);
    let s2 = s1 + word_cells(cell(p.h, a.rows, a.at, 10));
    let c3 = w.word(c2, 20, 11, 38, s2, seq![], 0, 32);
    let c4 = node_name(w, word, a, c3, s2 + blank);
    let s4 = s2 + blank + p.h[a.name(p.h) as int];
    let c5 = w.word(c4, 32, 23, 63, s4, seq![], 0, 32);
    let c6 = node_view(w, word, a, c5, s4 + blank);
    let c7 = literal(fs, bytes, c6, 1);
    let q = store(fs, bytes, c7, 6, 1, Words::Empty);
    walks_goes(fs, bytes, p, 44, c6, 1, c7);
    walks_goes(fs, bytes, p, 45, c7, 1, q);
    assert(q.l =~= z.l);
    q
}

/// The state at the head after n rounds. The counter starts at 1.
proof fn node_rounds(fs: Seq<Function>, bytes: Seq<u8>, id: usize, word: usize, p: Plain, x: Words, a: NodeRow,
    n: nat, c: Plain) -> (q: Plain)
    requires fields_code(fs, bytes, id, word), calls(fs, p, id), a.ready(p.h), n <= 8,
        a.walk(fs, bytes, p, id, x, 1).stands(c, 46, 37, 90, node_opening(p.h, a), seq![]),
    ensures a.walk(fs, bytes, p, id, x, n + 1).stands(q, 46 + 26 * n, 37, 90 + 42 * n as int,
        node_opening(p.h, a) + node_words(p.h, a, n), seq![]),
    decreases n,
{
    let s = node_opening(p.h, a);
    if n == 0 {
        assert(s + node_words(p.h, a, 0) =~= s);
        c
    } else {
        let k = (n - 1) as nat;
        let r = node_rounds(fs, bytes, id, word, p, x, a, k, c);
        let w = a.walk(fs, bytes, p, id, x, n);
        let z = a.walk(fs, bytes, p, id, x, n + 1);
        let (m, t) = (46 + 26 * k, 90 + 42 * k as int);
        let s1 = s + node_words(p.h, a, k);
        let v = word_cells(cell(p.h, a.rows, a.at, n as int));
        let c1 = headed(w, r, m, 37, t, s1, seq![], 6, 9, 57);
        let c2 = node_word(w, word, a, n, c1, m + 5, 44, t + 8, s1, n as u64);
        assert(s1 + v =~= s + node_words(p.h, a, n));
        assert(w.l.update(6, (n + 1) as u64) =~= z.l);
        turned(w, c2, m + 21, 52, t + 35, s1 + v, seq![], 6, 37, z)
    }
}

pub(super) proof fn node_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, word: usize, p: Plain, x: Words,
    a: NodeRow)
    requires fields_code(fs, bytes, id, word), calls(fs, p, id), a.ready(p.h), p.x == Words::Put(a.at,
            Box::new(Words::Put(a.row, Box::new(four(a.nodes, a.names, a.views, a.rows, x))))),
    ensures ({
            let s = node_cells(p.h, a);
            stores(fs, bytes, p, x, 0, 262, 435, p.h.update(a.nodes as int, p.h[a.nodes as int] + s), s.len())
        }),
{
    let s = node_cells(p.h, a);
    let w = a.walk(fs, bytes, p, id, x, 9);
    let c1 = node_start(fs, bytes, id, word, p, x, a);
    let c2 = node_rounds(fs, bytes, id, word, p, x, a, 8, c1);
    let c3 = headed(w, c2, 254, 37, 426, s, seq![], 6, 9, 57);
    w.zero(c3, 260, 57, 434, s, seq![]);
    laid_live(p, c3, a.nodes, s, seq![]);
    let h = p.h.update(a.nodes as int, p.h[a.nodes as int] + s);
    assert(c3.h =~= h);
    walks_back(fs, bytes, p, x, 0, 262, 435, h, s.len());
}

/// The cells of node_call as one number.
pub(super) proof fn node_size(h: Seq<Seq<u64>>, a: NodeRow)
    ensures node_cells(h, a).len() == 11 + h[a.name(h) as int].len() + h[a.view(h) as int].len() + digits(a.row)
        + digits(cell(h, a.rows, a.at, 1)) + digits(cell(h, a.rows, a.at, 2)) + digits(cell(h, a.rows, a.at, 3))
        + digits(cell(h, a.rows, a.at, 4)) + digits(cell(h, a.rows, a.at, 5)) + digits(cell(h, a.rows, a.at, 6))
        + digits(cell(h, a.rows, a.at, 7)) + digits(cell(h, a.rows, a.at, 8)) + digits(cell(h, a.rows, a.at, 10)),
{
    reveal_with_fuel(node_words, 9);
}
}
