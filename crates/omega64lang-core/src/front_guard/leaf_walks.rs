//! Segments of a run that may read and write buffers, and counted loops.
//! A segment has no premise about a finished run. Its end state gives the
//! contents, the running total and the price. What must hold before a
//! buffer instruction is a premise of its block, so a call site proves it
//! from its own state.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::gave;
use super::leaf_scalars::{at, goes, moved, yields};
use super::replay_link::{live, segment_fits, spills, stream};
use crate::business_render::decimal;
use crate::mode_transfer::quota;

verus! {
/// n instructions lead from p to q, and none of them breaks a rule of the
/// streams. Any instruction is allowed. A refused one makes it false.
#[verifier::opaque]
pub(super) open spec fn walks(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain) -> bool
    decreases n,
{
    if n == 0 { q == p } else {
        &&& !spills(fs, p)
        &&& match p.turn(fs, bytes) {
            Turn::Go(r) => walks(fs, bytes, r, (n - 1) as nat, q),
            _ => false,
        }
    }
}

pub(super) proof fn walks_on(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, m: nat, r: Plain)
    requires walks(fs, bytes, p, n, q), walks(fs, bytes, q, m, r),
    ensures walks(fs, bytes, p, n + m, r),
    decreases n,
{
    reveal_with_fuel(walks, 2);
    if n > 0 {
        if let Turn::Go(s) = p.turn(fs, bytes) { walks_on(fs, bytes, s, (n - 1) as nat, q, m, r); }
    }
}

/// A segment without buffer instructions is one of these.
pub(super) proof fn goes_walks(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain)
    requires goes(fs, bytes, p, n, q),
    ensures walks(fs, bytes, p, n, q),
    decreases n,
{
    reveal_with_fuel(goes, 2);
    reveal_with_fuel(walks, 2);
    if n > 0 { goes_walks(fs, bytes, p.turn(fs, bytes)->Go_0, (n - 1) as nat, q); }
}

pub(super) proof fn walks_goes(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, m: nat, r: Plain)
    requires walks(fs, bytes, p, n, q), goes(fs, bytes, q, m, r),
    ensures walks(fs, bytes, p, n + m, r),
{
    goes_walks(fs, bytes, q, m, r);
    walks_on(fs, bytes, p, n, q, m, r);
}

/// The two views of a segment are the same.
pub(super) proof fn walks_run(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain)
    ensures walks(fs, bytes, p, n, q) <==> p.run(fs, bytes, n) == Turn::Go(q) && p.safe(fs, bytes, n),
    decreases n,
{
    reveal_with_fuel(walks, 2);
    if n > 0 {
        if let Turn::Go(r) = p.turn(fs, bytes) { walks_run(fs, bytes, r, (n - 1) as nat, q); }
    }
}

/// The call at p returns v in place of its arguments after n steps and
/// ticks more. The contents are then h and hold exactly cells more than
/// before. The running total also grows by cells. The run keeps the rules
/// of the streams, and it fits if the runtime has room for the new cells.
pub(super) open spec fn stores(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int,
    h: Seq<Seq<u64>>, cells: nat) -> bool {
    let q = Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) };
    &&& p.run(fs, bytes, n) == Turn::Go(q) && p.leads(fs, bytes, Turn::Go(q))
    &&& q.live() == p.live() + cells && p.safe(fs, bytes, n)
    &&& p.live() + cells <= quota() ==> p.fits(fs, bytes, n)
}

pub(super) proof fn walks_back(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int,
    h: Seq<Seq<u64>>, cells: nat)
    requires live(h, h.len()) == p.live() + cells, walks(fs, bytes, p, n,
        Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) }),
    ensures stores(fs, bytes, p, x, v, n, ticks, h, cells),
{
    let q = Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) };
    walks_run(fs, bytes, p, n, q);
    if p.live() + cells <= quota() { segment_fits(fs, bytes, p, n); }
}

/// A proved call is a segment of its caller.
pub(super) proof fn stores_walks(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int,
    h: Seq<Seq<u64>>, cells: nat)
    requires stores(fs, bytes, p, x, v, n, ticks, h, cells),
    ensures walks(fs, bytes, p, n, Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) }),
{
    walks_run(fs, bytes, p, n, Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) });
}

pub(super) proof fn yields_walks(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int)
    requires yields(fs, bytes, p, x, v, n, ticks),
    ensures walks(fs, bytes, p, n, gave(p, v, x, p.paid + ticks)),
{
    walks_run(fs, bytes, p, n, gave(p, v, x, p.paid + ticks));
}

// Reads. The contents and the total stay the same.

/// a i get
pub(super) proof fn read_cell(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: u64, i: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(14), p.x == Words::Put(i, Box::new(Words::Put(a, Box::new(e)))),
        held(p.h, a), i < p.h[a as int].len(),
    ensures walks(fs, bytes, p, 1, q), q == moved(p, 1, Words::Put(p.h[a as int][i as int], Box::new(e)), p.l, 4),
{
    reveal_with_fuel(walks, 2);
    moved(p, 1, Words::Put(p.h[a as int][i as int], Box::new(e)), p.l, 4)
}

// Writes. Each of them adds cells at the end of one buffer.

/// p with s added to the buffer a.
pub(super) open spec fn grown(p: Plain, a: u64, s: Seq<u64>) -> Plain {
    Plain { h: p.h.update(a as int, p.h[a as int] + s), used: p.used + s.len(), ..p }
}

pub(super) proof fn grown_twice(p: Plain, a: u64, s: Seq<u64>, t: Seq<u64>)
    requires held(p.h, a),
    ensures grown(grown(p, a, s), a, t) == grown(p, a, s + t), held(grown(p, a, s).h, a),
{
    let q = grown(p, a, s);
    assert(q.h[a as int] == p.h[a as int] + s);
    assert((p.h[a as int] + s) + t =~= p.h[a as int] + (s + t));
    assert(grown(q, a, t).h =~= grown(p, a, s + t).h);
}

pub(super) proof fn grown_none(p: Plain, a: u64)
    requires held(p.h, a),
    ensures grown(p, a, seq![]) == p,
{
    assert(p.h[a as int] + seq![] =~= p.h[a as int]);
    assert(grown(p, a, seq![]).h =~= p.h);
}

proof fn live_changed(h: Seq<Seq<u64>>, a: int, c: Seq<u64>, n: nat)
    requires n <= h.len(), 0 <= a < h.len(),
    ensures live(h.update(a, c), n) == live(h, n) + (if a < n { c.len() - h[a].len() } else { 0 }),
    decreases n,
{
    if n > 0 { live_changed(h, a, c, (n - 1) as nat); }
}

/// The live size grows by exactly the new cells.
pub(super) proof fn grown_live(p: Plain, a: u64, s: Seq<u64>)
    requires held(p.h, a),
    ensures grown(p, a, s).live() == p.live() + s.len(),
{
    live_changed(p.h, a as int, p.h[a as int] + s, p.h.len());
}

/// The segment from p to q adds k cells and keeps the rules of the streams.
/// It fits if the runtime has room for the new cells at its start.
pub(super) open spec fn writes(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, k: nat) -> bool {
    &&& q.used == p.used + k && q.live() == p.live() + k && p.safe(fs, bytes, n)
    &&& p.live() + k <= quota() ==> p.fits(fs, bytes, n)
}

pub(super) proof fn written(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, k: nat)
    requires walks(fs, bytes, p, n, q), q.used == p.used + k, q.live() == p.live() + k,
    ensures writes(fs, bytes, p, n, q, k),
{
    walks_run(fs, bytes, p, n, q);
    if p.live() + k <= quota() { segment_fits(fs, bytes, p, n); }
}

/// b w push. A stream takes bytes only.
pub(super) proof fn write_word(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: u64, w: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(16), p.x == Words::Put(w, Box::new(Words::Put(a, Box::new(e)))),
        held(p.h, a), stream(a) ==> w <= 255,
    ensures walks(fs, bytes, p, 1, q), q == moved(grown(p, a, seq![w]), 1, e, p.l, 3),
        writes(fs, bytes, p, 1, q, 1),
{
    reveal_with_fuel(walks, 2);
    assert(p.h[a as int].push(w) =~= p.h[a as int] + seq![w]);
    let q = moved(grown(p, a, seq![w]), 1, e, p.l, 3);
    grown_live(p, a, seq![w]);
    written(fs, bytes, p, 1, q, (seq![w]).len());
    q
}

/// What cat asks of its two buffers. A stream takes bytes or the other
/// stream, and a word buffer does not take a stream.
pub(super) open spec fn joins_buffer(h: Seq<Seq<u64>>, a: u64, b: u64) -> bool {
    &&& held(h, a) && held(h, b)
    &&& if stream(a) {
        stream(b) || forall |i: int| 0 <= i < h[b as int].len() ==> #[trigger] h[b as int][i] <= 255
    } else { !stream(b) }
}

/// b s cat
pub(super) proof fn write_buffer(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: u64, b: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(17), p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(e)))),
        joins_buffer(p.h, a, b),
    ensures walks(fs, bytes, p, 1, q), q == moved(grown(p, a, p.h[b as int]), 1, e, p.l, 3),
        writes(fs, bytes, p, 1, q, p.h[b as int].len()),
{
    reveal_with_fuel(walks, 2);
    let q = moved(grown(p, a, p.h[b as int]), 1, e, p.l, 3);
    grown_live(p, a, p.h[b as int]);
    written(fs, bytes, p, 1, q, (p.h[b as int]).len());
    q
}

/// b n num. Digits fit in every buffer.
pub(super) proof fn write_decimal(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: u64, w: u64, e: Words)
    -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(21), p.x == Words::Put(w, Box::new(Words::Put(a, Box::new(e)))),
        held(p.h, a),
    ensures walks(fs, bytes, p, 1, q), q == moved(grown(p, a, cells(decimal(w))), 1, e, p.l, 3),
        writes(fs, bytes, p, 1, q, cells(decimal(w)).len()),
{
    reveal_with_fuel(walks, 2);
    let q = moved(grown(p, a, cells(decimal(w))), 1, e, p.l, 3);
    grown_live(p, a, cells(decimal(w)));
    written(fs, bytes, p, 1, q, (cells(decimal(w))).len());
    q
}

/// A literal.
pub(super) proof fn literal(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Local(Local::Push(v)),
    ensures goes(fs, bytes, p, 1, q), q == moved(p, 1, Words::Put(v, Box::new(p.x)), p.l, 1),
{
    reveal_with_fuel(goes, 2);
    moved(p, 1, Words::Put(v, Box::new(p.x)), p.l, 1)
}

// Counted loops.

pub(super) open spec fn sum(f: spec_fn(nat) -> nat, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { sum(f, (n - 1) as nat) + f((n - 1) as nat) }
}

pub(super) proof fn sum_same(c: nat, n: nat)
    ensures sum(|i: nat| c, n) == c * n,
    decreases n,
{
    if n > 0 {
        sum_same(c, (n - 1) as nat);
        assert(c * (n - 1) + c == c * n) by (nonlinear_arith);
    } else {
        assert(c * n == 0) by (nonlinear_arith) requires n == 0;
    }
}

/// A segment of k steps from p ends in a state with the given property. It
/// costs t ticks and adds c cells to the total.
pub(super) open spec fn segment(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: nat, t: nat, c: nat,
    end: spec_fn(Plain) -> bool) -> bool {
    exists |q: Plain| #[trigger] walks(fs, bytes, p, k, q) && end(q) && q.paid == p.paid + t && q.used == p.used + c
}

/// inv(i, p) says that p is a state at the head of the loop before round i.
/// If each round leads from inv(i) to inv(i + 1), then n rounds lead from
/// inv(0) to inv(n). The steps, ticks and cells of a round may depend on
/// its number, and they add up.
pub(super) proof fn rounds(fs: Seq<Function>, bytes: Seq<u8>, inv: spec_fn(nat, Plain) -> bool,
    steps: spec_fn(nat) -> nat, ticks: spec_fn(nat) -> nat, more: spec_fn(nat) -> nat, n: nat, p: Plain)
    -> (q: Plain)
    requires inv(0, p), forall |i: nat, r: Plain| i < n && #[trigger] inv(i, r) ==>
        segment(fs, bytes, r, steps(i), ticks(i), more(i), |s: Plain| inv(i + 1, s)),
    ensures walks(fs, bytes, p, sum(steps, n), q), inv(n, q), q.paid == p.paid + sum(ticks, n),
        q.used == p.used + sum(more, n),
    decreases n,
{
    if n == 0 {
        reveal_with_fuel(walks, 1);
        p
    } else {
        let i = (n - 1) as nat;
        let r = rounds(fs, bytes, inv, steps, ticks, more, i, p);
        let end = |s: Plain| inv(i + 1, s);
        assert(segment(fs, bytes, r, steps(i), ticks(i), more(i), end));
        let q = choose |q: Plain| #[trigger] walks(fs, bytes, r, steps(i), q) && end(q)
            && q.paid == r.paid + ticks(i) && q.used == r.used + more(i);
        walks_on(fs, bytes, p, sum(steps, i), r, steps(i), q);
        q
    }
}

/// A whole loop: n rounds and then the segment that leaves it.
pub(super) proof fn counted(fs: Seq<Function>, bytes: Seq<u8>, inv: spec_fn(nat, Plain) -> bool,
    steps: spec_fn(nat) -> nat, ticks: spec_fn(nat) -> nat, more: spec_fn(nat) -> nat, n: nat,
    k: nat, t: nat, c: nat, end: spec_fn(Plain) -> bool, p: Plain) -> (q: Plain)
    requires inv(0, p), forall |i: nat, r: Plain| i < n && #[trigger] inv(i, r) ==>
            segment(fs, bytes, r, steps(i), ticks(i), more(i), |s: Plain| inv(i + 1, s)),
        forall |r: Plain| #[trigger] inv(n, r) ==> segment(fs, bytes, r, k, t, c, end),
    ensures walks(fs, bytes, p, sum(steps, n) + k, q), end(q), q.paid == p.paid + sum(ticks, n) + t,
        q.used == p.used + sum(more, n) + c,
{
    let r = rounds(fs, bytes, inv, steps, ticks, more, n, p);
    let q = choose |q: Plain| #[trigger] walks(fs, bytes, r, k, q) && end(q)
        && q.paid == r.paid + t && q.used == r.used + c;
    walks_on(fs, bytes, p, sum(steps, n), r, k, q);
    q
}

/// loop i j eq if break end, with two locals.
pub(super) proof fn head_local(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, out: usize)
    -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), j < p.l.len(), at(fs, p, 0) == Kind::Loop,
        at(fs, p, 1) == Kind::Local(Local::Get(i)), at(fs, p, 2) == Kind::Local(Local::Get(j)),
        at(fs, p, 3) == Kind::Op(10), at(fs, p, 4) == Kind::If((p.pc + 7) as usize), at(fs, p, 5) == Kind::Break(out),
    ensures p.l[i as int] == p.l[j as int] ==> goes(fs, bytes, p, 6, q) && q == (Plain { pc: out, ..moved(p, 0, p.x, p.l, 8) }),
        p.l[i as int] != p.l[j as int] ==> goes(fs, bytes, p, 5, q) && q == moved(p, 7, p.x, p.l, 8),
{
    reveal_with_fuel(goes, 7);
    if p.l[i as int] == p.l[j as int] { Plain { pc: out, ..moved(p, 0, p.x, p.l, 8) } } else { moved(p, 7, p.x, p.l, 8) }
}

/// loop i c eq if break end, with a constant.
pub(super) proof fn head_literal(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, out: usize)
    -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), at(fs, p, 0) == Kind::Loop,
        at(fs, p, 1) == Kind::Local(Local::Get(i)), at(fs, p, 2) == Kind::Local(Local::Push(c)),
        at(fs, p, 3) == Kind::Op(10), at(fs, p, 4) == Kind::If((p.pc + 7) as usize), at(fs, p, 5) == Kind::Break(out),
    ensures p.l[i as int] == c ==> goes(fs, bytes, p, 6, q) && q == (Plain { pc: out, ..moved(p, 0, p.x, p.l, 8) }),
        p.l[i as int] != c ==> goes(fs, bytes, p, 5, q) && q == moved(p, 7, p.x, p.l, 8),
{
    reveal_with_fuel(goes, 7);
    if p.l[i as int] == c { Plain { pc: out, ..moved(p, 0, p.x, p.l, 8) } } else { moved(p, 7, p.x, p.l, 8) }
}

/// The end of a round goes back to the head.
pub(super) proof fn repeat(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, head: usize) -> (q: Plain)
    requires at(fs, p, 0) == Kind::End(Some(head)),
    ensures goes(fs, bytes, p, 1, q), q == (Plain { pc: head, ..p }),
{
    reveal_with_fuel(goes, 2);
    Plain { pc: head, ..p }
}

// Fresh buffers and drop.

proof fn live_pushed(h: Seq<Seq<u64>>, c: Seq<u64>, n: nat)
    requires n <= h.len(),
    ensures live(h.push(c), n) == live(h, n),
    decreases n,
{
    if n > 0 { live_pushed(h, c, (n - 1) as nat); }
}

/// p with a new buffer at the end of the heap and its handle on the stack.
pub(super) open spec fn made(p: Plain, c: Seq<u64>, ticks: int) -> Plain {
    Plain { h: p.h.push(c), used: p.used + c.len(),
        ..moved(p, 1, Words::Put(p.h.len() as u64, Box::new(p.x)), p.l, ticks) }
}

pub(super) proof fn made_live(p: Plain, c: Seq<u64>, ticks: int)
    ensures made(p, c, ticks).live() == p.live() + c.len(),
        0 < p.h.len() <= u64::MAX ==> held(made(p, c, ticks).h, p.h.len() as u64)
            && made(p, c, ticks).h[p.h.len() as u64 as int] == c,
{
    live_pushed(p.h, c, p.h.len());
}

/// A text constant. Its range must lie in the source.
pub(super) proof fn place_text(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, start: usize, end: usize) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == (Kind::Text { start, end }), start <= end <= bytes.len(),
    ensures walks(fs, bytes, p, 1, q), q == made(p, cells(bytes.subrange(start as int, end as int)), 1),
        writes(fs, bytes, p, 1, q, (end - start) as nat),
{
    reveal_with_fuel(walks, 2);
    let c = cells(bytes.subrange(start as int, end as int));
    let q = made(p, c, 1);
    made_live(p, c, 1);
    written(fs, bytes, p, 1, q, c.len());
    q
}

/// buffer
pub(super) proof fn make_buffer(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(12),
    ensures walks(fs, bytes, p, 1, q), q == made(p, seq![], 2), writes(fs, bytes, p, 1, q, 0),
{
    reveal_with_fuel(walks, 2);
    let q = made(p, seq![], 2);
    made_live(p, seq![], 2);
    written(fs, bytes, p, 1, q, 0);
    q
}

/// drop
pub(super) proof fn drop_word(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, w: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(22), p.x == Words::Put(w, Box::new(e)),
    ensures walks(fs, bytes, p, 1, q), q == moved(p, 1, e, p.l, 2), writes(fs, bytes, p, 1, q, 0),
{
    reveal_with_fuel(walks, 2);
    let q = moved(p, 1, e, p.l, 2);
    written(fs, bytes, p, 1, q, 0);
    q
}

// Length and cut. A cut makes the contents smaller, but the running total
// keeps the charge. So the two numbers of a segment are stated apart.

/// The segment from p to q adds cells to the running total and changes the
/// live size by change. The live size never exceeds its start by more than
/// cells, so that much room is enough.
pub(super) open spec fn shifts(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, cells: nat,
    change: int) -> bool {
    &&& q.used == p.used + cells && q.live() == p.live() + change && p.safe(fs, bytes, n)
    &&& p.live() + cells <= quota() ==> p.fits(fs, bytes, n)
}

pub(super) proof fn shifted(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, cells: nat, change: int)
    requires walks(fs, bytes, p, n, q), q.used == p.used + cells, q.live() == p.live() + change,
    ensures shifts(fs, bytes, p, n, q, cells, change),
{
    walks_run(fs, bytes, p, n, q);
    if p.live() + cells <= quota() { segment_fits(fs, bytes, p, n); }
}

/// The conclusion of a function theorem like stores, for a call that may
/// also cut a buffer. The running total grows by cells, and the live size
/// changes by change.
pub(super) open spec fn reshapes(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int,
    h: Seq<Seq<u64>>, cells: nat, change: int) -> bool {
    let q = Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) };
    &&& p.run(fs, bytes, n) == Turn::Go(q) && p.leads(fs, bytes, Turn::Go(q))
    &&& shifts(fs, bytes, p, n, q, cells, change)
}

/// Without a loss in the contents this is stores.
pub(super) proof fn reshapes_stores(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat,
    ticks: int, h: Seq<Seq<u64>>, cells: nat)
    ensures reshapes(fs, bytes, p, x, v, n, ticks, h, cells, cells as int)
        <==> stores(fs, bytes, p, x, v, n, ticks, h, cells),
{}

pub(super) proof fn reshapes_back(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int,
    h: Seq<Seq<u64>>, cells: nat, change: int)
    requires live(h, h.len()) == p.live() + change, walks(fs, bytes, p, n,
        Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) }),
    ensures reshapes(fs, bytes, p, x, v, n, ticks, h, cells, change),
{
    let q = Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) };
    walks_run(fs, bytes, p, n, q);
    shifted(fs, bytes, p, n, q, cells, change);
}

/// A proved call is a segment of its caller.
pub(super) proof fn reshapes_walks(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int,
    h: Seq<Seq<u64>>, cells: nat, change: int)
    requires reshapes(fs, bytes, p, x, v, n, ticks, h, cells, change),
    ensures walks(fs, bytes, p, n, Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) }),
{
    walks_run(fs, bytes, p, n, Plain { h, used: p.used + cells, ..gave(p, v, x, p.paid + ticks) });
}

/// b len. The length is taken as a word.
pub(super) proof fn read_length(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(13), p.x == Words::Put(a, Box::new(e)), held(p.h, a),
    ensures walks(fs, bytes, p, 1, q), shifts(fs, bytes, p, 1, q, 0, 0),
        q == moved(p, 1, Words::Put(p.h[a as int].len() as u64, Box::new(e)), p.l, 3),
{
    reveal_with_fuel(walks, 2);
    let q = moved(p, 1, Words::Put(p.h[a as int].len() as u64, Box::new(e)), p.l, 3);
    shifted(fs, bytes, p, 1, q, 0, 0);
    q
}

/// b n cut. The first n words stay. The running total stays too.
pub(super) proof fn cut_buffer(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: u64, n: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::Op(18), p.x == Words::Put(n, Box::new(Words::Put(a, Box::new(e)))),
        held(p.h, a), n <= p.h[a as int].len(),
    ensures walks(fs, bytes, p, 1, q), shifts(fs, bytes, p, 1, q, 0, n - p.h[a as int].len()),
        q == moved(Plain { h: p.h.update(a as int, p.h[a as int].take(n as int)), ..p }, 1, e, p.l, 3),
{
    reveal_with_fuel(walks, 2);
    let q = moved(Plain { h: p.h.update(a as int, p.h[a as int].take(n as int)), ..p }, 1, e, p.l, 3);
    live_changed(p.h, a as int, p.h[a as int].take(n as int), p.h.len());
    shifted(fs, bytes, p, 1, q, 0, n - p.h[a as int].len());
    q
}

/// loop i len c eq if break end: the length of a buffer ends the loop. An
/// invariant of counted that fixes this length gives the number of rounds.
pub(super) proof fn head_length(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, out: usize)
    -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), at(fs, p, 0) == Kind::Loop, at(fs, p, 1) == Kind::Local(Local::Get(i)),
        at(fs, p, 2) == Kind::Op(13), at(fs, p, 3) == Kind::Local(Local::Push(c)), at(fs, p, 4) == Kind::Op(10),
        at(fs, p, 5) == Kind::If((p.pc + 8) as usize), at(fs, p, 6) == Kind::Break(out),
        held(p.h, p.l[i as int]), p.h[p.l[i as int] as int].len() <= u64::MAX,
    ensures p.h[p.l[i as int] as int].len() == c ==> walks(fs, bytes, p, 7, q)
            && q == (Plain { pc: out, ..moved(p, 0, p.x, p.l, 11) }),
        p.h[p.l[i as int] as int].len() != c ==> walks(fs, bytes, p, 6, q) && q == moved(p, 8, p.x, p.l, 11),
{
    let v = p.h[p.l[i as int] as int].len() as u64;
    let a = moved(p, 2, Words::Put(p.l[i as int], Box::new(p.x)), p.l, 2);
    assert(goes(fs, bytes, p, 2, a)) by { reveal_with_fuel(goes, 3); }
    let b = read_length(fs, bytes, a, p.l[i as int], p.x);
    goes_walks(fs, bytes, p, 2, a);
    walks_on(fs, bytes, p, 2, a, 1, b);
    let q = if v == c { Plain { pc: out, ..moved(p, 0, p.x, p.l, 11) } } else { moved(p, 8, p.x, p.l, 11) };
    if v == c {
        assert(goes(fs, bytes, b, 4, q)) by { reveal_with_fuel(goes, 5); }
        walks_goes(fs, bytes, p, 3, b, 4, q);
    } else {
        assert(goes(fs, bytes, b, 3, q)) by { reveal_with_fuel(goes, 4); }
        walks_goes(fs, bytes, p, 3, b, 3, q);
    }
    q
}
}
