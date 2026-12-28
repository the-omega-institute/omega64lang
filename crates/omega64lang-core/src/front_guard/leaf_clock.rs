//! The first three clock functions return for every argument that meets
//! the stated condition. The audit already compares each instruction of
//! them in check_last_code. No theorem here asks for a finished run, and
//! none asks for a loop to end: the bounds on the rounds are proved.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{calls, gave, leaves};
use super::leaf_clock_code::*;
use super::leaf_scalars::{at, binary_by, binary_of, branch, combine, enter, goes, goes_on, inner, left, load,
    moved, one, result, right, store};
use super::leaf_walks::{goes_walks, literal, repeat, stores, walks_back, walks_run};
use super::single_missing::last_hit;

verus! {
// Division and remainder.

/// a b div, or a b rem, with a divisor that is not zero. One step, four
/// ticks, and the quotient or the remainder on the stack.
pub(super) proof fn divide(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: usize, a: u64, b: u64, e: Words)
    -> (q: Plain)
    requires p.pc < 1000, k == 3 || k == 4, at(fs, p, 0) == Kind::Op(k), b != 0,
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(e)))),
    ensures goes(fs, bytes, p, 1, q),
        q == moved(p, 1, Words::Put(if k == 3 { a / b } else { a % b }, Box::new(e)), p.l, 4),
{
    reveal_with_fuel(goes, 2);
    moved(p, 1, Words::Put(if k == 3 { a / b } else { a % b }, Box::new(e)), p.l, 4)
}

/// With a zero divisor the machine has no next state. The premise of
/// divide cannot be dropped.
pub(super) proof fn divide_zero(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: usize, a: u64, e: Words)
    requires k == 3 || k == 4, at(fs, p, 0) == Kind::Op(k),
        p.x == Words::Put(0, Box::new(Words::Put(a, Box::new(e)))),
    ensures p.turn(fs, bytes) == Turn::Stuck, forall |n: nat| n > 0 ==> #[trigger] p.run(fs, bytes, n) == Turn::Stuck,
        forall |n: nat, q: Plain| n > 0 ==> !#[trigger] goes(fs, bytes, p, n, q),
{
    reveal_with_fuel(goes, 2);
}

// Shared blocks.

/// The one word on the stack is the result of an early return.
pub(super) proof fn returned(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64) -> (q: Plain)
    requires p.pc < 1000, p.x == one(v), p.rest is Above, at(fs, p, 0) == Kind::Return,
    ensures goes(fs, bytes, p, 1, q), q == leaves(p, v, p.paid),
{
    reveal_with_fuel(goes, 2);
    leaves(p, v, p.paid)
}

/// if c return end
pub(super) proof fn found(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, w: u64, c: u64) -> (q: Plain)
    requires p.pc < 1000, p.x == one(w), p.rest is Above, at(fs, p, 0) == Kind::If((p.pc + 4) as usize),
        at(fs, p, 1) == Kind::Local(Local::Push(c)), at(fs, p, 2) == Kind::Return,
    ensures w != 0 ==> goes(fs, bytes, p, 3, q) && q == leaves(p, c, p.paid + 2),
        w == 0 ==> goes(fs, bytes, p, 1, q) && q == moved(p, 4, Words::Empty, p.l, 1),
{
    reveal_with_fuel(goes, 4);
    if w != 0 { leaves(p, c, p.paid + 2) } else { moved(p, 4, Words::Empty, p.l, 1) }
}

/// v c op >s
pub(super) proof fn kept_by(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, k: usize, s: usize)
    -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), s < p.l.len(), k <= 11, k != 3, k != 4,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Push(c)),
        at(fs, p, 2) == Kind::Op(k), at(fs, p, 3) == Kind::Local(Local::Set(s)),
    ensures goes(fs, bytes, p, 4, q),
        q == moved(p, 4, p.x, p.l.update(s as int, numeric(k, p.l[i as int], c).unwrap()), 7),
{
    reveal_with_fuel(goes, 5);
    moved(p, 4, p.x, p.l.update(s as int, numeric(k, p.l[i as int], c).unwrap()), 7)
}

/// v w op >s
pub(super) proof fn kept(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, k: usize, s: usize)
    -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), j < p.l.len(), s < p.l.len(), k <= 11, k != 3, k != 4,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Op(k), at(fs, p, 3) == Kind::Local(Local::Set(s)),
    ensures goes(fs, bytes, p, 4, q),
        q == moved(p, 4, p.x, p.l.update(s as int, numeric(k, p.l[i as int], p.l[j as int]).unwrap()), 7),
{
    reveal_with_fuel(goes, 5);
    moved(p, 4, p.x, p.l.update(s as int, numeric(k, p.l[i as int], p.l[j as int]).unwrap()), 7)
}

/// v c op d op2 >s
pub(super) proof fn packed(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, k: usize, d: u64,
    m: usize, s: usize)
    -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), s < p.l.len(), k <= 11, k != 3, k != 4, m <= 11, m != 3, m != 4,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Push(c)),
        at(fs, p, 2) == Kind::Op(k), at(fs, p, 3) == Kind::Local(Local::Push(d)), at(fs, p, 4) == Kind::Op(m),
        at(fs, p, 5) == Kind::Local(Local::Set(s)),
    ensures goes(fs, bytes, p, 6, q), q == moved(p, 6, p.x, p.l.update(s as int,
        numeric(m, numeric(k, p.l[i as int], c).unwrap(), d).unwrap()), 12),
{
    let a = binary_by(fs, bytes, p, i, c, k);
    let v = numeric(m, a.x->Put_0, d).unwrap();
    let q = moved(p, 6, p.x, p.l.update(s as int, v), 12);
    assert(goes(fs, bytes, a, 3, q)) by { reveal_with_fuel(goes, 4); }
    goes_on(fs, bytes, p, 3, a, 3, q);
    q
}

/// v w c op meet >s, with a shift
proof fn shifted(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, c: u64, k: usize, s: usize)
    -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), j < p.l.len(), s < p.l.len(), k == 5 || k == 6,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Local(Local::Push(c)), at(fs, p, 3) == Kind::Op(k), at(fs, p, 4) == Kind::Op(7),
        at(fs, p, 5) == Kind::Local(Local::Set(s)),
    ensures goes(fs, bytes, p, 6, q), q == moved(p, 6, p.x, p.l.update(s as int,
        p.l[i as int] & (if k == 5 { left(p.l[j as int], c) } else { right(p.l[j as int], c) })), 12),
{
    let v = if k == 5 { left(p.l[j as int], c) } else { right(p.l[j as int], c) };
    let a = moved(p, 4, Words::Put(v, Box::new(Words::Put(p.l[i as int], Box::new(p.x)))), p.l, 7);
    assert(goes(fs, bytes, p, 4, a)) by { reveal_with_fuel(goes, 5); }
    let q = moved(p, 6, p.x, p.l.update(s as int, p.l[i as int] & v), 12);
    assert(goes(fs, bytes, a, 2, q)) by { reveal_with_fuel(goes, 3); }
    goes_on(fs, bytes, p, 4, a, 2, q);
    q
}

/// v op, with the top word as the first operand
pub(super) proof fn with_local(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: u64, e: Words, i: usize, k: usize)
    -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), k <= 11, k != 3, k != 4, p.x == Words::Put(a, Box::new(e)),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Op(k),
    ensures goes(fs, bytes, p, 2, q),
        q == moved(p, 2, Words::Put(numeric(k, a, p.l[i as int]).unwrap(), Box::new(e)), p.l, 5),
{
    reveal_with_fuel(goes, 3);
    moved(p, 2, Words::Put(numeric(k, a, p.l[i as int]).unwrap(), Box::new(e)), p.l, 5)
}

/// loop v if else break end, for a word that is or is not zero
pub(super) proof fn head_word(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, out: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), at(fs, p, 0) == Kind::Loop, at(fs, p, 1) == Kind::Local(Local::Get(i)),
        at(fs, p, 2) == Kind::If((p.pc + 4) as usize), at(fs, p, 3) == Kind::Else((p.pc + 6) as usize),
        at(fs, p, 4) == Kind::Break(out),
    ensures goes(fs, bytes, p, 4, q), q.paid == p.paid + 3,
        q == (Plain { pc: if p.l[i as int] == 0 { out } else { (p.pc + 6) as usize }, paid: p.paid + 3, ..p }),
{
    reveal_with_fuel(goes, 5);
    Plain { pc: if p.l[i as int] == 0 { out } else { (p.pc + 6) as usize }, paid: p.paid + 3, ..p }
}

/// What a scan does: its steps, its ticks and its value.
pub(super) struct Scan { pub steps: nat, pub ticks: int, pub value: u64 }

impl Scan {
    pub(super) open spec fn after(self, steps: nat, ticks: int) -> Scan {
        Scan { steps: self.steps + steps, ticks: self.ticks + ticks, ..self }
    }
}

/// From p the function of the frame returns as s says.
pub(super) open spec fn scans(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Scan) -> bool {
    goes(fs, bytes, p, s.steps, leaves(p, s.value, p.paid + s.ticks))
}

/// The return of a frame depends on nothing else in it.
pub(super) proof fn scans_after(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, t: int, q: Plain, s: Scan)
    requires p.rest is Above, goes(fs, bytes, p, n, q), scans(fs, bytes, q, s), q.paid == p.paid + t,
        q.rest == p.rest, q.depth == p.depth, q.h == p.h, q.used == p.used,
    ensures scans(fs, bytes, p, s.after(n, t)),
{
    let z = s.after(n, t);
    assert(leaves(q, s.value, q.paid + s.ticks) == leaves(p, z.value, p.paid + z.ticks));
    goes_on(fs, bytes, p, n, q, s.steps, leaves(p, z.value, p.paid + z.ticks));
}

/// The whole call, seen from the caller.
proof fn scans_call(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, id: usize, a: Seq<u64>, l: Seq<u64>, s: Scan)
    requires calls(fs, p, id), top(p.x, fs[id as int].args as nat) == Some((a, x)),
        a.len() == fs[id as int].args <= l.len() == fs[id as int].slots,
        forall |i: int| 0 <= i < l.len() ==> #[trigger] l[i] == if i < a.len() { a[i] } else { 0 },
        scans(fs, bytes, inner(p, id, x, 0, Words::Empty, l, a.len() as int), s),
    ensures goes(fs, bytes, p, 1 + s.steps, gave(p, s.value, x, p.paid + a.len() + s.ticks)),
{
    let q = enter(fs, bytes, p, x, id, a, l);
    assert(leaves(q, s.value, q.paid + s.ticks) == gave(p, s.value, x, p.paid + a.len() + s.ticks));
    goes_on(fs, bytes, p, 1, q, s.steps, gave(p, s.value, x, p.paid + a.len() + s.ticks));
}

// 85 clock_111_small

/// Four lanes of the packed word. Before the last k rounds the bits
/// outside lanes(k) are zero. The widest lane loses four of its fifteen
/// bits in each round, so four rounds empty all of them.
spec fn lanes(k: nat) -> u64 {
    if k == 0 { 0 } else if k == 1 { 0x0000_0001_0003_0007 } else if k == 2 { 0x000F_001F_003F_007F }
    else if k == 3 { 0x00FF_01FF_03FF_07FF } else { 0x0FFF_1FFF_3FFF_7FFF }
}

spec fn bias(d: u64) -> u64 { 9223512776490647552u64.wrapping_sub(d) }

spec fn small_next(x: u64) -> u64 { (x >> 4) & 576188069258921983 }

/// The loop from its head, with at most k rounds.
spec fn small_scan(x: u64, d: u64, k: nat) -> Scan
    decreases k,
{
    if k == 0 || x == 0 { Scan { steps: 6, ticks: 4, value: 0 } }
    else if x.wrapping_add(bias(d)) & x & d != 0 { Scan { steps: 14, ticks: 21, value: 32768 } }
    else { small_scan(small_next(x), d, (k - 1) as nat).after(19, 32) }
}

/// The body of clock_111_small.
pub(super) closed spec fn small_body(p: u64, b: u64) -> Scan {
    if p < 128 {
        let x = p.wrapping_mul(567382630219905) & 284803830071167;
        let d = (b & 127).wrapping_mul(72340172838076673);
        Scan { steps: 28, ticks: 54,
            value: if (x | 9259542123273814144).wrapping_sub(d) & x & d != 0 { 32768 } else { 0 } }
    } else {
        small_scan(p.wrapping_mul(35185445863425) & 1152675210780966911,
            (b & 32767).wrapping_mul(281479271743489), 4).after(20, 38)
    }
}

/// 0, and the end of the body
pub(super) proof fn nothing(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires p.pc < 900, p.x == Words::Empty, p.rest is Above, at(fs, p, 0) == Kind::Local(Local::Push(0)),
        at(fs, p, 1) == Kind::Finish || at(fs, p, 1) == Kind::Return,
    ensures scans(fs, bytes, p, Scan { steps: 2, ticks: 1, value: 0 }),
{
    let a = literal(fs, bytes, p, 0);
    let q = if at(fs, p, 1) == Kind::Finish { result(fs, bytes, a, 0) } else { returned(fs, bytes, a, 0) };
    goes_on(fs, bytes, p, 1, a, 1, q);
}

/// The test at the end of a round. A hit ends the function.
pub(super) proof fn hit(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, n: nat, t: int, p: Plain, w: u64, c: u64)
    requires r.rest is Above, goes(fs, bytes, r, n, p), p.paid == r.paid + t, p.rest == r.rest, p.depth == r.depth,
        p.h == r.h, p.used == r.used, p.pc < 1000, p.x == one(w), w != 0,
        at(fs, p, 0) == Kind::If((p.pc + 4) as usize),
        at(fs, p, 1) == Kind::Local(Local::Push(c)), at(fs, p, 2) == Kind::Return,
    ensures scans(fs, bytes, r, Scan { steps: n + 3, ticks: t + 2, value: c }),
{
    let q = found(fs, bytes, p, w, c);
    let s = Scan { steps: 3, ticks: 2, value: c };
    assert(scans(fs, bytes, p, s));
    scans_after(fs, bytes, r, n, t, p, s);
}

proof fn small_loop(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, k: nat)
    requires small_code(fs, r.id), r.pc == 48, r.x == Words::Empty, r.l.len() == 5, r.rest is Above,
        k <= 4, r.l[2] & lanes(k) == r.l[2], r.l[4] == bias(r.l[3]),
    ensures scans(fs, bytes, r, small_scan(r.l[2], r.l[3], k)),
    decreases k,
{
    let e = Words::Empty;
    let (x, d) = (r.l[2], r.l[3]);
    let a = head_word(fs, bytes, r, 2, 72);
    if x == 0 {
        nothing(fs, bytes, a);
        scans_after(fs, bytes, r, 4, 3, a, Scan { steps: 2, ticks: 1, value: 0 });
        return;
    }
    assert(k > 0) by { assert(x & 0 == 0) by (bit_vector); }
    let y = x.wrapping_add(bias(d));
    let a1 = binary_of(fs, bytes, a, 2, 4, 0);
    let a2 = with_local(fs, bytes, a1, y, e, 2, 7);
    let a3 = with_local(fs, bytes, a2, y & x, e, 3, 7);
    goes_on(fs, bytes, r, 4, a, 3, a1);
    goes_on(fs, bytes, r, 7, a1, 2, a2);
    goes_on(fs, bytes, r, 9, a2, 2, a3);
    let w = y & x & d;
    if w != 0 {
        hit(fs, bytes, r, 11, 19, a3, w, 32768);
        return;
    }
    let f = found(fs, bytes, a3, w, 32768);
    let v = small_next(x);
    let g = packed(fs, bytes, f, 2, 4, 6, 576188069258921983, 7, 2);
    let h = repeat(fs, bytes, g, 48);
    goes_on(fs, bytes, r, 11, a3, 1, f);
    goes_on(fs, bytes, r, 12, f, 6, g);
    goes_on(fs, bytes, r, 18, g, 1, h);
    let j = (k - 1) as nat;
    small_lanes(x, k);
    small_loop(fs, bytes, h, j);
    scans_after(fs, bytes, r, 19, 32, h, small_scan(v, d, j));
}

proof fn small_lanes(x: u64, k: nat)
    requires 0 < k <= 4, x & lanes(k) == x,
    ensures small_next(x) & lanes((k - 1) as nat) == small_next(x),
{
    let (y, u, v) = (small_next(x), lanes(k), lanes((k - 1) as nat));
    assert(y & v == y) by (bit_vector)
        requires y == (x >> 4) & 576188069258921983, x & u == x,
            u == 0x0FFF_1FFF_3FFF_7FFF && v == 0x00FF_01FF_03FF_07FF
            || u == 0x00FF_01FF_03FF_07FF && v == 0x000F_001F_003F_007F
            || u == 0x000F_001F_003F_007F && v == 0x0000_0001_0003_0007
            || u == 0x0000_0001_0003_0007 && v == 0;
}

/// Arguments below 128 use one byte for each shift.
proof fn small_bytes(fs: Seq<Function>, bytes: Seq<u8>, r: Plain)
    requires small_code(fs, r.id), r.pc == 4, r.x == Words::Empty, r.l.len() == 5, r.rest is Above, r.l[0] < 128,
    ensures scans(fs, bytes, r, Scan { steps: 24, ticks: 47, value: small_body(r.l[0], r.l[1]).value }),
{
    let e = Words::Empty;
    let (p, b) = (r.l[0], r.l[1]);
    let x = p.wrapping_mul(567382630219905) & 284803830071167;
    let d = (b & 127).wrapping_mul(72340172838076673);
    let y = (x | 9259542123273814144).wrapping_sub(d);
    let w = y & x & d;
    let a1 = packed(fs, bytes, r, 0, 567382630219905, 2, 284803830071167, 7, 2);
    let a2 = packed(fs, bytes, a1, 1, 127, 7, 72340172838076673, 2, 3);
    let a3 = binary_by(fs, bytes, a2, 2, 9259542123273814144, 8);
    let a4 = with_local(fs, bytes, a3, x | 9259542123273814144, e, 3, 1);
    let a5 = with_local(fs, bytes, a4, y, e, 2, 7);
    let a6 = with_local(fs, bytes, a5, y & x, e, 3, 7);
    goes_on(fs, bytes, r, 6, a1, 6, a2);
    goes_on(fs, bytes, r, 12, a2, 3, a3);
    goes_on(fs, bytes, r, 15, a3, 2, a4);
    goes_on(fs, bytes, r, 17, a4, 2, a5);
    goes_on(fs, bytes, r, 19, a5, 2, a6);
    if w != 0 {
        hit(fs, bytes, r, 21, 45, a6, w, 32768);
    } else {
        let f = found(fs, bytes, a6, w, 32768);
        goes_on(fs, bytes, r, 21, a6, 1, f);
        nothing(fs, bytes, f);
        scans_after(fs, bytes, r, 22, 46, f, Scan { steps: 2, ticks: 1, value: 0 });
    }
}

proof fn small_walk(fs: Seq<Function>, bytes: Seq<u8>, r: Plain)
    requires small_code(fs, r.id), r.pc == 0, r.x == Words::Empty, r.l.len() == 5, r.rest is Above,
    ensures scans(fs, bytes, r, small_body(r.l[0], r.l[1])),
{
    let e = Words::Empty;
    let (p, b) = (r.l[0], r.l[1]);
    let a = binary_by(fs, bytes, r, 0, 128, 11);
    let c = branch(fs, bytes, a, 32, if p < 128 { 1 } else { 0 }, e);
    goes_on(fs, bytes, r, 3, a, 1, c);
    if p < 128 {
        small_bytes(fs, bytes, c);
        scans_after(fs, bytes, r, 4, 7, c, Scan { steps: 24, ticks: 47, value: small_body(p, b).value });
    } else {
        let x = p.wrapping_mul(35185445863425) & 1152675210780966911;
        let d = (b & 32767).wrapping_mul(281479271743489);
        let f = packed(fs, bytes, c, 0, 35185445863425, 2, 1152675210780966911, 7, 2);
        let g = packed(fs, bytes, f, 1, 32767, 7, 281479271743489, 2, 3);
        let g1 = literal(fs, bytes, g, 9223512776490647552);
        let g2 = with_local(fs, bytes, g1, 9223512776490647552, e, 3, 1);
        let h = store(fs, bytes, g2, 4, bias(d), e);
        goes_on(fs, bytes, r, 4, c, 6, f);
        goes_on(fs, bytes, r, 10, f, 6, g);
        goes_on(fs, bytes, r, 16, g, 1, g1);
        goes_on(fs, bytes, r, 17, g1, 2, g2);
        goes_on(fs, bytes, r, 19, g2, 1, h);
        assert(x & lanes(4) == x) by {
            let y = p.wrapping_mul(35185445863425);
            assert((y & 1152675210780966911) & 0x0FFF_1FFF_3FFF_7FFF == y & 1152675210780966911) by (bit_vector);
        }
        small_loop(fs, bytes, h, 4);
        scans_after(fs, bytes, r, 20, 38, h, small_scan(x, d, 4));
    }
}

// 86 clock_111

/// A shared one of a trial and a divisor needs a borrow. These are the
/// trial ones with d zeros directly below them.
spec fn edges(p: u64, d: nat) -> u64
    decreases d,
{
    if d == 0 { p } else { edges(p, (d - 1) as nat) & left(p ^ u64::MAX, d as u64) }
}

spec fn near(b: u64, d: u64) -> u64 { b & left(b, d) }

spec fn near_word(e: u64, n: u64) -> u64 { e & (n | 0u64.wrapping_sub(n)) }

/// Trial ones with seven zeros directly below them.
spec fn ends(p: u64) -> u64 { (edges(p, 6) & left(p ^ u64::MAX, 7)) & 18446744073709551488 }

/// The low end of each run of seven or more trial zeros.
spec fn starts(p: u64) -> u64 {
    let z = p ^ u64::MAX;
    let a = z & (z >> 1);
    let c = a & (a >> 2);
    (c & (c >> 3)) & ((p << 1) | 1)
}

spec fn lowest(v: u64) -> u64 { v & 0u64.wrapping_sub(v) }

/// One round of the pairing loop. e is not zero.
spec fn pair_word(b: u64, e: u64, t: u64) -> u64 {
    let m = e ^ e.wrapping_sub(1);
    let c = b & m;
    if c.wrapping_mul(m / lowest(t)) & c < c { 1 } else { 0 }
}

/// The pairing loop from its head, with at most k rounds.
spec fn pair_scan(b: u64, e: u64, t: u64, k: nat) -> Scan
    decreases k,
{
    if k == 0 || e == 0 { Scan { steps: 6, ticks: 4, value: 0 } }
    else if pair_word(b, e, t) != 0 { Scan { steps: 38, ticks: 66, value: 32768 } }
    else { pair_scan(b, e & e.wrapping_sub(1), t ^ lowest(t), (k - 1) as nat).after(41, 72) }
}

/// The six tests from distance d on, and then the pairing.
spec fn near_scan(p: u64, b: u64, d: nat) -> Scan
    decreases 7 - d,
{
    if d >= 7 {
        if ends(p) == 0 { Scan { steps: 12, ticks: 20, value: 0 } }
        else { pair_scan(b, ends(p), starts(p), 8).after(37, 72) }
    } else if near_word(edges(p, d), near(b, d as u64)) != 0 { Scan { steps: 22, ticks: 42, value: 32768 } }
    else { near_scan(p, b, d + 1).after(20, 41) }
}

/// The body of clock_111.
pub(super) closed spec fn prefix_body(p: u64, b: u64) -> Scan {
    if p < 32768 { small_body(p, b).after(8, 11) } else { near_scan(p, b, 1).after(10, 16) }
}

/// w marks the cut: every end and start below it is done. The bit below
/// the cut is a trial one, or the cut is at bit zero. After i rounds the
/// cut is at bit 8i or higher, and w == 0 stands for bit 64.
spec fn cut(p: u64, e: u64, t: u64, w: u64, i: nat) -> bool {
    &&& w & w.wrapping_sub(1) == 0 && (w == 0 || w == 1 || p & (w >> 1) != 0)
    &&& e == ends(p) & 0u64.wrapping_sub(w) && t == starts(p) & 0u64.wrapping_sub(w)
    &&& w == 0 || i < 8 && w >= 1u64 << ((8 * i) as u64)
}

/// The lowest end above the cut belongs to the lowest start above it.
/// The run of zeros below that end has at least seven columns. It begins
/// above the cut, because the bit below the cut is a one. A lower start
/// would belong to a lower end. So a start remains while an end remains,
/// and the divisor of the round is not zero.
proof fn paired(p: u64, e: u64, t: u64, w: u64, i: nat) -> (v: u64)
    requires cut(p, e, t, w, i), e != 0, i <= 8,
    ensures lowest(t) != 0, i < 8, cut(p, e & e.wrapping_sub(1), t ^ lowest(t), v, i + 1),
{
    let x = e & 0u64.wrapping_sub(e);
    let r = p & x.wrapping_sub(1);
    let y = if r == 0 { assert(1u64 & 1u64.wrapping_sub(1) == 0) by (bit_vector); 1u64 } else {
        let j = eleven_high(r);
        let h = 1u64 << j;
        assert(h << 1 != 0 && (h << 1) & (h << 1).wrapping_sub(1) == 0 && r < h << 1 && r & ((h << 1) >> 1) != 0)
            by (bit_vector) requires r >> j == 1, j < 64, h == 1u64 << j, r == p & x.wrapping_sub(1),
                x == e & 0u64.wrapping_sub(e), e != 0;
        h << 1
    };
    let v = x << 1;
    let z = p ^ u64::MAX;
    let ee = ends(p);
    let tt = starts(p);
    assert(ee == p & (z << 1) & (z << 2) & (z << 3) & (z << 4) & (z << 5) & (z << 6) & (z << 7)
        & 18446744073709551488) by { ends_bits(p); }
    assert(w != 0) by { assert(ee & 0u64.wrapping_sub(0) == 0) by (bit_vector); }
    assert(w <= y && y <= x >> 7 && x & x.wrapping_sub(1) == 0 && p & x != 0) by (bit_vector)
        requires e != 0, e == ee & 0u64.wrapping_sub(w), x == e & 0u64.wrapping_sub(e), z == p ^ u64::MAX,
            ee == p & (z << 1) & (z << 2) & (z << 3) & (z << 4) & (z << 5) & (z << 6) & (z << 7) & 18446744073709551488,
            r == p & x.wrapping_sub(1), y & y.wrapping_sub(1) == 0, y != 0, r < y,
            r == 0 && y == 1 || r & (y >> 1) != 0,
            w & w.wrapping_sub(1) == 0, w == 1 || p & (w >> 1) != 0, w != 0;
    let a = z & (z >> 1);
    let c = a & (a >> 2);
    assert(tt & y != 0 && tt & x.wrapping_sub(y << 1) == 0 && tt & x == 0) by (bit_vector)
        requires z == p ^ u64::MAX, a == z & (z >> 1), c == a & (a >> 2), tt == (c & (c >> 3)) & ((p << 1) | 1),
            r == p & x.wrapping_sub(1), y & y.wrapping_sub(1) == 0, y != 0, r < y,
            r == 0 && y == 1 || r & (y >> 1) != 0,
            y <= x >> 7, x & x.wrapping_sub(1) == 0, p & x != 0;
    // Each start between the cut and y would need an end below x.
    lower_start(p, e, w, x, y);
    let s = t & 0u64.wrapping_sub(t);
    assert(s == y && t ^ s == tt & 0u64.wrapping_sub(v) && e & e.wrapping_sub(1) == ee & 0u64.wrapping_sub(v))
        by (bit_vector)
        requires t == tt & 0u64.wrapping_sub(w), e == ee & 0u64.wrapping_sub(w), x == e & 0u64.wrapping_sub(e),
            v == x << 1,
            tt & y != 0, tt & x.wrapping_sub(y << 1) == 0, tt & x == 0, tt & y.wrapping_sub(w) == 0,
            w <= y, y <= x >> 7,
            x & x.wrapping_sub(1) == 0, y & y.wrapping_sub(1) == 0, w & w.wrapping_sub(1) == 0, w != 0,
            s == t & 0u64.wrapping_sub(t);
    assert(v & v.wrapping_sub(1) == 0 && (v == 0 || v >> 1 == x) && (v == 0 || v >> 8 >= w)) by (bit_vector)
        requires v == x << 1, w <= x >> 7, x & x.wrapping_sub(1) == 0;
    if v != 0 {
        let f = (8 * i) as u64;
        assert(f < 56 && v >= 1u64 << ((f + 8) as u64)) by (bit_vector)
            requires v >> 8 >= w, w >= 1u64 << f, f <= 56;
    }
    v
}

proof fn lower_start(p: u64, e: u64, w: u64, x: u64, y: u64)
    requires e == ends(p) & 0u64.wrapping_sub(w), x == lowest(e), e != 0, w != 0, w & w.wrapping_sub(1) == 0,
        w <= y, y <= x >> 7, y & y.wrapping_sub(1) == 0, y == 1 || p & x.wrapping_sub(1) & (y >> 1) != 0,
    ensures starts(p) & y.wrapping_sub(w) == 0,
{
    let g = starts(p) & y.wrapping_sub(w);
    if g != 0 {
        let s = lowest(g);
        let o = lowest(p & 0u64.wrapping_sub(s));
        let z = p ^ u64::MAX;
        let a = z & (z >> 1);
        let c = a & (a >> 2);
        let ee = ends(p);
        assert(ee == p & (z << 1) & (z << 2) & (z << 3) & (z << 4) & (z << 5) & (z << 6) & (z << 7)
            & 18446744073709551488) by { ends_bits(p); }
        assert(s & s.wrapping_sub(1) == 0 && w <= s && s < y && s & (c & (c >> 3)) == s) by (bit_vector)
            requires g == ((c & (c >> 3)) & ((p << 1) | 1)) & y.wrapping_sub(w), g != 0, s == g & 0u64.wrapping_sub(g),
                w != 0, w & w.wrapping_sub(1) == 0, y & y.wrapping_sub(1) == 0, w <= y;
        assert(o != 0 && o & o.wrapping_sub(1) == 0 && p & o != 0 && s <= o && o < x) by (bit_vector)
            requires o == (p & 0u64.wrapping_sub(s)) & 0u64.wrapping_sub(p & 0u64.wrapping_sub(s)),
                s < y, s & s.wrapping_sub(1) == 0, s != 0, y & y.wrapping_sub(1) == 0,
                y == 1 || p & x.wrapping_sub(1) & (y >> 1) != 0, y <= x >> 7, x == e & 0u64.wrapping_sub(e);
        assert(ee & o != 0) by (bit_vector)
            requires o == (p & 0u64.wrapping_sub(s)) & 0u64.wrapping_sub(p & 0u64.wrapping_sub(s)),
                o != 0, s != 0, s & s.wrapping_sub(1) == 0, o & o.wrapping_sub(1) == 0, s & (c & (c >> 3)) == s,
                z == p ^ u64::MAX, a == z & (z >> 1), c == a & (a >> 2),
                ee == p & (z << 1) & (z << 2) & (z << 3) & (z << 4) & (z << 5) & (z << 6) & (z << 7)
                    & 18446744073709551488;
        assert(false) by (bit_vector)
            requires ee & o != 0, o & o.wrapping_sub(1) == 0, w <= o, o < x, w & w.wrapping_sub(1) == 0, w != 0,
                e == ee & 0u64.wrapping_sub(w), x == e & 0u64.wrapping_sub(e);
    }
}

proof fn ends_bits(p: u64)
    ensures ({ let z = p ^ u64::MAX; ends(p) == p & (z << 1) & (z << 2) & (z << 3) & (z << 4) & (z << 5) & (z << 6)
        & (z << 7) & 18446744073709551488 }),
{
    reveal_with_fuel(edges, 7);
}


proof fn pair_loop(fs: Seq<Function>, bytes: Seq<u8>, small: usize, r: Plain, k: nat, p: u64, w: u64)
    requires prefix_code(fs, r.id, small), r.pc == 193, r.x == Words::Empty, r.l.len() == 10, r.rest is Above,
        k <= 8, cut(p, r.l[2], r.l[5], w, (8 - k) as nat),
    ensures scans(fs, bytes, r, pair_scan(r.l[1], r.l[2], r.l[5], k)),
    decreases k,
{
    let none = Words::Empty;
    prefix_listed(fs, r.id, small);
    let (b, e, t) = (r.l[1], r.l[2], r.l[5]);
    let a = head_word(fs, bytes, r, 2, 239);
    if e == 0 {
        nothing(fs, bytes, a);
        scans_after(fs, bytes, r, 4, 3, a, Scan { steps: 2, ticks: 1, value: 0 });
        return;
    }
    let v = paired(p, e, t, w, (8 - k) as nat);
    let m = e ^ e.wrapping_sub(1);
    let s = lowest(t);
    let c = b & m;
    let a1 = kept_by(fs, bytes, a, 2, 1, 1, 6);
    let a2 = kept(fs, bytes, a1, 2, 6, 9, 8);
    let a3 = kept(fs, bytes, a2, 2, 6, 7, 2);
    let b1 = load(fs, bytes, a3, 5);
    let b2 = literal(fs, bytes, b1, 0);
    let b3 = with_local(fs, bytes, b2, 0, b1.x, 5, 1);
    let b4 = combine(fs, bytes, b3, 7, t, 0u64.wrapping_sub(t), none);
    let b5 = store(fs, bytes, b4, 7, s, none);
    let b6 = kept(fs, bytes, b5, 1, 8, 7, 9);
    goes_on(fs, bytes, r, 4, a, 4, a1);
    goes_on(fs, bytes, r, 8, a1, 4, a2);
    goes_on(fs, bytes, r, 12, a2, 4, a3);
    goes_on(fs, bytes, r, 16, a3, 1, b1);
    goes_on(fs, bytes, r, 17, b1, 1, b2);
    goes_on(fs, bytes, r, 18, b2, 2, b3);
    goes_on(fs, bytes, r, 20, b3, 1, b4);
    goes_on(fs, bytes, r, 21, b4, 1, b5);
    goes_on(fs, bytes, r, 22, b5, 4, b6);
    let o = c.wrapping_mul(m / s);
    let c1 = load(fs, bytes, b6, 9);
    let c2 = load(fs, bytes, c1, 8);
    let c3 = load(fs, bytes, c2, 7);
    let c4 = divide(fs, bytes, c3, 3, m, s, one(c));
    let c5 = combine(fs, bytes, c4, 2, c, m / s, none);
    let c6 = with_local(fs, bytes, c5, o, none, 9, 7);
    let c7 = with_local(fs, bytes, c6, o & c, none, 9, 11);
    goes_on(fs, bytes, r, 26, b6, 1, c1);
    goes_on(fs, bytes, r, 27, c1, 1, c2);
    goes_on(fs, bytes, r, 28, c2, 1, c3);
    goes_on(fs, bytes, r, 29, c3, 1, c4);
    goes_on(fs, bytes, r, 30, c4, 1, c5);
    goes_on(fs, bytes, r, 31, c5, 2, c6);
    goes_on(fs, bytes, r, 33, c6, 2, c7);
    let h = pair_word(b, e, t);
    if h != 0 {
        hit(fs, bytes, r, 35, 64, c7, h, 32768);
        return;
    }
    let f = found(fs, bytes, c7, h, 32768);
    let g = kept(fs, bytes, f, 5, 7, 9, 5);
    let q = repeat(fs, bytes, g, 193);
    goes_on(fs, bytes, r, 35, c7, 1, f);
    goes_on(fs, bytes, r, 36, f, 4, g);
    goes_on(fs, bytes, r, 40, g, 1, q);
    let j = (k - 1) as nat;
    pair_loop(fs, bytes, small, q, j, p, v);
    scans_after(fs, bytes, r, 41, 72, q, pair_scan(b, e & e.wrapping_sub(1), t ^ s, j));
}

/// edges zeros d shl meet >edges  b b d shl meet >near  edges near 0 near minus or meet
proof fn near_test(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, d: u64) -> (q: Plain)
    requires near_code(fs, r, d), r.pc < 900, r.x == Words::Empty, r.l.len() == 10,
    ensures ({
        let e = r.l[2] & left(r.l[3], d);
        let n = near(r.l[1], d);
        goes(fs, bytes, r, 19, q) && q == moved(r, 19, one(near_word(e, n)), r.l.update(2, e).update(4, n), 40)
    }),
{
    let none = Words::Empty;
    let e = r.l[2] & left(r.l[3], d);
    let n = near(r.l[1], d);
    let a1 = shifted(fs, bytes, r, 2, 3, d, 5, 2);
    let a2 = shifted(fs, bytes, a1, 1, 1, d, 5, 4);
    let a3 = load(fs, bytes, a2, 2);
    let a4 = load(fs, bytes, a3, 4);
    let a5 = literal(fs, bytes, a4, 0);
    let a6 = with_local(fs, bytes, a5, 0, a4.x, 4, 1);
    let a7 = combine(fs, bytes, a6, 8, n, 0u64.wrapping_sub(n), one(e));
    let a8 = combine(fs, bytes, a7, 7, e, n | 0u64.wrapping_sub(n), none);
    goes_on(fs, bytes, r, 6, a1, 6, a2);
    goes_on(fs, bytes, r, 12, a2, 1, a3);
    goes_on(fs, bytes, r, 13, a3, 1, a4);
    goes_on(fs, bytes, r, 14, a4, 1, a5);
    goes_on(fs, bytes, r, 15, a5, 2, a6);
    goes_on(fs, bytes, r, 17, a6, 1, a7);
    goes_on(fs, bytes, r, 18, a7, 1, a8);
    a8
}

/// The seventh distance, and the starts when an end is left.
proof fn pair_entry(fs: Seq<Function>, bytes: Seq<u8>, small: usize, r: Plain, p: u64)
    requires prefix_code(fs, r.id, small), r.pc == 153, r.x == Words::Empty, r.l.len() == 10, r.rest is Above,
        r.l[0] == p, r.l[2] == edges(p, 6), r.l[3] == p ^ u64::MAX,
    ensures scans(fs, bytes, r, near_scan(p, r.l[1], 7)),
{
    let none = Words::Empty;
    prefix_listed(fs, r.id, small);
    let (b, z, e) = (r.l[1], r.l[3], r.l[2]);
    let u = left(z, 7);
    let a1 = load(fs, bytes, r, 2);
    let a2 = binary_by(fs, bytes, a1, 3, 7, 5);
    let a3 = combine(fs, bytes, a2, 7, e, u, none);
    let a4 = literal(fs, bytes, a3, 18446744073709551488);
    let a5 = combine(fs, bytes, a4, 7, e & u, 18446744073709551488, none);
    let a6 = store(fs, bytes, a5, 2, ends(p), none);
    goes_on(fs, bytes, r, 1, a1, 3, a2);
    goes_on(fs, bytes, r, 4, a2, 1, a3);
    goes_on(fs, bytes, r, 5, a3, 1, a4);
    goes_on(fs, bytes, r, 6, a4, 1, a5);
    goes_on(fs, bytes, r, 7, a5, 1, a6);
    let a7 = load(fs, bytes, a6, 2);
    let a8 = branch(fs, bytes, a7, 164, ends(p), none);
    goes_on(fs, bytes, r, 8, a6, 1, a7);
    goes_on(fs, bytes, r, 9, a7, 1, a8);
    if ends(p) == 0 {
        nothing(fs, bytes, a8);
        scans_after(fs, bytes, r, 10, 19, a8, Scan { steps: 2, ticks: 1, value: 0 });
        return;
    }
    let c = Plain { pc: 167, ..a8 };
    assert(goes(fs, bytes, a8, 1, c)) by { reveal_with_fuel(goes, 2); }
    let c1 = shifted(fs, bytes, c, 3, 3, 1, 6, 5);
    let c2 = shifted(fs, bytes, c1, 5, 5, 2, 6, 5);
    let c3 = shifted(fs, bytes, c2, 5, 5, 3, 6, 5);
    let t = c3.l[5];
    let c4 = load(fs, bytes, c3, 5);
    let c5 = binary_by(fs, bytes, c4, 0, 1, 5);
    let c6 = literal(fs, bytes, c5, 1);
    let c7 = combine(fs, bytes, c6, 8, p << 1, 1, one(t));
    let c8 = combine(fs, bytes, c7, 7, t, (p << 1) | 1, none);
    let c9 = store(fs, bytes, c8, 5, starts(p), none);
    goes_on(fs, bytes, r, 10, a8, 1, c);
    goes_on(fs, bytes, r, 11, c, 6, c1);
    goes_on(fs, bytes, r, 17, c1, 6, c2);
    goes_on(fs, bytes, r, 23, c2, 6, c3);
    goes_on(fs, bytes, r, 29, c3, 1, c4);
    goes_on(fs, bytes, r, 30, c4, 3, c5);
    goes_on(fs, bytes, r, 33, c5, 1, c6);
    goes_on(fs, bytes, r, 34, c6, 1, c7);
    goes_on(fs, bytes, r, 35, c7, 1, c8);
    goes_on(fs, bytes, r, 36, c8, 1, c9);
    first_cut(p);
    pair_loop(fs, bytes, small, c9, 8, p, 1);
    scans_after(fs, bytes, r, 37, 72, c9, pair_scan(b, ends(p), starts(p), 8));
}

proof fn first_cut(p: u64)
    ensures cut(p, ends(p), starts(p), 1, 0),
{
    let (e, t) = (ends(p), starts(p));
    assert(1u64 & 1u64.wrapping_sub(1) == 0 && 1u64 >= 1u64 << 0 && e == e & 0u64.wrapping_sub(1)
        && t == t & 0u64.wrapping_sub(1)) by (bit_vector);
}

proof fn near_walk(fs: Seq<Function>, bytes: Seq<u8>, small: usize, r: Plain, p: u64, d: nat)
    requires prefix_code(fs, r.id, small), 1 <= d <= 7, r.pc == 15 + 23 * (d - 1), r.x == Words::Empty,
        r.l.len() == 10, r.rest is Above, r.l[0] == p, r.l[2] == edges(p, (d - 1) as nat), r.l[3] == p ^ u64::MAX,
    ensures scans(fs, bytes, r, near_scan(p, r.l[1], d)),
    decreases 7 - d,
{
    if d == 7 { pair_entry(fs, bytes, small, r, p); return; }
    let b = r.l[1];
    near_listed(fs, small, r, d);
    let a = near_test(fs, bytes, r, d as u64);
    let w = near_word(edges(p, d), near(b, d as u64));
    if w != 0 { hit(fs, bytes, r, 19, 40, a, w, 32768); return; }
    let q = found(fs, bytes, a, w, 32768);
    goes_on(fs, bytes, r, 19, a, 1, q);
    near_walk(fs, bytes, small, q, p, d + 1);
    scans_after(fs, bytes, r, 20, 41, q, near_scan(p, b, d + 1));
}

/// A call with two arguments on an empty stack, from a frame that is itself above a caller.
proof fn nested(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, id: usize, p: u64, b: u64, l: Seq<u64>, s: Scan)
    -> (q: Plain)
    requires calls(fs, r, id), r.pc < 1000, r.x == Words::Put(b, Box::new(one(p))), fs[id as int].args == 2,
        2 <= l.len() == fs[id as int].slots, l[0] == p, l[1] == b,
        forall |i: int| 2 <= i < l.len() ==> #[trigger] l[i] == 0,
        scans(fs, bytes, inner(r, id, Words::Empty, 0, Words::Empty, l, 2), s),
    ensures goes(fs, bytes, r, 1 + s.steps, q), q == moved(r, 1, one(s.value), r.l, 2 + s.ticks),
{
    let a = seq![p, b];
    assert(top(r.x, 2) == Some((a, Words::Empty))) by {
        reveal_with_fuel(top, 3);
        assert(top(r.x, 2)->Some_0.0 =~= a);
    }
    scans_call(fs, bytes, r, Words::Empty, id, a, l, s);
    moved(r, 1, one(s.value), r.l, 2 + s.ticks)
}

proof fn prefix_walk(fs: Seq<Function>, bytes: Seq<u8>, small: usize, r: Plain)
    requires prefix_code(fs, r.id, small), r.pc == 0, r.x == Words::Empty, r.l.len() == 10, r.rest is Above,
        0 <= r.depth, r.depth + r.id < 128,
    ensures scans(fs, bytes, r, prefix_body(r.l[0], r.l[1])),
{
    let none = Words::Empty;
    prefix_listed(fs, r.id, small);
    let (p, b) = (r.l[0], r.l[1]);
    let a = binary_by(fs, bytes, r, 0, 32768, 11);
    let c = branch(fs, bytes, a, 9, if p < 32768 { 1 } else { 0 }, none);
    goes_on(fs, bytes, r, 3, a, 1, c);
    if p < 32768 {
        let s = small_body(p, b);
        let c1 = load(fs, bytes, c, 0);
        let c2 = load(fs, bytes, c1, 1);
        let l = seq![p, b, 0, 0, 0];
        small_walk(fs, bytes, inner(c2, small, none, 0, none, l, 2));
        let c3 = nested(fs, bytes, c2, small, p, b, l, s);
        let c4 = returned(fs, bytes, c3, s.value);
        goes_on(fs, bytes, r, 4, c, 1, c1);
        goes_on(fs, bytes, r, 5, c1, 1, c2);
        goes_on(fs, bytes, r, 6, c2, 1 + s.steps, c3);
        goes_on(fs, bytes, r, 7 + s.steps, c3, 1, c4);
    } else {
        let c1 = load(fs, bytes, c, 0);
        let c2 = store(fs, bytes, c1, 2, p, none);
        let c3 = kept_by(fs, bytes, c2, 0, u64::MAX, 9, 3);
        goes_on(fs, bytes, r, 4, c, 1, c1);
        goes_on(fs, bytes, r, 5, c1, 1, c2);
        goes_on(fs, bytes, r, 6, c2, 4, c3);
        near_walk(fs, bytes, small, c3, p, 1);
        scans_after(fs, bytes, r, 10, 16, c3, near_scan(p, b, 1));
    }
}

// 87 clock_last

/// The reduction loop from its head, with at most k rounds.
spec fn last_scan(p: u64, b: u64, twice: u64, k: nat) -> Scan
    decreases k,
{
    if k == 0 || p < twice { prefix_body(p, b).after(10, 12) }
    else if last_hit(p % twice, b) { Scan { steps: 19, ticks: 33, value: 32768 } }
    else { last_scan(p >> 1, b, twice, (k - 1) as nat).after(22, 39) }
}

/// The body of clock_last.
pub(super) closed spec fn last_body(a: u64, b: u64) -> Scan {
    if a >> 2 < b { prefix_body(a >> 1, b).after(14, 23) } else { last_scan(a >> 1, b, b << 1, 62).after(14, 26) }
}

proof fn last_loop(fs: Seq<Function>, bytes: Seq<u8>, tail: usize, small: usize, r: Plain, k: nat)
    requires last_shape(fs, r.id, tail, small), r.pc == 19, r.x == Words::Empty, r.l.len() == 5, r.rest is Above,
        0 <= r.depth, r.depth + r.id < 128, k <= 62, r.l[3] != 0, r.l[2] >> (k as u64) < r.l[3],
    ensures scans(fs, bytes, r, last_scan(r.l[2], r.l[1], r.l[3], k)),
    decreases k,
{
    let none = Words::Empty;
    let (p, b, w) = (r.l[2], r.l[1], r.l[3]);
    let a = moved(r, 1, none, r.l, 1);
    assert(goes(fs, bytes, r, 1, a)) by { reveal_with_fuel(goes, 2); }
    let a1 = binary_of(fs, bytes, a, 2, 3, 11);
    let a2 = branch(fs, bytes, a1, 26, if p < w { 1 } else { 0 }, none);
    goes_on(fs, bytes, r, 1, a, 3, a1);
    goes_on(fs, bytes, r, 4, a1, 1, a2);
    if p < w {
        let c = Plain { pc: 46, ..a2 };
        assert(goes(fs, bytes, a2, 1, c)) by { reveal_with_fuel(goes, 2); }
        let s = prefix_body(p, b);
        let c1 = load(fs, bytes, c, 2);
        let c2 = load(fs, bytes, c1, 1);
        let l = seq![p, b, 0, 0, 0, 0, 0, 0, 0, 0];
        prefix_walk(fs, bytes, small, inner(c2, tail, none, 0, none, l, 2));
        let c3 = nested(fs, bytes, c2, tail, p, b, l, s);
        let c4 = result(fs, bytes, c3, s.value);
        goes_on(fs, bytes, r, 5, a2, 1, c);
        goes_on(fs, bytes, r, 6, c, 1, c1);
        goes_on(fs, bytes, r, 7, c1, 1, c2);
        goes_on(fs, bytes, r, 8, c2, 1 + s.steps, c3);
        goes_on(fs, bytes, r, 9 + s.steps, c3, 1, c4);
        return;
    }
    assert(k > 0) by { assert(p >> 0 == p) by (bit_vector); }
    let n = p % w;
    let b1 = load(fs, bytes, a2, 2);
    let b2 = load(fs, bytes, b1, 3);
    let b3 = divide(fs, bytes, b2, 4, p, w, none);
    let b4 = store(fs, bytes, b3, 4, n, none);
    let b5 = binary_of(fs, bytes, b4, 4, 1, 7);
    let b6 = binary_of(fs, bytes, b5, 4, 1, 1);
    let b7 = combine(fs, bytes, b6, 7, n & b, n.wrapping_sub(b), none);
    goes_on(fs, bytes, r, 5, a2, 1, b1);
    goes_on(fs, bytes, r, 6, b1, 1, b2);
    goes_on(fs, bytes, r, 7, b2, 1, b3);
    goes_on(fs, bytes, r, 8, b3, 1, b4);
    goes_on(fs, bytes, r, 9, b4, 3, b5);
    goes_on(fs, bytes, r, 12, b5, 3, b6);
    goes_on(fs, bytes, r, 15, b6, 1, b7);
    let h = n & b & n.wrapping_sub(b);
    if h != 0 { hit(fs, bytes, r, 16, 31, b7, h, 32768); return; }
    let f = found(fs, bytes, b7, h, 32768);
    let g = kept_by(fs, bytes, f, 2, 1, 6, 2);
    let q = repeat(fs, bytes, g, 19);
    goes_on(fs, bytes, r, 16, b7, 1, f);
    goes_on(fs, bytes, r, 17, f, 4, g);
    goes_on(fs, bytes, r, 21, g, 1, q);
    let j = (k - 1) as nat;
    let (i, m) = (j as u64, k as u64);
    assert((p >> 1) >> i == p >> m) by (bit_vector) requires m == i + 1, m <= 62;
    last_loop(fs, bytes, tail, small, q, j);
    scans_after(fs, bytes, r, 22, 39, q, last_scan(p >> 1, b, w, j));
}

/// a 1 shr >p  a 2 shr b lt if
proof fn last_entry(fs: Seq<Function>, bytes: Seq<u8>, tail: usize, small: usize, r: Plain) -> (q: Plain)
    requires last_shape(fs, r.id, tail, small), r.pc == 0, r.x == Words::Empty, r.l.len() == 5,
    ensures goes(fs, bytes, r, 10, q), q == (Plain { pc: if r.l[0] >> 2 < r.l[1] { 10 } else { 15 },
        l: r.l.update(2, r.l[0] >> 1), paid: r.paid + 19, ..r }),
{
    let (a, b) = (r.l[0], r.l[1]);
    let a1 = kept_by(fs, bytes, r, 0, 1, 6, 2);
    let a2 = binary_by(fs, bytes, a1, 0, 2, 6);
    let a3 = with_local(fs, bytes, a2, a >> 2, Words::Empty, 1, 11);
    let a4 = branch(fs, bytes, a3, 15, if a >> 2 < b { 1 } else { 0 }, Words::Empty);
    goes_on(fs, bytes, r, 4, a1, 3, a2);
    goes_on(fs, bytes, r, 7, a2, 2, a3);
    goes_on(fs, bytes, r, 9, a3, 1, a4);
    a4
}

proof fn last_walk(fs: Seq<Function>, bytes: Seq<u8>, tail: usize, small: usize, r: Plain)
    requires last_shape(fs, r.id, tail, small), r.pc == 0, r.x == Words::Empty, r.l.len() == 5, r.rest is Above,
        0 <= r.depth, r.depth + r.id < 128, r.l[1] != 0,
    ensures scans(fs, bytes, r, last_body(r.l[0], r.l[1])),
{
    let none = Words::Empty;
    let (a, b) = (r.l[0], r.l[1]);
    let p = a >> 1;
    let c = last_entry(fs, bytes, tail, small, r);
    if a >> 2 < b {
        let s = prefix_body(p, b);
        let c1 = load(fs, bytes, c, 2);
        let c2 = load(fs, bytes, c1, 1);
        let l = seq![p, b, 0, 0, 0, 0, 0, 0, 0, 0];
        prefix_walk(fs, bytes, small, inner(c2, tail, none, 0, none, l, 2));
        let c3 = nested(fs, bytes, c2, tail, p, b, l, s);
        let c4 = returned(fs, bytes, c3, s.value);
        goes_on(fs, bytes, r, 10, c, 1, c1);
        goes_on(fs, bytes, r, 11, c1, 1, c2);
        goes_on(fs, bytes, r, 12, c2, 1 + s.steps, c3);
        goes_on(fs, bytes, r, 13 + s.steps, c3, 1, c4);
    } else {
        let w = b << 1;
        let c1 = kept_by(fs, bytes, c, 1, 1, 5, 3);
        goes_on(fs, bytes, r, 10, c, 4, c1);
        // b is at most a >> 2, so doubling it loses no bit.
        assert(w != 0 && p >> 62 < w) by (bit_vector) requires b != 0, b <= a >> 2, w == b << 1, p == a >> 1;
        last_loop(fs, bytes, tail, small, c1, 62);
        scans_after(fs, bytes, r, 14, 26, c1, last_scan(p, b, w, 62));
    }
}

// The three calls.

/// The call at p returns the value of s, and it changes no buffer.
pub(super) proof fn call_back(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, a: u64, b: u64, id: usize,
    l: Seq<u64>, s: Scan)
    requires calls(fs, p, id), p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))), fs[id as int].args == 2,
        2 <= l.len() == fs[id as int].slots, l[0] == a, l[1] == b,
        forall |i: int| 2 <= i < l.len() ==> #[trigger] l[i] == 0,
        scans(fs, bytes, inner(p, id, x, 0, Words::Empty, l, 2), s),
    ensures stores(fs, bytes, p, x, s.value, 1 + s.steps, 2 + s.ticks, p.h, 0),
{
    let c = seq![a, b];
    assert(top(p.x, 2) == Some((c, x))) by {
        reveal_with_fuel(top, 3);
        assert(top(p.x, 2)->Some_0.0 =~= c);
    }
    scans_call(fs, bytes, p, x, id, c, l, s);
    goes_walks(fs, bytes, p, 1 + s.steps, gave(p, s.value, x, p.paid + 2 + s.ticks));
    walks_back(fs, bytes, p, x, s.value, 1 + s.steps, 2 + s.ticks, p.h, 0);
}

/// clock_111_small returns for every p and b.
pub(super) proof fn small_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, p: Plain, x: Words, a: u64, b: u64)
    requires clock_code(fs, hard), p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))),
        calls(fs, p, small_id(fs, hard)),
    ensures stores(fs, bytes, p, x, small_body(a, b).value, 1 + small_body(a, b).steps, 2 + small_body(a, b).ticks,
        p.h, 0),
{
    clock_facts(fs, hard);
    let id = small_id(fs, hard);
    let l = seq![a, b, 0, 0, 0];
    small_walk(fs, bytes, inner(p, id, x, 0, Words::Empty, l, 2));
    call_back(fs, bytes, p, x, a, b, id, l, small_body(a, b));
}

/// clock_111 returns for every p and b.
pub(super) proof fn prefix_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, p: Plain, x: Words, a: u64, b: u64)
    requires clock_code(fs, hard), p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))),
        calls(fs, p, prefix_id(fs, hard)),
    ensures stores(fs, bytes, p, x, prefix_body(a, b).value, 1 + prefix_body(a, b).steps,
        2 + prefix_body(a, b).ticks, p.h, 0),
{
    clock_facts(fs, hard);
    let id = prefix_id(fs, hard);
    let l = seq![a, b, 0, 0, 0, 0, 0, 0, 0, 0];
    prefix_walk(fs, bytes, small_id(fs, hard), inner(p, id, x, 0, Words::Empty, l, 2));
    call_back(fs, bytes, p, x, a, b, id, l, prefix_body(a, b));
}

/// clock_last returns for every a and every b that is not zero.
pub(super) proof fn last_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, p: Plain, x: Words, a: u64, b: u64)
    requires clock_code(fs, hard), p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))),
        calls(fs, p, last_id(fs, hard)), b != 0,
    ensures stores(fs, bytes, p, x, last_body(a, b).value, 1 + last_body(a, b).steps, 2 + last_body(a, b).ticks,
        p.h, 0),
{
    clock_facts(fs, hard);
    let id = last_id(fs, hard);
    let tail = prefix_id(fs, hard);
    let l = seq![a, b, 0, 0, 0];
    last_walk(fs, bytes, tail, small_id(fs, hard), inner(p, id, x, 0, Words::Empty, l, 2));
    call_back(fs, bytes, p, x, a, b, id, l, last_body(a, b));
}

/// With b == 0 clock_last gets stuck at its remainder for every a. The
/// premise of last_call cannot be dropped.
pub(super) proof fn last_zero(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, p: Plain, x: Words, a: u64)
    requires clock_code(fs, hard), p.x == Words::Put(0, Box::new(Words::Put(a, Box::new(x)))),
        calls(fs, p, last_id(fs, hard)),
    ensures p.leads(fs, bytes, Turn::Stuck),
{
    clock_facts(fs, hard);
    let none = Words::Empty;
    let id = last_id(fs, hard);
    let tail = prefix_id(fs, hard);
    let c = seq![a, 0u64];
    assert(top(p.x, 2) == Some((c, x))) by {
        reveal_with_fuel(top, 3);
        assert(top(p.x, 2)->Some_0.0 =~= c);
    }
    let r = enter(fs, bytes, p, x, id, c, seq![a, 0, 0, 0, 0]);
    let q = last_entry(fs, bytes, tail, small_id(fs, hard), r);
    let q1 = kept_by(fs, bytes, q, 1, 1, 5, 3);
    assert(0u64 << 1 == 0) by (bit_vector);
    let q2 = moved(q1, 1, none, q1.l, 1);
    assert(goes(fs, bytes, q1, 1, q2)) by { reveal_with_fuel(goes, 2); }
    let q3 = binary_of(fs, bytes, q2, 2, 3, 11);
    let q4 = branch(fs, bytes, q3, 26, 0, none);
    let q5 = load(fs, bytes, q4, 2);
    let q6 = load(fs, bytes, q5, 3);
    goes_on(fs, bytes, p, 1, r, 10, q);
    goes_on(fs, bytes, p, 11, q, 4, q1);
    goes_on(fs, bytes, p, 15, q1, 1, q2);
    goes_on(fs, bytes, p, 16, q2, 3, q3);
    goes_on(fs, bytes, p, 19, q3, 1, q4);
    goes_on(fs, bytes, p, 20, q4, 1, q5);
    goes_on(fs, bytes, p, 21, q5, 1, q6);
    divide_zero(fs, bytes, q6, 4, a >> 1, none);
    goes_walks(fs, bytes, p, 22, q6);
    walks_run(fs, bytes, p, 22, q6);
    p.chain(fs, bytes, 22, q6, 1);
    assert(p.run(fs, bytes, 23) == Turn::Stuck);
}

// Bounds.

proof fn small_scan_most(x: u64, d: u64, k: nat)
    ensures small_scan(x, d, k).steps <= 6 + 19 * k, small_scan(x, d, k).ticks <= 4 + 32 * k,
        small_scan(x, d, k).value == 0 || small_scan(x, d, k).value == 32768,
    decreases k,
{
    if k > 0 { small_scan_most(small_next(x), d, (k - 1) as nat); }
}

proof fn pair_scan_most(b: u64, e: u64, t: u64, k: nat)
    ensures pair_scan(b, e, t, k).steps <= 6 + 41 * k, pair_scan(b, e, t, k).ticks <= 4 + 72 * k,
        pair_scan(b, e, t, k).value == 0 || pair_scan(b, e, t, k).value == 32768,
    decreases k,
{
    if k > 0 { pair_scan_most(b, e & e.wrapping_sub(1), t ^ lowest(t), (k - 1) as nat); }
}

proof fn near_scan_most(p: u64, b: u64, d: nat)
    requires 1 <= d <= 7,
    ensures near_scan(p, b, d).steps <= 371 + 20 * (7 - d), near_scan(p, b, d).ticks <= 652 + 41 * (7 - d),
        near_scan(p, b, d).value == 0 || near_scan(p, b, d).value == 32768,
    decreases 7 - d,
{
    if d == 7 { pair_scan_most(b, ends(p), starts(p), 8); } else { near_scan_most(p, b, d + 1); }
}

proof fn last_scan_most(p: u64, b: u64, w: u64, k: nat)
    ensures last_scan(p, b, w, k).steps <= 511 + 22 * k, last_scan(p, b, w, k).ticks <= 926 + 39 * k,
        last_scan(p, b, w, k).value == 0 || last_scan(p, b, w, k).value == 32768,
    decreases k,
{
    prefix_most(p, b);
    if k > 0 { last_scan_most(p >> 1, b, w, (k - 1) as nat); }
}

/// The counts above are exact. These bounds hold for all arguments.
pub(super) proof fn small_most(p: u64, b: u64)
    ensures small_body(p, b).steps <= 102, small_body(p, b).ticks <= 170,
        small_body(p, b).value == 0 || small_body(p, b).value == 32768,
{
    small_scan_most(p.wrapping_mul(35185445863425) & 1152675210780966911, (b & 32767).wrapping_mul(281479271743489), 4);
}

pub(super) proof fn prefix_most(p: u64, b: u64)
    ensures prefix_body(p, b).steps <= 501, prefix_body(p, b).ticks <= 914,
        prefix_body(p, b).value == 0 || prefix_body(p, b).value == 32768,
{
    small_most(p, b);
    near_scan_most(p, b, 1);
}

pub(super) proof fn last_most(a: u64, b: u64)
    ensures last_body(a, b).steps <= 1889, last_body(a, b).ticks <= 3370,
        last_body(a, b).value == 0 || last_body(a, b).value == 32768,
{
    prefix_most(a >> 1, b);
    last_scan_most(a >> 1, b, b << 1, 62);
}
}
