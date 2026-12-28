//! clock_100 returns for every argument. It calls no other function, so
//! its price is the one of its own three loops. The bounds on the rounds
//! are proved, and no theorem asks for a finished run.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::calls;
use super::leaf_clock::{call_back, divide, found, head_word, hit, kept, kept_by, nothing, packed, scans,
    scans_after, with_local, Scan};
use super::leaf_clock_100_code::*;
use super::leaf_scalars::{at, binary_by, binary_of, branch, combine, goes, goes_on, inner, load, moved, one, store};
use super::leaf_walks::{literal, repeat, stores};

verus! {
/// Four lanes of the packed word. Before the last k rounds the bits
/// outside lanes(k) are zero.
spec fn lanes(k: nat) -> u64 {
    if k == 0 { 0 } else if k == 1 { 0x0000_0001_0003_0007 } else if k == 2 { 0x000F_001F_003F_007F }
    else if k == 3 { 0x00FF_01FF_03FF_07FF } else { 0x0FFF_1FFF_3FFF_7FFF }
}

spec fn lane_next(x: u64) -> u64 { (x >> 4) & 576188069258921983 }

/// The packed loop from its head, with at most k rounds.
spec fn lane_scan(x: u64, u: u64, m: u64, k: nat) -> Scan
    decreases k,
{
    if k == 0 || x == 0 { Scan { steps: 6, ticks: 4, value: 0 } }
    else if x.wrapping_add(u) & x & m != 0 { Scan { steps: 14, ticks: 21, value: 4096 } }
    else { lane_scan(lane_next(x), u, m, (k - 1) as nat).after(19, 32) }
}

/// The last shifts, PC 147 on.
spec fn lane_body(p: u64, b: u64) -> Scan {
    let d = (b & 32767).wrapping_mul(281479271743489);
    lane_scan(p.wrapping_mul(35185445863425) & 1152675210780966911, 9223512776490647552u64.wrapping_sub(d),
        d ^ u64::MAX, 4).after(20, 38)
}

/// One of four shifts at a time.
spec fn term(p: u64, d: u64, m: u64) -> u64 { p.wrapping_sub(d) & m }

spec fn four(p: u64, b: u64) -> u64 {
    let m = b ^ u64::MAX;
    (term(p, b, m) | term(p, b << 1, m << 1) | term(p, b << 2, m << 2) | term(p, b << 3, m << 3)) & p
}

/// The loop over four shifts from its head, with at most k rounds.
spec fn shift_scan(p: u64, b: u64, limit: u64, k: nat) -> Scan
    decreases k,
{
    if k == 0 || p < limit {
        if p < 32768 { lane_body(p, b).after(12, 15) } else { Scan { steps: 12, ticks: 16, value: 0 } }
    } else if four(p, b) != 0 { Scan { steps: 33, ticks: 71, value: 4096 } }
    else { shift_scan(p >> 4, b, limit, (k - 1) as nat).after(36, 77) }
}

/// No trial below this limit reaches the divisor with four shifts.
spec fn limit(b: u64) -> u64 {
    let v = b.wrapping_add(1) & (b ^ u64::MAX);
    if v < 32768 { 32768 } else { v }
}

/// The trials below the modulus, PC 61 on.
spec fn shift_body(p: u64, b: u64) -> Scan {
    let low = b.wrapping_add(1) & (b ^ u64::MAX) < 32768;
    if p < 32768 { lane_body(p, b).after(5, 7) }
    else if low { shift_scan(p, b, limit(b), 12).after(35, 58) }
    else { shift_scan(p, b, limit(b), 12).after(32, 56) }
}

/// The test of one trial that is not below the modulus.
spec fn zero_hit(n: u64, b: u64) -> u64 { n & n.wrapping_sub(b) & (b ^ u64::MAX) }

/// The reduction loop from its head, with at most k rounds.
spec fn reduce_scan(p: u64, b: u64, twice: u64, k: nat) -> Scan
    decreases k,
{
    if k == 0 || p < twice { shift_body(p, b).after(6, 8) }
    else if zero_hit(p % twice, b) != 0 { Scan { steps: 19, ticks: 33, value: 4096 } }
    else { reduce_scan(p >> 1, b, twice, (k - 1) as nat).after(22, 39) }
}

/// Twice the divisor, or all ones if doubling it would lose a bit.
spec fn modulus(b: u64) -> u64 { if b >> 63 != 0 { u64::MAX } else { b << 1 } }

/// The body of clock_100.
pub(super) closed spec fn zero_body(a: u64, b: u64) -> Scan {
    if b & b.wrapping_add(1) == 0 { Scan { steps: 10, ticks: 15, value: 0 } }
    else { reduce_scan(a >> 1, b, modulus(b), 61).after(28, 44) }
}

/// Jumps to the next block: an open else, or the head of a loop.
pub(super) proof fn stepped(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) is Else || at(fs, p, 0) is Break || at(fs, p, 0) == Kind::End(None)
        || at(fs, p, 0) == Kind::Loop,
    ensures goes(fs, bytes, p, 1, q), q == (match at(fs, p, 0) {
        Kind::Else(to) => Plain { pc: to, ..p },
        Kind::Break(to) => Plain { pc: to, ..p },
        Kind::Loop => moved(p, 1, p.x, p.l, 1),
        _ => moved(p, 1, p.x, p.l, 0),
    }),
{
    reveal_with_fuel(goes, 2);
    p.turn(fs, bytes)->Go_0
}

/// loop v w lt if break end
pub(super) proof fn head_below(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, out: usize)
    -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), p.x == Words::Empty, at(fs, p, 0) == Kind::Loop,
        at(fs, p, 1) == Kind::Local(Local::Get(i)), at(fs, p, 2) == Kind::Local(Local::Get(j)),
        at(fs, p, 3) == Kind::Op(11), at(fs, p, 4) == Kind::If((p.pc + 7) as usize),
        at(fs, p, 5) == Kind::Break(out),
    ensures p.l[i as int] < p.l[j as int] ==> goes(fs, bytes, p, 6, q)
            && q == (Plain { pc: out, paid: p.paid + 8, ..p }),
        p.l[i as int] >= p.l[j as int] ==> goes(fs, bytes, p, 5, q) && q == moved(p, 7, Words::Empty, p.l, 8),
{
    let w: u64 = if p.l[i as int] < p.l[j as int] { 1 } else { 0 };
    let a = stepped(fs, bytes, p);
    let b = binary_of(fs, bytes, a, i, j, 11);
    let c = branch(fs, bytes, b, (p.pc + 7) as usize, w, Words::Empty);
    goes_on(fs, bytes, p, 1, a, 3, b);
    goes_on(fs, bytes, p, 4, b, 1, c);
    if w != 0 {
        let q = stepped(fs, bytes, c);
        goes_on(fs, bytes, p, 5, c, 1, q);
        q
    } else { c }
}

proof fn lane_next_fits(x: u64, k: nat)
    requires 0 < k <= 4, x & lanes(k) == x,
    ensures lane_next(x) & lanes((k - 1) as nat) == lane_next(x),
{
    let (y, u, v) = (lane_next(x), lanes(k), lanes((k - 1) as nat));
    assert(y & v == y) by (bit_vector)
        requires y == (x >> 4) & 576188069258921983, x & u == x,
            u == 0x0FFF_1FFF_3FFF_7FFF && v == 0x00FF_01FF_03FF_07FF
            || u == 0x00FF_01FF_03FF_07FF && v == 0x000F_001F_003F_007F
            || u == 0x000F_001F_003F_007F && v == 0x0000_0001_0003_0007
            || u == 0x0000_0001_0003_0007 && v == 0;
}

proof fn lane_loop(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, k: nat)
    requires zero_code(fs, r.id), r.pc == 167, r.x == Words::Empty, r.l.len() == 18, r.rest is Above,
        k <= 4, r.l[6] & lanes(k) == r.l[6],
    ensures scans(fs, bytes, r, lane_scan(r.l[6], r.l[15], r.l[8], k)),
    decreases k,
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let (x, u, m) = (r.l[6], r.l[15], r.l[8]);
    let a = head_word(fs, bytes, r, 6, 191);
    if x == 0 {
        nothing(fs, bytes, a);
        scans_after(fs, bytes, r, 4, 3, a, Scan { steps: 2, ticks: 1, value: 0 });
        return;
    }
    assert(k > 0) by { assert(x & 0 == 0) by (bit_vector); }
    let y = x.wrapping_add(u);
    let a1 = binary_of(fs, bytes, a, 6, 15, 0);
    let a2 = with_local(fs, bytes, a1, y, e, 6, 7);
    let a3 = with_local(fs, bytes, a2, y & x, e, 8, 7);
    goes_on(fs, bytes, r, 4, a, 3, a1);
    goes_on(fs, bytes, r, 7, a1, 2, a2);
    goes_on(fs, bytes, r, 9, a2, 2, a3);
    let w = y & x & m;
    if w != 0 { hit(fs, bytes, r, 11, 19, a3, w, 4096); return; }
    let f = found(fs, bytes, a3, w, 4096);
    let g = packed(fs, bytes, f, 6, 4, 6, 576188069258921983, 7, 6);
    let h = repeat(fs, bytes, g, 167);
    goes_on(fs, bytes, r, 11, a3, 1, f);
    goes_on(fs, bytes, r, 12, f, 6, g);
    goes_on(fs, bytes, r, 18, g, 1, h);
    let j = (k - 1) as nat;
    lane_next_fits(x, k);
    lane_loop(fs, bytes, h, j);
    scans_after(fs, bytes, r, 19, 32, h, lane_scan(lane_next(x), u, m, j));
}

/// The four lanes, PC 147 on.
proof fn lane_walk(fs: Seq<Function>, bytes: Seq<u8>, r: Plain)
    requires zero_code(fs, r.id), r.pc == 147, r.x == Words::Empty, r.l.len() == 18, r.rest is Above,
    ensures scans(fs, bytes, r, lane_body(r.l[2], r.l[1])),
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let (p, b) = (r.l[2], r.l[1]);
    let d = (b & 32767).wrapping_mul(281479271743489);
    let u = 9223512776490647552u64.wrapping_sub(d);
    let x = p.wrapping_mul(35185445863425) & 1152675210780966911;
    let a = packed(fs, bytes, r, 1, 32767, 7, 281479271743489, 2, 7);
    let c = kept_by(fs, bytes, a, 7, u64::MAX, 9, 8);
    let c1 = literal(fs, bytes, c, 9223512776490647552);
    let c2 = with_local(fs, bytes, c1, 9223512776490647552, e, 7, 1);
    let f = store(fs, bytes, c2, 15, u, e);
    let g = packed(fs, bytes, f, 2, 35185445863425, 2, 1152675210780966911, 7, 6);
    goes_on(fs, bytes, r, 6, a, 4, c);
    goes_on(fs, bytes, r, 10, c, 1, c1);
    goes_on(fs, bytes, r, 11, c1, 2, c2);
    goes_on(fs, bytes, r, 13, c2, 1, f);
    goes_on(fs, bytes, r, 14, f, 6, g);
    assert(x & lanes(4) == x) by {
        let y = p.wrapping_mul(35185445863425);
        assert((y & 1152675210780966911) & 0x0FFF_1FFF_3FFF_7FFF == y & 1152675210780966911) by (bit_vector);
    }
    lane_loop(fs, bytes, g, 4);
    scans_after(fs, bytes, r, 20, 38, g, lane_scan(x, u, d ^ u64::MAX, 4));
}

/// p d minus m meet
proof fn term_goes(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, i: usize, j: usize) -> (q: Plain)
    requires r.pc < 900, r.l.len() == 18, i < 18, j < 18,
        at(fs, r, 0) == Kind::Local(Local::Get(2)), at(fs, r, 1) == Kind::Local(Local::Get(i)),
        at(fs, r, 2) == Kind::Op(1), at(fs, r, 3) == Kind::Local(Local::Get(j)), at(fs, r, 4) == Kind::Op(7),
    ensures goes(fs, bytes, r, 5, q), q == moved(r, 5,
        Words::Put(term(r.l[2], r.l[i as int], r.l[j as int]), Box::new(r.x)), r.l, 11),
{
    let a = binary_of(fs, bytes, r, 2, i, 1);
    let q = with_local(fs, bytes, a, r.l[2].wrapping_sub(r.l[i as int]), r.x, j, 7);
    goes_on(fs, bytes, r, 3, a, 2, q);
    q
}

/// The slots that hold the shifted divisors and masks.
spec fn shifted_slots(l: Seq<u64>) -> bool {
    let b = l[1];
    let m = b ^ u64::MAX;
    &&& l.len() == 18 && l[5] == m && l[9] == b << 1 && l[10] == b << 2 && l[11] == b << 3
    &&& l[12] == m << 1 && l[13] == m << 2 && l[14] == m << 3
}

/// The word that a round of the second loop tests, PC 104 to 129.
proof fn four_goes(fs: Seq<Function>, bytes: Seq<u8>, r: Plain) -> (q: Plain)
    requires zero_code(fs, r.id), r.pc == 104, r.x == Words::Empty, shifted_slots(r.l),
    ensures goes(fs, bytes, r, 25, q), q == moved(r, 25, one(four(r.l[2], r.l[1])), r.l, 61),
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let (p, b) = (r.l[2], r.l[1]);
    let m = b ^ u64::MAX;
    let t0 = term(p, b, m);
    let t1 = term(p, b << 1, m << 1);
    let t2 = term(p, b << 2, m << 2);
    let t3 = term(p, b << 3, m << 3);
    let a = term_goes(fs, bytes, r, 1, 5);
    let c = term_goes(fs, bytes, a, 9, 12);
    let c1 = combine(fs, bytes, c, 8, t0, t1, e);
    let d = term_goes(fs, bytes, c1, 10, 13);
    let d1 = combine(fs, bytes, d, 8, t0 | t1, t2, e);
    let f = term_goes(fs, bytes, d1, 11, 14);
    let f1 = combine(fs, bytes, f, 8, t0 | t1 | t2, t3, e);
    let q = with_local(fs, bytes, f1, t0 | t1 | t2 | t3, e, 2, 7);
    goes_on(fs, bytes, r, 5, a, 5, c);
    goes_on(fs, bytes, r, 10, c, 1, c1);
    goes_on(fs, bytes, r, 11, c1, 5, d);
    goes_on(fs, bytes, r, 16, d, 1, d1);
    goes_on(fs, bytes, r, 17, d1, 5, f);
    goes_on(fs, bytes, r, 22, f, 1, f1);
    goes_on(fs, bytes, r, 23, f1, 2, q);
    q
}

/// The second loop. The limit is at least 32768, so each trial that stays
/// has sixteen bits or more, and a round takes four of them away.
proof fn shift_loop(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, k: nat)
    requires zero_code(fs, r.id), r.pc == 97, r.x == Words::Empty, shifted_slots(r.l), r.rest is Above,
        k <= 12, r.l[17] >= 32768, r.l[2] >> ((4 * k) as u64) < 32768,
    ensures scans(fs, bytes, r, shift_scan(r.l[2], r.l[1], r.l[17], k)),
    decreases k,
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let (p, b, t) = (r.l[2], r.l[1], r.l[17]);
    let a = head_below(fs, bytes, r, 2, 17, 138);
    if p < t {
        let w: u64 = if p < 32768 { 1 } else { 0 };
        let c = binary_by(fs, bytes, a, 2, 32768, 11);
        let d = branch(fs, bytes, c, 143, w, e);
        goes_on(fs, bytes, r, 6, a, 3, c);
        goes_on(fs, bytes, r, 9, c, 1, d);
        if p < 32768 {
            let f = stepped(fs, bytes, d);
            let g = stepped(fs, bytes, f);
            goes_on(fs, bytes, r, 10, d, 1, f);
            goes_on(fs, bytes, r, 11, f, 1, g);
            lane_walk(fs, bytes, g);
            scans_after(fs, bytes, r, 12, 15, g, lane_body(p, b));
        } else {
            nothing(fs, bytes, d);
            scans_after(fs, bytes, r, 10, 15, d, Scan { steps: 2, ticks: 1, value: 0 });
        }
        return;
    }
    assert(k > 0) by { assert(p >> 0 == p) by (bit_vector); }
    let c = four_goes(fs, bytes, a);
    goes_on(fs, bytes, r, 5, a, 25, c);
    let w = four(p, b);
    if w != 0 { hit(fs, bytes, r, 30, 69, c, w, 4096); return; }
    let f = found(fs, bytes, c, w, 4096);
    let g = kept_by(fs, bytes, f, 2, 4, 6, 2);
    let h = repeat(fs, bytes, g, 97);
    goes_on(fs, bytes, r, 30, c, 1, f);
    goes_on(fs, bytes, r, 31, f, 4, g);
    goes_on(fs, bytes, r, 35, g, 1, h);
    let j = (k - 1) as nat;
    let (i, n) = ((4 * j) as u64, (4 * k) as u64);
    assert((p >> 4) >> i == p >> n) by (bit_vector) requires n == i + 4, n <= 48;
    shift_loop(fs, bytes, h, j);
    scans_after(fs, bytes, r, 36, 77, h, shift_scan(p >> 4, b, t, j));
}

/// The limit and the shifted words, PC 66 to 97.
proof fn masks_goes(fs: Seq<Function>, bytes: Seq<u8>, r: Plain) -> (q: Plain)
    requires zero_code(fs, r.id), r.pc == 66, r.x == Words::Empty, r.l.len() == 18,
        r.l[5] == r.l[1] ^ u64::MAX, r.l[9] == r.l[1] << 1, r.l[16] == r.l[1].wrapping_add(1),
    ensures ({
        let b = r.l[1];
        let low = b.wrapping_add(1) & (b ^ u64::MAX) < 32768;
        &&& goes(fs, bytes, r, if low { 31 } else { 28 }, q) && shifted_slots(q.l)
        &&& q == moved(r, 31, Words::Empty, q.l, if low { 51 } else { 49 })
        &&& q.l[1] == b && q.l[2] == r.l[2] && q.l[17] == limit(b)
    }),
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let b = r.l[1];
    let m = b ^ u64::MAX;
    let v = b.wrapping_add(1) & m;
    let w: u64 = if v < 32768 { 1 } else { 0 };
    let a = kept(fs, bytes, r, 16, 5, 7, 17);
    let c = binary_by(fs, bytes, a, 17, 32768, 11);
    let d = branch(fs, bytes, c, 77, w, e);
    goes_on(fs, bytes, r, 4, a, 3, c);
    goes_on(fs, bytes, r, 7, c, 1, d);
    let n: nat = if v < 32768 { 11 } else { 8 };
    let f = if v < 32768 {
        let d1 = literal(fs, bytes, d, 32768);
        let d2 = store(fs, bytes, d1, 17, 32768, e);
        let d3 = stepped(fs, bytes, d2);
        goes_on(fs, bytes, r, 8, d, 1, d1);
        goes_on(fs, bytes, r, 9, d1, 1, d2);
        goes_on(fs, bytes, r, 10, d2, 1, d3);
        d3
    } else { d };
    let g1 = kept_by(fs, bytes, f, 1, 2, 5, 10);
    let g2 = kept_by(fs, bytes, g1, 1, 3, 5, 11);
    let g3 = kept_by(fs, bytes, g2, 5, 1, 5, 12);
    let g4 = kept_by(fs, bytes, g3, 5, 2, 5, 13);
    let g5 = kept_by(fs, bytes, g4, 5, 3, 5, 14);
    goes_on(fs, bytes, r, n, f, 4, g1);
    goes_on(fs, bytes, r, n + 4, g1, 4, g2);
    goes_on(fs, bytes, r, n + 8, g2, 4, g3);
    goes_on(fs, bytes, r, n + 12, g3, 4, g4);
    goes_on(fs, bytes, r, n + 16, g4, 4, g5);
    g5
}

/// The words that hold from the start of the body on.
spec fn first_slots(l: Seq<u64>) -> bool {
    l.len() == 18 && l[5] == l[1] ^ u64::MAX && l[9] == l[1] << 1 && l[16] == l[1].wrapping_add(1)
}

/// The trials below the modulus, PC 61 on.
proof fn shift_walk(fs: Seq<Function>, bytes: Seq<u8>, r: Plain)
    requires zero_code(fs, r.id), r.pc == 61, r.x == Words::Empty, first_slots(r.l), r.rest is Above,
        r.l[2] < 0x8000_0000_0000_0000,
    ensures scans(fs, bytes, r, shift_body(r.l[2], r.l[1])),
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let (p, b) = (r.l[2], r.l[1]);
    let w: u64 = if p < 32768 { 1 } else { 0 };
    let a = binary_by(fs, bytes, r, 2, 32768, 11);
    let c = branch(fs, bytes, a, 66, w, e);
    goes_on(fs, bytes, r, 3, a, 1, c);
    if p < 32768 {
        let d = stepped(fs, bytes, c);
        goes_on(fs, bytes, r, 4, c, 1, d);
        lane_walk(fs, bytes, d);
        scans_after(fs, bytes, r, 5, 7, d, lane_body(p, b));
        return;
    }
    let d = masks_goes(fs, bytes, c);
    let low = b.wrapping_add(1) & (b ^ u64::MAX) < 32768;
    let n: nat = if low { 31 } else { 28 };
    goes_on(fs, bytes, r, 4, c, n, d);
    assert(p >> 48 < 32768) by (bit_vector) requires p < 0x8000_0000_0000_0000;
    shift_loop(fs, bytes, d, 12);
    scans_after(fs, bytes, r, 4 + n, if low { 58 } else { 56 }, d, shift_scan(p, b, limit(b), 12));
}

/// The first loop. The modulus is at least four and a trial has at most
/// 63 bits, so the trial falls below the modulus after 61 shifts.
proof fn reduce_loop(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, k: nat)
    requires zero_code(fs, r.id), r.pc == 34, r.x == Words::Empty, first_slots(r.l), r.rest is Above,
        r.l[2] < 0x8000_0000_0000_0000, k <= 61, r.l[4] >= 4, r.l[2] >> (k as u64) < 4,
    ensures scans(fs, bytes, r, reduce_scan(r.l[2], r.l[1], r.l[4], k)),
    decreases k,
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let (p, b, t) = (r.l[2], r.l[1], r.l[4]);
    let a = head_below(fs, bytes, r, 2, 4, 61);
    if p < t {
        shift_walk(fs, bytes, a);
        scans_after(fs, bytes, r, 6, 8, a, shift_body(p, b));
        return;
    }
    assert(k > 0) by { assert(p >> 0 == p) by (bit_vector); }
    let n = p % t;
    let m = b ^ u64::MAX;
    let b1 = load(fs, bytes, a, 2);
    let b2 = load(fs, bytes, b1, 4);
    let b3 = divide(fs, bytes, b2, 4, p, t, e);
    let b4 = store(fs, bytes, b3, 3, n, e);
    let b5 = load(fs, bytes, b4, 3);
    let b6 = binary_of(fs, bytes, b5, 3, 1, 1);
    let b7 = combine(fs, bytes, b6, 7, n, n.wrapping_sub(b), e);
    let b8 = with_local(fs, bytes, b7, n & n.wrapping_sub(b), e, 5, 7);
    goes_on(fs, bytes, r, 5, a, 1, b1);
    goes_on(fs, bytes, r, 6, b1, 1, b2);
    goes_on(fs, bytes, r, 7, b2, 1, b3);
    goes_on(fs, bytes, r, 8, b3, 1, b4);
    goes_on(fs, bytes, r, 9, b4, 1, b5);
    goes_on(fs, bytes, r, 10, b5, 3, b6);
    goes_on(fs, bytes, r, 13, b6, 1, b7);
    goes_on(fs, bytes, r, 14, b7, 2, b8);
    let w = zero_hit(n, b);
    if w != 0 { hit(fs, bytes, r, 16, 31, b8, w, 4096); return; }
    let f = found(fs, bytes, b8, w, 4096);
    let g = kept_by(fs, bytes, f, 2, 1, 6, 2);
    let h = repeat(fs, bytes, g, 34);
    goes_on(fs, bytes, r, 16, b8, 1, f);
    goes_on(fs, bytes, r, 17, f, 4, g);
    goes_on(fs, bytes, r, 21, g, 1, h);
    let j = (k - 1) as nat;
    let (i, s) = (j as u64, k as u64);
    assert((p >> 1) >> i == p >> s && p >> 1 <= p) by (bit_vector) requires s == i + 1, s <= 61;
    reduce_loop(fs, bytes, h, j);
    scans_after(fs, bytes, r, 22, 39, h, reduce_scan(p >> 1, b, t, j));
}

/// With b & (b + 1) != 0 the divisor is at least two. So the remainder is
/// never reached with a zero modulus, and there is no entry condition.
proof fn modulus_wide(b: u64)
    requires b & b.wrapping_add(1) != 0,
    ensures modulus(b) >= 4,
{
    let c = b.wrapping_add(1);
    if b >> 63 == 0 {
        assert(b < u64::MAX) by (bit_vector) requires b >> 63 == 0;
        assert(b << 1 >= 4) by (bit_vector) requires b & c != 0, c == add(b, 1), b >> 63 == 0;
    }
}

/// b 63 shr if 18446744073709551615 >twice else b2 >twice end, PC 20 to 30
proof fn modulus_goes(fs: Seq<Function>, bytes: Seq<u8>, r: Plain) -> (q: Plain)
    requires zero_code(fs, r.id), r.pc == 20, r.x == Words::Empty, r.l.len() == 18, r.l[9] == r.l[1] << 1,
    ensures goes(fs, bytes, r, 7, q), q == moved(r, 10, Words::Empty, r.l.update(4, modulus(r.l[1])), 9),
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let b = r.l[1];
    let a = binary_by(fs, bytes, r, 1, 63, 6);
    let c = branch(fs, bytes, a, 27, b >> 63, e);
    goes_on(fs, bytes, r, 3, a, 1, c);
    let d = if b >> 63 != 0 { literal(fs, bytes, c, u64::MAX) } else { load(fs, bytes, c, 9) };
    let f = store(fs, bytes, d, 4, modulus(b), e);
    let g = stepped(fs, bytes, f);
    goes_on(fs, bytes, r, 4, c, 1, d);
    goes_on(fs, bytes, r, 5, d, 1, f);
    goes_on(fs, bytes, r, 6, f, 1, g);
    g
}

proof fn zero_walk(fs: Seq<Function>, bytes: Seq<u8>, r: Plain)
    requires zero_code(fs, r.id), r.pc == 0, r.x == Words::Empty, r.l.len() == 18, r.rest is Above,
    ensures scans(fs, bytes, r, zero_body(r.l[0], r.l[1])),
{
    zero_listed(fs, r.id);
    let e = Words::Empty;
    let (a, b) = (r.l[0], r.l[1]);
    let c = b.wrapping_add(1);
    let a1 = kept_by(fs, bytes, r, 1, 1, 0, 16);
    let a2 = binary_of(fs, bytes, a1, 1, 16, 7);
    let a3 = branch(fs, bytes, a2, 9, b & c, e);
    goes_on(fs, bytes, r, 4, a1, 3, a2);
    goes_on(fs, bytes, r, 7, a2, 1, a3);
    if b & c == 0 {
        nothing(fs, bytes, a3);
        scans_after(fs, bytes, r, 8, 14, a3, Scan { steps: 2, ticks: 1, value: 0 });
        return;
    }
    let a4 = stepped(fs, bytes, a3);
    let a5 = kept_by(fs, bytes, a4, 1, u64::MAX, 9, 5);
    let a6 = kept_by(fs, bytes, a5, 1, 1, 5, 9);
    let a7 = modulus_goes(fs, bytes, a6);
    let a8 = kept_by(fs, bytes, a7, 0, 1, 6, 2);
    goes_on(fs, bytes, r, 8, a3, 1, a4);
    goes_on(fs, bytes, r, 9, a4, 4, a5);
    goes_on(fs, bytes, r, 13, a5, 4, a6);
    goes_on(fs, bytes, r, 17, a6, 7, a7);
    goes_on(fs, bytes, r, 24, a7, 4, a8);
    modulus_wide(b);
    let p = a >> 1;
    assert(p < 0x8000_0000_0000_0000 && p >> 61 < 4) by (bit_vector) requires p == a >> 1;
    reduce_loop(fs, bytes, a8, 61);
    scans_after(fs, bytes, r, 28, 44, a8, reduce_scan(p, b, modulus(b), 61));
}

/// clock_100 returns for every a and b.
pub(super) proof fn zero_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, p: Plain, x: Words, a: u64, b: u64)
    requires hard_code(fs, hard), p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(x)))),
        calls(fs, p, zero_id(fs, hard)),
    ensures stores(fs, bytes, p, x, zero_body(a, b).value, 1 + zero_body(a, b).steps, 2 + zero_body(a, b).ticks,
        p.h, 0),
{
    zero_facts(fs, hard);
    let id = zero_id(fs, hard);
    let l = seq![a, b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    zero_walk(fs, bytes, inner(p, id, x, 0, Words::Empty, l, 2));
    call_back(fs, bytes, p, x, a, b, id, l, zero_body(a, b));
}

// Bounds.

spec fn flag(v: u64) -> bool { v == 0 || v == 4096 }

proof fn lane_scan_most(x: u64, u: u64, m: u64, k: nat)
    ensures lane_scan(x, u, m, k).steps <= 6 + 19 * k, lane_scan(x, u, m, k).ticks <= 4 + 32 * k,
        flag(lane_scan(x, u, m, k).value),
    decreases k,
{
    if k > 0 { lane_scan_most(lane_next(x), u, m, (k - 1) as nat); }
}

proof fn lane_most(p: u64, b: u64)
    ensures lane_body(p, b).steps <= 102, lane_body(p, b).ticks <= 170, flag(lane_body(p, b).value),
{
    let d = (b & 32767).wrapping_mul(281479271743489);
    lane_scan_most(p.wrapping_mul(35185445863425) & 1152675210780966911, 9223512776490647552u64.wrapping_sub(d),
        d ^ u64::MAX, 4);
}

proof fn shift_scan_most(p: u64, b: u64, t: u64, k: nat)
    ensures shift_scan(p, b, t, k).steps <= 114 + 36 * k, shift_scan(p, b, t, k).ticks <= 185 + 77 * k,
        flag(shift_scan(p, b, t, k).value),
    decreases k,
{
    lane_most(p, b);
    if k > 0 { shift_scan_most(p >> 4, b, t, (k - 1) as nat); }
}

proof fn reduce_scan_most(p: u64, b: u64, t: u64, k: nat)
    ensures reduce_scan(p, b, t, k).steps <= 587 + 22 * k, reduce_scan(p, b, t, k).ticks <= 1175 + 39 * k,
        flag(reduce_scan(p, b, t, k).value),
    decreases k,
{
    lane_most(p, b);
    shift_scan_most(p, b, limit(b), 12);
    if k > 0 { reduce_scan_most(p >> 1, b, t, (k - 1) as nat); }
}

/// The counts above are exact. These bounds hold for all arguments.
pub(super) proof fn zero_most(a: u64, b: u64)
    ensures zero_body(a, b).steps <= 1957, zero_body(a, b).ticks <= 3598,
        zero_body(a, b).value == 0 || zero_body(a, b).value == 4096,
{
    reduce_scan_most(a >> 1, b, modulus(b), 61);
}
}
