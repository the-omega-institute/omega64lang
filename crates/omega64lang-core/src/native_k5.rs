// Verbatim specifications from omega64mm0 beb259655fe3ecd7259184fc938723ee43d8bd7c.
// crates/omega64mm0-core/src/proof.rs lines 6..13 and derivation.rs lines 40..209.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, Debug)]
pub struct Goal {
    pub op: u64,
    pub x: u64,
    pub y: u64,
    pub z: u64,
    pub out: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn arity(g: Goal, refs: u64) -> bool {
    let op = g.op;
    1 <= op <= 33 && refs < 8
    && (op == 19 ==> refs == 0 && g.x == 0)
    && (op <= 4 || op == 6 || 17 <= op <= 20 || op == 32 ==> refs < 2 && g.y == 0)
    && (op != 7 && op != 8 && op != 10 && op != 13 && op != 33 ==> refs < 4 && g.z == 0)
}

// A board is a predicate on all 64 positions, including every zero.
pub open spec fn at(g: Goal, i: u64) -> bool {
    let member = (g.out >> i) & 1 == 1;
    let input = (g.x >> i) & 1 != 0;
    let transposed = (8 * (i % 8) + i / 8) as u64;
    if g.op == 1 { member == (input && i / 8 == i % 8) }
    else if g.op == 2 { member == (input && i / 8 != i % 8) }
    else if g.op == 3 { member == ((g.x >> transposed) & 1 != 0) }
    else if g.op == 15 { member == ((i & g.x) == g.y) }
    else { member == (i % 4 != 3 && (i/2) % 4 != 3 && (i/4) % 4 != 3
                      && (i/8) % 4 != 3 && i/16 != 3) }
}

pub open spec fn board(g: Goal) -> bool {
    (g.op == 15 ==> g.x < 64 && g.y & !g.x == 0)
    && forall |i:u64| i < 64 ==> #[trigger] at(g,i)
}

pub open spec fn kept(g: Goal, i: u32) -> bool {
    let shift = (6*i) as u32;
    (g.out >> shift) % 64 == ((g.x >> shift) % 64) / 8 * 8
}

pub open spec fn projected(g: Goal) -> bool {
    g.out >> 60 == 0 && forall |i:u32| i < 10 ==> #[trigger] kept(g,i)
}

pub open spec fn digits(w: u64, base: u64, n: int, target: u64) -> int
    decreases n,
{
    if n <= 0 || base < 2 { 0 } else {
        (if w % base == target { 1int } else { 0int })
        + digits((w / base) as u64, base, n-1, target)
    }
}

pub open spec fn divisions(a: u64, b: u64) -> int
    decreases b,
{
    if b == 0 { 0 } else { 1 + divisions(b, (a % b) as u64) }
}

pub open spec fn lane(w: u64, i: u32) -> int {
    ((w >> ((10*i) as u32)) % 1024) as int
}

pub open spec fn legal(g: Goal, i: u32) -> bool {
    lane(g.x,i) <= 511 && lane(g.y,i) <= 511 && lane(g.z,i) <= 511
}

pub open spec fn lacks(g: Goal, i: u32) -> bool {
    lane(g.x,i) < lane(g.z,i)
}

pub open spec fn next_digit(g: Goal, i: u32) -> int {
    lane(g.x,i) - lane(g.z,i) + lane(g.y,i)
}

pub open spec fn updated(g: Goal, i: u32) -> bool {
    lane(g.out,i) == next_digit(g,i) && lane(g.out,i) <= 511
}

pub open spec fn lane_domain(g: Goal) -> bool {
    g.y < 0x1000000000000000 && g.z < 0x1000000000000000
    && (forall |i:u32| i<6 ==> #[trigger] legal(g,i))
    && ((exists |i:u32| i<6 && #[trigger] lacks(g,i))
        || (forall |i:u32| i<6 ==> #[trigger] next_digit(g,i) <= 511))
}

pub open spec fn lanes(g: Goal) -> bool {
    g.y < 0x1000000000000000 && g.z < 0x1000000000000000
    && (forall |i:u32| i<6 ==> #[trigger] legal(g,i))
    && if exists |i:u32| i<6 && #[trigger] lacks(g,i) {
        if g.op == 8 { g.out == 0 } else { g.out == g.x }
    } else if g.op == 8 {
        g.out == 1 && forall |i:u32| i<6 ==> #[trigger] next_digit(g,i) <= 511
    } else {
        g.out >> 60 == g.x >> 60 && forall |i:u32| i<6 ==> #[trigger] updated(g,i)
    }
}

pub open spec fn quotient_pair(g: Goal, q: u64, r: u64) -> bool {
    g.y > 0 && g.x == q * g.y + r
    && (if g.op <= 12 { g.x > 0 && 1 <= r <= g.y } else { r < g.y })
    && (if g.op == 11 || g.op == 30 { g.out == q } else { g.out == r })
}

pub open spec fn division(g: Goal) -> bool {
    exists |q:u64, r:u64| #[trigger] quotient_pair(g, q, r)
}

pub open spec fn signed(w: u64, i: u64) -> int {
    let low = ((w >> ((16*(3-i)) as u64)) % 65536) as int;
    if low >= 32768 { low - 65536 } else { low }
}

pub proof fn sign_extend(w: u64)
    ensures (w as i16) as int ==
        if w % 65536 >= 32768 { w % 65536 - 65536 } else { (w % 65536) as int },
{
    assert((w as i16) as int ==
        if w % 65536 >= 32768 { w % 65536 - 65536 } else { (w % 65536) as int }) by(bit_vector);
}

// Hamilton's table has a negative sign on the three squares and the
// anti-cyclic pairs. A left conjugation flips every non-scalar input.
pub open spec fn contribution(g: Goal, i: u64) -> int {
    let j = i ^ g.z;
    let v = signed(g.x,i) * signed(g.y,j);
    let reverse = i != 0 && j != 0 && (i == j || (i == 2 && j == 1)
        || (i == 3 && j == 2) || (i == 1 && j == 3));
    if reverse == (g.op != 33 && i != 0) { v } else { -v }
}

pub open spec fn partial(g: Goal, n: u64) -> int {
    (if n >= 1 { contribution(g,0) } else { 0int })
    + (if n >= 2 { contribution(g,1) } else { 0int })
    + (if n >= 3 { contribution(g,2) } else { 0int })
    + (if n >= 4 { contribution(g,3) } else { 0int })
}

pub open spec fn hamilton(g: Goal) -> bool {
    g.z < 4 && -4294967296 <= partial(g,4) <= 4294967296
    && partial(g,4) == (g.out as i64) as int
}

// K0's result relation for one observation, independent of the producer.
// Only the rule dispatcher unfolds it. Callers use the established relation.
#[verifier::opaque]
pub open spec fn meaning(g: Goal) -> bool {
    let x = g.x;
    let y = g.y;
    let z = g.z;
    let v = g.out;
    let modulus = 0x10000000000000000int;
    match g.op {
        1 | 2 | 3 | 15 | 19 => board(g),
        4 => v == digits(x,2,64,1),
        5 => y < 64 && v % 64 == y && v >> 60 == ((x >> 60) ^ 8)
            && (v >> 6) % 0x40000000000000 == x % 0x40000000000000,
        6 => v == digits(x,4,30,0),
        7 | 8 => lanes(g),
        9 | 10 | 33 => hamilton(g),
        11 | 12 | 30 | 31 => division(g),
        13 => v < 60 && (v % 3, v % 4, v % 5) == (x,y,z),
        14 => y > 0 && v == divisions(x,y),
        16 => x < 8 && y < 8 && v < 64 && v % 8 == x && v / 8 == (x ^ y),
        17 => x < 64 && v == digits((x / 8) as u64,2,3,1),
        18 => x < 64 && v / 8 == x / 8 && v % 8 == ((x % 8) ^ (x / 8)),
        20 => projected(g),
        21 | 25 => v == (x & y),
        22 => v == (x + y) % modulus,
        23 => v == (x * y) % modulus,
        24 => v == (x - y) % modulus,
        26 => v == (x | y),
        27 => v == (x ^ y),
        28 => y < 64 && v == (x << y),
        29 => y < 64 && v == (x >> y),
        32 => v == (0int - x) % modulus,
        _ => false,
    }
}
}
