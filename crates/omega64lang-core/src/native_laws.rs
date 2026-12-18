use crate::division_proof::*;
use crate::native_k5::{self as k5, Goal};
use crate::native_proof::*;
use vstd::arithmetic::div_mod::*;
use vstd::bits::nat_count_ones;
use vstd::prelude::*;

verus! {

pub open spec fn machine_arity(op: u64) -> u64 {
    if op == 19 { 0 }
    else if 1 <= op <= 4 || op == 6 || 17 <= op <= 18 || op == 20 || op == 32 { 1 }
    else if 7 <= op <= 8 || op == 10 || op == 13 || op == 33 { 3 }
    else { 2 }
}

pub open spec fn domain(op: u64, x: u64, y: u64, z: u64) -> bool {
    k5::arity(Goal {op,x,y,z,out:0},0) && match op {
        5 | 28 | 29 => y < 64,
        7 | 8 => k5::lane_domain(Goal {op,x,y,z,out:0}),
        10 | 33 => z < 4,
        11 | 12 | 30 | 31 => division_domain(op,x,y,z),
        13 => x < 3 && y < 4 && z < 5,
        14 => y > 0,
        15 => x < 64 && y < 64 && y & !x == 0,
        16 => x < 8 && y < 8,
        17 | 18 => x < 64,
        _ => true,
    }
}

pub(crate) open spec fn division_value(op:u64,x:u64,y:u64) -> int {
    if op == 11 || op == 30 { division_quotient(op,x,y) } else { division_remainder(op,x,y) }
}

pub(super) proof fn plane_subset(x:u64, y:u64)
    ensures (x & y == y) == (y & !x == 0),
{
    assert((x & y == y) == (y & !x == 0)) by(bit_vector);
}

pub open spec fn guard() -> u64 { 0x0802008020080200 }
pub(super) open spec fn head() -> u64 { 0xf000000000000000 }
pub open spec fn guarded(x: u64, z: u64) -> u64 { (x | guard()).wrapping_sub(z) }
pub open spec fn packed_next(x: u64, y: u64, z: u64) -> u64 {
    (guarded(x,z) & 0xf7fdff7fdff7fdffu64).wrapping_add(y)
}
pub open spec fn bad_lane_bits(x: u64, y: u64, z: u64) -> bool {
    (x & guard()) | ((y | z) & 0xf802008020080200u64) != 0
}
pub open spec fn misses(x: u64, z: u64) -> bool { guarded(x,z) & guard() != guard() }

proof fn guard_bit(w: u64, i:u32)
    requires i < 6,
    ensures
        k5::lane(w,i) < 512 <==> k5::lane(w & guard(),i) == 0,
        k5::lane(w,i) < 512 <==> ((w >> (10*i) as u32) & 512) == 0,
{
    assert((((w >> (10*i) as u32) % 1024) < 512)
        == (((w & 0x0802008020080200u64) >> (10*i) as u32) % 1024 == 0))
        by(bit_vector) requires i<6;
    assert((((w >> (10*i) as u32) % 1024) < 512)
        == (((w >> (10*i) as u32) & 512) == 0)) by(bit_vector);
}

proof fn all_guard_clear(w: u64)
    ensures w & guard() == 0 <==> (forall |i:u32| i<6 ==> #[trigger] k5::lane(w,i)<512),
{
    if w & guard() == 0 {
        assert forall |i:u32| i<6 implies #[trigger] k5::lane(w,i)<512 by {
            guard_bit(w,i);
            assert(k5::lane(0,i) == 0) by(bit_vector);
        };
    } else if forall |i:u32| i<6 ==> #[trigger] k5::lane(w,i)<512 {
        guard_bit(w,0);
        guard_bit(w,1);
        guard_bit(w,2);
        guard_bit(w,3);
        guard_bit(w,4);
        guard_bit(w,5);
        assert(k5::lane(w,0)<512 && k5::lane(w,1)<512 && k5::lane(w,2)<512 &&
            k5::lane(w,3)<512 && k5::lane(w,4)<512 && k5::lane(w,5)<512);
        assert(((w >> (10*0u32) as u32)&512 == 0) && ((w >> (10*1u32) as u32)&512 == 0) && ((w >> (10*2u32) as u32)&512 == 0)
            && ((w >> (10*3u32) as u32)&512 == 0) && ((w >> (10*4u32) as u32)&512 == 0) && ((w >> (10*5u32) as u32)&512 == 0));
        assert(w & 0x0802008020080200u64 == 0) by(bit_vector)
            requires ((w >> (10*0u32) as u32)&512 == 0), ((w >> (10*1u32) as u32)&512 == 0),
                ((w >> (10*2u32) as u32)&512 == 0), ((w >> (10*3u32) as u32)&512 == 0),
                ((w >> (10*4u32) as u32)&512 == 0), ((w >> (10*5u32) as u32)&512 == 0);
    }
}

proof fn all_guard_set(w: u64)
    ensures w & guard() == guard() <==> (forall |i:u32| i<6 ==> #[trigger] k5::lane(w,i)>=512),
{
    let inv = !w;
    all_guard_clear(inv);
    assert((w & 0x0802008020080200u64 == 0x0802008020080200u64)
        == (inv & 0x0802008020080200u64 == 0)) by(bit_vector) requires inv == !w;
    assert forall |i:u32| i<6 implies #[trigger] k5::lane(inv,i) == 1023 - #[trigger] k5::lane(w,i) by {
        assert(((inv >> (10*i) as u32) % 1024) == (1023u64 - ((w >> (10*i) as u32) % 1024)) as u64)
            by(bit_vector) requires i<6, inv == !w;
    };
    if w & guard() == guard() {
        assert forall |i:u32| i<6 implies #[trigger] k5::lane(w,i)>=512 by {
            assert(k5::lane(inv,i)<512);
        };
    } else if forall |i:u32| i<6 ==> #[trigger] k5::lane(w,i)>=512 {
        assert forall |i:u32| i<6 implies #[trigger] k5::lane(inv,i)<512 by {
            assert(k5::lane(w,i)>=512);
        };
    }
}

proof fn guard_sub(x:u64,z:u64)
    requires (x & guard()) == 0, (z & (head() | guard())) == 0,
    ensures
        guarded(x,z) >> 60u64 == x >> 60u64,
        forall |i:u32| i < 6 ==> #[trigger] k5::lane(guarded(x,z),i) == 512 + k5::lane(x,i) - k5::lane(z,i),
{
    assert(head() | guard() == 0xf802008020080200u64) by(bit_vector);
    assert(z & 0x0802008020080200u64 == 0) by(bit_vector) requires z & 0xf802008020080200u64 == 0;
    let xg = x | guard();
    assert(xg >= z) by(bit_vector) requires xg == x | 0x0802008020080200u64,
        z & 0xf802008020080200u64 == 0;
    let d = guarded(x,z);
    vstd::arithmetic::div_mod::lemma_small_mod((xg-z) as nat, 0x10000000000000000nat);
    assert(d == (xg-z) as u64);
    assert(d >> 60u64 == x >> 60u64) by(bit_vector)
        requires d == ((x | 0x0802008020080200u64)-z) as u64,
            z & 0xf802008020080200u64 == 0;
    all_guard_clear(z);
    assert(z & guard() == 0);
    assert(head() | guard() == 0xf802008020080200u64) by(bit_vector);
    assert forall |i:u32| i<6 implies #[trigger] k5::lane(d,i) == 512 + k5::lane(x,i)-k5::lane(z,i) by {
        let sh = (10*i) as u32;
        let a = (x >> sh)%1024;
        let b = (z >> sh)%1024;
        assert(k5::lane(z,i) < 512);
        assert(((d >> sh) % 1024) == ((512+a-b) as u64)) by(bit_vector)
            requires i<6, sh == (10*i) as u32,
                a == (x >> sh)%1024, b == (z >> sh)%1024,
                d == ((x | 0x0802008020080200u64)-z) as u64,
                x & 0x0802008020080200u64 == 0, z & 0xf802008020080200u64 == 0;
    };
}

proof fn guard_add(m:u64,y:u64,d:u64)
    requires m == d & 0xf7fdff7fdff7fdffu64, y & 0xf802008020080200u64 == 0,
    ensures
        m.wrapping_add(y) >> 60u64 == d >> 60u64,
        forall |i:u32| i<6 ==> #[trigger] k5::lane(m.wrapping_add(y),i) == k5::lane(m,i)+ k5::lane(y,i),
        forall |i:u32| i<6 && #[trigger] k5::lane(d,i)>=512 ==> k5::lane(m,i) == k5::lane(d,i)-512,
{
    assert(m & 0x0802008020080200u64 == 0) by(bit_vector) requires m == d & 0xf7fdff7fdff7fdffu64;
    assert(m as u128 + y as u128 <= u64::MAX as u128) by(bit_vector)
        requires m & 0x0802008020080200u64 == 0, y & 0xf802008020080200u64 == 0;
    vstd::arithmetic::div_mod::lemma_small_mod((m as int+y as int) as nat, 0x10000000000000000nat);
    let p = m.wrapping_add(y);
    assert(p >> 60u64 == d >> 60u64) by(bit_vector)
        requires p == (m+y) as u64, m == d & 0xf7fdff7fdff7fdffu64, y & 0xf802008020080200u64 == 0;
    assert forall |i:u32| i<6 implies #[trigger] k5::lane(p,i) == k5::lane(m,i)+k5::lane(y,i) by {
        let sh = (10*i) as u32;
        assert(((p >> sh) % 1024) == (((m >> sh)%1024 + (y >> sh)%1024) as u64)) by(bit_vector)
            requires i<6, sh == (10*i) as u32, p == (m+y) as u64,
                m & 0x0802008020080200u64 == 0, y & 0xf802008020080200u64 == 0;
    };
    assert forall |i:u32| i<6 && #[trigger] k5::lane(d,i)>=512 implies k5::lane(m,i) == k5::lane(d,i)-512 by {
        let sh = (10*i) as u32;
        assert(((m >> sh) % 1024) == (((d >> sh)%1024 - 512) as u64)) by(bit_vector)
            requires i<6, sh == (10*i) as u32, m == d & 0xf7fdff7fdff7fdffu64, (d >> sh)%1024 >= 512;
    };
}

pub(super) proof fn lane_equivalence(g: Goal)
    requires g.op == 7 || g.op == 8,
    ensures
        (transition_word(0,g.x,g.y,g.z) == 1) == k5::lane_domain(g),
        k5::lane_domain(g) && g.out == transition_word(g.op,g.x,g.y,g.z) ==> k5::lanes(g),
{
    let x = g.x;
    let y = g.y;
    let z = g.z;
    all_guard_clear(x);
    all_guard_clear(y);
    all_guard_clear(z);
    assert(head() | guard() == 0xf802008020080200u64) by(bit_vector);
    assert(!bad_lane_bits(x,y,z) == (x & guard() == 0 &&
        y & (head()|guard()) == 0 && z & (head()|guard()) == 0)) by(bit_vector);
    assert((y & 0xf802008020080200u64 == 0) == (y & 0x0802008020080200u64 == 0 && y < 0x1000000000000000u64)) by(bit_vector);
    assert((z & 0xf802008020080200u64 == 0) == (z & 0x0802008020080200u64 == 0 && z < 0x1000000000000000u64)) by(bit_vector);
    assert(!bad_lane_bits(x,y,z) ==
        (y < 0x1000000000000000 && z < 0x1000000000000000 && forall |i:u32| i<6 ==> #[trigger] k5::legal(g,i))) by {
        if !bad_lane_bits(x,y,z) {
            assert(y & guard() == 0 && z & guard() == 0);
            assert forall |i:u32| i<6 implies #[trigger] k5::legal(g,i) by {
                assert(k5::lane(x,i)<512 && k5::lane(y,i)<512 && k5::lane(z,i)<512);
            };
        } else if y < 0x1000000000000000 && z < 0x1000000000000000 && forall |i:u32| i<6 ==> #[trigger] k5::legal(g,i) {
            assert forall |i:u32| i<6 implies #[trigger] k5::lane(x,i)<512 by { assert(k5::legal(g,i)); };
            assert forall |i:u32| i<6 implies #[trigger] k5::lane(y,i)<512 by { assert(k5::legal(g,i)); };
            assert forall |i:u32| i<6 implies #[trigger] k5::lane(z,i)<512 by { assert(k5::legal(g,i)); };
        }
    }
    if !bad_lane_bits(x,y,z) {
        assert(y & 0xf802008020080200u64 == 0 && z & 0xf802008020080200u64 == 0);
        let d = guarded(x,z);
        guard_sub(x,z);
        all_guard_set(d);
        assert forall |i:u32| i<6 implies (#[trigger] k5::lacks(g,i) == (#[trigger] k5::lane(d,i)<512)) by {
            assert(k5::lane(d,i) == 512 + k5::lane(x,i) - k5::lane(z,i));
        };
        if misses(x,z) {
            let i = choose |i:u32| i<6 && k5::lane(d,i)<512;
            assert(k5::lacks(g,i));
        } else if exists |i:u32| i<6 && #[trigger] k5::lacks(g,i) {
            let i = choose |i:u32| i<6 && k5::lacks(g,i);
            assert(k5::lane(d,i)>=512);
            assert(!k5::lacks(g,i));
        }
        assert(misses(x,z) == (exists |i:u32| i<6 && #[trigger] k5::lacks(g,i)));
        if !misses(x,z) {
            let mask = d & 0xf7fdff7fdff7fdffu64;
            let p = packed_next(x,y,z);
            guard_add(mask,y,d);
            all_guard_clear(p);
            assert forall |i:u32| i<6 implies #[trigger] k5::lane(p,i) == #[trigger] k5::next_digit(g,i) by {
                assert(k5::lane(d,i)>=512);
                assert(k5::lane(mask,i) == k5::lane(d,i)-512);
                assert(k5::lane(d,i) == 512 + k5::lane(x,i) - k5::lane(z,i));
            };
            if p & guard() == 0 {
                assert forall |i:u32| i<6 implies #[trigger] k5::next_digit(g,i)<=511 by {
                    assert(k5::lane(p,i)<512);
                };
            } else {
                let i = choose |i:u32| i<6 && k5::lane(p,i)>=512;
                assert(k5::next_digit(g,i)>511);
            }
            assert((p & guard() == 0) == (forall |i:u32| i<6 ==> #[trigger] k5::next_digit(g,i)<=511));
            if p & guard() == 0 && g.op == 7 && g.out == p {
                assert forall |i:u32| i<6 implies #[trigger] k5::updated(g,i) by {
                    assert(k5::lane(p,i)<512 && k5::lane(p,i) == k5::next_digit(g,i));
                };
            }
        }
    }
}

pub(super) proof fn finish_lanes(g: Goal)
    requires g.op == 7 || g.op == 8, g.out == transition_word(g.op,g.x,g.y,g.z),
    ensures !domain(g.op,g.x,g.y,g.z) ==> g.out == 0,
        domain(g.op,g.x,g.y,g.z) ==> k5::meaning(g),
{
    lane_equivalence(g);
    assert(k5::arity(g,0) && k5::arity(Goal {out:0,..g},0));
    lane_equivalence(Goal {out:0,..g});
    assert(g.out != 0 ==> transition_word(0,g.x,g.y,g.z) == 1);
    reveal(k5::meaning);
}

pub(super) proof fn finish_division(g: Goal)
    requires division_domain(g.op,g.x,g.y,g.z),
        g.out as int == division_value(g.op,g.x,g.y),
    ensures k5::meaning(g),
{
    canonical_division_pair(g.op,g.x,g.y,g.z);
    let q = division_quotient(g.op,g.x,g.y) as u64;
    let r = division_remainder(g.op,g.x,g.y) as u64;
    assert(k5::quotient_pair(g,q,r));
    reveal(k5::meaning);
}

proof fn euclidean(x: u64,y:u64)
    ensures division_steps(x as int,y as int) as int == k5::divisions(x,y),
    decreases y,
{
    if y > 0 {
        euclidean(y, (x%y) as u64);
    }
}

pub(super) proof fn finish_tick(g: Goal)
    requires g.op == 14, g.y > 0, g.out as nat == division_steps(g.x as int,g.y as int),
    ensures k5::meaning(g),
{
    euclidean(g.x,g.y);
    reveal(k5::meaning);
}

pub(super) proof fn finish_fields(g: Goal)
    requires domain(g.op,g.x,g.y,g.z),
        match g.op {
            5 => g.out == (((g.x & head()) ^ 0x8000000000000000) | ((g.x & 0x003fffffffffffffu64) << 6u32) | g.y),
            13 => g.out as int == (40*g.x as int + 45*g.y as int + 36*g.z as int) % 60,
            16 => g.out == (g.x | ((g.x ^ g.y) << 3u32)),
            18 => g.out == (g.x ^ (g.x >> 3u32)),
            20 => g.out == (g.x & 0x0e38e38e38e38e38),
            _ => false,
        },
    ensures k5::meaning(g),
{
    reveal(k5::meaning);
    let x = g.x;
    let y = g.y;
    let v = g.out;
    match g.op {
        5 => {
            assert(v % 64 == y && v >> 60u64 == ((x >> 60u64) ^ 8)
                && (v >> 6u64) % 0x40000000000000 == x % 0x40000000000000) by(bit_vector)
                requires y<64, v == (((x & 0xf000000000000000u64) ^ 0x8000000000000000u64) |
                    ((x & 0x003fffffffffffffu64) << 6u32) | y);
        },
        16 => {
            assert(v < 64 && v % 8 == x && v / 8 == (x ^ y)) by(bit_vector)
                requires x<8, y<8, v == (x | ((x ^ y) << 3u32));
        },
        18 => {
            assert(v / 8 == x / 8 && v % 8 == ((x % 8) ^ (x / 8))) by(bit_vector)
                requires x<64, v == x ^ (x >> 3u32);
        },
        20 => {
            assert(v >> 60u64 == 0) by(bit_vector) requires v == x & 0x0e38e38e38e38e38;
            assert forall |i:u32| i<10 implies #[trigger] k5::kept(g,i) by {
                assert(((v >> ((6*i) as u32)) % 64) == ((x >> ((6*i) as u32)) % 64)/8*8) by(bit_vector)
                    requires i<10, v == x & 0x0e38e38e38e38e38;
            };
        },
        _ => {},
    }
}
pub(super) open spec fn eyes_mask(w:u64) -> u64 { (w | (w >> 1u32)) & 0x0555555555555555 }

proof fn pop_step(w: u64)
    ensures nat_count_ones(w as nat) as int == w%2 + nat_count_ones((w/2) as nat) as int
{
    reveal(nat_count_ones);
}

proof fn digits_eyes(w: u64, n: u64)
    requires n <= 30, w < (1u64 << (2*n) as u64),
    ensures n - nat_count_ones(eyes_mask(w) as nat) as int == k5::digits(w,4,n as int,0),
        0 <= k5::digits(w,4,n as int,0) <= n,
    decreases n,
{
    if n == 0 {
        assert(w == 0) by(bit_vector) requires n == 0, w < (1u64 << (2*n) as u64);
        assert(eyes_mask(w) == 0) by(bit_vector) requires w == 0;
    } else {
        assert(w/4 < (1u64 << (2*(n-1)) as u64)) by(bit_vector)
            requires n > 0, n <= 30, w < (1u64 << (2*n) as u64);
        digits_eyes(w/4, (n-1) as u64);
        assert(w < 0x1000000000000000) by(bit_vector) requires n<=30, w < (1u64 << (2*n) as u64);
        let mask = eyes_mask(w);
        let next = eyes_mask(w/4);
        assert(mask%2 == if w%4 != 0 {1u64} else {0u64}) by(bit_vector)
            requires mask == (w | (w>>1u32)) & 0x0555555555555555;
        assert((mask/2)%2 == 0 && (mask/2)/2 == next) by(bit_vector)
            requires mask == (w | (w>>1u32)) & 0x0555555555555555,
                next == ((w/4) | ((w/4)>>1u32)) & 0x0555555555555555,
                w < 0x1000000000000000;
        pop_step(mask);
        pop_step(mask/2);
        assert(nat_count_ones(mask as nat) as int == (if w%4 != 0 {1int} else {0int}) + nat_count_ones(next as nat) as int);
        reveal_with_fuel(k5::digits,2);
        assert(k5::digits(w,4,n as int,0) == (if w%4 == 0 {1int} else {0int}) + k5::digits(w/4,4,n-1,0));
        assert(n-1-nat_count_ones(next as nat) as int == k5::digits(w/4,4,n-1,0));
    }
}

proof fn digits_eyes_mask(w: u64,n: u64)
    requires n <= 30,
    ensures k5::digits(w,4,n as int,0) == k5::digits(w & ((1u64 << ((2*n) as u64))-1) as u64,4,n as int,0),
    decreases n,
{
    if n != 0 {
        let m = ((1u64 << ((2*n) as u64))-1) as u64;
        let next = ((1u64 << ((2*(n-1)) as u64))-1) as u64;
        assert((w&m)%4 == w%4 && (w&m)/4 == (w/4)&next) by(bit_vector)
            requires 0<n<=30, m == ((1u64 << ((2*n) as u64))-1) as u64,
                next == ((1u64 << ((2*(n-1)) as u64))-1) as u64;
        digits_eyes_mask(w/4,(n-1) as u64);
    }
}

proof fn eyes_result(w: u64,v:u64)
    requires v as int == 30 - nat_count_ones(eyes_mask(w) as nat) as int,
    ensures v == k5::digits(w,4,30,0),
{
    let low = w & 0x0fffffffffffffffu64;
    assert(low < 0x1000000000000000) by(bit_vector) requires low == w & 0x0fffffffffffffff;
    assert(eyes_mask(w) == eyes_mask(low)) by(bit_vector)
        requires low == w & 0x0fffffffffffffff;
    assert((1u64 << 60u64) == 0x1000000000000000u64) by(compute_only);
    assert(((1u64 << 60u64)-1) as u64 == 0x0fffffffffffffffu64) by(compute_only);
    digits_eyes(low,30);
    digits_eyes_mask(w,30);
}
proof fn digits_binary(w: u64, n: u64)
    requires n <= 64, n == 64 || w < (1u64 << n),
    ensures nat_count_ones(w as nat) as int == k5::digits(w,2,n as int,1),
    decreases n,
{
    if n == 0 {
        assert(w == 0) by(bit_vector) requires n == 0, w < (1u64 << n);
    } else {
        assert(w/2 < (1u64 << (n-1) as u64)) by(bit_vector)
            requires n > 0, n <= 64, n == 64 || w < (1u64 << n);
        digits_binary(w/2, (n-1) as u64);
        if w == 0 {
            assert(k5::digits(w,2,n as int,1) == k5::digits(w,2,n-1,1));
        } else {
            assert((w%2 == 1) == (w%2 != 0));
        }
    }
}

pub(super) proof fn finish_counts(g: Goal)
    requires domain(g.op,g.x,g.y,g.z),
        match g.op {
            4 => g.out as nat == nat_count_ones(g.x as nat),
            6 => g.out as int == 30 - nat_count_ones(eyes_mask(g.x) as nat) as int,
            17 => g.out as nat == nat_count_ones((g.x >> 3u32) as nat),
            _ => false,
        },
    ensures k5::meaning(g),
{
    reveal(k5::meaning);
    if g.op == 4 {
        digits_binary(g.x,64);
    } else if g.op == 6 {
        eyes_result(g.x,g.out);
    } else {
        let x = g.x;
        let high = x >> 3u32;
        assert(high < (1u64 << 3u64) && high == x/8) by(bit_vector) requires x<64, high == x>>3u32;
        digits_binary(high,3);
    }
}

spec fn bit(w: u64, i: u64) -> bool { (w >> i) & 1 == 1 }

proof fn prefix_bit(op:u64,x:u64,y:u64,len:nat,i:u64)
    requires len <= 64, i < 64,
    ensures bit(board_prefix(op,x,y,len),i) == (i < len && selected_position(op,x,y,i) == 1),
    decreases len,
{
    if len > 0 {
        let end = (len-1) as u64;
        prefix_bit(op,x,y,(len-1) as nat,i);
        let previous = board_prefix(op,x,y,(len-1) as nat);
        let selected = selected_position(op,x,y,end);
        let next = previous | word_left(selected,end);
        assert(bit(next,i) == (bit(previous,i) || (i == end && selected == 1))) by(bit_vector)
            requires end<64, i<64, selected<=1, next == previous | (selected << (end as u32));
    } else {
        assert(!bit(0,i)) by(bit_vector);
    }
}

pub(super) proof fn no11_address(i: u64)
    requires i < 64,
    ensures (i & (i << 1u32) == 0) == (i % 4 != 3 && (i/2) % 4 != 3
        && (i/4) % 4 != 3 && (i/8) % 4 != 3 && i/16 != 3),
{
    assert((i & (i << 1u32) == 0) == (i % 4 != 3 && (i/2) % 4 != 3
        && (i/4) % 4 != 3 && (i/8) % 4 != 3 && i/16 != 3)) by(bit_vector)
            requires i < 64;
}

pub(super) proof fn finish_board(g: Goal)
    requires domain(g.op,g.x,g.y,g.z),
        match g.op {
            1 => g.out == g.x & 0x8040201008040201,
            2 => g.out == g.x & 0x7fbfdfeff7fbfdfe,
            3 => g.out == transpose_board(g.x),
            15 | 19 => g.out == board_prefix(g.op,g.x,g.y,64),
            _ => false,
        },
    ensures k5::meaning(g),
{
    reveal(k5::meaning);
    let x = g.x;
    let v = g.out;
    assert forall |i:u64| i<64 implies #[trigger] k5::at(g,i) by {
        assert(((x >> i) & 1 == 1) == ((x >> i) & 1 != 0)) by(bit_vector);
        if g.op == 1 {
            assert(bit(v,i) == (bit(x,i) && i / 8 == i % 8)) by(bit_vector)
                requires i<64, v == x & 0x8040201008040201;
            assert(k5::at(g,i));
        } else if g.op == 2 {
            assert(bit(v,i) == (bit(x,i) && i / 8 != i % 8)) by(bit_vector)
                requires i<64, v == x & 0x7fbfdfeff7fbfdfe;
            assert(k5::at(g,i));
        } else if g.op == 3 {
            assert(bit(v,i) == bit(x,(8*(i%8) + i/8) as u64)) by(bit_vector)
                requires i<64, v == transpose_board(x);
            let j = (8*(i%8) + i/8) as u64;
            assert(((x >> j) & 1 == 1) == ((x >> j) & 1 != 0)) by(bit_vector);
            assert(k5::at(g,i));
        } else {
            prefix_bit(g.op,x,g.y,64,i);
            if g.op == 15 {
                assert((x & i) == (i & x)) by(bit_vector);
                assert(k5::at(g,i));
            } else {
                no11_address(i);
                assert(k5::at(g,i));
            }
        }
    };
}

spec fn modulus() -> int { 0x10000000000000000 }
spec fn word(value: int) -> u64 { (value % modulus()) as u64 }
pub(super) open spec fn conjugate(op:u64) -> u64 { if op == 33 {0} else {1} }

proof fn signed_word(w: u64, i: u64)
    requires i < 4,
    ensures lane_word(w,i) == word(k5::signed(w,i)), -32768 <= k5::signed(w,i) <= 32767,
{
    let shift = ((3-i)*16) as u64;
    let low = (w >> shift) % 65536;
    assert(low == ((w >> shift) & 65535u64)) by(bit_vector) requires low == (w >> shift) % 65536;
    assert(word_right(w,shift) == w >> shift) by(bit_vector) requires shift < 64;
    if low < 32768 {
        lemma_small_mod(low as nat,modulus() as nat);
    } else {
        lemma_fundamental_div_mod_converse(low as int-65536,modulus(),-1,low as int-65536+modulus());
    }
}

proof fn add_words(x: int, y: int)
    ensures word(x).wrapping_add(word(y)) == word(x+y),
        word(x).wrapping_sub(word(y)) == word(x-y),
{
    let m = modulus();
    lemma_mod_adds(x,y,m);
    lemma_mod_adds(x,-y,m);
    lemma_mod_adds(y,-y,m);
    lemma_mod_adds(word(x) as int,-(word(y) as int),m);
    lemma_mod_adds(y,-(word(y) as int),m);
}

proof fn multiply_words(a: int, b: int)
    ensures word(a).wrapping_mul(word(b)) == word(a*b),
{
    lemma_mul_mod_noop_general(a,b,modulus());
}

proof fn component_term(g: Goal, i: u64, prefix: int)
    requires i < 4, g.z < 4,
    ensures
        -1073741824 <= k5::contribution(g,i) <= 1073741824,
        ({
            let j = i ^ g.z;
            let negative = if negative_basis_product(i,j) { 1u64 } else { 0u64 };
            let flip = if i != 0 { conjugate(g.op) & 1 } else { 0u64 };
            let term = lane_word(g.x,i).wrapping_mul(lane_word(g.y,j));
            word(prefix + k5::contribution(g,i)) ==
                if negative != flip { word(prefix).wrapping_sub(term) }
                else { word(prefix).wrapping_add(term) }
        }),
{
    let k = g.z;
    let j = i ^ k;
    assert(j < 4) by(bit_vector) requires i<4, k<4, j == i^k;
    signed_word(g.x,i);
    signed_word(g.y,j);
    let a = k5::signed(g.x,i);
    let b = k5::signed(g.y,j);
    assert(-1073741824 <= a*b <= 1073741824) by(nonlinear_arith)
        requires -32768<=a<=32767, -32768<=b<=32767;
    assert(negative_basis_product(i,j) == (i != 0 && j != 0 && (i == j || (i == 2 && j == 1)
        || (i == 3 && j == 2) || (i == 1 && j == 3))));
    let c = conjugate(g.op);
    assert(c & 1 == c) by(bit_vector) requires c <= 1;
    multiply_words(a,b);
    add_words(prefix,a*b);
}

proof fn encoded_component(g: Goal,n: nat)
    requires n <= 4, g.z < 4,
    ensures component_prefix(g.x,g.y,g.z,conjugate(g.op),n) == word(k5::partial(g,n as u64)),
        -1073741824*n <= k5::partial(g,n as u64) <= 1073741824*n,
    decreases n,
{
    if n > 0 {
        let i = (n-1) as u64;
        encoded_component(g,(n-1) as nat);
        let partial = k5::partial(g,i);
        component_term(g,i,partial);
        assert(k5::partial(g,n as u64) == partial + k5::contribution(g,i));
    }
}

proof fn decode_signed(n: int)
    requires -4294967296 <= n <= 4294967296,
    ensures (word(n) as i64) as int == n,
{
    if n >= 0 {
        lemma_small_mod(n as nat,modulus() as nat);
        let w = word(n);
        assert((w as i64) as int == w as int) by(bit_vector) requires w <= i64::MAX as u64;
    } else {
        lemma_fundamental_div_mod_converse(n,modulus(),-1,n+modulus());
        let w = word(n);
        assert((w as i64) as i128 == w as i128 - 0x10000000000000000i128) by(bit_vector)
            requires w > i64::MAX as u64;
    }
}

pub(super) proof fn finish_component(g: Goal)
    requires g.op == 9 || g.op == 10 || g.op == 33, g.z < 4,
        g.out == component_prefix(g.x,g.y,g.z,conjugate(g.op),4),
    ensures k5::meaning(g),
{
    encoded_component(g,4);
    decode_signed(k5::partial(g,4));
    reveal(k5::meaning);
}

pub(super) proof fn finish_component_sum(g: Goal)
    requires g.op == 9 || g.op == 10 || g.op == 33, g.z < 4,
        (g.out as i64) as int == k5::partial(g,4),
    ensures k5::meaning(g),
{
    encoded_component(g,4);
    reveal(k5::meaning);
}

pub(super) proof fn finish_word(g: Goal)
    requires domain(g.op,g.x,g.y,g.z),
        match g.op {
            21 | 25 => g.out == (g.x & g.y),
            22 => g.out == g.x.wrapping_add(g.y),
            23 => g.out == g.x.wrapping_mul(g.y),
            24 => g.out == g.x.wrapping_sub(g.y),
            26 => g.out == (g.x | g.y),
            27 => g.out == (g.x ^ g.y),
            28 => g.out == word_left(g.x,g.y),
            29 => g.out == word_right(g.x,g.y),
            32 => g.out == 0u64.wrapping_sub(g.x),
            _ => false,
        },
    ensures k5::meaning(g),
{
    reveal(k5::meaning);
    let x = g.x;
    let y = g.y;
    if g.op == 28 {
        assert(x << (y as u32) == x << y) by(bit_vector) requires y<64;
    } else if g.op == 29 {
        assert(x >> (y as u32) == x >> y) by(bit_vector) requires y<64;
    }
}
}
