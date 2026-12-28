#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::division_proof::*;
use crate::native_k5::Goal;
#[cfg(verus_keep_ghost)]
use crate::native_k5;
#[cfg(verus_keep_ghost)]
use crate::native_laws::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_mod_bound;
#[cfg(verus_keep_ghost)]
use vstd::bits::{lemma_nat_count_ones_bound, lemma_unsigned_int_max_is_pow2_minus_1, nat_count_ones};

// Keep snapshots in the surrounding ghost scope while ordinary proof blocks
// still use the standard Verus macro.
#[cfg(verus_keep_ghost)]
macro_rules! proof {
    (snapshot $name:ident = $value:expr) => { vstd::prelude::proof_decl! { let ghost $name = $value; } };
    ($($body:tt)*) => { vstd::prelude::proof! { $($body)* } };
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn division_opcode(op: u64) -> bool {
    op == 11 || op == 12 || op == 30 || op == 31
}

pub(super) open spec fn word_right(x: u64, distance: u64) -> u64 {
    if distance < 64 { x >> (distance as u32) } else { 0 }
}

pub(super) open spec fn word_left(x: u64, distance: u64) -> u64 {
    if distance < 64 { x << (distance as u32) } else { 0 }
}

pub(super) open spec fn swap_bits(x: u64, distance: u64, mask: u64) -> u64 {
    let differing = (x ^ word_right(x, distance)) & mask;
    (x ^ differing) ^ word_left(differing, distance)
}

pub(super) open spec fn transpose_board(x: u64) -> u64 {
    swap_bits(
        swap_bits(swap_bits(x, 7, 0x00aa00aa00aa00aa), 14, 0x0000cccc0000cccc),
        28,
        0x00000000f0f0f0f0,
    )
}

pub(super) open spec fn lane_word(x: u64, i: u64) -> u64 {
    let shift = 3u64.wrapping_sub(i).wrapping_mul(16);
    let low = word_right(x, shift) & 0xffff;
    if low < 32768 { low } else { low.wrapping_sub(65536) }
}

pub open spec fn transition_word(query: u64, x: u64, add: u64, take: u64) -> u64 {
    if bad_lane_bits(x, add, take) {
        0
    } else if misses(x, take) {
        if query == 0 { 1 } else if query == 7 { x } else { 0 }
    } else if packed_next(x, add, take) & guard() != 0 {
        0
    } else if query == 7 {
        packed_next(x, add, take)
    } else {
        1
    }
}

pub(super) open spec fn division_steps(x: int, y: int) -> nat
    recommends 0 <= x, 0 <= y,
    decreases y,
{
    if y <= 0 {
        0
    } else {
        1 + division_steps(y, x % y)
    }
}

proof fn division_steps_bound(x: int, y: int)
    requires 0 <= x, 0 <= y,
    ensures division_steps(x, y) <= y,
    decreases y,
{
    if y > 0 {
        lemma_mod_bound(x, y);
        division_steps_bound(y, x % y);
    }
}

pub(super) open spec fn selected_position(op: u64, x: u64, y: u64, index: u64) -> u64 {
    if (if op == 19 { index & (index << 1u32) == 0 } else { x & index == y }) {
        1
    } else {
        0
    }
}

pub(super) open spec fn board_prefix(op: u64, x: u64, y: u64, len: nat) -> u64
    decreases len,
{
    if len == 0 {
        0
    } else {
        let index = (len - 1) as u64;
        board_prefix(op, x, y, (len - 1) as nat)
            | word_left(selected_position(op, x, y, index), index)
    }
}

pub(super) open spec fn negative_basis_product(i: u64, j: u64) -> bool {
    i != 0 && j != 0 && j != (i % 3).wrapping_add(1)
}

pub(super) open spec fn component_prefix(x: u64, y: u64, lane: u64, conjugate: u64, len: nat) -> u64
    decreases len,
{
    if len == 0 {
        0
    } else {
        let i = (len - 1) as u64;
        let j = i ^ lane;
        let negative = if negative_basis_product(i, j) { 1u64 } else { 0u64 };
        let flip = if i != 0 { conjugate & 1 } else { 0u64 };
        let term = lane_word(x, i).wrapping_mul(lane_word(y, j));
        let sum = component_prefix(x, y, lane, conjugate, (len - 1) as nat);
        if negative != flip { sum.wrapping_sub(term) } else { sum.wrapping_add(term) }
    }
}

proof fn count_cleared_low_bit(x: u64)
    requires x != 0,
    ensures nat_count_ones((x & x.wrapping_sub(1)) as nat) + 1 == nat_count_ones(x as nat),
    decreases x,
{
    let cleared = x & x.wrapping_sub(1);
    let half = x / 2;
    if x % 2 == 1 {
        assert(cleared / 2 == half && cleared % 2 == 0) by(bit_vector)
            requires x % 2 == 1, cleared == x & x.wrapping_sub(1), half == x / 2;
        if cleared == 0 {
            assert(half == 0);
        }
    } else {
        assert(half != 0 && half < x && cleared % 2 == 0
            && cleared / 2 == half & half.wrapping_sub(1)) by(bit_vector)
            requires x != 0, x % 2 != 1, cleared == x & x.wrapping_sub(1), half == x / 2;
        count_cleared_low_bit(half);
        if cleared == 0 {
            assert(cleared / 2 == 0);
        }
    }
    reveal_with_fuel(nat_count_ones, 2);
}

proof fn masked_count_bound(x: u64, mask: u64)
    ensures nat_count_ones((x & mask) as nat) <= nat_count_ones(mask as nat),
    decreases mask,
{
    let value = x & mask;
    if mask != 0 {
        let half_x = x / 2;
        let half_mask = mask / 2;
        assert(value / 2 == half_x & half_mask && value % 2 <= mask % 2) by(bit_vector)
            requires value == x & mask, half_x == x / 2, half_mask == mask / 2;
        masked_count_bound(half_x, half_mask);
    } else {
        assert(value == 0) by(bit_vector) requires value == x & mask, mask == 0;
    }
    reveal_with_fuel(nat_count_ones, 2);
}
}

// Generated runtime starts here.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == if r0 == 0 { 1u64 } else { 0u64 }, ))]
fn not(mut r0:u64,)->u64{
let s0=r0;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == if r1 <= r0 <= r2 { 1u64 } else { 0u64 }, ))]
fn between(mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
let s0=r0;
let s1=r1;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s0=not(s0,);
let s1=r2;
let s2=r0;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let s1=not(s1,);
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == swap_bits(r0, r1, r2),))]
fn m_swap(mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
let mut r3=0u64;
let s0=r0;
let s1=r0;
let s2=r1;
let a=s1;let b=s2;let s1=if b<64 {a>>(b as u32)}else{0};
let a=s0;let b=s1;let s0=a^b;
let s1=r2;
let a=s0;let b=s1;let s0=a&b;
r3=s0;
let s0=r0;
let s1=r3;
let a=s0;let b=s1;let s0=a^b;
let s1=r3;
let s2=r1;
let a=s1;let b=s2;let s1=if b<64 {a<<(b as u32)}else{0};
let a=s0;let b=s1;let s0=a^b;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == transpose_board(r0),))]
fn m_transpose(mut r0:u64,)->u64{
let s0=r0;
let s1=7u64;
let s2=47851476196393130u64;
let s0=m_swap(s0,s1,s2,);
let s1=14u64;
let s2=225176545447116u64;
let s0=m_swap(s0,s1,s2,);
let s1=28u64;
let s2=4042322160u64;
let s0=m_swap(s0,s1,s2,);
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out as nat == nat_count_ones(r0 as nat), out <= 64,))]
fn m_count(mut r0:u64,)->u64{
let mut r1=0u64;
#[cfg(verus_keep_ghost)]
proof! { snapshot initial = r0 }
#[cfg(verus_keep_ghost)]
proof! { lemma_unsigned_int_max_is_pow2_minus_1(); lemma_nat_count_ones_bound(r0 as nat, 64); }
#[cfg_attr(verus_keep_ghost, verus_spec(invariant r1 as nat + nat_count_ones(r0 as nat) == nat_count_ones(initial as nat), nat_count_ones(initial as nat) <= 64, ensures r0 == 0, decreases r0,))]
loop{
let s0=r0;
let s0=not(s0,);
if s0!=0{
break;
}
let s0=r0;
let s1=r0;
let s2=1u64;
let a=s1;let b=s2;let s1=a.wrapping_sub(b);
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((r0 & r0.wrapping_sub(1)) < r0) by(bit_vector) requires r0 != 0; }
#[cfg(verus_keep_ghost)]
proof! { count_cleared_low_bit(r0); }
r0=s0;
let s0=r1;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r1=s0;
}
let s0=r1;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out as int == 30 - nat_count_ones((((r0 | (r0 >> 1u32)) & 0x0555555555555555u64)) as nat) as int, out <= 30,))]
fn m_eyes(mut r0:u64,)->u64{
let s0=30u64;
let s1=r0;
let s2=r0;
let s3=1u64;
let a=s2;let b=s3;let s2=if b<64 {a>>(b as u32)}else{0};
let a=s1;let b=s2;let s1=a|b;
let s2=384307168202282325u64;
let a=s1;let b=s2;let s1=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert(nat_count_ones(384307168202282325) == 30) by(compute); masked_count_bound(a, b); }
let s1=m_count(s1,);
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == board_prefix(r0, r1, r2, 64),))]
fn m_board(mut r0:u64,mut r1:u64,mut r2:u64,)->u64{
let mut r3=0u64;
let mut r4=0u64;
let mut r5=0u64;
#[cfg_attr(verus_keep_ghost, verus_spec(invariant r4 <= 64, r3 == board_prefix(r0, r1, r2, r4 as nat), ensures r4 == 64, decreases 64 - r4,))]
loop{
let s0=r4;
let s1=64u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r0;
let s1=19u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r4;
let s1=r4;
let s2=1u64;
let a=s1;let b=s2;let s1=if b<64 {a<<(b as u32)}else{0};
let a=s0;let b=s1;let s0=a&b;
let s0=not(s0,);
r5=s0;
}else{
let s0=r1;
let s1=r4;
let a=s0;let b=s1;let s0=a&b;
let s1=r2;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
r5=s0;
}
let s0=r3;
let s1=r5;
let s2=r4;
let a=s1;let b=s2;let s1=if b<64 {a<<(b as u32)}else{0};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert(s0 == board_prefix(r0, r1, r2, r4 as nat + 1)); }
r3=s0;
let s0=r4;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r4=s0;
}
let s0=r3;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == transition_word(r0, r1, r2, r3), r0 != 7 ==> out <= 1,))]
fn m_transition(mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,)->u64{
let mut r4=0u64;
let mut r5=0u64;
let s0=r1;
let s1=577024252550054400u64;
let a=s0;let b=s1;let s0=a&b;
let s1=r2;
let s2=r3;
let a=s1;let b=s2;let s1=a|b;
let s2=17870846821652759040u64;
let a=s1;let b=s2;let s1=a&b;
let a=s0;let b=s1;let s0=a|b;
if s0!=0{
let s0=0u64;
return s0;
}
let s0=r1;
let s1=577024252550054400u64;
let a=s0;let b=s1;let s0=a|b;
let s1=r3;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
r4=s0;
let s0=r4;
let s1=577024252550054400u64;
let a=s0;let b=s1;let s0=a&b;
let s1=577024252550054400u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s0=not(s0,);
if s0!=0{
let s0=r0;
let s1=0u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=1u64;
return s0;
}
let s0=r0;
let s1=7u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
return s0;
}
let s0=0u64;
return s0;
}
let s0=r4;
let s1=17869719821159497215u64;
let a=s0;let b=s1;let s0=a&b;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r5=s0;
let s0=r5;
let s1=577024252550054400u64;
let a=s0;let b=s1;let s0=a&b;
if s0!=0{
let s0=0u64;
return s0;
}
let s0=r0;
let s1=7u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r5;
return s0;
}
let s0=1u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == lane_word(r0, r1), -32768 <= (out as i64) as int <= 32767,))]
fn m_signed_lane(mut r0:u64,mut r1:u64,)->u64{
let mut r2=0u64;
let s0=r0;
let s1=3u64;
let s2=r1;
let a=s1;let b=s2;let s1=a.wrapping_sub(b);
let s2=16u64;
let a=s1;let b=s2;let s1=a.wrapping_mul(b);
let a=s0;let b=s1;let s0=if b<64 {a>>(b as u32)}else{0};
let s1=65535u64;
let a=s0;let b=s1;let s0=a&b;
r2=s0;
#[cfg(verus_keep_ghost)]
proof! { assert((a & 0xffffu64) <= 65535u64) by(bit_vector); }
let s0=r2;
let s1=32768u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
if s0!=0{
let s0=r2;
return s0;
}
let s0=r2;
let s1=65536u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
#[cfg(verus_keep_ghost)]
proof! { assert(-32768 <= ((r2.wrapping_sub(65536)) as i64) <= 32767) by(bit_vector) requires 32768 <= r2 <= 65535; }
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == component_prefix(r0, r1, r2, r3, 4),))]
fn m_component(mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,)->u64{
let mut r4=0u64;
let mut r5=0u64;
let mut r6=0u64;
let mut r7=0u64;
let mut r8=0u64;
#[cfg_attr(verus_keep_ghost, verus_spec(invariant r4 <= 4, r8 == component_prefix(r0, r1, r2, r3, r4 as nat), ensures r4 == 4, decreases 4 - r4,))]
loop{
let s0=r4;
let s1=4u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
break;
}
let s0=r4;
let s1=r2;
let a=s0;let b=s1;let s0=a^b;
r5=s0;
let s0=r0;
let s1=r4;
let s0=m_signed_lane(s0,s1,);
let s1=r1;
let s2=r5;
let s1=m_signed_lane(s1,s2,);
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
r6=s0;
let s0=r4;
let s0=not(s0,);
let s0=not(s0,);
let s1=r5;
let s1=not(s1,);
let s1=not(s1,);
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r5;
let s2=r4;
let s3=3u64;
let a=s2;let b=s3;let s2=a%b;
let s3=1u64;
let a=s2;let b=s3;let s2=a.wrapping_add(b);
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let s1=not(s1,);
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
r7=s0;
#[cfg(verus_keep_ghost)]
proof! { snapshot sum_before = r8 }
let s0=r7;
let s1=r3;
let s2=r4;
let s2=not(s2,);
let s2=not(s2,);
let a=s1;let b=s2;let s1=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if b == 1 { a & 1u64 } else { 0u64 }) by(bit_vector) requires b <= 1; }
let a=s0;let b=s1;let s0=a^b;
#[cfg(verus_keep_ghost)]
proof! { assert((a ^ b) == 0 <==> a == b) by(bit_vector); }
if s0!=0{
let s0=r8;
let s1=r6;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
r8=s0;
}else{
let s0=r8;
let s1=r6;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r8=s0;
}
#[cfg(verus_keep_ghost)]
proof! { assert(sum_before == component_prefix(r0, r1, r2, r3, r4 as nat)); assert(r8 == component_prefix(r0, r1, r2, r3, r4 as nat + 1)); }
let s0=r4;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r4=s0;
}
let s0=r8;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out as nat == division_steps(r0 as int, r1 as int), out <= r1,))]
fn m_divisions(mut r0:u64,mut r1:u64,)->u64{
let mut r2=0u64;
let mut r3=0u64;
#[cfg(verus_keep_ghost)]
proof! { snapshot initial = (r0, r1) }
#[cfg(verus_keep_ghost)]
proof! { division_steps_bound(r0 as int, r1 as int); }
#[cfg_attr(verus_keep_ghost, verus_spec(invariant r2 as nat + division_steps(r0 as int, r1 as int) == division_steps(initial.0 as int, initial.1 as int), division_steps(initial.0 as int, initial.1 as int) <= initial.1 as int, ensures r1 == 0, decreases r1,))]
loop{
let s0=r1;
let s0=not(s0,);
if s0!=0{
break;
}
let s0=r0;
let s1=r1;
let a=s0;let b=s1;let s0=a%b;
#[cfg(verus_keep_ghost)]
proof! { lemma_mod_bound(a as int, b as int); assert(division_steps(a as int, b as int) == 1 + division_steps(b as int, s0 as int)); }
r3=s0;
let s0=r1;
r0=s0;
let s0=r3;
r1=s0;
let s0=r2;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
r2=s0;
}
let s0=r2;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == machine_arity(r0), division_opcode(r0) ==> out == 2, ))]
fn m_arity(mut r0:u64,)->u64{
let s0=r0;
let s1=19u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=0u64;
return s0;
}
let s0=r0;
let s1=1u64;
let s2=4u64;
let s0=between(s0,s1,s2,);
let s1=r0;
let s2=6u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r0;
let s2=17u64;
let s3=18u64;
let s1=between(s1,s2,s3,);
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r0;
let s2=20u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r0;
let s2=32u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=1u64;
return s0;
}
let s0=r0;
let s1=7u64;
let s2=8u64;
let s0=between(s0,s1,s2,);
let s1=r0;
let s2=10u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r0;
let s2=13u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r0;
let s2=33u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=3u64;
return s0;
}
let s0=2u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == if domain(r0,r1,r2,r3) {1u64} else {0u64}, division_opcode(r0) ==> (out == 1 <==> division_domain(r0,r1,r2,r3)), ))]
fn m_valid(mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,)->u64{
#[cfg(verus_keep_ghost)]
proof! { plane_subset(r1,r2); }
let mut r4=0u64;
let s0=r0;
let s1=1u64;
let s2=33u64;
let s0=between(s0,s1,s2,);
let s0=not(s0,);
if s0!=0{
let s0=0u64;
return s0;
}
let s0=r0;
let s0=m_arity(s0,);
r4=s0;
let s0=r4;
let s1=3u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=r3;
let s1=not(s1,);
let s1=not(s1,);
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r4;
let s2=2u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let s2=r2;
let s2=not(s2,);
let s2=not(s2,);
let a=s1;let b=s2;let s1=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r4;
let s2=0u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let s2=r1;
let s2=not(s2,);
let s2=not(s2,);
let a=s1;let b=s2;let s1=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=0u64;
return s0;
}
let s0=r0;
let s1=7u64;
let s2=8u64;
let s0=between(s0,s1,s2,);
if s0!=0{
let s0=0u64;
let s1=r1;
let s2=r2;
#[cfg(verus_keep_ghost)]
proof! { lane_equivalence(Goal {op:r0,x:r1,y:r2,z:r3,out:0}); }
let s3=r3;
let s0=m_transition(s0,s1,s2,s3,);
return s0;
}
let s0=r0;
let s1=5u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=28u64;
let s3=29u64;
let s1=between(s1,s2,s3,);
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=r2;
let s1=64u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
return s0;
}
let s0=r0;
let s1=10u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=33u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=r3;
let s1=4u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
return s0;
}
let s0=r0;
let s1=11u64;
let s2=12u64;
let s0=between(s0,s1,s2,);
if s0!=0{
let s0=r1;
let s0=not(s0,);
let s0=not(s0,);
let s1=r2;
let s1=not(s1,);
let s1=not(s1,);
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
return s0;
}
let s0=r0;
let s1=13u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=3u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=r2;
let s2=4u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r3;
let s2=5u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
return s0;
}
let s0=r0;
let s1=14u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=30u64;
let s3=31u64;
let s1=between(s1,s2,s3,);
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=r2;
let s0=not(s0,);
let s0=not(s0,);
return s0;
}
let s0=r0;
let s1=15u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=64u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=r2;
let s2=64u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
let s1=r1;
let s2=r2;
let a=s1;let b=s2;let s1=a&b;
let s2=r2;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
return s0;
}
let s0=r0;
let s1=16u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=8u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
let s1=r2;
let s2=8u64;
let a=s1;let b=s2;let s1=if a<b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { assert((a & b) == if a == 1 && b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
return s0;
}
let s0=r0;
let s1=17u64;
let s2=18u64;
let s0=between(s0,s1,s2,);
if s0!=0{
let s0=r1;
let s1=64u64;
let a=s0;let b=s1;let s0=if a<b {1u64}else{0u64};
return s0;
}
let s0=1u64;
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !domain(r0,r1,r2,r3) ==> out == 0, domain(r0,r1,r2,r3) ==> native_k5::meaning(Goal {op:r0,x:r1,y:r2,z:r3,out}), !division_domain(r0,r1,r2,r3) && division_opcode(r0) ==> out == 0, division_domain(r0,r1,r2,r3) ==> out as int == division_value(r0,r1,r2), ))]
fn m_eval(mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,)->u64{
let s0=r0;
let s1=7u64;
let s2=8u64;
let s0=between(s0,s1,s2,);
if s0!=0{
let s0=r0;
let s1=r1;
let s2=r2;
let s3=r3;
let s0=m_transition(s0,s1,s2,s3,);
#[cfg(verus_keep_ghost)]
proof! { finish_lanes(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=r1;
let s2=r2;
let s3=r3;
let s0=m_valid(s0,s1,s2,s3,);
let s0=not(s0,);
if s0!=0{
let s0=0u64;
return s0;
}
#[cfg(verus_keep_ghost)]
proof! { if division_domain(r0,r1,r2,r3) { canonical_division_pair(r0,r1,r2,r3); } }
let s0=r0;
let s1=1u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=9241421688590303745u64;
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { finish_board(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=2u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=9205322385119247870u64;
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { finish_board(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=3u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s0=m_transpose(s0,);
#[cfg(verus_keep_ghost)]
proof! { finish_board(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=4u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s0=m_count(s0,);
#[cfg(verus_keep_ghost)]
proof! { finish_counts(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=5u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=17293822569102704640u64;
let a=s0;let b=s1;let s0=a&b;
let s1=9223372036854775808u64;
let a=s0;let b=s1;let s0=a^b;
let s1=r1;
let s2=18014398509481983u64;
let a=s1;let b=s2;let s1=a&b;
let s2=6u64;
let a=s1;let b=s2;let s1=if b<64 {a<<(b as u32)}else{0};
let a=s0;let b=s1;let s0=a|b;
let s1=r2;
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { finish_fields(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=6u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s0=m_eyes(s0,);
#[cfg(verus_keep_ghost)]
proof! { finish_counts(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=9u64;
let s2=10u64;
let s0=between(s0,s1,s2,);
let s1=r0;
let s2=33u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=r1;
let s1=r2;
let s2=r3;
let s3=r0;
let s4=33u64;
let a=s3;let b=s4;let s3=if a==b {1u64}else{0u64};
let s3=not(s3,);
let s0=m_component(s0,s1,s2,s3,);
#[cfg(verus_keep_ghost)]
proof! { finish_component(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=11u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let s1=r2;
let a=s0;let b=s1;let s0=a/b;
#[cfg(verus_keep_ghost)]
proof! { finish_division(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=12u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
let s1=r2;
let a=s0;let b=s1;let s0=a%b;
let s1=1u64;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
#[cfg(verus_keep_ghost)]
proof! { finish_division(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=13u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=40u64;
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
let s1=r2;
let s2=45u64;
let a=s1;let b=s2;let s1=a.wrapping_mul(b);
let a=s0;let b=s1;let s0=a.wrapping_add(b);
let s1=r3;
let s2=36u64;
let a=s1;let b=s2;let s1=a.wrapping_mul(b);
let a=s0;let b=s1;let s0=a.wrapping_add(b);
let s1=60u64;
let a=s0;let b=s1;let s0=a%b;
#[cfg(verus_keep_ghost)]
proof! { finish_fields(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=14u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let s0=m_divisions(s0,s1,);
#[cfg(verus_keep_ghost)]
proof! { finish_tick(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=15u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=19u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=r0;
let s1=r1;
let s2=r2;
let s0=m_board(s0,s1,s2,);
#[cfg(verus_keep_ghost)]
proof! { finish_board(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=16u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r1;
let s2=r2;
let a=s1;let b=s2;let s1=a^b;
let s2=3u64;
let a=s1;let b=s2;let s1=if b<64 {a<<(b as u32)}else{0};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { finish_fields(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=17u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=3u64;
let a=s0;let b=s1;let s0=if b<64 {a>>(b as u32)}else{0};
let s0=m_count(s0,);
#[cfg(verus_keep_ghost)]
proof! { finish_counts(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=18u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r1;
let s2=3u64;
let a=s1;let b=s2;let s1=if b<64 {a>>(b as u32)}else{0};
let a=s0;let b=s1;let s0=a^b;
#[cfg(verus_keep_ghost)]
proof! { finish_fields(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=20u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=1024819115206086200u64;
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { finish_fields(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=21u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
let s1=r0;
let s2=25u64;
let a=s1;let b=s2;let s1=if a==b {1u64}else{0u64};
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { assert((a | b) == if a == 1 || b == 1 { 1u64 } else { 0u64 }) by(bit_vector) requires a <= 1, b <= 1; }
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a&b;
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=22u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_add(b);
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=23u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_mul(b);
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=24u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=26u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a|b;
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=27u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a^b;
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=28u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=if b<64 {a<<(b as u32)}else{0};
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=29u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=if b<64 {a>>(b as u32)}else{0};
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=30u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a/b;
#[cfg(verus_keep_ghost)]
proof! { finish_division(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=r0;
let s1=31u64;
let a=s0;let b=s1;let s0=if a==b {1u64}else{0u64};
if s0!=0{
let s0=r1;
let s1=r2;
let a=s0;let b=s1;let s0=a%b;
#[cfg(verus_keep_ghost)]
proof! { finish_division(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
return s0;
}
let s0=0u64;
let s1=r1;
let a=s0;let b=s1;let s0=a.wrapping_sub(b);
#[cfg(verus_keep_ghost)]
proof! { finish_word(Goal {op:r0,x:r1,y:r2,z:r3,out:s0}); }
s0}
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires domain(r1,r2,r3,r4), ensures native_k5::meaning(Goal {op:r1,x:r2,y:r3,z:r4,out}), division_domain(r1,r2,r3,r4) ==> out as int == division_value(r1,r2,r3), ))]
#[cfg(verus_keep_ghost)]
fn m_row(label:&str,mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,mut r4:u64,)->u64{
let mut r5=0u64;
let s0=r1;
let s1=r2;
let s2=r3;
let s3=r4;
let s0=m_valid(s0,s1,s2,s3,);
let s1=r0;
let a=s0;let b=s1;assert!(a!=0,"row {b} {label}");
let s0=r1;
let s1=r2;
let s2=r3;
let s3=r4;
let s0=m_eval(s0,s1,s2,s3,);
r5=s0;
let s0=r2;
let s1=r3;
let s2=r4;
let s3=r5;
#[cfg(not(verus_keep_ghost))]
{let a=s0;let b=s1;let c=s2;let d=s3;println!("{label} {a} {b} {c} {d}");}
let s0=r5;
s0}
// End of generated runtime.

#[cfg(verus_keep_ghost)]
use crate::business_graph::{checked_domain, replay_accepts, result_unique, row_domain};

// Proof-only access to the very functions projected into the generated prefix.
#[cfg(verus_keep_ghost)]
verus! {
pub(crate) fn dispatch_eval(k:u64,x:u64,y:u64,z:u64)->(v:u64)
    ensures if row_domain(k,x,y,z) {replay_accepts(k,x,y,z,v)} else {v==0},
{
    m_eval(k,x,y,z)
}

pub(crate) fn dispatch_valid(k:u64,x:u64,y:u64,z:u64)->(v:u64)
    ensures v==if row_domain(k,x,y,z) {1u64}else{0u64},
{
    m_valid(k,x,y,z)
}
}

/// Check all three inputs before forgetting the origins of unused zero slots.
/// The returned pair contains the actual result (even for a validity query)
/// and the number of slots whose references must be retained.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() <==> row_domain(op, x, y, z),
        forall |v: u64| #[trigger] replay_accepts(op, x, y, z, v)
            <==> r.is_some() && r.unwrap().0 == v,
        r.is_some() ==> native_k5::meaning(Goal { op, x, y, z, out: r.unwrap().0 }),
        r.is_some() ==> r.unwrap().1 == machine_arity(op),
        r.is_some() ==> r.unwrap().1 <= 3,
        r.is_some() ==> (r.unwrap().1 < 3 ==> z == 0)
            && (r.unwrap().1 < 2 ==> y == 0) && (r.unwrap().1 == 0 ==> x == 0),
))]
pub fn replay_value(op: u64, x: u64, y: u64, z: u64) -> Option<(u64, u64)> {
    if m_valid(op, x, y, z) == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |v: u64| !#[trigger] replay_accepts(op, x, y, z, v) by {
                if replay_accepts(op, x, y, z, v) {
                    checked_domain(Goal { op, x, y, z, out: v }, 0);
                }
            }
        }
        return None;
    }
    let out = m_eval(op, x, y, z);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(replay_accepts(op, x, y, z, out));
        assert forall |v: u64| #[trigger] replay_accepts(op, x, y, z, v) implies out == v by {
            result_unique(Goal { op, x, y, z, out }, Goal { op, x, y, z, out: v });
        }
    }
    Some((out, m_arity(op)))
}

/// Recheck the exact goal against the same executable guard and evaluator
/// whose bytes the receiver requires in generated Rust.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (native_k5::arity(g, refs) && native_k5::meaning(g)),
))]
pub(crate) fn observation_value(g: Goal, refs: u64) -> bool {
    let Some((out, arity)) = replay_value(g.op, g.x, g.y, g.z) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(!replay_accepts(g.op, g.x, g.y, g.z, g.out));
        }
        return false;
    };
    let allowed = match arity {
        0 => refs == 0,
        1 => refs < 2,
        2 => refs < 4,
        _ => refs < 8,
    };
    if !allowed {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(native_k5::arity(g, refs));
        assert(replay_accepts(g.op, g.x, g.y, g.z, g.out) == (out == g.out));
    }
    out == g.out
}

#[cfg(verus_keep_ghost)]
verus! {
fn check_generated_division(op: u64, x: u64, y: u64, z: u64)
    -> (out: (u64, u64, Option<u64>))
    requires division_opcode(op),
    ensures out.0 == if out.2.is_some() { 1u64 } else { 0u64 },
        out.1 == if out.2.is_some() { out.2.unwrap() } else { 0u64 },
        out.2.is_some() <==> division_domain(op, x, y, z),
        out.2.is_some() ==> out.2.unwrap() as int == division_value(op,x,y),
{
    let valid = m_valid(op, x, y, z);
    let raw = m_eval(op, x, y, z);
    let expected = eval_division(op, x, y, z);
    (valid, raw, expected)
}
}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if domain(r1,r2,r3,r4) {1u64} else {0u64},
    division_opcode(r1) ==> out == if division_domain(r1, r2, r3, r4) { 1u64 } else { 0u64 },
))]
fn row_gate(mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,mut r4:u64,) -> u64 {
let mut r5=0u64;
let s0=r1;
let s1=r2;
let s2=r3;
let s3=r4;
let s0=m_valid(s0,s1,s2,s3,);
let s1=r0;
s0}
#[cfg(verus_keep_ghost)]
verus! {
fn check_row_binding(label: &str, line: u64, op: u64, x: u64, y: u64, z: u64)
    -> (out: Option<u64>)
    ensures out.is_some() <==> domain(op,x,y,z),
        out.is_some() ==> native_k5::meaning(Goal {op,x,y,z,out:out.unwrap()}),
        division_opcode(op) ==> (out.is_some() <==> division_domain(op,x,y,z)),
        out.is_some() && division_domain(op,x,y,z) ==> out.unwrap() as int == division_value(op,x,y),
{
    let gate = row_gate(line, op, x, y, z);
    let reference = eval_division(op, x, y, z);
    if gate == 0 {
        assert(reference.is_none());
        return None;
    }
    let value = m_row(label, line, op, x, y, z);
    if op == 11 || op == 12 || op == 30 || op == 31 {
        assert(reference == Some(value));
    }
    Some(value)
}
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::business_graph as graph;

/// Advance an arbitrary checked prefix by the actual production call.
/// The input values come from the canonical statement, not from its goal.
fn emit_checked_row(
    label: &str, line: u64, op: u64, x: u64, y: u64, z: u64,
    Ghost(nodes): Ghost<Seq<graph::RawNode>>,
    Ghost(goals): Ghost<Seq<Goal>>,
    Ghost(prefix): Ghost<Seq<u64>>,
) -> (out: u64)
    requires
        graph::closed(nodes, goals),
        line < nodes.len(), line as int == prefix.len(),
        graph::agrees(prefix, goals, line as int),
        graph::args_match(graph::statement(nodes[line as int], line as int),
            prefix, line as int, Goal { op, x, y, z, out: 0 }),
    ensures
        out == goals[line as int].out,
        graph::agrees(prefix.push(out), goals, line as int + 1),
{
    proof {
        let i = line as int;
        let s = graph::statement(nodes[i], i);
        assert(graph::closed_row(nodes, goals, i));
        graph::row_ready(nodes, goals, prefix, i);
        graph::inputs_unique(s, prefix, i, Goal { op, x, y, z, out: 0 }, goals[i]);
    }
    let value = m_row(label, line, op, x, y, z);
    proof {
        graph::row_returned(nodes, goals, prefix, line as int,
            Goal { op, x, y, z, out: value });
    }
    value
}

use crate::business_render as render;
use alloc::vec::Vec;
use vstd::string::StringSliceAdditionalSpecFns;

fn read_argument(prefix: &Vec<u64>, refs: u64, slot: usize, raw: u64) -> (out: u64)
    requires
        slot < 3,
        graph::reference_at(refs, slot as int) ==> raw < prefix.len(),
    ensures graph::resolves(graph::operand(refs, slot as int, raw), prefix@, prefix.len() as int, out),
{
    if graph::reference_slot(refs, slot) { prefix[raw as usize] } else { raw }
}

spec fn names(labels: Seq<&str>) -> Seq<Seq<u8>> {
    Seq::new(labels.len(), |i: int| labels[i].spec_bytes())
}

/// Evaluate every statement of the unique entry in order. Only operands and
/// prior returns supply the executable arguments. Goals occur solely in proofs.
fn execute_entry(
    nodes: &[graph::RawNode], labels: &[&str],
    Ghost(bytes): Ghost<Seq<u8>>, Ghost(goals): Ghost<Seq<Goal>>,
) -> (result: (Vec<Goal>, Vec<u64>))
    requires
        graph::closed(nodes@, goals),
        render::exact_entry(bytes, nodes@, names(labels@)),
    ensures
        result.0@ == goals,
        result.1.len() == nodes.len(),
        forall |parsed: Seq<graph::Statement>|
            #[trigger] render::decodes(bytes, parsed, names(labels@)) ==> {
                &&& graph::run_prefix(parsed, result.0@, result.1@, parsed.len() as int)
                &&& graph::observations(parsed, result.1@, goals)
            },
{
    let ghost rows = render::canonical_statements(nodes@);
    let mut trace: Vec<Goal> = Vec::new();
    let mut outputs: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < nodes.len()
        invariant
            i <= nodes.len(), outputs.len() == i, trace.len() == i,
            graph::closed(nodes@, goals),
            render::exact_entry(bytes, nodes@, names(labels@)),
            rows == render::canonical_statements(nodes@),
            graph::agrees(outputs@, goals, i as int),
            forall |j: int| 0 <= j < i ==> #[trigger] trace@[j] == goals[j],
        decreases nodes.len() - i,
    {
        let node = nodes[i];
        proof {
            assert(graph::closed_row(nodes@, goals, i as int));
            assert(rows[i as int] == graph::statement(node, i as int));
            graph::row_ready(nodes@, goals, outputs@, i as int);
        }
        let x = read_argument(&outputs, node.refs, 0, node.x);
        let y = read_argument(&outputs, node.refs, 1, node.y);
        let z = read_argument(&outputs, node.refs, 2, node.z);
        let label = labels[(node.op - 1) as usize];
        let out = emit_checked_row(label, i as u64, node.op, x, y, z,
            Ghost(nodes@), Ghost(goals), Ghost(outputs@));
        let event = Goal { op: node.op, x, y, z, out };
        proof {
            graph::inputs_unique(rows[i as int], outputs@, i as int, event, goals[i as int]);
            assert(event == goals[i as int]);
        }
        trace.push(event);
        outputs.push(out);
        i += 1;
    }
    proof {
        vstd::assert_seqs_equal!(trace@, goals);
        assert forall |j: int| 0 <= j < rows.len() implies {
            &&& #[trigger] graph::args_match(rows[j], outputs@, j, trace@[j])
            &&& outputs@[j] == trace@[j].out
            &&& native_k5::meaning(trace@[j])
        } by {
            assert(graph::closed_row(nodes@, goals, j));
            assert(rows[j] == graph::statement(nodes@[j], j));
            graph::row_ready(nodes@, goals, outputs@, j);
        }
        render::decoded_trace(nodes@, names(labels@), bytes, rows, goals, trace@, outputs@);
    }
    (trace, outputs)
}

/// Compose the production byte check with execution, without assuming a trace.
/// Bind both input files to the very rows used to check and execute the entry.
fn check_then_execute(
    source: &[u8], expected: &[u8],
    actual: &[u8], reference: &[u8], nodes: &[graph::RawNode], labels: &[&str],
    observations: &[Goal],
) -> (result: Option<(usize, Vec<Goal>, Vec<u64>)>)
    ensures result.is_some() ==> {
        let goals = observations@;
        let (split, trace, outputs) = result.unwrap();
        let body = actual@.skip(split as int);
        &&& crate::business_input::inputs(source@, expected@, nodes@, goals, names(labels@))
        &&& forall |other: Seq<graph::RawNode>, observed: Seq<Goal>|
            #[trigger] crate::business_input::inputs(source@, expected@, other, observed, names(labels@))
            ==> other == nodes@ && observed == goals
        &&& graph::closed(nodes@, goals)
        &&& exists |views: Seq<crate::Layout>| #[trigger] views.len() == nodes.len()
            && graph::view_prefix(nodes@, views)
        &&& split <= actual.len()
        &&& render::sole_entry(reference@, split as int)
        &&& actual@.take(split as int) == reference@.take(split as int)
        &&& render::exact_entry(body, nodes@, names(labels@))
        &&& trace@ == goals
        &&& outputs.len() == nodes.len()
        &&& forall |parsed: Seq<graph::Statement>|
            #[trigger] render::decodes(body, parsed, names(labels@)) ==> {
                &&& graph::run_prefix(parsed, trace@, outputs@, parsed.len() as int)
                &&& graph::observations(parsed, outputs@, goals)
            }
    },
{
    let mut table: Vec<&[u8]> = Vec::new();
    let mut i = 0;
    while i < labels.len()
        invariant
            i <= labels.len(), table.len() == i,
            forall |j: int| 0 <= j < i ==> (#[trigger] table@[j])@ == labels@[j].spec_bytes(),
        decreases labels.len() - i,
    {
        table.push(labels[i].as_bytes());
        i += 1;
    }
    let head = match render::check_program(actual, reference, nodes, table.as_slice()) {
        Ok(prefix) => prefix,
        Err(_) => return None,
    };
    if !crate::business_input::bind_inputs(source, expected, nodes, observations, table.as_slice()) {
        return None;
    }
    if graph::check_observations(nodes, observations).is_err() { return None; }
    let views = match graph::graph_views(nodes) {
        Ok(views) => views,
        Err(_) => return None,
    };
    proof {
        assert(graph::view_prefix(nodes@, views@));
        assert(exists |v: Seq<crate::Layout>| #[trigger] v.len() == nodes.len()
            && graph::view_prefix(nodes@, v));
        vstd::assert_seqs_equal!(render::catalogue(table@), names(labels@));
        assert forall |other: Seq<graph::RawNode>, observed: Seq<Goal>|
            #[trigger] crate::business_input::inputs(source@, expected@, other, observed, names(labels@))
            implies other == nodes@ && observed == observations@ by {
            crate::business_input::unique_inputs(source@, expected@, names(labels@),
                nodes@, observations@, other, observed);
        }
        vstd::assert_seqs_equal!(actual@.take(head.len() as int), head@);
    }
    let (trace, outputs) = execute_entry(nodes, labels,
        Ghost(actual@.skip(head.len() as int)), Ghost(observations@));
    Some((head.len(), trace, outputs))
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Operand order and arithmetic for the validated .o64 division paths.
fn postfix_division_path(op: u64, x: u64, y: u64, z: u64) -> (out: Option<u64>)
    requires division_opcode(op),
    ensures
        out.is_some() <==> division_domain(op,x,y,z),
        out.is_some() ==> out.unwrap() as int == division_value(op,x,y),
{
    use crate::audit_rules::word_binary;
    let positive = op == 11 || op == 12;
    if z != 0 || y == 0 || (positive && x == 0) {
        return None;
    }
    proof! { canonical_division_pair(op,x,y,z); }
    let dividend = if positive { word_binary(1,x,1).unwrap() } else { x };
    if op == 11 || op == 30 {
        Some(word_binary(3,dividend,y).unwrap())
    } else {
        let remainder = word_binary(4,dividend,y).unwrap();
        Some(if positive { word_binary(0,remainder,1).unwrap() } else { remainder })
    }
}

/// Compare the word-primitive path with the byte-bound production functions.
/// None denotes the failing row guard, before the production assertion.
fn machine_division_binding(label: &str, line: u64, op: u64, x: u64, y: u64, z: u64) ->
    (out: (u64, u64, Option<u64>))
    requires division_opcode(op),
    ensures
        out.0 == if division_domain(op,x,y,z) {1u64} else {0u64},
        out.2.is_some() <==> division_domain(op,x,y,z),
        out.1 == if out.2.is_some() {out.2.unwrap()} else {0u64},
        out.2.is_some() ==> out.2.unwrap() as int == division_value(op,x,y),
{
    let source = postfix_division_path(op,x,y,z);
    let (flag, raw, reference) = check_generated_division(op,x,y,z);
    let row = check_row_binding(label,line,op,x,y,z);
    assert(row == source);
    assert(source == reference);
    (flag, raw, row)
}
}
