//! Goal-directed checks for the rules outside the scalar word dispatcher.
use crate::business_graph::Observation;
#[cfg(verus_keep_ghost)]
use crate::native_k5 as spec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    requires i < 64, matches!(g.op, 1 | 2 | 3 | 15 | 19),
    ensures holds == spec::at(g, i),
))]
fn board_bit(g: Observation, i: u64) -> bool {
    let row = i / 8;
    let column = i % 8;
    let source_bit = (g.x >> i) & 1 != 0;
    let expected = match g.op {
        1 => row == column && source_bit,
        2 => row != column && source_bit,
        3 => (g.x >> (8 * column + row)) & 1 != 0,
        15 => i & g.x == g.y,
        _ => {
            #[cfg(verus_keep_ghost)]
            proof! { crate::native_laws::no11_address(i); }
            i & (i << 1u32) == 0
        }
    };
    expected == ((g.out >> i) & 1 == 1)
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn nonnegative_steps(a: u64, b: u64)
    ensures spec::divisions(a, b) >= 0,
    decreases b,
{
    if b != 0 {
        nonnegative_steps(b, (a % b) as u64);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    requires matches!(g.op, 1 | 2 | 3 | 15 | 19),
    ensures holds == spec::board(g),
))]
fn check_board(g: Observation) -> bool {
    if g.op == 15 && (g.x >= 64 || g.y & !g.x != 0) {
        return false;
    }
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 64, matches!(g.op, 1 | 2 | 3 | 15 | 19),
            g.op == 15 ==> g.x < 64 && g.y & !g.x == 0,
            forall |j: u64| j < i ==> #[trigger] spec::at(g, j),
        decreases 64 - i,
    ))]
    while i < 64 {
        if !board_bit(g, i) {
            return false;
        }
        i += 1;
    }
    true
}

// Fold a fixed number of digits. The length includes leading zero digits,
// which contribute to eyes even when the input word has already run out.
#[cfg_attr(verus_keep_ghost, verus_spec(count =>
    requires base >= 2, length <= 64,
    ensures count <= length, count as int == spec::digits(word, base, length as int, digit),
    decreases length,
))]
fn count_digits(word: u64, base: u64, length: u64, digit: u64) -> u64 {
    if length == 0 {
        return 0;
    }
    let tail = count_digits(word / base, base, length - 1, digit);
    tail + if word % base == digit { 1 } else { 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    ensures holds == (remaining as int == spec::divisions(a, b)),
    decreases b,
))]
fn check_steps(a: u64, b: u64, remaining: u64) -> bool {
    if b == 0 {
        remaining == 0
    } else if remaining == 0 {
        #[cfg(verus_keep_ghost)]
        proof! { nonnegative_steps(b, (a % b) as u64); }
        false
    } else {
        check_steps(b, a % b, remaining - 1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(fields =>
    requires i < 6,
    ensures fields.0 as int == spec::lane(g.x, i),
        fields.1 as int == spec::lane(g.y, i),
        fields.2 as int == spec::lane(g.z, i),
        fields.3 as int == spec::lane(g.out, i),
        fields.0 < 1024, fields.1 < 1024, fields.2 < 1024, fields.3 < 1024,
))]
fn lane_digits(g: Observation, i: u32) -> (u64, u64, u64, u64) {
    let shift = 10 * i;
    ((g.x >> shift) % 1024, (g.y >> shift) % 1024,
     (g.z >> shift) % 1024, (g.out >> shift) % 1024)
}

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    requires g.op == 7 || g.op == 8,
    ensures holds == spec::lanes(g),
))]
fn check_lanes(g: Observation) -> bool {
    if g.y >= 0x1000000000000000 || g.z >= 0x1000000000000000 {
        return false;
    }
    let mut i = 0u32;
    let mut miss = false;
    let mut fits = true;
    let mut matches = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 6, g.op == 7 || g.op == 8,
            g.y < 0x1000000000000000, g.z < 0x1000000000000000,
            forall |j: u32| j < i ==> #[trigger] spec::legal(g, j),
            miss == (exists |j: u32| j < i && #[trigger] spec::lacks(g, j)),
            fits == (forall |j: u32| j < i ==> #[trigger] spec::next_digit(g, j) <= 511),
            matches == (forall |j: u32| j < i ==> #[trigger] spec::updated(g, j)),
        decreases 6 - i,
    ))]
    while i < 6 {
        let (x, add, debit, out) = lane_digits(g, i);
        if x > 511 || add > 511 || debit > 511 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!spec::legal(g, i)); }
            return false;
        }
        let supplied = x + add;
        let lacking = x < debit;
        let fits_here = supplied <= debit + 511;
        let matches_here = supplied == debit + out && out <= 511;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec::legal(g, i));
            assert(lacking == spec::lacks(g, i));
            assert(fits_here == (spec::next_digit(g, i) <= 511));
            assert(matches_here == spec::updated(g, i));
        }
        miss |= lacking;
        fits &= fits_here;
        matches &= matches_here;
        i += 1;
    }
    if miss {
        g.out == if g.op == 8 { 0 } else { g.x }
    } else if g.op == 8 {
        g.out == 1 && fits
    } else {
        g.out >> 60 == g.x >> 60 && matches
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(value =>
    requires i < 4,
    ensures value as int == spec::signed(word, i), -32768 <= value <= 32767,
))]
fn signed_lane(word: u64, i: u64) -> i64 {
    let shifted = word >> (16 * (3 - i));
    #[cfg(verus_keep_ghost)]
    proof! { spec::sign_extend(shifted); }
    shifted as i16 as i64
}

#[cfg_attr(verus_keep_ghost, verus_spec(value =>
    requires i < 4, g.z < 4,
    ensures value as int == spec::contribution(g, i),
        -1073741824 <= value <= 1073741824,
))]
fn component_term(g: Observation, i: u64) -> i64 {
    let selector = g.z;
    let j = i ^ selector;
    #[cfg(verus_keep_ghost)]
    proof! { assert(j < 4) by(bit_vector) requires i < 4, selector < 4, j == i ^ selector; }
    let a = signed_lane(g.x, i);
    let b = signed_lane(g.y, j);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(-1073741824 <= a * b <= 1073741824) by(nonlinear_arith)
            requires -32768 <= a <= 32767, -32768 <= b <= 32767;
    }
    let product = a * b;
    // Hamilton's table, with one mask of negative columns for each left lane.
    let mask = match i { 0 => 0u64, 1 => 10, 2 => 6, _ => 12 };
    let reverse = (mask >> j) & 1 == 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(reverse == (i != 0 && j != 0 && (i == j || (i == 2 && j == 1)
            || (i == 3 && j == 2) || (i == 1 && j == 3)))) by(bit_vector)
            requires i < 4, j < 4, reverse == ((mask >> j) & 1 == 1),
                mask == (if i == 0 {0u64} else if i == 1 {10u64} else if i == 2 {6u64} else {12u64});
    }
    if reverse == (g.op != 33 && i != 0) { product } else { -product }
}

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    ensures holds == spec::hamilton(g),
))]
fn check_component(g: Observation) -> bool {
    if g.z >= 4 {
        return false;
    }
    let total = component_term(g, 0) + component_term(g, 1)
        + component_term(g, 2) + component_term(g, 3);
    total == g.out as i64
}

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    requires i < 10,
    ensures holds == spec::kept(g, i),
))]
fn shadow_field(g: Observation, i: u32) -> bool {
    let shift = 6 * i;
    let input = g.x >> shift;
    let output = g.out >> shift;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((input % 64) / 8 * 8 == input & 56u64
            && output % 64 == output & 63u64) by(bit_vector);
    }
    output & 63 == input & 56
}

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    ensures holds == spec::projected(g),
))]
fn check_shadow(g: Observation) -> bool {
    if g.out >> 60 != 0 {
        return false;
    }
    let mut i = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 10, g.out >> 60 == 0,
            forall |j: u32| j < i ==> #[trigger] spec::kept(g, j),
        decreases 10 - i,
    ))]
    while i < 10 {
        if !shadow_field(g, i) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    requires g.op < 21 || g.op == 33,
        g.op != 11, g.op != 12,
    ensures holds == spec::meaning(g),
))]
pub(super) fn other_rule(g: Observation) -> bool {
    let Observation { op, x, y, z, out } = g;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(spec::meaning); }
    match op {
        1..=3 | 15 | 19 => check_board(g),
        4 => out == count_digits(x, 2, 64, 1),
        5 => y < 64 && out % 64 == y && out >> 60 == (x >> 60) ^ 8
            && (out >> 6) % 0x40000000000000 == x % 0x40000000000000,
        6 => out == count_digits(x, 4, 30, 0),
        7 | 8 => check_lanes(g),
        9 | 10 | 33 => check_component(g),
        13 => out < 60 && out % 3 == x && out % 4 == y && out % 5 == z,
        14 => y > 0 && check_steps(x, y, out),
        16 => x < 8 && y < 8 && out < 64 && out % 8 == x && out / 8 == x ^ y,
        17 => x < 64 && out == count_digits(x / 8, 2, 3, 1),
        18 => x < 64 && out / 8 == x / 8 && out % 8 == (x % 8) ^ (x / 8),
        20 => check_shadow(g),
        _ => false,
    }
}
