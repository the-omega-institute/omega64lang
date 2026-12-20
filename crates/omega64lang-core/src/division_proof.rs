#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_pos_is_pos, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
    lemma_mod_bound,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_nonnegative};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn division_domain(op: u64, x: u64, y: u64, z: u64) -> bool {
    z == 0 && y > 0
        && ((op == 11 || op == 12) && x > 0 || op == 30 || op == 31)
}

pub open spec fn division_offset(op: u64) -> int {
    if op == 11 || op == 12 { 1 } else { 0 }
}

/// The integer form of the frozen quotient and remainder relation.
pub open spec fn division_pair(op: u64, x: u64, y: u64, z: u64, q: int, r: int) -> bool {
    let offset = division_offset(op);
    division_domain(op, x, y, z)
        && q >= 0 && offset <= r < y as int + offset
        && x as int == q * (y as int) + r
}

pub open spec fn division_quotient(op: u64, x: u64, y: u64) -> int {
    (x as int - division_offset(op)) / (y as int)
}

pub open spec fn division_remainder(op: u64, x: u64, y: u64) -> int {
    let offset = division_offset(op);
    (x as int - offset) % (y as int) + offset
}

/// Every admissible pair equals the canonical formula pair.
pub proof fn division_pair_unique(op: u64, x: u64, y: u64, z: u64, q: int, r: int)
    requires division_pair(op, x, y, z, q, r),
    ensures q == division_quotient(op, x, y), r == division_remainder(op, x, y),
{
    let offset = division_offset(op);
    lemma_fundamental_div_mod_converse(x as int - offset, y as int, q, r - offset);
}

/// The canonical pair reconstructs the input and each intermediate fits a word.
pub proof fn canonical_division_pair(op: u64, x: u64, y: u64, z: u64)
    requires division_domain(op, x, y, z),
    ensures
        division_pair(op, x, y, z, division_quotient(op, x, y), division_remainder(op, x, y)),
        0 <= x as int - division_offset(op) <= u64::MAX as int,
        0 <= division_quotient(op, x, y) <= x as int,
        0 <= division_remainder(op, x, y) <= x as int,
        0 <= division_quotient(op, x, y) * (y as int) <= x as int,
{
    let dividend = x as int - division_offset(op);
    let divisor = y as int;
    let q = dividend / divisor;
    lemma_div_pos_is_pos(dividend, divisor);
    lemma_mod_bound(dividend, divisor);
    lemma_fundamental_div_mod(dividend, divisor);
    lemma_mul_nonnegative(q, divisor);
    lemma_mul_inequality(1, divisor, q);
}

/// Restoring trial in selectors.o64, after any positive-mode offset.
pub open spec fn trial_word(x: u64, y: u64, k: u64) -> u64 {
    let z = x >> k;
    ((((z >> 1u64) % y) << 1u64) | (z & 1u64))
}

pub proof fn trial_exact(x: u64, y: u64, k: u64)
    requires y > 0, k < 64,
    ensures trial_word(x,y,k) as int == (x >> k) as int % (2 * y as int),
{
    let z = x >> k;
    let h = z >> 1u64;
    let r = h % y;
    canonical_division_pair(30, h, y, 0);
    assert((z >> 1u64) == z / 2u64 && (z & 1u64) == z % 2u64) by(bit_vector);
    assert(r <= h);
    assert(((r << 1u64) | (z & 1u64)) as u128 == 2u128 * r as u128 + (z & 1u64) as u128)
        by(bit_vector) requires r <= (z >> 1u64);
    let q = h as int / (y as int);
    assert(q*(2*y as int) == 2*(q*y as int)) by(nonlinear_arith);
    lemma_fundamental_div_mod_converse(z as int, 2*y as int, q, trial_word(x,y,k) as int);
}

pub open spec fn trial_group(n: u64, y: u64, g: u64) -> u64 {
    let c = n ^ y ^ n.wrapping_sub(y);
    if g == 8 { (n | c) ^ u64::MAX } else if g == 9 { (n | c) ^ n }
    else if g == 12 { (n | c) ^ c } else { n & c }
}

pub open spec fn trial_mask(x: u64, y: u64, g: u64, count: nat) -> u64
    decreases count,
{
    if count == 0 { 0 } else {
        trial_mask(x,y,g,(count-1) as nat) | trial_group(trial_word(x,y,(count-1) as u64),y,g)
    }
}

pub open spec fn trial_slots(sel: u64, mask: u64, y: u64, g: u64) -> u64 {
    let high = if (mask & y) != 0 { sel | (1u64 << (g+2) as u64) } else { sel };
    if ((mask | y) ^ y) != 0 { high | (1u64 << g) } else { high }
}

pub open spec fn trial_board(seed: u64, x: u64, y: u64, count: nat) -> u64 {
    let a = trial_slots(seed, trial_mask(x,y,8,count), y, 8);
    let b = trial_slots(a, trial_mask(x,y,9,count), y, 9);
    let c = trial_slots(b, trial_mask(x,y,12,count), y, 12);
    trial_slots(c, trial_mask(x,y,13,count), y, 13)
}

/// The borrow entering column j compares the two lower j-bit prefixes.
pub open spec fn trial_column(n: u64, y: u64, j: u64) -> u64 {
    let bit = 1u64 << j;
    let low = bit.wrapping_sub(1);
    8u64 | (if n & bit != 0 { 4u64 } else { 0u64 })
        | (if y & bit != 0 { 2u64 } else { 0u64 })
        | (if (n & low) < (y & low) { 1u64 } else { 0u64 })
}

pub proof fn trial_borrow(n: u64, y: u64, j: u64)
    requires j < 64,
    ensures ({
        let bit = 1u64 << j;
        let low = bit.wrapping_sub(1);
        ((n ^ y ^ n.wrapping_sub(y)) & bit != 0) == ((n & low) < (y & low))
    }),
{
    assert(((n ^ y ^ n.wrapping_sub(y)) & (1u64 << j) != 0)
        == ((n & (1u64 << j).wrapping_sub(1)) < (y & (1u64 << j).wrapping_sub(1))))
        by(bit_vector) requires j < 64;
}

/// A column contributes exactly when its group and divisor bit both match.
pub open spec fn trial_hits(mask: u64, y: u64, g: u64, slot: u64) -> bool {
    (slot == g && ((mask | y) ^ y) != 0) || (slot == g+2 && mask & y != 0)
}

proof fn trial_bit(mask: u64, y: u64, g: u64, seed: u64, slot: u64)
    requires g <= 13, slot < 64,
    ensures (trial_slots(seed,mask,y,g) & (1u64 << slot) != 0)
        == (seed & (1u64 << slot) != 0 || trial_hits(mask,y,g,slot)),
{
    assert(((1u64 << slot) & (1u64 << g) != 0) == (slot == g))
        by(bit_vector) requires slot < 64, g <= 13;
    assert(((1u64 << slot) & (1u64 << (g+2) as u64) != 0) == (slot == g+2))
        by(bit_vector) requires slot < 64, g <= 13;
    let a = if (mask & y) != 0 { 1u64 << (g+2) as u64 } else { 0u64 };
    let b = if ((mask | y) ^ y) != 0 { 1u64 << g } else { 0u64 };
    assert((1u64 << slot) & 0u64 == 0) by(bit_vector);
    assert(((1u64 << slot) & a != 0) == ((mask & y) != 0 && slot == g+2));
    assert(((1u64 << slot) & b != 0) == (((mask | y) ^ y) != 0 && slot == g));
    assert(seed | 0u64 == seed && (seed | a) | 0u64 == (seed | a)) by(bit_vector);
    assert(trial_slots(seed,mask,y,g) == (seed | a | b));
    assert(((seed | a | b) & (1u64 << slot) != 0)
        == (seed & (1u64 << slot) != 0 || (1u64 << slot) & a != 0 || (1u64 << slot) & b != 0))
        by(bit_vector);
}

pub proof fn trial_board_exact(seed: u64, x: u64, y: u64, count: nat, slot: u64)
    requires y > 0, count <= 64, slot < 64,
    ensures (trial_board(seed,x,y,count) & (1u64 << slot) != 0)
        == (seed & (1u64 << slot) != 0
            || trial_hits(trial_mask(x,y,8,count),y,8,slot)
            || trial_hits(trial_mask(x,y,9,count),y,9,slot)
            || trial_hits(trial_mask(x,y,12,count),y,12,slot)
            || trial_hits(trial_mask(x,y,13,count),y,13,slot)),
{
    let a = trial_slots(seed,trial_mask(x,y,8,count),y,8);
    let b = trial_slots(a,trial_mask(x,y,9,count),y,9);
    let c = trial_slots(b,trial_mask(x,y,12,count),y,12);
    trial_bit(trial_mask(x,y,8,count),y,8,seed,slot);
    trial_bit(trial_mask(x,y,9,count),y,9,a,slot);
    trial_bit(trial_mask(x,y,12,count),y,12,b,slot);
    trial_bit(trial_mask(x,y,13,count),y,13,c,slot);
}

pub proof fn trial_mask_exact(x: u64, y: u64, count: nat, g: u64, j: u64)
    requires y > 0, count <= 64, j < 64, g == 8 || g == 9 || g == 12 || g == 13,
    ensures ((trial_mask(x,y,g,count) & (1u64 << j)) != 0)
        == (exists |k:u64| k < count &&
            (trial_column(#[trigger] trial_word(x,y,k),y,j) & 13u64) == g),
    decreases count,
{
    if count == 0 {
        assert(0u64 & (1u64 << j) == 0) by(bit_vector);
    } else {
        let i = (count-1) as nat;
        let k = i as u64;
        let n = trial_word(x,y,k);
        trial_mask_exact(x,y,i,g,j);
        trial_borrow(n,y,j);
        let c = n ^ y ^ n.wrapping_sub(y);
        let a = trial_mask(x,y,g,i);
        let b = trial_group(n,y,g);
        let col = trial_column(n,y,j);
        assert((b & (1u64 << j) != 0) == (col & 13u64 == g)) by(bit_vector)
            requires g == 8 || g == 9 || g == 12 || g == 13, j < 64,
                b == if g == 8 { (n | c) ^ u64::MAX } else if g == 9 { (n | c) ^ n }
                     else if g == 12 { (n | c) ^ c } else { n & c },
                col == (8u64 | (if n & (1u64 << j) != 0 {4u64} else {0u64})
                    | (if y & (1u64 << j) != 0 {2u64} else {0u64})
                    | (if c & (1u64 << j) != 0 {1u64} else {0u64}));
        assert(((a|b) & (1u64 << j) != 0) == (a & (1u64 << j) != 0 || b & (1u64 << j) != 0))
            by(bit_vector);
        assert(trial_mask(x,y,g,count) == a|b);
        if (a|b) & (1u64 << j) == 0 {
            assert forall |u:u64| u < count implies
                (trial_column(#[trigger] trial_word(x,y,u),y,j) & 13u64) != g by {
                if u < i {} else { assert(u == k); }
            }
        } else if (a & (1u64 << j)) != 0 {
            let u = choose |u:u64| u < i &&
                (trial_column(#[trigger] trial_word(x,y,u),y,j) & 13u64) == g;
            assert(u < count);
        }
    }
}

proof fn set_column(m: u64, i: u64) -> (j: u64)
    requires i < 64, m >> i != 0,
    ensures j < 64, m & (1u64 << j) != 0,
    decreases 64-i,
{
    if m & (1u64 << i) != 0 { i } else {
        assert(i < 63 && m >> ((i+1) as u64) != 0) by(bit_vector)
            requires i < 64, m >> i != 0, m & (1u64 << i) == 0;
        set_column(m,(i+1) as u64)
    }
}

pub proof fn trial_hit_exact(x:u64, y:u64, count:nat, g:u64, slot:u64)
    requires y > 0, count <= 64, g == 8 || g == 9 || g == 12 || g == 13,
        slot == g || slot == g+2,
    ensures trial_hits(trial_mask(x,y,g,count),y,g,slot) ==
        (exists |k:u64,j:u64| k < count && j < 64 &&
            #[trigger] trial_column(trial_word(x,y,k),y,j) == slot),
{
    let m = trial_mask(x,y,g,count);
    let bits = if slot == g { (m | y) ^ y } else { m & y };
    if bits != 0 {
        assert(bits >> 0u64 != 0) by(bit_vector) requires bits != 0;
        let j = set_column(bits,0);
        trial_mask_exact(x,y,count,g,j);
        assert(m & (1u64 << j) != 0 && ((slot == g) == (y & (1u64 << j) == 0)))
            by(bit_vector) requires bits & (1u64 << j) != 0,
                bits == if slot == g { (m | y) ^ y } else { m & y };
        let k = choose |k:u64| k < count &&
            (trial_column(#[trigger] trial_word(x,y,k),y,j) & 13u64) == g;
        let col = trial_column(trial_word(x,y,k),y,j);
        let n = trial_word(x,y,k);
        let lo = (1u64 << j).wrapping_sub(1);
        assert(col == slot) by(bit_vector)
            requires col & 13u64 == g, slot == g || slot == g+2,
                ((slot == g) == (y & (1u64 << j) == 0)),
                col == (8u64 | (if n & (1u64 << j) != 0 {4u64} else {0u64})
                    | (if y & (1u64 << j) != 0 {2u64} else {0u64})
                    | (if (n & lo) < (y & lo) {1u64} else {0u64}));
    } else {
        assert forall |k:u64,j:u64| k < count && j < 64 implies
            #[trigger] trial_column(trial_word(x,y,k),y,j) != slot by {
            trial_mask_exact(x,y,count,g,j);
            let n = trial_word(x,y,k);
            if trial_column(n,y,j) == slot {
                assert(slot & 13u64 == g) by(bit_vector) requires slot == g || slot == g+2,
                    g == 8 || g == 9 || g == 12 || g == 13;
                assert(m & (1u64 << j) != 0);
                let lo = (1u64 << j).wrapping_sub(1);
                assert(false) by(bit_vector) requires bits == 0, m & (1u64 << j) != 0,
                    bits == if slot == g { (m | y) ^ y } else { m & y },
                    slot == (8u64 | (if n & (1u64 << j) != 0 {4u64} else {0u64})
                        | (if y & (1u64 << j) != 0 {2u64} else {0u64})
                        | (if (n & lo) < (y & lo) {1u64} else {0u64})),
                    slot == g || slot == g+2,
                    g == 8 || g == 9 || g == 12 || g == 13;
            }
        }
    }
}

/// Start with the original operands. Guard and final arithmetic slots are
/// already in seed when long_div calls trial_slots for the four groups.
pub proof fn division_trial_slots(
    op: u64, x: u64, y: u64, z: u64, seed: u64, slot: u64,
)
    requires division_domain(op, x, y, z), slot < 64,
    ensures ({
        let t = (x as int - division_offset(op)) as u64;
        let n = trial_word(t, y, 0);
        &&& (if n < y { n as int } else { n as int - y as int }) + division_offset(op)
            == division_remainder(op, x, y)
        &&& (trial_board(seed, t, y, 64) & (1u64 << slot) != 0)
            == (seed & (1u64 << slot) != 0 ||
                (8 <= slot < 16 && exists |k: u64, j: u64| k < 64 && j < 64 &&
                    #[trigger] trial_column(trial_word(t, y, k), y, j) == slot))
    }),
{
    canonical_division_pair(op, x, y, z);
    let t = (x as int - division_offset(op)) as u64;
    trial_exact(t, y, 0);
    assert(t >> 0u64 == t) by(bit_vector);
    let n = trial_word(t, y, 0);
    let q = t as int / (2 * y as int);
    lemma_fundamental_div_mod(t as int, 2 * y as int);
    lemma_mod_bound(t as int, 2 * y as int);
    let next = if n < y { 2*q } else { 2*q + 1 };
    let r = if n < y { n as int } else { n as int - y as int };
    assert(next * y as int + r == q * (2 * y as int) + n as int)
        by(nonlinear_arith) requires next == if n < y { 2*q } else { 2*q + 1 },
            r == if n < y { n as int } else { n as int - y as int };
    lemma_fundamental_div_mod_converse(t as int, y as int, next, r);
    trial_board_exact(seed, t, y, 64, slot);
    if 8 <= slot < 16 {
        let g = if slot == 8 || slot == 10 { 8u64 }
            else if slot == 9 || slot == 11 { 9u64 }
            else if slot == 12 || slot == 14 { 12u64 } else { 13u64 };
        trial_hit_exact(t, y, 64, g, slot);
    }
}

} // verus!

/// Evaluate quot, rem, div or mod on resolved words.
///
/// `None` indicates an invalid input or an opcode outside this evaluator's scope.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> division_domain(op, x, y, z),
        result.is_some() ==> {
            let q = division_quotient(op, x, y);
            let r = division_remainder(op, x, y);
            &&& division_pair(op, x, y, z, q, r)
            &&& result.unwrap() as int == if op == 11 || op == 30 { q } else { r }
        },
))]
pub fn eval_division(op: u64, x: u64, y: u64, z: u64) -> Option<u64> {
    if z != 0 || y == 0 || ((op == 11 || op == 12) && x == 0) {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if division_domain(op, x, y, z) {
            canonical_division_pair(op, x, y, z);
        }
    }
    Some(match op {
        11 => (x - 1) / y,
        12 => (x - 1) % y + 1,
        30 => x / y,
        31 => x % y,
        _ => return None,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
/// The first k iterations of long_div fill the quotient from low to high.
pub open spec fn quotient_bits(x: u64, y: u64, k: nat) -> u64
    recommends y > 0,
{
    if k >= 64 { x / y } else { (x / y) & (1u64 << (k as u64)).wrapping_sub(1) }
}

proof fn quotient_shift(x: u64, y: u64, k: u64)
    requires y > 0, k < 64,
    ensures (x / y) >> k == (x >> k) / y,
    decreases k,
{
    let q = x / y;
    if k == 0 {
        assert(x >> 0u64 == x && q >> 0u64 == q) by(bit_vector);
    } else {
        let j = (k-1) as u64;
        quotient_shift(x,y,j);
        assert(x >> k == (x >> j) / 2u64 && q >> k == (q >> j) / 2u64)
            by(bit_vector) requires k < 64, 0 < k, j == (k-1) as u64;
        let p = (x >> j) as int;
        vstd::arithmetic::div_mod::lemma_div_denominator(p,y as int,2);
        vstd::arithmetic::div_mod::lemma_div_denominator(p,2,y as int);
    }
}

pub proof fn quotient_bit_step(x: u64, y: u64, k: u64)
    requires y > 0, k < 64,
    ensures
        quotient_bits(x,y,k as nat + 1) == if trial_word(x,y,k) < y {
            quotient_bits(x,y,k as nat)
        } else {
            quotient_bits(x,y,k as nat) | (1u64 << k)
        },
        quotient_bits(x,y,0) == 0,
        quotient_bits(x,y,64) == x / y,
{
    quotient_shift(x,y,k);
    trial_exact(x,y,k);
    let p = (x >> k) as int;
    let d = y as int;
    let h = p / (2*d);
    let r = p % (2*d);
    lemma_fundamental_div_mod(p,2*d);
    lemma_mod_bound(p,2*d);
    if r < d {
        assert(p == d*(2*h)+r) by(nonlinear_arith) requires p == (2*d)*h+r;
        lemma_fundamental_div_mod_converse(p,d,2*h,r);
    } else {
        assert(p == d*(2*h+1)+(r-d)) by(nonlinear_arith) requires p == (2*d)*h+r;
        lemma_fundamental_div_mod_converse(p,d,2*h+1,r-d);
    }
    let q = x / y;
    assert(((q >> k) % 2u64 == 0) == (trial_word(x,y,k) < y));
    assert(q & (1u64 << 0u64).wrapping_sub(1) == 0) by(bit_vector);
    let low = q & (1u64 << k).wrapping_sub(1);
    assert((if k == 63 { q } else { q & (1u64 << ((k+1) as u64)).wrapping_sub(1) })
        == if (q >> k) % 2u64 == 0 { low } else { low | (1u64 << k) })
        by(bit_vector) requires k < 64, low == q & (1u64 << k).wrapping_sub(1);
}
}
