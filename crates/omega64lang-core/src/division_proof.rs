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
