#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(test, verus_keep_ghost))]
pub mod execute;

pub mod audit_rules;
pub mod buffer_rules;
pub mod control;
pub mod procedure;
pub mod mode_heap;
pub mod procedure_render;
pub mod front_guard;
#[cfg(verus_keep_ghost)]
#[path = "procedure_render/buffers.rs"]
mod buffer_views;
pub mod business_graph;
pub mod business_input;
pub mod business_bounds;
pub mod mode_transfer;
pub mod business_render;
pub mod business_verdict;
#[cfg(not(verus_keep_ghost))]
pub mod business_runtime;
mod bounds;
pub mod division_proof;
pub mod scalar_closure;
mod native_k5;
#[cfg(verus_keep_ghost)]
mod native_laws;
mod native_proof;
pub use bounds::charge;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    Next(usize),
    Apply,
    Halt,
}

/// One guard in an ordered scan. The caller must start each round at zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() <==> index<len && hit<=1,
        r == Some(Decision::Apply) <==> index<len && hit==1,
        r == Some(Decision::Halt) <==> index+1==len && hit==0,
        index+1<len && hit==0 ==> r == Some(Decision::Next((index+1) as usize)),
))]
pub fn decide(index: usize, len: usize, hit: u64) -> Option<Decision> {
    if index >= len || hit > 1 {
        return None;
    }
    Some(if hit == 1 {
        Decision::Apply
    } else if index + 1 == len {
        Decision::Halt
    } else {
        Decision::Next(index + 1)
    })
}

/// Resolve only a literal or a prior ordinal. The physical line is one-based.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> prior.len()<4096 && prior.len()<line<=524288,
        r.is_some() && edge ==> raw<prior.len() && r.unwrap()==prior@[raw as int],
        r.is_some() && !edge ==> r.unwrap()==raw,
))]
pub fn bind(prior: &[u64], line: usize, raw: u64, edge: bool) -> Option<u64> {
    if prior.len() >= 4096 || prior.len() >= line || line > 524288 {
        return None;
    }
    if !edge {
        return Some(raw);
    }
    if raw >= prior.len() as u64 {
        return None;
    }
    Some(prior[raw as usize])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == business_graph::machine_arity(op),
))]
fn slot_arity(op: u64) -> u64 {
    match op {
        19 => 0,
        1..=4 | 6 | 17 | 18 | 20 | 32 => 1,
        7 | 8 | 10 | 13 | 33 => 3,
        _ => 2,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == business_graph::accepts_slot(op, slot, value, edge),
        ok ==> 1<=op<=33 && slot<3,
        ok && op==19 ==> !edge && value==0,
        ok && (op==30 || op==31) && slot==1 ==> value>0,
))]
pub fn admissible(op: u64, slot: u64, value: u64, edge: bool) -> bool {
    if op == 0 || op > 33 || slot >= 3 {
        return false;
    }
    if slot >= slot_arity(op) {
        return !edge && value == 0;
    }
    match op {
        5 | 28 | 29 => slot != 1 || value < 64,
        10 | 33 => slot != 2 || value < 4,
        11 | 12 => value > 0,
        13 => value < 3 + slot,
        14 | 30 | 31 => slot != 1 || value > 0,
        15 | 17 | 18 => value < 64,
        16 => value < 8,
        _ => true,
    }
}

/// A literal takes its view from the receiving slot. References carry a view.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Layout {
    Matrix,
    Board,
    Cell,
    Slots,
    Prime,
    Bool,
    Signed,
    Word,
}

#[cfg(verus_keep_ghost)]
verus! {

use Layout::*;

enum SlotViews {
    Only(Layout),
    BoardFamily,
    Scalar,
    Any,
}

// The receiving slots in source order. Canonical padding and word values
// belong to the separate arity and numeric checks.
spec fn slot_views(op: u64) -> (SlotViews, SlotViews, SlotViews) {
    let w = SlotViews::Only(Word);
    let board = SlotViews::BoardFamily;
    let scalar = SlotViews::Scalar;
    let any = SlotViews::Any;
    match op {
        1..=3 => (SlotViews::Only(Matrix), w, w),
        4 => (board, w, w),
        5 | 6 | 20 => (SlotViews::Only(Slots), w, w),
        7 | 8 => (SlotViews::Only(Prime), SlotViews::Only(Prime), SlotViews::Only(Prime)),
        17 | 18 => (SlotViews::Only(Cell), w, w),
        21 => (board, board, w),
        22..=24 => (scalar, scalar, w),
        25..=27 => (any, any, w),
        28 | 29 => (any, w, w),
        32 => (scalar, w, w),
        _ => (w, w, w),
    }
}

spec fn accepts_view(slot: SlotViews, input: Option<Layout>) -> bool {
    match input {
        None => true,
        Some(view) => match slot {
            SlotViews::Only(required) => view == required,
            SlotViews::BoardFamily => view == Board || view == Matrix,
            SlotViews::Scalar => view == Word || view == Bool || view == Signed,
            SlotViews::Any => true,
        },
    }
}

spec fn pair_checked(op: u64) -> bool {
    op == 21 || 25 <= op <= 27
}

spec fn result_view(op: u64, x: Option<Layout>, y: Option<Layout>) -> Layout {
    let from_right = pair_checked(op) && x.is_none();
    let matrix = x == Some(Matrix) || (from_right && y == Some(Matrix));
    let board = x == Some(Board) || (from_right && y == Some(Board));
    match op {
        1..=3 => Matrix,
        5 | 20 => Slots,
        7 => Prime,
        8 => Bool,
        9 | 10 | 33 => Signed,
        15 | 19 => Board,
        16 | 18 => Cell,
        21 => if matrix { Matrix } else { Board },
        25..=29 => if matrix { Matrix } else if board { Board } else { Word },
        _ => Word,
    }
}

/// Language view semantics, including the front end's first-error order.
/// Opcodes outside 1..=33 have the Rust helper's plain-word fallback.
pub closed spec fn layout_spec(
    op: u64, x: Option<Layout>, y: Option<Layout>, z: Option<Layout>,
) -> Result<Layout, usize> {
    let (a, b, c) = slot_views(op);
    if !accepts_view(c, z) { Err(3) }
    else if !accepts_view(a, x) { Err(1) }
    else if !accepts_view(b, y) || (pair_checked(op) && x.is_some() && y.is_some() && x != y) {
        Err(2)
    }
    else { Ok(result_view(op, x, y)) }
}

} // verus!

/// Validate resolved edges and classify the result. Slot errors are one-based.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == layout_spec(op, x, y, z),
))]
pub fn layout(
    op: u64,
    x: Option<Layout>,
    y: Option<Layout>,
    z: Option<Layout>,
) -> Result<Layout, usize> {
    use crate::Layout::*;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(layout_spec); }
    // Arity and canonical zero padding are checked by admissible.
    if let Some(c) = z {
        let ok = match op {
            7 | 8 => matches!(c, Prime),
            _ => matches!(c, Word),
        };
        if !ok {
            return Err(3);
        }
    }
    let scalar_x = matches!(x, None | Some(Word) | Some(Bool) | Some(Signed));
    let scalar_y = matches!(y, None | Some(Word) | Some(Bool) | Some(Signed));
    if let Some(a) = x {
        let ok = match op {
            1..=3 => matches!(a, Matrix),
            4 | 21 => matches!(a, Board | Matrix),
            5 | 6 | 20 => matches!(a, Slots),
            7 | 8 => matches!(a, Prime),
            17 | 18 => matches!(a, Cell),
            22..=24 | 32 => scalar_x,
            25..=29 => true,
            _ => matches!(a, Word),
        };
        if !ok {
            return Err(1);
        }
    }
    if let Some(b) = y {
        let ok = match op {
            7 | 8 => matches!(b, Prime),
            21 => matches!(b, Board | Matrix),
            22..=24 => scalar_y,
            25..=27 => true,
            _ => matches!(b, Word),
        };
        if !ok {
            return Err(2);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let (a, b, c) = slot_views(op);
        assert(accepts_view(a, x));
        assert(accepts_view(b, y));
        assert(accepts_view(c, z));
    }
    if op == 21 || op >= 25 && op <= 27 {
        if let (Some(a), Some(b)) = (x, y) {
            let same = matches!(
                (a, b),
                (Matrix, Matrix) | (Board, Board) | (Cell, Cell) | (Slots, Slots)
                    | (Prime, Prime) | (Bool, Bool) | (Signed, Signed) | (Word, Word)
            );
            if !same {
                return Err(2);
            }
        }
    }
    let view = match op {
        1..=3 => Matrix,
        5 | 20 => Slots,
        7 => Prime,
        8 => Bool,
        9 | 10 | 33 => Signed,
        15 | 19 => Board,
        16 | 18 => Cell,
        21 | 25..=29 => {
            let source = if x.is_some() || op >= 28 { x } else { y };
            match source {
                Some(Matrix) => Matrix,
                Some(Board) => Board,
                _ if op == 21 => Board,
                _ => Word,
            }
        }
        _ => Word,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(!(pair_checked(op) && x.is_some() && y.is_some() && x != y));
        assert(view == result_view(op, x, y));
    }
    Ok(view)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumberError {
    Base,
    Empty,
    Digit(usize),
    Overflow(usize),
}

#[cfg(verus_keep_ghost)]
verus! {

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_small_mod};
use vstd::arithmetic::mul::lemma_mul_inequality;

pub open spec fn ascii_digit(word: u64) -> u64 {
    if 48 <= word <= 57 { (word - 48) as u64 }
    else if 65 <= word <= 70 { (word - 55) as u64 }
    else if 97 <= word <= 102 { (word - 87) as u64 }
    else { 16 }
}

pub open spec fn supported_radix(base: u64) -> bool {
    base == 10 || base == 16
}

/// Unbounded value of the processed prefix of the digit string.
pub open spec fn numeral(s: Seq<u8>, start: int, stop: int, base: u64) -> int
    decreases stop - start,
{
    if stop <= start { 0 }
    else { numeral(s, start, stop - 1, base) * base + ascii_digit(s[stop - 1] as u64) }
}

pub open spec fn digits_in_base(s: Seq<u8>, start: int, stop: int, base: u64) -> bool {
    forall |j: int| start <= j < stop ==> ascii_digit((#[trigger] s[j]) as u64) < base
}

pub open spec fn number_valid(s: Seq<u8>, start: usize, base: u64) -> bool {
    &&& supported_radix(base)
    &&& start < s.len()
    &&& digits_in_base(s, start as int, s.len() as int, base)
    &&& numeral(s, start as int, s.len() as int, base) <= u64::MAX
}

pub open spec fn number_outcome(
    s: Seq<u8>, start: usize, base: u64, out: Result<u64, NumberError>,
) -> bool {
    &&& out.is_ok() == number_valid(s, start, base)
    &&& match out {
        Ok(word) => word as int == numeral(s, start as int, s.len() as int, base),
        Err(NumberError::Base) => !supported_radix(base),
        Err(NumberError::Empty) => supported_radix(base) && start >= s.len(),
        Err(NumberError::Digit(i)) => {
            &&& supported_radix(base) && start <= i < s.len()
            &&& digits_in_base(s, start as int, i as int, base)
            &&& numeral(s, start as int, i as int, base) <= u64::MAX
            &&& ascii_digit(s[i as int] as u64) >= base
        },
        Err(NumberError::Overflow(i)) => {
            &&& supported_radix(base) && start <= i < s.len()
            &&& digits_in_base(s, start as int, i as int + 1, base)
            &&& numeral(s, start as int, i as int, base) <= u64::MAX
            &&& numeral(s, start as int, i as int + 1, base) > u64::MAX
        },
    }
}

pub open spec fn number_reads(length: int, start: int, out: Result<u64, NumberError>) -> int {
    match out {
        Ok(_) => length - start,
        Err(NumberError::Digit(i)) | Err(NumberError::Overflow(i)) => i as int - start + 1,
        _ => 0,
    }
}

pub open spec fn number_loop_entries(length: int, start: int, out: Result<u64, NumberError>) -> int {
    number_reads(length, start, out) + if out.is_ok() { 1int } else { 0int }
}

/// Prefix values cannot decrease. Thus a fitting prefix certifies every
/// earlier intermediate value, and overflow cannot be repaired by a suffix.
pub proof fn numeral_monotone(s: Seq<u8>, start: int, i: int, j: int, base: u64)
    requires 0 <= start <= i <= j <= s.len(), supported_radix(base),
    ensures 0 <= numeral(s, start, i, base) <= numeral(s, start, j, base),
    decreases j - start,
{
    if j > start {
        let prev = numeral(s, start, j - 1, base);
        if i == j {
            numeral_monotone(s, start, j - 1, j - 1, base);
        } else {
            numeral_monotone(s, start, i, j - 1, base);
        }
        assert(prev * base >= prev) by(nonlinear_arith) requires prev >= 0, base >= 1;
        assert(numeral(s, start, j, base) >= prev);
    }
}

proof fn threshold(old: u64, base: u64, digit: u64)
    requires supported_radix(base), digit < base,
    ensures
        (old as int <= (u64::MAX as int - digit as int) / (base as int))
        == (old as int * base + digit <= u64::MAX),
{
    let room = u64::MAX as int - digit as int;
    let divisor = base as int;
    let q = room / divisor;
    lemma_fundamental_div_mod(room, divisor);
    lemma_mod_bound(room, divisor);
    if old as int <= q {
        lemma_mul_inequality(old as int, q, divisor);
    } else {
        lemma_mul_inequality(q + 1, old as int, divisor);
        assert((q + 1) * divisor == q * divisor + divisor) by(nonlinear_arith);
    }
}

/// Match the numeric operations of words.o64 against the very word rules
/// the independent procedure replay uses. The source test pins their order.
fn number_word_step(old: u64, base: u64, digit: u64) -> (out: Option<u64>)
    requires supported_radix(base), digit < base,
    ensures
        out.is_some() == (old as int * base + digit <= u64::MAX),
        out.is_some() ==> out.unwrap() as int == old as int * base + digit,
{
    use crate::audit_rules::word_binary;
    let room = word_binary(1, u64::MAX, digit).unwrap();
    let bound = word_binary(3, room, base).unwrap();
    let overflow = word_binary(11, bound, old).unwrap();
    proof {
        lemma_small_mod((u64::MAX as int - digit as int) as nat, 0x10000000000000000nat);
        assert(room as int == u64::MAX as int - digit as int);
        threshold(old, base, digit);
    }
    if overflow != 0 {
        return None;
    }
    let product = word_binary(2, old, base).unwrap();
    let sum = word_binary(0, product, digit).unwrap();
    proof {
        lemma_small_mod((old as int * base) as nat, 0x10000000000000000nat);
        assert(product as int == old as int * base);
        lemma_small_mod((product as int + digit) as nat, 0x10000000000000000nat);
    }
    Some(sum)
}

pub open spec fn operand_prefix(s: Seq<u8>) -> (bool, usize, u64) {
    if s.len() >= 2 && s[0] == 48 && s[1] == 120 { (false, 2, 16) }
    else if s.len() != 0 && s[0] == 36 { (true, 1, 10) }
    else { (false, 0, 10) }
}

} // verus!

/// Match the digit primitive in words.o64, including its non-digit sentinel.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(d => ensures d == ascii_digit(word),))]
fn word_digit(word: u64) -> u64 {
    match word {
        48..=57 => word - 48,
        65..=70 => word - 55,
        97..=102 => word - 87,
        _ => 16,
    }
}

/// The guard in words.o64 runs before either word operation can wrap.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (supported_radix(base) && digit < base
        && old_value as int * base + digit <= u64::MAX),
        r.is_some() ==> r.unwrap() as int == old_value as int * base + digit,
))]
pub fn append(old_value: u64, base: u64, digit: u64) -> Option<u64> {
    if (base != 10 && base != 16) || digit >= base {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! { threshold(old_value, base, digit); }
    if old_value > (u64::MAX - digit) / base {
        return None;
    }
    Some(old_value * base + digit)
}

/// Numeric scan of words.o64 with the error cursor in the original token.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures number_outcome(s@, start, base, r),
        0 <= number_reads(s.len() as int, start as int, r) <= s.len(),
        start <= s.len() ==> number_reads(s.len() as int, start as int, r)
            <= s.len() as int - start as int,
        0 <= number_loop_entries(s.len() as int, start as int, r) <= s.len() as int + 1,
))]
pub fn number_from(s: &[u8], start: usize, base: u64) -> Result<u64, NumberError> {
    if base != 10 && base != 16 {
        return Err(NumberError::Base);
    }
    if start >= s.len() {
        return Err(NumberError::Empty);
    }
    let mut i = start;
    let mut value = 0;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost mut reads = 0int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= i <= s.len(), supported_radix(base),
            reads == i as int - start as int,
            value as int == numeral(s@, start as int, i as int, base),
            digits_in_base(s@, start as int, i as int, base),
        decreases s.len() - i,
    ))]
    while i != s.len() {
        let digit = word_digit(u64::from(s[i]));
        #[cfg(verus_keep_ghost)]
        proof! { reads = reads + 1; }
        if digit >= base {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(reads == number_loop_entries(s.len() as int, start as int, Err(NumberError::Digit(i))));
            }
            return Err(NumberError::Digit(i));
        }
        if let Some(next) = append(value, base, digit) {
            value = next;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                numeral_monotone(s@, start as int, i as int + 1, s.len() as int, base);
                assert(reads == number_loop_entries(s.len() as int, start as int, Err(NumberError::Overflow(i))));
            }
            return Err(NumberError::Overflow(i));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(reads + 1 == number_loop_entries(s.len() as int, start as int, Ok(value)));
    }
    Ok(value)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == number_valid(s@, 0, base),
        r.is_some() ==> r.unwrap() as int == numeral(s@, 0, s.len() as int, base),
))]
pub fn number(s: &[u8], base: u64) -> Option<u64> {
    match number_from(s, 0, base) {
        Ok(word) => Some(word),
        Err(_) => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == operand_prefix(token@),
))]
pub(crate) fn operand_radix(token: &[u8]) -> (bool, usize, u64) {
    let edge = !token.is_empty() && token[0] == b'$';
    let (start, base) = if token.len() >= 2 && token[0] == b'0' && token[1] == b'x' {
        (2, 16)
    } else {
        (if edge { 1 } else { 0 }, 10)
    };
    (edge, start, base)
}

/// Classify the original business token before consuming its digit suffix.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ({
        let (edge, start, radix) = operand_prefix(token@);
        &&& r.is_ok() == number_valid(token@, start, radix)
        &&& match r {
            Ok((actual_edge, word)) => actual_edge == edge
                && number_outcome(token@, start, radix, Ok(word)),
            Err(error) => number_outcome(token@, start, radix, Err(error)),
        }
    }),
))]
pub fn operand_number(token: &[u8]) -> Result<(bool, u64), NumberError> {
    let (edge, start, base) = operand_radix(token);
    match number_from(token, start, base) {
        Ok(word) => Ok((edge, word)),
        Err(error) => Err(error),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(mask =>
    ensures x ^ mask == value,
))]
pub fn changes(x: u64, value: u64) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! { assert(x ^ (x ^ value) == value) by(bit_vector); }
    x ^ value
}
