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
pub mod business_graph;
pub mod business_bounds;
pub mod business_render;
mod bounds;
pub mod division_proof;
#[cfg(verus_keep_ghost)]
mod native_k5;
#[cfg(verus_keep_ghost)]
mod native_laws;
#[cfg(verus_keep_ghost)]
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

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> 1<=op<=33 && slot<3,
        ok && op==19 ==> !edge && value==0,
        ok && (op==30 || op==31) && slot==1 ==> value>0,
))]
pub fn admissible(op: u64, slot: u64, value: u64, edge: bool) -> bool {
    if op == 0 || op > 33 || slot >= 3 {
        return false;
    }
    let used = match op {
        19 => 0,
        1..=4 | 6 | 17 | 18 | 20 | 32 => 1,
        7 | 8 | 10 | 13 | 33 => 3,
        _ => 2,
    };
    if slot >= used {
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

/// A decimal or hexadecimal digit extends a word only if the whole value fits.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> (base==10 || base==16) && digit<base &&
        r.unwrap() as int == old_value as int * base as int + digit as int,
))]
pub fn append(old_value: u64, base: u64, digit: u64) -> Option<u64> {
    if (base != 10 && base != 16) || digit >= base {
        return None;
    }
    old_value.checked_mul(base)?.checked_add(digit)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> s.len()>0 && (base==10 || base==16),
))]
pub fn number(s: &[u8], base: u64) -> Option<u64> {
    if s.len() == 0 {
        return None;
    }
    let mut i = 0;
    let mut v = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=s.len(), i>0 ==> base==10 || base==16,
        decreases s.len()-i,
    ))]
    while i < s.len() {
        let b = s[i];
        let d = match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => 10 + b - b'a',
            b'A'..=b'F' => 10 + b - b'A',
            _ => return None,
        };
        v = append(v, base, d as u64)?;
        i += 1;
    }
    Some(v)
}

#[cfg_attr(verus_keep_ghost, verus_spec(mask =>
    ensures x ^ mask == value,
))]
pub fn changes(x: u64, value: u64) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! { assert(x ^ (x ^ value) == value) by(bit_vector); }
    x ^ value
}
