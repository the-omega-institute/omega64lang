#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub mod execute;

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
