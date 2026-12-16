#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
