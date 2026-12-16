// This module is also emitted verbatim in a standalone program.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Construct each output bit from its row and column.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires op==1 || op==2 || op==3 || op==15 || op==19,
    ensures op==15 && x==0 && y!=0 ==> r==0,
))]
fn board(op: u64, x: u64, y: u64) -> u64 {
    let mut out = 0u64;
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=64, op==15 && x==0 && y!=0 ==> out==0,
        decreases 64-i,
    ))]
    while i < 64 {
        let row = i / 8;
        let col = i % 8;
        #[cfg(verus_keep_ghost)]
        proof! { assert(x==0 ==> x&i==0) by(bit_vector); }
        let bit = match op {
            1 => row == col && (x >> i) & 1 == 1,
            2 => row != col && (x >> i) & 1 == 1,
            3 => (x >> (8 * col + row)) & 1 == 1,
            15 => (x & i) == y,
            _ => (i & (i << 1)) == 0,
        };
        if bit {
            out |= 1u64 << i;
        }
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r<=30,
))]
fn eyes(x: u64) -> u64 {
    let mut i = 0;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=i<=30,
        decreases 30-i,
    ))]
    while i < 30 {
        if (x >> (2 * i)) & 3 == 0 {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Validate all six digits before interpreting a miss or a carry.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> y < 1152921504606846976 && z < 1152921504606846976,
            flag && r.is_some() ==> r.unwrap()<=1,
))]
fn transition(x: u64, y: u64, z: u64, flag: bool) -> Option<u64> {
    if y >= 0x1000_0000_0000_0000 || z >= 0x1000_0000_0000_0000 {
        return None;
    }
    let mut next = (x >> 60) << 60;
    let mut miss = false;
    let mut overflow = false;
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=6, y<1152921504606846976, z<1152921504606846976,
        decreases 6-i,
    ))]
    while i < 6 {
        let shift = i * 10;
        let e = (x >> shift) % 1024;
        let a = (y >> shift) % 1024;
        let d = (z >> shift) % 1024;
        if e >= 512 || a >= 512 || d >= 512 {
            return None;
        }
        if e < d {
            miss = true;
        } else {
            let digit = e - d + a;
            if digit >= 512 {
                overflow = true;
            } else {
                next |= digit << shift;
            }
        }
        i += 1;
    }
    if miss {
        Some(if flag { 0 } else { x })
    } else if overflow {
        None
    } else {
        Some(if flag { 1 } else { next })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i<4,
    ensures -32768<=r<32768,
))]
fn signed(w: u64, i: u64) -> i64 {
    let n = ((w >> ((3 - i) * 16)) % 65536) as i64;
    if n >= 32768 {
        n - 65536
    } else {
        n
    }
}

// The product of basis vectors i,j contributes to component i XOR j.
// Cyclic vector pairs have positive sign. Reversed and equal pairs have negative sign.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires k<4,
    ensures -4294967296<=r<=4294967296,
))]
fn component(x: u64, y: u64, k: u64, conjugate: bool) -> i64 {
    let mut sum = 0i64;
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=4, k<4, -1073741824*i<=sum<=1073741824*i,
        decreases 4-i,
    ))]
    while i < 4 {
        #[cfg(verus_keep_ghost)]
        proof! { assert((i^k)<4) by(bit_vector) requires i<4, k<4; }
        let j = i ^ k;
        let a = signed(x, i);
        let b = signed(y, j);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(-1073741824<=a*b<=1073741824) by(nonlinear_arith)
                requires -32768<=a<=32767, -32768<=b<=32767;
        }
        let negative = i != 0 && j != 0 && j != i % 3 + 1;
        if negative != (conjugate && i != 0) {
            sum -= a * b;
        } else {
            sum += a * b;
        }
        i += 1;
    }
    sum
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> r.unwrap()<60 && r.unwrap()%3==x && r.unwrap()%4==y && r.unwrap()%5==z,
))]
fn residues(x: u64, y: u64, z: u64) -> Option<u64> {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=60,
        decreases 60-n,
    ))]
    while n < 60 {
        if n % 3 == x && n % 4 == y && n % 5 == z {
            return Some(n);
        }
        n += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires y>0,
    ensures r>=1,
))]
fn divisions(mut x: u64, mut y: u64) -> u64 {
    let mut n = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1<=n, y>0, n as int+y as int<=u64::MAX as int+1,
        decreases y,
    ))]
    while x % y != 0 {
        let r = x % y;
        x = y;
        y = r;
        n += 1;
    }
    n
}

/// Execute a closed, resolved instruction. Noncanonical unused slots fail.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> 1<=op<=33,
        r.is_some() && (op==28 || op==29) ==> y<64,
        r.is_some() && (op==11 || op==12) ==> x>0 && y>0,
        r.is_some() && (op==7 || op==8) ==> y<1152921504606846976 && z<1152921504606846976,
        r.is_some() && op==13 ==> r.unwrap()<60 && r.unwrap()%3==x && r.unwrap()%4==y && r.unwrap()%5==z,
        r.is_some() && op==8 ==> r.unwrap()<=1,
        r.is_some() && op==6 ==> r.unwrap()<=30,
))]
pub fn execute(op: u64, x: u64, y: u64, z: u64) -> Option<u64> {
    let used = match op {
        19 => 0,
        1..=4 | 6 | 17 | 18 | 20 | 32 => 1,
        7 | 8 | 10 | 13 | 33 => 3,
        _ => 2,
    };
    if (used < 3 && z != 0) || (used < 2 && y != 0) || (used == 0 && x != 0) {
        return None;
    }
    Some(match op {
        1..=3 | 19 => board(op, x, y),
        4 => x.count_ones() as u64,
        5 if y < 64 => (((x >> 60) ^ 8) << 60) | ((x & 0x003f_ffff_ffff_ffff) << 6) | y,
        6 => eyes(x),
        7 | 8 => return transition(x, y, z, op == 8),
        9 | 10 | 33 => {
            if z >= 4 {
                return None;
            }
            component(x, y, z, op != 33) as u64
        }
        11 if x != 0 && y != 0 => (x - 1) / y,
        12 if x != 0 && y != 0 => {
            if x % y == 0 {
                y
            } else {
                x % y
            }
        }
        13 => return residues(x, y, z),
        14 if y != 0 => divisions(x, y),
        15 if x < 64 && y < 64 && (x & y) == y => board(op, x, y),
        16 if x < 8 && y < 8 => x | ((x ^ y) << 3),
        17 if x < 64 => (x / 8).count_ones() as u64,
        18 if x < 64 => x ^ (x / 8),
        20 => x & 0x0e38_e38e_38e3_8e38,
        21 | 25 => x & y,
        22 => ((x as u128) + (y as u128)) as u64,
        23 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(0<=x*y<=340282366920938463463374607431768211455) by(nonlinear_arith)
                    requires 0<=x<=18446744073709551615, 0<=y<=18446744073709551615;
            }
            ((x as u128) * (y as u128)) as u64
        }
        24 => ((x as i128) - (y as i128)) as u64,
        26 => x | y,
        27 => x ^ y,
        28 if y < 64 => x << y,
        29 if y < 64 => x >> y,
        30 if y != 0 => x / y,
        31 if y != 0 => x % y,
        32 => (-(x as i128)) as u64,
        _ => return None,
    })
}
