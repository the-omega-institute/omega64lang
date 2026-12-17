#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const K5_ROWS: usize = 4096;

/// A length mismatch is reported at the end of the common prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_none() <==> expected@ =~= actual@,
        result.is_some() ==> {
            let first = result.unwrap() as int;
            &&& 0 <= first <= expected.len()
            &&& 0 <= first <= actual.len()
            &&& forall |i: int| 0 <= i < first ==> #[trigger] expected@[i] == actual@[i]
            &&& if first < expected.len() && first < actual.len() {
                expected@[first] != actual@[first]
            } else {
                expected.len() != actual.len()
            }
        },
))]
pub fn first_difference(expected: &[u8], actual: &[u8]) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= expected.len(), i <= actual.len(),
            forall |k: int| 0 <= k < i ==> #[trigger] expected@[k] == actual@[k],
        decreases expected.len() - i,
    ))]
    while i < expected.len() && i < actual.len() {
        if expected[i] != actual[i] {
            return Some(i);
        }
        i += 1;
    }
    if expected.len() == actual.len() {
        None
    } else {
        Some(i)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result <==> depth == expected,
))]
pub fn stack_matches(depth: usize, expected: usize) -> bool {
    depth == expected
}

/// Consume the operands and check that every pushed word fits the stack.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> take <= depth && depth as int - take as int + give as int <= limit,
        result.is_some() ==> result.unwrap() as int == depth as int - take as int + give as int,
))]
pub fn stack_after(depth: usize, take: usize, give: usize, limit: usize) -> Option<usize> {
    let base = crate::charge(depth, take)?;
    let free = crate::charge(limit, base)?;
    crate::charge(free, give)?;
    Some(base + give)
}

/// Report the used quota after a successful charge.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> used as int + added as int <= limit,
        result.is_some() ==> result.unwrap() as int == used as int + added as int,
))]
pub fn charge_used(limit: usize, used: usize, added: usize) -> Option<usize> {
    let free = crate::charge(limit, used)?;
    let remaining = crate::charge(free, added)?;
    Some(limit - remaining)
}

#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures fits <==> rows as int + next as int <= K5_ROWS,
))]
pub fn segment_fits(rows: usize, next: usize) -> bool {
    charge_used(K5_ROWS, rows, next).is_some()
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    ensures valid <==> 0 < index < buffers,
))]
pub fn valid_handle(index: usize, buffers: usize) -> bool {
    index != 0 && index < buffers
}

#[cfg_attr(verus_keep_ghost, verus_spec(space =>
    ensures space <==> byte == 9 || byte == 10 || byte == 13 || byte == 32,
))]
pub fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == if word == 0 { 0u64 } else { 1u64 },
))]
pub fn nonzero(word: u64) -> u64 {
    if word == 0 {
        0
    } else {
        1
    }
}

/// Classify the first and subsequent bytes of a procedure identifier.
#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    ensures valid <==> (97 <= byte <= 122) || (!first && (48 <= byte <= 57 || byte == 95)),
))]
pub fn identifier_byte(byte: u8, first: bool) -> bool {
    matches!(byte, b'a'..=b'z') || (!first && matches!(byte, b'0'..=b'9' | b'_'))
}

/// Compute the procedure word result before constructing the K5 witness.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() <==> op <= 11 && ((op != 3 && op != 4) || y != 0),
        r.is_some() ==> {
            let out = r.unwrap();
            &&& op == 0 ==> out as int == (x as int + y as int) % 0x10000000000000000
            &&& op == 1 ==> out as int == (x as int - y as int) % 0x10000000000000000
            &&& op == 2 ==> out as int == (x as int * y as int) % 0x10000000000000000
            &&& op == 3 ==> out == x / y
            &&& op == 4 ==> out == x % y
            &&& op == 5 ==> out == if y < 64 { x << y } else { 0u64 }
            &&& op == 6 ==> out == if y < 64 { x >> y } else { 0u64 }
            &&& op == 7 ==> out == x & y
            &&& op == 8 ==> out == x | y
            &&& op == 9 ==> out == x ^ y
            &&& op == 10 ==> out == if x == y { 1u64 } else { 0u64 }
            &&& op == 11 ==> out == if x < y { 1u64 } else { 0u64 }
        },
))]
pub fn word_binary(op: usize, x: u64, y: u64) -> Option<u64> {
    Some(match op {
        0 => x.wrapping_add(y),
        1 => x.wrapping_sub(y),
        2 => x.wrapping_mul(y),
        3 if y != 0 => x / y,
        4 if y != 0 => x % y,
        5 => {
            if y < 64 {
                x << y
            } else {
                0
            }
        }
        6 => {
            if y < 64 {
                x >> y
            } else {
                0
            }
        }
        7 => x & y,
        8 => x | y,
        9 => x ^ y,
        10 => {
            if x == y {
                1
            } else {
                0
            }
        }
        11 => {
            if x < y {
                1
            } else {
                0
            }
        }
        _ => return None,
    })
}

/// The value stack is shared by all active calls. A suspended caller must
/// leave room for its one return word after transferring its arguments.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() <==> (1 <= depth < 128
        && prefix as int <= (depth as int - 1) * 127
        && args <= local <= 128 && local as int - args < 128),
        out.is_some() ==> {
            &&& out.unwrap() as int + args == prefix as int + local
            &&& out.unwrap() as int <= depth as int * 127
            &&& out.unwrap() as int + 128 <= 16384
            &&& out.unwrap() as int + 1 <= prefix as int + 128
        },
))]
pub fn call_prefix(depth: usize, prefix: usize, local: usize, args: usize) -> Option<usize> {
    if depth == 0 || depth >= 128 || prefix > (depth - 1) * 127 || local > 128 {
        return None;
    }
    let kept = crate::charge(local, args)?;
    if kept >= 128 {
        return None;
    }
    Some(prefix + kept)
}
