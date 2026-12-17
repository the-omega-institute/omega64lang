#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Charge the actual serialized bytes before publishing any file.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() <==> size<=left,
        r.is_some() ==> r.unwrap() as int + size as int == left,
))]
pub fn charge(left: usize, size: usize) -> Option<usize> {
    left.checked_sub(size)
}
