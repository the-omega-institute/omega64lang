//! Instructions of the selector functions that the return theorems need
//! and that had no table before. The attribute lets the proofs in other
//! modules read the entries.
use super::*;

/// Call(0) stands for between.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const COLUMN_KIND: [Kind; 99] = {
    use Kind::{Local as L, Op, Call, If, End, Return, Finish};
    use Local::{Get, Push};
    [
        L(Get(0)), L(Push(7)), Op(10), If(7), L(Push(0)), Return, End(None),
        L(Get(0)), L(Push(9)), L(Push(10)), Call(0), L(Get(0)), L(Push(33)), Op(10), Op(8),
        If(19), L(Push(0)), Return, End(None),
        L(Get(0)), L(Push(4)), Op(10), L(Get(0)), L(Push(11)), Op(10), Op(8),
        L(Get(0)), L(Push(14)), Op(10), Op(8), L(Get(0)), L(Push(17)), Op(10), Op(8),
        L(Get(0)), L(Push(22)), L(Push(23)), Call(0), Op(8), L(Get(0)), L(Push(30)), Op(10), Op(8),
        If(47), L(Push(0)), Return, End(None),
        L(Get(0)), L(Push(6)), Op(10), L(Get(0)), L(Push(12)), L(Push(13)), Call(0), Op(8),
        L(Get(0)), L(Push(24)), Op(10), Op(8), L(Get(0)), L(Push(31)), Op(10), Op(8),
        L(Get(0)), L(Push(32)), Op(10), Op(8), If(71), L(Push(8)), Return, End(None),
        L(Get(0)), L(Push(26)), Op(10), If(78), L(Push(24)), Return, End(None),
        L(Get(0)), L(Push(5)), Op(10), L(Get(0)), L(Push(16)), Op(10), Op(8),
        L(Get(0)), L(Push(18)), Op(10), Op(8), L(Get(0)), L(Push(27)), Op(10), Op(8),
        If(97), L(Push(32)), Return, End(None), L(Push(16)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const TRANSPOSE_SWAP: [Kind; 16] = {
    use Kind::{Local as L, Op, Finish};
    use Local::{Get, Set};
    [
        L(Get(0)), L(Get(0)), L(Get(1)), Op(6), Op(9), L(Get(2)), Op(7), L(Set(3)),
        L(Get(0)), L(Get(3)), Op(9), L(Get(3)), L(Get(1)), Op(5), Op(9), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const FACTOR_SLOTS: [Kind; 28] = {
    use Kind::{Local as L, Op, If, End, Finish};
    use Local::{Get, Push, Set};
    [
        L(Get(1)), L(Get(2)), Op(7), If(13),
        L(Get(0)), L(Push(1)), L(Get(3)), L(Push(8)), Op(0), Op(5), Op(8), L(Set(0)), End(None),
        L(Get(1)), L(Get(2)), Op(8), L(Get(2)), Op(9), If(26),
        L(Get(0)), L(Push(1)), L(Get(3)), Op(5), Op(8), L(Set(0)), End(None),
        L(Get(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const NO11_PART: [Kind; 30] = {
    use Kind::{Local as L, Op, Loop, If, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        L(Get(1)), L(Set(4)),
        Loop, L(Get(4)), L(Get(2)), Op(10), If(9), Break(26), End(None),
        L(Get(3)), L(Get(0)), L(Get(4)), Op(14), L(Get(0)), L(Get(4)), L(Push(1)), Op(1), Op(14),
        Op(7), Op(8), L(Set(3)), L(Get(4)), L(Push(1)), Op(0), L(Set(4)), End(Some(2)),
        L(Get(3)), L(Push(u64::MAX)), Op(9), Finish,
    ]
};
