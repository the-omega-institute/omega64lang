// The instructions of three selector functions that had no table yet. This
// file is included in front_guard.rs, because a proof reads the entries of a
// table only in the module that declares it and in the modules below it.
/// Call(0) stands for between.
const COLUMN_KIND: [Kind; 99] = {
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

const TRANSPOSE_SWAP: [Kind; 16] = {
    use Kind::{Local as L, Op, Finish};
    use Local::{Get, Set};
    [
        L(Get(0)), L(Get(0)), L(Get(1)), Op(6), Op(9), L(Get(2)), Op(7), L(Set(3)),
        L(Get(0)), L(Get(3)), Op(9), L(Get(3)), L(Get(1)), Op(5), Op(9), Finish,
    ]
};

const FACTOR_SLOTS: [Kind; 28] = {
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
