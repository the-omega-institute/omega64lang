//! Five selector functions around a counted loop. One check compares each
//! of them with the instructions that the return theorems in leaf_loops.rs
//! start from.
use super::*;
use crate::procedure::Instruction;
#[cfg(verus_keep_ghost)]
use super::leaf_code::{bound, framed, listed};
use super::leaf_code::{check_framed, check_listed, same_kind};

/// Function numbers in the decoded program.
pub struct Loops {
    pub neg: usize,
    pub bit: usize,
    pub plane: usize,
    pub group: usize,
    pub digits: usize,
    pub word: usize,
    pub board: usize,
}

/// Call(0) stands for not and Call(1) for sel_bit.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const PLANE_PART: [Kind; 41] = {
    use Kind::{Local as L, Op, Call, Loop, If, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        L(Push(u64::MAX)), L(Set(5)), L(Get(3)), L(Set(6)),
        Loop, L(Get(6)), L(Get(4)), Op(10), If(11), Break(39), End(None),
        L(Get(0)), L(Get(6)), Call(1), If(34),
        L(Get(2)), L(Get(6)), Op(14), L(Set(7)), L(Get(1)), L(Get(6)), Call(1), Call(0), If(29),
        L(Get(7)), L(Push(u64::MAX)), Op(9), L(Set(7)), End(None),
        L(Get(5)), L(Get(7)), Op(7), L(Set(5)), End(None),
        L(Get(6)), L(Push(1)), Op(0), L(Set(6)), End(Some(4)), L(Get(5)), Finish,
    ]
};

/// Call(0) stands for sel_bit.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const WRITE_GROUP: [Kind; 35] = {
    use Kind::{Local as L, Op, Call, Loop, If, Else, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        Loop, L(Get(3)), L(Push(16)), Op(10), If(7), Break(28), End(None),
        L(Get(1)), L(Get(3)), Call(0), If(17),
        L(Get(0)), L(Get(2)), L(Get(3)), Op(14), Op(17), Else(23),
        L(Get(0)), L(Get(2)), L(Push(16)), Op(14), Op(17), End(None),
        L(Get(3)), L(Push(1)), Op(0), L(Set(3)), End(Some(0)),
        L(Get(0)), L(Get(2)), L(Push(17)), Op(14), Op(17), L(Push(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const SUM_DIGITS: [Kind; 41] = {
    use Kind::{Local as L, Op, Loop, If, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        Loop, L(Get(6)), L(Get(5)), Op(10), If(7), Break(39), End(None),
        L(Get(0)), L(Get(1)),
        L(Get(2)), L(Get(6)), Op(6), L(Push(3)), Op(7), L(Push(4)), Op(5),
        L(Get(3)), L(Get(6)), Op(6), L(Push(3)), Op(7), L(Push(2)), Op(5), Op(8),
        L(Get(4)), L(Get(6)), Op(6), L(Push(3)), Op(7), Op(8), L(Push(48)), Op(0), Op(14), Op(17),
        L(Get(6)), L(Push(2)), Op(0), L(Set(6)), End(Some(0)), L(Push(0)), Finish,
    ]
};

/// Call(0) stands for sum_digits.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const SUM_WORD: [Kind; 8] = {
    use Kind::{Local as L, Call, Finish};
    use Local::{Get, Push};
    [L(Get(0)), L(Get(1)), L(Get(2)), L(Get(3)), L(Get(4)), L(Push(64)), Call(0), Finish]
};

/// Call(0) stands for sel_bit.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const DIV_BOARD: [Kind; 52] = {
    use Kind::{Local as L, Op, Call, Loop, If, Else, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        Loop, L(Get(3)), L(Push(20)), Op(10), If(7), Break(45), End(None),
        L(Get(1)), L(Get(3)), Call(0), If(34),
        L(Get(3)), L(Push(16)), Op(11), If(21),
        L(Get(0)), L(Get(2)), L(Get(3)), Op(14), Op(17), Else(33),
        L(Get(0)), L(Get(2)), L(Get(3)), L(Push(16)), Op(1), L(Push(1)), Op(5), L(Push(24)), Op(0),
        Op(14), Op(17), End(None), Else(40),
        L(Get(0)), L(Get(2)), L(Push(40)), Op(14), Op(17), End(None),
        L(Get(3)), L(Push(1)), Op(0), L(Set(3)), End(Some(0)),
        L(Get(0)), L(Get(2)), L(Push(41)), Op(14), Op(17), L(Push(0)), Finish,
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
/// A table with two callees. Call(0) is the first and any other call the
/// second.
pub(super) open spec fn linked(c: Seq<Instruction>, t: Seq<Kind>, first: usize, second: usize) -> bool {
    t.len() <= c.len() && forall |i: int| 0 <= i < t.len() ==>
        (#[trigger] c[i]).kind == bound(t[i], if t[i] == Kind::Call(0) { first } else { second })
}

pub(super) open spec fn plane_code(fs: Seq<Function>, id: usize, bit: usize, neg: usize) -> bool {
    &&& framed(fs, id, 5, 8) && linked(fs[id as int].code@, PLANE_PART@, neg, bit)
    &&& neg < id && bit < id && super::neg_code(fs, neg) && sel_bit_code(fs, bit)
}

pub(super) open spec fn group_code(fs: Seq<Function>, id: usize, bit: usize) -> bool {
    &&& framed(fs, id, 3, 4) && listed(fs[id as int].code@, WRITE_GROUP@, bit)
    &&& bit < id && sel_bit_code(fs, bit)
}

pub(super) open spec fn sums_code(fs: Seq<Function>, id: usize) -> bool {
    framed(fs, id, 6, 7) && listed(fs[id as int].code@, SUM_DIGITS@, 0)
}

pub(super) open spec fn sum_word_code(fs: Seq<Function>, id: usize, digits: usize) -> bool {
    &&& framed(fs, id, 5, 5) && listed(fs[id as int].code@, SUM_WORD@, digits)
    &&& digits < id && sums_code(fs, digits)
}

pub(super) open spec fn board_code(fs: Seq<Function>, id: usize, bit: usize) -> bool {
    &&& framed(fs, id, 3, 4) && listed(fs[id as int].code@, DIV_BOARD@, bit)
    &&& bit < id && sel_bit_code(fs, bit)
}

/// All facts about these functions that the return theorems read.
pub closed spec fn loop_code(fs: Seq<Function>, w: Loops) -> bool {
    &&& plane_code(fs, w.plane, w.bit, w.neg) && group_code(fs, w.group, w.bit)
    &&& sum_word_code(fs, w.word, w.digits) && board_code(fs, w.board, w.bit)
}

/// What the recogniser gives to the return theorems.
pub(super) proof fn loop_facts(fs: Seq<Function>, w: Loops)
    requires loop_code(fs, w),
    ensures plane_code(fs, w.plane, w.bit, w.neg), group_code(fs, w.group, w.bit), sums_code(fs, w.digits),
        sum_word_code(fs, w.word, w.digits), board_code(fs, w.board, w.bit),
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> linked(c@, t@, first, second)))]
fn check_linked(c: &[Instruction], t: &[Kind], first: usize, second: usize) -> bool {
    if c.len() < t.len() { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= t.len() <= c.len(),
            forall |j: int| 0 <= j < i ==>
                (#[trigger] c@[j]).kind == bound(t@[j], if t@[j] == Kind::Call(0) { first } else { second }),
        decreases t.len() - i,
    ))]
    while i < t.len() {
        let callee = match t[i] { Kind::Call(0) => first, _ => second };
        if !same_kind(c[i].kind, t[i], callee) { return false; }
        i += 1;
    }
    true
}

/// Compare the five functions of a decoded program with the proved ones.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> loop_code(fs@, *w)))]
pub fn check_loops(fs: &[Function], w: &Loops) -> bool {
    if !check_sel_bit(fs, w.bit) || !check_neg_call(fs, w.neg) { return false; }
    if w.neg >= w.plane || w.bit >= w.plane || w.bit >= w.group || w.bit >= w.board || w.digits >= w.word {
        return false;
    }
    check_framed(fs, w.plane, 5, 8) && check_linked(&fs[w.plane].code, PLANE_PART.as_slice(), w.neg, w.bit)
        && check_framed(fs, w.group, 3, 4) && check_listed(&fs[w.group].code, WRITE_GROUP.as_slice(), w.bit)
        && check_framed(fs, w.digits, 6, 7) && check_listed(&fs[w.digits].code, SUM_DIGITS.as_slice(), 0)
        && check_framed(fs, w.word, 5, 5) && check_listed(&fs[w.word].code, SUM_WORD.as_slice(), w.digits)
        && check_framed(fs, w.board, 3, 4) && check_listed(&fs[w.board].code, DIV_BOARD.as_slice(), w.bit)
}
