//! The nine selector functions without a loop, a buffer or a failure. One
//! check compares each of them with the instructions that the return
//! theorems in leaf_scalars.rs start from.
use super::*;
use crate::procedure::Instruction;
use super::leaf_tables::*;

/// Function numbers in the decoded program.
pub struct Leaves {
    pub neg: usize,
    pub between: usize,
    pub bit: usize,
    pub kind: usize,
    pub swap: usize,
    pub factor: usize,
    pub used: usize,
    pub trial: usize,
    pub rise: usize,
    pub ones: usize,
    pub tail: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
/// A call in a table stands for the one callee of that function.
pub(super) open spec fn bound(k: Kind, callee: usize) -> Kind {
    match k { Kind::Call(_) => Kind::Call(callee), _ => k }
}

pub(super) open spec fn listed(c: Seq<Instruction>, t: Seq<Kind>, callee: usize) -> bool {
    t.len() <= c.len() && forall |i: int| 0 <= i < t.len() ==> (#[trigger] c[i]).kind == bound(t[i], callee)
}

pub(super) open spec fn framed(fs: Seq<Function>, id: usize, args: usize, slots: usize) -> bool {
    id < fs.len() && fs[id as int].args == args && fs[id as int].slots == slots
}

pub(super) open spec fn kind_code(fs: Seq<Function>, id: usize, between: usize, neg: usize) -> bool {
    &&& framed(fs, id, 1, 1) && listed(fs[id as int].code@, COLUMN_KIND@, between)
    &&& between < id && super::between_code(fs, between, neg)
}

pub(super) open spec fn swap_code(fs: Seq<Function>, id: usize) -> bool {
    framed(fs, id, 3, 4) && listed(fs[id as int].code@, TRANSPOSE_SWAP@, 0)
}

pub(super) open spec fn factor_code(fs: Seq<Function>, id: usize) -> bool {
    framed(fs, id, 4, 4) && listed(fs[id as int].code@, FACTOR_SLOTS@, 0)
}

pub(super) open spec fn ones_code(fs: Seq<Function>, id: usize) -> bool {
    &&& framed(fs, id, 4, 5) && listed(fs[id as int].code@, CLOCK_ONES@, 0)
    &&& fs[id as int].code@.len() == 33 && fs[id as int].code@[32].kind == Kind::Finish
}

pub(super) open spec fn tail_shape(fs: Seq<Function>, id: usize, neg: usize) -> bool {
    &&& framed(fs, id, 4, 4) && listed(fs[id as int].code@, CLOCK_TAIL@, neg)
    &&& fs[id as int].code@.len() == 64 && fs[id as int].code@[63].kind == Kind::Finish
    &&& neg < id && super::neg_code(fs, neg)
}

/// All facts about these functions that the return theorems read.
pub closed spec fn leaf_code(fs: Seq<Function>, w: Leaves) -> bool {
    &&& sel_bit_code(fs, w.bit) && kind_code(fs, w.kind, w.between, w.neg) && swap_code(fs, w.swap)
    &&& factor_code(fs, w.factor) && used_code(fs, w.used) && trial_code(fs, w.trial)
    &&& increments_code(fs, w.rise) && ones_code(fs, w.ones) && tail_shape(fs, w.tail, w.neg)
}

pub(super) proof fn leaf_facts(fs: Seq<Function>, w: Leaves)
    requires leaf_code(fs, w),
    ensures sel_bit_code(fs, w.bit), kind_code(fs, w.kind, w.between, w.neg), swap_code(fs, w.swap),
        factor_code(fs, w.factor), used_code(fs, w.used), trial_code(fs, w.trial),
        increments_code(fs, w.rise), ones_code(fs, w.ones), tail_shape(fs, w.tail, w.neg),
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> a == bound(b, callee)))]
pub(super) fn same_kind(a: Kind, b: Kind, callee: usize) -> bool {
    match (a, b) {
        (Kind::Call(a), Kind::Call(_)) => a == callee,
        (Kind::Return, Kind::Return) | (Kind::Finish, Kind::Finish) | (Kind::Loop, Kind::Loop) => true,
        (Kind::Break(a), Kind::Break(b)) | (Kind::End(Some(a)), Kind::End(Some(b))) => a == b,
        (_, Kind::Call(_)) => false,
        _ => same_div_op(a, b),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> listed(c@, t@, callee)))]
pub(super) fn check_listed(c: &[Instruction], t: &[Kind], callee: usize) -> bool {
    if c.len() < t.len() { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= t.len() <= c.len(),
            forall |j: int| 0 <= j < i ==> (#[trigger] c@[j]).kind == bound(t@[j], callee),
        decreases t.len() - i,
    ))]
    while i < t.len() {
        if !same_kind(c[i].kind, t[i], callee) { return false; }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> framed(fs@, id, args, slots)))]
pub(super) fn check_framed(fs: &[Function], id: usize, args: usize, slots: usize) -> bool {
    id < fs.len() && fs[id].args == args && fs[id].slots == slots
}

/// Compare the nine functions of a decoded program with the proved ones.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> leaf_code(fs@, *w)))]
pub fn check_leaves(fs: &[Function], w: &Leaves) -> bool {
    if !check_sel_bit(fs, w.bit) || !check_div_used(fs, w.used) || !check_trial_slots(fs, w.trial)
        || !check_increments(fs, w.rise) { return false; }
    if w.between >= w.kind || !check_between_call(fs, w.between, w.neg) || !check_framed(fs, w.kind, 1, 1)
        || !check_listed(&fs[w.kind].code, COLUMN_KIND.as_slice(), w.between) { return false; }
    if !check_framed(fs, w.swap, 3, 4) || !check_listed(&fs[w.swap].code, TRANSPOSE_SWAP.as_slice(), 0)
        || !check_framed(fs, w.factor, 4, 4) || !check_listed(&fs[w.factor].code, FACTOR_SLOTS.as_slice(), 0) {
        return false;
    }
    if !check_framed(fs, w.ones, 4, 5) || fs[w.ones].code.len() != 33
        || !matches!(fs[w.ones].code[32].kind, Kind::Finish)
        || !check_listed(&fs[w.ones].code, CLOCK_ONES.as_slice(), 0) { return false; }
    w.neg < w.tail && check_neg_call(fs, w.neg) && check_framed(fs, w.tail, 4, 4)
        && fs[w.tail].code.len() == 64 && matches!(fs[w.tail].code[63].kind, Kind::Finish)
        && check_listed(&fs[w.tail].code, CLOCK_TAIL.as_slice(), w.neg)
}

/// Function numbers of the four functions that use buffers or a loop.
pub struct Buffers { pub word: usize, pub bit: usize, pub pair: usize, pub digits: usize, pub part: usize }

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn sel_pair_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    framed(fs, id, 4, 4) && c.len() == 12 && c[11].kind == Kind::Finish && listed(c, SEL_PAIR@, 0)
}

pub(super) open spec fn no11_code(fs: Seq<Function>, id: usize) -> bool {
    framed(fs, id, 3, 5) && listed(fs[id as int].code@, NO11_PART@, 0)
}

pub closed spec fn buffer_code(fs: Seq<Function>, w: Buffers) -> bool {
    &&& append_code(fs, w.word) && sel_pair_code(fs, w.pair)
    &&& sel_digits_code(fs, w.digits, w.bit) && no11_code(fs, w.part)
}

/// What the recogniser gives to the return theorems.
pub(super) proof fn buffer_facts(fs: Seq<Function>, w: Buffers)
    requires buffer_code(fs, w),
    ensures append_code(fs, w.word), sel_pair_code(fs, w.pair), sel_digits_code(fs, w.digits, w.bit),
        no11_code(fs, w.part),
{}
}

/// Compare the four functions of a decoded program with the proved ones.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> buffer_code(fs@, *w)))]
pub fn check_buffers(fs: &[Function], w: &Buffers) -> bool {
    check_append_word(fs, w.word) && check_sel_digits(fs, w.digits, w.bit)
        && check_framed(fs, w.pair, 4, 4) && fs[w.pair].code.len() == 12
        && matches!(fs[w.pair].code[11].kind, Kind::Finish)
        && check_listed(&fs[w.pair].code, SEL_PAIR.as_slice(), 0)
        && check_framed(fs, w.part, 3, 5) && check_listed(&fs[w.part].code, NO11_PART.as_slice(), 0)
}
