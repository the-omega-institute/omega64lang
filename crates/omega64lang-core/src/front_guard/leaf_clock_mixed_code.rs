//! What the audit establishes about clock_mixed, in the form that
//! leaf_clock_mixed.rs reads. The long table stays behind a closed
//! predicate here, because it slows down every proof that can see it.
use super::*;
use super::leaf_code::tail_shape;
use super::Kind::{Break, Call, End, Finish, If, Local as L, Loop, Op, Return};
use super::Local::{Get, Push, Set};

verus! {
/// The numbers of clock_mixed and clock_tail, starting from clock_slots.
pub(super) closed spec fn mix_id(fs: Seq<Function>, slots: usize) -> usize { mixed_id(fs, slots) }
pub(super) closed spec fn end_id(fs: Seq<Function>, slots: usize) -> usize { tail_id(fs, slots) }

/// check_slots_ones and check_neg_call run in the audit and ensure these two
/// facts. The first one contains mixed_code and slots_top_code. Naming those
/// two here would move them ahead of their neighbours in the solver input of
/// front_guard, and source_clock_output then needs more than its limit.
pub(super) closed spec fn slots_code(fs: Seq<Function>, slots: usize, neg: usize) -> bool {
    neg_code(fs, neg) && exists |used: usize| slots_ones_code(fs, slots, neg, used)
}

pub(super) closed spec fn mix_table(fs: Seq<Function>, id: usize, neg: usize, tail: usize) -> bool {
    &&& fs[id as int].code@.len() == 145 && fs[id as int].code@[144].kind == Finish
    &&& forall |p: int| 0 <= p < 144 ==> (#[trigger] fs[id as int].code@[p]).kind == mixed_op(p, neg, tail)
}

pub(super) open spec fn mix_code(fs: Seq<Function>, id: usize, neg: usize, tail: usize) -> bool {
    &&& mix_table(fs, id, neg, tail) && fs[id as int].args == 7 && fs[id as int].slots == 13
    &&& neg < id && tail < id && neg_code(fs, neg) && tail_shape(fs, tail, neg)
}

pub(super) proof fn mix_facts(fs: Seq<Function>, slots: usize, neg: usize)
    requires slots_code(fs, slots, neg),
    ensures mix_code(fs, mix_id(fs, slots), neg, end_id(fs, slots)), mix_id(fs, slots) < slots,
{}

pub(super) proof fn mix_audited(fs: Seq<Function>, slots: usize, neg: usize)
    requires neg_code(fs, neg), exists |used: usize| slots_ones_code(fs, slots, neg, used),
    ensures slots_code(fs, slots, neg), mix_id(fs, slots) == mixed_id(fs, slots),
        end_id(fs, slots) == tail_id(fs, slots),
{}

/// The mark for slot 001 and the start of the loop.
pub(super) open spec fn front_code(fs: Seq<Function>, id: usize, neg: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[0].kind == L(Get(2)) && c[1].kind == L(Push(63)) && c[2].kind == Op(6) && c[3].kind == L(Get(2))
    &&& c[4].kind == L(Push(1)) && c[5].kind == Op(7) && c[6].kind == Op(7) && c[7].kind == L(Get(2))
    &&& c[8].kind == L(Push(2)) && c[9].kind == Op(7) && c[10].kind == Call(neg) && c[11].kind == Op(7)
    &&& c[12].kind == If(28) && c[13].kind == L(Get(3)) && c[14].kind == L(Get(3)) && c[15].kind == L(Push(1))
    &&& c[16].kind == Op(6) && c[17].kind == Op(8) && c[18].kind == L(Push(9223372036854775807))
    &&& c[19].kind == Op(10) && c[20].kind == Call(neg) && c[21].kind == If(27) && c[22].kind == L(Get(0))
    &&& c[23].kind == L(Push(512)) && c[24].kind == Op(8) && c[25].kind == L(Set(0)) && c[26].kind == End(None)
    &&& c[27].kind == End(None) && c[28].kind == L(Push(18446744073709551615)) && c[29].kind == L(Set(10))
}

/// The loop over the trials.
pub(super) open spec fn round_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[30].kind == Loop && c[31].kind == L(Get(3)) && c[32].kind == L(Get(4)) && c[33].kind == Op(11)
    &&& c[34].kind == If(37) && c[35].kind == Break(70) && c[36].kind == End(None) && c[37].kind == L(Get(3))
    &&& c[38].kind == L(Get(5)) && c[39].kind == Op(4) && c[40].kind == L(Set(7)) && c[41].kind == L(Get(7))
    &&& c[42].kind == L(Get(2)) && c[43].kind == Op(1) && c[44].kind == L(Set(8)) && c[45].kind == L(Get(10))
    &&& c[46].kind == L(Get(7)) && c[47].kind == L(Get(8)) && c[48].kind == Op(8) && c[49].kind == Op(7)
    &&& c[50].kind == L(Set(10)) && c[51].kind == L(Get(7)) && c[52].kind == L(Get(8)) && c[53].kind == Op(7)
    &&& c[54].kind == L(Set(9)) && c[55].kind == L(Get(11)) && c[56].kind == L(Get(7)) && c[57].kind == L(Get(9))
    &&& c[58].kind == Op(9) && c[59].kind == Op(8) && c[60].kind == L(Set(11)) && c[61].kind == L(Get(12))
    &&& c[62].kind == L(Get(9)) && c[63].kind == Op(8) && c[64].kind == L(Set(12)) && c[65].kind == L(Get(3))
    &&& c[66].kind == L(Push(1)) && c[67].kind == Op(6) && c[68].kind == L(Set(3)) && c[69].kind == End(Some(30))
}

/// The six marks.
pub(super) open spec fn marks_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[70].kind == L(Get(10)) && c[71].kind == L(Push(18446744073709551615)) && c[72].kind == Op(9)
    &&& c[73].kind == L(Set(10)) && c[74].kind == L(Get(10)) && c[75].kind == L(Get(2)) && c[76].kind == Op(8)
    &&& c[77].kind == L(Get(2)) && c[78].kind == Op(9) && c[79].kind == If(85) && c[80].kind == L(Get(0))
    &&& c[81].kind == L(Push(256)) && c[82].kind == Op(8) && c[83].kind == L(Set(0)) && c[84].kind == End(None)
    &&& c[85].kind == L(Get(10)) && c[86].kind == L(Get(2)) && c[87].kind == Op(7) && c[88].kind == If(94)
    &&& c[89].kind == L(Get(0)) && c[90].kind == L(Push(2048)) && c[91].kind == Op(8) && c[92].kind == L(Set(0))
    &&& c[93].kind == End(None) && c[94].kind == L(Get(11)) && c[95].kind == L(Get(2)) && c[96].kind == Op(8)
    &&& c[97].kind == L(Get(2)) && c[98].kind == Op(9) && c[99].kind == If(105) && c[100].kind == L(Get(0))
    &&& c[101].kind == L(Push(8192)) && c[102].kind == Op(8) && c[103].kind == L(Set(0)) && c[104].kind == End(None)
    &&& c[105].kind == L(Get(11)) && c[106].kind == L(Get(2)) && c[107].kind == Op(7) && c[108].kind == If(114)
    &&& c[109].kind == L(Get(0)) && c[110].kind == L(Push(16384)) && c[111].kind == Op(8) && c[112].kind == L(Set(0))
    &&& c[113].kind == End(None) && c[114].kind == L(Get(12)) && c[115].kind == L(Get(2)) && c[116].kind == Op(8)
    &&& c[117].kind == L(Get(2)) && c[118].kind == Op(9) && c[119].kind == If(125) && c[120].kind == L(Get(0))
    &&& c[121].kind == L(Push(4096)) && c[122].kind == Op(8) && c[123].kind == L(Set(0)) && c[124].kind == End(None)
    &&& c[125].kind == L(Get(12)) && c[126].kind == L(Get(2)) && c[127].kind == Op(7) && c[128].kind == If(134)
    &&& c[129].kind == L(Get(0)) && c[130].kind == L(Push(32768)) && c[131].kind == Op(8) && c[132].kind == L(Set(0))
    &&& c[133].kind == End(None)
}

/// The call of clock_tail and the end of the body.
pub(super) open spec fn close_code(fs: Seq<Function>, id: usize, tail: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[134].kind == L(Get(6)) && c[135].kind == If(143) && c[136].kind == L(Get(0)) && c[137].kind == L(Get(1))
    &&& c[138].kind == L(Get(6)) && c[139].kind == L(Get(3)) && c[140].kind == Call(tail) && c[141].kind == Return
    &&& c[142].kind == End(None) && c[143].kind == L(Get(0))
    &&& c[144].kind == Finish
}

pub(super) proof fn mix_listed(fs: Seq<Function>, id: usize, neg: usize, tail: usize)
    requires mix_code(fs, id, neg, tail),
    ensures front_code(fs, id, neg), round_code(fs, id), marks_code(fs, id), close_code(fs, id, tail),
{}
}
