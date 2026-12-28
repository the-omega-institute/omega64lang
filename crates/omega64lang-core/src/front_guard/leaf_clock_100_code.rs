//! What the audit establishes about clock_100, in the form that
//! leaf_clock_100.rs reads. The long table stays behind a closed predicate
//! here, because it slows down every proof that can see it.
use super::*;
use super::Kind::{Break, Else, End, Finish, If, Local as L, Loop, Op, Return};
use super::Local::{Get, Push, Set};

verus! {
pub(super) closed spec fn zero_table(fs: Seq<Function>, id: usize) -> bool {
    last_block(fs, id, CLOCK_ZERO@, 0) && fs[id as int].code@[192].kind == Finish
}

pub(super) open spec fn zero_code(fs: Seq<Function>, id: usize) -> bool {
    zero_table(fs, id) && fs[id as int].args == 2 && fs[id as int].slots == 18
}

/// The number of the function, starting from clock_hard.
pub(super) closed spec fn zero_id(fs: Seq<Function>, hard: usize) -> usize { called_at(fs, hard, 7) }

/// check_last_code runs in the audit and ensures last_code.
pub(super) closed spec fn hard_code(fs: Seq<Function>, hard: usize) -> bool { last_code(fs, hard) }

pub(super) proof fn zero_facts(fs: Seq<Function>, hard: usize)
    requires hard_code(fs, hard),
    ensures zero_code(fs, zero_id(fs, hard)), zero_id(fs, hard) < hard,
{
    reveal(last_code);
}

pub(super) proof fn zero_audited(fs: Seq<Function>, hard: usize)
    requires last_code(fs, hard),
    ensures hard_code(fs, hard), zero_id(fs, hard) == called_at(fs, hard, 7),
{}

/// The early return, the mask, the modulus and the first trial.
pub(super) open spec fn begin_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[0].kind == L(Get(1)) && c[1].kind == L(Push(1)) && c[2].kind == Op(0) && c[3].kind == L(Set(16))
    &&& c[4].kind == L(Get(1)) && c[5].kind == L(Get(16)) && c[6].kind == Op(7) && c[7].kind == If(9)
    &&& c[8].kind == Else(12) && c[9].kind == L(Push(0)) && c[10].kind == Return && c[11].kind == End(None)
    &&& c[12].kind == L(Get(1)) && c[13].kind == L(Push(18446744073709551615)) && c[14].kind == Op(9)
    &&& c[15].kind == L(Set(5)) && c[16].kind == L(Get(1)) && c[17].kind == L(Push(1)) && c[18].kind == Op(5)
    &&& c[19].kind == L(Set(9)) && c[20].kind == L(Get(1)) && c[21].kind == L(Push(63)) && c[22].kind == Op(6)
    &&& c[23].kind == If(27) && c[24].kind == L(Push(18446744073709551615)) && c[25].kind == L(Set(4))
    &&& c[26].kind == Else(30) && c[27].kind == L(Get(9)) && c[28].kind == L(Set(4)) && c[29].kind == End(None)
    &&& c[30].kind == L(Get(0)) && c[31].kind == L(Push(1)) && c[32].kind == Op(6) && c[33].kind == L(Set(2))
}

/// The reduction loop.
pub(super) open spec fn reduce_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[34].kind == Loop && c[35].kind == L(Get(2)) && c[36].kind == L(Get(4)) && c[37].kind == Op(11)
    &&& c[38].kind == If(41) && c[39].kind == Break(61) && c[40].kind == End(None) && c[41].kind == L(Get(2))
    &&& c[42].kind == L(Get(4)) && c[43].kind == Op(4) && c[44].kind == L(Set(3)) && c[45].kind == L(Get(3))
    &&& c[46].kind == L(Get(3)) && c[47].kind == L(Get(1)) && c[48].kind == Op(1) && c[49].kind == Op(7)
    &&& c[50].kind == L(Get(5)) && c[51].kind == Op(7) && c[52].kind == If(56) && c[53].kind == L(Push(4096))
    &&& c[54].kind == Return && c[55].kind == End(None) && c[56].kind == L(Get(2)) && c[57].kind == L(Push(1))
    &&& c[58].kind == Op(6) && c[59].kind == L(Set(2)) && c[60].kind == End(Some(34))
}

/// The masks of the four shifted divisors.
pub(super) open spec fn masks_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[61].kind == L(Get(2)) && c[62].kind == L(Push(32768)) && c[63].kind == Op(11) && c[64].kind == If(66)
    &&& c[65].kind == Else(147) && c[66].kind == L(Get(16)) && c[67].kind == L(Get(5)) && c[68].kind == Op(7)
    &&& c[69].kind == L(Set(17)) && c[70].kind == L(Get(17)) && c[71].kind == L(Push(32768)) && c[72].kind == Op(11)
    &&& c[73].kind == If(77) && c[74].kind == L(Push(32768)) && c[75].kind == L(Set(17)) && c[76].kind == End(None)
    &&& c[77].kind == L(Get(1)) && c[78].kind == L(Push(2)) && c[79].kind == Op(5) && c[80].kind == L(Set(10))
    &&& c[81].kind == L(Get(1)) && c[82].kind == L(Push(3)) && c[83].kind == Op(5) && c[84].kind == L(Set(11))
    &&& c[85].kind == L(Get(5)) && c[86].kind == L(Push(1)) && c[87].kind == Op(5) && c[88].kind == L(Set(12))
    &&& c[89].kind == L(Get(5)) && c[90].kind == L(Push(2)) && c[91].kind == Op(5) && c[92].kind == L(Set(13))
    &&& c[93].kind == L(Get(5)) && c[94].kind == L(Push(3)) && c[95].kind == Op(5) && c[96].kind == L(Set(14))
}

/// The loop over four shifts at a time, and its end.
pub(super) open spec fn shifts_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[97].kind == Loop && c[98].kind == L(Get(2)) && c[99].kind == L(Get(17)) && c[100].kind == Op(11)
    &&& c[101].kind == If(104) && c[102].kind == Break(138) && c[103].kind == End(None) && c[104].kind == L(Get(2))
    &&& c[105].kind == L(Get(1)) && c[106].kind == Op(1) && c[107].kind == L(Get(5)) && c[108].kind == Op(7)
    &&& c[109].kind == L(Get(2)) && c[110].kind == L(Get(9)) && c[111].kind == Op(1) && c[112].kind == L(Get(12))
    &&& c[113].kind == Op(7) && c[114].kind == Op(8) && c[115].kind == L(Get(2)) && c[116].kind == L(Get(10))
    &&& c[117].kind == Op(1) && c[118].kind == L(Get(13)) && c[119].kind == Op(7) && c[120].kind == Op(8)
    &&& c[121].kind == L(Get(2)) && c[122].kind == L(Get(11)) && c[123].kind == Op(1) && c[124].kind == L(Get(14))
    &&& c[125].kind == Op(7) && c[126].kind == Op(8) && c[127].kind == L(Get(2)) && c[128].kind == Op(7)
    &&& c[129].kind == If(133) && c[130].kind == L(Push(4096)) && c[131].kind == Return && c[132].kind == End(None)
    &&& c[133].kind == L(Get(2)) && c[134].kind == L(Push(4)) && c[135].kind == Op(6) && c[136].kind == L(Set(2))
    &&& c[137].kind == End(Some(97)) && c[138].kind == L(Get(2)) && c[139].kind == L(Push(32768))
    &&& c[140].kind == Op(11) && c[141].kind == If(143) && c[142].kind == Else(146) && c[143].kind == L(Push(0))
    &&& c[144].kind == Return && c[145].kind == End(None) && c[146].kind == End(None)
}

/// The four packed lanes and the end of the body.
pub(super) open spec fn lanes_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[147].kind == L(Get(1)) && c[148].kind == L(Push(32767)) && c[149].kind == Op(7)
    &&& c[150].kind == L(Push(281479271743489)) && c[151].kind == Op(2) && c[152].kind == L(Set(7))
    &&& c[153].kind == L(Get(7)) && c[154].kind == L(Push(18446744073709551615)) && c[155].kind == Op(9)
    &&& c[156].kind == L(Set(8)) && c[157].kind == L(Push(9223512776490647552)) && c[158].kind == L(Get(7))
    &&& c[159].kind == Op(1) && c[160].kind == L(Set(15)) && c[161].kind == L(Get(2))
    &&& c[162].kind == L(Push(35185445863425)) && c[163].kind == Op(2) && c[164].kind == L(Push(1152675210780966911))
    &&& c[165].kind == Op(7) && c[166].kind == L(Set(6)) && c[167].kind == Loop && c[168].kind == L(Get(6))
    &&& c[169].kind == If(171) && c[170].kind == Else(173) && c[171].kind == Break(191) && c[172].kind == End(None)
    &&& c[173].kind == L(Get(6)) && c[174].kind == L(Get(15)) && c[175].kind == Op(0) && c[176].kind == L(Get(6))
    &&& c[177].kind == Op(7) && c[178].kind == L(Get(8)) && c[179].kind == Op(7) && c[180].kind == If(184)
    &&& c[181].kind == L(Push(4096)) && c[182].kind == Return && c[183].kind == End(None) && c[184].kind == L(Get(6))
    &&& c[185].kind == L(Push(4)) && c[186].kind == Op(6) && c[187].kind == L(Push(576188069258921983))
    &&& c[188].kind == Op(7) && c[189].kind == L(Set(6)) && c[190].kind == End(Some(167)) && c[191].kind == L(Push(0))
    &&& c[192].kind == Finish
}

pub(super) proof fn zero_listed(fs: Seq<Function>, id: usize)
    requires zero_code(fs, id),
    ensures begin_code(fs, id), reduce_code(fs, id), masks_code(fs, id), shifts_code(fs, id), lanes_code(fs, id),
{}
}
