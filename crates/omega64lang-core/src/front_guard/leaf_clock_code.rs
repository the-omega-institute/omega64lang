//! What the audit establishes about the first three clock functions, in
//! the form that leaf_clock.rs reads. The long table of clock_111 stays
//! behind closed predicates here, because it slows down every proof that
//! can see it.
use super::*;
use super::plain::*;
use super::leaf_scalars::at;
use super::Kind::{Break, Call, Else, End, Finish, If, Local as L, Loop, Op, Return};
use super::Local::{Get, Push, Set};

verus! {
pub(super) open spec fn small_code(fs: Seq<Function>, id: usize) -> bool {
    &&& last_block(fs, id, CLOCK_PACKED@, 0) && fs[id as int].code@[73].kind == Finish
    &&& fs[id as int].args == 2 && fs[id as int].slots == 5
}

pub(super) closed spec fn prefix_table(fs: Seq<Function>, id: usize, small: usize) -> bool {
    last_block(fs, id, LAST_PREFIX@, small) && fs[id as int].code@[240].kind == Finish
}

pub(super) open spec fn prefix_code(fs: Seq<Function>, id: usize, small: usize) -> bool {
    &&& prefix_table(fs, id, small) && fs[id as int].args == 2 && fs[id as int].slots == 10
    &&& small < id && small_code(fs, small)
}

pub(super) open spec fn last_shape(fs: Seq<Function>, id: usize, tail: usize, small: usize) -> bool {
    &&& last_block(fs, id, CLOCK_LAST@, tail) && fs[id as int].code@[49].kind == Finish
    &&& fs[id as int].args == 2 && fs[id as int].slots == 5 && tail < id && prefix_code(fs, tail, small)
}

/// The numbers of the three functions, starting from clock_hard.
pub(super) closed spec fn last_id(fs: Seq<Function>, hard: usize) -> usize { called_at(fs, hard, 18) }
pub(super) closed spec fn prefix_id(fs: Seq<Function>, hard: usize) -> usize { called_at(fs, last_id(fs, hard), 12) }
pub(super) closed spec fn small_id(fs: Seq<Function>, hard: usize) -> usize { called_at(fs, prefix_id(fs, hard), 6) }

/// check_last_code runs in the audit and ensures last_code.
pub(super) closed spec fn clock_code(fs: Seq<Function>, hard: usize) -> bool { last_code(fs, hard) }

pub(super) proof fn clock_facts(fs: Seq<Function>, hard: usize)
    requires clock_code(fs, hard),
    ensures last_shape(fs, last_id(fs, hard), prefix_id(fs, hard), small_id(fs, hard)),
{
    reveal(last_code);
}

pub(super) proof fn clock_audited(fs: Seq<Function>, hard: usize)
    requires last_code(fs, hard),
    ensures clock_code(fs, hard), last_id(fs, hard) == called_at(fs, hard, 18),
        prefix_id(fs, hard) == called_at(fs, last_id(fs, hard), 12),
        small_id(fs, hard) == called_at(fs, prefix_id(fs, hard), 6),
{}

/// The start of clock_111 before the first test.
pub(super) open spec fn start_code(fs: Seq<Function>, id: usize, small: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[0].kind == L(Get(0)) && c[1].kind == L(Push(32768)) && c[2].kind == Op(11) && c[3].kind == If(9)
    &&& c[4].kind == L(Get(0)) && c[5].kind == L(Get(1)) && c[6].kind == Call(small) && c[7].kind == Return
    &&& c[8].kind == End(None) && c[9].kind == L(Get(0)) && c[10].kind == L(Set(2)) && c[11].kind == L(Get(0))
    &&& c[12].kind == L(Push(18446744073709551615)) && c[13].kind == Op(9) && c[14].kind == L(Set(3))
}

/// The instructions of the test at distance d.
pub(super) open spec fn near_code(fs: Seq<Function>, p: Plain, d: u64) -> bool {
    &&& at(fs, p, 0) == Kind::Local(Local::Get(2)) && at(fs, p, 1) == Kind::Local(Local::Get(3))
    &&& at(fs, p, 2) == Kind::Local(Local::Push(d)) && at(fs, p, 3) == Kind::Op(5) && at(fs, p, 4) == Kind::Op(7)
    &&& at(fs, p, 5) == Kind::Local(Local::Set(2)) && at(fs, p, 6) == Kind::Local(Local::Get(1))
    &&& at(fs, p, 7) == Kind::Local(Local::Get(1)) && at(fs, p, 8) == Kind::Local(Local::Push(d))
    &&& at(fs, p, 9) == Kind::Op(5) && at(fs, p, 10) == Kind::Op(7) && at(fs, p, 11) == Kind::Local(Local::Set(4))
    &&& at(fs, p, 12) == Kind::Local(Local::Get(2)) && at(fs, p, 13) == Kind::Local(Local::Get(4))
    &&& at(fs, p, 14) == Kind::Local(Local::Push(0)) && at(fs, p, 15) == Kind::Local(Local::Get(4))
    &&& at(fs, p, 16) == Kind::Op(1) && at(fs, p, 17) == Kind::Op(8) && at(fs, p, 18) == Kind::Op(7)
    &&& at(fs, p, 19) == Kind::If((p.pc + 23) as usize) && at(fs, p, 20) == Kind::Local(Local::Push(32768))
    &&& at(fs, p, 21) == Kind::Return
}

/// The seventh distance, and the starts of the runs.
pub(super) open spec fn entry_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[153].kind == L(Get(2)) && c[154].kind == L(Get(3)) && c[155].kind == L(Push(7)) && c[156].kind == Op(5)
    &&& c[157].kind == Op(7) && c[158].kind == L(Push(18446744073709551488)) && c[159].kind == Op(7)
    &&& c[160].kind == L(Set(2)) && c[161].kind == L(Get(2)) && c[162].kind == If(164) && c[163].kind == Else(167)
    &&& c[164].kind == L(Push(0)) && c[165].kind == Return && c[166].kind == End(None) && c[167].kind == L(Get(3))
    &&& c[168].kind == L(Get(3)) && c[169].kind == L(Push(1)) && c[170].kind == Op(6) && c[171].kind == Op(7)
    &&& c[172].kind == L(Set(5)) && c[173].kind == L(Get(5)) && c[174].kind == L(Get(5)) && c[175].kind == L(Push(2))
    &&& c[176].kind == Op(6) && c[177].kind == Op(7) && c[178].kind == L(Set(5)) && c[179].kind == L(Get(5))
    &&& c[180].kind == L(Get(5)) && c[181].kind == L(Push(3)) && c[182].kind == Op(6) && c[183].kind == Op(7)
    &&& c[184].kind == L(Set(5)) && c[185].kind == L(Get(5)) && c[186].kind == L(Get(0)) && c[187].kind == L(Push(1))
    &&& c[188].kind == Op(5) && c[189].kind == L(Push(1)) && c[190].kind == Op(8) && c[191].kind == Op(7)
    &&& c[192].kind == L(Set(5))
}

/// The pairing loop and the end of the body.
pub(super) open spec fn pair_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& c[193].kind == Loop && c[194].kind == L(Get(2)) && c[195].kind == If(197) && c[196].kind == Else(199)
    &&& c[197].kind == Break(239) && c[198].kind == End(None) && c[199].kind == L(Get(2)) && c[200].kind == L(Push(1))
    &&& c[201].kind == Op(1) && c[202].kind == L(Set(6)) && c[203].kind == L(Get(2)) && c[204].kind == L(Get(6))
    &&& c[205].kind == Op(9) && c[206].kind == L(Set(8)) && c[207].kind == L(Get(2)) && c[208].kind == L(Get(6))
    &&& c[209].kind == Op(7) && c[210].kind == L(Set(2)) && c[211].kind == L(Get(5)) && c[212].kind == L(Push(0))
    &&& c[213].kind == L(Get(5)) && c[214].kind == Op(1) && c[215].kind == Op(7) && c[216].kind == L(Set(7))
    &&& c[217].kind == L(Get(1)) && c[218].kind == L(Get(8)) && c[219].kind == Op(7) && c[220].kind == L(Set(9))
    &&& c[221].kind == L(Get(9)) && c[222].kind == L(Get(8)) && c[223].kind == L(Get(7)) && c[224].kind == Op(3)
    &&& c[225].kind == Op(2) && c[226].kind == L(Get(9)) && c[227].kind == Op(7) && c[228].kind == L(Get(9))
    &&& c[229].kind == Op(11) && c[230].kind == If(234) && c[231].kind == L(Push(32768)) && c[232].kind == Return
    &&& c[233].kind == End(None) && c[234].kind == L(Get(5)) && c[235].kind == L(Get(7)) && c[236].kind == Op(9)
    &&& c[237].kind == L(Set(5)) && c[238].kind == End(Some(193)) && c[239].kind == L(Push(0))
    &&& c[240].kind == Finish
}

pub(super) proof fn prefix_listed(fs: Seq<Function>, id: usize, small: usize)
    requires prefix_code(fs, id, small),
    ensures start_code(fs, id, small), entry_code(fs, id), pair_code(fs, id),
{}

pub(super) proof fn near_listed(fs: Seq<Function>, small: usize, p: Plain, d: nat)
    requires prefix_code(fs, p.id, small), 1 <= d <= 6, p.pc == 15 + 23 * (d - 1),
    ensures near_code(fs, p, d as u64),
{
    if d == 1 {} else if d == 2 {} else if d == 3 {} else if d == 4 {} else if d == 5 {} else { assert(d == 6); }
}
}
