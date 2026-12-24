//! The compiled code of the parser, instruction by instruction. The proofs
//! about parse_row and parse read these facts. check_parser establishes
//! them on the decoded functions, with the values and prices of the small
//! functions that only compute.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use super::{check_column_text, check_digits, check_slot, known, run, Function, Kind, Vec, PATH_LIMIT};
use crate::control::Local;
use crate::procedure::Instruction;
#[cfg(verus_keep_ghost)]
use crate::Layout;

pub(super) const ROW_LIMIT: &[u8; 9] = b"row limit";
pub(super) const UNKNOWN: &[u8; 17] = b"unknown operation";
pub(super) const BAD_OPERAND: &[u8; 16] = b"invalid operand ";
pub(super) const EXTRA: &[u8; 15] = b"extra operand 4";
pub(super) const INVALID: &[u8; 8] = b"invalid ";
pub(super) const OPERANDS: &[u8; 14] = b" operands 1..3";
pub(super) const ON_LINE: &[u8; 9] = b" on line ";
pub(super) const BAD_VIEW: &[u8; 31] = b"incompatible layout at operand ";
pub(super) const BAD_PAIR: &[u8; 32] = b"incompatible layout at operand 2";
pub(super) const NO_ROWS: &[u8; 13] = b"empty program";
pub(super) const NAME_INDEX: &[u8; 64] = &[
    b'G', b'0', b'0', b':', b'0', b'I', b'<', b'=', b'9', b'0', b'0', b'D', b'8', b'Q', b'C', b'0',
    b'3', b'O', b'0', b'@', b'0', b'0', b'0', b'L', b'0', b'0', b'5', b'0', b'?', b'E', b'0', b'4',
    b'0', b';', b'P', b'7', b'0', b'6', b'0', b'J', b'N', b'0', b'0', b'0', b'1', b'0', b'0', b'A',
    b'F', b'0', b'0', b'B', b'>', b'0', b'0', b'M', b'0', b'H', b'0', b'0', b'K', b'0', b'0', b'2',
];

/// Function numbers of the parser in one compiled program.
#[derive(Clone, Copy)]
pub struct Parser {
    pub neg: usize,
    pub between: usize,
    pub digit: usize,
    pub number: usize,
    pub table: usize,
    pub lookup: usize,
    pub width: usize,
    pub accepts: usize,
    pub fits: usize,
    pub message: usize,
    pub layout: usize,
    pub row: usize,
    pub line: usize,
    pub fields: usize,
    pub parse: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
/// Bytes a up to b of the index stand for numbers up to 33.
spec fn small(s: Seq<u8>, a: int, b: int) -> bool
    decreases b - a,
{
    a >= b || (48 <= s[a] <= 81 && small(s, a + 1, b))
}

proof fn small_at(s: Seq<u8>, a: int, b: int, j: int)
    requires small(s, a, b), a <= j < b,
    ensures 48 <= s[j] <= 81,
    decreases b - a,
{
    if a < j { small_at(s, a + 1, b, j); }
}

pub(super) proof fn index_small(j: int)
    requires 0 <= j < 64,
    ensures 48 <= NAME_INDEX@[j] <= 81,
{
    let s = NAME_INDEX@;
    if j < 16 {
        assert(small(s, 0, 16)) by { reveal_with_fuel(small, 17); }
        small_at(s, 0, 16, j);
    } else if j < 32 {
        assert(small(s, 16, 32)) by { reveal_with_fuel(small, 17); }
        small_at(s, 16, 32, j);
    } else if j < 48 {
        assert(small(s, 32, 48)) by { reveal_with_fuel(small, 17); }
        small_at(s, 32, 48, j);
    } else {
        assert(small(s, 48, 64)) by { reveal_with_fuel(small, 17); }
        small_at(s, 48, 64, j);
    }
}

/// The slot of name k holds k + 1, written from byte 48 on.
pub(super) proof fn index_names(k: int)
    requires 0 <= k < 33,
    ensures 0 <= crate::business_input::name_slot(k) < 64,
        NAME_INDEX@[crate::business_input::name_slot(k)] == 49 + k,
{
}

/// not: 1 for zero, else 0.
pub(super) open spec fn neg_code(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 4
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Push(0))
    &&& c[2].kind == Kind::Op(10) && c[3].kind == Kind::Finish
}

/// between: both closed bounds hold.
pub(super) open spec fn between_code(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 10
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Get(1))
    &&& c[2].kind == Kind::Op(11) && c[3].kind == Kind::Call(w.neg) && c[4].kind == Kind::Local(Local::Get(2))
    &&& c[5].kind == Kind::Local(Local::Get(0)) && c[6].kind == Kind::Op(11) && c[7].kind == Kind::Call(w.neg)
    &&& c[8].kind == Kind::Op(7) && c[9].kind == Kind::Finish
}

/// number: refuse an empty digit string.
pub(super) open spec fn number_head(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 9
    &&& c[0].kind == Kind::Local(Local::Get(1)) && c[1].kind == Kind::Local(Local::Get(0))
    &&& c[2].kind == Kind::Op(13) && c[3].kind == Kind::Op(11) && c[4].kind == Kind::Call(w.neg)
    &&& c[5].kind == Kind::If(9) && c[6].kind == Kind::Local(Local::Get(3)) && c[7].kind == Kind::Op(23)
    &&& c[8].kind == Kind::End(None)
}

/// number: stop at the end or read one digit.
pub(super) open spec fn number_digit(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 30
    &&& c[9].kind == Kind::Loop && c[10].kind == Kind::Local(Local::Get(1))
    &&& c[11].kind == Kind::Local(Local::Get(0)) && c[12].kind == Kind::Op(13) && c[13].kind == Kind::Op(10)
    &&& c[14].kind == Kind::If(17) && c[15].kind == Kind::Break(52) && c[16].kind == Kind::End(None)
    &&& c[17].kind == Kind::Local(Local::Get(0)) && c[18].kind == Kind::Local(Local::Get(1))
    &&& c[19].kind == Kind::Op(14) && c[20].kind == Kind::Call(w.digit)
    &&& c[21].kind == Kind::Local(Local::Set(5)) && c[22].kind == Kind::Local(Local::Get(5))
    &&& c[23].kind == Kind::Local(Local::Get(2)) && c[24].kind == Kind::Op(11)
    &&& c[25].kind == Kind::Call(w.neg) && c[26].kind == Kind::If(30)
    &&& c[27].kind == Kind::Local(Local::Get(3)) && c[28].kind == Kind::Op(23) && c[29].kind == Kind::End(None)
}

/// number: refuse overflow, then add the digit.
pub(super) open spec fn number_step(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 54
    &&& c[30].kind == Kind::Local(Local::Push(18446744073709551615)) && c[31].kind == Kind::Local(Local::Get(5))
    &&& c[32].kind == Kind::Op(1) && c[33].kind == Kind::Local(Local::Get(2)) && c[34].kind == Kind::Op(3)
    &&& c[35].kind == Kind::Local(Local::Get(4)) && c[36].kind == Kind::Op(11) && c[37].kind == Kind::If(41)
    &&& c[38].kind == Kind::Local(Local::Get(3)) && c[39].kind == Kind::Op(23) && c[40].kind == Kind::End(None)
    &&& c[41].kind == Kind::Local(Local::Get(4)) && c[42].kind == Kind::Local(Local::Get(2))
    &&& c[43].kind == Kind::Op(2) && c[44].kind == Kind::Local(Local::Get(5)) && c[45].kind == Kind::Op(0)
    &&& c[46].kind == Kind::Local(Local::Set(4)) && c[47].kind == Kind::Local(Local::Get(1))
    &&& c[48].kind == Kind::Local(Local::Push(1)) && c[49].kind == Kind::Op(0)
    &&& c[50].kind == Kind::Local(Local::Set(1)) && c[51].kind == Kind::End(Some(9))
    &&& c[52].kind == Kind::Local(Local::Get(4)) && c[53].kind == Kind::Finish
}

/// operation_id: slot of a name with two bytes or more.
pub(super) open spec fn lookup_head(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 28
    &&& c[0].kind == Kind::Local(Local::Get(2)) && c[1].kind == Kind::Op(13)
    &&& c[2].kind == Kind::Local(Local::Set(3)) && c[3].kind == Kind::Local(Local::Get(3))
    &&& c[4].kind == Kind::Local(Local::Push(2)) && c[5].kind == Kind::Op(11) && c[6].kind == Kind::If(10)
    &&& c[7].kind == Kind::Local(Local::Push(0)) && c[8].kind == Kind::Return && c[9].kind == Kind::End(None)
    &&& c[10].kind == Kind::Local(Local::Get(2)) && c[11].kind == Kind::Local(Local::Push(0))
    &&& c[12].kind == Kind::Op(14) && c[13].kind == Kind::Local(Local::Get(3))
    &&& c[14].kind == Kind::Local(Local::Push(12)) && c[15].kind == Kind::Op(2) && c[16].kind == Kind::Op(0)
    &&& c[17].kind == Kind::Local(Local::Get(2)) && c[18].kind == Kind::Local(Local::Get(3))
    &&& c[19].kind == Kind::Local(Local::Push(1)) && c[20].kind == Kind::Op(1) && c[21].kind == Kind::Op(14)
    &&& c[22].kind == Kind::Local(Local::Push(4)) && c[23].kind == Kind::Op(5) && c[24].kind == Kind::Op(1)
    &&& c[25].kind == Kind::Local(Local::Push(63)) && c[26].kind == Kind::Op(7)
    &&& c[27].kind == Kind::Local(Local::Set(4))
}

/// operation_id: compare the whole name.
pub(super) open spec fn lookup_tail(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 50
    &&& c[28].kind == Kind::Local(Local::Get(1)) && c[29].kind == Kind::Local(Local::Get(4))
    &&& c[30].kind == Kind::Op(14) && c[31].kind == Kind::Local(Local::Push(48)) && c[32].kind == Kind::Op(1)
    &&& c[33].kind == Kind::Local(Local::Set(5)) && c[34].kind == Kind::Local(Local::Get(5))
    &&& c[35].kind == Kind::If(48) && c[36].kind == Kind::Local(Local::Get(0))
    &&& c[37].kind == Kind::Local(Local::Get(5)) && c[38].kind == Kind::Local(Local::Push(1))
    &&& c[39].kind == Kind::Op(1) && c[40].kind == Kind::Op(14) && c[41].kind == Kind::Local(Local::Get(2))
    &&& c[42].kind == Kind::Op(20) && c[43].kind == Kind::If(47) && c[44].kind == Kind::Local(Local::Get(5))
    &&& c[45].kind == Kind::Return && c[46].kind == Kind::End(None) && c[47].kind == Kind::End(None)
    &&& c[48].kind == Kind::Local(Local::Push(0)) && c[49].kind == Kind::Finish
}

/// on_line: append the line number to a message.
pub(super) open spec fn message_code(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 8
    &&& c[0].kind == Kind::Local(Local::Get(0)) && column_text(c[1].kind, bytes, ON_LINE@)
    &&& c[2].kind == Kind::Op(17) && c[3].kind == Kind::Local(Local::Get(0))
    &&& c[4].kind == Kind::Local(Local::Get(1)) && c[5].kind == Kind::Op(21)
    &&& c[6].kind == Kind::Local(Local::Get(0)) && c[7].kind == Kind::Finish
}

/// operation_index: the table of slots.
pub(super) open spec fn table_code(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 2
    &&& column_text(c[0].kind, bytes, NAME_INDEX@) && c[1].kind == Kind::Finish
}

/// layout: check the operands in the order 3, 1, 2.
pub(super) open spec fn layout_loop(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 36
    &&& c[0].kind == Kind::Local(Local::Push(2)) && c[1].kind == Kind::Local(Local::Set(3))
    &&& c[2].kind == Kind::Loop && c[3].kind == Kind::Local(Local::Get(0))
    &&& c[4].kind == Kind::Local(Local::Get(3)) && c[5].kind == Kind::Local(Local::Get(1))
    &&& c[6].kind == Kind::Local(Local::Get(3)) && c[7].kind == Kind::Op(14) && c[8].kind == Kind::Call(w.fits)
    &&& c[9].kind == Kind::Call(w.neg) && c[10].kind == Kind::If(23)
    &&& column_text(c[11].kind, bytes, BAD_VIEW@) && c[12].kind == Kind::Local(Local::Set(6))
    &&& c[13].kind == Kind::Local(Local::Get(6)) && c[14].kind == Kind::Local(Local::Get(3))
    &&& c[15].kind == Kind::Local(Local::Push(1)) && c[16].kind == Kind::Op(0) && c[17].kind == Kind::Op(21)
    &&& c[18].kind == Kind::Local(Local::Get(6)) && c[19].kind == Kind::Local(Local::Get(2))
    &&& c[20].kind == Kind::Call(w.message) && c[21].kind == Kind::Op(23) && c[22].kind == Kind::End(None)
    &&& c[23].kind == Kind::Local(Local::Get(3)) && c[24].kind == Kind::Local(Local::Push(1))
    &&& c[25].kind == Kind::Op(10) && c[26].kind == Kind::If(29) && c[27].kind == Kind::Break(36)
    &&& c[28].kind == Kind::End(None) && c[29].kind == Kind::Local(Local::Get(3))
    &&& c[30].kind == Kind::Local(Local::Push(1)) && c[31].kind == Kind::Op(0)
    &&& c[32].kind == Kind::Local(Local::Push(3)) && c[33].kind == Kind::Op(4)
    &&& c[34].kind == Kind::Local(Local::Set(3)) && c[35].kind == Kind::End(Some(2))
}

/// layout: the two operands of a join.
pub(super) open spec fn layout_pair(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 76
    &&& c[36].kind == Kind::Local(Local::Get(1)) && c[37].kind == Kind::Local(Local::Push(0))
    &&& c[38].kind == Kind::Op(14) && c[39].kind == Kind::Local(Local::Set(4))
    &&& c[40].kind == Kind::Local(Local::Get(1)) && c[41].kind == Kind::Local(Local::Push(1))
    &&& c[42].kind == Kind::Op(14) && c[43].kind == Kind::Local(Local::Set(5))
    &&& c[44].kind == Kind::Local(Local::Get(0)) && c[45].kind == Kind::Local(Local::Push(21))
    &&& c[46].kind == Kind::Op(10) && c[47].kind == Kind::Local(Local::Get(0))
    &&& c[48].kind == Kind::Local(Local::Push(25)) && c[49].kind == Kind::Local(Local::Push(27))
    &&& c[50].kind == Kind::Call(w.between) && c[51].kind == Kind::Op(8) && c[52].kind == Kind::If(76)
    &&& c[53].kind == Kind::Local(Local::Get(4)) && c[54].kind == Kind::Local(Local::Push(8))
    &&& c[55].kind == Kind::Op(10) && c[56].kind == Kind::If(60) && c[57].kind == Kind::Local(Local::Get(5))
    &&& c[58].kind == Kind::Local(Local::Set(4)) && c[59].kind == Kind::End(None)
    &&& c[60].kind == Kind::Local(Local::Get(5)) && c[61].kind == Kind::Local(Local::Push(8))
    &&& c[62].kind == Kind::Op(10) && c[63].kind == Kind::Call(w.neg)
    &&& c[64].kind == Kind::Local(Local::Get(4)) && c[65].kind == Kind::Local(Local::Get(5))
    &&& c[66].kind == Kind::Op(10) && c[67].kind == Kind::Call(w.neg) && c[68].kind == Kind::Op(7)
    &&& c[69].kind == Kind::If(75) && column_text(c[70].kind, bytes, BAD_PAIR@)
    &&& c[71].kind == Kind::Local(Local::Get(2)) && c[72].kind == Kind::Call(w.message)
    &&& c[73].kind == Kind::Op(23) && c[74].kind == Kind::End(None) && c[75].kind == Kind::End(None)
}

/// layout: result views of the first operations.
pub(super) open spec fn layout_first(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 109
    &&& c[76].kind == Kind::Local(Local::Get(0)) && c[77].kind == Kind::Local(Local::Push(4))
    &&& c[78].kind == Kind::Op(11) && c[79].kind == Kind::If(83) && c[80].kind == Kind::Local(Local::Push(1))
    &&& c[81].kind == Kind::Return && c[82].kind == Kind::End(None) && c[83].kind == Kind::Local(Local::Get(0))
    &&& c[84].kind == Kind::Local(Local::Push(5)) && c[85].kind == Kind::Op(10)
    &&& c[86].kind == Kind::Local(Local::Get(0)) && c[87].kind == Kind::Local(Local::Push(20))
    &&& c[88].kind == Kind::Op(10) && c[89].kind == Kind::Op(8) && c[90].kind == Kind::If(94)
    &&& c[91].kind == Kind::Local(Local::Push(7)) && c[92].kind == Kind::Return && c[93].kind == Kind::End(None)
    &&& c[94].kind == Kind::Local(Local::Get(0)) && c[95].kind == Kind::Local(Local::Push(7))
    &&& c[96].kind == Kind::Op(10) && c[97].kind == Kind::If(101) && c[98].kind == Kind::Local(Local::Push(4))
    &&& c[99].kind == Kind::Return && c[100].kind == Kind::End(None)
    &&& c[101].kind == Kind::Local(Local::Get(0)) && c[102].kind == Kind::Local(Local::Push(8))
    &&& c[103].kind == Kind::Op(10) && c[104].kind == Kind::If(108)
    &&& c[105].kind == Kind::Local(Local::Push(5)) && c[106].kind == Kind::Return
    &&& c[107].kind == Kind::End(None) && c[108].kind == Kind::Local(Local::Get(0))
}

/// layout: result views of the later operations.
pub(super) open spec fn layout_mid(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 142
    &&& c[109].kind == Kind::Local(Local::Push(9)) && c[110].kind == Kind::Local(Local::Push(10))
    &&& c[111].kind == Kind::Call(w.between) && c[112].kind == Kind::Local(Local::Get(0))
    &&& c[113].kind == Kind::Local(Local::Push(33)) && c[114].kind == Kind::Op(10) && c[115].kind == Kind::Op(8)
    &&& c[116].kind == Kind::If(120) && c[117].kind == Kind::Local(Local::Push(6))
    &&& c[118].kind == Kind::Return && c[119].kind == Kind::End(None)
    &&& c[120].kind == Kind::Local(Local::Get(0)) && c[121].kind == Kind::Local(Local::Push(15))
    &&& c[122].kind == Kind::Op(10) && c[123].kind == Kind::Local(Local::Get(0))
    &&& c[124].kind == Kind::Local(Local::Push(19)) && c[125].kind == Kind::Op(10) && c[126].kind == Kind::Op(8)
    &&& c[127].kind == Kind::If(131) && c[128].kind == Kind::Local(Local::Push(2))
    &&& c[129].kind == Kind::Return && c[130].kind == Kind::End(None)
    &&& c[131].kind == Kind::Local(Local::Get(0)) && c[132].kind == Kind::Local(Local::Push(16))
    &&& c[133].kind == Kind::Op(10) && c[134].kind == Kind::Local(Local::Get(0))
    &&& c[135].kind == Kind::Local(Local::Push(18)) && c[136].kind == Kind::Op(10) && c[137].kind == Kind::Op(8)
    &&& c[138].kind == Kind::If(142) && c[139].kind == Kind::Local(Local::Push(3))
    &&& c[140].kind == Kind::Return && c[141].kind == Kind::End(None)
}

/// layout: the view that follows an operand.
pub(super) open spec fn layout_last(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 169
    &&& c[142].kind == Kind::Local(Local::Get(0)) && c[143].kind == Kind::Local(Local::Push(21))
    &&& c[144].kind == Kind::Op(10) && c[145].kind == Kind::Local(Local::Get(0))
    &&& c[146].kind == Kind::Local(Local::Push(25)) && c[147].kind == Kind::Local(Local::Push(29))
    &&& c[148].kind == Kind::Call(w.between) && c[149].kind == Kind::Op(8) && c[150].kind == Kind::If(167)
    &&& c[151].kind == Kind::Local(Local::Get(4)) && c[152].kind == Kind::Local(Local::Push(1))
    &&& c[153].kind == Kind::Local(Local::Push(2)) && c[154].kind == Kind::Call(w.between)
    &&& c[155].kind == Kind::If(159) && c[156].kind == Kind::Local(Local::Get(4)) && c[157].kind == Kind::Return
    &&& c[158].kind == Kind::End(None) && c[159].kind == Kind::Local(Local::Get(0))
    &&& c[160].kind == Kind::Local(Local::Push(21)) && c[161].kind == Kind::Op(10)
    &&& c[162].kind == Kind::If(166) && c[163].kind == Kind::Local(Local::Push(2))
    &&& c[164].kind == Kind::Return && c[165].kind == Kind::End(None) && c[166].kind == Kind::End(None)
    &&& c[167].kind == Kind::Local(Local::Push(0)) && c[168].kind == Kind::Finish
}

/// parse_row: refuse a row beyond the limit.
pub(super) open spec fn row_limit(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 12
    &&& c[0].kind == Kind::Local(Local::Get(1)) && c[1].kind == Kind::Op(13)
    &&& c[2].kind == Kind::Local(Local::Set(5)) && c[3].kind == Kind::Local(Local::Get(5))
    &&& c[4].kind == Kind::Local(Local::Push(45056)) && c[5].kind == Kind::Op(10) && c[6].kind == Kind::If(12)
    &&& column_text(c[7].kind, bytes, ROW_LIMIT@) && c[8].kind == Kind::Local(Local::Get(4))
    &&& c[9].kind == Kind::Call(w.message) && c[10].kind == Kind::Op(23) && c[11].kind == Kind::End(None)
}

/// parse_row: refuse an unknown operation.
pub(super) open spec fn row_name(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 27
    &&& c[12].kind == Kind::Local(Local::Get(2)) && c[13].kind == Kind::Local(Local::Get(3))
    &&& c[14].kind == Kind::Local(Local::Get(0)) && c[15].kind == Kind::Local(Local::Push(0))
    &&& c[16].kind == Kind::Op(14) && c[17].kind == Kind::Call(w.lookup)
    &&& c[18].kind == Kind::Local(Local::Set(6)) && c[19].kind == Kind::Local(Local::Get(6))
    &&& c[20].kind == Kind::Call(w.neg) && c[21].kind == Kind::If(27)
    &&& column_text(c[22].kind, bytes, UNKNOWN@) && c[23].kind == Kind::Local(Local::Get(4))
    &&& c[24].kind == Kind::Call(w.message) && c[25].kind == Kind::Op(23) && c[26].kind == Kind::End(None)
}

/// parse_row: store the operation and open the views.
pub(super) open spec fn row_open(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 38
    &&& c[27].kind == Kind::Local(Local::Get(6)) && c[28].kind == Kind::Call(w.width)
    &&& c[29].kind == Kind::Local(Local::Set(7)) && c[30].kind == Kind::Local(Local::Get(1))
    &&& c[31].kind == Kind::Local(Local::Get(6)) && c[32].kind == Kind::Op(16)
    &&& c[33].kind == Kind::Local(Local::Get(1)) && c[34].kind == Kind::Local(Local::Push(0))
    &&& c[35].kind == Kind::Op(16) && c[36].kind == Kind::Op(12) && c[37].kind == Kind::Local(Local::Set(20))
}

/// parse_row: build the message, refuse a missing operand.
pub(super) open spec fn slot_open(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 60
    &&& c[38].kind == Kind::Loop && c[39].kind == Kind::Local(Local::Get(9))
    &&& c[40].kind == Kind::Local(Local::Push(1)) && c[41].kind == Kind::Op(0)
    &&& c[42].kind == Kind::Local(Local::Set(10)) && column_text(c[43].kind, bytes, BAD_OPERAND@)
    &&& c[44].kind == Kind::Local(Local::Set(12)) && c[45].kind == Kind::Local(Local::Get(12))
    &&& c[46].kind == Kind::Local(Local::Get(10)) && c[47].kind == Kind::Op(21)
    &&& c[48].kind == Kind::Local(Local::Get(12)) && c[49].kind == Kind::Local(Local::Get(4))
    &&& c[50].kind == Kind::Call(w.message) && c[51].kind == Kind::Op(22)
    &&& c[52].kind == Kind::Local(Local::Get(10)) && c[53].kind == Kind::Local(Local::Get(0))
    &&& c[54].kind == Kind::Op(13) && c[55].kind == Kind::Op(10) && c[56].kind == Kind::If(60)
    &&& c[57].kind == Kind::Local(Local::Get(12)) && c[58].kind == Kind::Op(23) && c[59].kind == Kind::End(None)
}

/// parse_row: mark, start and radix of a token.
pub(super) open spec fn slot_prefix(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 98
    &&& c[60].kind == Kind::Local(Local::Get(0)) && c[61].kind == Kind::Local(Local::Get(10))
    &&& c[62].kind == Kind::Op(14) && c[63].kind == Kind::Local(Local::Set(11))
    &&& c[64].kind == Kind::Local(Local::Get(11)) && c[65].kind == Kind::Local(Local::Push(0))
    &&& c[66].kind == Kind::Op(14) && c[67].kind == Kind::Local(Local::Push(36)) && c[68].kind == Kind::Op(10)
    &&& c[69].kind == Kind::Local(Local::Set(13)) && c[70].kind == Kind::Local(Local::Get(13))
    &&& c[71].kind == Kind::Local(Local::Set(14)) && c[72].kind == Kind::Local(Local::Push(10))
    &&& c[73].kind == Kind::Local(Local::Set(15)) && c[74].kind == Kind::Local(Local::Get(11))
    &&& c[75].kind == Kind::Op(13) && c[76].kind == Kind::Local(Local::Push(2)) && c[77].kind == Kind::Op(11)
    &&& c[78].kind == Kind::Call(w.neg) && c[79].kind == Kind::If(98)
    &&& c[80].kind == Kind::Local(Local::Get(11)) && c[81].kind == Kind::Local(Local::Push(0))
    &&& c[82].kind == Kind::Op(14) && c[83].kind == Kind::Local(Local::Push(48)) && c[84].kind == Kind::Op(10)
    &&& c[85].kind == Kind::Local(Local::Get(11)) && c[86].kind == Kind::Local(Local::Push(1))
    &&& c[87].kind == Kind::Op(14) && c[88].kind == Kind::Local(Local::Push(120)) && c[89].kind == Kind::Op(10)
    &&& c[90].kind == Kind::Op(7) && c[91].kind == Kind::If(97) && c[92].kind == Kind::Local(Local::Push(2))
    &&& c[93].kind == Kind::Local(Local::Set(14)) && c[94].kind == Kind::Local(Local::Push(16))
    &&& c[95].kind == Kind::Local(Local::Set(15)) && c[96].kind == Kind::End(None)
    &&& c[97].kind == Kind::End(None)
}

/// parse_row: read the digits.
pub(super) open spec fn slot_number(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 108
    &&& c[98].kind == Kind::Local(Local::Get(11)) && c[99].kind == Kind::Local(Local::Get(14))
    &&& c[100].kind == Kind::Local(Local::Get(15)) && c[101].kind == Kind::Local(Local::Get(12))
    &&& c[102].kind == Kind::Call(w.number) && c[103].kind == Kind::Local(Local::Set(16))
    &&& c[104].kind == Kind::Local(Local::Get(16)) && c[105].kind == Kind::Local(Local::Set(18))
    &&& c[106].kind == Kind::Local(Local::Push(8)) && c[107].kind == Kind::Local(Local::Set(19))
}

/// parse_row: resolve a reference to an earlier row.
pub(super) open spec fn slot_edge(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 143
    &&& c[108].kind == Kind::Local(Local::Get(13)) && c[109].kind == Kind::If(143)
    &&& c[110].kind == Kind::Local(Local::Get(16)) && c[111].kind == Kind::Local(Local::Get(5))
    &&& c[112].kind == Kind::Local(Local::Push(11)) && c[113].kind == Kind::Op(3) && c[114].kind == Kind::Op(11)
    &&& c[115].kind == Kind::Call(w.neg) && c[116].kind == Kind::If(120)
    &&& c[117].kind == Kind::Local(Local::Get(12)) && c[118].kind == Kind::Op(23)
    &&& c[119].kind == Kind::End(None) && c[120].kind == Kind::Local(Local::Get(16))
    &&& c[121].kind == Kind::Local(Local::Push(11)) && c[122].kind == Kind::Op(2)
    &&& c[123].kind == Kind::Local(Local::Set(17)) && c[124].kind == Kind::Local(Local::Get(1))
    &&& c[125].kind == Kind::Local(Local::Get(17)) && c[126].kind == Kind::Local(Local::Push(8))
    &&& c[127].kind == Kind::Op(0) && c[128].kind == Kind::Op(14) && c[129].kind == Kind::Local(Local::Set(18))
    &&& c[130].kind == Kind::Local(Local::Get(1)) && c[131].kind == Kind::Local(Local::Get(17))
    &&& c[132].kind == Kind::Local(Local::Push(9)) && c[133].kind == Kind::Op(0) && c[134].kind == Kind::Op(14)
    &&& c[135].kind == Kind::Local(Local::Set(19)) && c[136].kind == Kind::Local(Local::Get(8))
    &&& c[137].kind == Kind::Local(Local::Push(1)) && c[138].kind == Kind::Local(Local::Get(9))
    &&& c[139].kind == Kind::Op(5) && c[140].kind == Kind::Op(8) && c[141].kind == Kind::Local(Local::Set(8))
    &&& c[142].kind == Kind::End(None)
}

/// parse_row: check the value and store it.
pub(super) open spec fn slot_guard(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 160
    &&& c[143].kind == Kind::Local(Local::Get(6)) && c[144].kind == Kind::Local(Local::Get(7))
    &&& c[145].kind == Kind::Local(Local::Get(9)) && c[146].kind == Kind::Local(Local::Get(18))
    &&& c[147].kind == Kind::Local(Local::Get(13)) && c[148].kind == Kind::Call(w.accepts)
    &&& c[149].kind == Kind::Call(w.neg) && c[150].kind == Kind::If(154)
    &&& c[151].kind == Kind::Local(Local::Get(12)) && c[152].kind == Kind::Op(23)
    &&& c[153].kind == Kind::End(None) && c[154].kind == Kind::Local(Local::Get(1))
    &&& c[155].kind == Kind::Local(Local::Get(16)) && c[156].kind == Kind::Op(16)
    &&& c[157].kind == Kind::Local(Local::Get(20)) && c[158].kind == Kind::Local(Local::Get(19))
    &&& c[159].kind == Kind::Op(16)
}

/// parse_row: keep the operand and go on.
pub(super) open spec fn slot_close(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 190
    &&& c[160].kind == Kind::Local(Local::Get(9)) && c[161].kind == Kind::Local(Local::Push(0))
    &&& c[162].kind == Kind::Op(10) && c[163].kind == Kind::If(167)
    &&& c[164].kind == Kind::Local(Local::Get(18)) && c[165].kind == Kind::Local(Local::Set(21))
    &&& c[166].kind == Kind::End(None) && c[167].kind == Kind::Local(Local::Get(9))
    &&& c[168].kind == Kind::Local(Local::Push(1)) && c[169].kind == Kind::Op(10)
    &&& c[170].kind == Kind::If(174) && c[171].kind == Kind::Local(Local::Get(18))
    &&& c[172].kind == Kind::Local(Local::Set(22)) && c[173].kind == Kind::End(None)
    &&& c[174].kind == Kind::Local(Local::Get(9)) && c[175].kind == Kind::Local(Local::Push(2))
    &&& c[176].kind == Kind::Op(10) && c[177].kind == Kind::If(181)
    &&& c[178].kind == Kind::Local(Local::Get(18)) && c[179].kind == Kind::Local(Local::Set(23))
    &&& c[180].kind == Kind::End(None) && c[181].kind == Kind::Local(Local::Get(10))
    &&& c[182].kind == Kind::Local(Local::Set(9)) && c[183].kind == Kind::Local(Local::Get(9))
    &&& c[184].kind == Kind::Local(Local::Push(3)) && c[185].kind == Kind::Op(10)
    &&& c[186].kind == Kind::If(189) && c[187].kind == Kind::Break(190) && c[188].kind == Kind::End(None)
    &&& c[189].kind == Kind::End(Some(38))
}

/// parse_row: refuse a fourth operand, then find the view.
pub(super) open spec fn row_extra(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 206
    &&& c[190].kind == Kind::Local(Local::Get(0)) && c[191].kind == Kind::Op(13)
    &&& c[192].kind == Kind::Local(Local::Push(4)) && c[193].kind == Kind::Op(10)
    &&& c[194].kind == Kind::Call(w.neg) && c[195].kind == Kind::If(201)
    &&& column_text(c[196].kind, bytes, EXTRA@) && c[197].kind == Kind::Local(Local::Get(4))
    &&& c[198].kind == Kind::Call(w.message) && c[199].kind == Kind::Op(23) && c[200].kind == Kind::End(None)
    &&& c[201].kind == Kind::Local(Local::Get(6)) && c[202].kind == Kind::Local(Local::Get(20))
    &&& c[203].kind == Kind::Local(Local::Get(4)) && c[204].kind == Kind::Call(w.layout)
    &&& c[205].kind == Kind::Local(Local::Set(19))
}

/// parse_row: refuse operands outside the domain.
pub(super) open spec fn row_valid(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 228
    &&& c[206].kind == Kind::Local(Local::Get(6)) && c[207].kind == Kind::Local(Local::Get(21))
    &&& c[208].kind == Kind::Local(Local::Get(22)) && c[209].kind == Kind::Local(Local::Get(23))
    &&& c[210].kind == Kind::Op(26) && c[211].kind == Kind::Call(w.neg) && c[212].kind == Kind::If(228)
    &&& column_text(c[213].kind, bytes, INVALID@) && c[214].kind == Kind::Local(Local::Set(12))
    &&& c[215].kind == Kind::Local(Local::Get(12)) && c[216].kind == Kind::Local(Local::Get(0))
    &&& c[217].kind == Kind::Local(Local::Push(0)) && c[218].kind == Kind::Op(14) && c[219].kind == Kind::Op(17)
    &&& c[220].kind == Kind::Local(Local::Get(12)) && column_text(c[221].kind, bytes, OPERANDS@)
    &&& c[222].kind == Kind::Op(17) && c[223].kind == Kind::Local(Local::Get(12))
    &&& c[224].kind == Kind::Local(Local::Get(4)) && c[225].kind == Kind::Call(w.message)
    &&& c[226].kind == Kind::Op(23) && c[227].kind == Kind::End(None)
}

/// parse_row: complete the row.
pub(super) open spec fn row_store(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 258
    &&& c[228].kind == Kind::Local(Local::Get(1)) && c[229].kind == Kind::Local(Local::Get(5))
    &&& c[230].kind == Kind::Local(Local::Push(1)) && c[231].kind == Kind::Op(0)
    &&& c[232].kind == Kind::Local(Local::Get(8)) && c[233].kind == Kind::Op(15)
    &&& c[234].kind == Kind::Local(Local::Get(1)) && c[235].kind == Kind::Local(Local::Get(21))
    &&& c[236].kind == Kind::Op(16) && c[237].kind == Kind::Local(Local::Get(1))
    &&& c[238].kind == Kind::Local(Local::Get(22)) && c[239].kind == Kind::Op(16)
    &&& c[240].kind == Kind::Local(Local::Get(1)) && c[241].kind == Kind::Local(Local::Get(23))
    &&& c[242].kind == Kind::Op(16) && c[243].kind == Kind::Local(Local::Get(1))
    &&& c[244].kind == Kind::Local(Local::Get(6)) && c[245].kind == Kind::Local(Local::Get(21))
    &&& c[246].kind == Kind::Local(Local::Get(22)) && c[247].kind == Kind::Local(Local::Get(23))
    &&& c[248].kind == Kind::Op(25) && c[249].kind == Kind::Op(16) && c[250].kind == Kind::Local(Local::Get(1))
    &&& c[251].kind == Kind::Local(Local::Get(19)) && c[252].kind == Kind::Op(16)
    &&& c[253].kind == Kind::Local(Local::Get(1)) && c[254].kind == Kind::Local(Local::Get(4))
    &&& c[255].kind == Kind::Op(16) && c[256].kind == Kind::Local(Local::Push(0)) && c[257].kind == Kind::Finish
}

/// parse: open the rows, stop at the end.
pub(super) open spec fn parse_head(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 13
    &&& c[0].kind == Kind::Op(12) && c[1].kind == Kind::Local(Local::Set(2)) && c[2].kind == Kind::Call(w.table)
    &&& c[3].kind == Kind::Local(Local::Set(7)) && c[4].kind == Kind::Loop
    &&& c[5].kind == Kind::Local(Local::Get(3)) && c[6].kind == Kind::Local(Local::Get(0))
    &&& c[7].kind == Kind::Op(13) && c[8].kind == Kind::Op(11) && c[9].kind == Kind::Call(w.neg)
    &&& c[10].kind == Kind::If(13) && c[11].kind == Kind::Break(43) && c[12].kind == Kind::End(None)
}

/// parse: one line.
pub(super) open spec fn parse_line(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 43
    &&& c[13].kind == Kind::Local(Local::Get(4)) && c[14].kind == Kind::Local(Local::Push(1))
    &&& c[15].kind == Kind::Op(0) && c[16].kind == Kind::Local(Local::Set(4))
    &&& c[17].kind == Kind::Local(Local::Get(0)) && c[18].kind == Kind::Local(Local::Get(3))
    &&& c[19].kind == Kind::Call(w.line) && c[20].kind == Kind::Local(Local::Set(5))
    &&& c[21].kind == Kind::Local(Local::Get(0)) && c[22].kind == Kind::Local(Local::Get(3))
    &&& c[23].kind == Kind::Local(Local::Get(5)) && c[24].kind == Kind::Local(Local::Push(1))
    &&& c[25].kind == Kind::Call(w.fields) && c[26].kind == Kind::Local(Local::Set(6))
    &&& c[27].kind == Kind::Local(Local::Get(6)) && c[28].kind == Kind::Op(13) && c[29].kind == Kind::If(38)
    &&& c[30].kind == Kind::Local(Local::Get(6)) && c[31].kind == Kind::Local(Local::Get(2))
    &&& c[32].kind == Kind::Local(Local::Get(1)) && c[33].kind == Kind::Local(Local::Get(7))
    &&& c[34].kind == Kind::Local(Local::Get(4)) && c[35].kind == Kind::Call(w.row)
    &&& c[36].kind == Kind::Op(22) && c[37].kind == Kind::End(None) && c[38].kind == Kind::Local(Local::Get(5))
    &&& c[39].kind == Kind::Local(Local::Push(1)) && c[40].kind == Kind::Op(0)
    &&& c[41].kind == Kind::Local(Local::Set(3)) && c[42].kind == Kind::End(Some(4))
}

/// parse: refuse a program without rows.
pub(super) open spec fn parse_tail(c: Seq<Instruction>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& c.len() >= 52
    &&& c[43].kind == Kind::Local(Local::Get(2)) && c[44].kind == Kind::Op(13)
    &&& c[45].kind == Kind::Call(w.neg) && c[46].kind == Kind::If(50)
    &&& column_text(c[47].kind, bytes, NO_ROWS@) && c[48].kind == Kind::Op(23) && c[49].kind == Kind::End(None)
    &&& c[50].kind == Kind::Local(Local::Get(2)) && c[51].kind == Kind::Finish
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> neg_code(c@, _bytes@, *_w)))]
fn check_neg_code(c: &[Instruction], _bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 4
        && matches!(c[0].kind, Kind::Local(Local::Get(0))) && matches!(c[1].kind, Kind::Local(Local::Push(0)))
        && matches!(c[2].kind, Kind::Op(10)) && matches!(c[3].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> between_code(c@, _bytes@, *w)))]
fn check_between_code(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 10
        && matches!(c[0].kind, Kind::Local(Local::Get(0))) && matches!(c[1].kind, Kind::Local(Local::Get(1)))
        && matches!(c[2].kind, Kind::Op(11)) && calls_to(c[3].kind, w.neg)
        && matches!(c[4].kind, Kind::Local(Local::Get(2))) && matches!(c[5].kind, Kind::Local(Local::Get(0)))
        && matches!(c[6].kind, Kind::Op(11)) && calls_to(c[7].kind, w.neg)
        && matches!(c[8].kind, Kind::Op(7)) && matches!(c[9].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> number_head(c@, _bytes@, *w)))]
fn check_number_head(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 9
        && matches!(c[0].kind, Kind::Local(Local::Get(1))) && matches!(c[1].kind, Kind::Local(Local::Get(0)))
        && matches!(c[2].kind, Kind::Op(13)) && matches!(c[3].kind, Kind::Op(11))
        && calls_to(c[4].kind, w.neg) && matches!(c[5].kind, Kind::If(9))
        && matches!(c[6].kind, Kind::Local(Local::Get(3))) && matches!(c[7].kind, Kind::Op(23))
        && matches!(c[8].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> number_digit(c@, _bytes@, *w)))]
fn check_number_digit(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 30
        && matches!(c[9].kind, Kind::Loop) && matches!(c[10].kind, Kind::Local(Local::Get(1)))
        && matches!(c[11].kind, Kind::Local(Local::Get(0))) && matches!(c[12].kind, Kind::Op(13))
        && matches!(c[13].kind, Kind::Op(10)) && matches!(c[14].kind, Kind::If(17))
        && matches!(c[15].kind, Kind::Break(52)) && matches!(c[16].kind, Kind::End(None))
        && matches!(c[17].kind, Kind::Local(Local::Get(0))) && matches!(c[18].kind, Kind::Local(Local::Get(1)))
        && matches!(c[19].kind, Kind::Op(14)) && calls_to(c[20].kind, w.digit)
        && matches!(c[21].kind, Kind::Local(Local::Set(5))) && matches!(c[22].kind, Kind::Local(Local::Get(5)))
        && matches!(c[23].kind, Kind::Local(Local::Get(2))) && matches!(c[24].kind, Kind::Op(11))
        && calls_to(c[25].kind, w.neg) && matches!(c[26].kind, Kind::If(30))
        && matches!(c[27].kind, Kind::Local(Local::Get(3))) && matches!(c[28].kind, Kind::Op(23))
        && matches!(c[29].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> number_step(c@, _bytes@, *_w)))]
fn check_number_step(c: &[Instruction], _bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 54
        && matches!(c[30].kind, Kind::Local(Local::Push(18446744073709551615)))
        && matches!(c[31].kind, Kind::Local(Local::Get(5))) && matches!(c[32].kind, Kind::Op(1))
        && matches!(c[33].kind, Kind::Local(Local::Get(2))) && matches!(c[34].kind, Kind::Op(3))
        && matches!(c[35].kind, Kind::Local(Local::Get(4))) && matches!(c[36].kind, Kind::Op(11))
        && matches!(c[37].kind, Kind::If(41)) && matches!(c[38].kind, Kind::Local(Local::Get(3)))
        && matches!(c[39].kind, Kind::Op(23)) && matches!(c[40].kind, Kind::End(None))
        && matches!(c[41].kind, Kind::Local(Local::Get(4))) && matches!(c[42].kind, Kind::Local(Local::Get(2)))
        && matches!(c[43].kind, Kind::Op(2)) && matches!(c[44].kind, Kind::Local(Local::Get(5)))
        && matches!(c[45].kind, Kind::Op(0)) && matches!(c[46].kind, Kind::Local(Local::Set(4)))
        && matches!(c[47].kind, Kind::Local(Local::Get(1))) && matches!(c[48].kind, Kind::Local(Local::Push(1)))
        && matches!(c[49].kind, Kind::Op(0)) && matches!(c[50].kind, Kind::Local(Local::Set(1)))
        && matches!(c[51].kind, Kind::End(Some(9))) && matches!(c[52].kind, Kind::Local(Local::Get(4)))
        && matches!(c[53].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> lookup_head(c@, _bytes@, *_w)))]
fn check_lookup_head(c: &[Instruction], _bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 28
        && matches!(c[0].kind, Kind::Local(Local::Get(2))) && matches!(c[1].kind, Kind::Op(13))
        && matches!(c[2].kind, Kind::Local(Local::Set(3))) && matches!(c[3].kind, Kind::Local(Local::Get(3)))
        && matches!(c[4].kind, Kind::Local(Local::Push(2))) && matches!(c[5].kind, Kind::Op(11))
        && matches!(c[6].kind, Kind::If(10)) && matches!(c[7].kind, Kind::Local(Local::Push(0)))
        && matches!(c[8].kind, Kind::Return) && matches!(c[9].kind, Kind::End(None))
        && matches!(c[10].kind, Kind::Local(Local::Get(2))) && matches!(c[11].kind, Kind::Local(Local::Push(0)))
        && matches!(c[12].kind, Kind::Op(14)) && matches!(c[13].kind, Kind::Local(Local::Get(3)))
        && matches!(c[14].kind, Kind::Local(Local::Push(12))) && matches!(c[15].kind, Kind::Op(2))
        && matches!(c[16].kind, Kind::Op(0)) && matches!(c[17].kind, Kind::Local(Local::Get(2)))
        && matches!(c[18].kind, Kind::Local(Local::Get(3))) && matches!(c[19].kind, Kind::Local(Local::Push(1)))
        && matches!(c[20].kind, Kind::Op(1)) && matches!(c[21].kind, Kind::Op(14))
        && matches!(c[22].kind, Kind::Local(Local::Push(4))) && matches!(c[23].kind, Kind::Op(5))
        && matches!(c[24].kind, Kind::Op(1)) && matches!(c[25].kind, Kind::Local(Local::Push(63)))
        && matches!(c[26].kind, Kind::Op(7)) && matches!(c[27].kind, Kind::Local(Local::Set(4)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> lookup_tail(c@, _bytes@, *_w)))]
fn check_lookup_tail(c: &[Instruction], _bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 50
        && matches!(c[28].kind, Kind::Local(Local::Get(1))) && matches!(c[29].kind, Kind::Local(Local::Get(4)))
        && matches!(c[30].kind, Kind::Op(14)) && matches!(c[31].kind, Kind::Local(Local::Push(48)))
        && matches!(c[32].kind, Kind::Op(1)) && matches!(c[33].kind, Kind::Local(Local::Set(5)))
        && matches!(c[34].kind, Kind::Local(Local::Get(5))) && matches!(c[35].kind, Kind::If(48))
        && matches!(c[36].kind, Kind::Local(Local::Get(0))) && matches!(c[37].kind, Kind::Local(Local::Get(5)))
        && matches!(c[38].kind, Kind::Local(Local::Push(1))) && matches!(c[39].kind, Kind::Op(1))
        && matches!(c[40].kind, Kind::Op(14)) && matches!(c[41].kind, Kind::Local(Local::Get(2)))
        && matches!(c[42].kind, Kind::Op(20)) && matches!(c[43].kind, Kind::If(47))
        && matches!(c[44].kind, Kind::Local(Local::Get(5))) && matches!(c[45].kind, Kind::Return)
        && matches!(c[46].kind, Kind::End(None)) && matches!(c[47].kind, Kind::End(None))
        && matches!(c[48].kind, Kind::Local(Local::Push(0))) && matches!(c[49].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> message_code(c@, bytes@, *_w)))]
fn check_message_code(c: &[Instruction], bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 8
        && matches!(c[0].kind, Kind::Local(Local::Get(0))) && check_column_text(c[1].kind, bytes, ON_LINE)
        && matches!(c[2].kind, Kind::Op(17)) && matches!(c[3].kind, Kind::Local(Local::Get(0)))
        && matches!(c[4].kind, Kind::Local(Local::Get(1))) && matches!(c[5].kind, Kind::Op(21))
        && matches!(c[6].kind, Kind::Local(Local::Get(0))) && matches!(c[7].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> table_code(c@, bytes@, *_w)))]
fn check_table_code(c: &[Instruction], bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 2
        && check_column_text(c[0].kind, bytes, NAME_INDEX) && matches!(c[1].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> layout_loop(c@, bytes@, *w)))]
fn check_layout_loop(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 36
        && matches!(c[0].kind, Kind::Local(Local::Push(2))) && matches!(c[1].kind, Kind::Local(Local::Set(3)))
        && matches!(c[2].kind, Kind::Loop) && matches!(c[3].kind, Kind::Local(Local::Get(0)))
        && matches!(c[4].kind, Kind::Local(Local::Get(3))) && matches!(c[5].kind, Kind::Local(Local::Get(1)))
        && matches!(c[6].kind, Kind::Local(Local::Get(3))) && matches!(c[7].kind, Kind::Op(14))
        && calls_to(c[8].kind, w.fits) && calls_to(c[9].kind, w.neg)
        && matches!(c[10].kind, Kind::If(23)) && check_column_text(c[11].kind, bytes, BAD_VIEW)
        && matches!(c[12].kind, Kind::Local(Local::Set(6))) && matches!(c[13].kind, Kind::Local(Local::Get(6)))
        && matches!(c[14].kind, Kind::Local(Local::Get(3))) && matches!(c[15].kind, Kind::Local(Local::Push(1)))
        && matches!(c[16].kind, Kind::Op(0)) && matches!(c[17].kind, Kind::Op(21))
        && matches!(c[18].kind, Kind::Local(Local::Get(6))) && matches!(c[19].kind, Kind::Local(Local::Get(2)))
        && calls_to(c[20].kind, w.message) && matches!(c[21].kind, Kind::Op(23))
        && matches!(c[22].kind, Kind::End(None)) && matches!(c[23].kind, Kind::Local(Local::Get(3)))
        && matches!(c[24].kind, Kind::Local(Local::Push(1))) && matches!(c[25].kind, Kind::Op(10))
        && matches!(c[26].kind, Kind::If(29)) && matches!(c[27].kind, Kind::Break(36))
        && matches!(c[28].kind, Kind::End(None)) && matches!(c[29].kind, Kind::Local(Local::Get(3)))
        && matches!(c[30].kind, Kind::Local(Local::Push(1))) && matches!(c[31].kind, Kind::Op(0))
        && matches!(c[32].kind, Kind::Local(Local::Push(3))) && matches!(c[33].kind, Kind::Op(4))
        && matches!(c[34].kind, Kind::Local(Local::Set(3))) && matches!(c[35].kind, Kind::End(Some(2)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> layout_pair(c@, bytes@, *w)))]
fn check_layout_pair(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 76
        && matches!(c[36].kind, Kind::Local(Local::Get(1))) && matches!(c[37].kind, Kind::Local(Local::Push(0)))
        && matches!(c[38].kind, Kind::Op(14)) && matches!(c[39].kind, Kind::Local(Local::Set(4)))
        && matches!(c[40].kind, Kind::Local(Local::Get(1))) && matches!(c[41].kind, Kind::Local(Local::Push(1)))
        && matches!(c[42].kind, Kind::Op(14)) && matches!(c[43].kind, Kind::Local(Local::Set(5)))
        && matches!(c[44].kind, Kind::Local(Local::Get(0))) && matches!(c[45].kind, Kind::Local(Local::Push(21)))
        && matches!(c[46].kind, Kind::Op(10)) && matches!(c[47].kind, Kind::Local(Local::Get(0)))
        && matches!(c[48].kind, Kind::Local(Local::Push(25))) && matches!(c[49].kind, Kind::Local(Local::Push(27)))
        && calls_to(c[50].kind, w.between) && matches!(c[51].kind, Kind::Op(8))
        && matches!(c[52].kind, Kind::If(76)) && matches!(c[53].kind, Kind::Local(Local::Get(4)))
        && matches!(c[54].kind, Kind::Local(Local::Push(8))) && matches!(c[55].kind, Kind::Op(10))
        && matches!(c[56].kind, Kind::If(60)) && matches!(c[57].kind, Kind::Local(Local::Get(5)))
        && matches!(c[58].kind, Kind::Local(Local::Set(4))) && matches!(c[59].kind, Kind::End(None))
        && matches!(c[60].kind, Kind::Local(Local::Get(5))) && matches!(c[61].kind, Kind::Local(Local::Push(8)))
        && matches!(c[62].kind, Kind::Op(10)) && calls_to(c[63].kind, w.neg)
        && matches!(c[64].kind, Kind::Local(Local::Get(4))) && matches!(c[65].kind, Kind::Local(Local::Get(5)))
        && matches!(c[66].kind, Kind::Op(10)) && calls_to(c[67].kind, w.neg)
        && matches!(c[68].kind, Kind::Op(7)) && matches!(c[69].kind, Kind::If(75))
        && check_column_text(c[70].kind, bytes, BAD_PAIR) && matches!(c[71].kind, Kind::Local(Local::Get(2)))
        && calls_to(c[72].kind, w.message) && matches!(c[73].kind, Kind::Op(23))
        && matches!(c[74].kind, Kind::End(None)) && matches!(c[75].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> layout_first(c@, _bytes@, *_w)))]
fn check_layout_first(c: &[Instruction], _bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 109
        && matches!(c[76].kind, Kind::Local(Local::Get(0))) && matches!(c[77].kind, Kind::Local(Local::Push(4)))
        && matches!(c[78].kind, Kind::Op(11)) && matches!(c[79].kind, Kind::If(83))
        && matches!(c[80].kind, Kind::Local(Local::Push(1))) && matches!(c[81].kind, Kind::Return)
        && matches!(c[82].kind, Kind::End(None)) && matches!(c[83].kind, Kind::Local(Local::Get(0)))
        && matches!(c[84].kind, Kind::Local(Local::Push(5))) && matches!(c[85].kind, Kind::Op(10))
        && matches!(c[86].kind, Kind::Local(Local::Get(0))) && matches!(c[87].kind, Kind::Local(Local::Push(20)))
        && matches!(c[88].kind, Kind::Op(10)) && matches!(c[89].kind, Kind::Op(8))
        && matches!(c[90].kind, Kind::If(94)) && matches!(c[91].kind, Kind::Local(Local::Push(7)))
        && matches!(c[92].kind, Kind::Return) && matches!(c[93].kind, Kind::End(None))
        && matches!(c[94].kind, Kind::Local(Local::Get(0))) && matches!(c[95].kind, Kind::Local(Local::Push(7)))
        && matches!(c[96].kind, Kind::Op(10)) && matches!(c[97].kind, Kind::If(101))
        && matches!(c[98].kind, Kind::Local(Local::Push(4))) && matches!(c[99].kind, Kind::Return)
        && matches!(c[100].kind, Kind::End(None)) && matches!(c[101].kind, Kind::Local(Local::Get(0)))
        && matches!(c[102].kind, Kind::Local(Local::Push(8))) && matches!(c[103].kind, Kind::Op(10))
        && matches!(c[104].kind, Kind::If(108)) && matches!(c[105].kind, Kind::Local(Local::Push(5)))
        && matches!(c[106].kind, Kind::Return) && matches!(c[107].kind, Kind::End(None))
        && matches!(c[108].kind, Kind::Local(Local::Get(0)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> layout_mid(c@, _bytes@, *w)))]
fn check_layout_mid(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 142
        && matches!(c[109].kind, Kind::Local(Local::Push(9)))
        && matches!(c[110].kind, Kind::Local(Local::Push(10)))
        && calls_to(c[111].kind, w.between)
        && matches!(c[112].kind, Kind::Local(Local::Get(0))) && matches!(c[113].kind, Kind::Local(Local::Push(33)))
        && matches!(c[114].kind, Kind::Op(10)) && matches!(c[115].kind, Kind::Op(8))
        && matches!(c[116].kind, Kind::If(120)) && matches!(c[117].kind, Kind::Local(Local::Push(6)))
        && matches!(c[118].kind, Kind::Return) && matches!(c[119].kind, Kind::End(None))
        && matches!(c[120].kind, Kind::Local(Local::Get(0))) && matches!(c[121].kind, Kind::Local(Local::Push(15)))
        && matches!(c[122].kind, Kind::Op(10)) && matches!(c[123].kind, Kind::Local(Local::Get(0)))
        && matches!(c[124].kind, Kind::Local(Local::Push(19))) && matches!(c[125].kind, Kind::Op(10))
        && matches!(c[126].kind, Kind::Op(8)) && matches!(c[127].kind, Kind::If(131))
        && matches!(c[128].kind, Kind::Local(Local::Push(2))) && matches!(c[129].kind, Kind::Return)
        && matches!(c[130].kind, Kind::End(None)) && matches!(c[131].kind, Kind::Local(Local::Get(0)))
        && matches!(c[132].kind, Kind::Local(Local::Push(16))) && matches!(c[133].kind, Kind::Op(10))
        && matches!(c[134].kind, Kind::Local(Local::Get(0))) && matches!(c[135].kind, Kind::Local(Local::Push(18)))
        && matches!(c[136].kind, Kind::Op(10)) && matches!(c[137].kind, Kind::Op(8))
        && matches!(c[138].kind, Kind::If(142)) && matches!(c[139].kind, Kind::Local(Local::Push(3)))
        && matches!(c[140].kind, Kind::Return) && matches!(c[141].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> layout_last(c@, _bytes@, *w)))]
fn check_layout_last(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 169
        && matches!(c[142].kind, Kind::Local(Local::Get(0))) && matches!(c[143].kind, Kind::Local(Local::Push(21)))
        && matches!(c[144].kind, Kind::Op(10)) && matches!(c[145].kind, Kind::Local(Local::Get(0)))
        && matches!(c[146].kind, Kind::Local(Local::Push(25)))
        && matches!(c[147].kind, Kind::Local(Local::Push(29)))
        && calls_to(c[148].kind, w.between) && matches!(c[149].kind, Kind::Op(8))
        && matches!(c[150].kind, Kind::If(167)) && matches!(c[151].kind, Kind::Local(Local::Get(4)))
        && matches!(c[152].kind, Kind::Local(Local::Push(1))) && matches!(c[153].kind, Kind::Local(Local::Push(2)))
        && calls_to(c[154].kind, w.between) && matches!(c[155].kind, Kind::If(159))
        && matches!(c[156].kind, Kind::Local(Local::Get(4))) && matches!(c[157].kind, Kind::Return)
        && matches!(c[158].kind, Kind::End(None)) && matches!(c[159].kind, Kind::Local(Local::Get(0)))
        && matches!(c[160].kind, Kind::Local(Local::Push(21))) && matches!(c[161].kind, Kind::Op(10))
        && matches!(c[162].kind, Kind::If(166)) && matches!(c[163].kind, Kind::Local(Local::Push(2)))
        && matches!(c[164].kind, Kind::Return) && matches!(c[165].kind, Kind::End(None))
        && matches!(c[166].kind, Kind::End(None)) && matches!(c[167].kind, Kind::Local(Local::Push(0)))
        && matches!(c[168].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> row_limit(c@, bytes@, *w)))]
fn check_row_limit(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 12
        && matches!(c[0].kind, Kind::Local(Local::Get(1))) && matches!(c[1].kind, Kind::Op(13))
        && matches!(c[2].kind, Kind::Local(Local::Set(5))) && matches!(c[3].kind, Kind::Local(Local::Get(5)))
        && matches!(c[4].kind, Kind::Local(Local::Push(45056))) && matches!(c[5].kind, Kind::Op(10))
        && matches!(c[6].kind, Kind::If(12)) && check_column_text(c[7].kind, bytes, ROW_LIMIT)
        && matches!(c[8].kind, Kind::Local(Local::Get(4))) && calls_to(c[9].kind, w.message)
        && matches!(c[10].kind, Kind::Op(23)) && matches!(c[11].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> row_name(c@, bytes@, *w)))]
fn check_row_name(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 27
        && matches!(c[12].kind, Kind::Local(Local::Get(2))) && matches!(c[13].kind, Kind::Local(Local::Get(3)))
        && matches!(c[14].kind, Kind::Local(Local::Get(0))) && matches!(c[15].kind, Kind::Local(Local::Push(0)))
        && matches!(c[16].kind, Kind::Op(14)) && calls_to(c[17].kind, w.lookup)
        && matches!(c[18].kind, Kind::Local(Local::Set(6))) && matches!(c[19].kind, Kind::Local(Local::Get(6)))
        && calls_to(c[20].kind, w.neg) && matches!(c[21].kind, Kind::If(27))
        && check_column_text(c[22].kind, bytes, UNKNOWN) && matches!(c[23].kind, Kind::Local(Local::Get(4)))
        && calls_to(c[24].kind, w.message) && matches!(c[25].kind, Kind::Op(23))
        && matches!(c[26].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> row_open(c@, _bytes@, *w)))]
fn check_row_open(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 38
        && matches!(c[27].kind, Kind::Local(Local::Get(6))) && calls_to(c[28].kind, w.width)
        && matches!(c[29].kind, Kind::Local(Local::Set(7))) && matches!(c[30].kind, Kind::Local(Local::Get(1)))
        && matches!(c[31].kind, Kind::Local(Local::Get(6))) && matches!(c[32].kind, Kind::Op(16))
        && matches!(c[33].kind, Kind::Local(Local::Get(1))) && matches!(c[34].kind, Kind::Local(Local::Push(0)))
        && matches!(c[35].kind, Kind::Op(16)) && matches!(c[36].kind, Kind::Op(12))
        && matches!(c[37].kind, Kind::Local(Local::Set(20)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> slot_open(c@, bytes@, *w)))]
fn check_slot_open(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 60
        && matches!(c[38].kind, Kind::Loop) && matches!(c[39].kind, Kind::Local(Local::Get(9)))
        && matches!(c[40].kind, Kind::Local(Local::Push(1))) && matches!(c[41].kind, Kind::Op(0))
        && matches!(c[42].kind, Kind::Local(Local::Set(10))) && check_column_text(c[43].kind, bytes, BAD_OPERAND)
        && matches!(c[44].kind, Kind::Local(Local::Set(12))) && matches!(c[45].kind, Kind::Local(Local::Get(12)))
        && matches!(c[46].kind, Kind::Local(Local::Get(10))) && matches!(c[47].kind, Kind::Op(21))
        && matches!(c[48].kind, Kind::Local(Local::Get(12))) && matches!(c[49].kind, Kind::Local(Local::Get(4)))
        && calls_to(c[50].kind, w.message) && matches!(c[51].kind, Kind::Op(22))
        && matches!(c[52].kind, Kind::Local(Local::Get(10))) && matches!(c[53].kind, Kind::Local(Local::Get(0)))
        && matches!(c[54].kind, Kind::Op(13)) && matches!(c[55].kind, Kind::Op(10))
        && matches!(c[56].kind, Kind::If(60)) && matches!(c[57].kind, Kind::Local(Local::Get(12)))
        && matches!(c[58].kind, Kind::Op(23)) && matches!(c[59].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> slot_prefix(c@, _bytes@, *w)))]
fn check_slot_prefix(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 98
        && matches!(c[60].kind, Kind::Local(Local::Get(0))) && matches!(c[61].kind, Kind::Local(Local::Get(10)))
        && matches!(c[62].kind, Kind::Op(14)) && matches!(c[63].kind, Kind::Local(Local::Set(11)))
        && matches!(c[64].kind, Kind::Local(Local::Get(11))) && matches!(c[65].kind, Kind::Local(Local::Push(0)))
        && matches!(c[66].kind, Kind::Op(14)) && matches!(c[67].kind, Kind::Local(Local::Push(36)))
        && matches!(c[68].kind, Kind::Op(10)) && matches!(c[69].kind, Kind::Local(Local::Set(13)))
        && matches!(c[70].kind, Kind::Local(Local::Get(13))) && matches!(c[71].kind, Kind::Local(Local::Set(14)))
        && matches!(c[72].kind, Kind::Local(Local::Push(10))) && matches!(c[73].kind, Kind::Local(Local::Set(15)))
        && matches!(c[74].kind, Kind::Local(Local::Get(11))) && matches!(c[75].kind, Kind::Op(13))
        && matches!(c[76].kind, Kind::Local(Local::Push(2))) && matches!(c[77].kind, Kind::Op(11))
        && calls_to(c[78].kind, w.neg) && matches!(c[79].kind, Kind::If(98))
        && matches!(c[80].kind, Kind::Local(Local::Get(11))) && matches!(c[81].kind, Kind::Local(Local::Push(0)))
        && matches!(c[82].kind, Kind::Op(14)) && matches!(c[83].kind, Kind::Local(Local::Push(48)))
        && matches!(c[84].kind, Kind::Op(10)) && matches!(c[85].kind, Kind::Local(Local::Get(11)))
        && matches!(c[86].kind, Kind::Local(Local::Push(1))) && matches!(c[87].kind, Kind::Op(14))
        && matches!(c[88].kind, Kind::Local(Local::Push(120))) && matches!(c[89].kind, Kind::Op(10))
        && matches!(c[90].kind, Kind::Op(7)) && matches!(c[91].kind, Kind::If(97))
        && matches!(c[92].kind, Kind::Local(Local::Push(2))) && matches!(c[93].kind, Kind::Local(Local::Set(14)))
        && matches!(c[94].kind, Kind::Local(Local::Push(16))) && matches!(c[95].kind, Kind::Local(Local::Set(15)))
        && matches!(c[96].kind, Kind::End(None)) && matches!(c[97].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> slot_number(c@, _bytes@, *w)))]
fn check_slot_number(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 108
        && matches!(c[98].kind, Kind::Local(Local::Get(11))) && matches!(c[99].kind, Kind::Local(Local::Get(14)))
        && matches!(c[100].kind, Kind::Local(Local::Get(15))) && matches!(c[101].kind, Kind::Local(Local::Get(12)))
        && calls_to(c[102].kind, w.number)
        && matches!(c[103].kind, Kind::Local(Local::Set(16))) && matches!(c[104].kind, Kind::Local(Local::Get(16)))
        && matches!(c[105].kind, Kind::Local(Local::Set(18))) && matches!(c[106].kind, Kind::Local(Local::Push(8)))
        && matches!(c[107].kind, Kind::Local(Local::Set(19)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> slot_edge(c@, _bytes@, *w)))]
fn check_slot_edge(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 143
        && matches!(c[108].kind, Kind::Local(Local::Get(13))) && matches!(c[109].kind, Kind::If(143))
        && matches!(c[110].kind, Kind::Local(Local::Get(16))) && matches!(c[111].kind, Kind::Local(Local::Get(5)))
        && matches!(c[112].kind, Kind::Local(Local::Push(11))) && matches!(c[113].kind, Kind::Op(3))
        && matches!(c[114].kind, Kind::Op(11)) && calls_to(c[115].kind, w.neg)
        && matches!(c[116].kind, Kind::If(120)) && matches!(c[117].kind, Kind::Local(Local::Get(12)))
        && matches!(c[118].kind, Kind::Op(23)) && matches!(c[119].kind, Kind::End(None))
        && matches!(c[120].kind, Kind::Local(Local::Get(16)))
        && matches!(c[121].kind, Kind::Local(Local::Push(11))) && matches!(c[122].kind, Kind::Op(2))
        && matches!(c[123].kind, Kind::Local(Local::Set(17))) && matches!(c[124].kind, Kind::Local(Local::Get(1)))
        && matches!(c[125].kind, Kind::Local(Local::Get(17))) && matches!(c[126].kind, Kind::Local(Local::Push(8)))
        && matches!(c[127].kind, Kind::Op(0)) && matches!(c[128].kind, Kind::Op(14))
        && matches!(c[129].kind, Kind::Local(Local::Set(18))) && matches!(c[130].kind, Kind::Local(Local::Get(1)))
        && matches!(c[131].kind, Kind::Local(Local::Get(17))) && matches!(c[132].kind, Kind::Local(Local::Push(9)))
        && matches!(c[133].kind, Kind::Op(0)) && matches!(c[134].kind, Kind::Op(14))
        && matches!(c[135].kind, Kind::Local(Local::Set(19))) && matches!(c[136].kind, Kind::Local(Local::Get(8)))
        && matches!(c[137].kind, Kind::Local(Local::Push(1))) && matches!(c[138].kind, Kind::Local(Local::Get(9)))
        && matches!(c[139].kind, Kind::Op(5)) && matches!(c[140].kind, Kind::Op(8))
        && matches!(c[141].kind, Kind::Local(Local::Set(8))) && matches!(c[142].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> slot_guard(c@, _bytes@, *w)))]
fn check_slot_guard(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 160
        && matches!(c[143].kind, Kind::Local(Local::Get(6))) && matches!(c[144].kind, Kind::Local(Local::Get(7)))
        && matches!(c[145].kind, Kind::Local(Local::Get(9))) && matches!(c[146].kind, Kind::Local(Local::Get(18)))
        && matches!(c[147].kind, Kind::Local(Local::Get(13)))
        && calls_to(c[148].kind, w.accepts)
        && calls_to(c[149].kind, w.neg) && matches!(c[150].kind, Kind::If(154))
        && matches!(c[151].kind, Kind::Local(Local::Get(12))) && matches!(c[152].kind, Kind::Op(23))
        && matches!(c[153].kind, Kind::End(None)) && matches!(c[154].kind, Kind::Local(Local::Get(1)))
        && matches!(c[155].kind, Kind::Local(Local::Get(16))) && matches!(c[156].kind, Kind::Op(16))
        && matches!(c[157].kind, Kind::Local(Local::Get(20))) && matches!(c[158].kind, Kind::Local(Local::Get(19)))
        && matches!(c[159].kind, Kind::Op(16))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> slot_close(c@, _bytes@, *_w)))]
fn check_slot_close(c: &[Instruction], _bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 190
        && matches!(c[160].kind, Kind::Local(Local::Get(9))) && matches!(c[161].kind, Kind::Local(Local::Push(0)))
        && matches!(c[162].kind, Kind::Op(10)) && matches!(c[163].kind, Kind::If(167))
        && matches!(c[164].kind, Kind::Local(Local::Get(18))) && matches!(c[165].kind, Kind::Local(Local::Set(21)))
        && matches!(c[166].kind, Kind::End(None)) && matches!(c[167].kind, Kind::Local(Local::Get(9)))
        && matches!(c[168].kind, Kind::Local(Local::Push(1))) && matches!(c[169].kind, Kind::Op(10))
        && matches!(c[170].kind, Kind::If(174)) && matches!(c[171].kind, Kind::Local(Local::Get(18)))
        && matches!(c[172].kind, Kind::Local(Local::Set(22))) && matches!(c[173].kind, Kind::End(None))
        && matches!(c[174].kind, Kind::Local(Local::Get(9))) && matches!(c[175].kind, Kind::Local(Local::Push(2)))
        && matches!(c[176].kind, Kind::Op(10)) && matches!(c[177].kind, Kind::If(181))
        && matches!(c[178].kind, Kind::Local(Local::Get(18))) && matches!(c[179].kind, Kind::Local(Local::Set(23)))
        && matches!(c[180].kind, Kind::End(None)) && matches!(c[181].kind, Kind::Local(Local::Get(10)))
        && matches!(c[182].kind, Kind::Local(Local::Set(9))) && matches!(c[183].kind, Kind::Local(Local::Get(9)))
        && matches!(c[184].kind, Kind::Local(Local::Push(3))) && matches!(c[185].kind, Kind::Op(10))
        && matches!(c[186].kind, Kind::If(189)) && matches!(c[187].kind, Kind::Break(190))
        && matches!(c[188].kind, Kind::End(None)) && matches!(c[189].kind, Kind::End(Some(38)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> row_extra(c@, bytes@, *w)))]
fn check_row_extra(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 206
        && matches!(c[190].kind, Kind::Local(Local::Get(0))) && matches!(c[191].kind, Kind::Op(13))
        && matches!(c[192].kind, Kind::Local(Local::Push(4))) && matches!(c[193].kind, Kind::Op(10))
        && calls_to(c[194].kind, w.neg) && matches!(c[195].kind, Kind::If(201))
        && check_column_text(c[196].kind, bytes, EXTRA) && matches!(c[197].kind, Kind::Local(Local::Get(4)))
        && calls_to(c[198].kind, w.message) && matches!(c[199].kind, Kind::Op(23))
        && matches!(c[200].kind, Kind::End(None)) && matches!(c[201].kind, Kind::Local(Local::Get(6)))
        && matches!(c[202].kind, Kind::Local(Local::Get(20))) && matches!(c[203].kind, Kind::Local(Local::Get(4)))
        && calls_to(c[204].kind, w.layout)
        && matches!(c[205].kind, Kind::Local(Local::Set(19)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> row_valid(c@, bytes@, *w)))]
fn check_row_valid(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 228
        && matches!(c[206].kind, Kind::Local(Local::Get(6))) && matches!(c[207].kind, Kind::Local(Local::Get(21)))
        && matches!(c[208].kind, Kind::Local(Local::Get(22))) && matches!(c[209].kind, Kind::Local(Local::Get(23)))
        && matches!(c[210].kind, Kind::Op(26)) && calls_to(c[211].kind, w.neg)
        && matches!(c[212].kind, Kind::If(228)) && check_column_text(c[213].kind, bytes, INVALID)
        && matches!(c[214].kind, Kind::Local(Local::Set(12))) && matches!(c[215].kind, Kind::Local(Local::Get(12)))
        && matches!(c[216].kind, Kind::Local(Local::Get(0))) && matches!(c[217].kind, Kind::Local(Local::Push(0)))
        && matches!(c[218].kind, Kind::Op(14)) && matches!(c[219].kind, Kind::Op(17))
        && matches!(c[220].kind, Kind::Local(Local::Get(12))) && check_column_text(c[221].kind, bytes, OPERANDS)
        && matches!(c[222].kind, Kind::Op(17)) && matches!(c[223].kind, Kind::Local(Local::Get(12)))
        && matches!(c[224].kind, Kind::Local(Local::Get(4)))
        && calls_to(c[225].kind, w.message) && matches!(c[226].kind, Kind::Op(23))
        && matches!(c[227].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> row_store(c@, _bytes@, *_w)))]
fn check_row_store(c: &[Instruction], _bytes: &[u8], _w: &Parser) -> bool {
    c.len() >= 258
        && matches!(c[228].kind, Kind::Local(Local::Get(1))) && matches!(c[229].kind, Kind::Local(Local::Get(5)))
        && matches!(c[230].kind, Kind::Local(Local::Push(1))) && matches!(c[231].kind, Kind::Op(0))
        && matches!(c[232].kind, Kind::Local(Local::Get(8))) && matches!(c[233].kind, Kind::Op(15))
        && matches!(c[234].kind, Kind::Local(Local::Get(1))) && matches!(c[235].kind, Kind::Local(Local::Get(21)))
        && matches!(c[236].kind, Kind::Op(16)) && matches!(c[237].kind, Kind::Local(Local::Get(1)))
        && matches!(c[238].kind, Kind::Local(Local::Get(22))) && matches!(c[239].kind, Kind::Op(16))
        && matches!(c[240].kind, Kind::Local(Local::Get(1))) && matches!(c[241].kind, Kind::Local(Local::Get(23)))
        && matches!(c[242].kind, Kind::Op(16)) && matches!(c[243].kind, Kind::Local(Local::Get(1)))
        && matches!(c[244].kind, Kind::Local(Local::Get(6))) && matches!(c[245].kind, Kind::Local(Local::Get(21)))
        && matches!(c[246].kind, Kind::Local(Local::Get(22))) && matches!(c[247].kind, Kind::Local(Local::Get(23)))
        && matches!(c[248].kind, Kind::Op(25)) && matches!(c[249].kind, Kind::Op(16))
        && matches!(c[250].kind, Kind::Local(Local::Get(1))) && matches!(c[251].kind, Kind::Local(Local::Get(19)))
        && matches!(c[252].kind, Kind::Op(16)) && matches!(c[253].kind, Kind::Local(Local::Get(1)))
        && matches!(c[254].kind, Kind::Local(Local::Get(4))) && matches!(c[255].kind, Kind::Op(16))
        && matches!(c[256].kind, Kind::Local(Local::Push(0))) && matches!(c[257].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> parse_head(c@, _bytes@, *w)))]
fn check_parse_head(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 13
        && matches!(c[0].kind, Kind::Op(12)) && matches!(c[1].kind, Kind::Local(Local::Set(2)))
        && calls_to(c[2].kind, w.table) && matches!(c[3].kind, Kind::Local(Local::Set(7)))
        && matches!(c[4].kind, Kind::Loop) && matches!(c[5].kind, Kind::Local(Local::Get(3)))
        && matches!(c[6].kind, Kind::Local(Local::Get(0))) && matches!(c[7].kind, Kind::Op(13))
        && matches!(c[8].kind, Kind::Op(11)) && calls_to(c[9].kind, w.neg)
        && matches!(c[10].kind, Kind::If(13)) && matches!(c[11].kind, Kind::Break(43))
        && matches!(c[12].kind, Kind::End(None))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> parse_line(c@, _bytes@, *w)))]
fn check_parse_line(c: &[Instruction], _bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 43
        && matches!(c[13].kind, Kind::Local(Local::Get(4))) && matches!(c[14].kind, Kind::Local(Local::Push(1)))
        && matches!(c[15].kind, Kind::Op(0)) && matches!(c[16].kind, Kind::Local(Local::Set(4)))
        && matches!(c[17].kind, Kind::Local(Local::Get(0))) && matches!(c[18].kind, Kind::Local(Local::Get(3)))
        && calls_to(c[19].kind, w.line) && matches!(c[20].kind, Kind::Local(Local::Set(5)))
        && matches!(c[21].kind, Kind::Local(Local::Get(0))) && matches!(c[22].kind, Kind::Local(Local::Get(3)))
        && matches!(c[23].kind, Kind::Local(Local::Get(5))) && matches!(c[24].kind, Kind::Local(Local::Push(1)))
        && calls_to(c[25].kind, w.fields) && matches!(c[26].kind, Kind::Local(Local::Set(6)))
        && matches!(c[27].kind, Kind::Local(Local::Get(6))) && matches!(c[28].kind, Kind::Op(13))
        && matches!(c[29].kind, Kind::If(38)) && matches!(c[30].kind, Kind::Local(Local::Get(6)))
        && matches!(c[31].kind, Kind::Local(Local::Get(2))) && matches!(c[32].kind, Kind::Local(Local::Get(1)))
        && matches!(c[33].kind, Kind::Local(Local::Get(7))) && matches!(c[34].kind, Kind::Local(Local::Get(4)))
        && calls_to(c[35].kind, w.row) && matches!(c[36].kind, Kind::Op(22))
        && matches!(c[37].kind, Kind::End(None)) && matches!(c[38].kind, Kind::Local(Local::Get(5)))
        && matches!(c[39].kind, Kind::Local(Local::Push(1))) && matches!(c[40].kind, Kind::Op(0))
        && matches!(c[41].kind, Kind::Local(Local::Set(3))) && matches!(c[42].kind, Kind::End(Some(4)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> parse_tail(c@, bytes@, *w)))]
fn check_parse_tail(c: &[Instruction], bytes: &[u8], w: &Parser) -> bool {
    c.len() >= 52
        && matches!(c[43].kind, Kind::Local(Local::Get(2))) && matches!(c[44].kind, Kind::Op(13))
        && calls_to(c[45].kind, w.neg) && matches!(c[46].kind, Kind::If(50))
        && check_column_text(c[47].kind, bytes, NO_ROWS) && matches!(c[48].kind, Kind::Op(23))
        && matches!(c[49].kind, Kind::End(None)) && matches!(c[50].kind, Kind::Local(Local::Get(2)))
        && matches!(c[51].kind, Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
/// Ticks of the code from pc on, when each instruction runs at most once.
pub(super) open spec fn price(fs: Seq<Function>, id: usize, pc: int) -> int
    decreases id, fs[id as int].code@.len() - pc,
{
    let c = fs[id as int].code@;
    if pc < 0 || pc >= c.len() { 0 } else {
        price(fs, id, pc + 1) + match c[pc].kind {
            Kind::Op(_) => 4,
            Kind::Local(_) | Kind::If(_) | Kind::Loop | Kind::Text { .. } => 1,
            Kind::Call(k) => if k < id { fs[k as int].args + price(fs, k, 0) } else { 0 },
            _ => 0,
        }
    }
}

pub(super) open spec fn view_of(v: u64) -> Option<Layout> {
    match v {
        0 => Some(Layout::Word),
        1 => Some(Layout::Matrix),
        2 => Some(Layout::Board),
        3 => Some(Layout::Cell),
        4 => Some(Layout::Prime),
        5 => Some(Layout::Bool),
        6 => Some(Layout::Signed),
        7 => Some(Layout::Slots),
        _ => None,
    }
}

/// The view rule for operand k alone.
pub(super) open spec fn view_fits(op: u64, k: u64, v: u64) -> bool {
    let (a, b, c) = crate::slot_views(op);
    crate::accepts_view(if k == 0 { a } else if k == 1 { b } else { c }, view_of(v))
}

pub(super) open spec fn slot_fact(fs: Seq<Function>, id: usize, op: u64, k: u64, edge: bool, x: u64) -> bool {
    slot_matches(fs, id, op, k, edge, x)
}

pub(super) open spec fn width_fact(fs: Seq<Function>, id: usize, op: u64) -> bool {
    frame_result(fs, id, 0, seq![op], seq![], machine_arity(op), PATH_LIMIT as nat)
}

pub(super) open spec fn fit_fact(fs: Seq<Function>, id: usize, op: u64, k: u64, v: u64) -> bool {
    frame_result(fs, id, 0, seq![op, k, v], seq![], view_fits(op, k, v) as u64, PATH_LIMIT as nat)
}

pub(super) open spec fn shape(fs: Seq<Function>, id: usize, args: usize, slots: usize) -> bool {
    id < fs.len() && fs[id as int].args == args && fs[id as int].slots == slots
}

/// Bounds for one call of the small functions, arguments included.
pub(super) spec const DIGIT_TICKS: int = 160;
pub(super) spec const WIDTH_TICKS: int = 200;
pub(super) spec const ACCEPTS_TICKS: int = 500;
pub(super) spec const FITS_TICKS: int = 600;

pub(super) open spec fn helper_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& w.neg < w.between < w.digit < w.number && w.digit < w.width < w.accepts < w.fits
    &&& w.fits < w.message < w.layout
    &&& shape(fs, w.neg, 1, 1) && neg_code(fs[w.neg as int].code@, bytes, w)
    &&& shape(fs, w.between, 3, 3) && between_code(fs[w.between as int].code@, bytes, w)
    &&& shape(fs, w.digit, 1, 1) && shape(fs, w.width, 1, 1)
    &&& shape(fs, w.accepts, 5, 5) && shape(fs, w.fits, 3, 3)
    &&& forall |b: u64| b < 256 ==> #[trigger] digit_result(fs, w.digit, b)
    &&& forall |op: u64| 1 <= op <= 33 ==> #[trigger] width_fact(fs, w.width, op)
    &&& forall |op: u64, k: u64, edge: bool, x: u64| 1 <= op <= 33 && k < 3 ==>
        #[trigger] slot_fact(fs, w.accepts, op, k, edge, x)
    &&& forall |op: u64, k: u64, v: u64| 1 <= op <= 33 && k < 3 && v <= 8 ==>
        #[trigger] fit_fact(fs, w.fits, op, k, v)
    &&& price(fs, w.digit, 0) + 1 <= DIGIT_TICKS && price(fs, w.width, 0) + 1 <= WIDTH_TICKS
    &&& price(fs, w.accepts, 0) + 5 <= ACCEPTS_TICKS && price(fs, w.fits, 0) + 3 <= FITS_TICKS
    &&& shape(fs, w.message, 2, 2) && message_code(fs[w.message as int].code@, bytes, w)
}

pub(super) open spec fn number_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    let c = fs[w.number as int].code@;
    &&& shape(fs, w.number, 4, 6)
    &&& number_head(c, bytes, w) && number_digit(c, bytes, w) && number_step(c, bytes, w)
}

pub(super) open spec fn lookup_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    let c = fs[w.lookup as int].code@;
    &&& shape(fs, w.lookup, 3, 6) && lookup_head(c, bytes, w) && lookup_tail(c, bytes, w)
}

pub(super) open spec fn layout_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    let c = fs[w.layout as int].code@;
    &&& shape(fs, w.layout, 3, 7) && layout_loop(c, bytes, w) && layout_pair(c, bytes, w)
    &&& layout_first(c, bytes, w) && layout_mid(c, bytes, w) && layout_last(c, bytes, w)
    &&& BAD_PAIR@ == BAD_VIEW@.push(50)
}

pub(super) open spec fn row_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    let c = fs[w.row as int].code@;
    &&& shape(fs, w.row, 5, 24) && w.number < w.row && w.lookup < w.row && w.layout < w.row
    &&& row_limit(c, bytes, w) && row_name(c, bytes, w) && row_open(c, bytes, w)
    &&& slot_open(c, bytes, w) && slot_prefix(c, bytes, w) && slot_number(c, bytes, w)
    &&& slot_edge(c, bytes, w) && slot_guard(c, bytes, w) && slot_close(c, bytes, w)
    &&& row_extra(c, bytes, w) && row_valid(c, bytes, w) && row_store(c, bytes, w)
}

pub(super) open spec fn parse_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    let c = fs[w.parse as int].code@;
    &&& shape(fs, w.parse, 2, 8) && w.row < w.parse && w.line < w.parse && w.fields < w.parse
    &&& w.table < w.parse && shape(fs, w.table, 0, 0) && table_code(fs[w.table as int].code@, bytes, w)
    &&& parse_head(c, bytes, w) && parse_line(c, bytes, w) && parse_tail(c, bytes, w)
    &&& shape(fs, w.line, 2, 2) && shape(fs, w.fields, 4, 7)
}

/// All facts about the parser that the return theorems read.
pub closed spec fn parser_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& helper_code(fs, bytes, w) && number_code(fs, bytes, w) && lookup_code(fs, bytes, w)
    &&& layout_code(fs, bytes, w) && row_code(fs, bytes, w) && parse_code(fs, bytes, w)
}

pub(super) proof fn parser_facts(fs: Seq<Function>, bytes: Seq<u8>, w: Parser)
    requires parser_code(fs, bytes, w),
    ensures helper_code(fs, bytes, w), number_code(fs, bytes, w), lookup_code(fs, bytes, w),
        layout_code(fs, bytes, w), row_code(fs, bytes, w), parse_code(fs, bytes, w),
{
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r is Some ==> r.unwrap() == price(fs@, id, 0),
    decreases id,
))]
fn weigh(fs: &[Function], id: usize) -> Option<u64> {
    if id >= fs.len() { return None; }
    let c = &fs[id].code;
    let mut i = c.len();
    let mut sum = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= c.len(), id < fs.len(), c == fs@[id as int].code, sum == price(fs@, id, i as int),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let more = match c[i].kind {
            Kind::Op(_) => 4,
            Kind::Local(_) | Kind::If(_) | Kind::Loop | Kind::Text { .. } => 1,
            Kind::Call(k) => {
                if k >= id { return None; }
                let Some(inner) = weigh(fs, k) else { return None; };
                match inner.checked_add(fs[k].args as u64) { Some(n) => n, None => return None }
            }
            _ => 0,
        };
        sum = match sum.checked_add(more) { Some(n) => n, None => return None };
    }
    Some(sum)
}

/// Every operation, operand and view, by running the decoded function.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> forall |op: u64, k: u64, v: u64| 1 <= op <= 33 && k < 3 && v <= 8 ==>
        #[trigger] fit_fact(fs@, id, op, k, v),
))]
fn check_fits(fs: &[Function], id: usize) -> bool {
    let mut n = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n <= 33 * 27,
            forall |i: int| 0 <= i < n ==> #[trigger] fit_index(fs@, id, i),
        decreases 33 * 27 - n,
    ))]
    while n < 33 * 27 {
        let op = n / 27 + 1;
        let k = n / 9 % 3;
        let v = n % 9;
        let input = [known(op), known(k), known(v)];
        let Some(r) = run(fs, id, 0, &input, Vec::new(), PATH_LIMIT) else { return false; };
        if r.symbolic || r.bits != fitting(op, k, v) as u64 { return false; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(frame_result(fs@, id, 0, values(input@, 64), values(seq![], 64), r.at(64),
                PATH_LIMIT as nat));
            assert(ext_equal(values(input@, 64), seq![op, k, v]));
            assert(ext_equal(values(seq![], 64), seq![]));
            assert(fit_index(fs@, id, n as int));
        }
        n += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |op: u64, k: u64, v: u64| 1 <= op <= 33 && k < 3 && v <= 8 implies
            #[trigger] fit_fact(fs@, id, op, k, v) by {
            let i = (op - 1) * 27 + k * 9 + v;
            assert(fit_index(fs@, id, i));
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn fit_index(fs: Seq<Function>, id: usize, i: int) -> bool {
    fit_fact(fs, id, (i / 27 + 1) as u64, (i / 9 % 3) as u64, (i % 9) as u64)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == view_fits(op, k, v)))]
fn fitting(op: u64, k: u64, v: u64) -> bool {
    if v > 7 { return true; }
    let word = v == 0;
    let family = v == 1 || v == 2;
    let scalar = v == 0 || v == 5 || v == 6;
    if op == 7 || op == 8 { return v == 4; }
    if k == 0 {
        if 1 <= op && op <= 3 { return v == 1; }
        if op == 5 || op == 6 || op == 20 { return v == 7; }
        if op == 17 || op == 18 { return v == 3; }
        if op == 4 { return family; }
        if op == 32 { return scalar; }
        if op == 28 || op == 29 { return true; }
    }
    if k < 2 {
        if op == 21 { return family; }
        if 22 <= op && op <= 24 { return scalar; }
        if 25 <= op && op <= 27 { return true; }
    }
    word
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> (forall |op: u64| 1 <= op <= 33 ==> #[trigger] width_fact(fs@, width, op))
        && forall |op: u64, k: u64, edge: bool, x: u64| 1 <= op <= 33 && k < 3 ==>
            #[trigger] slot_fact(fs@, accepts, op, k, edge, x),
))]
fn check_slots(fs: &[Function], width: usize, accepts: usize) -> bool {
    let mut n = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n <= 99,
            forall |i: int| 0 <= i < n ==> #[trigger] slot_index(fs@, width, accepts, i),
        decreases 99 - n,
    ))]
    while n < 99 {
        let op = n / 3 + 1;
        let k = n % 3;
        if !check_slot(fs, width, accepts, op, k, false) || !check_slot(fs, width, accepts, op, k, true) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |edge: bool, x: u64| #[trigger] slot_fact(fs@, accepts, op, k, edge, x) by {
                if edge { assert(slot_matches(fs@, accepts, op, k, true, x)); }
                else { assert(slot_matches(fs@, accepts, op, k, false, x)); }
            }
            assert(slot_index(fs@, width, accepts, n as int));
        }
        n += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |op: u64| 1 <= op <= 33 implies #[trigger] width_fact(fs@, width, op) by {
            assert(slot_index(fs@, width, accepts, (op - 1) * 3));
        }
        assert forall |op: u64, k: u64, edge: bool, x: u64| 1 <= op <= 33 && k < 3 implies
            #[trigger] slot_fact(fs@, accepts, op, k, edge, x) by {
            let i = (op - 1) * 3 + k;
            assert(0 <= i < 99 && i / 3 + 1 == op && i % 3 == k);
            assert(slot_index(fs@, width, accepts, i));
            slot_at(fs@, width, accepts, op, k, edge, x);
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn slot_at(fs: Seq<Function>, width: usize, accepts: usize, op: u64, k: u64, edge: bool, x: u64)
    requires 1 <= op <= 33, k < 3, slot_index(fs, width, accepts, (op - 1) * 3 + k),
    ensures slot_fact(fs, accepts, op, k, edge, x),
{
    let i = (op - 1) * 3 + k;
    assert((i / 3 + 1) as u64 == op && (i % 3) as u64 == k);
    assert(slot_fact(fs, accepts, (i / 3 + 1) as u64, (i % 3) as u64, edge, x));
}

spec fn slot_index(fs: Seq<Function>, width: usize, accepts: usize, i: int) -> bool {
    let op = (i / 3 + 1) as u64;
    &&& width_fact(fs, width, op)
    &&& forall |edge: bool, x: u64| #[trigger] slot_fact(fs, accepts, op, (i % 3) as u64, edge, x)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> shape(fs@, id, args, slots)))]
fn check_shape(fs: &[Function], id: usize, args: usize, slots: usize) -> bool {
    id < fs.len() && fs[id].args == args && fs[id].slots == slots
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> BAD_PAIR@ == BAD_VIEW@.push(50)))]
fn check_pair_text() -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 31, forall |j: int| 0 <= j < i ==> #[trigger] BAD_PAIR@[j] == BAD_VIEW@[j],
        decreases 31 - i,
    ))]
    while i < 31 {
        if BAD_PAIR[i] != BAD_VIEW[i] { return false; }
        i += 1;
    }
    if BAD_PAIR[31] != 50 { return false; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(BAD_PAIR@, BAD_VIEW@.push(50))); }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> helper_code(fs@, bytes@, *w)))]
fn check_helpers(fs: &[Function], bytes: &[u8], w: &Parser) -> bool {
    if !(w.neg < w.between && w.between < w.digit && w.digit < w.number && w.digit < w.width
        && w.width < w.accepts && w.accepts < w.fits && w.fits < w.message && w.message < w.layout) {
        return false;
    }
    if !check_shape(fs, w.neg, 1, 1) || !check_shape(fs, w.between, 3, 3) || !check_shape(fs, w.digit, 1, 1)
        || !check_shape(fs, w.width, 1, 1) || !check_shape(fs, w.accepts, 5, 5)
        || !check_shape(fs, w.fits, 3, 3) || !check_shape(fs, w.message, 2, 2) { return false; }
    if !check_neg_code(&fs[w.neg].code, bytes, w) || !check_between_code(&fs[w.between].code, bytes, w)
        || !check_message_code(&fs[w.message].code, bytes, w) { return false; }
    if !check_digits(fs, w.digit) || !check_slots(fs, w.width, w.accepts) || !check_fits(fs, w.fits) {
        return false;
    }
    let Some(a) = weigh(fs, w.digit) else { return false; };
    let Some(b) = weigh(fs, w.width) else { return false; };
    let Some(c) = weigh(fs, w.accepts) else { return false; };
    let Some(d) = weigh(fs, w.fits) else { return false; };
    a <= 159 && b <= 199 && c <= 495 && d <= 597
}

/// Check the decoded parser once. The return theorems need nothing else
/// from the compiled program.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> parser_code(fs@, bytes@, *w)))]
pub fn check_parser(fs: &[Function], bytes: &[u8], w: &Parser) -> bool {
    if !check_helpers(fs, bytes, w) { return false; }
    if !check_shape(fs, w.number, 4, 6) || !check_shape(fs, w.lookup, 3, 6) || !check_shape(fs, w.layout, 3, 7)
        || !check_shape(fs, w.row, 5, 24) || !check_shape(fs, w.parse, 2, 8) || !check_shape(fs, w.table, 0, 0)
        || !check_shape(fs, w.line, 2, 2) || !check_shape(fs, w.fields, 4, 7) { return false; }
    if !(w.number < w.row && w.lookup < w.row && w.layout < w.row && w.row < w.parse && w.line < w.parse
        && w.fields < w.parse && w.table < w.parse) { return false; }
    let c = &fs[w.number].code;
    if !check_number_head(c, bytes, w) || !check_number_digit(c, bytes, w) || !check_number_step(c, bytes, w) {
        return false;
    }
    let c = &fs[w.lookup].code;
    if !check_lookup_head(c, bytes, w) || !check_lookup_tail(c, bytes, w) { return false; }
    let c = &fs[w.layout].code;
    if !check_layout_loop(c, bytes, w) || !check_layout_pair(c, bytes, w) || !check_layout_first(c, bytes, w)
        || !check_layout_mid(c, bytes, w) || !check_layout_last(c, bytes, w) || !check_pair_text() {
        return false;
    }
    let c = &fs[w.row].code;
    if !check_row_limit(c, bytes, w) || !check_row_name(c, bytes, w) || !check_row_open(c, bytes, w)
        || !check_slot_open(c, bytes, w) || !check_slot_prefix(c, bytes, w) || !check_slot_number(c, bytes, w)
        || !check_slot_edge(c, bytes, w) || !check_slot_guard(c, bytes, w) || !check_slot_close(c, bytes, w)
        || !check_row_extra(c, bytes, w) || !check_row_valid(c, bytes, w) || !check_row_store(c, bytes, w) {
        return false;
    }
    let c = &fs[w.parse].code;
    check_table_code(&fs[w.table].code, bytes, w) && check_parse_head(c, bytes, w)
        && check_parse_line(c, bytes, w) && check_parse_tail(c, bytes, w)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (k == Kind::Call(id))))]
fn calls_to(k: Kind, id: usize) -> bool {
    match k { Kind::Call(i) => i == id, _ => false }
}
