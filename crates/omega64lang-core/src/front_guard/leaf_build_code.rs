//! Two functions that build lists of texts: table and sel_column_tables.
//! One check compares both with the instructions that the return theorems
//! in leaf_build.rs start from, and the text constants with the source.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::procedure::Instruction;
use super::leaf_code::{check_framed, check_listed, same_kind};
#[cfg(verus_keep_ghost)]
use super::leaf_code::{framed, sel_pair_code};
#[cfg(verus_keep_ghost)]
use super::plain::cells;

/// Function numbers in the decoded program.
pub struct Builds {
    pub bit: usize,
    pub digits: usize,
    pub pair: usize,
    pub columns: usize,
    pub table: usize,
}

/// The text constants of both functions, one after the other. A Text entry
/// of a table is a range in this string.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const PIECES: &[u8; 116] =
    b" ok bad bad bad ) bad ok bad bad ) bad bad ok bad ) bad bad bad ok ) ( meet ( add ) ok ( sub ( sum ok bad ) bad ok )";

// In the tables Call(0) stands for sel_bit, Call(1) for sel_digits and
// Call(2) for sel_pair.

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const COLUMNS: [Kind; 126] = {
    use Kind::{Local as L, Op, Text, Call, Loop, If, Else, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        Op(12), L(Set(14)), L(Get(14)), Text { start: 0, end: 17 }, Op(16), L(Get(14)),
        Text { start: 17, end: 34 }, Op(16), L(Get(14)), Text { start: 34, end: 51 }, Op(16), L(Get(14)),
        Text { start: 51, end: 68 }, Op(16), Op(12), L(Set(11)), Loop, L(Get(3)), L(Push(16)), Op(10), If(23),
        Break(124), End(None), L(Get(3)), L(Push(3)), Op(6), L(Set(4)), L(Get(3)), L(Push(2)), Call(0),
        L(Set(5)), L(Get(3)), L(Push(1)), Call(0), L(Set(6)), L(Get(3)), L(Push(1)), Op(7), L(Set(7)),
        L(Get(5)), L(Get(6)), Op(9), L(Set(8)), L(Get(8)), L(Get(7)), Op(9), L(Set(9)), L(Get(4)), If(64),
        L(Get(5)), L(Push(1)), Op(9), L(Get(6)), Op(7), L(Get(8)), L(Push(1)), Op(9), L(Get(7)), Op(7), Op(8),
        L(Set(10)), Text { start: 86, end: 92 }, L(Set(13)), Else(75), L(Get(5)), L(Get(6)), Op(7), L(Get(8)),
        L(Get(7)), Op(7), Op(8), L(Set(10)), Text { start: 75, end: 81 }, L(Set(13)), End(None), L(Get(11)),
        L(Push(0)), Op(18), L(Get(11)), L(Get(3)), L(Push(3)), Call(1), Op(22), Text { start: 92, end: 98 },
        L(Set(12)), L(Get(12)), L(Get(11)), Op(17), L(Get(12)), L(Get(9)), Text { start: 98, end: 107 },
        Text { start: 107, end: 116 }, Call(2), Op(22), L(Get(13)), L(Get(11)), Op(17), L(Get(13)), L(Get(14)),
        L(Get(9)), L(Push(2)), Op(2), L(Get(10)), Op(0), Op(14), Op(17), L(Get(0)), L(Get(12)), Op(16),
        L(Get(1)), L(Get(13)), Op(16), L(Get(2)), L(Get(9)), L(Push(1)), Op(5), L(Get(10)), Op(8), Op(16),
        L(Get(3)), L(Push(1)), Op(0), L(Set(3)), End(Some(16)), L(Push(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const TABLE: [Kind; 133] = {
    use Kind::{Local as L, Op, Text, Call, Loop, If, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        Op(12), L(Set(8)), L(Get(8)), Text { start: 0, end: 17 }, Op(16), L(Get(8)),
        Text { start: 17, end: 34 }, Op(16), L(Get(8)), Text { start: 34, end: 51 }, Op(16), L(Get(8)),
        Text { start: 51, end: 68 }, Op(16), Op(12), L(Set(0)), Loop, L(Get(0)), Op(13), L(Push(16)), Op(10),
        If(24), Break(109), End(None), L(Get(0)), Op(13), L(Push(3)), Op(6), L(Set(1)), L(Get(0)), Op(13),
        L(Push(2)), Call(0), L(Set(2)), L(Get(0)), Op(13), L(Push(1)), Call(0), L(Set(3)), L(Get(0)), Op(13),
        L(Push(1)), Op(7), L(Set(4)), L(Get(1)), L(Get(2)), Op(7), L(Get(3)), Op(0), L(Get(4)), Op(0),
        L(Set(5)), L(Get(8)), L(Get(5)), L(Push(1)), Op(7), L(Push(1)), Op(5), L(Get(5)), L(Push(1)), Op(6),
        Op(8), Op(14), L(Set(7)), Text { start: 68, end: 75 }, L(Set(6)), L(Get(6)), L(Get(1)), Op(21),
        L(Get(6)), L(Get(2)), Op(21), L(Get(6)), Text { start: 75, end: 81 }, Op(17), L(Get(6)), L(Get(3)),
        Op(21), L(Get(6)), L(Push(48)), Op(16), L(Get(6)), L(Get(4)), Op(21), L(Get(6)), L(Get(7)), Op(17),
        L(Get(6)), Text { start: 75, end: 81 }, Op(17), L(Get(6)), L(Get(3)), Op(21), L(Get(6)), L(Push(49)),
        Op(16), L(Get(6)), L(Get(4)), Op(21), L(Get(6)), L(Get(7)), Op(17), L(Get(6)),
        Text { start: 81, end: 83 }, Op(17), L(Get(0)), L(Get(6)), Op(16), End(Some(16)), L(Get(0)),
        Text { start: 83, end: 86 }, Op(16), Op(12), L(Set(6)), Loop, L(Get(6)), Op(13), L(Push(144)), Op(10),
        If(122), Break(128), End(None), L(Get(6)), L(Get(0)), L(Push(16)), Op(14), Op(17), End(Some(114)),
        L(Get(0)), L(Get(6)), Op(16), L(Get(0)), Finish,
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
/// The words of a text constant.
#[verifier::opaque]
pub(super) open spec fn piece(a: int, b: int) -> Seq<u64> { cells(PIECES@.subrange(a, b)) }

pub(super) proof fn piece_sizes()
    ensures forall |a: int, b: int| 0 <= a <= b <= 116 ==> (#[trigger] piece(a, b)).len() == b - a,
{
    reveal(piece);
}

/// k is a text constant with these words, and its range lies in the source.
pub(super) open spec fn shows(k: Kind, bytes: Seq<u8>, t: Seq<u64>) -> bool {
    match k {
        Kind::Text { start, end } => start <= end <= bytes.len()
            && cells(bytes.subrange(start as int, end as int)) == t,
        _ => false,
    }
}

pub(super) open spec fn callee(c: usize, w: Builds) -> usize {
    if c == 0 { w.bit } else if c == 1 { w.digits } else { w.pair }
}

/// k is the instruction that the table entry t describes.
pub(super) open spec fn builds(k: Kind, t: Kind, bytes: Seq<u8>, w: Builds) -> bool {
    match t {
        Kind::Text { start, end } => start <= end <= 116 && shows(k, bytes, piece(start as int, end as int)),
        Kind::Call(c) => k == Kind::Call(callee(c, w)),
        _ => k == t,
    }
}

pub(super) open spec fn built(c: Seq<Instruction>, t: Seq<Kind>, bytes: Seq<u8>, w: Builds) -> bool {
    c.len() == t.len() && forall |i: int| 0 <= i < t.len() ==> builds((#[trigger] c[i]).kind, t[i], bytes, w)
}

pub(super) open spec fn columns_code(fs: Seq<Function>, bytes: Seq<u8>, w: Builds) -> bool {
    &&& framed(fs, w.columns, 3, 15) && built(fs[w.columns as int].code@, COLUMNS@, bytes, w)
    &&& w.bit < w.columns && sel_bit_code(fs, w.bit) && w.digits < w.columns && sel_digits_code(fs, w.digits, w.bit)
    &&& w.pair < w.columns && sel_pair_code(fs, w.pair)
}

pub(super) open spec fn table_code(fs: Seq<Function>, bytes: Seq<u8>, w: Builds) -> bool {
    &&& framed(fs, w.table, 0, 9) && built(fs[w.table as int].code@, TABLE@, bytes, w)
    &&& w.bit < w.table && sel_bit_code(fs, w.bit)
}

pub closed spec fn build_code(fs: Seq<Function>, bytes: Seq<u8>, w: Builds) -> bool {
    columns_code(fs, bytes, w) && table_code(fs, bytes, w)
}

/// What the recogniser gives to the return theorems.
pub(super) proof fn build_facts(fs: Seq<Function>, bytes: Seq<u8>, w: Builds)
    requires build_code(fs, bytes, w),
    ensures columns_code(fs, bytes, w), table_code(fs, bytes, w),
{}
}

/// The range lies in the source, and the source has the same bytes there.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> a <= b <= 116 && shows(k, bytes@, piece(a as int, b as int)),
))]
fn check_piece(k: Kind, a: usize, b: usize, bytes: &[u8]) -> bool {
    let Kind::Text { start, end } = k else { return false; };
    if a > b || b > 116 || start > end || end > bytes.len() || end - start != b - a { return false; }
    let n = b - a;
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= n, a + n == b <= 116, start + n == end <= bytes.len(),
            forall |t: int| 0 <= t < j ==> #[trigger] bytes@[start + t] == PIECES@[a + t],
        decreases n - j,
    ))]
    while j < n {
        if bytes[start + j] != PIECES[a + j] { return false; }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = bytes@.subrange(start as int, end as int);
        let w = PIECES@.subrange(a as int, b as int);
        assert forall |t: int| 0 <= t < n implies #[trigger] s[t] == w[t] by {
            assert(bytes@[start + t] == PIECES@[a + t]);
        }
        assert(ext_equal(s, w));
        reveal(piece);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> builds(k, t, bytes@, *w)))]
fn check_builds_one(k: Kind, t: Kind, bytes: &[u8], w: &Builds) -> bool {
    match t {
        Kind::Text { start, end } => check_piece(k, start, end, bytes),
        Kind::Call(c) => same_kind(k, t, if c == 0 { w.bit } else if c == 1 { w.digits } else { w.pair }),
        _ => same_kind(k, t, 0),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> built(c@, t@, bytes@, *w)))]
fn check_built(c: &[crate::procedure::Instruction], t: &[Kind], bytes: &[u8], w: &Builds) -> bool {
    if c.len() != t.len() { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= t.len() == c.len(),
            forall |j: int| 0 <= j < i ==> builds((#[trigger] c@[j]).kind, t@[j], bytes@, *w),
        decreases t.len() - i,
    ))]
    while i < t.len() {
        if !check_builds_one(c[i].kind, t[i], bytes, w) { return false; }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> sel_pair_code(fs@, id)))]
fn check_pair(fs: &[Function], id: usize) -> bool {
    check_framed(fs, id, 4, 4) && fs[id].code.len() == 12 && matches!(fs[id].code[11].kind, Kind::Finish)
        && check_listed(&fs[id].code, SEL_PAIR.as_slice(), 0)
}

/// Compare both functions of a decoded program with the proved ones. bytes
/// is the source that the program was decoded from.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> build_code(fs@, bytes@, *w)))]
pub fn check_builds(fs: &[Function], bytes: &[u8], w: &Builds) -> bool {
    w.bit < w.columns && w.digits < w.columns && w.pair < w.columns && w.bit < w.table
        && check_sel_bit(fs, w.bit) && check_sel_digits(fs, w.digits, w.bit) && check_pair(fs, w.pair)
        && check_framed(fs, w.columns, 3, 15) && check_built(&fs[w.columns].code, COLUMNS.as_slice(), bytes, w)
        && check_framed(fs, w.table, 0, 9) && check_built(&fs[w.table].code, TABLE.as_slice(), bytes, w)
}
