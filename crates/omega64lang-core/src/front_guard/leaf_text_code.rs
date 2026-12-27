//! Seven functions that create buffers, use text constants or drop a word.
//! One check compares each of them with the instructions that the return
//! theorems in leaf_text.rs start from. It also compares the text constants
//! with the source, so their ranges are known to be valid.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::procedure::Instruction;
use super::leaf_code::{check_framed, same_kind};
#[cfg(verus_keep_ghost)]
use super::leaf_code::framed;

/// Function numbers in the decoded program.
pub struct Texts {
    pub word: usize,
    pub line: usize,
    pub names: usize,
    pub tag: usize,
    pub statement: usize,
    pub board: usize,
    pub axes: usize,
    pub step: usize,
}

/// The text constants of the seven functions, one after the other. A Text
/// entry of a table is a range in this string.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const STRINGS: &[u8; 101] =
    b"word64matrix64board64cell6prime64bool1signed64slots64theorem :  > pub theorem  (h: ):  = $ board ok $";

// In the tables Call(0) stands for append_word and Call(1) for nl.

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const LINE: [Kind; 5] = {
    use Kind::{Local as L, Op, Finish};
    use Local::{Get, Push};
    [L(Get(0)), L(Push(10)), Op(16), L(Push(0)), Finish]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const NAMES: [Kind; 28] = {
    use Kind::{Local as L, Op, Text, Finish};
    use Local::{Get, Set};
    [
        Op(12), L(Set(0)),
        L(Get(0)), Text { start: 0, end: 6 }, Op(16),
        L(Get(0)), Text { start: 6, end: 14 }, Op(16),
        L(Get(0)), Text { start: 14, end: 21 }, Op(16),
        L(Get(0)), Text { start: 21, end: 26 }, Op(16),
        L(Get(0)), Text { start: 26, end: 33 }, Op(16),
        L(Get(0)), Text { start: 33, end: 38 }, Op(16),
        L(Get(0)), Text { start: 38, end: 46 }, Op(16),
        L(Get(0)), Text { start: 46, end: 53 }, Op(16),
        L(Get(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const TAG: [Kind; 14] = {
    use Kind::{Local as L, Op, Finish};
    use Local::{Get, Push};
    [
        L(Get(0)), L(Get(1)), Op(17), L(Get(0)), L(Get(2)), Op(21),
        L(Get(0)), L(Get(3)), Op(17), L(Get(0)), L(Get(4)), Op(21), L(Push(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const STATEMENT: [Kind; 47] = {
    use Kind::{Local as L, Op, Text, Finish};
    use Local::{Get, Push};
    [
        L(Get(0)), Text { start: 53, end: 61 }, Op(17), L(Get(0)), L(Get(2)), Op(17),
        L(Get(0)), Text { start: 61, end: 63 }, Op(17), L(Get(0)), L(Get(3)), Op(17),
        L(Get(0)), Text { start: 63, end: 66 }, Op(17), L(Get(0)), L(Get(4)), Op(17),
        L(Get(0)), L(Push(59)), Op(16), L(Get(0)), L(Push(10)), Op(16),
        L(Get(1)), Text { start: 66, end: 78 }, Op(17), L(Get(1)), L(Get(2)), Op(17),
        L(Get(1)), Text { start: 78, end: 83 }, Op(17), L(Get(1)), L(Get(3)), Op(17),
        L(Get(1)), Text { start: 83, end: 86 }, Op(17), L(Get(1)), L(Get(4)), Op(17),
        L(Get(1)), Text { start: 86, end: 89 }, Op(17), L(Push(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const BOARD: [Kind; 24] = {
    use Kind::{Local as L, Op, Text, Loop, If, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        Text { start: 89, end: 96 }, L(Set(0)), Text { start: 96, end: 99 }, L(Set(2)),
        Loop, L(Get(1)), L(Push(64)), Op(10), If(11), Break(19), End(None),
        L(Get(0)), L(Get(2)), Op(17), L(Get(1)), L(Push(1)), Op(0), L(Set(1)), End(Some(4)),
        L(Get(0)), Text { start: 99, end: 101 }, Op(17), L(Get(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const AXES: [Kind; 22] = {
    use Kind::{Local as L, Op, Finish};
    use Local::{Get, Push, Set};
    [
        Op(12), L(Set(0)),
        L(Get(0)), L(Push(0xaaaa_aaaa_aaaa_aaaa)), Op(16), L(Get(0)), L(Push(0xcccc_cccc_cccc_cccc)), Op(16),
        L(Get(0)), L(Push(0xf0f0_f0f0_f0f0_f0f0)), Op(16), L(Get(0)), L(Push(0xff00_ff00_ff00_ff00)), Op(16),
        L(Get(0)), L(Push(0xffff_0000_ffff_0000)), Op(16), L(Get(0)), L(Push(0xffff_ffff_0000_0000)), Op(16),
        L(Get(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const STEP: [Kind; 19] = {
    use Kind::{Local as L, Op, Call, Finish};
    use Local::{Get, Push};
    [
        L(Get(0)), L(Get(1)), Op(17), L(Get(0)), L(Get(2)), Op(17),
        L(Get(0)), L(Get(3)), Call(0), Op(22), L(Get(0)), L(Get(4)), Call(0), Op(22),
        L(Get(0)), Call(1), Op(22), L(Push(0)), Finish,
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn letters(a: int, b: int) -> Seq<u8> { STRINGS@.subrange(a, b) }

/// k is the instruction that the table entry t describes.
pub(super) open spec fn spells(k: Kind, t: Kind, bytes: Seq<u8>, word: usize, line: usize) -> bool {
    match t {
        Kind::Text { start: a, end: b } => a <= b <= 101 && match k {
            Kind::Text { start, end } => start <= end <= bytes.len()
                && bytes.subrange(start as int, end as int) == letters(a as int, b as int),
            _ => false,
        },
        Kind::Call(c) => k == Kind::Call(if c == 0 { word } else { line }),
        _ => k == t,
    }
}

pub(super) open spec fn spelled(c: Seq<Instruction>, t: Seq<Kind>, bytes: Seq<u8>, word: usize, line: usize) -> bool {
    c.len() == t.len() && forall |i: int| 0 <= i < t.len() ==> spells((#[trigger] c[i]).kind, t[i], bytes, word, line)
}

pub(super) open spec fn line_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    framed(fs, id, 1, 1) && spelled(fs[id as int].code@, LINE@, bytes, 0, 0)
}

pub(super) open spec fn names_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    framed(fs, id, 0, 1) && spelled(fs[id as int].code@, NAMES@, bytes, 0, 0)
}

pub(super) open spec fn tag_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    framed(fs, id, 5, 5) && spelled(fs[id as int].code@, TAG@, bytes, 0, 0)
}

pub(super) open spec fn statement_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    framed(fs, id, 5, 5) && spelled(fs[id as int].code@, STATEMENT@, bytes, 0, 0)
}

pub(super) open spec fn board_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    framed(fs, id, 0, 3) && spelled(fs[id as int].code@, BOARD@, bytes, 0, 0)
}

pub(super) open spec fn axes_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    framed(fs, id, 0, 1) && spelled(fs[id as int].code@, AXES@, bytes, 0, 0)
}

pub(super) open spec fn step_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize, word: usize, line: usize) -> bool {
    &&& framed(fs, id, 5, 5) && spelled(fs[id as int].code@, STEP@, bytes, word, line)
    &&& word < id && append_code(fs, word) && line < id && line_code(fs, bytes, line)
}

pub closed spec fn text_code(fs: Seq<Function>, bytes: Seq<u8>, w: Texts) -> bool {
    &&& names_code(fs, bytes, w.names) && tag_code(fs, bytes, w.tag) && statement_code(fs, bytes, w.statement)
    &&& board_code(fs, bytes, w.board) && axes_code(fs, bytes, w.axes)
    &&& step_code(fs, bytes, w.step, w.word, w.line)
}

/// What the recogniser gives to the return theorems.
pub(super) proof fn text_facts(fs: Seq<Function>, bytes: Seq<u8>, w: Texts)
    requires text_code(fs, bytes, w),
    ensures names_code(fs, bytes, w.names), tag_code(fs, bytes, w.tag), statement_code(fs, bytes, w.statement),
        board_code(fs, bytes, w.board), axes_code(fs, bytes, w.axes), step_code(fs, bytes, w.step, w.word, w.line),
        append_code(fs, w.word), line_code(fs, bytes, w.line),
{}
}

/// The range lies in the source, and the source has the same bytes there.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> spells(k, Kind::Text { start: a, end: b }, bytes@, 0, 0)))]
fn check_letters(k: Kind, a: usize, b: usize, bytes: &[u8]) -> bool {
    let Kind::Text { start, end } = k else { return false; };
    if a > b || b > 101 || start > end || end > bytes.len() || end - start != b - a { return false; }
    let n = b - a;
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= n, a + n == b <= 101, start + n == end <= bytes.len(),
            forall |t: int| 0 <= t < j ==> #[trigger] bytes@[start + t] == STRINGS@[a + t],
        decreases n - j,
    ))]
    while j < n {
        if bytes[start + j] != STRINGS[a + j] { return false; }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = bytes@.subrange(start as int, end as int);
        assert forall |t: int| 0 <= t < n implies #[trigger] s[t] == letters(a as int, b as int)[t] by {
            assert(bytes@[start + t] == STRINGS@[a + t]);
        }
        assert(ext_equal(s, letters(a as int, b as int)));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> spells(k, t, bytes@, word, line)))]
fn check_spells(k: Kind, t: Kind, bytes: &[u8], word: usize, line: usize) -> bool {
    match t {
        Kind::Text { start, end } => check_letters(k, start, end, bytes),
        Kind::Call(c) => same_kind(k, t, if c == 0 { word } else { line }),
        _ => same_kind(k, t, 0),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> framed(fs@, id, args, slots) && spelled(fs@[id as int].code@, t@, bytes@, word, line),
))]
pub(super) fn check_spelled(fs: &[Function], bytes: &[u8], id: usize, args: usize, slots: usize, t: &[Kind], word: usize,
    line: usize) -> bool {
    if !check_framed(fs, id, args, slots) { return false; }
    let c = &fs[id].code;
    if c.len() != t.len() { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= t.len() == c.len(),
            forall |j: int| 0 <= j < i ==> spells((#[trigger] c@[j]).kind, t@[j], bytes@, word, line),
        decreases t.len() - i,
    ))]
    while i < t.len() {
        if !check_spells(c[i].kind, t[i], bytes, word, line) { return false; }
        i += 1;
    }
    true
}

/// Compare the functions of a decoded program with the proved ones. bytes
/// is the source that the program was decoded from.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> text_code(fs@, bytes@, *w)))]
pub fn check_texts(fs: &[Function], bytes: &[u8], w: &Texts) -> bool {
    w.word < w.step && w.line < w.step && check_append_word(fs, w.word)
        && check_spelled(fs, bytes, w.line, 1, 1, LINE.as_slice(), 0, 0)
        && check_spelled(fs, bytes, w.names, 0, 1, NAMES.as_slice(), 0, 0)
        && check_spelled(fs, bytes, w.tag, 5, 5, TAG.as_slice(), 0, 0)
        && check_spelled(fs, bytes, w.statement, 5, 5, STATEMENT.as_slice(), 0, 0)
        && check_spelled(fs, bytes, w.board, 0, 3, BOARD.as_slice(), 0, 0)
        && check_spelled(fs, bytes, w.axes, 0, 1, AXES.as_slice(), 0, 0)
        && check_spelled(fs, bytes, w.step, 5, 5, STEP.as_slice(), w.word, w.line)
}
