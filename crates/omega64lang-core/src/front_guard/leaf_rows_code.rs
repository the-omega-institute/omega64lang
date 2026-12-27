//! Three functions that write one row of the business table as text, and the
//! line writer that they need. One check compares each of them with the
//! instructions that the return theorems in leaf_rows.rs start from. It
//! also compares the text constants with the source.
use super::*;
use crate::procedure::Instruction;
use super::leaf_code::{check_framed, same_kind};
#[cfg(verus_keep_ghost)]
use super::leaf_code::framed;
use super::leaf_text_code::{check_spelled, LINE};
#[cfg(verus_keep_ghost)]
use super::leaf_text_code::line_code;

/// Function numbers in the decoded program.
pub struct RowWriters {
    pub line: usize,
    pub word: usize,
    pub output: usize,
    pub argument: usize,
    pub rust: usize,
    pub fields: usize,
}

/// The text constants of these functions, one after the other. A Text entry
/// of a table is a range in this string.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const QUOTES: &[u8; 20] = b"u64let v=m_row(\"\",);";

// Every function here has at most two callees. In its table Call(0) stands
// for the first one and Call(1) for the second one.

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const OUTPUT: [Kind; 8] = {
    use Kind::{Local as L, Op, Call, Finish};
    use Local::{Get, Push};
    [L(Get(0)), L(Get(1)), Op(17), L(Get(0)), Call(0), Op(22), L(Push(0)), Finish]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const ARGUMENT: [Kind; 22] = {
    use Kind::{Local as L, Op, Text, If, Else, End, Finish};
    use Local::{Get, Push};
    [
        L(Get(1)), L(Push(1)), L(Get(2)), Op(5), Op(7), If(13),
        L(Get(0)), L(Push(118)), Op(16), L(Get(0)), L(Get(3)), Op(21), Else(20),
        L(Get(0)), L(Get(3)), Op(21), L(Get(0)), Text { start: 0, end: 3 }, Op(17), End(None),
        L(Push(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const RUST: [Kind; 65] = {
    use Kind::{Local as L, Op, Text, Call, Loop, If, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        L(Get(3)), L(Get(4)), L(Push(1)), Op(0), Op(14), L(Set(5)),
        L(Get(0)), Text { start: 3, end: 8 }, Op(17), L(Get(0)), L(Get(1)), Op(21),
        L(Get(0)), Text { start: 8, end: 16 }, Op(17), L(Get(0)), L(Get(2)), Op(17),
        L(Get(0)), Text { start: 16, end: 18 }, Op(17), L(Get(0)), L(Get(1)), Op(21),
        L(Get(0)), L(Push(44)), Op(16), L(Get(0)), L(Get(3)), L(Get(4)), Op(14), Op(21),
        Loop, L(Get(6)), L(Push(3)), Op(10), If(39), Break(59), End(None),
        L(Get(0)), L(Push(44)), Op(16), L(Get(0)), L(Get(5)), L(Get(6)),
        L(Get(3)), L(Get(4)), L(Push(2)), Op(0), L(Get(6)), Op(0), Op(14), Call(0), Op(22),
        L(Get(6)), L(Push(1)), Op(0), L(Set(6)), End(Some(32)),
        L(Get(0)), Text { start: 18, end: 20 }, Call(1), Op(22), L(Push(0)), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(super) const FIELDS: [Kind; 59] = {
    use Kind::{Local as L, Op, Call, Loop, If, Break, End, Finish};
    use Local::{Get, Push, Set};
    [
        L(Get(0)), L(Get(4)), Op(21),
        L(Get(0)), L(Get(3)), L(Get(5)), L(Push(10)), Op(0), Op(14), Call(0), Op(22),
        L(Get(0)), L(Push(32)), Op(16),
        L(Get(0)), L(Get(1)), L(Get(3)), L(Get(5)), Op(14), L(Push(1)), Op(1), Op(14), Op(17),
        L(Get(0)), L(Push(32)), Op(16),
        L(Get(0)), L(Get(2)), L(Get(3)), L(Get(5)), L(Push(9)), Op(0), Op(14), Op(14), Op(17),
        L(Push(1)), L(Set(6)),
        Loop, L(Get(6)), L(Push(9)), Op(10), If(44), Break(57), End(None),
        L(Get(0)), L(Get(3)), L(Get(5)), L(Get(6)), Op(0), Op(14), Call(0), Op(22),
        L(Get(6)), L(Push(1)), Op(0), L(Set(6)), End(Some(37)),
        L(Push(0)), Finish,
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn quote(a: int, b: int) -> Seq<u8> { QUOTES@.subrange(a, b) }

/// k is a text constant with these bytes.
pub(super) open spec fn quotes(k: Kind, bytes: Seq<u8>, t: Seq<u8>) -> bool {
    match k {
        Kind::Text { start, end } => start <= end <= bytes.len() && bytes.subrange(start as int, end as int) == t,
        _ => false,
    }
}

/// k is the instruction that the table entry t describes.
pub(super) open spec fn suits(k: Kind, t: Kind, bytes: Seq<u8>, first: usize, second: usize) -> bool {
    match t {
        Kind::Text { start: a, end: b } => a <= b <= 20 && quotes(k, bytes, quote(a as int, b as int)),
        Kind::Call(c) => k == Kind::Call(if c == 0 { first } else { second }),
        _ => k == t,
    }
}

pub(super) open spec fn tailored(c: Seq<Instruction>, t: Seq<Kind>, bytes: Seq<u8>, first: usize, second: usize)
    -> bool {
    c.len() == t.len() && forall |i: int| 0 <= i < t.len() ==> suits((#[trigger] c[i]).kind, t[i], bytes, first, second)
}

pub(super) open spec fn output_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize, line: usize) -> bool {
    &&& framed(fs, id, 2, 2) && tailored(fs[id as int].code@, OUTPUT@, bytes, line, 0)
    &&& line < id && line_code(fs, bytes, line)
}

pub(super) open spec fn argument_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    framed(fs, id, 4, 4) && tailored(fs[id as int].code@, ARGUMENT@, bytes, 0, 0)
}

pub(super) open spec fn rust_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize, argument: usize, output: usize,
    line: usize) -> bool {
    &&& framed(fs, id, 5, 7) && tailored(fs[id as int].code@, RUST@, bytes, argument, output)
    &&& argument < id && argument_code(fs, bytes, argument)
    &&& output < id && output_code(fs, bytes, output, line)
}

pub(super) open spec fn fields_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize, word: usize) -> bool {
    &&& framed(fs, id, 6, 7) && tailored(fs[id as int].code@, FIELDS@, bytes, word, 0)
    &&& word < id && append_code(fs, word)
}

pub closed spec fn writer_code(fs: Seq<Function>, bytes: Seq<u8>, w: RowWriters) -> bool {
    &&& output_code(fs, bytes, w.output, w.line) && argument_code(fs, bytes, w.argument)
    &&& rust_code(fs, bytes, w.rust, w.argument, w.output, w.line) && fields_code(fs, bytes, w.fields, w.word)
}

/// What the recogniser gives to the return theorems.
pub(super) proof fn writer_facts(fs: Seq<Function>, bytes: Seq<u8>, w: RowWriters)
    requires writer_code(fs, bytes, w),
    ensures output_code(fs, bytes, w.output, w.line), argument_code(fs, bytes, w.argument),
        rust_code(fs, bytes, w.rust, w.argument, w.output, w.line), fields_code(fs, bytes, w.fields, w.word),
{}
}

/// The range lies in the source, and the source has the same bytes there.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> a <= b <= 20 && quotes(k, bytes@, quote(a as int, b as int)),
))]
fn check_quote(k: Kind, a: usize, b: usize, bytes: &[u8]) -> bool {
    let Kind::Text { start, end } = k else { return false; };
    if a > b || b > 20 || start > end || end > bytes.len() || end - start != b - a { return false; }
    let n = b - a;
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= n, a + n == b <= 20, start + n == end <= bytes.len(),
            forall |t: int| 0 <= t < j ==> #[trigger] bytes@[start + t] == QUOTES@[a + t],
        decreases n - j,
    ))]
    while j < n {
        if bytes[start + j] != QUOTES[a + j] { return false; }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = bytes@.subrange(start as int, end as int);
        assert forall |t: int| 0 <= t < n implies #[trigger] s[t] == quote(a as int, b as int)[t] by {
            assert(bytes@[start + t] == QUOTES@[a + t]);
        }
        assert(ext_equal(s, quote(a as int, b as int)));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> suits(k, t, bytes@, first, second)))]
fn check_suits(k: Kind, t: Kind, bytes: &[u8], first: usize, second: usize) -> bool {
    match t {
        Kind::Text { start, end } => check_quote(k, start, end, bytes),
        Kind::Call(c) => same_kind(k, t, if c == 0 { first } else { second }),
        _ => same_kind(k, t, 0),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> tailored(c@, t@, bytes@, first, second)))]
fn check_tailored(c: &[Instruction], bytes: &[u8], t: &[Kind], first: usize, second: usize) -> bool {
    if c.len() != t.len() { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= t.len() == c.len(),
            forall |j: int| 0 <= j < i ==> suits((#[trigger] c@[j]).kind, t@[j], bytes@, first, second),
        decreases t.len() - i,
    ))]
    while i < t.len() {
        if !check_suits(c[i].kind, t[i], bytes, first, second) { return false; }
        i += 1;
    }
    true
}

/// Compare the functions of a decoded program with the proved ones. bytes
/// is the source that the program was decoded from.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> writer_code(fs@, bytes@, *w)))]
pub fn check_rows(fs: &[Function], bytes: &[u8], w: &RowWriters) -> bool {
    w.line < w.output && w.output < w.rust && w.argument < w.rust && w.word < w.fields
        && check_append_word(fs, w.word)
        && check_spelled(fs, bytes, w.line, 1, 1, LINE.as_slice(), 0, 0)
        && check_framed(fs, w.output, 2, 2)
        && check_tailored(&fs[w.output].code, bytes, OUTPUT.as_slice(), w.line, 0)
        && check_framed(fs, w.argument, 4, 4)
        && check_tailored(&fs[w.argument].code, bytes, ARGUMENT.as_slice(), 0, 0)
        && check_framed(fs, w.rust, 5, 7)
        && check_tailored(&fs[w.rust].code, bytes, RUST.as_slice(), w.argument, w.output)
        && check_framed(fs, w.fields, 6, 7)
        && check_tailored(&fs[w.fields].code, bytes, FIELDS.as_slice(), w.word, 0)
}
