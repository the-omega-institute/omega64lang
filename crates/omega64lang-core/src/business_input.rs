//! Check both receiver-selected byte strings against the exact graph used by
//! the language proof. The reader and the independent byte check share a grammar.

use alloc::vec::Vec;

use crate::audit_rules::first_difference;
use crate::business_graph::{Observation, RawNode, reference_slot};
#[cfg(verus_keep_ghost)]
use crate::business_graph::{operand_view, reference_at};
#[cfg(verus_keep_ghost)]
use crate::business_render::catalogue;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Receiver-owned order, independent of the compiler's op_names table.
pub const NAMES: [&str; 33] = [
    "pinch", "coherence", "transpose", "count", "zoom", "eyes", "step", "hit",
    "dot", "spin", "quot", "rem", "crt", "tick", "plane", "cell", "shell",
    "conj", "no11", "shadow", "meet", "plus", "times", "minus", "and", "or",
    "xor", "shl", "shr", "div", "mod", "neg", "mulq",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputError {
    Syntax(usize),
    Limit,
}

#[derive(Clone, Copy)]
pub(crate) enum Scan {
    Line,
    Content,
    Blank,
    Word,
}

#[cfg(verus_keep_ghost)]
verus! {

use crate::business_render as render;
use vstd::string::StringSliceAdditionalSpecFns;

proof fn spelling(s: &str)
    requires 0 < s@.len() <= 9,
        forall |j:int| 0 <= j < s@.len() ==> 97 <= (#[trigger] s@[j]) as int <= 122
            || 48 <= s@[j] as int <= 57,
    ensures render::mnemonic(s.spec_bytes()), s.spec_bytes().len() <= 9,
{
    assert forall |j:int| 0 <= j < s@.len() implies ((#[trigger] s@[j]) as int) < 128 by {}
    assert(vstd::string::is_ascii(s));
    vstd::string::is_ascii_spec_bytes(s);
    assert forall |j:int| 0 <= j < s.spec_bytes().len()
        implies render::letter_or_digit(#[trigger] s.spec_bytes()[j]) by {
        assert(s.spec_bytes()[j] == s@[j] as u8);
    }
}

// Literal reveals supply character facts for the actual receiver table.
pub(crate) proof fn mnemonic_at(k: int)
    requires 0 <= k < NAMES@.len(),
    ensures render::mnemonic(NAMES@[k].spec_bytes()), NAMES@[k].spec_bytes().len() <= 9,
{
    if k >= 24 { final_mnemonic(k); return; }
    if k >= 16 { later_mnemonic(k); return; }
    if k == 0 { reveal_strlit("pinch"); spelling(NAMES@[0]); }
    if k == 1 { reveal_strlit("coherence"); spelling(NAMES@[1]); }
    if k == 2 { reveal_strlit("transpose"); spelling(NAMES@[2]); }
    if k == 3 { reveal_strlit("count"); spelling(NAMES@[3]); }
    if k == 4 { reveal_strlit("zoom"); spelling(NAMES@[4]); }
    if k == 5 { reveal_strlit("eyes"); spelling(NAMES@[5]); }
    if k == 6 { reveal_strlit("step"); spelling(NAMES@[6]); }
    if k == 7 { reveal_strlit("hit"); spelling(NAMES@[7]); }
    if k == 8 { reveal_strlit("dot"); spelling(NAMES@[8]); }
    if k == 9 { reveal_strlit("spin"); spelling(NAMES@[9]); }
    if k == 10 { reveal_strlit("quot"); spelling(NAMES@[10]); }
    if k == 11 { reveal_strlit("rem"); spelling(NAMES@[11]); }
    if k == 12 { reveal_strlit("crt"); spelling(NAMES@[12]); }
    if k == 13 { reveal_strlit("tick"); spelling(NAMES@[13]); }
    if k == 14 { reveal_strlit("plane"); spelling(NAMES@[14]); }
    if k == 15 { reveal_strlit("cell"); spelling(NAMES@[15]); }
}

proof fn later_mnemonic(k: int)
    requires 16 <= k < 24,
    ensures render::mnemonic(NAMES@[k].spec_bytes()), NAMES@[k].spec_bytes().len() <= 9,
{
    if k == 16 { reveal_strlit("shell"); spelling(NAMES@[16]); }
    if k == 17 { reveal_strlit("conj"); spelling(NAMES@[17]); }
    if k == 18 { reveal_strlit("no11"); spelling(NAMES@[18]); }
    if k == 19 { reveal_strlit("shadow"); spelling(NAMES@[19]); }
    if k == 20 { reveal_strlit("meet"); spelling(NAMES@[20]); }
    if k == 21 { reveal_strlit("plus"); spelling(NAMES@[21]); }
    if k == 22 { reveal_strlit("times"); spelling(NAMES@[22]); }
    if k == 23 { reveal_strlit("minus"); spelling(NAMES@[23]); }
}

proof fn final_mnemonic(k: int)
    requires 24 <= k < NAMES@.len(),
    ensures render::mnemonic(NAMES@[k].spec_bytes()), NAMES@[k].spec_bytes().len() <= 9,
{
    if k == 24 { reveal_strlit("and"); spelling(NAMES@[24]); }
    if k == 25 { reveal_strlit("or"); spelling(NAMES@[25]); }
    if k == 26 { reveal_strlit("xor"); spelling(NAMES@[26]); }
    if k == 27 { reveal_strlit("shl"); spelling(NAMES@[27]); }
    if k == 28 { reveal_strlit("shr"); spelling(NAMES@[28]); }
    if k == 29 { reveal_strlit("div"); spelling(NAMES@[29]); }
    if k == 30 { reveal_strlit("mod"); spelling(NAMES@[30]); }
    if k == 31 { reveal_strlit("neg"); spelling(NAMES@[31]); }
    if k == 32 { reveal_strlit("mulq"); spelling(NAMES@[32]); }
}

pub(crate) open spec fn continues(b: u8, mode: Scan) -> bool {
    let blank = b == 9 || b == 12 || b == 13 || b == 32;
    match mode {
        Scan::Line => b != 10,
        Scan::Content => b != 35,
        Scan::Blank => blank,
        Scan::Word => !blank,
    }
}

/// First byte that is outside this run, or the exclusive end.
pub(crate) open spec fn stop(s: Seq<u8>, p: int, end: int, mode: Scan) -> int
    decreases end - p,
{
    if p >= end || !continues(s[p], mode) { p }
    else { stop(s, p + 1, end, mode) }
}

pub(crate) open spec fn field(s: Seq<u8>, p: int, end: int) -> (int, int) {
    let a = stop(s, p, end, Scan::Blank);
    (a, stop(s, a, end, Scan::Word))
}

spec fn matches_word(bytes: Seq<u8>, target: bool, edge: bool, value: u64) -> bool {
    let (reference, start, radix) = if target {
        (false, if bytes.len() > 0 && bytes[0] == 43 { 1usize } else { 0usize }, 10u64)
    } else { crate::operand_prefix(bytes) };
    &&& reference == edge
    &&& crate::number_valid(bytes, start, radix)
    &&& crate::numeral(bytes, start as int, bytes.len() as int, radix) == value
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(pos =>
    requires p <= end <= s.len(),
    ensures p <= pos <= end, pos == stop(s@, p as int, end as int, mode),
))]
fn scan(s: &[u8], p: usize, end: usize, mode: Scan) -> usize {
    let mut i = p;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= i <= end <= s.len(),
            stop(s@, p as int, end as int, mode) == stop(s@, i as int, end as int, mode),
        decreases end - i,
    ))]
    while i < end {
        let b = s[i];
        let blank = matches!(b, 9 | 12 | 13 | 32);
        let more = match mode {
            Scan::Line => b != b'\n',
            Scan::Content => b != b'#',
            Scan::Blank => blank,
            Scan::Word => !blank,
        };
        if !more {
            return i;
        }
        i += 1;
    }
    i
}

#[cfg_attr(verus_keep_ghost, verus_spec(pair =>
    requires p <= end <= s.len(),
    ensures p <= pair.0 <= pair.1 <= end,
        (pair.0 as int, pair.1 as int) == field(s@, p as int, end as int),
))]
fn token(s: &[u8], p: usize, end: usize) -> (usize, usize) {
    let a = scan(s, p, end, Scan::Blank);
    (a, scan(s, a, end, Scan::Word))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == matches_word(bytes@, target, edge, value),
))]
fn check_word(bytes: &[u8], target: bool, edge: bool, value: u64) -> bool {
    if target {
        let start = if !bytes.is_empty() && bytes[0] == b'+' { 1 } else { 0 };
        match crate::number_from(bytes, start, 10) {
            Ok(n) => !edge && n == value,
            Err(_) => false,
        }
    } else {
        match crate::operand_number(bytes) {
            Ok((reference, n)) => reference == edge && n == value,
            Err(_) => false,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn slot(s: Seq<u8>, pair: (int,int), target: bool, edge: bool, value: u64) -> bool {
    matches_word(s.subrange(pair.0, pair.1), target, edge, value)
}

spec fn row(
    s: Seq<u8>, p: int, end: int, names: Seq<Seq<u8>>, n: RawNode, output: Option<u64>,
) -> bool {
    let name = field(s, p, end);
    let x = field(s, name.1, end);
    let y = field(s, x.1, end);
    let z = field(s, y.1, end);
    let goal = output.is_some();
    &&& 1 <= n.op <= names.len()
    &&& name.0 < name.1
    &&& s.subrange(name.0, name.1) == names[n.op as int - 1]
    &&& forall |k: int| 0 <= k < n.op - 1 ==> s.subrange(name.0, name.1) != #[trigger] names[k]
    &&& n.refs < 8
    &&& slot(s, x, goal, reference_at(n.refs, 0), n.x)
    &&& slot(s, y, goal, reference_at(n.refs, 1), n.y)
    &&& slot(s, z, goal, reference_at(n.refs, 2), n.z)
    &&& match output {
        None => stop(s, z.1, end, Scan::Blank) == end,
        Some(value) => {
            let out = field(s, z.1, end);
            &&& slot(s, out, true, false, value)
            &&& stop(s, out.1, end, Scan::Blank) == end
        }
    }
}

proof fn earlier_name(
    s: Seq<u8>, p: int, end: int, names: Seq<Seq<u8>>, n: RawNode, out: Option<u64>, k: int,
)
    requires 0 <= k < n.op - 1,
        names[k] == s.subrange(field(s, p, end).0, field(s, p, end).1),
    ensures !row(s, p, end, names, n, out),
{
}

spec fn goal_node(g: Observation) -> RawNode {
    RawNode { op:g.op, refs:0, x:g.x, y:g.y, z:g.z }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires p <= end <= s.len(),
    ensures ok == row(s@, p as int, end as int, catalogue(names@), n, output),
))]
fn check_row(
    s: &[u8], p: usize, end: usize, names: &[&[u8]], n: RawNode, output: Option<u64>,
) -> bool {
    if n.op == 0 || n.op > names.len() as u64 || n.refs >= 8 {
        return false;
    }
    let (a, b) = token(s, p, end);
    if a == b || first_difference(names[n.op as usize - 1], &s[a..b]).is_some() {
        return false;
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= k <= n.op - 1 < names.len(), a < b <= s.len(),
            (a as int, b as int) == field(s@, p as int, end as int),
            forall |j: int| 0 <= j < k ==> s@.subrange(a as int, b as int) != (#[trigger] names@[j])@,
        decreases n.op - 1 - k,
    ))]
    while k < n.op as usize - 1 {
        if first_difference(names[k], &s[a..b]).is_none() {
            #[cfg(verus_keep_ghost)]
            proof! {
                earlier_name(s@, p as int, end as int, catalogue(names@), n, output, k as int);
            }
            return false;
        }
        k += 1;
    }
    let target = output.is_some();
    let (i, j) = token(s, b, end);
    let (k, l) = token(s, j, end);
    let (m, q) = token(s, l, end);
    if !check_word(&s[i..j], target, reference_slot(n.refs, 0), n.x)
        || !check_word(&s[k..l], target, reference_slot(n.refs, 1), n.y)
        || !check_word(&s[m..q], target, reference_slot(n.refs, 2), n.z)
    {
        return false;
    }
    let finish = match output {
        None => q,
        Some(value) => {
            let (o, r) = token(s, q, end);
            if !check_word(&s[o..r], true, false, value) {
                return false;
            }
            r
        }
    };
    scan(s, finish, end, Scan::Blank) == end
}

#[cfg(verus_keep_ghost)]
verus! {

/// A source-only comment may end a row early. Each goal line consumes
/// exactly one observation, including the independent output word.
#[verifier::opaque]
spec fn remaining(
    s: Seq<u8>, names: Seq<Seq<u8>>, nodes: Seq<RawNode>, goals: Seq<Observation>,
    target: bool, p: int, i: int,
) -> bool
    decreases s.len() - p,
{
    if p >= s.len() { p == s.len() && i == nodes.len() }
    else {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = if target { lf } else { stop(s, p, lf, Scan::Content) };
        let skip = !target && stop(s, p, end, Scan::Blank) == end;
        &&& p < next <= s.len()
        &&& skip || (0 <= i < nodes.len() && if target {
            i < goals.len() && row(s, p, end, names, goal_node(goals[i]), Some(goals[i].out))
        } else { row(s, p, end, names, nodes[i], None) })
        &&& remaining(s, names, nodes, goals, target, next, if skip { i } else { i + 1 })
    }
}

pub closed spec fn inputs(
    source: Seq<u8>, expected: Seq<u8>, nodes: Seq<RawNode>, goals: Seq<Observation>,
    names: Seq<Seq<u8>>,
) -> bool {
    &&& source.len() <= 524288 && expected.len() <= 524288
    &&& 0 < nodes.len() <= 4096 && nodes.len() == goals.len()
    &&& remaining(source, names, nodes, goals, false, 0, 0)
    &&& remaining(expected, names, nodes, goals, true, 0, 0)
}

proof fn same_row(
    s: Seq<u8>, p: int, end: int, names: Seq<Seq<u8>>, a: RawNode, x: Option<u64>,
    b: RawNode, y: Option<u64>,
)
    requires row(s, p, end, names, a, x), row(s, p, end, names, b, y),
        x.is_some() == y.is_some(),
    ensures a == b, x == y,
{
    let name = field(s, p, end);
    if a.op < b.op { assert(s.subrange(name.0, name.1) != names[a.op as int - 1]); }
    if b.op < a.op { assert(s.subrange(name.0, name.1) != names[b.op as int - 1]); }
    let u = a.refs;
    let v = b.refs;
    assert(u == v) by (bit_vector)
        requires u < 8, v < 8,
            (u & 1 != 0) == (v & 1 != 0),
            (u & 2 != 0) == (v & 2 != 0),
            (u & 4 != 0) == (v & 4 != 0);
}

proof fn same_remaining(
    s: Seq<u8>, names: Seq<Seq<u8>>, a: Seq<RawNode>, g: Seq<Observation>,
    b: Seq<RawNode>, h: Seq<Observation>, target: bool, p: int, i: int,
)
    requires 0 <= p <= s.len(), 0 <= i <= a.len(), i <= b.len(),
        a.len() == g.len(), b.len() == h.len(),
        remaining(s, names, a, g, target, p, i), remaining(s, names, b, h, target, p, i),
    ensures a.len() == b.len(),
        !target ==> forall |j: int| i <= j < a.len() ==> #[trigger] a[j] == b[j],
        target ==> forall |j: int| i <= j < g.len() ==> #[trigger] g[j] == h[j],
    decreases s.len() - p,
{
    reveal(remaining);
    if p < s.len() {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = if target { lf } else { stop(s, p, lf, Scan::Content) };
        let skip = !target && stop(s, p, end, Scan::Blank) == end;
        if !skip {
            if target {
                same_row(s, p, end, names, goal_node(g[i]), Some(g[i].out),
                    goal_node(h[i]), Some(h[i].out));
                assert(g[i] == h[i]);
            } else {
                same_row(s, p, end, names, a[i], None, b[i], None);
            }
        }
        same_remaining(s, names, a, g, b, h, target, next, if skip { i } else { i + 1 });
    }
}

/// With the same two byte strings and opcode table, any successful checks
/// must agree on every operand, edge, resolved input and result.
pub proof fn unique_inputs(
    source: Seq<u8>, expected: Seq<u8>, names: Seq<Seq<u8>>,
    a: Seq<RawNode>, g: Seq<Observation>, b: Seq<RawNode>, h: Seq<Observation>,
)
    requires inputs(source, expected, a, g, names), inputs(source, expected, b, h, names),
    ensures a == b, g == h,
{
    same_remaining(source, names, a, g, b, h, false, 0, 0);
    same_remaining(expected, names, a, g, b, h, true, 0, 0);
    vstd::assert_seqs_equal!(a, b);
    vstd::assert_seqs_equal!(g, h);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires nodes.len() == goals.len(),
    ensures ok == remaining(s@, catalogue(names@), nodes@, goals@, target, 0, 0),
))]
fn check_file(
    s: &[u8], names: &[&[u8]], nodes: &[RawNode], goals: &[Observation], target: bool,
) -> bool {
    let mut p = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= s.len(), i <= nodes.len() == goals.len(),
            remaining(s@, catalogue(names@), nodes@, goals@, target, 0, 0)
                == remaining(s@, catalogue(names@), nodes@, goals@, target, p as int, i as int),
        decreases s.len() - p,
    ))]
    while p < s.len() {
        let lf = scan(s, p, s.len(), Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = if target { lf } else { scan(s, p, lf, Scan::Content) };
        #[cfg(verus_keep_ghost)]
        proof! { reveal(remaining); }
        if target || scan(s, p, end, Scan::Blank) != end {
            if i >= nodes.len() {
                return false;
            }
            let (node, out) = if target {
                let g = goals[i];
                (RawNode { op:g.op, refs:0, x:g.x, y:g.y, z:g.z }, Some(g.out))
            } else {
                (nodes[i], None)
            };
            if !check_row(s, p, end, names, node, out) {
                return false;
            }
            i += 1;
        }
        p = next;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(remaining); }
    i == nodes.len()
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() && target ==> !r.unwrap().0,
        forall |edge: bool, v: u64| #[trigger] matches_word(bytes@, target, edge, v)
            <==> r == Some((edge, v)),
))]
fn read_word(bytes: &[u8], target: bool) -> Option<(bool, u64)> {
    if target {
        let start = if !bytes.is_empty() && bytes[0] == b'+' { 1 } else { 0 };
        match crate::number_from(bytes, start, 10) {
            Ok(n) => Some((false, n)),
            Err(_) => None,
        }
    } else {
        crate::operand_number(bytes).ok()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn named(bytes: Seq<u8>, names: Seq<Seq<u8>>, op: u64) -> bool {
    &&& 1 <= op <= names.len()
    &&& bytes.len() > 0 && bytes == names[op as int - 1]
    &&& forall |j: int| 0 <= j < op - 1 ==> bytes != #[trigger] names[j]
}

// The audit supplies the literal bytes from front.o64 and the receiver's
// catalogue. The compiler reads a name only after a nonzero table hit.
pub open spec fn front_slot(word: Seq<u8>) -> u64
    recommends word.len() >= 2,
{
    (word[0] as u64).wrapping_add((word.len() as u64).wrapping_mul(12))
        .wrapping_sub((word.last() as u64) << 4) & 63
}

pub open spec fn front_hit(index: Seq<u8>, word: Seq<u8>) -> u64 {
    if word.len() < 2 { 0 }
    else { (index[front_slot(word) as int] as u64).wrapping_sub(48) }
}

pub open spec fn front_id(index: Seq<u8>, names: Seq<Seq<u8>>, word: Seq<u8>) -> u64 {
    let op = front_hit(index, word);
    if op != 0 && names[op - 1] == word { op } else { 0 }
}

proof fn slot_bound(word: Seq<u8>)
    requires word.len() >= 2,
    ensures front_slot(word) < 64,
{
    let n = (word[0] as u64).wrapping_add((word.len() as u64).wrapping_mul(12))
        .wrapping_sub((word.last() as u64) << 4);
    assert(n & 63u64 < 64u64) by(bit_vector);
}

/// The slot of each name, from its first byte, last byte and length.
pub(crate) open spec fn name_slot(k: int) -> int {
    match k as u8 {
        0 => 44, 1 => 63, 2 => 16, 3 => 31, 4 => 26, 5 => 37, 6 => 35, 7 => 12,
        8 => 8, 9 => 3, 10 => 33, 11 => 6, 12 => 7, 13 => 52, 14 => 28, 15 => 19,
        16 => 47, 17 => 51, 18 => 14, 19 => 11, 20 => 29, 21 => 48, 22 => 0, 23 => 57,
        24 => 5, 25 => 39, 26 => 60, 27 => 23, 28 => 55, 29 => 40, 30 => 17, 31 => 34,
        _ => 13,
    }
}

spec fn placed(a: u64, z: u64, n: u64) -> u64 {
    a.wrapping_add(n.wrapping_mul(12)).wrapping_sub(z << 4) & 63
}

proof fn slotted(s: &str, a: u64, z: u64, n: u64, k: int)
    requires 2 <= n <= 9, s@.len() == n, s@[0] as int == a, s@.last() as int == z,
        placed(a, z, n) == name_slot(k), 0 <= k < 33, NAMES@[k] == s,
        forall |j: int| 0 <= j < s@.len() ==> ((#[trigger] s@[j]) as int) < 128,
    ensures crate::business_verdict::names()[k].len() >= 2,
        front_slot(crate::business_verdict::names()[k]) == name_slot(k),
{
    assert(vstd::string::is_ascii(s));
    vstd::string::is_ascii_spec_bytes(s);
    let w = crate::business_verdict::names()[k];
    assert(w == s.spec_bytes());
    assert(w.len() == n && w[0] == s@[0] as u8 && w.last() == s@.last() as u8);
}

/// Each spelling decides its own slot.
pub(crate) proof fn name_placed(k: int)
    requires 0 <= k < 33,
    ensures crate::business_verdict::names()[k].len() >= 2,
        front_slot(crate::business_verdict::names()[k]) == name_slot(k),
{
    if k < 17 { name_placed_low(k); } else { name_placed_high(k); }
}

proof fn name_placed_low(k: int)
    requires 0 <= k < 17,
    ensures crate::business_verdict::names()[k].len() >= 2,
        front_slot(crate::business_verdict::names()[k]) == name_slot(k),
{
    if k == 0 {
        reveal_strlit("pinch");
        assert(placed(112, 104, 5) == 44) by (compute_only);
        slotted(NAMES@[0], 112, 104, 5, 0);
    }
    if k == 1 {
        reveal_strlit("coherence");
        assert(placed(99, 101, 9) == 63) by (compute_only);
        slotted(NAMES@[1], 99, 101, 9, 1);
    }
    if k == 2 {
        reveal_strlit("transpose");
        assert(placed(116, 101, 9) == 16) by (compute_only);
        slotted(NAMES@[2], 116, 101, 9, 2);
    }
    if k == 3 {
        reveal_strlit("count");
        assert(placed(99, 116, 5) == 31) by (compute_only);
        slotted(NAMES@[3], 99, 116, 5, 3);
    }
    if k == 4 {
        reveal_strlit("zoom");
        assert(placed(122, 109, 4) == 26) by (compute_only);
        slotted(NAMES@[4], 122, 109, 4, 4);
    }
    if k == 5 {
        reveal_strlit("eyes");
        assert(placed(101, 115, 4) == 37) by (compute_only);
        slotted(NAMES@[5], 101, 115, 4, 5);
    }
    if k == 6 {
        reveal_strlit("step");
        assert(placed(115, 112, 4) == 35) by (compute_only);
        slotted(NAMES@[6], 115, 112, 4, 6);
    }
    if k == 7 {
        reveal_strlit("hit");
        assert(placed(104, 116, 3) == 12) by (compute_only);
        slotted(NAMES@[7], 104, 116, 3, 7);
    }
    if k == 8 {
        reveal_strlit("dot");
        assert(placed(100, 116, 3) == 8) by (compute_only);
        slotted(NAMES@[8], 100, 116, 3, 8);
    }
    if k == 9 {
        reveal_strlit("spin");
        assert(placed(115, 110, 4) == 3) by (compute_only);
        slotted(NAMES@[9], 115, 110, 4, 9);
    }
    if k == 10 {
        reveal_strlit("quot");
        assert(placed(113, 116, 4) == 33) by (compute_only);
        slotted(NAMES@[10], 113, 116, 4, 10);
    }
    if k == 11 {
        reveal_strlit("rem");
        assert(placed(114, 109, 3) == 6) by (compute_only);
        slotted(NAMES@[11], 114, 109, 3, 11);
    }
    if k == 12 {
        reveal_strlit("crt");
        assert(placed(99, 116, 3) == 7) by (compute_only);
        slotted(NAMES@[12], 99, 116, 3, 12);
    }
    if k == 13 {
        reveal_strlit("tick");
        assert(placed(116, 107, 4) == 52) by (compute_only);
        slotted(NAMES@[13], 116, 107, 4, 13);
    }
    if k == 14 {
        reveal_strlit("plane");
        assert(placed(112, 101, 5) == 28) by (compute_only);
        slotted(NAMES@[14], 112, 101, 5, 14);
    }
    if k == 15 {
        reveal_strlit("cell");
        assert(placed(99, 108, 4) == 19) by (compute_only);
        slotted(NAMES@[15], 99, 108, 4, 15);
    }
    if k == 16 {
        reveal_strlit("shell");
        assert(placed(115, 108, 5) == 47) by (compute_only);
        slotted(NAMES@[16], 115, 108, 5, 16);
    }
}

proof fn name_placed_high(k: int)
    requires 17 <= k < 33,
    ensures crate::business_verdict::names()[k].len() >= 2,
        front_slot(crate::business_verdict::names()[k]) == name_slot(k),
{
    if k == 17 {
        reveal_strlit("conj");
        assert(placed(99, 106, 4) == 51) by (compute_only);
        slotted(NAMES@[17], 99, 106, 4, 17);
    }
    if k == 18 {
        reveal_strlit("no11");
        assert(placed(110, 49, 4) == 14) by (compute_only);
        slotted(NAMES@[18], 110, 49, 4, 18);
    }
    if k == 19 {
        reveal_strlit("shadow");
        assert(placed(115, 119, 6) == 11) by (compute_only);
        slotted(NAMES@[19], 115, 119, 6, 19);
    }
    if k == 20 {
        reveal_strlit("meet");
        assert(placed(109, 116, 4) == 29) by (compute_only);
        slotted(NAMES@[20], 109, 116, 4, 20);
    }
    if k == 21 {
        reveal_strlit("plus");
        assert(placed(112, 115, 4) == 48) by (compute_only);
        slotted(NAMES@[21], 112, 115, 4, 21);
    }
    if k == 22 {
        reveal_strlit("times");
        assert(placed(116, 115, 5) == 0) by (compute_only);
        slotted(NAMES@[22], 116, 115, 5, 22);
    }
    if k == 23 {
        reveal_strlit("minus");
        assert(placed(109, 115, 5) == 57) by (compute_only);
        slotted(NAMES@[23], 109, 115, 5, 23);
    }
    if k == 24 {
        reveal_strlit("and");
        assert(placed(97, 100, 3) == 5) by (compute_only);
        slotted(NAMES@[24], 97, 100, 3, 24);
    }
    if k == 25 {
        reveal_strlit("or");
        assert(placed(111, 114, 2) == 39) by (compute_only);
        slotted(NAMES@[25], 111, 114, 2, 25);
    }
    if k == 26 {
        reveal_strlit("xor");
        assert(placed(120, 114, 3) == 60) by (compute_only);
        slotted(NAMES@[26], 120, 114, 3, 26);
    }
    if k == 27 {
        reveal_strlit("shl");
        assert(placed(115, 108, 3) == 23) by (compute_only);
        slotted(NAMES@[27], 115, 108, 3, 27);
    }
    if k == 28 {
        reveal_strlit("shr");
        assert(placed(115, 114, 3) == 55) by (compute_only);
        slotted(NAMES@[28], 115, 114, 3, 28);
    }
    if k == 29 {
        reveal_strlit("div");
        assert(placed(100, 118, 3) == 40) by (compute_only);
        slotted(NAMES@[29], 100, 118, 3, 29);
    }
    if k == 30 {
        reveal_strlit("mod");
        assert(placed(109, 100, 3) == 17) by (compute_only);
        slotted(NAMES@[30], 109, 100, 3, 30);
    }
    if k == 31 {
        reveal_strlit("neg");
        assert(placed(110, 103, 3) == 34) by (compute_only);
        slotted(NAMES@[31], 110, 103, 3, 31);
    }
    if k == 32 {
        reveal_strlit("mulq");
        assert(placed(109, 113, 4) == 13) by (compute_only);
        slotted(NAMES@[32], 109, 113, 4, 32);
    }
}

pub(crate) open spec fn indexed(index: Seq<u8>, names: Seq<Seq<u8>>, i: int) -> bool {
    &&& names[i].len() >= 2
    &&& front_hit(index, names[i]) == i + 1
}

pub closed spec fn catalogue_index(index:Seq<u8>,names:Seq<Seq<u8>>) -> bool {
    forall |i:int| 0 <= i < names.len() ==> #[trigger] indexed(index,names,i)
}

// Distinct numbers cannot be assigned to the same byte string. This
// uses known names only, not injectivity of the slot on arbitrary words.
pub(crate) proof fn catalogue_unique(index:Seq<u8>,names:Seq<Seq<u8>>,i:int,j:int)
    requires catalogue_index(index,names), 0 <= i < names.len(), 0 <= j < names.len(),
        names[i] == names[j],
    ensures i == j,
{
    assert(indexed(index,names,i));
    assert(indexed(index,names,j));
}

pub(crate) proof fn index_sound(index: Seq<u8>, names: Seq<Seq<u8>>, word: Seq<u8>)
    requires index.len() == 64, names.len() == 33,
        forall |j:int| 0 <= j < 64 ==> (#[trigger] index[j] as u64).wrapping_sub(48) <= 33,
        forall |i:int| 0 <= i < names.len() ==> #[trigger] indexed(index, names, i),
    ensures
        front_hit(index, word) <= names.len(),
        forall |op: u64| #[trigger] named(word, names, op)
            <==> op != 0 && front_id(index, names, word) == op,
        front_id(index, names, word) == 0 <==>
            forall |i:int| 0 <= i < names.len() ==> word != #[trigger] names[i],
{
    if word.len() >= 2 { slot_bound(word); }
    let hit = front_hit(index, word);
    assert(hit <= names.len());
    assert forall |i:int| 0 <= i < names.len() && word == #[trigger] names[i]
        implies hit == i + 1 && word.len() >= 2 by {
        assert(indexed(index, names, i));
    }
    if hit != 0 && names[hit - 1] == word {
        assert(named(word, names, hit));
    } else {
        assert forall |i:int| 0 <= i < names.len() implies word != #[trigger] names[i] by {}
    }
}

pub open spec fn lookup_agrees(index: Seq<u8>, table: Seq<Seq<u8>>, word: Seq<u8>) -> bool {
    &&& front_hit(index, word) <= table.len()
    &&& forall |op: u64| #[trigger] named(word, table, op)
        <==> op != 0 && front_id(index, table, word) == op
    &&& front_id(index, table, word) == 0 <==>
        forall |i:int| 0 <= i < table.len() ==> word != #[trigger] table[i]
}
}

/// Check all offsets, including slots not reached by a known mnemonic.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> index.len() == 64 && names.len() == 33 &&
        catalogue_index(index@,catalogue(names@)) &&
        (forall |slot: int| 0 <= slot < 64 ==> (#[trigger] index@[slot] as u64).wrapping_sub(48) <= 33) &&
        forall |word: Seq<u8>| #[trigger] lookup_agrees(index@, catalogue(names@), word),
))]
pub fn check_operation_index(index: &[u8], names: &[&[u8]]) -> bool {
    if index.len() != 64 || names.len() != 33 {
        return false;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= 64, index.len() == 64,
            forall |k:int| 0 <= k < j ==> (#[trigger] index@[k] as u64).wrapping_sub(48) <= 33,
        decreases 64 - j,
    ))]
    while j < 64 {
        if (index[j] as u64).wrapping_sub(48) > 33 {
            return false;
        }
        j += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len() == 33, index.len() == 64,
            forall |k:int| 0 <= k < 64 ==> (#[trigger] index@[k] as u64).wrapping_sub(48) <= 33,
            forall |k:int| 0 <= k < i ==> #[trigger] indexed(index@, catalogue(names@), k),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        let word = names[i];
        if word.len() < 2 {
            return false;
        }
        let slot = (word[0] as u64).wrapping_add((word.len() as u64).wrapping_mul(12))
            .wrapping_sub((word[word.len() - 1] as u64) << 4) & 63;
        #[cfg(verus_keep_ghost)]
        proof! { slot_bound(word@); assert(slot == front_slot(word@)); }
        if (index[slot as usize] as u64).wrapping_sub(48) != i as u64 + 1 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(indexed(index@, catalogue(names@), i as int)); }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let table = catalogue(names@);
        assert forall |word: Seq<u8>| #[trigger] lookup_agrees(index@, table, word) by {
            index_sound(index@, table, word);
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall |op: u64| #[trigger] named(bytes@, catalogue(names@), op) <==> r == Some(op),
))]
fn read_name(bytes: &[u8], names: &[&[u8]]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= names.len(), bytes.len() > 0,
            forall |j: int| 0 <= j < k ==> bytes@ != (#[trigger] names@[j])@,
        decreases names.len() - k,
    ))]
    while k < names.len() {
        if first_difference(names[k], bytes).is_none() {
            #[cfg(verus_keep_ghost)]
            proof! {
                let table = catalogue(names@);
                assert forall |op: u64| #[trigger] named(bytes@, table, op) implies op == k+1 by {
                    if op > k+1 { assert(bytes@ != table[k as int]); }
                }
            }
            return Some(k as u64 + 1);
        }
        k += 1;
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn decoded(s: Seq<u8>, p: int, end: int, table: Seq<Seq<u8>>, target: bool,
    n: RawNode, v: Option<u64>) -> bool {
    v.is_some() == target && row(s, p, end, table, n, v)
}

proof fn matching_field(bytes: Seq<u8>, target: bool, r: Option<(bool, u64)>)
    requires forall |e: bool, v: u64| #[trigger] matches_word(bytes, target, e, v)
        <==> r == Some((e, v)),
    ensures r.is_none() ==> forall |e: bool, v: u64| !#[trigger] matches_word(bytes, target, e, v),
        r.is_some() ==> matches_word(bytes, target, r.unwrap().0, r.unwrap().1),
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p <= end <= s.len(),
    ensures r.is_some() ==> decoded(s@, p as int, end as int, catalogue(names@), target,
            r.unwrap().0, r.unwrap().1),
        r.is_some() && target ==> r.unwrap().0.refs == 0,
        r.is_none() ==> forall |n: RawNode, v: Option<u64>|
            !#[trigger] decoded(s@, p as int, end as int, catalogue(names@), target, n, v),
))]
fn read_row(
    s: &[u8], p: usize, end: usize, names: &[&[u8]], target: bool,
) -> Option<(RawNode, Option<u64>)> {
    let (a, b) = token(s, p, end);
    let Some(op) = read_name(&s[a..b], names) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let table = catalogue(names@);
            assert forall |n: RawNode, v: Option<u64>|
                !#[trigger] decoded(s@, p as int, end as int, table, target, n, v) by {
                assert(!named(s@.subrange(a as int, b as int), table, n.op));
            }
        }
        return None;
    };
    let (i, j) = token(s, b, end);
    let (k, l) = token(s, j, end);
    let (m, q) = token(s, l, end);
    let rx = read_word(&s[i..j], target);
    let ry = read_word(&s[k..l], target);
    let rz = read_word(&s[m..q], target);
    #[cfg(verus_keep_ghost)]
    proof! {
        matching_field(s@.subrange(i as int, j as int), target, rx);
        matching_field(s@.subrange(k as int, l as int), target, ry);
        matching_field(s@.subrange(m as int, q as int), target, rz);
    }
    let (ex, x) = rx?;
    let (ey, y) = ry?;
    let (ez, z) = rz?;
    let refs = ex as u64 | ((ey as u64) << 1) | ((ez as u64) << 2);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(refs < 8 && (refs & 1 != 0) == ex && (refs & 2 != 0) == ey
            && (refs & 4 != 0) == ez) by(bit_vector)
            requires refs == ex as u64 | ((ey as u64) << 1) | ((ez as u64) << 2);
    }
    let (out, finish) = if target {
        let (o, r) = token(s, q, end);
        let value = read_word(&s[o..r], true);
        #[cfg(verus_keep_ghost)]
        proof! { matching_field(s@.subrange(o as int, r as int), true, value); }
        (Some(value?.1), r)
    } else {
        (None, q)
    };
    if scan(s, finish, end, Scan::Blank) != end {
        return None;
    }
    let node = RawNode { op, refs, x, y, z };
    #[cfg(verus_keep_ghost)]
    proof! {
        let table = catalogue(names@);
        assert(named(s@.subrange(a as int, b as int), table, op));
        assert(a < b);
        assert(row(s@, p as int, end as int, table, node, out));
        if target {
            assert(refs == 0) by(bit_vector)
                requires refs < 8, refs & 1 == 0, refs & 2 == 0, refs & 4 == 0;
        }
    }
    Some((node, out))
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn readable(s: Seq<u8>, p: int, end: int, table: Seq<Seq<u8>>, target: bool) -> bool {
    exists |n: RawNode, v: Option<u64>| #[trigger] decoded(s, p, end, table, target, n, v)
}

/// Source rows are counted before syntax, goal rows after syntax.
/// The position and line counter include skipped physical source lines.
#[verifier::opaque]
spec fn failure(s: Seq<u8>, table: Seq<Seq<u8>>, target: bool, p: int, i: int, line: int)
    -> Option<InputError>
    decreases s.len() - p,
{
    if p >= s.len() { None } else {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = if target { lf } else { stop(s, p, lf, Scan::Content) };
        if next <= p || next > s.len() || line >= usize::MAX { Some(InputError::Limit) }
        else if !target && stop(s, p, end, Scan::Blank) == end {
            failure(s, table, target, next, i, line + 1)
        } else if !target && i == 4096 {
            Some(InputError::Limit)
        } else if !readable(s, p, end, table, target) {
            Some(InputError::Syntax((line + 1) as usize))
        } else if i == 4096 {
            Some(InputError::Limit)
        } else {
            failure(s, table, target, next, i + 1, line + 1)
        }
    }
}

pub closed spec fn first_error(s: Seq<u8>, table: Seq<Seq<u8>>, target: bool) -> Option<InputError> {
    if s.len() > 524288 { Some(InputError::Limit) }
    else { failure(s, table, target, 0, 0, 0) }
}

spec fn emitted(a: Seq<RawNode>, g: Seq<Observation>, target: bool) -> int {
    if target { g.len() as int } else { a.len() as int }
}

spec fn prefix_for(a: Seq<RawNode>, g: Seq<Observation>, target: bool,
    nodes: Seq<RawNode>, goals: Seq<Observation>) -> bool {
    let i = emitted(a, g, target);
    &&& i <= nodes.len()
    &&& if target { goals.take(i) == g } else { nodes.take(i) == a }
}

/// Quantifying over candidate completions binds the accumulated prefix in
/// both directions without cloning the receiver's buffers at runtime.
spec fn progress(s: Seq<u8>, table: Seq<Seq<u8>>, target: bool, p: int,
    a: Seq<RawNode>, g: Seq<Observation>) -> bool {
    let i = emitted(a, g, target);
    forall |nodes: Seq<RawNode>, goals: Seq<Observation>| nodes.len() == goals.len() ==>
        (#[trigger] remaining(s, table, nodes, goals, target, 0, 0)
            <==> prefix_for(a, g, target, nodes, goals)
                && remaining(s, table, nodes, goals, target, p, i))
}

proof fn advance(s: Seq<u8>, table: Seq<Seq<u8>>, target: bool, p: int, next: int, end: int,
    a: Seq<RawNode>, g: Seq<Observation>, n: RawNode, v: Option<u64>)
    requires
        0 <= p < next <= s.len(),
        next == (if stop(s, p, s.len() as int, Scan::Line) < s.len() {
            stop(s, p, s.len() as int, Scan::Line) + 1
        } else { stop(s, p, s.len() as int, Scan::Line) }),
        end == (if target { stop(s, p, s.len() as int, Scan::Line) }
            else { stop(s, p, stop(s, p, s.len() as int, Scan::Line), Scan::Content) }),
        target || stop(s, p, end, Scan::Blank) != end,
        decoded(s, p, end, table, target, n, v),
        target ==> n.refs == 0,
        progress(s, table, target, p, a, g),
    ensures progress(s, table, target, next,
        if target { a } else { a.push(n) },
        if target { g.push(Observation {op:n.op, x:n.x, y:n.y, z:n.z, out:v.unwrap()}) } else { g }),
{
    let i = emitted(a, g, target);
    let a2 = if target { a } else { a.push(n) };
    let g2 = if target { g.push(Observation {op:n.op, x:n.x, y:n.y, z:n.z, out:v.unwrap()}) } else { g };
    assert forall |nodes: Seq<RawNode>, goals: Seq<Observation>| nodes.len() == goals.len() implies
        (#[trigger] remaining(s, table, nodes, goals, target, 0, 0)
            <==> prefix_for(a2, g2, target, nodes, goals)
                && remaining(s, table, nodes, goals, target, next, i+1)) by {
        reveal(remaining);
        if i < nodes.len() {
            assert(ext_equal(nodes.take(i+1), nodes.take(i).push(nodes[i])));
            assert(ext_equal(goals.take(i+1), goals.take(i).push(goals[i])));
            if remaining(s, table, nodes, goals, target, 0, 0) {
                if target {
                    same_row(s,p,end,table,n,v,goal_node(goals[i]),Some(goals[i].out));
                    assert(g2[i] == goals[i]);
                } else {
                    same_row(s,p,end,table,n,v,nodes[i],None);
                }
            }
            if prefix_for(a2, g2, target, nodes, goals) {
                if target {
                    assert(goals[i] == g2[i]);
                    assert(ext_equal(goals.take(i), g));
                    assert(goal_node(goals[i]) == n);
                } else {
                    assert(nodes.take(i+1)[i] == a2[i]);
                    assert(a2[i] == n);
                    assert(nodes[i] == n);
                    assert(ext_equal(nodes.take(i), a));
                }
            }
        }
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {
spec fn full_file(s: Seq<u8>, table: Seq<Seq<u8>>, target: bool,
    a: Seq<RawNode>, g: Seq<Observation>) -> bool {
    &&& s.len() <= 524288 && emitted(a, g, target) <= 4096
    &&& forall |nodes: Seq<RawNode>, goals: Seq<Observation>| nodes.len() == goals.len() ==>
        (#[trigger] remaining(s, table, nodes, goals, target, 0, 0)
            <==> if target { goals == g } else { nodes == a })
}

proof fn finish_file(s: Seq<u8>, table: Seq<Seq<u8>>, target: bool,
    a: Seq<RawNode>, g: Seq<Observation>)
    requires progress(s, table, target, s.len() as int, a, g),
        s.len() <= 524288, emitted(a,g,target) <= 4096,
    ensures full_file(s, table, target, a, g),
{
    let i = emitted(a,g,target);
    assert forall |nodes: Seq<RawNode>, goals: Seq<Observation>| nodes.len() == goals.len() implies
        (#[trigger] remaining(s, table, nodes, goals, target, 0, 0)
            <==> if target { goals == g } else { nodes == a }) by {
        reveal(remaining);
        if nodes.len() == i {
            assert(ext_equal(nodes.take(i), nodes));
            assert(ext_equal(goals.take(i), goals));
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.err() == first_error(s@, catalogue(names@), target),
        r.is_ok() ==> full_file(s@, catalogue(names@), target, r.unwrap().0@, r.unwrap().1@),
))]
fn read_file(
    s: &[u8], names: &[&[u8]], target: bool,
) -> Result<(Vec<RawNode>, Vec<Observation>), InputError> {
    if s.len() > 524288 {
        return Err(InputError::Limit);
    }
    let mut nodes = Vec::new();
    let mut goals = Vec::new();
    let mut p = 0;
    let mut line = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |a: Seq<RawNode>, g: Seq<Observation>| a.len() == g.len() implies
            prefix_for(nodes@, goals@, target, a, g) by {
            assert(ext_equal(a.take(0), nodes@));
            assert(ext_equal(g.take(0), goals@));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant line <= p <= s.len() <= 524288,
            nodes.len() <= 4096, goals.len() <= 4096,
            progress(s@, catalogue(names@), target, p as int, nodes@, goals@),
            first_error(s@, catalogue(names@), target) ==
                failure(s@, catalogue(names@), target, p as int,
                    emitted(nodes@, goals@, target), line as int),
        decreases s.len() - p,
    ))]
    while p < s.len() {
        line += 1;
        let lf = scan(s, p, s.len(), Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = if target { lf } else { scan(s, p, lf, Scan::Content) };
        #[cfg(verus_keep_ghost)]
        proof! { reveal(failure); }
        if !target && scan(s, p, end, Scan::Blank) == end {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(remaining);
                assert(progress(s@, catalogue(names@), target, next as int, nodes@, goals@));
            }
        } else {
            if !target && nodes.len() == 4096 {
                return Err(InputError::Limit);
            }
            let Some((n, v)) = read_row(s, p, end, names, target) else {
                return Err(InputError::Syntax(line));
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(decoded(s@, p as int, end as int, catalogue(names@), target, n, v));
                assert(readable(s@, p as int, end as int, catalogue(names@), target));
                let ix = emitted(nodes@, goals@, target);
                let table = catalogue(names@);
                assert(first_error(s@, table, target) == if ix == 4096 {
                    Some(InputError::Limit)
                } else {
                    failure(s@, table, target, next as int, ix + 1, line as int)
                });
                advance(s@, catalogue(names@), target, p as int, next as int, end as int,
                    nodes@, goals@, n, v);
            }
            if target {
                if goals.len() == 4096 {
                    return Err(InputError::Limit);
                }
                goals.push(Observation { op:n.op, x:n.x, y:n.y, z:n.z, out:v.unwrap() });
            } else {
                nodes.push(n);
            }
        }
        p = next;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(failure);
        finish_file(s@, catalogue(names@), target, nodes@, goals@);
    }
    Ok((nodes, goals))
}

#[cfg(verus_keep_ghost)]
verus! {

proof fn readable_suffix(s: Seq<u8>, table: Seq<Seq<u8>>, target: bool, p: int, i: int, line: int,
    nodes: Seq<RawNode>, goals: Seq<Observation>)
    requires
        0 <= line <= p <= s.len() <= 524288, 0 <= i <= nodes.len() == goals.len() <= 4096,
        remaining(s, table, nodes, goals, target, p, i),
    ensures failure(s, table, target, p, i, line) == None,
    decreases s.len() - p,
{
    reveal(remaining);
    reveal(failure);
    if p < s.len() {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = if target { lf } else { stop(s, p, lf, Scan::Content) };
        let skip = !target && stop(s, p, end, Scan::Blank) == end;
        if !skip {
            if target {
                assert(decoded(s, p, end, table, true, goal_node(goals[i]), Some(goals[i].out)));
            } else {
                assert(decoded(s, p, end, table, false, nodes[i], None));
            }
            assert(readable(s, p, end, table, target));
        }
        readable_suffix(s, table, target, next, if skip { i } else { i+1 }, line+1, nodes, goals);
    }
}

pub open spec fn input_error(source: Seq<u8>, expected: Seq<u8>, table: Seq<Seq<u8>>)
    -> Option<(bool, InputError)> {
    match first_error(source, table, false) {
        Some(e) => Some((false, e)),
        None => match first_error(expected, table, true) {
            Some(e) => Some((true, e)),
            None => None,
        }
    }
}

/// Any pair admitted by the existing byte relation is readable.
pub proof fn inputs_readable(source: Seq<u8>, expected: Seq<u8>, table: Seq<Seq<u8>>,
    nodes: Seq<RawNode>, goals: Seq<Observation>)
    requires inputs(source, expected, nodes, goals, table),
    ensures input_error(source, expected, table) == None,
{
    readable_suffix(source, table, false, 0, 0, 0, nodes, goals);
    readable_suffix(expected, table, true, 0, 0, 0, nodes, goals);
}

} // verus!

/// Syntax only. The receiver reports empty programs and length mismatches
/// after both files parse. A true error flag designates the goal file.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.err() == input_error(source@, expected@, catalogue(names@)),
        r.is_ok() ==> ({
            let (nodes, goals) = r.unwrap();
            &&& nodes.len() <= 4096 && goals.len() <= 4096
            &&& (inputs(source@, expected@, nodes@, goals@, catalogue(names@))
                <==> 0 < nodes.len() == goals.len())
            &&& forall |a: Seq<RawNode>, g: Seq<Observation>|
                #[trigger] inputs(source@, expected@, a, g, catalogue(names@))
                    ==> nodes@ == a && goals@ == g
        }),
))]
pub fn read_inputs(source: &[u8], expected: &[u8], names: &[&[u8]])
    -> Result<(Vec<RawNode>, Vec<Observation>), (bool, InputError)>
{
    let nodes = match read_file(source, names, false) {
        Ok((a, _)) => a,
        Err(e) => return Err((false, e)),
    };
    let goals = match read_file(expected, names, true) {
        Ok((_, g)) => g,
        Err(e) => return Err((true, e)),
    };
    Ok((nodes, goals))
}

/// Bind the exact input bytes to the projected values used for checking
/// Rust. UTF-8 validation, the opcode catalogue and K5 remain independent.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == inputs(source@, expected@, nodes@, goals@, catalogue(names@)),
))]
pub fn bind_inputs(
    source: &[u8], expected: &[u8], nodes: &[RawNode], goals: &[Observation], names: &[&[u8]],
) -> bool {
    source.len() <= 524288 && expected.len() <= 524288
        && !nodes.is_empty() && nodes.len() <= 4096 && nodes.len() == goals.len()
        && check_file(source, names, nodes, goals, false)
        && check_file(expected, names, nodes, goals, true)
}

#[cfg(verus_keep_ghost)]
verus! {

// The VM records one-based physical lines even though references count only
// statements. Blank and comment lines advance just the physical counter.
#[verifier::opaque]
pub(crate) closed spec fn lines(s: Seq<u8>, cells: Seq<u64>, p: int, i: int, line: int) -> bool
    decreases s.len() - p,
{
    if p >= s.len() { p == s.len() && 11*i == cells.len() }
    else {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = stop(s, p, lf, Scan::Content);
        let skip = stop(s, p, end, Scan::Blank) == end;
        &&& p < next <= s.len()
        &&& skip || (0 <= 11*i && 11*i+10 < cells.len() && cells[11*i+10] == line+1)
        &&& lines(s, cells, next, if skip { i } else { i+1 }, line+1)
    }
}

// Expose one physical source line to the VM dispatch proof. Keep the
// recursive definition and byte grammar here with the independent reader.
pub(crate) proof fn advance_line(s:Seq<u8>,cells:Seq<u64>,p:int,i:int,line:int)
    requires lines(s,cells,p,i,line),
    ensures if p >= s.len() { p == s.len() && 11*i == cells.len() }
    else {
        let lf = stop(s,p,s.len() as int,Scan::Line);
        let next = if lf < s.len() { lf+1 } else { lf };
        let end = stop(s,p,lf,Scan::Content);
        let skip = stop(s,p,end,Scan::Blank) == end;
        &&& p < next <= s.len()
        &&& !skip ==> 0 <= 11*i && 11*i+10 < cells.len() && cells[11*i+10] == line+1
        &&& lines(s,cells,next,if skip {i} else {i+1},line+1)
    },
{
    reveal(lines);
}

pub open spec fn packed_row(
    cells: Seq<u64>, i: int, n: RawNode, g: Observation, v: crate::Layout,
) -> bool {
    let b = 11*i;
    &&& 0 <= b && b+11 <= cells.len()
    &&& cells[b] == n.op && cells[b+1] == n.refs
    &&& cells[b+2] == n.x && cells[b+3] == n.y && cells[b+4] == n.z
    &&& cells[b+5] == g.x && cells[b+6] == g.y && cells[b+7] == g.z
    &&& cells[b+8] == g.out && cells[b+9] == crate::front_guard::view_word(Some(v))
}

/// Source semantics independent of the parser's heap and write trace.
pub closed spec fn source_graph(
    s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Observation>, views: Seq<crate::Layout>,
) -> bool {
    &&& s.len() <= 524288
    &&& remaining(s, crate::business_verdict::names(), nodes, obs, false, 0, 0)
    &&& crate::business_graph::closed(nodes, obs)
    &&& views.len() == nodes.len() && crate::business_graph::view_prefix(nodes, views)
}

// Only physical lines increment on blank or comment-only input. As in
// remaining, a last line without LF ends at s.len().
// Return the physical line number and the half-open range before the first comment.
spec fn source_line(s: Seq<u8>, p: int, i: int, line: int, k: int) -> (u64, int, int)
    decreases s.len() - p,
{
    if p >= s.len() { (0, 0, 0) }
    else {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = stop(s, p, lf, Scan::Content);
        let skip = stop(s, p, end, Scan::Blank) == end;
        if !skip && i == k { ((line + 1) as u64, p, end) }
        else if p < next <= s.len() { source_line(s, next, if skip { i } else { i+1 }, line+1, k) }
        else { (0, 0, 0) }
    }
}

pub closed spec fn source_table(
    s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Observation>, views: Seq<crate::Layout>,
) -> Seq<u64> {
    Seq::new(11 * nodes.len(), |j: int| {
        let i = j / 11;
        let n = nodes[i];
        let g = obs[i];
        match (j % 11) as u8 {
            0 => n.op, 1 => n.refs, 2 => n.x, 3 => n.y, 4 => n.z,
            5 => g.x, 6 => g.y, 7 => g.z, 8 => g.out,
            9 => crate::front_guard::view_word(Some(views[i])),
            _ => source_line(s, 0, 0, 0, i).0,
        }
    })
}

proof fn source_lines(s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    cells: Seq<u64>, p: int, i: int, line: int)
    requires 0 <= line <= p <= s.len() <= 524288, 0 <= i <= nodes.len(),
        remaining(s, crate::business_verdict::names(), nodes, obs, false, p, i),
        cells.len() == 11*nodes.len(),
        forall |k: int| i <= k < nodes.len() ==>
            (#[trigger] cells[11*k+10]) == source_line(s, p, i, line, k).0,
    ensures lines(s, cells, p, i, line),
    decreases s.len() - p,
{
    reveal(lines);
    reveal(remaining);
    if p < s.len() {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = stop(s, p, lf, Scan::Content);
        let skip = stop(s, p, end, Scan::Blank) == end;
        let j = if skip { i } else { i+1 };
        if !skip { assert(cells[11*i+10] == line+1) by { reveal(source_line); } }
        assert forall |k: int| j <= k < nodes.len() implies
            (#[trigger] cells[11*k+10]) == source_line(s, next, j, line+1, k).0 by {
            reveal(source_line);
        }
        source_lines(s, nodes, obs, cells, next, j, line+1);
    }
}

pub closed spec fn bound_rows(
    s: Seq<u8>, cells: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    views: Seq<crate::Layout>,
) -> bool {
    &&& source_graph(s, nodes, obs, views)
    &&& cells.len() == 11*nodes.len() && lines(s, cells, 0, 0, 0)
    &&& forall |i:int| 0 <= i < nodes.len() ==>
        #[trigger] packed_row(cells, i, nodes[i], obs[i], views[i])
}

#[verifier::spinoff_prover]
proof fn source_table_line_values(s: Seq<u8>, nodes: Seq<RawNode>,
    obs: Seq<Observation>, views: Seq<crate::Layout>, c: Seq<u64>)
    requires source_graph(s, nodes, obs, views), c == source_table(s, nodes, obs, views),
        c.len() == 11*nodes.len(),
    ensures forall |i: int| 0 <= i < nodes.len() ==>
        (#[trigger] c[11*i+10]) == source_line(s, 0, 0, 0, i).0,
{
    assert forall |i: int| 0 <= i < nodes.len() implies
        (#[trigger] c[11*i+10]) == source_line(s, 0, 0, 0, i).0 by {}
}

#[verifier::spinoff_prover]
proof fn source_table_rows(s: Seq<u8>, nodes: Seq<RawNode>,
    obs: Seq<Observation>, views: Seq<crate::Layout>, c: Seq<u64>)
    requires source_graph(s, nodes, obs, views), c == source_table(s, nodes, obs, views),
        c.len() == 11*nodes.len(),
    ensures forall |i: int| 0 <= i < nodes.len() ==>
        #[trigger] packed_row(c, i, nodes[i], obs[i], views[i]),
{
    assert forall |i: int| 0 <= i < nodes.len() implies
        #[trigger] packed_row(c, i, nodes[i], obs[i], views[i]) by {}
}

#[verifier::spinoff_prover]
pub(crate) proof fn source_table_bound(s: Seq<u8>, nodes: Seq<RawNode>,
    obs: Seq<Observation>, views: Seq<crate::Layout>)
    requires source_graph(s, nodes, obs, views),
    ensures bound_rows(s, source_table(s, nodes, obs, views), nodes, obs, views),
{
    let c = source_table(s, nodes, obs, views);
    source_table_line_values(s, nodes, obs, views, c);
    source_lines(s, nodes, obs, c, 0, 0, 0);
    source_table_rows(s, nodes, obs, views, c);
}

/// A physical row table admits a binding only if it matches the original source.
pub closed spec fn binding(s: Seq<u8>, c: Seq<u64>) -> bool {
    exists |n: Seq<RawNode>, g: Seq<Observation>, v: Seq<crate::Layout>|
        #[trigger] bound_rows(s, c, n, g, v)
}

pub closed spec fn projection(s: Seq<u8>, c: Seq<u64>) ->
    (Seq<RawNode>, Seq<Observation>, Seq<crate::Layout>) {
    choose |n: Seq<RawNode>, g: Seq<Observation>, v: Seq<crate::Layout>|
        #[trigger] bound_rows(s, c, n, g, v)
}

pub(crate) proof fn project_bound(s: Seq<u8>, c: Seq<u64>)
    requires binding(s, c),
    ensures ({
        let (n, g, v) = projection(s, c);
        bound_rows(s, c, n, g, v)
    }),
{}

// The operation belongs to both projections. The raw operands retain the
// original wiring even when two earlier rows have equal outputs.
spec fn unpack(c: Seq<u64>, i: int) -> (RawNode, Observation) {
    let b = 11*i;
    (RawNode { op: c[b], refs: c[b+1], x: c[b+2], y: c[b+3], z: c[b+4] },
     Observation { op: c[b], x: c[b+5], y: c[b+6], z: c[b+7], out: c[b+8] })
}

proof fn project_data(s: Seq<u8>, c: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Observation>)
    requires binding(s, c), c.len() == 11*nodes.len(), nodes.len() == obs.len(),
        forall |i: int| 0 <= i < nodes.len() ==>
            ((#[trigger] nodes[i]), obs[i]) == unpack(c, i),
    ensures nodes == projection(s, c).0, obs == projection(s, c).1,
{
    project_bound(s, c);
    let (n, g, v) = projection(s, c);
    assert forall |i: int| #![trigger n[i]] #![trigger g[i]]
        0 <= i < nodes.len() implies n[i] == nodes[i] && g[i] == obs[i] by {
        bound_row(s, c, n, g, v, i);
    }
    assert(nodes =~= n);
    assert(obs =~= g);
}

pub proof fn project_unique(s: Seq<u8>, c: Seq<u64>, nodes: Seq<RawNode>,
    obs: Seq<Observation>, views: Seq<crate::Layout>)
    requires bound_rows(s, c, nodes, obs, views),
    ensures binding(s, c), projection(s, c) == (nodes, obs, views),
{
    assert forall |i: int| 0 <= i < nodes.len() implies
        ((#[trigger] nodes[i]), obs[i]) == unpack(c, i) by {
        bound_row(s, c, nodes, obs, views, i);
    }
    project_data(s, c, nodes, obs);
    project_bound(s, c);
    let v = projection(s, c).2;
    crate::business_graph::view_prefixes_agree(nodes, views, v, nodes.len() as int);
    assert(views =~= v);
}

/// A receiver supplies its own goal file. The source half is already
/// available from the packed rows of this run.
pub closed spec fn matches_target(expected:Seq<u8>,nodes:Seq<RawNode>,goals:Seq<Observation>) -> bool {
    expected.len() <= 524288
        && remaining(expected,crate::business_verdict::names(),nodes,goals,true,0,0)
}

// Use an independent source/goal pair to discharge the source premise of
// ordinary_save_rust. A source graph alone does not validate the goal file.
pub proof fn source_graph_inputs(s: Seq<u8>, expected: Seq<u8>, nodes: Seq<RawNode>,
    obs: Seq<Observation>, views: Seq<crate::Layout>)
    requires crate::business_graph::closed(nodes, obs),
        views.len() == nodes.len(), crate::business_graph::view_prefix(nodes, views),
    ensures inputs(s, expected, nodes, obs, crate::business_verdict::names())
        <==> source_graph(s, nodes, obs, views) && matches_target(expected, nodes, obs),
{}

pub(crate) proof fn bound_graph(source:Seq<u8>,cells:Seq<u64>,nodes:Seq<RawNode>,
    goals:Seq<Observation>,views:Seq<crate::Layout>)
    requires bound_rows(source,cells,nodes,goals,views),
    ensures crate::business_graph::closed(nodes,goals),
        views.len() == nodes.len(), crate::business_graph::view_prefix(nodes,views),
        forall |expected:Seq<u8>| #[trigger] matches_target(expected,nodes,goals)
            ==> inputs(source,expected,nodes,goals,crate::business_verdict::names()),
{
    assert forall |expected: Seq<u8>| #[trigger] matches_target(expected,nodes,goals)
        implies inputs(source,expected,nodes,goals,crate::business_verdict::names()) by {
        source_graph_inputs(source, expected, nodes, goals, views);
    }
}

pub(crate) proof fn bound_lines(s:Seq<u8>, cells:Seq<u64>, nodes:Seq<RawNode>,
    obs:Seq<Observation>, views:Seq<crate::Layout>)
    requires bound_rows(s,cells,nodes,obs,views),
    ensures s.len() <= 524288, lines(s,cells,0,0,0), cells.len() == 11*nodes.len(),
{}

pub proof fn bound_row(
    s: Seq<u8>, cells: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    views: Seq<crate::Layout>, i: int,
)
    requires bound_rows(s, cells, nodes, obs, views), 0 <= i < nodes.len(),
    ensures crate::business_graph::closed(nodes, obs), views.len() == nodes.len(),
        cells.len() == 11*nodes.len(), nodes[i].op == obs[i].op,
        packed_row(cells, i, nodes[i], obs[i], views[i]),
{
    assert(crate::business_graph::closed_row(nodes, obs, i));
}

// A literal is accepted in any slot. Keeping just one reference also
// removes the pair check, so only the forward implication holds.
pub(crate) proof fn bound_slots(
    s: Seq<u8>, cells: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    views: Seq<crate::Layout>, k: int,
)
    requires bound_rows(s, cells, nodes, obs, views), 0 <= k < nodes.len(),
    ensures ({
        let n = nodes[k];
        let x = operand_view(n.refs, 0, n.x, views, k);
        let y = operand_view(n.refs, 1, n.y, views, k);
        let z = operand_view(n.refs, 2, n.z, views, k);
        &&& x is Ok && y is Ok && z is Ok
        &&& crate::layout_spec(n.op, x.unwrap(), y.unwrap(), z.unwrap()) == Ok(views[k])
        &&& crate::layout_spec(n.op, x.unwrap(), None, None).is_ok()
        &&& crate::layout_spec(n.op, None, y.unwrap(), None).is_ok()
        &&& crate::layout_spec(n.op, None, None, z.unwrap()).is_ok()
    }),
{
    assert(crate::business_graph::row_view(nodes[k], views, k) == Ok(views[k]));
    reveal(crate::layout_spec);
}

// Follow exactly the skipped and occupied lines consumed by remaining.
// Only an occupied line advances the logical row index.
proof fn source_row(
    s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Observation>, p: int, i: int, line: int, k: int,
)
    requires 0 <= i <= k < nodes.len(),
        remaining(s, crate::business_verdict::names(), nodes, obs, false, p, i),
    ensures ({
        let (_, start, end) = source_line(s, p, i, line, k);
        row(s, start, end, crate::business_verdict::names(), nodes[k], None)
    }),
    decreases s.len() - p,
{
    reveal(remaining);
    let lf = stop(s, p, s.len() as int, Scan::Line);
    let next = if lf < s.len() { lf+1 } else { lf };
    let end = stop(s, p, lf, Scan::Content);
    let skip = stop(s, p, end, Scan::Blank) == end;
    if skip || i < k {
        source_row(s, nodes, obs, next, if skip { i } else { i+1 }, line+1, k);
    }
}

// A mnemonic is field zero of the same logical row as its three operands.
pub(crate) closed spec fn operation_text(s:Seq<u8>,k:int) -> Seq<u8> {
    let (_,p,end) = source_line(s,0,0,0,k);
    let (a,b) = field(s,p,end);
    s.subrange(a,b)
}

pub(crate) proof fn bound_name(s:Seq<u8>,cells:Seq<u64>,nodes:Seq<RawNode>,
    obs:Seq<Observation>,views:Seq<crate::Layout>,k:int)
    requires bound_rows(s,cells,nodes,obs,views),0 <= k < nodes.len(),
    ensures named(operation_text(s,k),crate::business_verdict::names(),nodes[k].op),
{
    source_row(s,nodes,obs,0,0,0,k);
    let op = nodes[k].op;
    mnemonic_at(op as int-1);
    assert(operation_text(s,k) == NAMES@[op as int-1].spec_bytes());
    assert(operation_text(s,k).len() > 0);
}

// Moving over a blank physical line does not consume a logical row. All
// later source positions must agree with the original scan from byte zero.
pub(crate) closed spec fn line_cursor(s:Seq<u8>,p:int,k:int,n:int) -> bool {
    forall |h:int| k <= h ==> #[trigger] source_line(s,p,k,n,h) == source_line(s,0,0,0,h)
}

pub(crate) proof fn line_cursor_start(s:Seq<u8>)
    ensures line_cursor(s,0,0,0),
{}

pub(crate) proof fn line_cursor_step(s:Seq<u8>,p:int,k:int,n:int)
    requires line_cursor(s,p,k,n),0 <= p < s.len(), ({
        let lf = stop(s,p,s.len() as int,Scan::Line);
        p < (if lf < s.len() {lf+1} else {lf}) <= s.len()
    }),
    ensures ({
        let lf = stop(s,p,s.len() as int,Scan::Line);
        let next = if lf < s.len() {lf+1} else {lf};
        let end = stop(s,p,lf,Scan::Content);
        let skip = stop(s,p,end,Scan::Blank) == end;
        &&& line_cursor(s,next,if skip {k} else {k+1},n+1)
        &&& !skip ==> operation_text(s,k) == s.subrange(field(s,p,end).0,field(s,p,end).1)
        &&& !skip ==> forall |j:int| 0 <= j < 3 ==> {
            let (a,b) = crate::front_guard::field_at(s,p,end,(j+1) as nat);
            #[trigger] operand_text(s,k,j) == s.subrange(a,b)
        }
    }),
{
    let lf = stop(s,p,s.len() as int,Scan::Line);
    let next = if lf < s.len() {lf+1} else {lf};
    let end = stop(s,p,lf,Scan::Content);
    let skip = stop(s,p,end,Scan::Blank) == end;
    let r = if skip {k} else {k+1};
    assert forall |h:int| r <= h implies
        #[trigger] source_line(s,next,r,n+1,h) == source_line(s,0,0,0,h) by {
        assert(source_line(s,p,k,n,h) == source_line(s,0,0,0,h));
    }
    if !skip {
        assert(source_line(s,0,0,0,k) == source_line(s,p,k,n,k));
    }
}

/// Operand zero follows the instruction name. Keep the original reference
/// and radix prefixes in the returned slice.
pub(crate) closed spec fn operand_text(s: Seq<u8>, k: int, n: int) -> Seq<u8> {
    let (_, p, end) = source_line(s, 0, 0, 0, k);
    let (a, b) = crate::front_guard::field_at(s, p, end, (n+1) as nat);
    s.subrange(a, b)
}

pub(crate) proof fn bound_operand(
    s: Seq<u8>, cells: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    views: Seq<crate::Layout>, k: int, n: int,
)
    requires bound_rows(s, cells, nodes, obs, views), 0 <= k < nodes.len(), 0 <= n < 3,
    ensures ({
        let w = operand_text(s, k, n);
        let (edge, start, base) = crate::operand_prefix(w);
        &&& edge == reference_at(nodes[k].refs, n)
        &&& crate::number_valid(w, start, base)
        &&& crate::numeral(w, start as int, w.len() as int, base) == cells[11*k+2+n]
    }),
{
    source_row(s, nodes, obs, 0, 0, 0, k);
    bound_row(s, cells, nodes, obs, views, k);
    reveal_with_fuel(crate::front_guard::field_at, 4);
    assert(n == 0 || n == 1 || n == 2);
}

/// One operand word of the source, in the grammar that check_row reads.
pub(crate) open spec fn source_word(word: Seq<u8>, edge: bool, value: u64) -> bool {
    let (reference, start, radix) = crate::operand_prefix(word);
    &&& reference == edge && crate::number_valid(word, start, radix)
    &&& crate::numeral(word, start as int, word.len() as int, radix) == value
}

/// The source from byte p on spells the nodes from i on.
pub(crate) closed spec fn source_rows(s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Observation>, p: int, i: int)
    -> bool {
    remaining(s, crate::business_verdict::names(), nodes, obs, false, p, i)
}

/// The conditions of bound_rows on the text. The cells are left out, so
/// nothing here speaks about a run of the compiler.
pub(crate) open spec fn legal_source(s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    views: Seq<crate::Layout>) -> bool {
    &&& s.len() <= 524288 && source_rows(s, nodes, obs, 0, 0)
    &&& crate::business_graph::closed(nodes, obs)
    &&& views.len() == nodes.len() && crate::business_graph::view_prefix(nodes, views)
}

/// With the packed rows and their lines this is bound_rows again.
pub(crate) proof fn bound_source(s: Seq<u8>, cells: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    views: Seq<crate::Layout>)
    ensures bound_rows(s, cells, nodes, obs, views) == (legal_source(s, nodes, obs, views)
        && cells.len() == 11*nodes.len() && lines(s, cells, 0, 0, 0)
        && forall |i:int| 0 <= i < nodes.len() ==>
            #[trigger] packed_row(cells, i, nodes[i], obs[i], views[i])),
{
}

/// One line of the source: blank or comment, or the four fields of a row.
pub(crate) proof fn next_source_row(s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Observation>, p: int, i: int)
    requires source_rows(s, nodes, obs, p, i),
    ensures if p >= s.len() { p == s.len() && i == nodes.len() } else {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = stop(s, p, lf, Scan::Content);
        let a = field(s, p, end);
        let x = field(s, a.1, end);
        let y = field(s, x.1, end);
        let z = field(s, y.1, end);
        let n = nodes[i];
        &&& p < next <= s.len()
        &&& if a.0 == end { a.1 == end && source_rows(s, nodes, obs, next, i) } else {
            &&& 0 <= i < nodes.len() && a.0 < a.1 && n.refs < 8 && 1 <= n.op <= 33
            &&& s.subrange(a.0, a.1) == crate::business_verdict::names()[n.op - 1]
            &&& forall |k: int| 0 <= k < n.op - 1 ==>
                s.subrange(a.0, a.1) != #[trigger] crate::business_verdict::names()[k]
            &&& source_word(s.subrange(x.0, x.1), reference_at(n.refs, 0), n.x)
            &&& source_word(s.subrange(y.0, y.1), reference_at(n.refs, 1), n.y)
            &&& source_word(s.subrange(z.0, z.1), reference_at(n.refs, 2), n.z)
            &&& field(s, z.1, end) == (end, end)
            &&& source_rows(s, nodes, obs, next, i + 1)
        }
    },
{
    reveal(remaining);
}

/// The opposite direction of advance_line.
pub(crate) proof fn extend_line(s: Seq<u8>, cells: Seq<u64>, p: int, i: int, line: int)
    requires if p >= s.len() { p == s.len() && 11*i == cells.len() } else {
        let lf = stop(s, p, s.len() as int, Scan::Line);
        let next = if lf < s.len() { lf + 1 } else { lf };
        let end = stop(s, p, lf, Scan::Content);
        let skip = stop(s, p, end, Scan::Blank) == end;
        &&& p < next <= s.len()
        &&& skip || (0 <= 11*i && 11*i+10 < cells.len() && cells[11*i+10] == line+1)
        &&& lines(s, cells, next, if skip { i } else { i + 1 }, line + 1)
    },
    ensures lines(s, cells, p, i, line),
{
    reveal(lines);
}

// A separately accepted source/goal pair cannot select a different graph,
// even when two source rows evaluate to the same word.
pub proof fn same_source_graph(
    s: Seq<u8>, cells: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Observation>,
    views: Seq<crate::Layout>, expected: Seq<u8>, other: Seq<RawNode>, goals: Seq<Observation>,
)
    requires bound_rows(s, cells, nodes, obs, views),
        inputs(s, expected, other, goals, crate::business_verdict::names()),
    ensures nodes == other, matches_target(expected, nodes, goals),
{
    same_remaining(s, crate::business_verdict::names(), nodes, obs, other, goals, false, 0, 0);
    vstd::assert_seqs_equal!(nodes, other);
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires s.len() <= 524288, cells.len() <= 45056,
    ensures ok == lines(s@, cells@, 0, 0, 0),
))]
fn check_lines(s: &[u8], cells: &[u64]) -> bool {
    let mut p = 0usize;
    let mut i = 0usize;
    let mut line = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant line <= p <= s.len() <= 524288, 11*i <= cells.len() <= 45056,
            lines(s@, cells@, 0, 0, 0) == lines(s@, cells@, p as int, i as int, line as int),
        decreases s.len() - p,
    ))]
    while p < s.len() {
        let lf = scan(s, p, s.len(), Scan::Line);
        let end = scan(s, p, lf, Scan::Content);
        #[cfg(verus_keep_ghost)]
        proof! { reveal(lines); }
        line += 1;
        if scan(s, p, end, Scan::Blank) != end {
            if 11*i+10 >= cells.len() || cells[11*i+10] != line as u64 {
                return false;
            }
            i += 1;
        }
        p = if lf < s.len() { lf+1 } else { lf };
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(lines); }
    11*i == cells.len()
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (tag == crate::front_guard::view_word(Some(v))),
))]
pub(crate) fn check_view(tag: u64, v: crate::Layout) -> bool {
    tag == match v {
        crate::Layout::Word => 0,
        crate::Layout::Matrix => 1,
        crate::Layout::Board => 2,
        crate::Layout::Cell => 3,
        crate::Layout::Prime => 4,
        crate::Layout::Bool => 5,
        crate::Layout::Signed => 6,
        crate::Layout::Slots => 7,
    }
}

/// Check the original source against the VM table, including physical line
/// numbers. The table supplies the untrusted inputs and outputs of each row.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() <==> binding(source@, cells@),
        r.is_some() ==> r.unwrap()@ == projection(source@, cells@).2,
))]
pub fn bind_parsed_rows(source: &[u8], cells: &[u64]) -> Option<Vec<crate::Layout>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        if binding(source@, cells@) { project_bound(source@, cells@); }
    }
    if source.len() > 524288 || cells.is_empty() || cells.len() > 45056 || cells.len() % 11 != 0 {
        return None;
    }
    let count = cells.len() / 11;
    let mut nodes = Vec::with_capacity(count);
    let mut obs = Vec::with_capacity(count);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= count <= 4096, cells.len() == 11*count,
            nodes.len() == i, obs.len() == i,
            forall |j: int| 0 <= j < i ==>
                ((#[trigger] nodes@[j]), obs@[j]) == unpack(cells@, j),
        decreases count - i,
    ))]
    while i < count {
        let b = 11*i;
        let op = cells[b];
        nodes.push(RawNode { op, refs: cells[b+1], x: cells[b+2], y: cells[b+3], z: cells[b+4] });
        obs.push(Observation { op, x: cells[b+5], y: cells[b+6], z: cells[b+7], out: cells[b+8] });
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if binding(source@, cells@) {
            project_data(source@, cells@, nodes@, obs@);
        }
    }
    let names = crate::business_verdict::receiver_labels();
    if !check_file(source, &names, &nodes, &obs, false) || !check_lines(source, cells)
        || crate::business_graph::check_observations(&nodes, &obs).is_err() {
        return None;
    }
    let views = match crate::business_graph::graph_views(&nodes) {
        Ok(v) => v,
        Err(_error) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                if binding(source@, cells@) {
                    crate::business_graph::valid_views_exclude_error(nodes@, projection(source@, cells@).2, _error);
                }
            }
            return None;
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if binding(source@, cells@) {
            let v = projection(source@, cells@).2;
            crate::business_graph::view_prefixes_agree(nodes@, views@, v, count as int);
            assert(ext_equal(views@, v));
        }
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= count <= 4096, cells.len() == 11*count,
            nodes.len() == count, obs.len() == count, views.len() == count,
            forall |k: int| 0 <= k < count ==>
                ((#[trigger] nodes@[k]), obs@[k]) == unpack(cells@, k),
            forall |k: int| 0 <= k < j ==>
                #[trigger] packed_row(cells@, k, nodes@[k], obs@[k], views@[k]),
            binding(source@, cells@) ==> bound_rows(source@, cells@, nodes@, obs@, views@),
        decreases count - j,
    ))]
    while j < count {
        if !check_view(cells[11*j+9], views[j]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if binding(source@, cells@) {
                    bound_row(source@, cells@, nodes@, obs@, views@, j as int);
                }
            }
            return None;
        }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { project_unique(source@, cells@, nodes@, obs@, views@); }
    Some(views)
}
