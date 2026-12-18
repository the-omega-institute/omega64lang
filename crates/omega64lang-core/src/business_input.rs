//! Check both receiver-selected byte strings against the exact graph used by
//! the language proof. The audit also obtains these rows from the pinned parser.

use crate::audit_rules::first_difference;
use crate::business_graph::{Observation, RawNode, reference_slot};
#[cfg(verus_keep_ghost)]
use crate::business_graph::reference_at;
#[cfg(verus_keep_ghost)]
use crate::business_render::catalogue;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
enum Scan {
    Line,
    Content,
    Blank,
    Word,
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn continues(b: u8, mode: Scan) -> bool {
    let blank = b == 9 || b == 12 || b == 13 || b == 32;
    match mode {
        Scan::Line => b != 10,
        Scan::Content => b != 35,
        Scan::Blank => blank,
        Scan::Word => !blank,
    }
}

/// First byte that is outside this run, or the exclusive end.
spec fn stop(s: Seq<u8>, p: int, end: int, mode: Scan) -> int
    decreases end - p,
{
    if p >= end || !continues(s[p], mode) { p }
    else { stop(s, p + 1, end, mode) }
}

spec fn field(s: Seq<u8>, p: int, end: int) -> (int, int) {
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
