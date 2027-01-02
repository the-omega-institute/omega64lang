//! Byte projection of the verified runtime and host comparison of the row guard.

use crate::audit_rules::{first_difference, single_annotation};
use crate::business_render::append;
#[cfg(not(verus_keep_ghost))]
use alloc::string::String;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

const START: [u8; 34] = *b"// Generated runtime starts here.\n";
const END: [u8; 29] = *b"// End of generated runtime.\n";
const HEADER: [u8; 68] = *b"#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]\n";
const CONTRACT: [u8; 40] = *b"#[cfg_attr(verus_keep_ghost, verus_spec(";
const CONTRACT_END: [u8; 3] = *b"))]";
const GHOST: [u8; 24] = *b"#[cfg(verus_keep_ghost)]";
const PRINT_GUARD: [u8; 29] = *b"#[cfg(not(verus_keep_ghost))]";
const ROW: [u8; 82] =
    *b"fn m_row(label:&str,mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,mut r4:u64,)->u64{";
const PROOF: [u8; 8] = *b"proof! {";
const PROOF_MARK: [u8; 6] = *b"proof!";
const PRINT: [u8; 74] =
    *b"{let a=s0;let b=s1;let c=s2;let d=s3;println!(\"{label} {a} {b} {c} {d}\");}";
const GATE_HEAD: [u8; 12] = *b"fn row_gate(";
const GATE_BODY: [u8; 10] = *b" -> u64 {\n";
const GATE_END: [u8; 5] = *b"\ns0}\n";
const ROW_HEAD: [u8; 9] = *b"fn m_row(";
const SELF_NUMERIC_END: [u8; 10] = *b"\nfn m_row(";
const ROW_BODY: [u8; 8] = *b")->u64{\n";
const ROW_ASSERTION: [u8; 52] = *b"\nlet a=s0;let b=s1;assert!(a!=0,\"row {b} {label}\");\n";
const RUN_OPEN: [u8; 26] = *b"\n// Begin run constructor\n";
const RUN_CLOSE: [u8; 23] = *b"// End run constructor\n";
const RUN_REOPEN: [u8; 24] = *b"// Begin run constructor";
pub const RUN_CONSTRUCTOR_HEAD: &str =
    "fn start_machine()->H{\nlet mut heap=Vec::new();\nheap.push(Vec::new());\nH{\n";
pub const RUN_CONSTRUCTOR_TAIL: &str = "fault: 0,\n}\n}\n";
pub const RUN_HEAD: &str = "}\nfn run(entry:fn(&mut H)){\nlet mut h=H{\n";
pub const RUN_TAIL: &str = "};\nh.launch(entry);\n}\n";
pub const INVALID_RUN_FIELDS: &str = "invalid runtime host call projection";
const RUN_FIELDS: [(&str, &str); 6] = [
    ("stack: Vec::new(),", "stack: vec![],\n"),
    ("heap: heap,", "heap: vec![vec![]],\n"),
    ("bytes: [Vec::new(),Vec::new()],", "bytes: [vec![],vec![]],\n"),
    ("pending: Vec::new(),", "args: vec![],\ninput: String::new(),\npending: vec![],\n"),
    ("name: Vec::new(),", "name: String::new(),\nkeys: vec![],\n"),
    ("files: ReplayOutputs{rust:None,nodes:None},",
        "files: Default::default(),\ndest: Default::default(),\nstage: Default::default(),\nio: Ok(()),\n"),
];

enum Emission {
    Omit,
    Copy(usize, usize),
    Print,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn marker_at(source: Seq<u8>, marker: Seq<u8>, at: int, limit: int) -> bool {
    &&& 0 <= at
    &&& at + marker.len() <= limit <= source.len()
    &&& source.subrange(at, at + marker.len()) == marker
}

spec fn first_marker_at(
    source: Seq<u8>, marker: Seq<u8>, start: int, limit: int, at: int,
) -> bool {
    &&& start <= at
    &&& marker_at(source, marker, at, limit)
    &&& forall |i: int| start <= i < at ==> !#[trigger] marker_at(source, marker, i, limit)
}

pub closed spec fn bootstrap_numeric_end_at(reference: Seq<u8>, end: int) -> bool {
    first_marker_at(reference, SELF_NUMERIC_END@, 0, reference.len() as int, end - 1)
}

pub closed spec fn run_constructor_span_at(source: Seq<u8>, begin: int, end: int) -> bool {
    let open = begin - RUN_OPEN@.len();
    let tail = end + RUN_CLOSE@.len();
    &&& first_marker_at(source, RUN_OPEN@, 0, source.len() as int, open)
    &&& first_marker_at(source, RUN_CLOSE@, begin, source.len() as int, end)
    &&& forall |i: int| tail <= i ==> !#[trigger] marker_at(source, RUN_REOPEN@, i, source.len() as int)
}

spec fn marked_region(source: Seq<u8>, begin: int, end: int) -> bool {
    let open = begin - START@.len();
    let close = end + END@.len();
    &&& 0 <= open < begin < end < close <= source.len()
    &&& first_marker_at(source, START@, 0, source.len() as int, open)
    &&& first_marker_at(source, END@, begin, source.len() as int, end)
    &&& open == 0 || source[open - 1] == b'\n'
    &&& source[end - 1] == b'\n'
    &&& forall |i: int| 0 <= i ==> !#[trigger] marker_at(source, END@, i, open)
    &&& forall |i: int| begin <= i ==> !#[trigger] marker_at(source, START@, i, source.len() as int)
    &&& forall |i: int| close <= i ==> !#[trigger] marker_at(source, END@, i, source.len() as int)
}

spec fn starts(line: Seq<u8>, prefix: Seq<u8>) -> bool {
    prefix.len() <= line.len() && line.take(prefix.len() as int) == prefix
}

spec fn one_annotation(bytes: Seq<u8>, open: u8, close: u8) -> bool {
    &&& bytes.len() >= 2
    &&& bytes[0] == open && bytes.last() == close
    &&& crate::audit_rules::nesting(bytes, bytes.len(), open, close) == 0
    &&& forall |j: int| 0 < j < bytes.len() ==>
        #[trigger] crate::audit_rules::nesting(bytes, j as nat, open, close) > 0
    &&& forall |j: int| 0 <= j < bytes.len() ==> crate::audit_rules::plain_token(#[trigger] bytes[j])
}

spec fn physical_line(source: Seq<u8>, from: int, end: int, next: int) -> bool {
    &&& 0 <= from <= end <= next <= source.len()
    &&& from < next
    &&& if next == end {
        next == source.len()
    } else {
        &&& source[next - 1] == b'\n'
        &&& end == if next - 1 > from && source[next - 2] == b'\r' { next - 2 } else { next - 1 }
    }
    &&& forall |i: int| from <= i < next - (if next == end { 0int } else { 1int }) ==>
        #[trigger] source[i] != b'\n'
}

#[verifier::opaque]
spec fn projects_piece(source: Seq<u8>, from: int, next: int, emission: Emission) -> bool {
    exists |end: int, after: int|
        #![trigger physical_line(source, from, end, after)]
        physical_line(source, from, end, after) && {
            let line = source.subrange(from, end);
            match emission {
                Emission::Omit =>
                    (after == next && starts(line, CONTRACT@)
                        && line.skip(line.len() - CONTRACT_END@.len()) == CONTRACT_END@
                        && one_annotation(line.skip(1), b'[', b']'))
                    || (line == GHOST@ && exists |stop: int| {
                        &&& #[trigger] physical_line(source, after, stop, next)
                        &&& starts(source.subrange(after, stop), PROOF@)
                        &&& one_annotation(source.subrange(after + 7, stop), b'{', b'}')
                    }),
                Emission::Copy(lo, hi) => {
                    ||| lo as int == from && hi as int == end && next == after
                        && (line.len() == 0 || line[0] != b'#') && !starts(line, PROOF_MARK@)
                    ||| line == GHOST@ && lo as int == after
                        && physical_line(source, after, hi as int, next)
                        && source.subrange(after, hi as int) == ROW@
                },
                Emission::Print => line == PRINT_GUARD@ && exists |stop: int| {
                    &&& #[trigger] physical_line(source, after, stop, next)
                    &&& source.subrange(after, stop) == PRINT@
                },
            }
        }
}

spec fn emitted(source: Seq<u8>, emission: Emission) -> Seq<u8> {
    match emission {
        Emission::Omit => seq![],
        Emission::Copy(lo, hi) => source.subrange(lo as int, hi as int).push(b'\n'),
        Emission::Print => PRINT@.subrange(1, PRINT@.len() - 1).push(b'\n'),
    }
}

spec fn is_print(emission: Emission) -> bool {
    matches!(emission, Emission::Print)
}

struct ProjectionStep {
    next: usize,
    output_end: usize,
    printed: bool,
    emission: Emission,
}

#[verifier::opaque]
spec fn projected(
    source: Seq<u8>, out: Seq<u8>, steps: Seq<ProjectionStep>, cursor: int, printed: bool,
) -> bool
    decreases steps.len(),
{
    if steps.len() == 0 {
        cursor == 0 && out == HEADER@ && !printed
    } else {
        let step = steps.last();
        let prefix = steps.drop_last();
        let from = if prefix.len() == 0 { 0int } else { prefix.last().next as int };
        let start = if prefix.len() == 0 { HEADER@.len() as int } else { prefix.last().output_end as int };
        let was_printed = prefix.len() != 0 && prefix.last().printed;
        &&& 0 <= from < cursor <= source.len()
        &&& cursor == step.next
        &&& 0 <= start <= step.output_end == out.len()
        &&& step.printed == printed
        &&& printed == (was_printed || is_print(step.emission))
        &&& is_print(step.emission) ==> !was_printed
        &&& projects_piece(source, from, cursor, step.emission)
        &&& out.skip(start) == emitted(source, step.emission)
        &&& projected(source, out.take(start), prefix, from, was_printed)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    requires start <= limit <= source.len(), marker.len() > 0,
    ensures
        match found {
            Some(i) => first_marker_at(source@, marker@, start as int, limit as int, i as int),
            None => forall |i: int| start <= i ==> !#[trigger] marker_at(source@, marker@, i, limit as int),
        },
))]
fn first_marker(source: &[u8], marker: &[u8], start: usize, limit: usize) -> Option<usize> {
    if marker.len() > limit - start {
        return None;
    }
    let last = limit - marker.len();
    let mut at = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= at <= last + 1,
            last + marker.len() == limit,
            limit <= source.len(), marker.len() > 0,
            forall |i: int| start <= i < at ==> !#[trigger] marker_at(source@, marker@, i, limit as int),
        decreases last + 1 - at,
    ))]
    while at <= last {
        let end = at + marker.len();
        if first_difference(marker, &source[at..end]).is_none() {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Self bootstrap shares the reference up to the first business row wrapper.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        match result {
            Some(prefix) => {
                &&& 0 < prefix.len() <= reference.len()
                &&& prefix@ == reference@.take(prefix.len() as int)
                &&& bootstrap_numeric_end_at(reference@, prefix.len() as int)
            },
            None => forall |end: int| !#[trigger] bootstrap_numeric_end_at(reference@, end),
        },
))]
pub fn bootstrap_numeric_prefix(reference: &[u8]) -> Option<&[u8]> {
    let boundary = first_marker(reference, &SELF_NUMERIC_END, 0, reference.len())?;
    Some(&reference[..boundary + 1])
}

/// Locate the constructor body using the host projector's literal markers.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_some() ==> {
        let (begin, end) = result.unwrap();
        &&& begin <= end <= source.len()
        &&& run_constructor_span_at(source@, begin as int, end as int)
    },
))]
pub fn run_constructor_span(source: &[u8]) -> Option<(usize, usize)> {
    let open = first_marker(source, &RUN_OPEN, 0, source.len())?;
    let begin = open + RUN_OPEN.len();
    let end = first_marker(source, &RUN_CLOSE, begin, source.len())?;
    if first_marker(source, &RUN_REOPEN, end + RUN_CLOSE.len(), source.len()).is_some() {
        return None;
    }
    Some((begin, end))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_ok() ==> {
            let (begin, end) = result.unwrap();
            marked_region(source@, begin as int, end as int)
        },
        result.is_err() ==> forall |begin: int, end: int|
            !#[trigger] marked_region(source@, begin, end),
))]
fn runtime_region(source: &[u8]) -> Result<(usize, usize), &'static str> {
    let Some(open) = first_marker(source, &START, 0, source.len()) else {
        return Err("missing runtime start");
    };
    let begin = open + START.len();
    let Some(end) = first_marker(source, &END, begin, source.len()) else {
        return Err("missing runtime end");
    };
    if (open != 0 && source[open - 1] != b'\n')
        || begin == end
        || source[end - 1] != b'\n'
        || first_marker(source, &END, 0, open).is_some()
        || first_marker(source, &START, begin, source.len()).is_some()
        || first_marker(source, &END, end + END.len(), source.len()).is_some()
    {
        return Err("ambiguous runtime markers");
    }
    Ok((begin, end))
}

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    ensures found <==> starts(line@, prefix@),
))]
fn starts_with(line: &[u8], prefix: &[u8]) -> bool {
    prefix.len() <= line.len() && first_difference(&line[..prefix.len()], prefix).is_none()
}

/// Select a replacement for one complete, already selected host line.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> line@ == model@,
        result.is_some() ==> result.unwrap() == replacement,
))]
pub fn project_host_line<'a>(
    line: &[u8], model: &[u8], replacement: &'a str,
) -> Option<&'a str> {
    if first_difference(model, line).is_some() {
        return None;
    }
    Some(replacement)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires from < source.len(),
    ensures physical_line(source@, from as int, result.0 as int, result.1 as int),
))]
fn line_bounds(source: &[u8], from: usize) -> (usize, usize) {
    let mut lf = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant from <= lf <= source.len(), from < source.len(),
            forall |i: int| from <= i < lf ==> #[trigger] source@[i] != b'\n',
        decreases source.len() - lf,
    ))]
    while lf < source.len() && source[lf] != b'\n' {
        lf += 1;
    }
    if lf == source.len() {
        return (source.len(), source.len());
    }
    let end = if lf > from && source[lf - 1] == b'\r' { lf - 1 } else { lf };
    (end, lf + 1)
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn contains_run_field(line: Seq<u8>, rule: int) -> bool {
    exists |at: int| #[trigger] marker_at(line, RUN_FIELDS@[rule].0.spec_bytes(), at, line.len() as int)
}

spec fn first_run_field(line: Seq<u8>, rule: int) -> bool {
    &&& 0 <= rule < RUN_FIELDS@.len()
    &&& contains_run_field(line, rule)
    &&& forall |i: int| 0 <= i < rule ==> !#[trigger] contains_run_field(line, i)
}

spec fn run_line_bytes(line: Seq<u8>) -> Seq<u8> {
    if exists |rule: int| #[trigger] first_run_field(line, rule) {
        let rule = choose |rule: int| #[trigger] first_run_field(line, rule);
        RUN_FIELDS@[rule].1.spec_bytes()
    } else {
        line.push(b'\n')
    }
}

#[verifier::opaque]
spec fn projected_run_body(body: Seq<u8>, cursor: int) -> Seq<u8>
    decreases (body.len() - cursor) as nat,
{
    let (end, next) = choose |end: int, next: int| #[trigger] physical_line(body, cursor, end, next);
    if 0 <= cursor < next <= body.len() {
        run_line_bytes(body.subrange(cursor, end)) + projected_run_body(body, next)
    } else {
        Seq::empty()
    }
}

/// The complete normalized constructor, including scalar lines copied verbatim.
pub closed spec fn projected_run_bytes(body: Seq<u8>) -> Seq<u8> {
    RUN_HEAD.spec_bytes() + projected_run_body(body, 0) + RUN_TAIL.spec_bytes()
}

/// Fields of the ordinary machine before host-only fields are substituted.
pub closed spec fn ordinary_constructor_body() -> Seq<u8> {
    b"mode: 0,\nfuel: 0,\nmemory: 0,\nbudget: 0,\ntable: 0,\n"@
    + RUN_FIELDS@[0].0.spec_bytes().push(b'\n')
    + RUN_FIELDS@[1].0.spec_bytes().push(b'\n')
    + RUN_FIELDS@[2].0.spec_bytes().push(b'\n')
    + RUN_FIELDS@[3].0.spec_bytes().push(b'\n')
    + RUN_FIELDS@[4].0.spec_bytes().push(b'\n')
    + RUN_FIELDS@[5].0.spec_bytes().push(b'\n')
}

proof fn physical_line_unique(body: Seq<u8>, from: int, end: int, next: int, e: int, n: int)
    requires physical_line(body, from, end, next), physical_line(body, from, e, n),
    ensures end == e && next == n,
{
    if next < n {
        assert(next != end);
        assert(body[next - 1] == b'\n' && body[next - 1] != b'\n');
    }
    if n < next {
        assert(n != e);
        assert(body[n - 1] == b'\n' && body[n - 1] != b'\n');
    }
    assert(next == n);
    if next == end && n != e {
        assert(body[n - 1] == b'\n' && body[n - 1] != b'\n');
    }
    if next != end && n == e {
        assert(body[next - 1] == b'\n' && body[next - 1] != b'\n');
    }
}

proof fn projected_run_body_step(body: Seq<u8>, from: int, end: int, next: int)
    requires physical_line(body, from, end, next),
    ensures projected_run_body(body, from) ==
        run_line_bytes(body.subrange(from, end)) + projected_run_body(body, next),
{
    reveal_with_fuel(projected_run_body, 1);
    let (e, n) = choose |e: int, n: int| #[trigger] physical_line(body, from, e, n);
    physical_line_unique(body, from, end, next, e, n);
}

proof fn run_line_replaces(line: Seq<u8>, rule: int)
    requires first_run_field(line, rule),
    ensures run_line_bytes(line) == RUN_FIELDS@[rule].1.spec_bytes(),
{
    let other = choose |other: int| #[trigger] first_run_field(line, other);
    if other < rule {
        assert(!contains_run_field(line, other));
    }
    if rule < other {
        assert(!contains_run_field(line, rule));
    }
}

struct RunFieldSpan {
    from: usize,
    end: usize,
    after: usize,
    output_from: nat,
    output_end: nat,
}

spec fn run_field_written(body: Seq<u8>, out: Seq<u8>, at: RunFieldSpan, i: int) -> bool {
    &&& physical_line(body, at.from as int, at.end as int, at.after as int)
    &&& RUN_HEAD.spec_bytes().len() <= at.output_from <= at.output_end <= out.len()
    &&& body.subrange(at.from as int, at.end as int) == RUN_FIELDS@[i].0.spec_bytes()
    &&& forall |j: int| 0 <= j < i ==>
        !#[trigger] contains_run_field(body.subrange(at.from as int, at.end as int), j)
    &&& out.subrange(at.output_from as int, at.output_end as int) == RUN_FIELDS@[i].1.spec_bytes()
}

spec fn run_field_follows(spans: Seq<RunFieldSpan>, i: int, cursor: int) -> bool {
    let at = spans[i];
    &&& at.after <= cursor
    &&& i > 0 ==> spans[i - 1].after <= at.from && spans[i - 1].output_end <= at.output_from
}

spec fn run_fields_written(
    body: Seq<u8>, out: Seq<u8>, spans: Seq<RunFieldSpan>, cursor: int,
) -> bool {
    &&& spans.len() <= RUN_FIELDS@.len()
    &&& forall |i: int| 0 <= i < spans.len() ==>
        run_field_written(body, out, #[trigger] spans[i], i) && run_field_follows(spans, i, cursor)
}

pub closed spec fn run_fields_projected(body: Seq<u8>, out: Seq<u8>) -> bool {
    let end = out.len() - RUN_TAIL.spec_bytes().len();
    &&& out == projected_run_bytes(body)
    &&& RUN_HEAD.spec_bytes().len() <= end
    &&& out.take(RUN_HEAD.spec_bytes().len() as int) == RUN_HEAD.spec_bytes()
    &&& out.skip(end) == RUN_TAIL.spec_bytes()
    &&& exists |spans: Seq<RunFieldSpan>| spans.len() == RUN_FIELDS@.len()
        && #[trigger] run_fields_written(body, out.take(end), spans, body.len() as int)
}

pub closed spec fn run_source_aligned(
    source: Seq<u8>, begin: int, end: int, body: Seq<u8>,
) -> bool {
    let stop = end - RUN_CONSTRUCTOR_TAIL.spec_bytes().len();
    let from = stop - body.len();
    let head = from - RUN_CONSTRUCTOR_HEAD.spec_bytes().len();
    &&& 0 <= begin <= head <= from <= stop <= end <= source.len()
    &&& source.subrange(head, from) == RUN_CONSTRUCTOR_HEAD.spec_bytes()
    &&& source.subrange(from, stop) == body
    &&& source.subrange(stop, end) == RUN_CONSTRUCTOR_TAIL.spec_bytes()
}

spec fn run_files_span(
    source: Seq<u8>, from: int, stop: int, out: Seq<u8>, at: RunFieldSpan,
) -> bool {
    &&& from <= from + at.from <= from + at.end <= stop
    &&& source.subrange(from + at.from, from + at.end) == RUN_FIELDS@[5].0.spec_bytes()
    &&& out.subrange(at.output_from as int, at.output_end as int) == RUN_FIELDS@[5].1.spec_bytes()
}

pub closed spec fn run_files_projected_from_source(
    source: Seq<u8>, begin: int, end: int, body: Seq<u8>, out: Seq<u8>,
) -> bool {
    let stop = end - RUN_CONSTRUCTOR_TAIL.spec_bytes().len();
    let from = stop - body.len();
    let projected = out.take(out.len() - RUN_TAIL.spec_bytes().len());
    &&& run_constructor_span_at(source, begin, end)
    &&& run_source_aligned(source, begin, end, body)
    &&& run_fields_projected(body, out)
    &&& exists |spans: Seq<RunFieldSpan>|
        #[trigger] run_fields_written(body, projected, spans, body.len() as int)
        && spans.len() == RUN_FIELDS@.len() && run_files_span(source, from, stop, out, spans[5])
}

proof fn bind_run_files_source(
    source: Seq<u8>, begin: int, end: int, body: Seq<u8>, out: Seq<u8>,
)
    requires
        run_constructor_span_at(source, begin, end),
        run_source_aligned(source, begin, end, body),
        run_fields_projected(body, out),
    ensures run_files_projected_from_source(source, begin, end, body, out),
{
    let stop = end - RUN_CONSTRUCTOR_TAIL.spec_bytes().len();
    let from = stop - body.len();
    let projected = out.take(out.len() - RUN_TAIL.spec_bytes().len());
    let spans = choose |spans: Seq<RunFieldSpan>| spans.len() == RUN_FIELDS@.len()
        && #[trigger] run_fields_written(body, projected, spans, body.len() as int);
    assert(spans.len() == 6);
    let files = spans[5];
    assert(run_field_written(body, projected, files, 5));
    assert(files.after <= body.len());
    assert(source.subrange(from + files.from, from + files.end)
        =~= body.subrange(files.from as int, files.end as int));
    assert(out.subrange(files.output_from as int, files.output_end as int)
        =~= projected.subrange(files.output_from as int, files.output_end as int));
    assert(run_files_span(source, from, stop, out, files));
    assert(exists |matched: Seq<RunFieldSpan>|
        #[trigger] run_fields_written(body, projected, matched, body.len() as int)
        && matched.len() == RUN_FIELDS@.len() && run_files_span(source, from, stop, out, matched[5]));
}

proof fn advance_run_fields(
    body: Seq<u8>, old: Seq<u8>, out: Seq<u8>, spans: Seq<RunFieldSpan>,
    cursor: int, after: int, matched: Option<RunFieldSpan>,
)
    requires
        run_fields_written(body, old, spans, cursor), cursor <= after,
        old.len() <= out.len(), out.take(old.len() as int) == old,
        matched.is_some() ==> {
            let span = matched.unwrap();
            &&& spans.len() < RUN_FIELDS@.len()
            &&& span.from == cursor && span.after == after
            &&& span.output_from == old.len()
            &&& run_field_written(body, out, span, spans.len() as int)
        },
    ensures run_fields_written(body, out, match matched {
        Some(span) => spans.push(span),
        None => spans,
    }, after),
{
    let written = match matched {
        Some(span) => spans.push(span),
        None => spans,
    };
    assert forall |i: int| 0 <= i < written.len() implies
        run_field_written(body, out, #[trigger] written[i], i) && run_field_follows(written, i, after)
    by {
        let span = written[i];
        if i < spans.len() {
            assert(span == spans[i]);
            assert(out.subrange(span.output_from as int, span.output_end as int)
                =~= old.subrange(span.output_from as int, span.output_end as int));
        } else {
            assert(i == spans.len() && span == matched.unwrap());
        }
        if i > 0 {
            assert(written[i - 1] == spans[i - 1]);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    ensures
        match found {
            Some(i) => first_run_field(line@, i as int),
            None => forall |j: int| 0 <= j < RUN_FIELDS@.len() ==> !#[trigger] contains_run_field(line@, j),
        },
))]
fn run_field_index(line: &[u8]) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= RUN_FIELDS.len(),
            forall |j: int| 0 <= j < i ==> !#[trigger] contains_run_field(line@, j),
        decreases RUN_FIELDS.len() - i,
    ))]
    while i < RUN_FIELDS.len() {
        let model = RUN_FIELDS[i].0.as_bytes();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
            reveal_strlit("stack: Vec::new(),");
            reveal_strlit("heap: heap,");
            reveal_strlit("bytes: [Vec::new(),Vec::new()],");
            reveal_strlit("pending: Vec::new(),");
            reveal_strlit("name: Vec::new(),");
            reveal_strlit("files: ReplayOutputs{rust:None,nodes:None},");
            let text = RUN_FIELDS@[i as int].0;
            assert(vstd::string::is_ascii(text));
            vstd::string::is_ascii_spec_bytes(text);
            assert(model@.len() > 0);
        }
        if let Some(_at) = first_marker(line, model, 0, line.len()) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(marker_at(line@, model@, _at as int, line.len() as int));
                assert(contains_run_field(line@, i as int));
            }
            return Some(i);
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(!contains_run_field(line@, i as int)); }
        i += 1;
    }
    None
}

/// Project the constructor fields and write the same run that the host compares.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> run_fields_projected(body@, result.unwrap()@),
        result.is_ok() ==> result.unwrap()@ == projected_run_bytes(body@),
        result.is_err() ==> result.unwrap_err() == INVALID_RUN_FIELDS,
))]
pub fn project_run_fields(body: &[u8]) -> Result<Vec<u8>, &'static str> {
    let invalid = INVALID_RUN_FIELDS;
    let mut out = Vec::new();
    append(&mut out, RUN_HEAD.as_bytes());
    let mut cursor = 0;
    let mut next_rule = 0;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost mut spans = Seq::<RunFieldSpan>::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cursor <= body.len(), next_rule == spans.len(),
            invalid == INVALID_RUN_FIELDS,
            out@.take(RUN_HEAD.spec_bytes().len() as int) == RUN_HEAD.spec_bytes(),
            RUN_HEAD.spec_bytes().len() <= out.len(),
            run_fields_written(body@, out@, spans, cursor as int),
            out@ + projected_run_body(body@, cursor as int)
                == RUN_HEAD.spec_bytes() + projected_run_body(body@, 0),
        decreases body.len() - cursor,
    ))]
    while cursor < body.len() {
        let (end, after) = line_bounds(body, cursor);
        let line = &body[cursor..end];
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost previous = out@; }
        if let Some(i) = run_field_index(line) {
            if i != next_rule {
                return Err(invalid);
            }
            let (model, expected_replacement) = RUN_FIELDS[i];
            let model_bytes = model.as_bytes();
            let replacement = project_host_line(line, model_bytes, expected_replacement).ok_or(invalid)?;
            append(&mut out, replacement.as_bytes());
            #[cfg(verus_keep_ghost)]
            proof! {
                let span = RunFieldSpan {
                    from: cursor, end, after,
                    output_from: previous.len(), output_end: out@.len(),
                };
                let input = body@.subrange(cursor as int, end as int);
                assert(physical_line(body@, cursor as int, end as int, after as int));
                assert(line@ == input && line@ == model_bytes@);
                assert(model_bytes@ == RUN_FIELDS@[i as int].0.spec_bytes());
                assert(replacement == expected_replacement
                    && replacement.spec_bytes() == RUN_FIELDS@[i as int].1.spec_bytes());
                run_line_replaces(input, i as int);
                assert(ext_equal(out@, previous + run_line_bytes(input)));
                assert forall |j: int| 0 <= j < i implies
                    !#[trigger] contains_run_field(input, j) by {
                    assert(!contains_run_field(line@, j));
                }
                assert(out@.take(previous.len() as int) == previous);
                assert(RUN_HEAD.spec_bytes().len() <= span.output_from <= span.output_end);
                assert(out@.subrange(previous.len() as int, out@.len() as int)
                    == replacement.spec_bytes());
                assert(run_field_written(body@, out@, span, i as int));
                advance_run_fields(body@, previous, out@, spans, cursor as int, after as int, Some(span));
                spans = spans.push(span);
            }
            next_rule += 1;
        } else {
            append(&mut out, line);
            out.push(b'\n');
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(run_line_bytes(line@) == line@.push(b'\n'));
                assert(ext_equal(out@, previous + run_line_bytes(line@)));
                assert(out@.take(previous.len() as int) == previous);
                advance_run_fields(body@, previous, out@, spans, cursor as int, after as int, None);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let input = body@.subrange(cursor as int, end as int);
            projected_run_body_step(body@, cursor as int, end as int, after as int);
            assert(ext_equal(
                (previous + run_line_bytes(input)) + projected_run_body(body@, after as int),
                previous + (run_line_bytes(input) + projected_run_body(body@, after as int)),
            ));
            assert(out@.take(RUN_HEAD.spec_bytes().len() as int) == previous.take(RUN_HEAD.spec_bytes().len() as int));
        }
        cursor = after;
    }
    if next_rule != RUN_FIELDS.len() {
        return Err(invalid);
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost body_out = out@; }
    append(&mut out, RUN_TAIL.as_bytes());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(projected_run_body(body@, body@.len() as int) == Seq::<u8>::empty()) by {
            reveal_with_fuel(projected_run_body, 1);
        }
        assert(ext_equal(out@, projected_run_bytes(body@)));
        assert(out@.take(body_out.len() as int) == body_out);
        assert(out@.skip(body_out.len() as int) == RUN_TAIL.spec_bytes());
        assert(out@.take(RUN_HEAD.spec_bytes().len() as int) == RUN_HEAD.spec_bytes());
        assert(exists |matches: Seq<RunFieldSpan>| matches.len() == RUN_FIELDS@.len()
            && #[trigger] run_fields_written(body@, body_out, matches, body@.len() as int)) by {
            assert(run_fields_written(body@, body_out, spans, body@.len() as int));
        }
    }
    Ok(out)
}

/// Use the original field slice when it agrees with the already stripped body.
/// An aligned projection error is returned to the host without a second scan.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires run_constructor_span_at(source@, begin as int, end as int),
    ensures
        result.is_some() <==> run_source_aligned(source@, begin as int, end as int, body@),
        result.is_some() && result.unwrap().is_err() ==>
            result.unwrap().unwrap_err() == INVALID_RUN_FIELDS,
        result.is_some() && result.unwrap().is_ok() ==>
            run_files_projected_from_source(source@, begin as int, end as int,
                body@, result.unwrap().unwrap()@),
        result.is_some() && result.unwrap().is_ok() ==>
            result.unwrap().unwrap()@ == projected_run_bytes(body@),
))]
pub fn project_run_from_source(
    source: &[u8], begin: usize, end: usize, body: &[u8],
) -> Option<Result<Vec<u8>, &'static str>> {
    let tail = RUN_CONSTRUCTOR_TAIL.as_bytes();
    let head = RUN_CONSTRUCTOR_HEAD.as_bytes();
    if begin > end || end > source.len() || tail.len() > end - begin {
        return None;
    }
    let stop = end - tail.len();
    if body.len() > stop - begin {
        return None;
    }
    let from = stop - body.len();
    if head.len() > from - begin {
        return None;
    }
    let fields = &source[from..stop];
    if first_difference(head, &source[from - head.len()..from]).is_some()
        || first_difference(tail, &source[stop..end]).is_some()
        || first_difference(body, fields).is_some()
    {
        return None;
    }
    let result = project_run_fields(fields);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run_source_aligned(source@, begin as int, end as int, body@));
        if result.is_ok() {
            bind_run_files_source(source@, begin as int, end as int, body@, result.unwrap()@);
        }
    }
    Some(result)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires from < source.len(),
    ensures
        result.is_ok() ==> {
            let (next, emission) = result.unwrap();
            &&& from < next <= source.len()
            &&& projects_piece(source@, from as int, next as int, emission)
            &&& is_print(emission) ==> !printed
            &&& match emission {
                Emission::Copy(lo, hi) => from <= lo <= hi <= next,
                _ => true,
            }
        },
))]
fn project_piece(
    source: &[u8], from: usize, printed: bool,
) -> Result<(usize, Emission), &'static str> {
    let (end, next) = line_bounds(source, from);
    let line = &source[from..end];
    #[cfg(verus_keep_ghost)]
    proof! { reveal(projects_piece); }
    if starts_with(line, &CONTRACT)
        && first_difference(&line[line.len() - CONTRACT_END.len()..], &CONTRACT_END).is_none()
        && single_annotation(&line[1..], b'[', b']')
    {
        return Ok((next, Emission::Omit));
    }
    if first_difference(line, &GHOST).is_none() {
        if next == source.len() {
            return Err("missing proof");
        }
        let (stop, after) = line_bounds(source, next);
        let payload = &source[next..stop];
        if first_difference(payload, &ROW).is_none() {
            return Ok((after, Emission::Copy(next, stop)));
        }
        if starts_with(payload, &PROOF) {
            let annotation = &payload[7..];
            if single_annotation(annotation, b'{', b'}') {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(annotation@ == source@.subrange(next as int + 7, stop as int));
                    assert(one_annotation(annotation@, b'{', b'}'));
                    assert(exists |cut: int| #[trigger] physical_line(source@, next as int, cut, after as int)
                        && starts(source@.subrange(next as int, cut), PROOF@)
                        && one_annotation(source@.subrange(next as int + 7, cut), b'{', b'}'));
                }
                return Ok((after, Emission::Omit));
            }
        }
        return Err("unrecognized proof annotation");
    }
    if first_difference(line, &PRINT_GUARD).is_none() {
        if next == source.len() {
            return Err("missing print");
        }
        let (stop, after) = line_bounds(source, next);
        if printed || first_difference(&source[next..stop], &PRINT).is_some() {
            return Err("unrecognized external statement");
        }
        return Ok((after, Emission::Print));
    }
    if (!line.is_empty() && line[0] == b'#') || starts_with(line, &PROOF_MARK) {
        return Err("unknown annotation");
    }
    Ok((next, Emission::Copy(from, end)))
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn extend_projection(
    source: Seq<u8>, old: Seq<u8>, out: Seq<u8>, steps: Seq<ProjectionStep>,
    cursor: int, printed: bool, step: ProjectionStep,
)
    requires
        projected(source, old, steps, cursor, printed),
        projects_piece(source, cursor, step.next as int, step.emission),
        out == old + emitted(source, step.emission),
        0 <= cursor < step.next <= source.len(),
        step.output_end == out.len(),
        step.printed == (printed || is_print(step.emission)),
        is_print(step.emission) ==> !printed,
    ensures
        projected(source, out, steps.push(step), step.next as int, step.printed),
{
    reveal(projected);
    assert(steps.push(step).drop_last() == steps);
    assert(out.take(old.len() as int) == old);
    assert(out.skip(old.len() as int) == emitted(source, step.emission));
}

proof fn initial_projection(source: Seq<u8>)
    ensures projected(source, HEADER@, Seq::<ProjectionStep>::empty(), 0, false),
{
    reveal(projected);
}

#[verifier::opaque]
spec fn complete_projection(source: Seq<u8>, out: Seq<u8>) -> bool {
    exists |steps: Seq<ProjectionStep>| #[trigger] projected(source, out, steps, source.len() as int, true)
}

proof fn finish_projection(source: Seq<u8>, out: Seq<u8>, steps: Seq<ProjectionStep>)
    requires projected(source, out, steps, source.len() as int, true),
    ensures complete_projection(source, out),
{
    reveal(complete_projection);
    assert(exists |history: Seq<ProjectionStep>|
        #[trigger] projected(source, out, history, source.len() as int, true));
}

#[verifier::opaque]
spec fn source_projection(source: Seq<u8>, out: Seq<u8>) -> bool {
    exists |begin: int, end: int| #[trigger] marked_region(source, begin, end)
        && complete_projection(source.subrange(begin, end), out)
}

proof fn finish_reference(source: Seq<u8>, out: Seq<u8>, begin: int, end: int)
    requires
        marked_region(source, begin, end),
        complete_projection(source.subrange(begin, end), out),
    ensures source_projection(source, out),
{
    reveal(source_projection);
    assert(exists |lo: int, hi: int| #[trigger] marked_region(source, lo, hi)
        && complete_projection(source.subrange(lo, hi), out));
}

spec fn first_bytes(source: Seq<u8>, marker: Seq<u8>, from: int, at: int) -> bool {
    first_marker_at(source, marker, from, source.len() as int, at)
}

spec fn selected_body(
    source: Seq<u8>, head: Seq<u8>, body: Seq<u8>, end: Seq<u8>, bytes: Seq<u8>,
) -> bool {
    exists |h: int, b: int, e: int|
        #![trigger first_bytes(source, head, 0, h),
            first_bytes(source, body, h + head.len(), b),
            first_bytes(source, end, b + body.len(), e)]
        first_bytes(source, head, 0, h)
        && first_bytes(source, body, h + head.len(), b)
        && first_bytes(source, end, b + body.len(), e)
        && bytes == source.subrange(b + body.len(), e)
}

#[verifier::opaque]
spec fn matching_row_guard(source: Seq<u8>, prefix: Seq<u8>) -> bool {
    exists |gate: Seq<u8>| #![trigger selected_body(source, GATE_HEAD@, GATE_BODY@, GATE_END@, gate)]
        selected_body(source, GATE_HEAD@, GATE_BODY@, GATE_END@, gate)
        && selected_body(prefix, ROW_HEAD@, ROW_BODY@, ROW_ASSERTION@, gate)
}

proof fn finish_row_guard(source: Seq<u8>, prefix: Seq<u8>, gate: Seq<u8>, guard: Seq<u8>)
    requires
        selected_body(source, GATE_HEAD@, GATE_BODY@, GATE_END@, gate),
        selected_body(prefix, ROW_HEAD@, ROW_BODY@, ROW_ASSERTION@, guard),
        gate == guard,
    ensures matching_row_guard(source, prefix),
{
    reveal(matching_row_guard);
    assert(exists |bytes: Seq<u8>| #![trigger selected_body(source, GATE_HEAD@, GATE_BODY@, GATE_END@, bytes)]
        selected_body(source, GATE_HEAD@, GATE_BODY@, GATE_END@, bytes)
        && selected_body(prefix, ROW_HEAD@, ROW_BODY@, ROW_ASSERTION@, bytes));
}
}

/// Copy the verified runtime bytes, preserving the original line grammar.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> complete_projection(source@, result.unwrap()@),
))]
fn project_runtime(source: &[u8]) -> Result<Vec<u8>, &'static str> {
    let mut out = Vec::new();
    append(&mut out, &HEADER);
    let mut cursor = 0;
    let mut printed = false;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost mut steps = Seq::<ProjectionStep>::empty(); }
    #[cfg(verus_keep_ghost)]
    proof! { initial_projection(source@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant cursor <= source.len(), projected(source@, out@, steps, cursor as int, printed),
        decreases source.len() - cursor,
    ))]
    while cursor < source.len() {
        let (next, emission) = project_piece(source, cursor, printed)?;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! {
            let ghost previous = out@;
            let ghost was_printed = printed;
        }
        match emission {
            Emission::Omit => {}
            Emission::Copy(lo, hi) => {
                append(&mut out, &source[lo..hi]);
                out.push(b'\n');
            }
            Emission::Print => {
                append(&mut out, &PRINT[1..PRINT.len() - 1]);
                out.push(b'\n');
                printed = true;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let step = ProjectionStep { next, output_end: out.len(), printed, emission };
            extend_projection(source@, previous, out@, steps, cursor as int, was_printed, step);
            steps = steps.push(step);
        }
        cursor = next;
    }
    if !printed {
        return Err("no external print");
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        finish_projection(source@, out@, steps);
    }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> source_projection(source@, result.unwrap()@)
        && matching_row_guard(source@, result.unwrap()@),
))]
fn project_reference(source: &[u8]) -> Result<Vec<u8>, &'static str> {
    let (begin, end) = runtime_region(source)?;
    let out = project_runtime(&source[begin..end])?;
    check_row_guard(source, out.as_slice())?;
    #[cfg(verus_keep_ghost)]
    proof! { finish_reference(source@, out@, begin as int, end as int); }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires head.len() > 0, body.len() > 0, end.len() > 0,
    ensures result.is_ok() ==> selected_body(source@, head@, body@, end@, result.unwrap()@),
))]
fn guard_body<'a>(
    source: &'a [u8],
    head: &[u8],
    body: &[u8],
    end: &[u8],
    missing: [&'static str; 3],
) -> Result<&'a [u8], &'static str> {
    let h = first_marker(source, head, 0, source.len()).ok_or(missing[0])?;
    let b = first_marker(source, body, h + head.len(), source.len()).ok_or(missing[1])?;
    let from = b + body.len();
    let e = first_marker(source, end, from, source.len()).ok_or(missing[2])?;
    let bytes = &source[from..e];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(first_bytes(source@, head@, 0, h as int));
        assert(first_bytes(source@, body@, h as int + head.len(), b as int));
        assert(first_bytes(source@, end@, from as int, e as int));
        assert(selected_body(source@, head@, body@, end@, bytes@));
    }
    Ok(bytes)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> matching_row_guard(source@, prefix@),
))]
fn check_row_guard(source: &[u8], prefix: &[u8]) -> Result<(), &'static str> {
    let gate = guard_body(
        source, &GATE_HEAD, &GATE_BODY, &GATE_END,
        ["missing gate", "missing gate body", "missing gate end"],
    )?;
    let guard = guard_body(
        prefix, &ROW_HEAD, &ROW_BODY, &ROW_ASSERTION,
        ["missing row", "missing row body", "missing row assertion"],
    )?;
    if first_difference(gate, guard).is_some() {
        return Err("row gate differs from proof");
    }
    #[cfg(verus_keep_ghost)]
    proof! { finish_row_guard(source@, prefix@, gate@, guard@); }
    Ok(())
}

/// Reconstruct the standalone Rust runtime prefix from the embedded proof source.
/// Extraction and the fixed output statement are host boundaries.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ba2265a452fe273fdb19024c46786a41e8035fe04c6aa9b9931263a09c606e7d 读取已登记证明模块的文本并调用运行时提取器。
pub fn proved_prefix() -> Result<String, &'static str> {
    extract_prefix(include_str!("native_proof.rs"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 73e1cf1ef05482d329addd4889c559b77e77ca188e35133735977f1e82c78ed0 把已经核对守卫的参考前缀转成 UTF-8 字符串。
fn extract_prefix(proof: &str) -> Result<String, &'static str> {
    String::from_utf8(project_reference(proof.as_bytes())?)
        .map_err(|_| "runtime projection is not UTF-8")
}

#[cfg(test)]
mod tests {
    use super::{check_row_guard, extract_prefix, project_reference, project_runtime, runtime_region};

    #[test]
    fn bootstrap_numeric_prefix_ends_at_the_first_standalone_row_wrapper() {
        let numeric = b"fn m_row(first_line)\nx fn m_row(mid_line)\nfn m_rowish(near)\n";
        let reference = [numeric.as_slice(), b"fn m_row(first)\nfn m_row(later)\n"].concat();
        assert_eq!(super::bootstrap_numeric_prefix(&reference), Some(numeric.as_slice()));
        assert_eq!(super::bootstrap_numeric_prefix(numeric), None);
        assert_eq!(super::bootstrap_numeric_prefix(b"\nfn m_row("), Some(b"\n".as_slice()));
    }

    #[test]
    fn row_guard_compares_the_first_bodies_and_preserves_diagnostics() {
        let source = b"fn row_gate(args) -> u64 {\nlet s0=1u64;\ns0}\n";
        let prefix = b"fn m_row(args)->u64{\nlet s0=1u64;\nlet a=s0;let b=s1;assert!(a!=0,\"row {b} {label}\");\n";
        assert_eq!(check_row_guard(source, prefix), Ok(()));
        for (source, prefix, error) in [
            (&b""[..], &b""[..], "missing gate"),
            (&b"fn row_gate(args)"[..], &b""[..], "missing gate body"),
            (&b"fn row_gate(args) -> u64 {\n"[..], &b""[..], "missing gate end"),
            (&source[..], &b""[..], "missing row"),
            (&source[..], &b"fn m_row(args)"[..], "missing row body"),
            (&source[..], &b"fn m_row(args)->u64{\n"[..], "missing row assertion"),
            (&b"fn row_gate(args) -> u64 {\nlet s0=2u64;\ns0}\n"[..], &prefix[..],
                "row gate differs from proof"),
        ] {
            assert_eq!(check_row_guard(source, prefix), Err(error));
        }
        let two = [b"fn row_gate(args) -> u64 {\nlet s0=2u64;\ns0}\n".as_slice(), source].concat();
        assert_eq!(check_row_guard(&two, prefix), Err("row gate differs from proof"));

        let proof = include_str!("native_proof.rs");
        let actual = project_reference(proof.as_bytes()).unwrap();
        assert_eq!(check_row_guard(proof.as_bytes(), &actual), Ok(()));
        let gate = proof.find("fn row_gate(").unwrap();
        let changed = alloc::format!("{}{}", &proof[..gate],
            proof[gate..].replacen("let s1=r0;", "let s1=r1;", 1));
        assert_eq!(extract_prefix(&changed), Err("row gate differs from proof"));
        assert!(extract_prefix(proof).is_ok());
    }

    #[test]
    fn runtime_projection_tracks_each_line_and_requires_one_print() {
        let contract = "#[cfg_attr(verus_keep_ghost, verus_spec())]\n";
        let proof = "#[cfg(verus_keep_ghost)]\nproof! { assert(true); }\n";
        let print = "#[cfg(not(verus_keep_ghost))]\n{let a=s0;let b=s1;let c=s2;let d=s3;println!(\"{label} {a} {b} {c} {d}\");}\n";
        let source = alloc::format!("// λ\r\n{contract}\n{proof}{print}s0}}\n");
        let expected = concat!(
            "#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]\n",
            "// λ\n\n",
            "let a=s0;let b=s1;let c=s2;let d=s3;println!(\"{label} {a} {b} {c} {d}\");\n",
            "s0}\n"
        );
        assert_eq!(project_runtime(source.as_bytes()).unwrap(), expected.as_bytes());
        assert_eq!(
            project_runtime(alloc::format!("{source}{print}").as_bytes()),
            Err("unrecognized external statement")
        );
        assert_eq!(project_runtime(b"// ordinary\n"), Err("no external print"));
        assert_eq!(project_runtime(b"#[cfg(verus_keep_ghost)]"), Err("missing proof"));
        assert_eq!(
            project_runtime(b"#[cfg(not(verus_keep_ghost))]\n"),
            Err("missing print")
        );
    }

    #[test]
    fn runtime_region_preserves_original_marker_selection() {
        let start = "// Generated runtime starts here.\n";
        let end = "// End of generated runtime.\n";
        let body = "let label = \"λ\";\n";
        let source = alloc::format!("正文\n{start}{body}{end}尾注");
        let (begin, close) = runtime_region(source.as_bytes()).unwrap();
        assert_eq!(&source[..begin], alloc::format!("正文\n{start}"));
        assert_eq!(&source[begin..close], body);
        assert_eq!(&source[close..], alloc::format!("{end}尾注"));

        for (source, reason) in [
            (alloc::format!("{end}{body}"), "missing runtime start"),
            (alloc::format!("x{start}{start}{body}"), "missing runtime end"),
            (alloc::format!("正文{start}{body}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}{start}{body}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{end}{start}{body}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}{body}{end}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}x{end}"), "ambiguous runtime markers"),
        ] {
            assert_eq!(runtime_region(source.as_bytes()), Err(reason), "{source:?}");
        }

        let proof = include_str!("native_proof.rs");
        let original = proof.split_once(start).unwrap().1.split_once(end).unwrap().0;
        let (begin, close) = runtime_region(proof.as_bytes()).unwrap();
        assert_eq!(&proof[begin..close], original);
    }

    #[test]
    fn annotation_erasure_cannot_discard_a_second_statement() {
        let proof = include_str!("native_proof.rs");
        for (before, after) in [
            ("// Generated runtime starts here.\n", "// Generated runtime starts here.\n// Generated runtime starts here.\n"),
            ("// End of generated runtime.\n", "// End of generated runtime.\n// End of generated runtime.\n"),
            ("#[cfg(verus_keep_ghost)]\nfn m_row(", "#[cfg(verus_keep_ghost)]\nfn other() {} fn m_row("),
            ("proof! { snapshot initial = r0 }", "proof! { snapshot initial = r0 } let r0=0u64; {}"),
            (", ))]\nfn not(", ", ))] fn extra() {} #[cfg_attr(verus_keep_ghost, verus_spec())]\nfn not("),
        ] {
            let changed = proof.replacen(before, after, 1);
            assert_ne!(proof, changed);
            assert!(extract_prefix(&changed).is_err(), "{after}");
        }
    }
}
