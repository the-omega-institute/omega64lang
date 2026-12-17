//! Exact byte grammar for the generated business entry and its rows.
use crate::audit_rules::first_difference;
#[cfg(verus_keep_ghost)]
use crate::business_graph::{
    closed, graph_equivalence, observations, rendered, run_prefix, statement, Operand, Statement,
};
use crate::business_graph::{reference_slot, RawNode};
#[cfg(verus_keep_ghost)]
use crate::native_k5::Goal;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::assert_seqs_equal;

pub const ENTRY: &[u8; 11] = b"fn main(){\n";
pub const END: &[u8; 2] = b"}\n";
pub const LET: &[u8; 5] = b"let v";
pub const CALL: &[u8; 8] = b"=m_row(\"";
pub const CLOSE_NAME: &[u8; 2] = b"\",";
pub const FINISH_ROW: &[u8; 3] = b");\n";
pub const WORD_SUFFIX: &[u8; 3] = b"u64";

#[derive(Clone, Copy, Debug)]
pub enum Part {
    Entry,
    Row(usize),
    End,
    Trailing,
}

#[derive(Clone, Copy, Debug)]
pub struct Difference {
    pub part: Part,
    pub offset: usize,
    pub expected: Option<u8>,
}

#[derive(Clone, Copy, Debug)]
pub enum BodyError {
    UnknownOpcode(usize),
    Bytes(Difference),
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn decimal(n: u64) -> Seq<u8>
    decreases n,
{
    let digit = (48 + n % 10) as u8;
    if n < 10 { seq![digit] } else { decimal(n / 10).push(digit) }
}

pub open spec fn decimal_value(digits: Seq<u8>) -> int
    decreases digits.len(),
{
    if digits.len() == 0 { 0 }
    else { 10 * decimal_value(digits.drop_last()) + digits.last() as int - 48 }
}

/// A rendered word is a nonempty canonical token with its original value.
pub proof fn decimal_law(n: u64)
    ensures
        decimal(n).len() > 0,
        n == 0 ==> decimal(n) == seq![b'0'],
        n != 0 ==> b'1' <= decimal(n)[0] <= b'9',
        forall |i: int| 0 <= i < decimal(n).len() ==> b'0' <= (#[trigger] decimal(n)[i]) <= b'9',
        decimal_value(decimal(n)) == n,
    decreases n,
{
    let d = decimal(n);
    reveal_with_fuel(decimal_value, 2);
    if n >= 10 {
        let head = decimal(n / 10);
        let digit = (48 + n % 10) as u8;
        decimal_law(n / 10);
        assert(d == head.push(digit));
        assert_seqs_equal!(d.drop_last(), head);
        assert(d.last() == digit);
        assert forall |i: int| 0 <= i < d.len() implies b'0' <= #[trigger] d[i] <= b'9' by {
            if i < head.len() { assert(d[i] == head[i]); }
        };
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int, 10);
        assert(decimal_value(d) == 10 * decimal_value(head) + digit as int - 48);
    } else {
        assert_seqs_equal!(d.drop_last(), Seq::<u8>::empty());
        assert(d.last() == (48 + n % 10) as u8);
    }
}

pub proof fn operand_injective(a: Operand, b: Operand)
    requires operand_bytes(a) == operand_bytes(b),
    ensures a == b,
{
    match (a, b) {
        (Operand::Literal(x), Operand::Literal(y)) => {
            assert_seqs_equal!(operand_bytes(a), decimal(x) + WORD_SUFFIX@);
            assert_seqs_equal!(operand_bytes(b), decimal(y) + WORD_SUFFIX@);
            assert((decimal(x) + WORD_SUFFIX@).len() == (decimal(y) + WORD_SUFFIX@).len());
            decimal_law(x);
            decimal_law(y);
            assert(decimal(x).len() == decimal(y).len());
            assert_seqs_equal!((decimal(x) + WORD_SUFFIX@).take(decimal(x).len() as int), decimal(x));
            assert_seqs_equal!((decimal(y) + WORD_SUFFIX@).take(decimal(y).len() as int), decimal(y));
            assert_seqs_equal!(decimal(x), decimal(y));
        },
        (Operand::Prior(x), Operand::Prior(y)) => {
            assert_seqs_equal!(operand_bytes(a), seq![b'v'] + decimal(x));
            assert_seqs_equal!(operand_bytes(b), seq![b'v'] + decimal(y));
            assert((seq![b'v'] + decimal(x)).len() == (seq![b'v'] + decimal(y)).len());
            decimal_law(x);
            decimal_law(y);
            assert(decimal(x).len() == decimal(y).len());
            assert_seqs_equal!((seq![b'v'] + decimal(x)).skip(1), decimal(x));
            assert_seqs_equal!((seq![b'v'] + decimal(y)).skip(1), decimal(y));
            assert_seqs_equal!(decimal(x), decimal(y));
        },
        (Operand::Literal(x), Operand::Prior(i)) => {
            decimal_law(x);
            assert(operand_bytes(a) == decimal(x) + WORD_SUFFIX@);
            assert(operand_bytes(b) == seq![b'v'] + decimal(i));
            assert(operand_bytes(a)[0] == decimal(x)[0]);
            assert(operand_bytes(b)[0] == b'v');
        },
        (Operand::Prior(i), Operand::Literal(y)) => {
            decimal_law(y);
            assert(operand_bytes(a) == seq![b'v'] + decimal(i));
            assert(operand_bytes(b) == decimal(y) + WORD_SUFFIX@);
            assert(operand_bytes(a)[0] == b'v');
            assert(operand_bytes(b)[0] == decimal(y)[0]);
        },
    }
}

proof fn framed_entry(rows: Seq<Statement>, names: Seq<Seq<u8>>, i: nat, j: nat)
    requires i <= j <= rows.len(),
    ensures entries(rows, names, i).len() <= entries(rows, names, j).len(),
        entries(rows, names, j).take(entries(rows, names, i).len() as int) == entries(rows, names, i),
    decreases j,
{
    if i < j {
        let previous = entries(rows, names, (j - 1) as nat);
        framed_entry(rows, names, i, (j - 1) as nat);
        assert_seqs_equal!(entries(rows, names, j).take(entries(rows, names, i).len() as int), previous.take(entries(rows, names, i).len() as int));
    }
}

pub open spec fn row_offset(rows: Seq<Statement>, names: Seq<Seq<u8>>, i: nat) -> int {
    entries(rows, names, i).len() as int
}

/// Isolate the exact byte interval of any row in an accepted file.
pub proof fn statement_at(bytes: Seq<u8>, rows: Seq<Statement>, names: Seq<Seq<u8>>, i: int)
    requires bytes == statement_body(rows, names), 0 <= i < rows.len(),
    ensures bytes.subrange(row_offset(rows, names, i as nat), row_offset(rows, names, (i+1) as nat))
        == statement_bytes(rows[i], names[rows[i].op as int - 1]),
{
    let before = entries(rows, names, i as nat);
    let through = entries(rows, names, (i+1) as nat);
    let full = entries(rows, names, rows.len());
    framed_entry(rows, names, (i+1) as nat, rows.len());
    assert_seqs_equal!(bytes.subrange(before.len() as int, through.len() as int), through.subrange(before.len() as int, through.len() as int));
    assert(through == before + statement_bytes(rows[i], names[rows[i].op as int - 1]));
    assert_seqs_equal!(through.subrange(before.len() as int, through.len() as int), statement_bytes(rows[i], names[rows[i].op as int - 1]));
}

pub open spec fn operand_bytes(arg: Operand) -> Seq<u8> {
    match arg {
        Operand::Literal(n) => decimal(n) + WORD_SUFFIX@,
        Operand::Prior(i) => seq![b'v'] + decimal(i),
    }
}

pub open spec fn statement_bytes(row: Statement, name: Seq<u8>) -> Seq<u8> {
    LET@ + decimal(row.dest as u64) + CALL@ + name + CLOSE_NAME@
        + decimal(row.dest as u64) + seq![b','] + decimal(row.op)
        + seq![b','] + operand_bytes(row.x)
        + seq![b','] + operand_bytes(row.y)
        + seq![b','] + operand_bytes(row.z) + FINISH_ROW@
}

pub open spec fn catalogue(names: Seq<&[u8]>) -> Seq<Seq<u8>> {
    Seq::new(names.len(), |i: int| names[i]@)
}

pub open spec fn canonical_statements(nodes: Seq<RawNode>) -> Seq<Statement> {
    Seq::new(nodes.len(), |i: int| statement(nodes[i], i))
}

pub open spec fn entries(rows: Seq<Statement>, names: Seq<Seq<u8>>, count: nat) -> Seq<u8>
    decreases count,
{
    if count == 0 {
        ENTRY@
    } else {
        let row = rows[count - 1];
        entries(rows, names, (count - 1) as nat)
            + statement_bytes(row, names[row.op as int - 1])
    }
}

pub open spec fn statement_body(rows: Seq<Statement>, names: Seq<Seq<u8>>) -> Seq<u8> {
    entries(rows, names, rows.len()) + END@
}

/// The byte checker supplies the rendered premise used by the existing graph theorem.
pub(crate) proof fn checked_body_trace(
    nodes: Seq<RawNode>, names: Seq<Seq<u8>>, bytes: Seq<u8>,
    goals: Seq<Goal>, trace: Seq<Goal>, outputs: Seq<u64>,
)
    requires
        bytes == statement_body(canonical_statements(nodes), names),
        closed(nodes, goals),
        trace.len() == nodes.len(), outputs.len() == nodes.len(),
        run_prefix(canonical_statements(nodes), trace, outputs, nodes.len() as int),
    ensures trace == goals, observations(canonical_statements(nodes), outputs, goals),
{
    let rows = canonical_statements(nodes);
    assert(rendered(nodes, rows));
    graph_equivalence(nodes, rows, goals, trace, outputs);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(out)@ == old(out)@ + bytes@,
))]
pub(crate) fn append(out: &mut Vec<u8>, bytes: &[u8]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            out@ == old(out)@ + bytes@.take(i as int),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        out.push(bytes[i]);
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(out)@ == old(out)@ + decimal(n),
    decreases n,
))]
pub(crate) fn write_decimal(out: &mut Vec<u8>, n: u64) {
    if n >= 10 {
        write_decimal(out, n / 10);
    }
    out.push(b'0' + (n % 10) as u8);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires slot < 3,
    ensures final(out)@ == old(out)@ + operand_bytes(crate::business_graph::operand(refs, slot as int, raw)),
))]
fn write_operand(out: &mut Vec<u8>, refs: u64, slot: usize, raw: u64) {
    if reference_slot(refs, slot) {
        out.push(b'v');
        write_decimal(out, raw);
    } else {
        write_decimal(out, raw);
        append(out, WORD_SUFFIX);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out@ == statement_bytes(statement(node, index as int), name@),
))]
fn encode_row(node: RawNode, index: usize, name: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    append(&mut out, LET);
    write_decimal(&mut out, index as u64);
    append(&mut out, CALL);
    append(&mut out, name);
    append(&mut out, CLOSE_NAME);
    write_decimal(&mut out, index as u64);
    out.push(b',');
    write_decimal(&mut out, node.op);
    out.push(b',');
    write_operand(&mut out, node.refs, 0, node.x);
    out.push(b',');
    write_operand(&mut out, node.refs, 1, node.y);
    out.push(b',');
    write_operand(&mut out, node.refs, 2, node.z);
    append(&mut out, FINISH_ROW);
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires offset <= actual.len(),
    ensures
        result.is_ok() ==> {
            let end = result.unwrap() as int;
            &&& end == offset + expected.len()
            &&& end <= actual.len()
            &&& actual@.subrange(offset as int, end) == expected@
        },
        result.is_err() ==> {
            let err = result.unwrap_err();
            &&& offset <= err.offset <= actual.len()
            &&& err.offset < offset + expected.len()
            &&& err.expected == Some(expected@[err.offset as int - offset as int])
            &&& forall |i: int| offset <= i < err.offset ==> #[trigger] actual@[i] == expected@[i-offset]
            &&& (err.offset < actual.len() ==> actual@[err.offset as int] != expected@[err.offset as int - offset as int])
        },
))]
fn compare_piece(
    actual: &[u8],
    offset: usize,
    expected: &[u8],
    part: Part,
) -> Result<usize, Difference> {
    let length = (actual.len() - offset).min(expected.len());
    let end = offset + length;
    let candidate = &actual[offset..end];
    if let Some(i) = first_difference(expected, candidate) {
        return Err(Difference {
            part,
            offset: offset + i,
            expected: Some(expected[i]),
        });
    }
    Ok(end)
}

/// Scan the actual entry with the graph's raw operands, before resolving references.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> {
        let rows = canonical_statements(nodes@);
        &&& rendered(nodes@, rows)
        &&& actual@ == statement_body(rows, catalogue(names@))
        &&& forall |i:int| 0 <= i < nodes.len() ==> 1 <= (#[trigger] nodes@[i]).op <= names.len()
    },
))]
fn check_body(actual: &[u8], nodes: &[RawNode], names: &[&[u8]]) -> Result<(), BodyError> {
    let mut offset = match compare_piece(actual, 0, ENTRY, Part::Entry) {
        Ok(end) => end,
        Err(err) => return Err(BodyError::Bytes(err)),
    };
    let mut row = 0;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost rows = canonical_statements(nodes@); }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost labels = catalogue(names@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant row <= nodes.len(), offset <= actual.len(),
            actual@.take(offset as int) == entries(rows, labels, row as nat),
            rows == canonical_statements(nodes@), labels == catalogue(names@),
            forall |i:int| 0 <= i < row ==> 1 <= (#[trigger] nodes@[i]).op <= names.len(),
        decreases nodes.len() - row,
    ))]
    while row < nodes.len() {
        let node = nodes[row];
        if node.op == 0 || node.op > names.len() as u64 {
            return Err(BodyError::UnknownOpcode(row));
        }
        let expected = encode_row(node, row, names[(node.op - 1) as usize]);
        let end = match compare_piece(actual, offset, &expected, Part::Row(row)) {
            Ok(end) => end,
            Err(err) => return Err(BodyError::Bytes(err)),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert_seqs_equal!(actual@.take(end as int), actual@.take(offset as int) + actual@.subrange(offset as int, end as int));
        }
        offset = end;
        row += 1;
    }
    let end = match compare_piece(actual, offset, END, Part::End) {
        Ok(end) => end,
        Err(err) => return Err(BodyError::Bytes(err)),
    };
    if end != actual.len() {
        return Err(BodyError::Bytes(Difference {
            part: Part::Trailing,
            offset: end,
            expected: None,
        }));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert_seqs_equal!(actual@, actual@.take(offset as int) + actual@.subrange(offset as int, end as int));
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
pub enum ProgramError {
    MissingEntry,
    InvalidEntry,
    Prefix(usize),
    Body(usize, BodyError),
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn entry_at(bytes: Seq<u8>, i: int) -> bool {
    0 <= i && i + ENTRY@.len() <= bytes.len()
    && (i == 0 || bytes[i - 1] == 10)
    && bytes.subrange(i, i + ENTRY@.len()) == ENTRY@
}

pub open spec fn sole_entry(bytes: Seq<u8>, split: int) -> bool {
    0 < split && entry_at(bytes, split)
    && forall |i:int| #[trigger] entry_at(bytes, i) ==> i == split
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> sole_entry(reference@, result.unwrap() as int),
))]
fn entry_offset(reference: &[u8]) -> Result<usize, ProgramError> {
    let mut found = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= reference.len(),
            found == 0 || (0 < found < i && entry_at(reference@, found as int)),
            forall |k: int| 0 <= k < i && #[trigger] entry_at(reference@, k)
                ==> found > 0 && k == found,
        decreases reference.len() - i,
    ))]
    while i < reference.len() {
        if (i == 0 || reference[i - 1] == b'\n') && ENTRY.len() <= reference.len() - i {
            let line = &reference[i..i + ENTRY.len()];
            if first_difference(ENTRY, line).is_none() {
                if i == 0 || found != 0 {
                    return Err(ProgramError::InvalidEntry);
                }
                found = i;
            }
        }
        i += 1;
    }
    if found == 0 { Err(ProgramError::MissingEntry) } else { Ok(found) }
}

/// Compare the complete candidate. Only the receiver's reference selects the boundary.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> {
        let head = result.unwrap()@;
        let rows = canonical_statements(nodes@);
        &&& sole_entry(reference@, head.len() as int)
        &&& head == reference@.take(head.len() as int)
        &&& actual@ == head + statement_body(rows, catalogue(names@))
        &&& rendered(nodes@, rows)
        &&& forall |i:int| 0 <= i < nodes.len() ==> 1 <= (#[trigger] nodes@[i]).op <= names.len()
    },
))]
pub fn check_program<'a>(
    actual: &'a [u8], reference: &[u8], nodes: &[RawNode], names: &[&[u8]],
) -> Result<&'a [u8], ProgramError> {
    let split = match entry_offset(reference) {
        Ok(n) => n,
        Err(error) => return Err(error),
    };
    let head = &actual[..split.min(actual.len())];
    if let Some(i) = first_difference(&reference[..split], head) {
        return Err(ProgramError::Prefix(i));
    }
    let body = &actual[split..];
    match check_body(body, nodes, names) {
        Ok(()) => {
            #[cfg(verus_keep_ghost)]
            proof! { assert_seqs_equal!(actual@, head@ + body@); }
            Ok(head)
        }
        Err(error) => Err(ProgramError::Body(split, error)),
    }
}
