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

pub const ENTRY: &[u8; 11] = &[b'f', b'n', b' ', b'm', b'a', b'i', b'n', b'(', b')', b'{', b'\n'];
pub const END: &[u8; 2] = &[b'}', b'\n'];
pub const LET: &[u8; 5] = &[b'l', b'e', b't', b' ', b'v'];
pub const CALL: &[u8; 8] = b"=m_row(\"";
pub const CLOSE_NAME: &[u8; 2] = &[b'"', b','];
pub const FINISH_ROW: &[u8; 3] = &[b')', b';', b'\n'];
pub const WORD_SUFFIX: &[u8; 3] = &[b'u', b'6', b'4'];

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

// output_line emits the final byte separately from the row punctuation.
pub(crate) proof fn finish_row_lf()
    ensures FINISH_ROW@[2] == b'\n', END@[1] == b'\n', ENTRY@[10] == b'\n',
{}

pub open spec fn letter_or_digit(c: u8) -> bool {
    b'a' <= c <= b'z' || b'0' <= c <= b'9'
}

pub open spec fn mnemonic(name: Seq<u8>) -> bool {
    name.len() > 0 && forall |i: int| 0 <= i < name.len() ==> letter_or_digit(#[trigger] name[i])
}

pub open spec fn well_formed(rows: Seq<Statement>, names: Seq<Seq<u8>>) -> bool {
    forall |i: int| 0 <= i < rows.len() ==> {
        let row = #[trigger] rows[i];
        &&& row.dest == i
        &&& 1 <= row.op <= names.len()
        &&& mnemonic(names[row.op as int - 1])
    }
}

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

/// A prefix of the body, including a possibly incomplete final row.
pub open spec fn embedded(p: Seq<u8>, bytes: Seq<u8>) -> bool {
    p.len() <= bytes.len() && bytes.take(p.len() as int) == p
}

proof fn shorten(p: Seq<u8>, suffix: Seq<u8>, bytes: Seq<u8>)
    requires embedded(p + suffix, bytes),
    ensures embedded(p, bytes),
{
    assert_seqs_equal!(bytes.take(p.len() as int), (p + suffix).take(p.len() as int));
    assert_seqs_equal!((p + suffix).take(p.len() as int), p);
}

proof fn token_at(p: Seq<u8>, t: Seq<u8>, sep: Seq<u8>, bytes: Seq<u8>)
    requires embedded(p + t + sep, bytes), sep.len() > 0,
    ensures
        bytes.subrange(p.len() as int, p.len() as int + t.len()) == t,
        bytes[p.len() as int + t.len()] == sep[0],
{
    let full = p + t + sep;
    assert_seqs_equal!(bytes.subrange(p.len() as int, p.len() as int + t.len()),
        full.subrange(p.len() as int, p.len() as int + t.len()));
    assert_seqs_equal!(full.subrange(p.len() as int, p.len() as int + t.len()), t);
    assert(bytes[p.len() as int + t.len()] == full[p.len() as int + t.len()]);
}

proof fn token_unique(p: Seq<u8>, a: Seq<u8>, b: Seq<u8>, sep: Seq<u8>, bytes: Seq<u8>)
    requires
        embedded(p + a + sep, bytes), embedded(p + b + sep, bytes),
        mnemonic(a), mnemonic(b), sep.len() > 0, !letter_or_digit(sep[0]),
    ensures a == b,
{
    token_at(p, a, sep, bytes);
    token_at(p, b, sep, bytes);
    if a.len() < b.len() {
        assert(b[a.len() as int] == bytes[p.len() as int + a.len()]);
    }
    if b.len() < a.len() {
        assert(a[b.len() as int] == bytes[p.len() as int + b.len()]);
    }
}

proof fn operand_token(arg: Operand)
    ensures mnemonic(operand_bytes(arg)),
{
    let t = operand_bytes(arg);
    match arg {
        Operand::Literal(n) => {
            decimal_law(n);
            assert forall |j: int| 0 <= j < t.len() implies letter_or_digit(#[trigger] t[j]) by {
                if j < decimal(n).len() {
                    assert(t[j] == decimal(n)[j]);
                } else {
                    let k = j - decimal(n).len();
                    assert(t[j] == WORD_SUFFIX@[k]);
                    assert(WORD_SUFFIX@[0] == b'u');
                    assert(WORD_SUFFIX@[1] == b'6');
                    assert(WORD_SUFFIX@[2] == b'4');
                    if k == 0 {} else if k == 1 {} else { assert(k == 2); }
                }
            }
        },
        Operand::Prior(n) => {
            decimal_law(n);
            assert forall |j: int| 0 <= j < t.len() implies letter_or_digit(#[trigger] t[j]) by {
                if j == 0 { assert(t[j] == b'v'); }
                else { assert(t[j] == decimal(n)[j-1]); }
            }
        },
    }
}

proof fn same_operand(p: Seq<u8>, a: Operand, b: Operand, sep: Seq<u8>, bytes: Seq<u8>)
    requires
        embedded(p + operand_bytes(a) + sep, bytes),
        embedded(p + operand_bytes(b) + sep, bytes),
        sep.len() > 0, !letter_or_digit(sep[0]),
    ensures a == b,
{
    operand_token(a);
    operand_token(b);
    token_unique(p, operand_bytes(a), operand_bytes(b), sep, bytes);
    operand_injective(a, b);
}

/// Keep the previous rows in the prefix while peeling each token from the right.
proof fn peel(p: Seq<u8>, t: Seq<u8>, sep: Seq<u8>, bytes: Seq<u8>)
    requires embedded(p + (t + sep), bytes),
    ensures embedded(p + t + sep, bytes), embedded(p + t, bytes),
{
    assert_seqs_equal!(p + (t + sep), p + t + sep);
    shorten(p + t, sep, bytes);
}

spec fn before_name(row: Statement) -> Seq<u8> {
    LET@ + decimal(row.dest as u64) + CALL@
}

spec fn before_op(row: Statement, name: Seq<u8>) -> Seq<u8> {
    before_name(row) + name + CLOSE_NAME@ + decimal(row.dest as u64) + seq![b',']
}

spec fn before_x(row: Statement, name: Seq<u8>) -> Seq<u8> {
    before_op(row, name) + decimal(row.op) + seq![b',']
}

spec fn before_y(row: Statement, name: Seq<u8>) -> Seq<u8> {
    before_x(row, name) + operand_bytes(row.x) + seq![b',']
}

spec fn before_z(row: Statement, name: Seq<u8>) -> Seq<u8> {
    before_y(row, name) + operand_bytes(row.y) + seq![b',']
}

proof fn row_tokens(p: Seq<u8>, r: Statement, name: Seq<u8>, bytes: Seq<u8>)
    requires embedded(p + statement_bytes(r, name), bytes),
    ensures
        embedded(p + LET@, bytes),
        embedded(p + before_name(r) + name + CLOSE_NAME@, bytes),
        embedded(p + before_op(r, name) + decimal(r.op) + seq![b','], bytes),
        embedded(p + before_x(r, name) + operand_bytes(r.x) + seq![b','], bytes),
        embedded(p + before_y(r, name) + operand_bytes(r.y) + seq![b','], bytes),
        embedded(p + before_z(r, name) + operand_bytes(r.z) + FINISH_ROW@, bytes),
{
    let comma = seq![b','];
    let dest = decimal(r.dest as u64);
    let z = before_z(r, name);
    let y = before_y(r, name);
    let x = before_x(r, name);
    let op = before_op(r, name);
    let label = before_name(r);
    peel(p, z + operand_bytes(r.z), FINISH_ROW@, bytes);
    peel(p, z, operand_bytes(r.z), bytes);
    peel(p, y + operand_bytes(r.y), comma, bytes);
    peel(p, y, operand_bytes(r.y), bytes);
    peel(p, x + operand_bytes(r.x), comma, bytes);
    peel(p, x, operand_bytes(r.x), bytes);
    peel(p, op + decimal(r.op), comma, bytes);
    peel(p, op, decimal(r.op), bytes);
    peel(p, label + name + CLOSE_NAME@ + dest, comma, bytes);
    peel(p, label + name + CLOSE_NAME@, dest, bytes);
    peel(p, label + name, CLOSE_NAME@, bytes);
    peel(p, label, name, bytes);
    peel(p, LET@ + dest, CALL@, bytes);
    peel(p, LET@, dest, bytes);
}

proof fn row_unique(p: Seq<u8>, a: Statement, b: Statement, x: Seq<u8>, y: Seq<u8>, bytes: Seq<u8>)
    requires
        a.dest == b.dest, mnemonic(x), mnemonic(y),
        embedded(p + statement_bytes(a, x), bytes), embedded(p + statement_bytes(b, y), bytes),
    ensures a == b, x == y,
{
    row_tokens(p, a, x, bytes);
    row_tokens(p, b, y, bytes);
    token_unique(p + before_name(a), x, y, CLOSE_NAME@, bytes);
    let comma = seq![b','];
    decimal_law(a.op);
    decimal_law(b.op);
    assert(mnemonic(decimal(a.op)));
    assert(mnemonic(decimal(b.op)));
    token_unique(p + before_op(a, x), decimal(a.op), decimal(b.op), comma, bytes);
    assert(a.op == b.op);
    same_operand(p + before_x(a, x), a.x, b.x, comma, bytes);
    same_operand(p + before_y(a, x), a.y, b.y, comma, bytes);
    same_operand(p + before_z(a, x), a.z, b.z, FINISH_ROW@, bytes);
}

proof fn next_record(rows: Seq<Statement>, names: Seq<Seq<u8>>, i: nat)
    requires i <= rows.len(),
    ensures ({
        let p = entries(rows, names, i);
        let body = statement_body(rows, names);
        &&& i == rows.len() ==> body == p + END@
        &&& i < rows.len() ==> {
            let row = rows[i as int];
            let line = statement_bytes(row, names[row.op as int - 1]);
            &&& entries(rows, names, i+1) == p + line
            &&& embedded(p + line, body)
            &&& embedded(p + LET@, body)
        }
    }),
{
    if i < rows.len() {
        let p = entries(rows, names, i);
        let through = entries(rows, names, i+1);
        let body = statement_body(rows, names);
        framed_entry(rows, names, i+1, rows.len());
        assert_seqs_equal!(body.take(through.len() as int),
            entries(rows, names, rows.len()).take(through.len() as int));
        let row = rows[i as int];
        let name = names[row.op as int - 1];
        assert(through == p + statement_bytes(row, name));
        row_tokens(p, row, name, body);
    }
}

proof fn not_end(p: Seq<u8>)
    ensures !embedded(p + LET@, p + END@),
{
    assert(LET@.len() > END@.len());
}

/// The common prefix grows by exactly one complete statement on each side.
proof fn common_rows(a: Seq<Statement>, b: Seq<Statement>, names: Seq<Seq<u8>>, i: nat)
    requires
        well_formed(a, names), well_formed(b, names),
        statement_body(a, names) == statement_body(b, names),
        i <= a.len(),
    ensures
        i <= b.len(),
        entries(a, names, i) == entries(b, names, i),
        a.take(i as int) == b.take(i as int),
        i == a.len() ==> i == b.len(),
    decreases i,
{
    let bytes = statement_body(a, names);
    if i > 0 {
        let j = (i-1) as nat;
        common_rows(a, b, names, j);
        next_record(a, names, j);
        next_record(b, names, j);
        let p = entries(a, names, j);
        if j == b.len() { not_end(p); }
        let x = a[j as int];
        let y = b[j as int];
        row_unique(p, x, y, names[x.op as int - 1], names[y.op as int - 1], bytes);
        assert_seqs_equal!(a.take(i as int), b.take(i as int), k => {
            if k < j {
                assert(a.take(j as int)[k] == b.take(j as int)[k]);
            }
        });
    } else {
        assert_seqs_equal!(a.take(0), b.take(0));
    }
    if i == a.len() && i < b.len() {
        next_record(b, names, i);
        not_end(entries(b, names, i));
    }
}

pub proof fn body_unique(a: Seq<Statement>, b: Seq<Statement>, names: Seq<Seq<u8>>)
    requires
        well_formed(a, names), well_formed(b, names),
        statement_body(a, names) == statement_body(b, names),
    ensures a == b,
{
    common_rows(a, b, names, a.len());
    assert_seqs_equal!(a, a.take(a.len() as int));
    assert_seqs_equal!(b, b.take(b.len() as int));
}

pub open spec fn decodes(bytes: Seq<u8>, rows: Seq<Statement>, names: Seq<Seq<u8>>) -> bool {
    well_formed(rows, names) && bytes == statement_body(rows, names)
}

pub open spec fn exact_entry(bytes: Seq<u8>, nodes: Seq<RawNode>, names: Seq<Seq<u8>>) -> bool {
    &&& decodes(bytes, canonical_statements(nodes), names)
    &&& forall |other: Seq<Statement>| #[trigger] decodes(bytes, other, names)
        ==> other == canonical_statements(nodes)
}

pub(crate) proof fn unique_entry(bytes: Seq<u8>, nodes: Seq<RawNode>, names: Seq<Seq<u8>>)
    requires decodes(bytes, canonical_statements(nodes), names),
    ensures exact_entry(bytes, nodes, names),
{
    assert forall |other: Seq<Statement>| #[trigger] decodes(bytes, other, names)
        implies other == canonical_statements(nodes) by {
        body_unique(other, canonical_statements(nodes), names);
    }
}

/// The trace may come from any parse in the accepted entry grammar.
pub(crate) proof fn decoded_trace(
    nodes: Seq<RawNode>, names: Seq<Seq<u8>>, bytes: Seq<u8>, parsed: Seq<Statement>,
    goals: Seq<Goal>, trace: Seq<Goal>, outputs: Seq<u64>,
)
    requires
        exact_entry(bytes, nodes, names),
        decodes(bytes, parsed, names),
        closed(nodes, goals),
        trace.len() == parsed.len(), outputs.len() == parsed.len(),
        run_prefix(parsed, trace, outputs, parsed.len() as int),
    ensures rendered(nodes, parsed), trace == goals, observations(parsed, outputs, goals),
{
    assert(parsed == canonical_statements(nodes));
    checked_body_trace(nodes, names, bytes, goals, trace, outputs);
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
        offset + expected.len() <= actual.len()
            && actual@.subrange(offset as int, offset + expected.len()) == expected@ ==> result.is_ok(),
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

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok <==> mnemonic(name@),
))]
fn is_mnemonic(name: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= name.len(),
            forall |j: int| 0 <= j < i ==> letter_or_digit(#[trigger] name@[j]),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let c = name[i];
        if !(b'a' <= c && c <= b'z' || b'0' <= c && c <= b'9') {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!letter_or_digit(name@[i as int])); }
            return false;
        }
        i += 1;
    }
    i != 0
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn body_prefix(rows: Seq<Statement>, labels: Seq<Seq<u8>>, n: nat)
    requires n <= rows.len(),
    ensures embedded(entries(rows, labels, n), statement_body(rows, labels)),
{
    framed_entry(rows, labels, n, rows.len());
    let full = entries(rows, labels, rows.len());
    let k = entries(rows, labels, n).len() as int;
    assert_seqs_equal!(statement_body(rows, labels).take(k), full.take(k));
}

/// Keep expansion of the row grammar out of the byte scanner.
#[verifier::spinoff_prover]
proof fn decoded_row(actual: Seq<u8>, nodes: Seq<RawNode>, labels: Seq<Seq<u8>>,
    row: int, offset: int)
    requires
        0 <= row < nodes.len(), 0 <= offset <= actual.len(),
        actual.take(offset) == entries(canonical_statements(nodes), labels, row as nat),
        decodes(actual, canonical_statements(nodes), labels),
    ensures ({
        let op = nodes[row].op;
        let name = labels[op as int - 1];
        let line = statement_bytes(statement(nodes[row], row), name);
        &&& 1 <= op <= labels.len() && mnemonic(name)
        &&& offset + line.len() <= actual.len()
        &&& actual.subrange(offset, offset + line.len()) == line
    }),
{
    let rows = canonical_statements(nodes);
    assert(rows[row] == statement(nodes[row], row));
    assert(offset == row_offset(rows, labels, row as nat));
    statement_at(actual, rows, labels, row);
    body_prefix(rows, labels, (row + 1) as nat);
}

#[verifier::spinoff_prover]
proof fn matched_row(actual: Seq<u8>, nodes: Seq<RawNode>, labels: Seq<Seq<u8>>,
    row: int, offset: int, end: int)
    requires
        0 <= row < nodes.len(), 0 <= offset <= end <= actual.len(),
        1 <= nodes[row].op <= labels.len(),
        actual.take(offset) == entries(canonical_statements(nodes), labels, row as nat),
        actual.subrange(offset, end) == statement_bytes(statement(nodes[row], row),
            labels[nodes[row].op as int - 1]),
    ensures actual.take(end) == entries(canonical_statements(nodes), labels, (row + 1) as nat),
{
    let rows = canonical_statements(nodes);
    assert(rows[row] == statement(nodes[row], row));
    assert_seqs_equal!(actual.take(end), actual.take(offset) + actual.subrange(offset, end));
}

#[verifier::spinoff_prover]
proof fn body_end(actual: Seq<u8>, rows: Seq<Statement>, labels: Seq<Seq<u8>>, offset: int)
    requires 0 <= offset <= actual.len(),
        actual.take(offset) == entries(rows, labels, rows.len()),
    ensures
        decodes(actual, rows, labels) ==> offset + END@.len() == actual.len()
            && actual.subrange(offset, actual.len() as int) == END@,
        actual.subrange(offset, actual.len() as int) == END@ ==> actual == statement_body(rows, labels),
{
    if decodes(actual, rows, labels) {
        assert(offset == entries(rows, labels, rows.len()).len());
        assert_seqs_equal!(actual.subrange(offset, actual.len() as int), END@);
    }
    assert_seqs_equal!(actual, actual.take(offset) + actual.subrange(offset, actual.len() as int));
}
}

/// Scan the actual entry with the graph's raw operands, before resolving references.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        decodes(actual@, canonical_statements(nodes@), catalogue(names@)) ==> result.is_ok(),
        result.is_ok() ==> {
            let rows = canonical_statements(nodes@);
            &&& rendered(nodes@, rows)
            &&& well_formed(rows, catalogue(names@))
            &&& actual@ == statement_body(rows, catalogue(names@))
            &&& forall |i:int| 0 <= i < nodes.len() ==> 1 <= (#[trigger] nodes@[i]).op <= names.len()
        },
))]
fn check_body(actual: &[u8], nodes: &[RawNode], names: &[&[u8]]) -> Result<(), BodyError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        if decodes(actual@, canonical_statements(nodes@), catalogue(names@)) {
            body_prefix(canonical_statements(nodes@), catalogue(names@), 0);
            assert(actual@.subrange(0, ENTRY@.len() as int) == ENTRY@);
        }
    }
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
            forall |i: int| 0 <= i < row ==> mnemonic(labels[(#[trigger] rows[i]).op as int - 1]),
            forall |i:int| 0 <= i < row ==> 1 <= (#[trigger] nodes@[i]).op <= names.len(),
        decreases nodes.len() - row,
    ))]
    while row < nodes.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            if decodes(actual@, rows, labels) {
                decoded_row(actual@, nodes@, labels, row as int, offset as int);
            }
        }
        let node = nodes[row];
        if node.op == 0 || node.op > names.len() as u64 {
            return Err(BodyError::UnknownOpcode(row));
        }
        let name = names[(node.op - 1) as usize];
        if !is_mnemonic(name) {
            return Err(BodyError::UnknownOpcode(row));
        }
        let expected = encode_row(node, row, name);
        let end = match compare_piece(actual, offset, &expected, Part::Row(row)) {
            Ok(end) => end,
            Err(err) => return Err(BodyError::Bytes(err)),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            matched_row(actual@, nodes@, labels, row as int, offset as int, end as int);
        }
        offset = end;
        row += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        body_end(actual@, rows, labels, offset as int);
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
        forall |k: int| #[trigger] sole_entry(reference@, k)
            ==> result.is_ok() && result.unwrap() == k,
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
                #[cfg(verus_keep_ghost)]
                proof! { assert(entry_at(reference@, i as int)); }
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
    ensures
        forall |k: int| #[trigger] sole_entry(reference@, k)
            && decodes(actual@.skip(k), canonical_statements(nodes@), catalogue(names@))
            && k <= actual.len() && actual@.take(k) == reference@.take(k) ==> result.is_ok(),
        result.is_ok() ==> {
            let head = result.unwrap()@;
            let rows = canonical_statements(nodes@);
            &&& sole_entry(reference@, head.len() as int)
            &&& exact_entry(actual@.skip(head.len() as int), nodes@, catalogue(names@))
            &&& head == reference@.take(head.len() as int)
            &&& actual@ == head + statement_body(rows, catalogue(names@))
            &&& rendered(nodes@, rows)
            &&& well_formed(rows, catalogue(names@))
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
    #[cfg(verus_keep_ghost)]
    proof! { assert(sole_entry(reference@, split as int)); }
    let head = &actual[..split.min(actual.len())];
    if let Some(i) = first_difference(&reference[..split], head) {
        return Err(ProgramError::Prefix(i));
    }
    let body = &actual[split..];
    match check_body(body, nodes, names) {
        Ok(()) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert_seqs_equal!(actual@, head@ + body@);
                assert_seqs_equal!(actual@.skip(head.len() as int), body@);
                unique_entry(body@, nodes@, catalogue(names@));
            }
            Ok(head)
        }
        Err(error) => Err(ProgramError::Body(split, error)),
    }
}
