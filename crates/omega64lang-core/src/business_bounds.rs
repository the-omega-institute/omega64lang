//! Resource bounds for the shared business graph renderer.
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_by_self, lemma_div_is_ordered, lemma_fundamental_div_mod, lemma_mod_bound,
    lemma_small_mod,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::lemma_mul_inequality;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::{lemma_pow1, pow};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma_pow2_strictly_increases, lemma_pow2_unfold, pow2};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::business_graph::{Operand, Statement};
#[cfg(verus_keep_ghost)]
use crate::business_render::{decimal, entries, operand_bytes, statement_body, statement_bytes};
#[cfg(verus_keep_ghost)]
use crate::native_k5::{divisions, Goal};

// Byte length checked by render and charged for each copy in a package.
pub const GENESIS_BYTES: u64 = 25_993;

// bootstrap/audit/meter.rs derives these costs from the compiler instructions.
pub const FUEL_PER_SOURCE_BYTE: u64 = 433;
pub const FUEL_PER_PHYSICAL_LINE: u64 = 204;
pub const FUEL_PER_ROW: u64 = 29_240;
pub const FUEL_FIXED: u64 = 155_577;
pub const MACHINE_FUEL_BOUND: u64 = 13_517_623;
pub const COMPILER_FUEL: u64 = 500_000_000;
pub const ORDERED_SCAN_FUEL_BOUND: u64 = 4_500_000;

pub struct FrontLineVisits {
    pub lines: usize,
    pub line_end: usize,
    pub parse: usize,
    pub outer: usize,
    pub inner: usize,
    pub number: usize,
    pub tokens: usize,
    pub rows: usize,
    pub first_bad_width: Option<usize>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(stop =>
    requires start <= source.len(),
    ensures
        start <= stop <= source.len(),
        stop == source.len() || source@[stop as int] == 10,
        forall |i: int| start <= i < stop ==> source@[i] != 10,
))]
fn scan_line_end(source: &[u8], start: usize) -> usize {
    let mut stop = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= stop <= source.len(),
            forall |i: int| start <= i < stop ==> source@[i] != 10,
        decreases source.len() - stop,
    ))]
    while stop != source.len() && source[stop] != b'\n' {
        stop += 1;
    }
    stop
}

struct FieldVisits {
    outer: usize,
    inner: usize,
    number: usize,
    tokens: usize,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (b == 32 || b == 9 || b == 10 || b == 13 || b == 12),
))]
fn field_space(b: u8) -> bool {
    matches!(b, 32 | 9 | 10 | 13 | 12)
}

/// Count loop entries through the first failed digit, or through the
/// closing guard on success. Prefix bytes are outside the number loop.
#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    requires token.len() <= 524288,
    ensures n <= token.len() + 1,
        ({
            let (_, start, radix) = crate::operand_prefix(token@);
            exists |result: Result<u64, crate::NumberError>|
                #[trigger] crate::number_outcome(token@, start, radix, result)
                && n == crate::number_loop_entries(token.len() as int, start as int, result)
        }),
))]
fn operand_visits(token: &[u8]) -> usize {
    use crate::NumberError;
    let (_, start, base) = crate::operand_radix(token);
    let result = crate::number_from(token, start, base);
    #[cfg(verus_keep_ghost)]
    proof! {
        let (_, pos, radix) = crate::operand_prefix(token@);
        assert(pos == start && radix == base);
        assert(crate::number_outcome(token@, pos, radix, result));
    }
    match result {
        Ok(_) => token.len() - start + 1,
        Err(NumberError::Digit(i)) | Err(NumberError::Overflow(i)) => i - start + 1,
        Err(_) => 0,
    }
}

/// Ordinary parse calls fields_of with comments enabled. A fifth
/// token stops the outer loop without another exit guard.
#[cfg_attr(verus_keep_ghost, verus_spec(v =>
    requires start <= end <= source.len(), source.len() <= 524288,
    ensures
        v.outer <= end - start + 1,
        v.tokens <= 5,
        v.tokens == 0 ==> v.number == 0,
        v.number <= end - start + 3,
        v.tokens <= end - start,
        v.inner <= end - start + v.tokens,
))]
fn scan_fields(source: &[u8], start: usize, end: usize) -> FieldVisits {
    let mut i = start;
    let mut outer = 0;
    let mut inner = 0;
    let mut number = 0;
    let mut tokens = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break start <= i <= end <= source.len(), source.len() <= 524288,
            outer <= i - start, inner <= i - start + tokens,
            tokens <= i - start, tokens < 5,
            tokens == 0 ==> number == 0,
            tokens > 0 ==> number <= i - start + tokens - 1,
        ensures outer <= end - start + 1, tokens <= end - start,
            tokens <= 5, inner <= end - start + tokens,
            tokens == 0 ==> number == 0, number <= end - start + 3,
        decreases end - i,
    ))]
    loop {
        outer += 1;
        if i == end || source[i] == b'#' {
            break;
        }
        if field_space(source[i]) {
            i += 1;
        } else {
            let first = i;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant_except_break start <= first <= i <= end <= source.len(), source.len() <= 524288,
                    first < end, source@[first as int] != 35,
                    source@[first as int] != 32, source@[first as int] != 9,
                    source@[first as int] != 10, source@[first as int] != 13,
                    source@[first as int] != 12, inner <= i - start + tokens,
                    tokens < 5, tokens <= first - start, outer <= first - start + 1,
                ensures first < i <= end, inner <= i - start + tokens + 1,
                decreases end - i,
            ))]
            loop {
                inner += 1;
                if i == end || field_space(source[i]) || source[i] == b'#' {
                    break;
                }
                i += 1;
            }
            if tokens > 0 && tokens < 4 {
                number += operand_visits(&source[first..i]);
            }
            tokens += 1;
            if tokens == 5 {
                break;
            }
        }
    }
    FieldVisits { outer, inner, number, tokens }
}

/// Count physical-line and field-loop entries in bootstrap/front.o64.
/// The totals describe a complete scan. A row error can halt it early.
/// The line iterator can advance one past EOF after an unterminated line.
#[cfg_attr(verus_keep_ghost, verus_spec(visits =>
    requires source.len() <= 524288,
    ensures
        visits.lines == source_line_count(source@),
        visits.lines <= source.len(),
        visits.outer <= source.len() + visits.lines,
        visits.inner <= source.len() + visits.tokens,
        visits.tokens <= source.len(),
        visits.rows <= visits.lines,
        visits.number <= source.len() + 3 * visits.rows,
        visits.first_bad_width.is_none() ==> visits.tokens == 4 * visits.rows,
        visits.first_bad_width.is_none() ==> visits.inner <= source.len() + 4 * visits.rows,
        visits.first_bad_width.is_some() ==> 1 <= visits.first_bad_width.unwrap() <= visits.lines,
        visits.parse == visits.lines + 1,
        visits.line_end == source.len() + final_eof_visit(source@),
        visits.line_end <= source.len() + visits.lines,
        forall |rows: nat| rows <= 4096 ==>
            #[trigger] ordinary_fuel(source.len() as nat, visits.lines as nat, rows) <= 469911283,
))]
pub fn ordinary_front_line_visits(source: &[u8]) -> FrontLineVisits {
    let len = source.len();
    let mut cursor = 0;
    let mut lines = 0;
    let mut rows = 0;
    let mut first_bad_width: Option<usize> = None;
    let mut outer = 0;
    let mut inner = 0;
    let mut number = 0;
    let mut tokens = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rows <= lines, number <= cursor + 3 * rows, number <= len + 3 * rows,
            first_bad_width.is_none() ==> tokens == 4 * rows,
            first_bad_width.is_some() ==> 1 <= first_bad_width.unwrap() <= lines,
            outer <= cursor + lines, inner <= cursor + tokens, tokens <= cursor,
            outer <= len + lines, inner <= len + tokens, tokens <= len,
            cursor <= len + 1, lines <= cursor, lines <= len, len == source.len(),
            cursor == 0 <==> lines == 0,
            len <= 524288,
            cursor == 0 || (cursor <= len && source@[cursor as int - 1] == 10)
                || (cursor == len + 1 && len > 0 && source@[len as int - 1] != 10),
            lines == line_feeds(source@, if cursor <= len { cursor as nat } else { len as nat })
                + (if cursor > len { 1nat } else { 0nat }),
        decreases if cursor < len { len - cursor } else { 0 },
    ))]
    while cursor < len {
        let stop = scan_line_end(source, cursor);
        let fields = scan_fields(source, cursor, stop);
        number += fields.number;
        outer += fields.outer;
        inner += fields.inner;
        tokens += fields.tokens;
        if fields.tokens != 0 {
            rows += 1;
            if fields.tokens != 4 && first_bad_width.is_none() {
                first_bad_width = Some(lines + 1);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            no_line_feeds(source@, cursor as nat, stop as nat);
            if stop < len {
                assert(line_feeds(source@, stop as nat + 1) == line_feeds(source@, stop as nat) + 1);
            } else {
                assert(source@[len as int - 1] != 10);
            }
        }
        // Each line scan enters stop - cursor + 1 times, including its
        // exit guard. Advancing by the same amount telescopes the sum.
        cursor = stop + 1;
        lines += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(cursor == len + final_eof_visit(source@));
        assert forall |rows: nat| rows <= 4096 implies
            #[trigger] ordinary_fuel(len as nat, lines as nat, rows) <= 469911283 by {
            ordinary_fuel_fits(len as nat, lines as nat, rows);
        }
    }
    FrontLineVisits {
        lines, line_end: cursor, parse: lines + 1, outer, inner, number, tokens, rows, first_bad_width,
    }
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn line_feeds(source: Seq<u8>, end: nat) -> nat
    decreases end,
{
    if end == 0 { 0 } else {
        line_feeds(source, (end - 1) as nat) + if source[end - 1] == 10 { 1nat } else { 0nat }
    }
}

pub open spec fn final_eof_visit(source: Seq<u8>) -> nat {
    if source.len() > 0 && source[source.len() - 1] != 10 { 1 } else { 0 }
}

pub closed spec fn source_line_count(source: Seq<u8>) -> nat {
    line_feeds(source, source.len()) + final_eof_visit(source)
}

pub(crate) closed spec fn physical_lines_left(source: Seq<u8>, cursor: int) -> int {
    if cursor < source.len() {
        source_line_count(source) - line_feeds(source, cursor as nat)
    } else {
        0
    }
}

pub(crate) proof fn physical_lines_step(source: Seq<u8>, cursor: int, end: int)
    requires 0 <= cursor < source.len(), cursor <= end <= source.len(),
        end < source.len() ==> source[end] == 10,
        forall |i: int| cursor <= i < end ==> #[trigger] source[i] != 10,
    ensures physical_lines_left(source, cursor)
        == 1 + physical_lines_left(source, if end < source.len() { end + 1 } else { end }),
        end == source.len() ==> final_eof_visit(source) == 1,
{
    no_line_feeds(source, cursor as nat, end as nat);
    if end < source.len() {
        assert(line_feeds(source, (end + 1) as nat) == line_feeds(source, end as nat) + 1);
        if end + 1 == source.len() {
            assert(final_eof_visit(source) == 0);
        }
    } else {
        assert(source[source.len() - 1] != 10);
    }
}

pub(crate) proof fn physical_lines_end(source: Seq<u8>)
    ensures physical_lines_left(source, source.len() as int) == 0,
{}

pub(crate) proof fn physical_lines_start(source: Seq<u8>)
    ensures physical_lines_left(source, 0) == source_line_count(source),
{}

pub(crate) proof fn final_eof_has_line(source: Seq<u8>)
    ensures final_eof_visit(source) <= source_line_count(source),
{}

proof fn no_line_feeds(source: Seq<u8>, start: nat, end: nat)
    requires
        start <= end <= source.len(),
        forall |i: int| start <= i < end ==> source[i] != 10,
    ensures line_feeds(source, end) == line_feeds(source, start),
    decreases end,
{
    if start < end {
        no_line_feeds(source, start, (end - 1) as nat);
    }
}

pub(crate) proof fn decimal_bound(word: u64, digits: nat)
    requires 0 < digits, word < pow(10, digits),
    ensures decimal(word).len() <= digits,
    decreases digits,
{
    reveal(pow);
    if word >= 10 {
        let q = word / 10;
        let previous = (digits - 1) as nat;
        lemma_pow1(10);
        lemma_fundamental_div_mod(word as int, 10);
        lemma_mod_bound(word as int, 10);
        assert(digits > 1);
        assert(q < pow(10, previous));
        decimal_bound(q, previous);
    }
}

// Both the Rust destination and ordered index counters fit four digits.
pub(crate) proof fn decimal_counter(word: u64)
    requires word <= 4096,
    ensures decimal(word).len() <= 4,
{
    reveal_with_fuel(pow, 5);
    assert(pow(10, 4) == 10000int);
    decimal_bound(word, 4);
}

pub(crate) proof fn decimal_word(word: u64)
    ensures decimal(word).len() <= 20,
{
    assert(pow(10, 20) == 100000000000000000000int) by(compute_only);
    decimal_bound(word, 20);
}

// This recurrence counts space plus decimal for every remainder appended by
// selectors.o64::clock_board. It includes the final zero.
pub open spec fn clock_bytes(a: u64, b: u64) -> nat
    decreases b,
{
    if b == 0 {
        0
    } else {
        let r = (a % b) as u64;
        1 + decimal(r).len() + clock_bytes(b, r)
    }
}

proof fn two_steps_halve(b: u64, r: u64)
    requires 0 < r < b,
    ensures 2 * ((b % r) as int) < b,
{
    lemma_mod_bound(b as int, r as int);
    if 2 * (r as int) > b {
        let s = (b - r) as nat;
        lemma_small_mod(s, r as nat);
        lemma_fundamental_div_mod(b as int, r as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(
            b as int, r as int, 1, s as int,
        );
    }
}

spec fn clock_allowance(bits: nat) -> int {
    if bits <= 32 { 22 * (bits as int) } else { 704 + 42 * ((bits as int) - 32) }
}

proof fn clock_bound(a: u64, b: u64, bits: nat)
    requires bits <= 64, b < pow2(bits),
    ensures divisions(a, b) <= 2 * bits, clock_bytes(a, b) <= clock_allowance(bits),
    decreases bits,
{
    reveal_with_fuel(clock_bytes, 3);
    reveal_with_fuel(divisions, 3);
    if b > 0 {
        assert(pow2(0) == 1) by(compute_only);
        assert(bits > 0);
        let prev = (bits - 1) as nat;
        lemma_pow2_unfold(bits);
        let r = (a % b) as u64;
        lemma_mod_bound(a as int, b as int);
        let width: int = if bits <= 32 { 10 } else { 20 };
        if bits <= 32 {
            if bits < 32 {
                lemma_pow2_strictly_increases(bits, 32);
            }
            assert(pow2(32) == 4294967296int) by(compute_only);
            assert(pow(10, 10) == 10000000000int) by(compute_only);
            decimal_bound(r, 10);
        } else {
            decimal_word(r);
        }
        assert(decimal(r).len() <= width);
        assert(clock_allowance(bits) == clock_allowance(prev) + 2 * (width + 1));
        if r > 0 {
            let s = (b % r) as u64;
            two_steps_halve(b, r);
            lemma_mod_bound(b as int, r as int);
            if bits <= 32 {
                decimal_bound(s, 10);
            } else {
                decimal_word(s);
            }
            assert(decimal(s).len() <= width);
            assert(s < pow2(prev));
            clock_bound(r, s, prev);
        }
    }
}

pub proof fn ordinary_clock_bound(a: u64, b: u64)
    ensures divisions(a, b) <= 92, clock_bytes(a, b) <= 2048,
{
    assert(pow2(64) == 18446744073709551616int) by(compute_only);
    clock_bound(a, b, 64);
    ordered_clock_bound(a, b);
}

pub proof fn ordinary_clock_attains_bound()
    ensures divisions(7540113804746346429, 12200160415121876738) == 92,
{
    assert(divisions(7540113804746346429, 12200160415121876738) == 92)
        by(compute_only);
}

spec fn fibonacci_pair(index: nat) -> (nat, nat)
    decreases index,
{
    if index == 0 {
        (0, 1)
    } else {
        let (a, b) = fibonacci_pair((index - 1) as nat);
        (b, a + b)
    }
}

spec fn fibonacci(index: nat) -> nat {
    fibonacci_pair(index).0
}

proof fn fibonacci_next(index: nat)
    ensures
        fibonacci(index) <= fibonacci(index + 1),
        fibonacci(index + 2) == fibonacci(index + 1) + fibonacci(index),
    decreases index,
{
    reveal_with_fuel(fibonacci_pair, 3);
    if index > 0 {
        fibonacci_next((index - 1) as nat);
    }
}

proof fn fibonacci_monotone(low: nat, high: nat)
    requires low <= high,
    ensures fibonacci(low) <= fibonacci(high),
    decreases high,
{
    if low < high {
        fibonacci_monotone(low, (high - 1) as nat);
        fibonacci_next((high - 1) as nat);
    }
}

// Positive quotients imply that each preceding dividend is at least
// the sum of the two following positive entries. The last pair is at least
// (2, 1) when the initial pair is strictly ordered.
proof fn euclid_fibonacci(a: u64, b: u64)
    requires 0 < b < a,
    ensures divisions(a, b) >= 1,
        fibonacci((divisions(a, b) + 2) as nat) <= a,
        fibonacci((divisions(a, b) + 1) as nat) <= b,
    decreases b,
{
    reveal_with_fuel(divisions, 2);
    let r = (a % b) as u64;
    lemma_mod_bound(a as int, b as int);
    if r == 0 {
        assert(fibonacci(2) == 1 && fibonacci(3) == 2) by(compute_only);
    } else {
        let q = (a as int) / (b as int);
        lemma_fundamental_div_mod(a as int, b as int);
        lemma_div_by_self(b as int);
        lemma_div_is_ordered(b as int, a as int, b as int);
        assert(q >= 1);
        lemma_mul_inequality(1, q, b as int);
        assert((a as int) == (b as int) * q + (r as int));
        assert((b as int) * q == q * (b as int)) by(nonlinear_arith);
        assert((a as int) >= (b as int) + (r as int));
        euclid_fibonacci(b, r);
        fibonacci_next((divisions(b, r) + 1) as nat);
    }
}

proof fn ordered_clock_bound(a: u64, b: u64)
    ensures divisions(a, b) <= 92,
{
    reveal_with_fuel(divisions, 2);
    assert(fibonacci(94) == 19740274219868223167nat) by(compute_only);
    if 0 < b < a {
        euclid_fibonacci(a, b);
        if divisions(a, b) >= 92 {
            fibonacci_monotone(94, (divisions(a, b) + 2) as nat);
        }
    } else if 0 < a < b {
        lemma_small_mod(a as nat, b as nat);
        euclid_fibonacci(b, a);
        if divisions(b, a) >= 92 {
            fibonacci_monotone(94, (divisions(b, a) + 2) as nat);
        }
    } else if b > 0 {
        assert(a == b || a == 0);
        assert(a % b == 0) by(bit_vector) requires b > 0, a == b || a == 0;
    }
}

proof fn operand_bound(arg: Operand)
    ensures operand_bytes(arg).len() <= 23,
{
    match arg {
        Operand::Literal(word) => decimal_word(word),
        Operand::Prior(row) => decimal_word(row),
    }
}

proof fn statement_bound(row: Statement, name: Seq<u8>)
    requires 0 <= row.dest < 4096, row.op <= 33, name.len() <= 9,
    ensures statement_bytes(row, name).len() <= 110,
{
    assert(pow(10, 2) == 100int) by(compute_only);
    decimal_counter(row.dest as u64);
    decimal_bound(row.op, 2);
    operand_bound(row.x);
    operand_bound(row.y);
    operand_bound(row.z);
}

pub open spec fn ordinal_and_name_bounds(rows: Seq<Statement>, names: Seq<Seq<u8>>) -> bool {
    &&& rows.len() <= 4096
    &&& forall |i: int| 0 <= i < rows.len() ==> {
            &&& (#[trigger] rows[i]).dest == i
            &&& 1 <= rows[i].op <= 33
            &&& rows[i].op <= names.len()
            &&& names[rows[i].op as int - 1].len() <= 9
    }
}

proof fn entries_bound(rows: Seq<Statement>, names: Seq<Seq<u8>>, count: nat)
    requires count <= rows.len(), ordinal_and_name_bounds(rows, names),
    ensures entries(rows, names, count).len() <= 11 + 110 * count,
    decreases count,
{
    if count > 0 {
        let row = rows[count - 1];
        statement_bound(row, names[row.op as int - 1]);
        entries_bound(rows, names, (count - 1) as nat);
    }
}

pub proof fn ordinary_body_bound(rows: Seq<Statement>, names: Seq<Seq<u8>>)
    requires ordinal_and_name_bounds(rows, names),
    ensures statement_body(rows, names).len() <= 13 + 110 * rows.len(),
{
    entries_bound(rows, names, rows.len());
}

// selectors.o64 emits one witness and one sound theorem in each file.
// Each title includes its suffix and takes at most 86 bytes. Charge the
// boards as a pair. A quotient witness uses 21 bytes per borrow column,
// but div_board writes only 20 table entries and 44 padding tokens.
pub open spec fn column_row_bound() -> int {
    let hyp = 9int + 64 * 3;
    let arithmetic = 64int * (18 + 26);
    let logic = 64int * (19 + 19);
    let division = 64int * 21 + 16 * 26 + 4 * 19 + 44 * 3;
    // dictionary emits 64 sum columns, 16 grouped terms and 48 padding tokens.
    let product = 64int * 18 + 16 * 63 + 48 * 3;
    let boards = 2 * 9 + vstd::math::max(
        vstd::math::max(arithmetic, logic), vstd::math::max(division, product));
    let spec_frame = 8int + 2 + 3 + 2;
    let proof_frame = 12int + 5 + 3 + 3 + 4;
    2 * (spec_frame + proof_frame + 2 * (86 + hyp) + boards)
}

// program.nodes has four short fields, refs, seven word fields, eleven
// separators, and a newline before accounting for clock_bytes.
pub open spec fn node_row_bound() -> int { 4int + 6 + 9 + 8 + 1 + 7 * 20 + 11 + 1 }

pub open spec fn ordinary_package_bound(rows: nat, table: nat, runtime: nat) -> int {
    2 * table + runtime + 13 + rows * (column_row_bound() + 110 + node_row_bound() + 2048)
}

pub open spec fn clocks_wire_bytes(goals: Seq<Goal>, count: nat) -> nat
    decreases count,
{
    if count == 0 {
        0
    } else {
        let g = goals[count - 1];
        let extra = if g.op == 14 { clock_bytes(g.x, g.y) } else { 0 };
        clocks_wire_bytes(goals, (count - 1) as nat) + extra
    }
}

pub proof fn clocks_wire_bound(goals: Seq<Goal>, count: nat)
    requires count <= goals.len(),
    ensures clocks_wire_bytes(goals, count) <= 2048 * count,
    decreases count,
{
    if count > 0 {
        let g = goals[count - 1];
        if g.op == 14 {
            ordinary_clock_bound(g.x, g.y);
        }
        clocks_wire_bound(goals, (count - 1) as nat);
    }
}

pub proof fn ordinary_package_fits(rows: nat, table: nat, runtime: nat)
    requires rows <= 4096, table <= 524288, runtime <= 32768,
    ensures
        column_row_bound() == 6900,
        node_row_bound() == 180,
        ordinary_package_bound(rows, table, runtime) <= 38920205,
        ordinary_package_bound(rows, table, runtime) < 50331648,
{
    assert(column_row_bound() + 110 + node_row_bound() + 2048 == 9238);
    assert(ordinary_package_bound(rows, table, runtime)
        == 2 * table + runtime + 13 + 9238 * rows);
}

pub(crate) proof fn genesis_table_fits()
    ensures GENESIS_BYTES <= 524288,
{}

/// Debit of the four files under the field and framing counts of render.o64.
pub proof fn ordinary_artifact_debit(
    rows: Seq<Statement>, names: Seq<Seq<u8>>, goals: Seq<Goal>,
    table: nat, runtime: nat,
)
    requires
        ordinal_and_name_bounds(rows, names),
        rows.len() == goals.len(),
        table <= 524288,
        runtime <= 32768,
    ensures
        2 * table + runtime + statement_body(rows, names).len()
            + rows.len() * (column_row_bound() + node_row_bound())
            + clocks_wire_bytes(goals, goals.len()) < 50331648,
{
    ordinary_body_bound(rows, names);
    clocks_wire_bound(goals, goals.len());
    ordinary_package_fits(rows.len(), table, runtime);
    let count = rows.len() as int;
    assert(column_row_bound() + node_row_bound() == 7080);
    assert(ordinary_package_bound(rows.len(), table, runtime)
        == 2 * table + runtime + 13 + 9238 * count);
}

/// Each step emits a hit and a step. A successful halt emits at least
/// one more hit. At each 128-step boundary the next part starts afresh.
pub proof fn ordered_parts_fit(rows: nat, steps: nat)
    requires 2 * steps + 1 <= rows <= 4096,
    ensures steps / 128 + 1 <= 16,
{}

/// Ordered parts have no clock suffix. Each reconstructed source row
/// is at most 69 bytes and each index record is at most 80 bytes.
pub open spec fn ordered_package_bound(rows: nat, parts: nat, runtime: nat) -> int {
    (2 * GENESIS_BYTES as int + runtime + 13 + 80) * parts
        + rows * (column_row_bound() + node_row_bound() + 110 + 69)
}

pub proof fn ordered_package_fits(rows: nat, parts: nat, runtime: nat)
    requires rows <= 4096, parts <= 16, runtime <= 32768,
    ensures
        ordered_package_bound(rows, parts, runtime) <= 31090416,
        ordered_package_bound(rows, parts, runtime) < 50331648,
        5 * parts + 1 <= 4096,
{
    let overhead = 2 * GENESIS_BYTES as int + runtime as int + 13 + 80;
    lemma_mul_inequality(overhead, 84847, parts as int);
    assert(overhead * parts <= 84847 * parts);
    assert(column_row_bound() + node_row_bound() + 110 + 69 == 7259);
}

pub open spec fn ordered_fuel(input_bytes: nat, rows: nat, parts: nat) -> int {
    FUEL_FIXED as int * parts
        + FUEL_PER_SOURCE_BYTE as int * (input_bytes + 69 * rows)
        + FUEL_PER_PHYSICAL_LINE as int * (4097 + rows)
        + FUEL_PER_ROW as int * rows
        + MACHINE_FUEL_BOUND as int + ORDERED_SCAN_FUEL_BOUND as int
}

pub proof fn ordered_fuel_fits(input_bytes: nat, rows: nat, parts: nat)
    requires input_bytes <= 524288, rows <= 4096, parts <= 16,
    ensures ordered_fuel(input_bytes, rows, parts) <= 491338163,
        ordered_fuel(input_bytes, rows, parts) < COMPILER_FUEL,
{}

/// On a successful parse, fields_of allocates one buffer per physical line
/// and four slices per row. The other input-dependent handle counts are
/// seven for parse_row and up to seven for rust_row. The remaining
/// per-row allowance covers the literals used by the column renderer.
pub proof fn ordinary_handles_fit(
    source_bytes: nat, lines: nat, rows: nat, fixed_handles: nat,
)
    requires lines <= source_bytes <= 524288, rows <= 4096, fixed_handles <= 8192,
    ensures fixed_handles + lines + 41 * rows <= 700416,
{
}

/// VM fuel up to the native publication loop.
pub open spec fn ordinary_fuel(source: nat, lines: nat, rows: nat) -> int {
    FUEL_FIXED as int + FUEL_PER_SOURCE_BYTE as int * source
        + FUEL_PER_PHYSICAL_LINE as int * lines + FUEL_PER_ROW as int * rows
        + MACHINE_FUEL_BOUND as int
}

pub proof fn ordinary_fuel_fits(source: nat, lines: nat, rows: nat)
    requires
        lines <= source <= 524288,
        rows <= 4096,
    ensures
        ordinary_fuel(source, lines, rows) <= 469911283,
        COMPILER_FUEL - ordinary_fuel(source, lines, rows) >= 30088717,
{
}

/// Number of candidate names inspected, residual fuel and whether the loop
/// reached a candidate that was neither skipped nor reported AlreadyExists.
/// A collision at zero fuel terminates before incrementing the attempt index.
pub open spec fn publication_probe(fuel: nat, collisions: nat) -> (nat, nat, bool)
    decreases fuel,
{
    if collisions == 0 {
        (1, fuel, true)
    } else if fuel == 0 {
        (1, 0, false)
    } else {
        let next = publication_probe((fuel - 1) as nat, (collisions - 1) as nat);
        (next.0 + 1, next.1, next.2)
    }
}

/// External I/O can end the search earlier. A candidate reached with zero
/// fuel can still be claimed, because only a skip or collision calls tick.
pub proof fn publication_probe_bound(fuel: nat, collisions: nat)
    ensures
        publication_probe(fuel, collisions).0 <= fuel + 1,
        if collisions <= fuel {
            publication_probe(fuel, collisions) == (collisions + 1, (fuel - collisions) as nat, true)
        } else {
            publication_probe(fuel, collisions) == (fuel + 1, 0nat, false)
        },
    decreases fuel,
{
    if 0 < fuel && 0 < collisions {
        publication_probe_bound((fuel - 1) as nat, (collisions - 1) as nat);
    }
}

/// A finite prefix of fuel + 1 collisions also covers an environment in
/// which no available staging name is ever observed.
pub proof fn ordinary_publication_bound(
    source: nat, lines: nat, rows: nat, spent: nat, collisions: nat,
)
    requires
        lines <= source <= 524288,
        rows <= 4096,
        spent <= ordinary_fuel(source, lines, rows),
    ensures
        ({
            let remaining = (COMPILER_FUEL - spent) as nat;
            let result = publication_probe(remaining, collisions);
            result.0 <= 500000001
                && (collisions <= remaining <==> result.2)
                && (collisions <= 30088717 ==> result.2)
        }),
{
    ordinary_fuel_fits(source, lines, rows);
    publication_probe_bound((COMPILER_FUEL - spent) as nat, collisions);
}

/// The debit counts source and field copies, table and stream copies,
/// the live output buffers, and two recycled column boards.
/// All other fixed charges are explicit. Queued file bytes have a
/// separate output quota in runtime.o64::save_file.
pub open spec fn ordinary_peak_charge(
    source: nat, table: nat, rows: nat, runtime: nat, fixed: nat,
) -> int {
    16 * (source as int) + 10 * (table as int) + 8 * (2 * runtime as int + 13)
        + 2 * 1673 * 8 + (fixed as int) + (rows as int) * ordinary_row_charge()
}

pub open spec fn ordinary_row_charge() -> int {
    let parse_row: int = 1128;
    let rust_literals: int = 208;
    let column_literals: int = 784;
    let word_artifacts = 8 * (110 + node_row_bound() + 2048);
    parse_row + rust_literals + column_literals + word_artifacts + column_row_bound()
}

pub open spec fn ordinary_gross_charge(
    source: nat, table: nat, rows: nat, runtime: nat, fixed: nat,
) -> int {
    ordinary_peak_charge(source, table, rows, runtime, fixed) + 29344 * (rows as int)
}

pub proof fn ordinary_memory_fits(
    source: nat, table: nat, rows: nat, runtime: nat, fixed: nat,
)
    requires
        source <= 524288, table <= 524288, rows <= 4096,
        runtime <= 32768, fixed <= 8388608,
    ensures
        ordinary_peak_charge(source, table, rows, runtime, fixed) <= 136128760,
        ordinary_peak_charge(source, table, rows, runtime, fixed) < 256000000,
        ordinary_gross_charge(source, table, rows, runtime, fixed) <= 256321784,
{
    assert(node_row_bound() == 180);
    assert(column_row_bound() == 6900);
    assert(ordinary_row_charge() == 27724);
    assert((rows as int) * ordinary_row_charge() == 27724 * (rows as int));
    assert(ordinary_peak_charge(source, table, rows, runtime, fixed)
        == 16 * (source as int) + 10 * (table as int) + 16 * (runtime as int)
            + 26872 + (fixed as int) + 27724 * (rows as int));
}

} // verus!
