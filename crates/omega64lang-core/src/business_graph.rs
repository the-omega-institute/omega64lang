//! Composition of closed K5 observations with the generated business statements.

use alloc::vec::Vec;
use crate::{layout, Layout};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
#[cfg(verus_keep_ghost)]
use vstd::bits::nat_count_ones;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::assert_seqs_equal;
#[cfg(verus_keep_ghost)]
use crate::division_proof::{division_domain, division_quotient, division_remainder};

#[derive(Clone, Copy)]
pub struct RawNode {
    pub op: u64,
    pub refs: u64,
    pub x: u64,
    pub y: u64,
    pub z: u64,
}

pub use crate::native_k5::Goal as Observation;
pub use crate::native_proof::replay_value;
#[cfg(verus_keep_ghost)]
pub use crate::native_laws::machine_arity;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObservationError {
    Shape,
    Row(usize),
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires row < goals.len(), slot < 3,
    ensures ok == premise(goals@, row as int, reference_at(refs, slot as int), raw, value),
))]
pub(crate) fn matches_operand(
    goals: &[Observation], row: usize, refs: u64, slot: usize, raw: u64, value: u64,
) -> bool {
    if reference_slot(refs, slot) {
        raw < row as u64 && goals[raw as usize].out == value
    } else {
        raw == value
    }
}

/// Re-establish all graph premises from the receiver's actual slices, even
/// when the private definitions of the frozen checker are not exported.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_ok() <==> closed(nodes@, goals@),
        match result {
            Ok(()) => true,
            Err(ObservationError::Shape) => nodes.len() == 0 || nodes.len() > 4096
                || nodes.len() != goals.len(),
            Err(ObservationError::Row(i)) => i < nodes.len() && nodes.len() == goals.len()
                && !closed_row(nodes@, goals@, i as int)
                && forall |j: int| 0 <= j < i ==> #[trigger] closed_row(nodes@, goals@, j),
        },
))]
pub fn check_observations(nodes: &[RawNode], goals: &[Observation]) -> Result<(), ObservationError> {
    if nodes.is_empty() || nodes.len() > 4096 || goals.len() != nodes.len() {
        return Err(ObservationError::Shape);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < nodes.len() <= 4096, goals.len() == nodes.len(), i <= nodes.len(),
            forall |j: int| 0 <= j < i ==> #[trigger] closed_row(nodes@, goals@, j),
        decreases nodes.len() - i,
    ))]
    while i < nodes.len() {
        let n = nodes[i];
        let g = goals[i];
        if n.op != g.op
            || !matches_operand(goals, i, n.refs, 0, n.x, g.x)
            || !matches_operand(goals, i, n.refs, 1, n.y, g.y)
            || !matches_operand(goals, i, n.refs, 2, n.z, g.z)
            || !crate::native_proof::observation_value(g, n.refs)
        {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!closed_row(nodes@, goals@, i as int)); }
            return Err(ObservationError::Row(i));
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(closed_row(nodes@, goals@, i as int)); }
        i += 1;
    }
    Ok(())
}

/// The three operand slots are x, y and z in that order.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(edge =>
    requires slot < 3,
    ensures edge == reference_at(refs, slot as int),
))]
pub fn reference_slot(refs: u64, slot: usize) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((refs & (1u64 << slot) != 0) ==
            (if slot == 0 { refs & 1 != 0 } else if slot == 1 { refs & 2 != 0 }
             else { refs & 4 != 0 })) by(bit_vector) requires slot < 3;
    }
    refs & (1 << slot) != 0
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewProblem {
    Reference(usize),
    Layout(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewError {
    pub row: usize,
    pub problem: ViewProblem,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires slot < 3,
    ensures out == operand_view(refs, slot as int, raw, prior@, prior@.len() as int),
))]
fn prior_view(
    prior: &[Layout], refs: u64, slot: usize, raw: u64,
) -> Result<Option<Layout>, ViewProblem> {
    if !reference_slot(refs, slot) {
        Ok(None)
    } else if raw < prior.len() as u64 {
        Ok(Some(prior[raw as usize]))
    } else {
        Err(ViewProblem::Reference(slot + 1))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == row_view(node, prior@, prior@.len() as int),
))]
fn checked_view(node: RawNode, prior: &[Layout]) -> Result<Layout, ViewProblem> {
    let x = prior_view(prior, node.refs, 0, node.x)?;
    let y = prior_view(prior, node.refs, 1, node.y)?;
    let z = prior_view(prior, node.refs, 2, node.z)?;
    match layout(node.op, x, y, z) {
        Ok(view) => Ok(view),
        Err(slot) => Err(ViewProblem::Layout(slot)),
    }
}

/// Derive each row's layout from its original literal and reference slots.
/// Report the first row that cannot be typed, with a zero-based row and a
/// one-based operand. K5 checks arity and the numeric premises separately.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match out {
        Ok(views) => views@.len() == nodes@.len() && view_prefix(nodes@, views@),
        Err(error) => first_view_error(nodes@, error),
    },
))]
pub fn graph_views(nodes: &[RawNode]) -> Result<Vec<Layout>, ViewError> {
    let mut views = Vec::with_capacity(nodes.len());
    let mut row = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant row <= nodes.len(), views@.len() == row, view_prefix(nodes@, views@),
        decreases nodes.len() - row,
    ))]
    while row < nodes.len() {
        let node = nodes[row];
        match checked_view(node, &views) {
            Ok(view) => {
                #[cfg(verus_keep_ghost)]
                proof! { extend_view_prefix(nodes@, views@, view); }
                views.push(view);
            }
            Err(problem) => {
                let error = ViewError { row, problem };
                #[cfg(verus_keep_ghost)]
                proof! {
                    let prefix = views@;
                    assert(view_prefix(nodes@, prefix)
                        && row_view(nodes@[row as int], prefix, row as int) == Err(problem));
                    assert(first_view_error(nodes@, error));
                }
                return Err(error);
            }
        }
        row += 1;
    }
    Ok(views)
}

#[cfg(verus_keep_ghost)]
verus! {

use crate::native_k5::{
    Goal, arity, at, kept, lacks, lane, lane_domain, legal, meaning, next_digit, quotient_pair, updated,
};

pub open spec fn reference_at(refs: u64, slot: int) -> bool {
    if slot == 0 { refs & 1 != 0 }
    else if slot == 1 { refs & 2 != 0 }
    else { refs & 4 != 0 }
}

pub open spec fn operand_view(
    refs: u64, slot: int, raw: u64, views: Seq<Layout>, row: int,
) -> Result<Option<Layout>, ViewProblem> {
    if !reference_at(refs, slot) { Ok(None) }
    else if raw < row { Ok(Some(views[raw as int])) }
    else { Err(ViewProblem::Reference((slot + 1) as usize)) }
}

pub open spec fn row_view(
    node: RawNode, views: Seq<Layout>, row: int,
) -> Result<Layout, ViewProblem> {
    match (
        operand_view(node.refs, 0, node.x, views, row),
        operand_view(node.refs, 1, node.y, views, row),
        operand_view(node.refs, 2, node.z, views, row),
    ) {
        (Err(e), _, _) | (_, Err(e), _) | (_, _, Err(e)) => Err(e),
        (Ok(x), Ok(y), Ok(z)) => match crate::layout_spec(node.op, x, y, z) {
            Ok(view) => Ok(view),
            Err(slot) => Err(ViewProblem::Layout(slot)),
        },
    }
}

pub open spec fn view_prefix(nodes: Seq<RawNode>, views: Seq<Layout>) -> bool {
    &&& views.len() <= nodes.len()
    &&& forall |i: int| 0 <= i < views.len() ==>
        row_view(nodes[i], views, i) == Ok(#[trigger] views[i])
}

pub open spec fn first_view_error(nodes: Seq<RawNode>, error: ViewError) -> bool {
    &&& error.row < nodes.len()
    &&& exists |prefix: Seq<Layout>| #[trigger] prefix.len() == error.row
        && view_prefix(nodes, prefix)
        && row_view(nodes[error.row as int], prefix, error.row as int) == Err(error.problem)
}

/// Any two valid prefixes of the same raw graph give the same prior views.
pub proof fn view_prefixes_agree(
    nodes: Seq<RawNode>, a: Seq<Layout>, b: Seq<Layout>, len: int,
)
    requires view_prefix(nodes, a), view_prefix(nodes, b), 0 <= len <= a.len(), len <= b.len(),
    ensures forall |i: int| 0 <= i < len ==> #[trigger] a[i] == b[i],
    decreases len,
{
    if len > 0 {
        let row = len - 1;
        view_prefixes_agree(nodes, a, b, row);
        row_view_prefix(nodes[row], row, a, b);
        assert(row_view(nodes[row], a, row) == Ok(a[row]));
        assert(row_view(nodes[row], b, row) == Ok(b[row]));
        assert forall |i: int| 0 <= i < len implies #[trigger] a[i] == b[i] by {
            if i < row { assert(a[i] == b[i]); }
        }
    }
}

pub(crate) proof fn valid_views_exclude_error(nodes: Seq<RawNode>, views: Seq<Layout>, error: ViewError)
    requires view_prefix(nodes, views), views.len() == nodes.len(), first_view_error(nodes, error),
    ensures false,
{
    let row = error.row as int;
    let prefix = choose |prefix: Seq<Layout>| #[trigger] prefix.len() == row
        && view_prefix(nodes, prefix) && row_view(nodes[row], prefix, row) == Err(error.problem);
    view_prefixes_agree(nodes, views, prefix, row);
    row_view_prefix(nodes[row], row, views, prefix);
    assert(row_view(nodes[row], views, row) == Ok(views[row]));
}

proof fn row_view_prefix(node: RawNode, row: int, a: Seq<Layout>, b: Seq<Layout>)
    requires 0 <= row <= a.len(), row <= b.len(),
        forall |i: int| 0 <= i < row ==> #[trigger] a[i] == b[i],
    ensures row_view(node, a, row) == row_view(node, b, row),
{
    if node.x < row { assert(a[node.x as int] == b[node.x as int]); }
    if node.y < row { assert(a[node.y as int] == b[node.y as int]); }
    if node.z < row { assert(a[node.z as int] == b[node.z as int]); }
}

proof fn extend_view_prefix(nodes: Seq<RawNode>, prior: Seq<Layout>, view: Layout)
    requires view_prefix(nodes, prior), prior.len() < nodes.len(),
        row_view(nodes[prior.len() as int], prior, prior.len() as int) == Ok(view),
    ensures view_prefix(nodes, prior.push(view)),
{
    let longer = prior.push(view);
    assert forall |i: int| 0 <= i < longer.len() implies
        row_view(nodes[i], longer, i) == Ok(#[trigger] longer[i]) by {
        assert forall |j: int| 0 <= j < i implies #[trigger] prior[j] == longer[j] by {}
        row_view_prefix(nodes[i], i, prior, longer);
        if i < prior.len() { assert(prior[i] == longer[i]); }
    }
}


/// A canonical Rust operand is either `<word>u64` or `v<ordinal>`.
pub enum Operand {
    Literal(u64),
    Prior(u64),
}

pub open spec fn operand(refs: u64, slot: int, raw: u64) -> Operand {
    if reference_at(refs, slot) { Operand::Prior(raw) } else { Operand::Literal(raw) }
}

/// A word and an ordinal of the same numeric value are different operands.
pub(crate) proof fn operand_identity(refs_a: u64, refs_b: u64, slot: int, raw_a: u64, raw_b: u64)
    ensures (operand(refs_a, slot, raw_a) == operand(refs_b, slot, raw_b))
        <==> (reference_at(refs_a, slot) == reference_at(refs_b, slot) && raw_a == raw_b),
{
}

pub struct Statement {
    pub dest: int,
    pub op: u64,
    pub x: Operand,
    pub y: Operand,
    pub z: Operand,
}

pub open spec fn statement(node: RawNode, row: int) -> Statement {
    Statement {
        dest: row,
        op: node.op,
        x: operand(node.refs, 0, node.x),
        y: operand(node.refs, 1, node.y),
        z: operand(node.refs, 2, node.z),
    }
}

pub open spec fn rendered(nodes: Seq<RawNode>, statements: Seq<Statement>) -> bool {
    nodes.len() == statements.len()
        && forall |i: int| 0 <= i < nodes.len() ==>
            #[trigger] statements[i] == statement(nodes[i], i)
}

pub open spec fn premise(goals: Seq<Goal>, i: int, edge: bool, raw: u64, value: u64) -> bool {
    if edge { raw < i && goals[raw as int].out == value } else { raw == value }
}

/// Word-level success facts from the pinned K5 check, projected field for field.
pub open spec fn closed_row(nodes: Seq<RawNode>, goals: Seq<Goal>, i: int) -> bool {
    let n = nodes[i];
    let g = goals[i];
    &&& n.op == g.op
    &&& premise(goals, i, reference_at(n.refs, 0), n.x, g.x)
    &&& premise(goals, i, reference_at(n.refs, 1), n.y, g.y)
    &&& premise(goals, i, reference_at(n.refs, 2), n.z, g.z)
    &&& arity(g, n.refs)
    &&& meaning(g)
}

/// Lift a receiver's arithmetic result into the row's word-level relation.
pub proof fn arithmetic_meaning(g: Goal)
    requires
        g.z == 0,
        match g.op {
            22 => g.out as int == (g.x as int + g.y as int) % 0x10000000000000000int,
            23 => g.out as int == (g.x as int * g.y as int) % 0x10000000000000000int,
            24 => g.out as int == (g.x as int - g.y as int) % 0x10000000000000000int,
            32 => g.y == 0 && g.out as int == (0int - g.x as int) % 0x10000000000000000int,
            _ => false,
        },
    ensures meaning(g),
{
    reveal(meaning);
}

/// Lift a receiver's bitwise result into the row's word-level relation.
pub proof fn bitwise_meaning(g: Goal)
    requires
        g.z == 0,
        match g.op {
            21 | 25 => g.out == (g.x & g.y),
            26 => g.out == (g.x | g.y),
            27 => g.out == (g.x ^ g.y),
            _ => false,
        },
    ensures meaning(g),
{
    reveal(meaning);
}

/// Lift a receiver's shift result into the row's word-level relation.
pub proof fn shift_meaning(g: Goal)
    requires
        g.z == 0,
        g.y < 64,
        match g.op {
            28 => g.out == g.x << (g.y as u32),
            29 => g.out == g.x >> (g.y as u32),
            _ => false,
        },
    ensures meaning(g),
{
    reveal(meaning);
}

/// Lift a receiver's checked plane or no11 board into the word-level relation.
pub proof fn board_meaning(g: Goal)
    requires
        g.z == 0,
        match g.op {
            15 => g.x < 64 && g.y < 64 && (g.x & g.y) == g.y,
            19 => g.x == 0 && g.y == 0,
            _ => false,
        },
        forall |i: u64| i < 64 ==> (((#[trigger] (g.out >> i)) & 1) == 1)
            == (if g.op == 15 { (i & g.x) == g.y } else { (i & (i << 1u32)) == 0 }),
    ensures meaning(g),
{
    reveal(meaning);
    let x = g.x;
    let y = g.y;
    if g.op == 15 {
        assert(y & !x == 0) by(bit_vector) requires x & y == y;
    }
    assert forall |i: u64| i < 64 implies #[trigger] at(g,i) by {
        assert((((g.out >> i) & 1) == 1)
            == (if g.op == 15 { (i & x) == y } else { (i & (i << 1u32)) == 0 }));
        if g.op == 19 {
            crate::native_laws::no11_address(i);
        }
    };
}

/// Lift a receiver's checked matrix columns into the closed word relation.
pub proof fn matrix_meaning(g: Goal)
    requires
        g.y == 0,
        g.z == 0,
        1 <= g.op <= 3,
        forall |i: u64| i < 64 ==> (((#[trigger] (g.out >> i)) & 1) == 1)
            == (match g.op {
                1 => ((g.x >> i) & 1) == 1 && i / 8 == i % 8,
                2 => ((g.x >> i) & 1) == 1 && i / 8 != i % 8,
                _ => ((g.x >> (8 * (i % 8) + i / 8) as u64) & 1) == 1,
            }),
    ensures meaning(g),
{
    let out = match g.op {
        1 => g.x & 0x8040201008040201u64,
        2 => g.x & 0x7fbfdfeff7fbfdfeu64,
        _ => crate::native_proof::transpose_board(g.x),
    };
    let reference = Goal { out, ..g };
    crate::native_laws::finish_board(reference);
    reveal(meaning);
    let actual = g.out;
    let x = g.x;
    assert forall |i: u64| i < 64 implies
        #[trigger] ((actual >> i) & 1) == ((out >> i) & 1) by {
        assert(at(reference,i));
        assert((((x >> i) & 1) == 1) == (((x >> i) & 1) != 0)) by(bit_vector);
        let input = ((x >> i) & 1) == 1;
        assert((((g.out >> i) & 1) == 1)
            == (match g.op {
                1 => ((g.x >> i) & 1) == 1 && i / 8 == i % 8,
                2 => ((g.x >> i) & 1) == 1 && i / 8 != i % 8,
                _ => ((g.x >> (8 * (i % 8) + i / 8) as u64) & 1) == 1,
            }));
        let reference_bit = ((out >> i) & 1) == 1;
        if g.op == 1 {
            assert(reference_bit == (input && i / 8 == i % 8));
        } else if g.op == 2 {
            assert(reference_bit == (input && i / 8 != i % 8));
        } else {
            assert(g.op == 3);
            let transposed = (8 * (i % 8) + i / 8) as u64;
            assert((((x >> transposed) & 1) == 1) == (((x >> transposed) & 1) != 0)) by(bit_vector);
            assert(reference_bit == (((x >> transposed) & 1) == 1));
        }
        assert((((actual >> i) & 1) == 1) == reference_bit);
        assert(((actual >> i) & 1) <= 1 && ((out >> i) & 1) <= 1) by(bit_vector);
    };
    bit_suffix(actual, out, 0);
    assert(actual == out) by(bit_vector) requires actual >> 0u64 == out >> 0u64;
    assert(g == reference);
}

/// Lift the field column results into the closed word relation.
pub proof fn field_meaning(g: Goal)
    requires
        g.z == 0,
        match g.op {
            5 => g.y < 64 && g.out == (((g.x & 0xf000000000000000u64)
                | ((g.x & 0x003fffffffffffffu64) << 6u32)) ^ (0x8000000000000000u64 | g.y)),
            16 => g.x < 8 && g.y < 8 && g.out == ((g.x | (g.x << 3u32)) ^ (g.y << 3u32)),
            18 => g.x < 64 && g.y == 0 && g.out == (g.x ^ (g.x >> 3u32)),
            20 => g.y == 0 && g.out == (g.x & 0x0e38e38e38e38e38u64),
            _ => false,
        },
    ensures meaning(g),
{
    let x = g.x;
    let y = g.y;
    match g.op {
        5 => {
            assert((((x & 0xf000000000000000u64) | ((x & 0x003fffffffffffffu64) << 6u32))
                ^ (0x8000000000000000u64 | y))
                == (((x & 0xf000000000000000u64) ^ 0x8000000000000000u64)
                    | ((x & 0x003fffffffffffffu64) << 6u32) | y))
                by (bit_vector) requires y < 64;
        },
        16 => {
            assert(((x | (x << 3u32)) ^ (y << 3u32)) == (x | ((x ^ y) << 3u32)))
                by (bit_vector) requires x < 8, y < 8;
        },
        _ => {},
    }
    crate::native_laws::finish_fields(g);
}

/// Lift the count column results into the closed word relation.
pub proof fn count_meaning(g: Goal)
    requires
        g.y == 0,
        g.z == 0,
        match g.op {
            4 => g.out as nat == nat_count_ones(g.x as nat),
            6 => g.out as int == 30
                - nat_count_ones(((g.x | (g.x >> 1u32)) & 0x0555555555555555u64) as nat) as int,
            17 => g.x < 64 && g.out as nat == nat_count_ones((g.x >> 3u32) as nat),
            _ => false,
        },
    ensures meaning(g),
{
    crate::native_laws::finish_counts(g);
}

/// Lift a division column result into the closed word relation.
pub proof fn division_meaning(g: Goal)
    requires
        division_domain(g.op, g.x, g.y, g.z),
        g.out as int == if g.op == 11 || g.op == 30 {
            division_quotient(g.op, g.x, g.y)
        } else {
            division_remainder(g.op, g.x, g.y)
        },
    ensures meaning(g),
{
    crate::native_laws::finish_division(g);
}

/// Number of Euclidean divisions, including the division giving remainder zero.
pub open spec fn tick_steps(x: u64, y: u64) -> nat
    decreases y,
{
    if y == 0 { 0 } else { 1 + tick_steps(y, (x % y) as u64) }
}

proof fn tick_steps_match(x: u64, y: u64)
    ensures tick_steps(x,y) == crate::native_proof::division_steps(x as int,y as int),
    decreases y,
{
    if y > 0 {
        tick_steps_match(y, (x % y) as u64);
    }
}

/// Lift a receiver's Euclidean trace length into the closed word relation.
pub proof fn tick_meaning(g: Goal)
    requires g.op == 14, g.z == 0, g.y > 0, g.out as nat == tick_steps(g.x,g.y),
    ensures meaning(g),
{
    tick_steps_match(g.x,g.y);
    crate::native_laws::finish_tick(g);
}

/// Lift the CRT column result into the closed word relation.
pub proof fn crt_meaning(g: Goal)
    requires
        g.op == 13,
        g.x < 3,
        g.y < 4,
        g.z < 5,
        g.out as int == (40 * g.x as int + 45 * g.y as int + 36 * g.z as int) % 60,
    ensures meaning(g),
{
    crate::native_laws::finish_fields(g);
}

/// Signed term from lane i of x and lane i XOR z of y, numbered high to low.
pub open spec fn component_contribution(g: Goal, i: u64) -> int {
    crate::native_k5::contribution(g, i)
}

/// Lift the four signed contributions into the closed word relation.
/// Source arity and reference constraints are checked by `closed_row`.
pub proof fn component_meaning(g: Goal)
    requires
        g.op == 9 || g.op == 10 || g.op == 33,
        g.z < 4,
        (g.out as i64) as int == component_contribution(g,0) + component_contribution(g,1)
            + component_contribution(g,2) + component_contribution(g,3),
    ensures meaning(g),
{
    crate::native_laws::finish_component_sum(g);
}

/// Native packed transition for the validation query 0 or result queries 7 and 8.
pub open spec fn transition_value(query: u64, x: u64, y: u64, z: u64) -> u64 {
    crate::native_proof::transition_word(query,x,y,z)
}

/// A ten-bit field, with the least significant lane numbered zero.
pub open spec fn transition_lane(word: u64, i: u32) -> int {
    crate::native_k5::lane(word,i)
}

pub open spec fn transition_lacks(g: Goal, i: u32) -> bool {
    crate::native_k5::lacks(g,i)
}

pub open spec fn transition_next_lane(g: Goal, i: u32) -> int {
    crate::native_k5::next_digit(g,i)
}

pub open spec fn transition_lane_domain(g: Goal) -> bool {
    crate::native_k5::lane_domain(g)
}

pub open spec fn transition_lanes(g: Goal) -> bool {
    crate::native_k5::lanes(g)
}

/// Relate native validation and the selected result to the six-lane semantics.
pub proof fn transition_lane_equivalence(g: Goal)
    requires g.op == 7 || g.op == 8,
    ensures
        (transition_value(0,g.x,g.y,g.z) == 1) == transition_lane_domain(g),
        transition_lane_domain(g) && g.out == transition_value(g.op,g.x,g.y,g.z)
            ==> transition_lanes(g),
{
    crate::native_laws::lane_equivalence(g);
}

/// Lift a validated packed transition into the closed word relation.
pub proof fn transition_meaning(g: Goal)
    requires
        g.op == 7 || g.op == 8,
        transition_value(0,g.x,g.y,g.z) == 1,
        g.out == transition_value(g.op,g.x,g.y,g.z),
    ensures meaning(g),
{
    let inputs = Goal { out: 0, ..g };
    transition_lane_equivalence(inputs);
    assert(arity(inputs,0));
    assert(transition_lane_domain(inputs));
    assert(crate::native_laws::domain(g.op,g.x,g.y,g.z));
    crate::native_laws::finish_lanes(g);
}

pub open spec fn closed(nodes: Seq<RawNode>, goals: Seq<Goal>) -> bool {
    &&& 0 < nodes.len() <= 4096
    &&& goals.len() == nodes.len()
    &&& forall |i: int| 0 <= i < nodes.len() ==> #[trigger] closed_row(nodes, goals, i)
}

/// The modeled K5 premises rule out a missing or forward view reference.
/// This uses the graph relation, independently of the host K5 invocation.
pub proof fn closed_graph_view_error(nodes: Seq<RawNode>, goals: Seq<Goal>, error: ViewError)
    requires closed(nodes, goals), first_view_error(nodes, error),
    ensures matches!(error.problem, ViewProblem::Layout(_)),
{
    let row = error.row as int;
    let prefix = choose |prefix: Seq<Layout>| #[trigger] prefix.len() == error.row
        && view_prefix(nodes, prefix) && row_view(nodes[row], prefix, row) == Err(error.problem);
    assert(closed_row(nodes, goals, row));
}

pub open spec fn resolves(operand: Operand, outputs: Seq<u64>, row: int, value: u64) -> bool {
    match operand {
        Operand::Literal(word) => value == word,
        Operand::Prior(j) => j < row && outputs[j as int] == value,
    }
}

pub open spec fn args_match(s: Statement, outputs: Seq<u64>, row: int, g: Goal) -> bool {
    &&& s.dest == row && s.op == g.op
    &&& resolves(s.x, outputs, row, g.x)
    &&& resolves(s.y, outputs, row, g.y)
    &&& resolves(s.z, outputs, row, g.z)
}

pub open spec fn io(op: u64, x: u64, y: u64, z: u64, out: u64) -> Goal {
    Goal { op, x, y, z, out }
}


/// Numeric domain of the generated row guard. Raw reference validity is
/// checked separately, before resolving any executable arguments.
pub open spec fn row_domain(op: u64, x: u64, y: u64, z: u64) -> bool {
    crate::native_laws::domain(op,x,y,z)
}

/// A padding slot must be a literal zero, even when an earlier row returned zero.
pub open spec fn accepts_slot(op: u64, k: u64, x: u64, edge: bool) -> bool {
    &&& 1 <= op <= 33 && k < 3
    &&& if k >= machine_arity(op) { x == 0 && !edge }
        else { match op {
            5 | 28 | 29 => k != 1 || x < 64,
            10 | 33 => k != 2 || x < 4,
            11 | 12 => x != 0,
            13 => x < 3 + k,
            14 | 30 | 31 => k != 1 || x != 0,
            15 | 17 | 18 => x < 64,
            16 => x < 8,
            _ => true,
        } }
}

/// Only the lane rules and plane inclusion still relate different operands.
pub open spec fn front_operands(g: Goal, refs: u64) -> bool {
    &&& refs < 8
    &&& accepts_slot(g.op, 0, g.x, reference_at(refs, 0))
    &&& accepts_slot(g.op, 1, g.y, reference_at(refs, 1))
    &&& accepts_slot(g.op, 2, g.z, reference_at(refs, 2))
    &&& match g.op {
        7 | 8 => lane_domain(io(g.op, g.x, g.y, g.z, 0)),
        15 => g.x & g.y == g.y,
        _ => true,
    }
}

pub proof fn front_operands_exact(g: Goal, refs: u64)
    ensures front_operands(g, refs) <==>
        arity(g, refs) && row_domain(g.op, g.x, g.y, g.z),
{
    if refs >= 8 || g.op == 0 || g.op > 33 { return; }
    assert((refs & 4 == 0) == (refs < 4)
        && (refs & 6 == 0) == (refs < 2)
        && (refs & 6 == 0) == (refs & 4 == 0 && refs & 2 == 0)
        && (refs == 0) == (refs & 6 == 0 && refs & 1 == 0))
        by(bit_vector) requires refs < 8;
    if g.op == 15 { crate::native_laws::plane_subset(g.x,g.y); }
}

/// The resolved word rule before the replayer attaches reference flags.
pub open spec fn replay_accepts(op: u64, x: u64, y: u64, z: u64, out: u64) -> bool {
    let g = io(op, x, y, z, out);
    arity(g, 0) && meaning(g)
}

/// A checked target supplies a witness that the real row gate must accept.
pub(crate) proof fn checked_domain(g: Goal, refs: u64)
    requires arity(g, refs), meaning(g),
    ensures row_domain(g.op, g.x, g.y, g.z),
{
    reveal(meaning);
    let zero = io(g.op,g.x,g.y,g.z,0);
    assert(arity(zero, 0));
    match g.op {
        7 | 8 => {
            assert forall |i: u32| i < 6 implies #[trigger] legal(zero,i) by {
                assert(legal(g,i));
            }
            if exists |i: u32| i < 6 && #[trigger] lacks(g,i) {
                let i = choose |i: u32| i < 6 && #[trigger] lacks(g,i);
                assert(lacks(zero,i));
                assert(exists |i: u32| i < 6 && #[trigger] lacks(zero,i));
            } else {
                assert forall |i: u32| i < 6 implies #[trigger] next_digit(zero,i) <= 511 by {
                    assert(next_digit(zero,i) == next_digit(g,i));
                    if g.op == 8 {
                        assert(next_digit(g,i) <= 511);
                    } else {
                        assert(updated(g,i));
                        assert(lane(g.out,i) <= 511);
                    }
                }
            }
        },
        11 | 12 | 30 | 31 => {
            let (q, r) = choose |q: u64, r: u64| #[trigger] quotient_pair(g,q,r);
        },
        15 => {
            let x = g.x;
            let y = g.y;
            assert(y < 64) by(bit_vector) requires x < 64, y & !x == 0;
        },
        _ => {},
    }
}

pub open spec fn same_inputs(a: Goal, b: Goal) -> bool {
    a.op == b.op && a.x == b.x && a.y == b.y && a.z == b.z
}

pub open spec fn agrees(outputs: Seq<u64>, goals: Seq<Goal>, len: int) -> bool {
    forall |i: int| 0 <= i < len ==> #[trigger] outputs[i] == goals[i].out
}

pub open spec fn observations(s: Seq<Statement>, outputs: Seq<u64>, goals: Seq<Goal>) -> bool {
    &&& outputs.len() == s.len() && goals.len() == s.len()
    &&& forall |i: int| 0 <= i < s.len() ==>
        #[trigger] args_match(s[i], outputs, i, goals[i])
        && outputs[i] == goals[i].out && meaning(goals[i])
}

pub(crate) proof fn closed_operand(goals: Seq<Goal>, outputs: Seq<u64>, i: int, refs: u64,
    slot: int, raw: u64, value: u64)
    requires
        0 <= i <= outputs.len(), i < goals.len(),
        agrees(outputs, goals, i),
        premise(goals, i, reference_at(refs, slot), raw, value),
    ensures resolves(operand(refs, slot, raw), outputs, i, value),
{
    if reference_at(refs, slot) {
        assert(outputs[raw as int] == goals[raw as int].out);
    }
}

/// The prefix equality discharges all three operands before any native call.
pub(crate) proof fn row_ready(nodes: Seq<RawNode>, goals: Seq<Goal>, outputs: Seq<u64>, i: int)
    requires
        0 <= i < nodes.len(), i < goals.len(), i <= outputs.len(),
        closed_row(nodes, goals, i),
        agrees(outputs, goals, i),
    ensures
        args_match(statement(nodes[i], i), outputs, i, goals[i]),
        row_domain(goals[i].op, goals[i].x, goals[i].y, goals[i].z),
{
    let n = nodes[i];
    let g = goals[i];
    closed_operand(goals, outputs, i, n.refs, 0, n.x, g.x);
    closed_operand(goals, outputs, i, n.refs, 1, n.y, g.y);
    closed_operand(goals, outputs, i, n.refs, 2, n.z, g.z);
    checked_domain(g, n.refs);
}

pub(crate) proof fn inputs_unique(s: Statement, outputs: Seq<u64>, i: int, a: Goal, b: Goal)
    requires args_match(s, outputs, i, a), args_match(s, outputs, i, b),
    ensures same_inputs(a, b),
{
    match s.x { Operand::Literal(_) => {}, Operand::Prior(_) => {} }
    match s.y { Operand::Literal(_) => {}, Operand::Prior(_) => {} }
    match s.z { Operand::Literal(_) => {}, Operand::Prior(_) => {} }
}

/// Calling this proof with the actual m_row return extends the checked prefix.
pub(crate) proof fn row_returned(nodes: Seq<RawNode>, goals: Seq<Goal>, prefix: Seq<u64>, i: int, g: Goal)
    requires
        0 <= i < nodes.len(), i < goals.len(), prefix.len() == i,
        closed_row(nodes, goals, i), agrees(prefix, goals, i),
        args_match(statement(nodes[i], i), prefix, i, g), meaning(g),
    ensures agrees(prefix.push(g.out), goals, i + 1), g.out == goals[i].out,
{
    row_ready(nodes, goals, prefix, i);
    inputs_unique(statement(nodes[i], i), prefix, i, g, goals[i]);
    result_unique(g, goals[i]);
    assert forall |j: int| 0 <= j < i + 1 implies
        #[trigger] prefix.push(g.out)[j] == goals[j].out by {
        if j < i { assert(prefix[j] == goals[j].out); }
    }
}

/// Normal-return trace relation. Forward edges cannot satisfy this relation.
pub open spec fn run_prefix(s: Seq<Statement>, trace: Seq<Goal>, outputs: Seq<u64>, len: int)
    -> bool
{
    0 <= len <= s.len() && len <= trace.len() && len <= outputs.len()
    && forall |i: int| 0 <= i < len ==> {
        &&& #[trigger] args_match(s[i], outputs, i, trace[i])
        &&& outputs[i] == trace[i].out
        &&& meaning(trace[i])
    }
}

proof fn prefix_unique(nodes: Seq<RawNode>, s: Seq<Statement>, goals: Seq<Goal>,
    trace: Seq<Goal>, outputs: Seq<u64>, len: int)
    requires
        closed(nodes, goals),
        rendered(nodes, s),
        run_prefix(s, trace, outputs, len),
    ensures
        agrees(outputs, goals, len),
        forall |i: int| 0 <= i < len ==> #[trigger] trace[i] == goals[i],
    decreases len,
{
    if len > 0 {
        let i = len - 1;
        assert forall |j: int| 0 <= j < i implies {
            &&& #[trigger] args_match(s[j], outputs, j, trace[j])
            &&& outputs[j] == trace[j].out
            &&& meaning(trace[j])
        } by { assert(args_match(s[j], outputs, j, trace[j])); }
        prefix_unique(nodes, s, goals, trace, outputs, i);
        assert(s[i] == statement(nodes[i], i));
        assert(closed_row(nodes, goals, i));
        row_ready(nodes, goals, outputs, i);
        assert(args_match(s[i], outputs, i, trace[i]));
        inputs_unique(s[i], outputs, i, goals[i], trace[i]);
        result_unique(goals[i], trace[i]);
        assert(trace[i] == goals[i]);
        assert forall |j: int| 0 <= j < len implies #[trigger] outputs[j] == goals[j].out by {
            if j < i { assert(outputs[j] == goals[j].out); }
        }
        assert forall |j: int| 0 <= j < len implies #[trigger] trace[j] == goals[j] by {
            if j < i { assert(trace[j] == goals[j]); }
        }
    }
}

/// Every complete production trace yields the exact requested resolved goals.
pub proof fn graph_equivalence(nodes: Seq<RawNode>, s: Seq<Statement>, goals: Seq<Goal>,
    trace: Seq<Goal>, outputs: Seq<u64>)
    requires
        closed(nodes, goals),
        rendered(nodes, s),
        trace.len() == s.len(), outputs.len() == s.len(),
        run_prefix(s, trace, outputs, s.len() as int),
    ensures trace == goals, observations(s, outputs, goals),
{
    prefix_unique(nodes, s, goals, trace, outputs, s.len() as int);
    assert_seqs_equal!(trace, goals);
    assert forall |i: int| 0 <= i < s.len() implies ({
        &&& #[trigger] args_match(s[i], outputs, i, goals[i])
        &&& outputs[i] == goals[i].out
        &&& meaning(goals[i])
    }) by { assert(args_match(s[i], outputs, i, trace[i])); }
}

/// Existence of a trace and enabled calls follows from K5 success at each row.
pub proof fn checked_trace(nodes: Seq<RawNode>, s: Seq<Statement>, goals: Seq<Goal>)
    requires closed(nodes, goals), rendered(nodes, s),
    ensures
        observations(s, Seq::new(goals.len(), |i: int| goals[i].out), goals),
        forall |i: int| 0 <= i < s.len() ==> #[trigger] front_operands(goals[i], nodes[i].refs),
        forall |i: int| 0 <= i < s.len() ==> #[trigger]
            row_domain(goals[i].op, goals[i].x, goals[i].y, goals[i].z),
{
    let outputs = Seq::new(goals.len(), |i: int| goals[i].out);
    assert forall |i: int| 0 <= i < s.len() implies ({
        &&& #[trigger] args_match(s[i], outputs, i, goals[i])
        &&& outputs[i] == goals[i].out
        &&& meaning(goals[i])
    }) by {
        assert(s[i] == statement(nodes[i], i));
        assert(closed_row(nodes, goals, i));
        row_ready(nodes, goals, outputs, i);
    }
    assert forall |i: int| 0 <= i < s.len() implies #[trigger]
        row_domain(goals[i].op, goals[i].x, goals[i].y, goals[i].z) by {
        assert(closed_row(nodes, goals, i));
        row_ready(nodes, goals, outputs, i);
    }
    assert forall |i: int| 0 <= i < s.len() implies
        #[trigger] front_operands(goals[i], nodes[i].refs) by {
        assert(closed_row(nodes, goals, i));
        assert(row_domain(goals[i].op, goals[i].x, goals[i].y, goals[i].z));
        front_operands_exact(goals[i], nodes[i].refs);
    }
}

proof fn bit_suffix(a: u64, b: u64, i: u64)
    requires i < 64, forall |j: u64| j < 64 ==> #[trigger] ((a >> j) & 1) == ((b >> j) & 1),
    ensures a >> i == b >> i,
    decreases 64 - i,
{
    assert((a >> i) & 1 == (b >> i) & 1);
    if i < 63 {
        bit_suffix(a, b, (i + 1) as u64);
        assert(a >> i == b >> i) by(bit_vector)
            requires i < 63, a >> (i + 1) == b >> (i + 1), (a >> i) & 1 == (b >> i) & 1;
    } else {
        assert(a >> i == b >> i) by(bit_vector)
            requires i == 63, (a >> i) & 1 == (b >> i) & 1;
    }
}

proof fn board_unique(a: Goal, b: Goal)
    requires crate::native_k5::board(a), crate::native_k5::board(b), same_inputs(a, b),
    ensures a.out == b.out,
{
    assert forall |j: u64| j < 64 implies
        #[trigger] ((a.out >> j) & 1) == ((b.out >> j) & 1) by {
        assert(at(a, j) && at(b, j));
        let x = a.out;
        let y = b.out;
        assert((x >> j) & 1 <= 1 && (y >> j) & 1 <= 1) by(bit_vector);
    }
    bit_suffix(a.out, b.out, 0);
    let x = a.out;
    let y = b.out;
    assert(x == y) by(bit_vector) requires x >> 0u64 == y >> 0u64;
}

proof fn projection_suffix(a: Goal, b: Goal, i: u32)
    requires crate::native_k5::projected(a), crate::native_k5::projected(b), same_inputs(a,b), i <= 10,
    ensures a.out >> ((6 * i) as u32) == b.out >> ((6 * i) as u32),
    decreases 10 - i,
{
    if i < 10 {
        projection_suffix(a, b, (i + 1) as u32);
        assert(kept(a, i) && kept(b, i));
        let shift = (6 * i) as u32;
        let x = a.out;
        let y = b.out;
        assert(x >> shift == y >> shift) by(bit_vector)
            requires shift <= 54, x >> (shift + 6) == y >> (shift + 6),
                (x >> shift) % 64 == (y >> shift) % 64;
    }
}

proof fn lane_suffix(a: Goal, b: Goal, i: u32)
    requires i <= 6, a.out >> 60 == b.out >> 60,
        forall |j: u32| j < 6 ==> #[trigger] updated(a,j),
        forall |j: u32| j < 6 ==> #[trigger] updated(b,j),
        same_inputs(a,b),
    ensures a.out >> ((10 * i) as u32) == b.out >> ((10 * i) as u32),
    decreases 6 - i,
{
    if i < 6 {
        lane_suffix(a, b, (i + 1) as u32);
        assert(updated(a, i) && updated(b, i));
        assert(next_digit(a, i) == next_digit(b, i));
        let shift = (10 * i) as u32;
        let x = a.out;
        let y = b.out;
        assert(x >> shift == y >> shift) by(bit_vector)
            requires shift <= 50, x >> (shift + 10) == y >> (shift + 10),
                (x >> shift) % 1024 == (y >> shift) % 1024;
    }
}

proof fn lanes_unique(a: Goal, b: Goal)
    requires crate::native_k5::lanes(a), crate::native_k5::lanes(b), same_inputs(a,b),
    ensures a.out == b.out,
{
    if exists |j: u32| j < 6 && #[trigger] lacks(a,j) {
        let j = choose |j: u32| j < 6 && #[trigger] lacks(a,j);
        assert(lacks(b,j));
        assert(exists |k: u32| k < 6 && #[trigger] lacks(b,k));
    } else {
        assert forall |j: u32| j < 6 implies !#[trigger] lacks(a,j) && !#[trigger] lacks(b,j) by {
            assert(lacks(a,j) == lacks(b,j));
        }
        assert(!(exists |j: u32| j < 6 && #[trigger] lacks(b,j))) by {
            if exists |j: u32| j < 6 && #[trigger] lacks(b,j) {
                let j = choose |j: u32| j < 6 && #[trigger] lacks(b,j);
                assert(lacks(a,j) == lacks(b,j));
                assert(exists |j: u32| j < 6 && #[trigger] lacks(a,j));
            }
        };
        if a.op != 8 {
            lane_suffix(a,b,0);
            let x = a.out;
            let y = b.out;
            assert(x == y) by(bit_vector) requires x >> 0u32 == y >> 0u32;
        }
    }
}

pub(crate) proof fn closed_division(nodes: Seq<RawNode>, goals: Seq<Goal>, i: int)
    requires closed(nodes, goals), 0 <= i < goals.len(),
        goals[i].op == 11 || goals[i].op == 12 || goals[i].op == 30 || goals[i].op == 31,
    ensures ({
        let g = goals[i];
        &&& division_domain(g.op, g.x, g.y, g.z)
        &&& g.out as int == if g.op == 11 || g.op == 30 {
            division_quotient(g.op, g.x, g.y)
        } else {
            division_remainder(g.op, g.x, g.y)
        }
    }),
{
    let g = goals[i];
    assert(closed_row(nodes, goals, i));
    checked_domain(g, nodes[i].refs);
    reveal(meaning);
    division_result(g);
}

proof fn division_result(g: Goal)
    requires crate::native_k5::division(g), g.op == 11 || g.op == 12 || g.op == 30 || g.op == 31,
    ensures g.out as int == if g.op == 11 || g.op == 30 {
        (g.x as int - division_offset(g.op)) / (g.y as int)
    } else {
        (g.x as int - division_offset(g.op)) % (g.y as int) + division_offset(g.op)
    },
{
    let (q, r) = choose |q: u64, r: u64| #[trigger] quotient_pair(g, q, r);
    let offset = division_offset(g.op);
    lemma_fundamental_div_mod_converse(g.x as int - offset, g.y as int, q as int, r as int - offset);
}

use crate::division_proof::division_offset;

/// K5 has at most one output for an opcode and its resolved inputs.
pub(crate) proof fn result_unique(a: Goal, b: Goal)
    requires meaning(a), meaning(b), same_inputs(a,b),
    ensures a.out == b.out,
{
    reveal(meaning);
    let x = a.out;
    let y = b.out;
    match a.op {
        1 | 2 | 3 | 15 | 19 => board_unique(a,b),
        5 => {
            assert(x == y) by(bit_vector)
                requires x % 64 == y % 64, x >> 60 == y >> 60,
                    (x >> 6) % 0x40000000000000 == (y >> 6) % 0x40000000000000;
        },
        7 | 8 => lanes_unique(a,b),
        9 | 10 | 33 => {
            assert(crate::native_k5::partial(a,4) == crate::native_k5::partial(b,4));
            assert((x as i64) == (y as i64));
            assert(x == y) by(bit_vector) requires (x as i64) == (y as i64);
        },
        11 | 12 | 30 | 31 => {
            division_result(a);
            division_result(b);
        },
        13 => {
            let m = x as u8;
            let n = y as u8;
            assert(m == n) by(bit_vector) requires
                m < 60, n < 60, m % 3 == n % 3, m % 4 == n % 4, m % 5 == n % 5;
        },
        16 | 18 => {
            assert(x == y) by(bit_vector) requires x % 8 == y % 8, x / 8 == y / 8;
        },
        20 => {
            projection_suffix(a,b,0);
            assert(x == y) by(bit_vector) requires x >> 0u32 == y >> 0u32;
        },
        _ => {},
    }
}

} // verus!
