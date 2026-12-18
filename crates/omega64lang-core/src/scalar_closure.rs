//! Independent closure of replay and business observations.
mod relations;
pub mod expansion;

use alloc::vec::Vec;
use crate::audit_rules::K5_ROWS;
use crate::control::{literal, ReplayWord};
use crate::business_graph::replay_value;
use crate::business_graph::{matches_operand, Observation, RawNode};
#[cfg(verus_keep_ghost)]
use crate::business_graph::{closed_row, premise, reference_at};
#[cfg(verus_keep_ghost)]
use crate::native_k5::{arity, meaning, quotient_pair};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::lemma_mul_inequality;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Shape,
    Graph(usize),
    Premise(usize),
    Rule(usize),
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn scalar(op: u64) -> bool { 21 <= op <= 32 }

pub open spec fn trace_operand(segment: usize, value: u64, origin: Option<(usize, u64)>)
    -> (u64, u64)
{
    match origin {
        Some((owner, row)) => if owner == segment { (1, row) } else { (0, value) },
        None => (0, value),
    }
}

pub open spec fn scalar_row(nodes: Seq<RawNode>, goals: Seq<Observation>, i: int) -> bool {
    accepted_row(nodes, goals, i, true)
}

pub open spec fn established(nodes: Seq<RawNode>, goals: Seq<Observation>) -> bool {
    established_for(nodes, goals, true)
}

pub open spec fn accepted_row(
    nodes: Seq<RawNode>, goals: Seq<Observation>, i: int, scalar_only: bool,
) -> bool {
    (!scalar_only || scalar(nodes[i].op)) && closed_row(nodes, goals, i)
}

pub open spec fn established_for(nodes: Seq<RawNode>, goals: Seq<Observation>, scalar_only: bool) -> bool {
    &&& 0 < nodes.len() <= K5_ROWS
    &&& nodes.len() == goals.len()
    &&& forall |i: int| 0 <= i < nodes.len() ==> #[trigger] accepted_row(nodes, goals, i, scalar_only)
}

pub open spec fn row_failure(nodes: Seq<RawNode>, goals: Seq<Observation>, i: usize) -> Option<Failure> {
    row_failure_for(nodes, goals, i, true)
}

pub open spec fn row_failure_for(
    nodes: Seq<RawNode>, goals: Seq<Observation>, i: usize, scalar_only: bool,
) -> Option<Failure> {
    let j = i as int;
    let n = nodes[j];
    let g = goals[j];
    if n.op != g.op {
        Some(Failure::Graph(i))
    } else if !premise(goals, j, reference_at(n.refs, 0), n.x, g.x)
        || !premise(goals, j, reference_at(n.refs, 1), n.y, g.y)
        || !premise(goals, j, reference_at(n.refs, 2), n.z, g.z)
    {
        Some(Failure::Premise(i))
    } else if (scalar_only && !scalar(n.op)) || !arity(g, n.refs) || !meaning(g) {
        Some(Failure::Rule(i))
    } else {
        None
    }
}

pub open spec fn verdict(
    nodes: Seq<RawNode>, goals: Seq<Observation>, scalar_only: bool, result: Result<(), Failure>,
) -> bool {
    &&& (result.is_ok() <==> established_for(nodes, goals, scalar_only))
    &&& ((result == Err(Failure::Limit)) <==> (nodes.len() > K5_ROWS || goals.len() > K5_ROWS))
    &&& ((result == Err(Failure::Shape)) <==> (nodes.len() <= K5_ROWS && goals.len() <= K5_ROWS
            && (nodes.len() == 0 || nodes.len() != goals.len())))
    &&& match result {
        Err(Failure::Graph(i)) | Err(Failure::Premise(i)) | Err(Failure::Rule(i)) =>
            0 < nodes.len() <= K5_ROWS && nodes.len() == goals.len() && i < nodes.len()
            && row_failure_for(nodes, goals, i, scalar_only) == Some(result.unwrap_err())
            && !accepted_row(nodes, goals, i as int, scalar_only)
            && forall |j: int| 0 <= j < i ==> #[trigger] accepted_row(nodes, goals, j, scalar_only),
        _ => true,
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == trace_operand(segment, input.0, input.1),
))]
fn project_operand(segment: usize, input: (u64, Option<(usize, u64)>)) -> (u64, u64) {
    match input.1 {
        Some((owner, row)) if owner == segment => (1, row),
        _ => (0, input.0),
    }
}

/// Keep the original segment-local reference and its separately observed value.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.0.op == op, result.1.op == op, result.1.out == out,
        result.1.x == x.0, result.1.y == y.0, result.1.z == z.0,
        ({
            let (a, raw_x) = trace_operand(segment, x.0, x.1);
            let (b, raw_y) = trace_operand(segment, y.0, y.1);
            let (c, raw_z) = trace_operand(segment, z.0, z.1);
            &&& result.0.refs == a + 2 * b + 4 * c
            &&& result.0.x == raw_x && result.0.y == raw_y && result.0.z == raw_z
        }),
))]
pub fn trace_row(
    segment: usize,
    op: u64,
    x: (u64, Option<(usize, u64)>),
    y: (u64, Option<(usize, u64)>),
    z: (u64, Option<(usize, u64)>),
    out: u64,
) -> (RawNode, Observation) {
    let (a, raw_x) = project_operand(segment, x);
    let (b, raw_y) = project_operand(segment, y);
    let (c, raw_z) = project_operand(segment, z);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a <= 1 && b <= 1 && c <= 1);
    }
    let refs = a + 2 * b + 4 * c;
    (
        RawNode { op, refs, x: raw_x, y: raw_y, z: raw_z },
        Observation { op, x: x.0, y: y.0, z: z.0, out },
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == scalar(op),))]
pub fn supports(op: u64) -> bool {
    (21..=32).contains(&op)
}

#[cfg_attr(verus_keep_ghost, verus_spec(product =>
    ensures product as int == x as int * y as int,
))]
fn wide_product(x: u64, y: u64) -> u128 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_mul_inequality(x as int, u64::MAX as int, y as int);
        lemma_mul_inequality(y as int, u64::MAX as int, u64::MAX as int);
        assert(x * y <= u128::MAX);
    }
    (x as u128) * (y as u128)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires g.op == 30 || g.op == 31,
    ensures ok == meaning(g),
))]
fn division_rule(g: Observation) -> bool {
    let Observation { op, x, y, out, .. } = g;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(meaning); }
    if y == 0 {
        return false;
    }
    if op == 30 {
        let product = wide_product(out, y);
        let accepted = product <= x as u128 && (x as u128) - product < y as u128;
        #[cfg(verus_keep_ghost)]
        proof! {
            if accepted {
                let r = (x as int - product as int) as u64;
                assert(quotient_pair(g, out, r));
            }
            if meaning(g) {
                let (q, r) = choose |q: u64, r: u64| #[trigger] quotient_pair(g, q, r);
                assert(q == out && r < y);
            }
        }
        accepted
    } else {
        if out >= y || out > x {
            return false;
        }
        let dividend = x - out;
        let q = dividend / y;
        let accepted = wide_product(q, y) == dividend as u128;
        #[cfg(verus_keep_ghost)]
        proof! {
            if accepted {
                assert(quotient_pair(g, q, out));
            }
            if meaning(g) {
                let (witness, r) = choose |q: u64, r: u64| #[trigger] quotient_pair(g, q, r);
                assert(r == out);
                lemma_fundamental_div_mod_converse(dividend as int, y as int, witness as int, 0);
            }
        }
        accepted
    }
}

// Positive remainders become ordinary remainders after subtracting one
// from the dividend and remainder. The quotient is unchanged.
#[cfg_attr(verus_keep_ghost, verus_spec(holds =>
    requires g.op == 11 || g.op == 12,
    ensures holds == meaning(g),
))]
fn positive_division_rule(g: Observation) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(meaning); }
    if g.x == 0 || (g.op == 12 && g.out == 0) {
        #[cfg(verus_keep_ghost)]
        proof! {
            if meaning(g) {
                let (q, r) = choose |q: u64, r: u64| #[trigger] quotient_pair(g, q, r);
                assert(g.x > 0 && r > 0);
            }
        }
        return false;
    }
    let shifted = Observation {
        op: if g.op == 11 { 30 } else { 31 },
        x: g.x - 1,
        out: if g.op == 11 { g.out } else { g.out - 1 },
        ..g
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if meaning(g) {
            let (q, r) = choose |q: u64, r: u64| #[trigger] quotient_pair(g, q, r);
            assert(quotient_pair(shifted, q, (r - 1) as u64));
        }
        if meaning(shifted) {
            let (q, r) = choose |q: u64, r: u64| #[trigger] quotient_pair(shifted, q, r);
            assert(quotient_pair(g, q, (r + 1) as u64));
        }
    }
    division_rule(shifted)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (scalar(g.op) && arity(g, refs) && meaning(g)),
))]
fn scalar_rule(g: Observation, refs: u64) -> bool {
    let Observation { op, x, y, z, out } = g;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(meaning);
    }
    if !supports(op) || z != 0 || refs >= 4 || (op == 32 && (y != 0 || refs >= 2)) {
        return false;
    }
    match op {
        21 | 25 => out == (x & y),
        22 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((out.wrapping_sub(y) == x) == (out == x.wrapping_add(y))) by(bit_vector);
            }
            out.wrapping_sub(y) == x
        }
        23 => out as u128 == wide_product(x, y) % 0x10000000000000000u128,
        24 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((out.wrapping_add(y) == x) == (out == x.wrapping_sub(y))) by(bit_vector);
            }
            out.wrapping_add(y) == x
        }
        26 => out == (x | y),
        27 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(((out ^ x) == y) == (out == (x ^ y))) by(bit_vector);
            }
            (out ^ x) == y
        }
        28 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y < 64 ==> (x << (y as u32)) == (x << y)) by(bit_vector);
            }
            y < 64 && out == (x << (y as u32))
        }
        29 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y < 64 ==> (x >> (y as u32)) == (x >> y)) by(bit_vector);
            }
            y < 64 && out == (x >> (y as u32))
        }
        30 | 31 => division_rule(g),
        32 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((out.wrapping_add(x) == 0) == (out == 0u64.wrapping_sub(x))) by(bit_vector);
            }
            out.wrapping_add(x) == 0
        }
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (arity(g, refs) && meaning(g) && (!scalar_only || scalar(g.op))),
))]
fn rule(g: Observation, refs: u64, scalar_only: bool) -> bool {
    if supports(g.op) {
        return scalar_rule(g, refs);
    }
    let Observation { op, x, y, z, .. } = g;
    if scalar_only || op == 0 || op > 33 || refs >= 8
        || (op == 19 && (x != 0 || refs != 0))
        || (matches!(op, 1..=4 | 6 | 17..=20) && (y != 0 || refs >= 2))
        || (!matches!(op, 7 | 8 | 10 | 13 | 33) && (z != 0 || refs >= 4))
    {
        return false;
    }
    if op == 11 || op == 12 {
        positive_division_rule(g)
    } else {
        relations::other_rule(g)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    requires i < nodes.len(), nodes.len() == goals.len(),
    ensures error == row_failure_for(nodes@, goals@, i, scalar_only),
        error.is_none() <==> accepted_row(nodes@, goals@, i as int, scalar_only),
))]
fn check_row(nodes: &[RawNode], goals: &[Observation], i: usize, scalar_only: bool) -> Option<Failure> {
    let n = nodes[i];
    let g = goals[i];
    if n.op != g.op {
        return Some(Failure::Graph(i));
    }
    if !matches_operand(goals, i, n.refs, 0, n.x, g.x)
        || !matches_operand(goals, i, n.refs, 1, n.y, g.y)
        || !matches_operand(goals, i, n.refs, 2, n.z, g.z)
    {
        return Some(Failure::Premise(i));
    }
    if !rule(g, n.refs, scalar_only) {
        return Some(Failure::Rule(i));
    }
    None
}

/// Check the exact input rows, including every slot's resolved premise.
/// A fault identifies the earliest row and the first failing phase at that row.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures verdict(nodes@, goals@, scalar_only, result),
))]
fn check_rows(nodes: &[RawNode], goals: &[Observation], scalar_only: bool) -> Result<(), Failure> {
    if nodes.len() > K5_ROWS || goals.len() > K5_ROWS {
        return Err(Failure::Limit);
    }
    if nodes.is_empty() || nodes.len() != goals.len() {
        return Err(Failure::Shape);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 < nodes.len() <= K5_ROWS, goals.len() == nodes.len(), i <= nodes.len(),
            forall |j: int| 0 <= j < i ==> #[trigger] accepted_row(nodes@, goals@, j, scalar_only),
        decreases nodes.len() - i,
    ))]
    while i < nodes.len() {
        if let Some(error) = check_row(nodes, goals, i, scalar_only) {
            return Err(error);
        }
        i += 1;
    }
    Ok(())
}

/// Check a segment restricted to the scalar word rules.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures verdict(nodes@, goals@, true, result),))]
pub fn check(nodes: &[RawNode], goals: &[Observation]) -> Result<(), Failure> {
    check_rows(nodes, goals, true)
}

/// Check all 33 operations against the observations and the original graph.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures verdict(nodes@, goals@, false, result),
        result.is_ok() <==> crate::business_graph::closed(nodes@, goals@),
))]
pub fn check_all(nodes: &[RawNode], goals: &[Observation]) -> Result<(), Failure> {
    let result = check_rows(nodes, goals, false);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::audit_rules::k5_row_limit();
        assert(result.is_ok() <==> established_for(nodes@, goals@, false));
        if result.is_ok() {
            assert(0 < nodes.len() <= 4096 && nodes.len() == goals.len());
            assert forall |i: int| 0 <= i < nodes.len() implies
                #[trigger] closed_row(nodes@, goals@, i) by {
                assert(accepted_row(nodes@, goals@, i, false));
            };
            assert(crate::business_graph::closed(nodes@, goals@));
        }
        if crate::business_graph::closed(nodes@, goals@) {
            assert(0 < nodes.len() <= K5_ROWS && nodes.len() == goals.len());
            assert forall |i: int| 0 <= i < nodes.len() implies
                #[trigger] accepted_row(nodes@, goals@, i, false) by {
                assert(closed_row(nodes@, goals@, i));
            };
            assert(established_for(nodes@, goals@, false));
        }
    }
    result
}

/// The actual unsealed K5 segment. The ordinal names the references that
/// can still be represented as edges in this segment.
pub struct ReplaySegment {
    ordinal: usize,
    nodes: Vec<RawNode>,
    goals: Vec<Observation>,
    mixed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seal {
    pub rows: usize,
    pub scalar: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealFault {
    Rejected(bool, Failure),
    Ordinal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RawEvent {
    Invalid,
    Recorded { sealed: Option<Seal>, refs: u64 },
}

#[cfg(verus_keep_ghost)]
verus! {
impl ReplaySegment {
    pub closed spec fn nodes(&self) -> Seq<RawNode> { self.nodes@ }
    pub closed spec fn goals(&self) -> Seq<Observation> { self.goals@ }
    pub closed spec fn number(&self) -> usize { self.ordinal }
    pub closed spec fn is_mixed(&self) -> bool { self.mixed }

    pub open spec fn shaped(&self) -> bool {
        &&& self.nodes().len() == self.goals().len() <= K5_ROWS
        &&& self.nodes().len() == 0 ==> !self.is_mixed()
    }

    pub open spec fn scalar_only(&self) -> bool {
        !self.is_mixed() && forall |i: int| 0 <= i < self.nodes().len() ==>
            scalar(#[trigger] self.nodes()[i].op)
    }

    pub open spec fn sealed(&self, next: &Self, out: Result<Seal, SealFault>) -> bool {
        let mode = self.scalar_only();
        match out {
            Err(SealFault::Rejected(s, e)) => *next == *self && s == mode
                && verdict(self.nodes(), self.goals(), mode, Err(e)),
            Err(SealFault::Ordinal) => *next == *self && self.number() == usize::MAX
                && established_for(self.nodes(), self.goals(), mode),
            Ok(s) => {
                &&& established_for(self.nodes(), self.goals(), mode)
                &&& s.scalar == mode && s.rows == self.nodes().len()
                &&& next.number() == self.number() + 1
                &&& next.nodes().len() == 0 && next.goals().len() == 0 && !next.is_mixed()
            },
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(s =>
    ensures s.shaped(), s.number() == 0, s.nodes().len() == 0,
))]
pub fn empty_segment() -> ReplaySegment {
    ReplaySegment {
        ordinal: 0,
        nodes: Vec::with_capacity(K5_ROWS),
        goals: Vec::with_capacity(K5_ROWS),
        mixed: false,
    }
}

impl ReplaySegment {
    #[cfg_attr(verus_keep_ghost, verus_spec(yes => ensures yes == self.scalar_only()))]
    fn use_scalar(&self) -> bool {
        if self.mixed { return false; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= self.nodes.len(),
                forall |j: int| 0 <= j < i ==> scalar(#[trigger] self.nodes()[j].op),
            decreases self.nodes.len() - i,
        ))]
        while i < self.nodes.len() {
            if !supports(self.nodes[i].op) {
                #[cfg(verus_keep_ghost)]
                proof! { assert(!scalar(self.nodes()[i as int].op)); }
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(n => ensures n == self.nodes().len()))]
    #[inline]
    pub fn rows(&self) -> usize { self.nodes.len() }

    #[cfg_attr(verus_keep_ghost, verus_spec(n => ensures n == self.number()))]
    pub fn ordinal(&self) -> usize { self.ordinal }

    /// Both expansion paths append one node and its observation together.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(word =>
        requires old(self).shaped(), old(self).nodes().len() < K5_ROWS,
        ensures final(self).shaped(), final(self).number() == old(self).number(),
            final(self).nodes() == old(self).nodes().push(n),
            final(self).goals() == old(self).goals().push(g),
            final(self).is_mixed() == (old(self).is_mixed() || explicit),
            word.value == g.out, word.origin == Some((old(self).number(), old(self).nodes().len() as u64)),
    ))]
    fn append(&mut self, n: RawNode, g: Observation, explicit: bool) -> ReplayWord {
        let row = self.nodes.len() as u64;
        self.nodes.push(n);
        self.goals.push(g);
        if explicit { self.mixed = true; }
        ReplayWord { value: g.out, origin: Some((self.ordinal, row)) }
    }

    /// The scalar expander reserves space before calling this method.
    /// A bad reservation must never leave an oversized segment.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires old(self).shaped(),
        ensures final(self).shaped(), result.is_some() == (old(self).nodes().len() < K5_ROWS),
            result.is_none() ==> *final(self) == *old(self),
            result.is_some() ==> {
                let (w, refs) = result.unwrap();
                let n = final(self).nodes().last();
                let g = final(self).goals().last();
                let a = trace_operand(old(self).number(), args@[0].value, args@[0].origin);
                let b = trace_operand(old(self).number(), args@[1].value, args@[1].origin);
                let c = trace_operand(old(self).number(), args@[2].value, args@[2].origin);
                &&& final(self).number() == old(self).number()
                &&& final(self).is_mixed() == old(self).is_mixed()
                &&& final(self).nodes() == old(self).nodes().push(n)
                &&& final(self).goals() == old(self).goals().push(g)
                &&& n.op == op && n.refs == refs && refs == a.0 + 2 * b.0 + 4 * c.0
                &&& n.x == a.1 && n.y == b.1 && n.z == c.1
                &&& g.op == op && g.x == args@[0].value && g.y == args@[1].value
                &&& g.z == args@[2].value && g.out == out && w.value == out
                &&& w.origin == Some((old(self).number(), old(self).nodes().len() as u64))
            },
    ))]
    pub fn record(&mut self, op: u64, args: [ReplayWord; 3], out: u64) -> Option<(ReplayWord, u64)> {
        if self.nodes.len() >= K5_ROWS { return None; }
        let (n, g) = trace_row(self.ordinal, op, (args[0].value, args[0].origin),
            (args[1].value, args[1].origin), (args[2].value, args[2].origin), out);
        Some((self.append(n, g, false), n.refs))
    }

    /// Consume the exact checked segment only on success.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).shaped(), old(self).nodes().len() > 0,
        ensures final(self).shaped(), old(self).sealed(final(self), out),
    ))]
    pub fn seal(&mut self) -> Result<Seal, SealFault> {
        let scalar = self.use_scalar();
        let checked = if scalar { check(&self.nodes, &self.goals) }
            else { check_all(&self.nodes, &self.goals) };
        if let Err(e) = checked { return Err(SealFault::Rejected(scalar, e)); }
        if self.ordinal == usize::MAX { return Err(SealFault::Ordinal); }
        let rows = self.nodes.len();
        self.ordinal += 1;
        self.nodes.clear();
        self.goals.clear();
        self.mixed = false;
        Ok(Seal { rows, scalar })
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn raw_operand(segment: usize, w: ReplayWord, used: bool) -> (u64, u64) {
    if used { trace_operand(segment, w.value, w.origin) } else { (0, 0) }
}

pub open spec fn raw_row(segment: usize, op: u64, x: ReplayWord, y: ReplayWord, z: ReplayWord,
    node: RawNode, g: Observation) -> bool {
    let count = crate::business_graph::machine_arity(op);
    let a = raw_operand(segment, x, count >= 1);
    let b = raw_operand(segment, y, count >= 2);
    let c = raw_operand(segment, z, count >= 3);
    &&& node.op == op && g.op == op
    &&& node.refs == a.0 + 2 * b.0 + 4 * c.0
    &&& node.x == a.1 && node.y == b.1 && node.z == c.1
    &&& g.x == x.value && g.y == y.value && g.z == z.value
    &&& arity(g, node.refs) && meaning(g)
    &&& forall |v: u64| #[trigger] crate::business_graph::replay_accepts(op, x.value, y.value, z.value, v)
        <==> v == g.out
}

pub open spec fn prior_word(segment: usize, prefix: Seq<Observation>, w: ReplayWord) -> bool {
    match w.origin {
        Some((owner, row)) if owner == segment =>
            row < prefix.len() && prefix[row as int].out == w.value,
        _ => true,
    }
}

/// Separate the exact identity of a reference from the value check supplied
/// by the earlier rows. A malformed reference remains visible to seal.
pub proof fn raw_premises(segment: usize, op: u64, x: ReplayWord, y: ReplayWord, z: ReplayWord,
    nodes: Seq<RawNode>, goals: Seq<Observation>, i: int)
    requires 0 <= i < goals.len(), i < nodes.len(),
        raw_row(segment, op, x, y, z, nodes[i], goals[i]),
    ensures closed_row(nodes, goals, i) <==> {
        let count = crate::business_graph::machine_arity(op);
        &&& count >= 1 ==> prior_word(segment, goals.take(i), x)
        &&& count >= 2 ==> prior_word(segment, goals.take(i), y)
        &&& count >= 3 ==> prior_word(segment, goals.take(i), z)
    },
{
    let count = crate::business_graph::machine_arity(op);
    let (a, _) = raw_operand(segment, x, count >= 1);
    let (b, _) = raw_operand(segment, y, count >= 2);
    let (c, _) = raw_operand(segment, z, count >= 3);
    let refs = nodes[i].refs;
    assert(a <= 1 && b <= 1 && c <= 1);
    assert(refs as int == a + 2 * b + 4 * c);
    assert((refs & 1 != 0) == (a == 1) && (refs & 2 != 0) == (b == 1)
        && (refs & 4 != 0) == (c == 1)) by (bit_vector)
        requires a <= 1, b <= 1, c <= 1, refs == a + 2 * b + 4 * c;
    assert(reference_at(refs, 0) == (a == 1));
    assert(reference_at(refs, 1) == (b == 1));
    assert(reference_at(refs, 2) == (c == 1));
    if count < 3 { assert(goals[i].z == 0); }
    if count < 2 { assert(goals[i].y == 0); }
    if count < 1 { assert(goals[i].x == 0); }
}

pub open spec fn raw_transition(s: &ReplaySegment, next: &ReplaySegment, valid: bool, op: u64,
    x: ReplayWord, y: ReplayWord, z: ReplayWord,
    result: Result<(ReplayWord, RawEvent), SealFault>) -> bool {
    let full = s.nodes().len() == K5_ROWS;
    if !crate::business_graph::row_domain(op, x.value, y.value, z.value) {
        *next == *s && result == Ok((ReplayWord { value: 0, origin: None }, RawEvent::Invalid))
    } else {
        match result {
            Err(e) => full && s.sealed(next, Err(e)),
            Ok((word, RawEvent::Recorded { sealed, refs })) => {
                let n = if full { Seq::empty() } else { s.nodes() };
                let g = if full { Seq::empty() } else { s.goals() };
                &&& if full {
                    &&& established_for(s.nodes(), s.goals(), s.scalar_only())
                    &&& sealed == Some(Seal { rows: K5_ROWS, scalar: s.scalar_only() })
                    &&& next.number() == s.number() + 1
                } else { sealed.is_none() && next.number() == s.number() }
                &&& next.is_mixed()
                &&& next.nodes() == n.push(next.nodes().last())
                &&& next.goals() == g.push(next.goals().last())
                &&& refs == next.nodes().last().refs
                &&& raw_row(next.number(), op, x, y, z, next.nodes().last(), next.goals().last())
                &&& word == if valid { ReplayWord { value: 1, origin: None } }
                    else { ReplayWord { value: next.goals().last().out,
                        origin: Some((next.number(), n.len() as u64)) } }
            },
            _ => false,
        }
    }
}
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(arg =>
    requires !used ==> w.value == 0,
    ensures arg.0 == w.value, arg.1 == if used { w.origin } else { None },
))]
fn operand_word(w: ReplayWord, used: bool) -> (u64, Option<(usize, u64)>) {
    (w.value, if used { w.origin } else { None })
}

impl ReplaySegment {
    /// Check every original word before dropping the origins of padding
    /// slots. An invalid call cannot trigger a check of the previous segment.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).shaped(),
        ensures final(self).shaped(), raw_transition(old(self), final(self), valid, op, x, y, z, r),
    ))]
    pub fn raw(&mut self, valid: bool, op: u64, x: ReplayWord, y: ReplayWord, z: ReplayWord)
        -> Result<(ReplayWord, RawEvent), SealFault>
    {
        let Some((out, used)) = replay_value(op, x.value, y.value, z.value) else {
            return Ok((literal(0), RawEvent::Invalid));
        };
        let sealed = if self.nodes.len() == K5_ROWS {
            #[cfg(verus_keep_ghost)]
            proof! { crate::audit_rules::k5_row_limit(); }
            let receipt = self.seal()?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(self.nodes(), Seq::empty()));
                assert(ext_equal(self.goals(), Seq::empty()));
            }
            Some(receipt)
        } else { None };
        let (n, g) = trace_row(self.ordinal, op, operand_word(x, used >= 1),
            operand_word(y, used >= 2), operand_word(z, used >= 3), out);
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = raw_operand(self.number(), x, used >= 1);
            let b = raw_operand(self.number(), y, used >= 2);
            let c = raw_operand(self.number(), z, used >= 3);
            assert(a.0 <= 1 && b.0 <= 1 && c.0 <= 1);
            assert(n.refs == a.0 + 2 * b.0 + 4 * c.0);
            assert(arity(g, n.refs));
            assert(raw_row(self.number(), op, x, y, z, n, g));
        }
        let actual = self.append(n, g, true);
        let answer = if valid { literal(1) } else { actual };
        Ok((answer, RawEvent::Recorded { sealed, refs: n.refs }))
    }
}
