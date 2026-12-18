//! Production decision for a receiver-selected source, goal and Rust prefix.
use crate::business_graph::{self as graph, ObservationError, ViewError};
use crate::business_input::{self as input, InputError, NAMES};
use crate::business_render::{self as render, ProgramError};
use crate::scalar_closure::{self, Failure};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Debug)]
pub enum Error {
    Input(bool, InputError),
    Empty,
    Length(usize, usize),
    Program(usize, ProgramError),
    Closure(Failure),
    Binding,
    Observation(ObservationError),
    Division(usize),
    View(ViewError),
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn names() -> Seq<Seq<u8>> {
    Seq::new(NAMES@.len(), |i: int| NAMES@[i].spec_bytes())
}

pub open spec fn complete(rows: Seq<graph::Statement>, trace: Seq<graph::Observation>,
    outputs: Seq<u64>) -> bool {
    &&& rows.len() == trace.len() == outputs.len()
    &&& graph::run_prefix(rows, trace, outputs, rows.len() as int)
}

pub open spec fn executions(entry: Seq<u8>, rows: Seq<graph::Statement>,
    goals: Seq<graph::Observation>) -> bool {
    let outputs = Seq::new(goals.len(), |i: int| goals[i].out);
    &&& complete(rows, goals, outputs)
    &&& graph::observations(rows, outputs, goals)
    &&& forall |i: int| 0 <= i < rows.len() ==>
        #[trigger] graph::row_domain(goals[i].op, goals[i].x, goals[i].y, goals[i].z)
    &&& forall |parsed: Seq<graph::Statement>, trace: Seq<graph::Observation>, out: Seq<u64>|
        render::decodes(entry, parsed, names()) && #[trigger] complete(parsed, trace, out)
        ==> trace == goals && out == outputs
}

pub open spec fn translation(source: Seq<u8>, expected: Seq<u8>, rust: Seq<u8>,
    reference: Seq<u8>, head: Seq<u8>, nodes: Seq<graph::RawNode>,
    goals: Seq<graph::Observation>) -> bool {
    let entry = rust.skip(head.len() as int);
    let rows = render::canonical_statements(nodes);
    &&& input::inputs(source, expected, nodes, goals, names())
    &&& graph::closed(nodes, goals)
    &&& exists |views: Seq<crate::Layout>| #[trigger] views.len() == nodes.len()
        && graph::view_prefix(nodes, views)
    &&& render::sole_entry(reference, head.len() as int)
    &&& head == reference.take(head.len() as int)
    &&& rust == head + render::statement_body(rows, names())
    &&& render::exact_entry(entry, nodes, names())
    &&& graph::rendered(nodes, rows)
    &&& executions(entry, rows, goals)
}

proof fn traces(nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>, entry: Seq<u8>)
    requires
        graph::closed(nodes, goals),
        render::exact_entry(entry, nodes, names()),
        graph::rendered(nodes, render::canonical_statements(nodes)),
    ensures executions(entry, render::canonical_statements(nodes), goals),
{
    let rows = render::canonical_statements(nodes);
    let outputs = Seq::new(goals.len(), |i: int| goals[i].out);
    graph::checked_trace(nodes, rows, goals);
    assert forall |parsed: Seq<graph::Statement>, trace: Seq<graph::Observation>, out: Seq<u64>|
        render::decodes(entry, parsed, names()) && #[trigger] complete(parsed, trace, out)
        implies trace == goals && out == outputs by {
        render::decoded_trace(nodes, names(), entry, parsed, goals, trace, out);
        assert forall |i: int| 0 <= i < out.len() implies out[i] == outputs[i] by {
            assert(graph::args_match(parsed[i], out, i, goals[i]));
        }
        vstd::assert_seqs_equal!(out, outputs);
    }
}

pub open spec fn verified(source: Seq<u8>, expected: Seq<u8>, rust: Seq<u8>,
    reference: Seq<u8>, head: Seq<u8>) -> bool {
    &&& exists |nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>|
        #[trigger] translation(source, expected, rust, reference, head, nodes, goals)
    &&& forall |nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>|
        #[trigger] input::inputs(source, expected, nodes, goals, names())
        ==> translation(source, expected, rust, reference, head, nodes, goals)
}
}

/// The caller checks UTF-8, chooses the trusted reference and validates its runtime.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> verified(source@, expected@, rust@, reference@, result.unwrap()@),
))]
pub fn check<'a>(source: &[u8], expected: &[u8], rust: &'a [u8], reference: &[u8])
    -> Result<&'a [u8], Error>
{
    let mut table: Vec<&[u8]> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= NAMES.len(), table.len() == i,
            forall |j: int| 0 <= j < i ==> (#[trigger] table@[j])@ == NAMES@[j].spec_bytes(),
        decreases NAMES.len() - i,
    ))]
    while i < NAMES.len() {
        table.push(NAMES[i].as_bytes());
        i += 1;
    }
    let labels = table.as_slice();
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(render::catalogue(labels@), names()); }
    let (nodes, goals) = match input::read_inputs(source, expected, labels) {
        Ok(pair) => pair,
        Err((role, error)) => return Err(Error::Input(role, error)),
    };
    if nodes.is_empty() { return Err(Error::Empty); }
    if nodes.len() != goals.len() { return Err(Error::Length(nodes.len(), goals.len())); }
    let raw = nodes.as_slice();
    let obs = goals.as_slice();
    let head = match render::check_program(rust, reference, raw, labels) {
        Ok(head) => head,
        Err(e) => return Err(Error::Program(nodes.len(), e)),
    };
    if let Err(e) = scalar_closure::check_all(raw, obs) {
        return Err(Error::Closure(e));
    }
    if !input::bind_inputs(source, expected, raw, obs, labels) {
        return Err(Error::Binding);
    }
    if let Err(e) = graph::check_observations(raw, obs) {
        return Err(Error::Observation(e));
    }
    let views = graph::graph_views(raw);
    // A division failure on the first ill-typed row has diagnostic priority.
    let stop = match &views {
        Ok(_) => goals.len(),
        Err(e) => e.row + 1,
    };
    let mut row = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant row <= stop <= goals.len(),
        decreases stop - row,
    ))]
    while row < stop {
        let g = goals[row];
        if matches!(g.op, 11 | 12 | 30 | 31) {
            match crate::division_proof::eval_division(g.op, g.x, g.y, g.z) {
                Some(value) if value == g.out => (),
                _ => return Err(Error::Division(row)),
            }
        }
        row += 1;
    }
    match views {
        Err(e) => Err(Error::View(e)),
        Ok(_views) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(graph::view_prefix(nodes@, _views@));
                assert(exists |v: Seq<crate::Layout>| #[trigger] v.len() == nodes.len()
                    && graph::view_prefix(nodes@, v));
                traces(nodes@, goals@, rust@.skip(head@.len() as int));
                assert(translation(source@, expected@, rust@, reference@, head@, nodes@, goals@));
                assert forall |n: Seq<graph::RawNode>, g: Seq<graph::Observation>|
                    #[trigger] input::inputs(source@, expected@, n, g, names())
                    implies translation(source@, expected@, rust@, reference@, head@, n, g) by {
                    input::unique_inputs(source@, expected@, names(), nodes@, goals@, n, g);
                }
                assert(exists |n: Seq<graph::RawNode>, g: Seq<graph::Observation>|
                    #[trigger] translation(source@, expected@, rust@, reference@, head@, n, g));
                assert(verified(source@, expected@, rust@, reference@, head@));
            }
            return Ok(head);
        }
    }
}
