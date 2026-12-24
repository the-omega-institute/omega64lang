//! Production decision for a receiver-selected source, goal and Rust prefix.
use crate::business_graph::{self as graph, ObservationError, ViewError};
use crate::business_input::{self as input, InputError, NAMES};
use crate::business_render::{self as render, ProgramError};
use crate::scalar_closure::{self, Failure};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
#[cfg(verus_keep_ghost)]
use crate::business_bounds as bounds;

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
    &&& forall |i: int| 0 <= i < nodes.len() ==>
        #[trigger] graph::front_operands(goals[i], nodes[i].refs)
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
    ensures
        executions(entry, render::canonical_statements(nodes), goals),
        forall |i: int| 0 <= i < nodes.len() ==>
            #[trigger] graph::front_operands(goals[i], nodes[i].refs),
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

proof fn canonical_rows(nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>)
    requires graph::closed(nodes, goals),
    ensures
        render::well_formed(render::canonical_statements(nodes), names()),
        bounds::ordinal_and_name_bounds(render::canonical_statements(nodes), names()),
{
    let rows = render::canonical_statements(nodes);
    assert forall |i: int| 0 <= i < rows.len() implies {
        let row = #[trigger] rows[i];
        &&& row.dest == i
        &&& 1 <= row.op <= names().len()
        &&& render::mnemonic(names()[row.op as int - 1])
        &&& names()[row.op as int - 1].len() <= 9
    } by {
        assert(graph::closed_row(nodes, goals, i));
        input::mnemonic_at(nodes[i].op as int - 1);
    }
}

/// Independent input, graph, layout and byte conditions for the receiver.
pub open spec fn candidate(source: Seq<u8>, expected: Seq<u8>, rust: Seq<u8>,
    reference: Seq<u8>, nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>,
    views: Seq<crate::Layout>, split: int) -> bool {
    let rows = render::canonical_statements(nodes);
    &&& input::inputs(source, expected, nodes, goals, names())
    &&& graph::closed(nodes, goals)
    &&& views.len() == nodes.len() && graph::view_prefix(nodes, views)
    &&& render::sole_entry(reference, split)
    &&& rust == reference.take(split) + render::statement_body(rows, names())
}

pub open spec fn admissible(source: Seq<u8>, expected: Seq<u8>, rust: Seq<u8>,
    reference: Seq<u8>) -> bool {
    exists |nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>,
        views: Seq<crate::Layout>, split: int|
        #![trigger input::inputs(source, expected, nodes, goals, names()),
            graph::view_prefix(nodes, views), render::sole_entry(reference, split)]
        candidate(source, expected, rust, reference, nodes, goals, views, split)
}

/// Construct the Rust witness from the input graph before any compiler run.
/// The package estimate uses the renderer's per-row MM0 and node allowances.
/// Executing the .o64 renderer within those allowances is a separate obligation.
pub proof fn canonical_candidate(
    source: Seq<u8>, expected: Seq<u8>, reference: Seq<u8>, split: int,
    nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>, views: Seq<crate::Layout>,
)
    requires
        input::inputs(source, expected, nodes, goals, names()),
        graph::closed(nodes, goals),
        views.len() == nodes.len(), graph::view_prefix(nodes, views),
        render::sole_entry(reference, split), split <= 32768,
    ensures
        input::input_error(source, expected, names()) == None,
        ({
            let rows = render::canonical_statements(nodes);
            let rust = reference.take(split) + render::statement_body(rows, names());
            &&& admissible(source, expected, rust, reference)
            &&& rust.len() <= split + 13 + 110 * nodes.len()
            &&& rust.len() + 2 * bounds::GENESIS_BYTES as int + bounds::clocks_wire_bytes(goals, goals.len())
                + nodes.len() * (bounds::column_row_bound() + bounds::node_row_bound()) < 50331648
        }),
{
    input::inputs_readable(source, expected, names(), nodes, goals);
    canonical_rows(nodes, goals);
    let rows = render::canonical_statements(nodes);
    let rust = reference.take(split) + render::statement_body(rows, names());
    assert(candidate(source, expected, rust, reference, nodes, goals, views, split));
    bounds::ordinary_body_bound(rows, names());
    bounds::genesis_table_fits();
    bounds::ordinary_artifact_debit(rows, names(), goals, bounds::GENESIS_BYTES as nat, split as nat);
}

pub open spec fn verified(source: Seq<u8>, expected: Seq<u8>, rust: Seq<u8>,
    reference: Seq<u8>, head: Seq<u8>) -> bool {
    &&& exists |nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>|
        #[trigger] translation(source, expected, rust, reference, head, nodes, goals)
    &&& forall |nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>|
        #[trigger] input::inputs(source, expected, nodes, goals, names())
        ==> translation(source, expected, rust, reference, head, nodes, goals)
}

/// The emitted entry has a unique decoding independently of any external prefix or goal file.
pub(crate) proof fn saved_entry(
    rust: Seq<u8>, head: Seq<u8>, nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>,
)
    requires
        graph::closed(nodes, goals),
        rust == head + render::statement_body(render::canonical_statements(nodes), names()),
    ensures
        render::exact_entry(rust.skip(head.len() as int), nodes, names()),
        graph::rendered(nodes, render::canonical_statements(nodes)),
        executions(rust.skip(head.len() as int), render::canonical_statements(nodes), goals),
        forall |i: int| 0 <= i < nodes.len() ==>
            #[trigger] graph::front_operands(goals[i], nodes[i].refs),
{
    canonical_rows(nodes, goals);
    let rows = render::canonical_statements(nodes);
    let entry = rust.skip(head.len() as int);
    vstd::assert_seqs_equal!(entry, render::statement_body(rows, names()));
    render::unique_entry(entry, nodes, names());
    assert(graph::rendered(nodes, rows));
    traces(nodes, goals, entry);
}

/// On a saved program the receiver cannot choose a different graph,
/// observation trace or prefix boundary. Only the prefix of the reference
/// is consumed, and its entry must be unique.
#[verifier::spinoff_prover]
pub(crate) proof fn saved_conditions(
    source: Seq<u8>, cells: Seq<u64>, expected: Seq<u8>, rust: Seq<u8>,
    reference: Seq<u8>, head: Seq<u8>, nodes: Seq<graph::RawNode>,
    goals: Seq<graph::Observation>, views: Seq<crate::Layout>,
)
    requires
        input::bound_rows(source, cells, nodes, goals, views),
        rust == head + render::statement_body(render::canonical_statements(nodes), names()),
        graph::rendered(nodes, render::canonical_statements(nodes)),
        executions(rust.skip(head.len() as int), render::canonical_statements(nodes), goals),
        admissible(source, expected, rust, reference),
    ensures
        input::matches_target(expected, nodes, goals),
        render::sole_entry(reference, head.len() as int),
        head == reference.take(head.len() as int),
{
    let (other, trace, layouts, split) = choose |other: Seq<graph::RawNode>,
        trace: Seq<graph::Observation>, layouts: Seq<crate::Layout>, split: int|
        #[trigger] candidate(source, expected, rust, reference, other, trace, layouts, split);
    input::same_source_graph(source, cells, nodes, goals, views, expected, other, trace);
    let rows = render::canonical_statements(nodes);
    let outputs = Seq::new(goals.len(), |i: int| goals[i].out);
    graph::graph_equivalence(nodes, rows, trace, goals, outputs);
    assert(trace == goals);
    let body = render::statement_body(rows, names());
    assert(rust.len() == split + body.len());
    assert(split == head.len());
    assert(head =~= rust.take(split));
    assert(reference.take(split) =~= rust.take(split));
}

/// The receiver and the saved-file proof use the same independent candidate conditions.
pub(crate) proof fn saved_verdict(
    source: Seq<u8>, expected: Seq<u8>, rust: Seq<u8>, reference: Seq<u8>, head: Seq<u8>,
    nodes: Seq<graph::RawNode>, goals: Seq<graph::Observation>, views: Seq<crate::Layout>,
)
    requires
        candidate(source, expected, rust, reference, nodes, goals, views, head.len() as int),
        head == reference.take(head.len() as int),
    ensures
        admissible(source, expected, rust, reference),
        verified(source, expected, rust, reference, head),
        translation(source, expected, rust, reference, head, nodes, goals),
{
    saved_entry(rust, head, nodes, goals);
    assert(exists |v: Seq<crate::Layout>| #[trigger] v.len() == nodes.len()
        && graph::view_prefix(nodes, v));
    assert(translation(source, expected, rust, reference, head, nodes, goals));
    assert forall |n: Seq<graph::RawNode>, g: Seq<graph::Observation>|
        #[trigger] input::inputs(source, expected, n, g, names())
        implies translation(source, expected, rust, reference, head, n, g) by {
        input::unique_inputs(source, expected, names(), nodes, goals, n, g);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures render::catalogue(result@) == names(),
))]
pub(crate) fn receiver_labels() -> Vec<&'static [u8]> {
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
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(render::catalogue(table@), names()); }
    table
}

/// The caller checks UTF-8, chooses the trusted reference and validates its runtime.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_ok() <==> admissible(source@, expected@, rust@, reference@),
        result.is_ok() ==> verified(source@, expected@, rust@, reference@, result.unwrap()@),
))]
pub fn check<'a>(source: &[u8], expected: &[u8], rust: &'a [u8], reference: &[u8])
    -> Result<&'a [u8], Error>
{
    let table = receiver_labels();
    let labels = table.as_slice();
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! {
        let ghost (ns, gs, vs, split) = choose |ns: Seq<graph::RawNode>, gs: Seq<graph::Observation>,
            vs: Seq<crate::Layout>, split: int|
            #[trigger] candidate(source@, expected@, rust@, reference@, ns, gs, vs, split);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if admissible(source@, expected@, rust@, reference@) {
            assert(candidate(source@, expected@, rust@, reference@, ns, gs, vs, split));
            input::inputs_readable(source@, expected@, names(), ns, gs);
        }
    }
    let (nodes, goals) = match input::read_inputs(source, expected, labels) {
        Ok(pair) => pair,
        Err((role, error)) => return Err(Error::Input(role, error)),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if admissible(source@, expected@, rust@, reference@) {
            assert(nodes@ == ns && goals@ == gs);
            canonical_rows(ns, gs);
            assert(render::sole_entry(reference@, split));
            vstd::assert_seqs_equal!(rust@.take(split), reference@.take(split));
            vstd::assert_seqs_equal!(rust@.skip(split),
                render::statement_body(render::canonical_statements(ns), names()));
        }
    }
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
        invariant row <= stop <= goals.len(), graph::closed(nodes@, goals@),
        decreases stop - row,
    ))]
    while row < stop {
        let g = goals[row];
        if matches!(g.op, 11 | 12 | 30 | 31) {
            #[cfg(verus_keep_ghost)]
            proof! { graph::closed_division(nodes@, goals@, row as int); }
            match crate::division_proof::eval_division(g.op, g.x, g.y, g.z) {
                Some(value) if value == g.out => (),
                _ => return Err(Error::Division(row)),
            }
        }
        row += 1;
    }
    match views {
        Err(e) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                if admissible(source@, expected@, rust@, reference@) {
                    graph::valid_views_exclude_error(nodes@, vs, e);
                }
            }
            Err(Error::View(e))
        }
        Ok(_views) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                saved_verdict(source@, expected@, rust@, reference@, head@, nodes@, goals@, _views@);
            }
            return Ok(head);
        }
    }
}
