//! Legal source text always parses. The rows are the packed graph of the
//! text, so no refusal of the parser can meet it.
use super::*;
use super::row_code::*;
use super::layout_progress::row_view;
use super::plain::*;
use super::helper_progress::{calls, gave};
use super::replay_link::*;
use alloc::boxed::Box;
use super::slot_progress::*;
use super::row_progress::*;
use super::parse_progress::*;
use crate::business_graph::{RawNode, closed, closed_row, premise, reference_at, row_domain, view_prefix};
use crate::business_input::{bound_rows, legal_source, lines, lookup_agrees, next_source_row, packed_row,
    source_rows, source_word};
use crate::business_verdict::names;
use crate::native_k5::Goal;
use crate::{number_valid, numeral, operand_prefix};

verus! {
/// The rows of the first i nodes.
pub(super) open spec fn packed_rows(c: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>, i: int)
    -> bool {
    c.len() == 11 * i && forall |j: int| 0 <= j < i ==>
        #[trigger] packed_row(c, j, nodes[j], obs[j], views[j])
}

/// Four fields that spell node i.
spec fn spelled(f: Seq<Seq<u8>>, n: RawNode) -> bool {
    &&& f.len() == 4 && n.refs < 8
    &&& source_word(f[1], reference_at(n.refs, 0), n.x)
    &&& source_word(f[2], reference_at(n.refs, 1), n.y)
    &&& source_word(f[3], reference_at(n.refs, 2), n.z)
}

/// The word, value and view of one legal operand.
proof fn legal_slot(w: Parser, r: Row, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>, i: int, k: int,
    edge: bool, raw: u64, value: u64)
    requires packed_rows(r.base, nodes, obs, views, i), 0 <= i <= 4096, 0 <= k < 3, r.f.len() == 4,
        source_word(r.f[k + 1], edge, raw), premise(obs, i, edge, raw, value),
        accepts_slot(r.op, k as u64, value, edge),
    ensures slot_outcome(w, r, k) == Ok::<Slot, (usize, int)>(Slot { raw, value, edge,
        view: if edge { view_word(Some(views[raw as int])) } else { 8 } }),
{
    if edge {
        assert(packed_row(r.base, raw as int, nodes[raw as int], obs[raw as int], views[raw as int]));
        assert(r.base.len() / 11 == i);
    }
}

/// The marks of the operands are the reference bits of the node.
proof fn legal_marks(s: Seq<Slot>, refs: u64)
    requires s.len() == 3, refs < 8, forall |k: int| 0 <= k < 3 ==> (#[trigger] s[k]).edge == reference_at(refs, k),
    ensures marks(s) == refs,
{
    reveal_with_fuel(marks, 4);
    let a = s.drop_last();
    let b = a.drop_last();
    assert(b.drop_last().len() == 0);
    assert(s.last() == s[2] && a.last() == s[1] && b.last() == s[0]);
    assert(s[0].edge == (refs & 1 != 0) && s[1].edge == (refs & 2 != 0) && s[2].edge == (refs & 4 != 0));
    assert(({
        let x = if refs & 1 != 0 { 0u64 | (1u64 << 0u64) } else { 0u64 };
        let y = if refs & 2 != 0 { x | (1u64 << 1u64) } else { x };
        let z = if refs & 4 != 0 { y | (1u64 << 2u64) } else { y };
        z == refs
    })) by (bit_vector) requires refs < 8;
}

/// The value of a closed row is its observed output.
proof fn legal_value(g: Goal, refs: u64)
    requires crate::native_k5::arity(g, refs), crate::native_k5::meaning(g),
    ensures row_value(g.op, g.x, g.y, g.z) == g.out,
{
    let v = row_value(g.op, g.x, g.y, g.z);
    assert(crate::business_graph::io(g.op, g.x, g.y, g.z, g.out) == g);
    assert(crate::business_graph::replay_accepts(g.op, g.x, g.y, g.z, g.out));
    crate::business_graph::result_unique(crate::business_graph::io(g.op, g.x, g.y, g.z, v), g);
}

/// A view code names one view, and 8 names none.
proof fn view_word_facts()
    ensures view_of(8) is None, forall |v: Layout| view_of(#[trigger] view_word(Some(v))) == Some(v),
{
    assert forall |v: Layout| view_of(#[trigger] view_word(Some(v))) == Some(v) by {
        match v { Layout::Word => {}, _ => {} }
    }
}

/// One more packed row after the others.
proof fn legal_packed(base: Seq<u64>, c: Seq<u64>, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>, i: int)
    requires packed_rows(base, nodes, obs, views, i), 0 <= i, c.len() == 11, packed_row(c, 0, nodes[i], obs[i], views[i]),
    ensures packed_rows(base + c, nodes, obs, views, i + 1),
{
    let all = base + c;
    assert forall |j: int| 0 <= j < i + 1 implies #[trigger] packed_row(all, j, nodes[j], obs[j], views[j]) by {
        if j < i { assert(packed_row(base, j, nodes[j], obs[j], views[j])); }
    }
}

/// parse_row takes every legal line and writes the packed row.
proof fn legal_row(w: Parser, r: Row, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>, i: int)
    -> (c: Seq<u64>)
    requires closed(nodes, obs), views.len() == nodes.len(), view_prefix(nodes, views), 0 <= i < nodes.len(),
        packed_rows(r.base, nodes, obs, views, i), r.op == nodes[i].op, spelled(r.f, nodes[i]),
    ensures row_outcome(w, r) == Ok::<Seq<u64>, Refusal>(c), c.len() == 11, c[10] == r.line,
        packed_rows(r.base + c, nodes, obs, views, i + 1),
{
    hide(slot_read);
    hide(row_value);
    hide(row_domain);
    hide(accepts_slot);
    hide(marks);
    hide(number_valid);
    hide(numeral);
    hide(crate::native_k5::arity);
    hide(crate::layout_spec);
    let n = nodes[i];
    let g = obs[i];
    assert(closed_row(nodes, obs, i));
    crate::business_graph::checked_domain(g, n.refs);
    crate::business_graph::front_operands_exact(g, n.refs);
    legal_slot(w, r, nodes, obs, views, i, 0, reference_at(n.refs, 0), n.x, g.x);
    legal_slot(w, r, nodes, obs, views, i, 1, reference_at(n.refs, 1), n.y, g.y);
    legal_slot(w, r, nodes, obs, views, i, 2, reference_at(n.refs, 2), n.z, g.z);
    let s = slots_read(w, r);
    legal_marks(s, n.refs);
    legal_value(g, n.refs);
    legal_view(r, s, nodes, views, i);
    assert(1 <= g.op <= 33) by { reveal(crate::native_k5::arity); }
    let c = row_cells(r, s, view_word(Some(views[i])));
    legal_packed(r.base, c, nodes, obs, views, i);
    c
}

/// The view that parse_row computes is the view of the graph.
proof fn legal_view(r: Row, s: Seq<Slot>, nodes: Seq<RawNode>, views: Seq<Layout>, i: int)
    requires view_prefix(nodes, views), 0 <= i < nodes.len(), views.len() == nodes.len(), r.op == nodes[i].op, ({
            let n = nodes[i];
            &&& s[0].view == if reference_at(n.refs, 0) { view_word(Some(views[n.x as int])) } else { 8 }
            &&& s[1].view == if reference_at(n.refs, 1) { view_word(Some(views[n.y as int])) } else { 8 }
            &&& s[2].view == if reference_at(n.refs, 2) { view_word(Some(views[n.z as int])) } else { 8 }
        }),
    ensures row_view(r.op, s[0].view, s[1].view, s[2].view) == Ok::<Layout, usize>(views[i]),
{
    hide(crate::layout_spec);
    view_word_facts();
    assert(crate::business_graph::row_view(nodes[i], views, i)
        == Ok::<Layout, crate::business_graph::ViewProblem>(views[i]));
}

/// The fields of a legal line spell its node.
proof fn legal_words(s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Goal>, p: int, i: int)
    requires source_rows(s, nodes, obs, p, i), 0 <= p < s.len(),
        forall |word: Seq<u8>| #[trigger] lookup_agrees(NAME_INDEX@, names(), word),
    ensures ({
        let f = words(s, p);
        let next = if line_limit(s, p) < s.len() { line_limit(s, p) + 1 } else { line_limit(s, p) };
        &&& p < next <= s.len()
        &&& if f.len() == 0 { source_rows(s, nodes, obs, next, i) } else {
            0 <= i < nodes.len() && spelled(f, nodes[i]) && source_rows(s, nodes, obs, next, i + 1)
                && crate::business_input::front_id(NAME_INDEX@, names(), f[0]) == nodes[i].op
        }
        &&& (f.len() == 0) == (stop(s, p, content_limit(s, p), Scan::Blank) == content_limit(s, p))
    }),
{
    next_source_row(s, nodes, obs, p, i);
    fields_fit(s, p);
    reveal_with_fuel(field_at, 5);
    let end = content_limit(s, p);
    let a = crate::business_input::field(s, p, end);
    extent(s, p, end, Scan::Blank);
    extent(s, a.0, end, Scan::Word);
    assert(field_at(s, p, end, 0) == a);
    let f = words(s, p);
    if a.0 == end {
        assert(source_field(s, p, 0).len() == 0);
    } else {
        let n = nodes[i];
        let x = field_at(s, p, end, 1);
        let y = field_at(s, p, end, 2);
        let z = field_at(s, p, end, 3);
        assert(field_at(s, p, end, 4) == (end, end));
        assert(source_field(s, p, 0) == s.subrange(a.0, a.1));
        assert(source_field(s, p, 1) == s.subrange(x.0, x.1));
        assert(source_field(s, p, 2) == s.subrange(y.0, y.1));
        assert(source_field(s, p, 3) == s.subrange(z.0, z.1));
        assert(source_field(s, p, 4).len() == 0);
        assert(word_count(s, p) == 4);
        assert(f[0] == source_field(s, p, 0));
        assert(lookup_agrees(NAME_INDEX@, names(), f[0]));
        assert(crate::business_input::named(f[0], names(), n.op));
    }
}

/// All lines of a legal text from one cursor on.
proof fn legal_run(w: Parser, s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    base: Seq<u64>, p: int, i: int, line: int) -> (c: Seq<u64>)
    requires s.len() <= 524288, source_rows(s, nodes, obs, p, i), closed(nodes, obs),
        views.len() == nodes.len(), view_prefix(nodes, views), 0 <= p, 0 <= i <= nodes.len(), 0 <= line <= p,
        packed_rows(base, nodes, obs, views, i),
        forall |word: Seq<u8>| #[trigger] lookup_agrees(NAME_INDEX@, names(), word),
    ensures file_outcome(w, s, names(), base, p, line) == Ok::<Seq<u64>, Refusal>(c),
        packed_rows(c, nodes, obs, views, nodes.len() as int), lines(s, c, p, i, line),
        base.len() <= c.len(), forall |j: int| 0 <= j < base.len() ==> #[trigger] c[j] == base[j],
    decreases s.len() - p,
{
    hide(row_outcome);
    hide(closed);
    if p >= s.len() {
        next_source_row(s, nodes, obs, p, i);
        assert(nodes.len() > 0) by { reveal(closed); }
        crate::business_input::extend_line(s, base, p, i, line);
        return base;
    }
    legal_words(s, nodes, obs, p, i);
    let f = words(s, p);
    let lf = line_limit(s, p);
    let next = if lf < s.len() { lf + 1 } else { lf };
    let mut now = base;
    let mut k = i;
    if f.len() > 0 {
        let r = text_row(f, names(), base, line + 1);
        let row = legal_row(w, r, nodes, obs, views, i);
        now = base + row;
        k = i + 1;
        assert(now[11 * i + 10] == line + 1);
    }
    let c = legal_run(w, s, nodes, obs, views, now, next, k, line + 1);
    if lf == s.len() { assert(c == now); }
    assert forall |j: int| 0 <= j < base.len() implies #[trigger] c[j] == base[j] by { assert(c[j] == now[j]); }
    if f.len() > 0 { assert(c[11 * i + 10] == now[11 * i + 10]); }
    crate::business_input::extend_line(s, c, p, i, line);
    c
}

/// A legal text parses, and the rows are the ones that bound_rows asks for.
/// The premises speak about the text and its graph, never about a run.
pub(super) proof fn legal_text_parses(w: Parser, s: Seq<u8>, nodes: Seq<RawNode>, obs: Seq<Goal>,
    views: Seq<Layout>) -> (c: Seq<u64>)
    requires legal_source(s, nodes, obs, views),
        forall |word: Seq<u8>| #[trigger] lookup_agrees(NAME_INDEX@, names(), word),
    ensures file_outcome(w, s, names(), seq![], 0, 0) == Ok::<Seq<u64>, Refusal>(c),
        bound_rows(s, c, nodes, obs, views),
{
    let c = legal_run(w, s, nodes, obs, views, seq![], 0, 0, 0);
    crate::business_input::bound_source(s, c, nodes, obs, views);
    c
}

/// The replayer always comes back from parse with the rows of a legal text.
/// The next consumer can start from bound_rows on the returned buffer.
pub(super) proof fn legal_text_always_parses(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine,
    w: Parser, c: File, p: Plain, x: Words, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>)
    -> (r: (nat, Plain))
    requires legal_source(c.s, nodes, obs, views), c.table == names(),
        reads(fs, bytes, w), poised(fs, total, m, p), calls(fs, p, w.parse), c.given(), c.old == p.h,
        p.x == Words::Put(c.names, Box::new(Words::Put(c.src, Box::new(x)))),
        p.paid + file_ticks(c.s.len()) <= total, p.h.len() + file_handles(c.s.len()) <= 2_000_001,
        p.used + file_cells(c.s.len()) <= 32_000_000,
    ensures surely(fs, bytes, total, m, r.0, Turn::Go(r.1)),
        r.1 == gave(Plain { h: r.1.h, used: r.1.used, ..p }, c.rows(), x, r.1.paid),
        c.rows() < r.1.h.len(), bound_rows(c.s, r.1.h[c.rows() as int], nodes, obs, views),
{
    let rows = legal_text_parses(w, c.s, nodes, obs, views);
    let (n, _, q) = parse_always_returns(fs, bytes, total, m, w, c, p, x);
    (n, q)
}
}
