//! The ordered entry between its first instruction and the arguments of
//! render. Nothing here says that ordered gets there. It says what is true
//! if it does for the first time: the table of names and the local that holds
//! it are as main left them, so parse receives names() for this part too.
use super::*;
use super::fence::*;
use super::helper_progress::calls;
use super::names_progress::*;
use super::number_progress::named_at;
use super::parse_progress::*;
use super::plain::*;
use super::replay_link::*;
use super::row_code::*;
use super::row_progress::Refusal;
use crate::business_verdict::names;
use alloc::boxed::Box;

verus! {
/// The run from this call of ordered has come to q. The call has not returned
/// and, before q, has not been at the arguments of render.
pub(super) open spec fn during(fs: Seq<Function>, bytes: Seq<u8>, ordered: usize, p: Plain, q: Plain) -> bool {
    p.turn(fs, bytes) matches Turn::Go(a) && exists |n: nat| #[trigger] stays(fs, bytes, a, n, a.depth, ordered,
        part_pc() as int) && a.run(fs, bytes, n) == Turn::Go(q)
}

/// The call of ordered with the finished table: source, table, runtime.
pub(super) open spec fn table_ready(fs: Seq<Function>, ordered: usize, p: Plain, table: u64) -> bool {
    &&& calls(fs, p, ordered) && fs[ordered as int].args == 3 && fs[ordered as int].slots == 24
    &&& first_own() <= table && table + 34 <= p.h.len() <= u64::MAX
    &&& named_at(p.h, table, names()) && in_row(p.h, table as int)
    &&& p.x matches Words::Put(runtime, r) && runtime >= table + 34
        && (*r matches Words::Put(t, r) && t == table && *r is Put)
}

/// Up to its first part, ordered and everything it calls write neither to the
/// table nor to one of its 33 names, and local 1 of ordered stays the table.
pub(super) proof fn table_stays(fs: Seq<Function>, bytes: Seq<u8>, ordered: usize, p: Plain, q: Plain,
    table: u64)
    requires names_fenced(fs, ordered), table_ready(fs, ordered, p, table), during(fs, bytes, ordered, p, q),
        forall |i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).code@.len() <= usize::MAX,
        q.h.len() <= u64::MAX,
    ensures named_at(q.h, table, names()), in_row(q.h, table as int), q.depth > p.depth,
        q.id == ordered ==> q.l.len() == 24 && q.l[1] == table && q.depth == p.depth + 1,
        q.id == ordered && q.pc == part_pc() ==> q.x == Words::Empty,
{
    let ps = choose |ps: Seq<Plan>| #[trigger] names_plan(fs, ps, ordered);
    let a = p.turn(fs, bytes)->Go_0;
    let n = choose |n: nat| #[trigger] stays(fs, bytes, a, n, a.depth, ordered, part_pc() as int)
        && a.run(fs, bytes, n) == Turn::Go(q);
    let f = Fence { id: ordered, depth: a.depth, slots: 24, slot: 1, stop: part_pc() as int, value: table,
        lo: table as int, hi: table + 34, h: p.h };
    let e = seen(ps, ordered as int, 0)->Some_0;
    let args = seq![false, false, true];
    assert(a.id == ordered && a.pc == 0 && a.x == Words::Empty && a.h == p.h && a.l.len() == 24
        && a.l[1] == table && f.free(a.l[2])) by { reveal_with_fuel(top, 4); }
    assert(a.l == p.turn(fs, bytes)->Go_0.l);
    assert forall |j: int| 0 <= j < 24 && #[trigger] e.l[j] implies f.free(a.l[j]) by {
        if j < 3 { assert(args[j]); }
    }
    assert(f.keeps(fs, ps, a));
    f.run_kept(fs, bytes, ps, first_own(), a, q, n);
    if q.id == ordered && q.depth > f.depth { f.own_frame(fs, ps, q.rest, q.id, q.depth); }
    let t = table as int;
    assert(q.h[t] == p.h[t]);
    assert forall |i: int| 0 <= i < 33 implies held(q.h, #[trigger] q.h[t][i])
        && q.h[q.h[t][i] as int] == cells(names()[i]) by {
        assert(p.h[t][i] == t + 1 + i);
        assert(q.h[t + 1 + i] == p.h[t + 1 + i]);
        assert(p.h[p.h[t][i] as int] == cells(names()[i]));
    }
}

/// main in mode 2 after its mode test. The host has made its five buffers.
pub(super) open spec fn main_ready(fs: Seq<Function>, main: usize, p: Plain) -> bool {
    &&& p.id == main && p.pc == 12 && p.x == Words::Empty && 0 <= p.depth && p.depth + main < 128
    &&& first_own() <= p.h.len() && p.h.len() + 35 <= u64::MAX
}

/// main calls ordered with the table names(), 172 ticks later.
pub(super) proof fn ordered_called(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize, ordered: usize,
    render: usize, p: Plain) -> (c: Plain)
    requires names_code(fs, bytes, id), ordered_entry(fs, main, id, ordered, render), main_ready(fs, main, p),
    ensures p.leads(fs, bytes, Turn::Go(c)), table_ready(fs, ordered, c, p.h.len() as u64),
        c.id == main && c.pc == 15 && c.depth == p.depth && c.rest == p.rest,
        c.paid == p.paid + 172, c.h.len() == p.h.len() + 35, c.used <= p.used + 330,
        forall |j: int| 0 <= j < p.h.len() ==> #[trigger] c.h[j] == p.h[j],
{
    ordered_opens(fs, bytes, main, id, ordered, render, p)
}

/// This call of ordered has come to the arguments of render for its first part, and
/// local 14 holds the text s. That it gets here is a premise everywhere.
pub(super) open spec fn part_reached(fs: Seq<Function>, bytes: Seq<u8>, ordered: usize, c: Plain, q: Plain,
    s: Seq<u8>) -> bool {
    &&& during(fs, bytes, ordered, c, q) && q.id == ordered && q.pc == part_pc()
    &&& held(q.h, q.l[14]) && q.h[q.l[14] as int] == cells(s) && s.len() <= 524288
}

/// parse then receives the table names(). Nothing is assumed of the table
/// at this point: it follows from the state in which ordered was called.
pub(super) proof fn ordered_part_opens(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize,
    ordered: usize, render: usize, parse: usize, c: Plain, table: u64, q: Plain, s: Seq<u8>)
    -> (r: (Plain, File))
    requires ordered_entry(fs, main, id, ordered, render), render_opening(fs, render, parse),
        names_fenced(fs, ordered), table_ready(fs, ordered, c, table), part_reached(fs, bytes, ordered, c, q, s),
        forall |i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).code@.len() <= usize::MAX,
        q.h.len() + 700_000 < u64::MAX,
    ensures q.leads(fs, bytes, Turn::Go(r.0)), at_parse(fs, r.0, parse, r.1, s), r.1.src == q.l[14],
        r.1.names == table, r.0.h == q.h, r.0.used == q.used, r.0.paid == q.paid + 10,
{
    table_stays(fs, bytes, ordered, c, q, table);
    part_opens(fs, bytes, main, id, ordered, render, parse, q, s)
}

/// parse ends on the text of that part as the text alone determines, from
/// any machine in the state of the call of ordered.
pub(super) proof fn ordered_part_ends(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, w: Parser,
    main: usize, id: usize, ordered: usize, render: usize, c: Plain, table: u64, q: Plain, s: Seq<u8>)
    -> (r: (nat, u64, Plain, Plain, File))
    requires reads(fs, bytes, w), poised(fs, total, m, c), ordered_entry(fs, main, id, ordered, render),
        render_opening(fs, render, w.parse), names_fenced(fs, ordered), table_ready(fs, ordered, c, table),
        part_reached(fs, bytes, ordered, c, q, s),
        q.paid + 10 + file_ticks(s.len()) <= total,
        q.h.len() + file_handles(s.len()) <= 2_000_001,
        q.used + file_cells(s.len()) <= 32_000_000,
    ensures at_parse(fs, r.3, w.parse, r.4, s), r.4.names == table,
        file_done(fs, bytes, w, r.4, r.3, Words::Empty, (r.1, r.2)),
        surely(fs, bytes, total, m, r.0, match file_outcome(w, s, names(), seq![], 0, 0) {
            Ok(_) => Turn::Go(r.2),
            Err(_) => Turn::Fail(r.1, r.2),
        }),
{
    let (a, f) = ordered_part_opens(fs, bytes, main, id, ordered, render, w.parse, c, table, q, s);
    let v = parse_returns(fs, bytes, w, f, a, Words::Empty);
    let o = match file_outcome(w, s, names(), seq![], 0, 0) {
        Ok(_) => Turn::Go(v.1),
        Err(_) => Turn::Fail(v.0, v.1),
    };
    q.follow(fs, bytes, a, o);
    let e = c.turn(fs, bytes)->Go_0;
    let n = choose |n: nat| #[trigger] stays(fs, bytes, e, n, e.depth, ordered, part_pc() as int)
        && e.run(fs, bytes, n) == Turn::Go(q);
    assert(c.run(fs, bytes, n + 1) == Turn::Go(q));
    c.follow(fs, bytes, q, o);
    (carried(fs, bytes, total, m, c, o), v.0, v.1, a, f)
}
}
