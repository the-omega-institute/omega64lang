//! op_names builds the receiver's table of names, whatever ran before. From
//! the call sites in main and ordered the table and the source text reach
//! parse. No premise here speaks about a finished run.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::row_code::*;
use super::helper_progress::*;
use super::number_progress::named_at;
use super::row_progress::Refusal;
use super::parse_progress::*;
use super::legal_progress::legal_text_parses;
use super::replay_link::*;
use crate::business_graph::RawNode;
use crate::business_input::{bound_rows, indexed, index_sound, legal_source, lookup_agrees, mnemonic_at,
    name_placed};
use crate::business_verdict::names;
use crate::native_k5::Goal;

verus! {
/// The lookup by index finds every word that the receiver's names contain
/// and no other word.
pub(super) proof fn index_agrees()
    ensures forall |word: Seq<u8>| #[trigger] lookup_agrees(NAME_INDEX@, names(), word),
{
    let s = NAME_INDEX@;
    assert forall |j: int| 0 <= j < 64 implies (#[trigger] s[j] as u64).wrapping_sub(48) <= 33 by {
        index_small(j);
    }
    assert forall |i: int| 0 <= i < 33 implies #[trigger] indexed(s, names(), i) by {
        name_placed(i);
        index_names(i);
    }
    assert forall |word: Seq<u8>| #[trigger] lookup_agrees(s, names(), word) by {
        index_sound(s, names(), word);
    }
}

/// The instructions of op_names, as check_main_render reads them.
pub(super) open spec fn names_code(fs: Seq<Function>, bytes: Seq<u8>, id: usize) -> bool {
    let d = fs[id as int].code@;
    &&& fs[id as int].args == 0 && fs[id as int].slots == 1 && d.len() == 103
    &&& d[0].kind == Kind::Op(12) && d[1].kind == Kind::Local(Local::Set(0))
    &&& d[101].kind == Kind::Local(Local::Get(0)) && d[102].kind == Kind::Finish
    &&& forall |i: int| 0 <= i < 33 ==> #[trigger] main_name(d, bytes, i)
}

/// render hands its source and its names to parse first of all.
pub(super) open spec fn render_opening(fs: Seq<Function>, render: usize, parse: usize) -> bool {
    let d = fs[render as int].code@;
    &&& parse < render && fs[render as int].args == 4 && fs[render as int].slots == 12
    &&& d[0].kind == Kind::Local(Local::Get(0)) && d[1].kind == Kind::Local(Local::Get(2))
    &&& d[2].kind == Kind::Call(parse)
}

/// main in the modes 0 and 1: the ordinary entry and --selectors.
pub(super) open spec fn plain_entry(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize, render: usize)
    -> bool {
    let c = fs[main as int].code@;
    &&& id < main && render < main
    &&& c[18].kind == Kind::Local(Local::Push(1)) && column_text(c[19].kind, bytes, PROGRAM_PREFIX@)
    &&& c[20].kind == Kind::Call(id) && c[21].kind == Kind::Op(12) && c[22].kind == Kind::Call(render)
}

/// main in mode 2 and the call of render for one part.
pub(super) open spec fn ordered_entry(fs: Seq<Function>, main: usize, id: usize, ordered: usize, render: usize)
    -> bool {
    let c = fs[main as int].code@;
    let d = fs[ordered as int].code@;
    &&& id < main && render < ordered < main && fs[ordered as int].args == 3 && fs[ordered as int].slots == 24
    &&& c[12].kind == Kind::Local(Local::Push(1)) && c[13].kind == Kind::Call(id)
    &&& c[14].kind == Kind::Op(12) && c[15].kind == Kind::Call(ordered)
    &&& d[261].kind == Kind::Local(Local::Get(14)) && d[262].kind == Kind::Local(Local::Get(21))
    &&& d[263].kind == Kind::Local(Local::Get(1)) && d[264].kind == Kind::Local(Local::Get(2))
    &&& d[265].kind == Kind::Call(render)
}

/// The audit of the compiler source already checks all of these sites.
pub(super) proof fn entries_checked(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize, ordered: usize,
    render: usize, parse: usize, parent: usize, pc: int)
    requires ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, parse, render, parent, pc),
    ensures names_code(fs, bytes, id), render_opening(fs, render, parse),
        plain_entry(fs, bytes, main, id, render), ordered_entry(fs, main, id, ordered, render),
{
}

/// The heap after i names, over the heap at the call.
spec fn listed(old: Seq<Seq<u64>>, h: Seq<Seq<u64>>, i: int) -> bool {
    let n = old.len() as int;
    &&& h.len() == n + 1 + i && h[n].len() == i
    &&& forall |j: int| 0 <= j < n ==> #[trigger] h[j] == old[j]
    &&& forall |j: int| 0 <= j < i ==> (#[trigger] h[n][j]) == n + 1 + j && h[n + 1 + j] == cells(names()[j])
}

/// One name: a fresh buffer with its bytes, and its handle in the table.
proof fn name_pushed(fs: Seq<Function>, bytes: Seq<u8>, id: usize, old: Seq<Seq<u64>>, p: Plain, i: int)
    -> (q: Plain)
    requires names_code(fs, bytes, id), p.id == id, 0 <= i < 33, p.pc == 2 + 3 * i, p.x == Words::Empty,
        p.l == seq![old.len() as u64], listed(old, p.h, i), 0 < old.len(), old.len() + 34 <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), listed(old, q.h, i + 1), q.used <= p.used + 10,
        q == (Plain { pc: (p.pc + 3) as usize, h: q.h, used: q.used, paid: p.paid + 5, ..p }),
{
    let e = Words::Empty;
    let n = old.len() as u64;
    let v = p.h.len() as u64;
    let word = names()[i];
    mnemonic_at(i);
    assert(main_name(fs[id as int].code@, bytes, i));
    assert(cells(word).len() == word.len());
    let a = Plain { pc: (p.pc + 2) as usize, x: Words::Put(v, Box::new(Words::Put(n, Box::new(e)))),
        h: p.h.push(cells(word)), used: p.used + word.len(), paid: p.paid + 2, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let q = Plain { pc: (p.pc + 3) as usize, x: e, h: a.h.update(n as int, a.h[n as int].push(v)),
        used: a.used + 1, paid: a.paid + 3, ..a };
    one_step(fs, bytes, a, q);
    p.follow(fs, bytes, a, Turn::Go(q));
    let t = q.h[n as int];
    assert(t == p.h[n as int].push(v));
    assert forall |j: int| 0 <= j < i + 1 implies (#[trigger] t[j]) == n + 1 + j
        && q.h[n + 1 + j] == cells(names()[j]) by {
        if j < i { assert(p.h[n as int][j] == n + 1 + j); }
    }
    assert forall |j: int| 0 <= j < n implies #[trigger] q.h[j] == old[j] by { assert(p.h[j] == old[j]); }
    q
}

proof fn names_pushed(fs: Seq<Function>, bytes: Seq<u8>, id: usize, old: Seq<Seq<u64>>, p: Plain, i: int)
    -> (q: Plain)
    requires names_code(fs, bytes, id), p.id == id, 0 <= i <= 33, p.pc == 2 + 3 * i, p.x == Words::Empty,
        p.l == seq![old.len() as u64], listed(old, p.h, i), 0 < old.len(), old.len() + 34 <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), listed(old, q.h, 33), q.used <= p.used + 10 * (33 - i),
        q == (Plain { pc: 101, h: q.h, used: q.used, paid: p.paid + 5 * (33 - i), ..p }),
    decreases 33 - i,
{
    if i == 33 {
        assert(p.run(fs, bytes, 0) == Turn::Go(p));
        p
    } else {
        let a = name_pushed(fs, bytes, id, old, p, i);
        let q = names_pushed(fs, bytes, id, old, a, i + 1);
        p.follow(fs, bytes, a, Turn::Go(q));
        q
    }
}

/// What a call of op_names leaves: the table on the stack, 34 new buffers,
/// and every older buffer as it was.
pub(super) open spec fn names_built(p: Plain, q: Plain) -> bool {
    &&& q == gave(Plain { h: q.h, used: q.used, ..p }, p.h.len() as u64, p.x, p.paid + 169)
    &&& q.h.len() == p.h.len() + 34 && q.used <= p.used + 330
    &&& named_at(q.h, p.h.len() as u64, names())
    &&& forall |j: int| 0 <= j < p.h.len() ==> #[trigger] q.h[j] == p.h[j]
}

/// Every call of op_names returns the table names(). There is no condition
/// on the caller beyond room for the frame and the handles.
pub(super) proof fn names_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain) -> (q: Plain)
    requires names_code(fs, bytes, id), calls(fs, p, id), 0 < p.h.len(), p.h.len() + 34 <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), names_built(p, q),
{
    let e = Words::Empty;
    let n = p.h.len() as u64;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: p.x, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id, pc: 0, x: e, l: seq![0u64], rest, depth: p.depth + 1, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 1);
        reveal_with_fuel(Plain::run, 2);
        assert(a.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    let b = Plain { pc: 2, l: seq![n], h: p.h.push(seq![]), paid: a.paid + 3, ..a };
    assert(a.run(fs, bytes, 2) == Turn::Go(b)) by {
        reveal_with_fuel(Plain::run, 3);
        assert(a.l.update(0, n) =~= b.l);
    }
    p.follow(fs, bytes, a, Turn::Go(b));
    let c = names_pushed(fs, bytes, id, p.h, b, 0);
    p.follow(fs, bytes, b, Turn::Go(c));
    let q = gave(Plain { h: c.h, used: c.used, ..p }, n, p.x, p.paid + 169);
    assert(c.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, c, Turn::Go(q));
    q
}

/// The same in the replayer: no outcome that its contracts allow differs.
pub(super) proof fn names_always_return(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, id: usize,
    p: Plain) -> (r: (nat, Plain))
    requires names_code(fs, bytes, id), poised(fs, total, m, p), calls(fs, p, id), 0 < p.h.len(),
        p.paid + 169 <= total, p.h.len() + 34 <= 2_000_001, p.used + 330 <= 32_000_000,
    ensures surely(fs, bytes, total, m, r.0, Turn::Go(r.1)), names_built(p, r.1),
{
    let q = names_call(fs, bytes, id, p);
    (carried(fs, bytes, total, m, p, Turn::Go(q)), q)
}

/// parse is about to run on the text s with the table names().
pub(super) open spec fn at_parse(fs: Seq<Function>, q: Plain, parse: usize, c: File, s: Seq<u8>) -> bool {
    &&& calls(fs, q, parse) && c.given() && c.old == q.h && c.s == s && c.table == names()
    &&& q.x == Words::Put(c.names, Box::new(Words::Put(c.src, Box::new(Words::Empty))))
}

/// Both callers of render use this. The third operand is the table.
pub(super) proof fn render_opens(fs: Seq<Function>, bytes: Seq<u8>, render: usize, parse: usize, p: Plain,
    x: Words, src: u64, prefix: u64, table: u64, runtime: u64, s: Seq<u8>) -> (r: (Plain, File))
    requires render_opening(fs, render, parse), calls(fs, p, render),
        p.x == Words::Put(runtime, Box::new(Words::Put(table, Box::new(Words::Put(prefix,
            Box::new(Words::Put(src, Box::new(x)))))))),
        held(p.h, src), p.h[src as int] == cells(s), s.len() <= 524288, named_at(p.h, table, names()),
        p.h.len() + 700_000 < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(r.0)), at_parse(fs, r.0, parse, r.1, s), r.1.src == src,
        r.1.names == table, r.0.h == p.h, r.0.used == p.used, r.0.paid == p.paid + 6,
        r.0.id == render, r.0.pc == 2, r.0.l.len() == 12, r.0.l[0] == src, r.0.l[1] == prefix,
        r.0.l[2] == table, r.0.l[3] == runtime,
        r.0.depth == p.depth + 1, r.0.rest == (Frames::Above { id: p.id, pc: p.pc, x, l: p.l,
            rest: Box::new(p.rest) }),
{
    let e = Words::Empty;
    let l = seq![src, prefix, table, runtime, 0u64, 0, 0, 0, 0, 0, 0, 0];
    let a = Plain { id: render, pc: 0, x: e, l, depth: p.depth + 1, paid: p.paid + 4,
        rest: Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 5);
        reveal_with_fuel(Plain::run, 2);
        assert(a.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    let q = Plain { pc: 2, x: Words::Put(table, Box::new(Words::Put(src, Box::new(e)))), paid: a.paid + 2, ..a };
    assert(a.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, a, Turn::Go(q));
    index_agrees();
    (q, File { s, src, names: table, table: names(), old: q.h })
}

/// Resources from main to the call of parse.
pub(super) spec const ENTRY_TICKS: int = 179;
pub(super) spec const ENTRY_HANDLES: int = 36;
pub(super) spec const ENTRY_CELLS: int = 337;

/// The ordinary entry and --selectors, from the first instruction after the
/// mode tests. Buffer 1 holds the text, as the host stores it.
pub(super) proof fn plain_opens(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize, render: usize,
    parse: usize, p: Plain, s: Seq<u8>) -> (r: (Plain, File))
    requires names_code(fs, bytes, id), plain_entry(fs, bytes, main, id, render),
        render_opening(fs, render, parse), p.id == main, p.pc == 18, p.x == Words::Empty,
        0 <= p.depth, p.depth + main < 128, held(p.h, 1), p.h[1] == cells(s), s.len() <= 524288,
        p.h.len() + 700_036 < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(r.0)), at_parse(fs, r.0, parse, r.1, s), r.1.src == 1,
        r.1.names == p.h.len() + 1, r.0.paid == p.paid + ENTRY_TICKS,
        r.0.h.len() == p.h.len() + ENTRY_HANDLES, r.0.used <= p.used + ENTRY_CELLS,
        r.0.id == render, r.0.pc == 2, r.0.l.len() == 12, r.0.l[0] == 1, r.0.l[1] == p.h.len(),
        r.0.l[2] == p.h.len() + 1, r.0.l[3] == p.h.len() + 35,
        r.0.h[p.h.len() as int + 35].len() == 0,
        r.0.depth == p.depth + 1, r.0.rest == (Frames::Above { id: main, pc: 22, x: Words::Empty,
            l: p.l, rest: Box::new(p.rest) }),
        forall |j: int| 0 <= j < p.h.len() ==> #[trigger] r.0.h[j] == p.h[j],
{
    let e = Words::Empty;
    let k = p.h.len() as u64;
    let one = Words::Put(1, Box::new(e));
    let head = Words::Put(k, Box::new(one));
    let word = PROGRAM_PREFIX@;
    assert(cells(word).len() == 7);
    let a = Plain { pc: 20, x: head, h: p.h.push(cells(word)), used: p.used + 7, paid: p.paid + 2, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let b = names_call(fs, bytes, id, a);
    p.follow(fs, bytes, a, Turn::Go(b));
    let table = a.h.len() as u64;
    let c = Plain { pc: 22, x: Words::Put(b.h.len() as u64, Box::new(Words::Put(table, Box::new(head)))),
        h: b.h.push(seq![]), paid: b.paid + 2, ..b };
    one_step(fs, bytes, b, c);
    p.follow(fs, bytes, b, Turn::Go(c));
    assert(c.h[1] == a.h[1]);
    assert forall |j: int| 0 <= j < p.h.len() implies #[trigger] c.h[j] == p.h[j] by {
        assert(c.h[j] == b.h[j] && b.h[j] == a.h[j]);
    }
    let r = render_opens(fs, bytes, render, parse, c, e, 1, k, table, b.h.len() as u64, s);
    p.follow(fs, bytes, c, Turn::Go(r.0));
    r
}

/// The ordered entry up to the call of ordered: the table is ready.
pub(super) proof fn ordered_opens(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize, ordered: usize,
    render: usize, p: Plain) -> (q: Plain)
    requires names_code(fs, bytes, id), ordered_entry(fs, main, id, ordered, render), p.id == main, p.pc == 12,
        p.x == Words::Empty, 0 <= p.depth, p.depth + main < 128, 0 < p.h.len(), p.h.len() + 35 <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), calls(fs, q, ordered), named_at(q.h, p.h.len() as u64, names()),
        q.x == Words::Put((p.h.len() + 34) as u64, Box::new(Words::Put(p.h.len() as u64,
            Box::new(Words::Put(1, Box::new(Words::Empty)))))),
        q.paid == p.paid + 172, q.h.len() == p.h.len() + 35, q.used <= p.used + 330,
        forall |j: int| 0 <= j < p.h.len() ==> #[trigger] q.h[j] == p.h[j],
{
    let e = Words::Empty;
    let a = Plain { pc: 13, x: Words::Put(1, Box::new(e)), paid: p.paid + 1, ..p };
    one_step(fs, bytes, p, a);
    let b = names_call(fs, bytes, id, a);
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = Plain { pc: 15, x: Words::Put(b.h.len() as u64, Box::new(b.x)), h: b.h.push(seq![]),
        paid: b.paid + 2, ..b };
    one_step(fs, bytes, b, q);
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}

/// The ordered entry from the arguments of render for one part. Whether the
/// table still stands there is a premise: ordered itself is not covered.
pub(super) proof fn part_opens(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize, ordered: usize,
    render: usize, parse: usize, p: Plain, s: Seq<u8>) -> (r: (Plain, File))
    requires ordered_entry(fs, main, id, ordered, render), render_opening(fs, render, parse), p.id == ordered,
        p.pc == 261, p.x == Words::Empty, p.l.len() == 24, 0 <= p.depth, p.depth + ordered < 128,
        held(p.h, p.l[14]), p.h[p.l[14] as int] == cells(s), s.len() <= 524288,
        named_at(p.h, p.l[1], names()), p.h.len() + 700_000 < u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(r.0)), at_parse(fs, r.0, parse, r.1, s), r.1.src == p.l[14],
        r.1.names == p.l[1], r.0.h == p.h, r.0.used == p.used, r.0.paid == p.paid + 10,
{
    let e = Words::Empty;
    let a = Plain { pc: 265, x: Words::Put(p.l[2], Box::new(Words::Put(p.l[1], Box::new(Words::Put(p.l[21],
        Box::new(Words::Put(p.l[14], Box::new(e)))))))), paid: p.paid + 4, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 5); }
    let r = render_opens(fs, bytes, render, parse, a, e, p.l[14], p.l[21], p.l[1], p.l[2], s);
    p.follow(fs, bytes, a, Turn::Go(r.0));
    r
}

/// The ordinary entry and --selectors on any text within the input limit:
/// parse is reached and ends as the text determines.
pub(super) proof fn plain_always_ends(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, w: Parser,
    main: usize, id: usize, render: usize, p: Plain, s: Seq<u8>) -> (r: (nat, u64, Plain, Plain, File))
    requires reads(fs, bytes, w), poised(fs, total, m, p), names_code(fs, bytes, id),
        plain_entry(fs, bytes, main, id, render), render_opening(fs, render, w.parse),
        p.id == main, p.pc == 18, p.x == Words::Empty, p.depth + main < 128,
        held(p.h, 1), p.h[1] == cells(s), s.len() <= 524288,
        p.paid + ENTRY_TICKS + file_ticks(s.len()) <= total,
        p.h.len() + ENTRY_HANDLES + file_handles(s.len()) <= 2_000_001,
        p.used + ENTRY_CELLS + file_cells(s.len()) <= 32_000_000,
    ensures at_parse(fs, r.3, w.parse, r.4, s), r.4.names == p.h.len() + 1,
        file_done(fs, bytes, w, r.4, r.3, Words::Empty, (r.1, r.2)),
        surely(fs, bytes, total, m, r.0, match file_outcome(w, s, names(), seq![], 0, 0) {
            Ok(_) => Turn::Go(r.2),
            Err(_) => Turn::Fail(r.1, r.2),
        }),
{
    let (q, c) = plain_opens(fs, bytes, main, id, render, w.parse, p, s);
    let v = parse_returns(fs, bytes, w, c, q, Words::Empty);
    let o = match file_outcome(w, s, names(), seq![], 0, 0) {
        Ok(_) => Turn::Go(v.1),
        Err(_) => Turn::Fail(v.0, v.1),
    };
    p.follow(fs, bytes, q, o);
    (carried(fs, bytes, total, m, p, o), v.0, v.1, q, c)
}

/// A legal text from the same position. Table and lookup are no longer
/// premises: they follow from the instructions.
pub(super) proof fn plain_legal_text_parses(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine,
    w: Parser, main: usize, id: usize, render: usize, p: Plain, s: Seq<u8>, nodes: Seq<RawNode>,
    obs: Seq<Goal>, views: Seq<Layout>) -> (r: (nat, Plain, Plain, File))
    requires legal_source(s, nodes, obs, views),
        reads(fs, bytes, w), poised(fs, total, m, p), names_code(fs, bytes, id),
        plain_entry(fs, bytes, main, id, render), render_opening(fs, render, w.parse),
        p.id == main, p.pc == 18, p.x == Words::Empty, p.depth + main < 128,
        held(p.h, 1), p.h[1] == cells(s),
        p.paid + ENTRY_TICKS + file_ticks(s.len()) <= total,
        p.h.len() + ENTRY_HANDLES + file_handles(s.len()) <= 2_000_001,
        p.used + ENTRY_CELLS + file_cells(s.len()) <= 32_000_000,
    ensures surely(fs, bytes, total, m, r.0, Turn::Go(r.1)), at_parse(fs, r.2, w.parse, r.3, s),
        r.1 == gave(Plain { h: r.1.h, used: r.1.used, ..r.2 }, r.3.rows(), Words::Empty, r.1.paid),
        r.3.rows() < r.1.h.len(), bound_rows(s, r.1.h[r.3.rows() as int], nodes, obs, views),
{
    index_agrees();
    let rows = legal_text_parses(w, s, nodes, obs, views);
    assert(file_outcome(w, s, names(), seq![], 0, 0) == Ok::<Seq<u64>, Refusal>(rows));
    let (n, _, v, q, c) = plain_always_ends(fs, bytes, total, m, w, main, id, render, p, s);
    (n, v, q, c)
}
}

verus! {
/// Parse a legal input from the root frame, including both mode tests.
/// Only the reads in main use the supplied mode. The checked parser runs
/// under the original replay contracts. No completed parse is a premise.
pub(super) proof fn root_legal_text_parses(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>,
    root: crate::procedure::ReplayStart, mode: u64, v: Seq<Machine>, out: Seq<Answer>,
    w: Parser, main: usize, id: usize, ordered: usize, render: usize, parent: usize, pc: int,
    nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>) -> (r: (nat, Plain, Plain, File))
    requires root.initial(fs, s, 500_000_000), mode <= 1, main < 127,
        mode_block(fs, bytes, mode, v, out, 0), v[0] == root_machine(root),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, mode, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc),
        reads(fs, bytes, w), legal_source(s, nodes, obs, views),
    ensures 8 < v.len(), 8 <= out.len(), v[8].id == main, v[8].b.vm.frame.pc == 18, v[8].b.vm.fuel + 19 == 500_000_000,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        surely(fs, bytes, 500_000_000, v[8], r.0, Turn::Go(r.1)),
        at_parse(fs, r.2, w.parse, r.3, s),
        r.1 == gave(Plain { h: r.1.h, used: r.1.used, ..r.2 }, r.3.rows(), Words::Empty, r.1.paid),
        r.3.rows() < r.1.h.len(), bound_rows(s, r.1.h[r.3.rows() as int], nodes, obs, views),
{
    entries_checked(fs, bytes, main, id, ordered, render, w.parse, parent, pc);
    let p = launch_branch(fs, bytes, s, 500_000_000, root, mode, v, out, main, id, render);
    plain_legal_text_parses(fs, bytes, 500_000_000, v[8], w, main, id, render, p, s, nodes, obs, views)
}
}

verus! {
/// The handle of the table and all its entries predate the parse.
proof fn preserved_names(a: Seq<Seq<u64>>, b: Seq<Seq<u64>>, id: u64)
    requires a.len() <= b.len(), named_at(a, id, names()),
        forall |j: int| 0 <= j < a.len() ==> #[trigger] b[j] == a[j],
    ensures named_at(b, id, names()),
{
    assert(b[id as int] == a[id as int]);
    assert forall |i: int| 0 <= i < names().len() implies held(b, #[trigger] b[id as int][i])
        && b[b[id as int][i] as int] == cells(names()[i]) by {
        let k = a[id as int][i];
        assert(held(a, k));
        assert(b[k as int] == a[k as int]);
    }
}

proof fn parsed_file(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, s: Seq<u8>, q: Plain, c: File,
    nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>) -> (z: Plain)
    requires reads(fs, bytes, w), at_parse(fs, q, w.parse, c, s), legal_source(s, nodes, obs, views),
    ensures q.leads(fs, bytes, Turn::Go(z)), z == gave(Plain { h: z.h, used: z.used, ..q },
            c.rows(), Words::Empty, z.paid),
        q.h.len() < z.h.len(), bound_rows(s, z.h[q.h.len() as int], nodes, obs, views),
        forall |j: int| 0 <= j < q.h.len() ==> #[trigger] z.h[j] == q.h[j],
        named_at(z.h, c.names, names()), z.paid <= q.paid + file_ticks(s.len()),
        z.h.len() <= q.h.len() + file_handles(s.len()), z.used <= q.used + file_cells(s.len()),
{
    let rows = legal_text_parses(w, s, nodes, obs, views);
    assert(file_outcome(w, s, names(), seq![], 0, 0) == Ok::<Seq<u64>, Refusal>(rows));
    let (_, z) = parse_returns(fs, bytes, w, c, q, Words::Empty);
    preserved_names(q.h, z.h, c.names);
    z
}

pub(super) open spec fn suspended_main(q: Plain, main: usize) -> bool {
    match q.rest {
        Frames::Above { id, pc, x, rest, .. } => id == main && pc == 22 && x == Words::Empty && *rest == Frames::Bottom,
        Frames::Bottom => false,
    }
}

/// Return to the instruction immediately after Call(parse). Retain the
/// source, preloaded or deferred table, and both unused stream positions.
pub(super) proof fn business_parse(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, mode: u64, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>)
    -> (r: (nat, Plain, Plain))
    requires root.initial(fs, s, 500_000_000), mode <= 1, main < 127, table.len() <= 524288,
        loaded(mode, s, table, &heap, &h),
        mode_block(fs, bytes, mode, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, mode, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        legal_source(s, nodes, obs, views),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        v[8].b.vm.fuel + 19 == 500_000_000,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        surely(fs, bytes, 500_000_000, v[8], r.0, Turn::Go(r.1)),
        r.2.id == render, r.2.pc == 2, r.2.paid == 198, r.2.h.len() == 42,
        r.1.depth == 2, suspended_main(r.1, main),
        exists |start: Plain| poised(fs, 500_000_000, v[8], start)
            && #[trigger] start.leads(fs, bytes, Turn::Go(r.1)),
        r.2.x == Words::Put(7, Box::new(Words::Put(1, Box::new(Words::Empty)))),
        r.1.id == render, r.1.pc == 3, r.1.l.len() == 12, r.1.l[0] == 1, r.1.l[1] == 6,
        r.1.l[2] == 7, r.1.l[3] == 41, r.1.x == Words::Put(42, Box::new(Words::Empty)),
        r.1.h.len() > 42, bound_rows(s, r.1.h[42], nodes, obs, views),
        r.1.h[1] == cells(s), r.1.h[2] == cells(startup_table(mode, table)),
        r.1.h[41].len() == 0,
        r.1.h[4].len() == 0, r.1.h[5].len() == 0, named_at(r.1.h, 7, names()),
        r.1.paid <= 270_672_678, r.1.h.len() <= 589_890, r.1.used <= 4_146_089 + startup_table(mode, table).len(),
{
    entries_checked(fs, bytes, main, id, ordered, render, w.parse, parent, pc);
    let p = business_branch(fs, bytes, s, table, root, mode, heap, h, v, out, main, id, render);
    let (q, c) = plain_opens(fs, bytes, main, id, render, w.parse, p, s);
    let z = parsed_file(fs, bytes, w, s, q, c, nodes, obs, views);
    assert(z.h[41] == q.h[41]);
    p.follow(fs, bytes, q, Turn::Go(z));
    assert forall |j: int| 0 <= j < 6 implies #[trigger] z.h[j] == heap.words()[j]@ by {
        assert(z.h[j] == q.h[j] && q.h[j] == p.h[j]);
    }
    (carried(fs, bytes, 500_000_000, v[8], p, Turn::Go(z)), z, q)
}
}

verus! {
/// The length test in render reads handle two. The bytes themselves are
/// authenticated separately. The diagnostic is a new handle, even on error.
pub(super) open spec fn length_result(p: Plain) -> Turn {
    let q = Plain { pc: 13, x: Words::Empty, l: p.l.update(4, 42), paid: p.paid + 18, ..p };
    if p.h[2].len() == GENESIS_BYTES {
        Turn::Go(q)
    } else {
        Turn::Fail(p.h.len() as u64, Plain { pc: 11, h: p.h.push(cells(BAD_GENESIS@)),
            used: p.used + BAD_GENESIS@.len(), paid: q.paid + 3, ..q })
    }
}

proof fn check_length(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires render_genesis_code(fs, bytes, p.id), super::neg_code(fs, 0),
        fs[p.id as int].code@[3].kind == Kind::Local(Local::Set(4)),
        p.pc == 3, p.l.len() == 12, 0 < p.id, p.depth < 128,
        p.x == Words::Put(42, Box::new(Words::Empty)),
        42 < p.h.len() < u64::MAX, p.h[2].len() <= u64::MAX,
    ensures p.run(fs, bytes, if p.h[2].len() == GENESIS_BYTES { 11 } else { 13 }) == length_result(p),
        p.leads(fs, bytes, length_result(p)),
{
    reveal(render_genesis_code);
    let e = Words::Empty;
    let same = p.h[2].len() == GENESIS_BYTES;
    let a = Plain { pc: 5, x: Words::Put(2, Box::new(e)), l: p.l.update(4, 42), paid: p.paid + 2, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let b = Plain { pc: 8, x: Words::Put(bit(same), Box::new(e)), paid: a.paid + 8, ..a };
    assert(a.run(fs, bytes, 3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 4); }
    let c = gave(b, bit(!same), e, b.paid + 7);
    assert(b.run(fs, bytes, 5) == Turn::Go(c)) by {
        reveal_with_fuel(top, 2);
        reveal_with_fuel(Plain::run, 6);
    }
    let tail: nat = if same { 1 } else { 3 };
    assert(c.run(fs, bytes, tail) == length_result(p)) by { reveal_with_fuel(Plain::run, 4); }
    b.chain(fs, bytes, 5, c, tail);
    a.chain(fs, bytes, 3, b, 5 + tail);
    p.chain(fs, bytes, 2, a, 8 + tail);
    assert(p.run(fs, bytes, 10 + tail) == length_result(p));
}
}

verus! {
/// Mode zero has the table before entering main. The initial mode steps
/// are the only supplied steps. In particular there is no assumed parse,
/// outcome of the comparison, or trace through the diagnostic.
pub(super) proof fn ordinary_length(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>)
    -> (r: (nat, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() <= 524288,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        legal_source(s, nodes, obs, views),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        v[8].b.vm.fuel + 19 == 500_000_000,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        r.1.id == render, r.1.pc == 3, r.1.depth == 2, suspended_main(r.1, main),
        r.1.l.len() == 12, r.1.l[0] == 1, r.1.l[1] == 6, r.1.l[2] == 7, r.1.l[3] == 41,
        r.1.x == Words::Put(42, Box::new(Words::Empty)),
        r.1.h.len() > 42, bound_rows(s, r.1.h[42], nodes, obs, views),
        r.1.h[1] == cells(s), r.1.h[2] == cells(table),
        r.1.h[41].len() == 0,
        exists |start: Plain| poised(fs, 500_000_000, v[8], start)
            && #[trigger] start.leads(fs, bytes, length_result(r.1)),
        r.1.h[4].len() == 0, r.1.h[5].len() == 0, named_at(r.1.h, 7, names()),
        r.1.paid <= 270_672_678, r.1.h.len() <= 589_890, r.1.used <= 4_146_089 + table.len(),
        r.1.run(fs, bytes, if table.len() == GENESIS_BYTES { 11 } else { 13 }) == length_result(r.1),
        surely(fs, bytes, 500_000_000, v[8], r.0, length_result(r.1)),
{
    let (_, q, _) = business_parse(fs, bytes, s, table, root, 0, heap, h, v, out, w, main, id,
        ordered, render, parent, pc, nodes, obs, views);
    let p = choose |start: Plain| poised(fs, 500_000_000, v[8], start)
        && #[trigger] start.leads(fs, bytes, Turn::Go(q));
    check_length(fs, bytes, q);
    p.follow(fs, bytes, q, length_result(q));
    (carried(fs, bytes, 500_000_000, v[8], p, length_result(q)), q)
}
}

verus! {
/// The machine constructs the Rust runtime in slot 41. A nonempty buffer
/// skips the call, as on a later part of an ordered compilation.
pub(super) open spec fn runtime_target(fs: Seq<Function>, p: Plain, machine: usize) -> Plain {
    if p.h[41].len() == 0 {
        Plain {
            id: machine, pc: 0, depth: p.depth + 1, paid: p.paid + 16,
            l: Seq::new(fs[machine as int].slots as nat, |i: int| if i == 0 { 41u64 }
                else if i == 1 { 1u64 } else { 0u64 }),
            rest: Frames::Above { id: p.id, pc: 19, x: Words::Empty, l: p.l, rest: Box::new(p.rest) },
            ..p
        }
    } else {
        Plain { pc: 26, paid: p.paid + 12, ..p }
    }
}

proof fn runtime_branch(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, machine: usize)
    requires render_runtime_code(fs, bytes, p.id, machine), super::neg_code(fs, 0),
        p.pc == 13, p.l.len() == 12, p.l[3] == 41, p.depth == 2, p.x == Words::Empty,
        41 < p.h.len(), p.h[41].len() <= u64::MAX,
    ensures p.run(fs, bytes, if p.h[41].len() == 0 { 11 } else { 8 })
        == Turn::Go(runtime_target(fs, p, machine)),
{
    reveal(render_runtime_code);
    let e = Words::Empty;
    let n = p.h[41].len();
    let a = Plain { pc: 15, x: Words::Put(n as u64, Box::new(e)), paid: p.paid + 4, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let b = gave(a, bit(n == 0), e, a.paid + 7);
    assert(a.run(fs, bytes, 5) == Turn::Go(b)) by {
        reveal_with_fuel(top, 2);
        reveal_with_fuel(Plain::run, 6);
    }
    let q = runtime_target(fs, p, machine);
    if n == 0 {
        let c = Plain { pc: 19, paid: p.paid + 14,
            x: Words::Put(1, Box::new(Words::Put(41, Box::new(e)))), ..p };
        assert(b.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
        assert(c.run(fs, bytes, 1) == Turn::Go(q)) by {
            reveal_with_fuel(top, 3);
            reveal_with_fuel(Plain::run, 2);
            assert(ext_equal(q.l, c.turn(fs, bytes)->Go_0.l));
        }
        b.chain(fs, bytes, 3, c, 1);
        a.chain(fs, bytes, 5, b, 4);
        p.chain(fs, bytes, 2, a, 9);
    } else {
        assert(b.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
        a.chain(fs, bytes, 5, b, 1);
        p.chain(fs, bytes, 2, a, 6);
    }
}
}

verus! {
/// The runtime is not a supplied input. Main allocates its buffer just
/// before calling render, and parse preserves it. The first call to
/// machine therefore takes place for every legal source.
pub(super) proof fn ordinary_machine_entry(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, machine: usize,
    nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>) -> (r: (nat, Plain, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, machine), legal_source(s, nodes, obs, views),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        v[8].b.vm.fuel + 19 == 500_000_000,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        surely(fs, bytes, 500_000_000, v[8], r.0, Turn::Go(r.1)),
        r.2.id == render, r.2.pc == 13, r.2.depth == 2, suspended_main(r.2, main),
        r.2.l.len() == 12, r.2.l[0] == 1, r.2.l[1] == 6, r.2.l[2] == 7, r.2.l[3] == 41, r.2.l[4] == 42,
        r.2.x == Words::Empty, r.2.run(fs, bytes, 11) == Turn::Go(r.1),
        r.1 == runtime_target(fs, r.2, machine), r.1.id == machine, r.1.pc == 0,
        r.1.depth == 3, r.1.x == Words::Empty, r.1.l.len() >= 2, r.1.l[0] == 41, r.1.l[1] == 1,
        r.1.rest == (Frames::Above { id: render, pc: 19, x: Words::Empty, l: r.2.l, rest: Box::new(r.2.rest) }),
        r.1.h == r.2.h, r.1.used == r.2.used, r.1.paid == r.2.paid + 16, r.1.paid <= 270_672_712,
        42 < r.1.h.len() <= 589_890, r.1.used <= 4_146_089 + table.len(),
        r.1.h[1] == cells(s), r.1.h[2] == cells(table), r.1.h[41].len() == 0,
        r.1.h[4].len() == 0, r.1.h[5].len() == 0, named_at(r.1.h, 7, names()),
        bound_rows(s, r.1.h[42], nodes, obs, views),
{
    crate::business_bounds::genesis_table_fits();
    let (_, z) = ordinary_length(fs, bytes, s, table, root, heap, h, v, out, w, main, id,
        ordered, render, parent, pc, nodes, obs, views);
    let p = choose |start: Plain| poised(fs, 500_000_000, v[8], start)
        && #[trigger] start.leads(fs, bytes, length_result(z));
    let a = length_result(z)->Go_0;
    runtime_branch(fs, bytes, a, machine);
    let q = runtime_target(fs, a, machine);
    assert(a.run(fs, bytes, 11) == Turn::Go(q));
    p.follow(fs, bytes, a, Turn::Go(q));
    (carried(fs, bytes, 500_000_000, v[8], p, Turn::Go(q)), q, a)
}
}
