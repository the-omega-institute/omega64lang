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
/// Keep the very same initial state and step count when extending a prefix.
/// The input witness has not been chosen from a later machine state.
proof fn extend_to_machine(fs: Seq<Function>, bytes: Seq<u8>, m: Machine, a: Plain, q: Plain)
    -> (k: nat)
    requires exists |p: Plain| poised(fs, 500_000_000, m, p)
            && #[trigger] p.leads(fs, bytes, Turn::Go(a)),
        a.run(fs, bytes, 11) == Turn::Go(q), within(500_000_000, q),
    ensures surely(fs, bytes, 500_000_000, m, k, Turn::Go(q)),
        exists |p: Plain| poised(fs, 500_000_000, m, p)
            && #[trigger] p.run(fs, bytes, k) == Turn::Go(q),
{
    let p = choose |start: Plain| poised(fs, 500_000_000, m, start)
        && #[trigger] start.leads(fs, bytes, Turn::Go(a));
    let n = choose |n: nat| #[trigger] p.run(fs, bytes, n) == Turn::Go(a);
    p.chain(fs, bytes, n, a, 11);
    assert(p.run(fs, bytes, n+11) == Turn::Go(q));
    carry(fs, bytes, 500_000_000, m, p, Turn::Go(q), n+11);
    n+11
}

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
        exists |p: Plain| poised(fs, 500_000_000, v[8], p)
            && #[trigger] p.run(fs, bytes, r.0) == Turn::Go(r.1),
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
    let a = length_result(z)->Go_0;
    runtime_branch(fs, bytes, a, machine);
    let q = runtime_target(fs, a, machine);
    assert(a.run(fs, bytes, 11) == Turn::Go(q));
    assert(within(500_000_000, q));
    let k = extend_to_machine(fs, bytes, v[8], a, q);
    (k, q, a)
}
}

verus! {
/// First the shared binary rules, then drop and the two row operations.
pub(super) open spec fn rule_name(i: int) -> Seq<u8> {
    if i < 12 { crate::audit_rules::WORD_RULES@[i].0.spec_bytes() }
    else if i == 12 { b"drop"@ }
    else if i == 13 { b"require_row"@ }
    else { b"show_row"@ }
}

pub(super) open spec fn rule_expr(i: int) -> Seq<u8> {
    if i < 12 { crate::audit_rules::WORD_RULES@[i].1.spec_bytes() }
    else if i == 12 { b"let _=a"@ }
    else if i == 13 { b"assert!(a!=0,\"row {b} {label}\")"@ }
    else { b"println!(\"{label} {a} {b} {c} {d}\")"@ }
}

pub(super) open spec fn rule_take(i: int) -> u64 { if i == 12 { 1 } else if i == 14 { 4 } else { 2 } }

pub(super) open spec fn rule_give(i: int) -> u64 { if i < 12 { 1 } else { 0 } }

spec fn literals(n: int) -> int
    decreases n when n >= 0
{
    if n == 0 { 0 } else {
        literals(n-1) + rule_name(n-1).len() + rule_expr(n-1).len()
    }
}

use crate::audit_rules::rule_width;

proof fn table_bytes()
    ensures literals(13) == 223, literals(15) == 308,
{
    rule_width(0); rule_width(1); rule_width(2); rule_width(3);
    assert(literals(0) == 0);
    assert(literals(1) == 21);
    assert(literals(2) == 43);
    assert(literals(3) == 65);
    assert(literals(4) == 71);
    rule_width(4); rule_width(5); rule_width(6); rule_width(7);
    assert(literals(5) == 77);
    assert(literals(6) == 110);
    assert(literals(7) == 143);
    assert(literals(8) == 150);
    rule_width(8); rule_width(9); rule_width(10); rule_width(11);
    assert(literals(9) == 155);
    assert(literals(10) == 161);
    assert(literals(11) == 187);
    assert(literals(12) == 212);
    assert(literals(13) == 223);
    assert(literals(14) == 265);
}
}


verus! {
/// The binding used by both arithmetic and machine.
pub(super) open spec fn binding_code(fs: Seq<Function>) -> bool {
    let c = fs[22].code@;
    &&& 22 < fs.len() && fs[22].args == 6 && fs[22].slots == 6 && c.len() == 14
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Get(2))
    &&& c[2].kind == Kind::Op(16)
    &&& c[3].kind == Kind::Local(Local::Get(1)) && c[4].kind == Kind::Local(Local::Get(3))
    &&& c[5].kind == Kind::Op(16)
    &&& c[6].kind == Kind::Local(Local::Get(1)) && c[7].kind == Kind::Local(Local::Get(4))
    &&& c[8].kind == Kind::Op(16)
    &&& c[9].kind == Kind::Local(Local::Get(1)) && c[10].kind == Kind::Local(Local::Get(5))
    &&& c[11].kind == Kind::Op(16)
    &&& c[12].kind == Kind::Local(Local::Push(0)) && c[13].kind == Kind::Finish
}

pub(super) open spec fn binding_args(n: u64, t: u64, w: u64, take: u64, give: u64, expr: u64) -> Words {
    let a = Words::Put(n, Box::new(Words::Empty));
    let b = Words::Put(t, Box::new(a));
    let c = Words::Put(w, Box::new(b));
    let d = Words::Put(take, Box::new(c));
    let e = Words::Put(give, Box::new(d));
    Words::Put(expr, Box::new(e))
}

pub(super) open spec fn put_rule(h: Seq<Seq<u64>>, n: u64, t: u64, w: u64, take: u64, give: u64,
    expr: u64) -> Seq<Seq<u64>> {
    h.update(n as int, h[n as int].push(w)).update(t as int, h[t as int].push(take).push(give).push(expr))
}

/// The six argument transfers, four writes and one result cost 6 + 4 * 5 + 1 ticks.
pub(super) proof fn store_rule(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: u64, t: u64, w: u64,
    take: u64, give: u64, expr: u64)
    requires binding_code(fs), 22 < p.id < fs.len(), 0 <= p.depth < 128, p.pc + 1 < usize::MAX,
        p.pc < fs[p.id as int].code@.len(), fs[p.id as int].code@[p.pc as int].kind == Kind::Call(22),
        p.x == binding_args(n, t, w, take, give, expr), 0 < n < p.h.len(), 0 < t < p.h.len(), n != t,
    ensures p.run(fs, bytes, 15) == Turn::Go(Plain {
        pc: (p.pc + 1) as usize, x: Words::Put(0, Box::new(Words::Empty)),
        h: put_rule(p.h, n, t, w, take, give, expr), paid: p.paid + 27, used: p.used + 4, ..p
    }),
{
    let e = Words::Empty;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 22, pc: 0, x: e, l: seq![n, t, w, take, give, expr], rest,
        depth: p.depth + 1, paid: p.paid + 6, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 7);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(a.l, p.turn(fs, bytes)->Go_0.l));
    }
    let b = Plain { pc: 3, h: p.h.update(n as int, p.h[n as int].push(w)),
        paid: a.paid + 5, used: a.used + 1, ..a };
    assert(a.run(fs, bytes, 3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 4); }
    let r = p.h[t as int].push(take);
    let c = Plain { pc: 6, h: b.h.update(t as int, r), paid: b.paid + 5, used: b.used + 1, ..b };
    assert(b.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
    let d = Plain { pc: 9, h: c.h.update(t as int, r.push(give)), paid: c.paid + 5, used: c.used + 1, ..c };
    assert(c.run(fs, bytes, 3) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 4); }
    let h = d.h.update(t as int, r.push(give).push(expr));
    let z = Plain { pc: 12, h, paid: d.paid + 5, used: d.used + 1, ..d };
    assert(d.run(fs, bytes, 3) == Turn::Go(z)) by { reveal_with_fuel(Plain::run, 4); }
    assert(ext_equal(h, put_rule(p.h, n, t, w, take, give, expr)));
    assert(z.run(fs, bytes, 2) == Turn::Go(leaves(z, 0, z.paid + 1))) by { reveal_with_fuel(Plain::run, 3); }
    d.chain(fs, bytes, 3, z, 2);
    c.chain(fs, bytes, 3, d, 5);
    b.chain(fs, bytes, 3, c, 8);
    a.chain(fs, bytes, 3, b, 11);
    p.chain(fs, bytes, 1, a, 14);
}
}

verus! {
pub(super) open spec fn rule_site(c: Seq<Instruction>, bytes: Seq<u8>, pc: int, d: usize, i: int) -> bool {
    &&& 0 <= pc && pc + 8 <= c.len() && d < usize::MAX
    &&& c[pc].kind == Kind::Local(Local::Get(d))
    &&& c[pc+1].kind == Kind::Local(Local::Get((d+1) as usize))
    &&& column_text(c[pc+2].kind, bytes, rule_name(i))
    &&& c[pc+3].kind == Kind::Local(Local::Push(rule_take(i)))
    &&& c[pc+4].kind == Kind::Local(Local::Push(rule_give(i)))
    &&& column_text(c[pc+5].kind, bytes, rule_expr(i))
    &&& c[pc+6].kind == Kind::Call(22) && c[pc+7].kind == Kind::Op(22)
}

spec fn extended(h: Seq<Seq<u64>>, n: int, i: int) -> Seq<Seq<u64>> {
    put_rule(h.push(cells(rule_name(i))).push(cells(rule_expr(i))), n as u64, (n+1) as u64,
        h.len() as u64, rule_take(i), rule_give(i), (h.len()+1) as u64)
}

/// Six operands, the binding itself, and disposal of its return value.
proof fn rule_step(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, d: usize, n: int, i: int) -> (q: Plain)
    requires binding_code(fs), 22 < p.id < fs.len(), 0 <= p.depth < 128, p.x == Words::Empty,
        p.pc + 8 < usize::MAX, d + 1 < p.l.len(), 0 <= i < 15,
        rule_site(fs[p.id as int].code@, bytes, p.pc as int, d, i),
        0 < n && n+1 < p.h.len(), p.h.len() + 2 <= u64::MAX,
        p.l[d as int] == n, p.l[d+1] == n+1,
    ensures p.run(fs, bytes, 22) == Turn::Go(q),
        q == (Plain { pc: (p.pc + 8) as usize, h: extended(p.h, n, i), paid: p.paid + 35,
            used: p.used + 4 + rule_name(i).len() + rule_expr(i).len(), ..p }),
{
    let w = p.h.len() as u64;
    let r = (p.h.len()+1) as u64;
    let t = (n+1) as u64;
    let a = Plain { pc: (p.pc+6) as usize,
        x: binding_args(n as u64, t, w, rule_take(i), rule_give(i), r),
        h: p.h.push(cells(rule_name(i))).push(cells(rule_expr(i))),
        paid: p.paid+6, used: p.used+rule_name(i).len()+rule_expr(i).len(), ..p };
    let pushes = Words::Put(t, Box::new(Words::Put(n as u64, Box::new(Words::Empty))));
    let m = Plain { pc: (p.pc+3) as usize, x: Words::Put(w, Box::new(pushes)),
        h: p.h.push(cells(rule_name(i))), paid: p.paid+3, used: p.used+rule_name(i).len(), ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(m)) by { reveal_with_fuel(Plain::run, 4); }
    assert(m.run(fs, bytes, 3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 4); }
    p.chain(fs, bytes, 3, m, 3);
    store_rule(fs, bytes, a, n as u64, t, w, rule_take(i), rule_give(i), r);
    let b = Plain { pc: (p.pc+7) as usize, x: Words::Put(0, Box::new(Words::Empty)),
        h: extended(p.h, n, i), paid: a.paid+27, used: a.used+4, ..p };
    let q = Plain { pc: (p.pc+8) as usize, x: Words::Empty, paid: b.paid+2, ..b };
    assert(b.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    a.chain(fs, bytes, 15, b, 1);
    p.chain(fs, bytes, 6, a, 16);
    q
}
}

verus! {
/// Two table buffers, then a pair of text buffers per rule. The source
/// returned by machine_source is allocated between drop and require_row.
pub(super) open spec fn name_handle(n: int, j: int) -> int {
    n + 2 + 2*j + if j < 13 { 0int } else { 1int }
}

pub(super) open spec fn entry_at(h: Seq<Seq<u64>>, n: int, j: int) -> bool {
    let w = name_handle(n, j);
    &&& n+2 <= w && w+1 < h.len()
    &&& h[n][j] == w && h[w] == cells(rule_name(j))
    &&& h[n+1][3*j] == rule_take(j) && h[n+1][3*j+1] == rule_give(j)
    &&& h[n+1][3*j+2] == w+1 && h[w+1] == cells(rule_expr(j))
}

pub(super) open spec fn entries(h: Seq<Seq<u64>>, n: int, i: int) -> bool {
    &&& 0 < n && n+1 < h.len() && 0 <= i <= 15
    &&& h[n].len() == i && h[n+1].len() == 3*i
    &&& forall |j: int| 0 <= j < i ==> #[trigger] entry_at(h, n, j)
}

proof fn add_entry(h: Seq<Seq<u64>>, n: int, i: int) -> (g: Seq<Seq<u64>>)
    requires entries(h, n, i), i < 15, h.len() == name_handle(n, i), h.len()+2 <= u64::MAX,
    ensures g == extended(h, n, i), entries(g, n, i+1), g.len() == h.len()+2,
        forall |k: int| 0 <= k < h.len() && k != n && k != n+1 ==> #[trigger] g[k] == h[k],
{
    let g = extended(h, n, i);
    assert forall |j: int| 0 <= j <= i implies #[trigger] entry_at(g, n, j) by {
        if j < i {
            assert(entry_at(h, n, j));
            assert(g[n][j] == h[n][j]);
            assert(g[n+1][3*j+2] == h[n+1][3*j+2]);
        } else {
            assert(g[n][j] == h.len());
            assert(g[n+1][3*j+2] == h.len()+1);
        }
    }
    g
}

/// Copying the source or appending the header cannot touch these records.
proof fn retain_entries(h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, n: int, i: int)
    requires entries(h, n, i), h.len() <= g.len(),
        forall |k: int| n <= k < h.len() && k != n+28 ==> #[trigger] g[k] == h[k],
    ensures entries(g, n, i),
{
    assert forall |j: int| 0 <= j < i implies #[trigger] entry_at(g, n, j) by {
        assert(entry_at(h, n, j));
        let w = name_handle(n, j);
        assert(w != n+28 && w+1 != n+28);
        assert(g[w] == h[w] && g[w+1] == h[w+1]);
    }
}

pub(super) open spec fn arithmetic_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& binding_code(fs) && 23 < fs.len()
    &&& forall |j: int| 0 <= j < 13 ==>
        #[trigger] rule_site(fs[23].code@, bytes, 8*j, 0, j)
}

/// Arithmetic is unrolled in the generated program. Induct on its remaining
/// binding sites, retaining every previous handle and the suspended caller.
proof fn arithmetic_rows(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: int, i: int) -> (q: Plain)
    requires arithmetic_code(fs, bytes), p.id == 23, p.pc == 8*i, p.depth == 4,
        p.l.len() == 2, p.l[0] == n, p.l[1] == n+1, p.x == Words::Empty,
        0 <= i <= 13, n+28 <= u64::MAX, p.h.len() == n+2+2*i, entries(p.h, n, i),
    ensures p.run(fs, bytes, (22*(13-i)) as nat) == Turn::Go(q),
        q == (Plain { pc: 104, h: q.h, paid: p.paid+35*(13-i),
            used: p.used+4*(13-i)+literals(13)-literals(i), ..p }),
        q.h.len() == n+28, entries(q.h, n, 13),
        forall |k: int| 0 <= k < n ==> #[trigger] q.h[k] == p.h[k],
    decreases 13-i,
{
    if i == 13 { return p; }
    assert(rule_site(fs[23].code@, bytes, 8*i, 0, i));
    let a = rule_step(fs, bytes, p, 0, n, i);
    add_entry(p.h, n, i);
    assert(literals(i+1) == literals(i)+rule_name(i).len()+rule_expr(i).len());
    let q = arithmetic_rows(fs, bytes, a, n, i+1);
    p.chain(fs, bytes, 22, a, (22*(12-i)) as nat);
    assert forall |k: int| 0 <= k < n implies #[trigger] q.h[k] == p.h[k] by {
        assert(a.h[k] == p.h[k]);
    }
    q
}
}


verus! {
/// The two sides of the arithmetic call in machine, including the text
/// returned by machine_source. The middle of arithmetic is checked separately.
pub(super) open spec fn opening_code(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>) -> bool {
    let c = fs[28].code@;
    let a = fs[23].code@;
    let s = fs[18].code@;
    &&& 28 < fs.len() && fs[28].args == 2 && fs[28].slots == 5 && c.len() == 45
    &&& c[0].kind == Kind::Op(12) && c[1].kind == Kind::Local(Local::Set(2))
    &&& c[2].kind == Kind::Op(12) && c[3].kind == Kind::Local(Local::Set(3))
    &&& c[4].kind == Kind::Local(Local::Get(2)) && c[5].kind == Kind::Local(Local::Get(3))
    &&& c[6].kind == Kind::Call(23) && c[7].kind == Kind::Op(22)
    &&& c[8].kind == Kind::Call(18) && c[9].kind == Kind::Local(Local::Set(4))
    &&& c[10].kind == Kind::Local(Local::Get(1)) && c[11].kind == Kind::If(32)
    &&& fs[23].args == 2 && fs[23].slots == 2 && a.len() == 106
    &&& a[104].kind == Kind::Local(Local::Push(0)) && a[105].kind == Kind::Finish
    &&& fs[18].args == 0 && fs[18].slots == 0 && s.len() == 2 && source.len() == 5066
    &&& column_text(s[0].kind, bytes, source) && s[1].kind == Kind::Finish
}

pub(super) open spec fn start_locals(p: Plain) -> Seq<u64> {
    p.l.update(2, p.h.len() as u64).update(3, (p.h.len() + 1) as u64)
}

/// Two new buffers occupy the next two handles, independent of earlier allocations.
pub(super) proof fn open_rules(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, source: Seq<u8>) -> (a: Plain)
    requires opening_code(fs, bytes, source), p.id == 28, p.pc == 0, p.depth == 3,
        p.l.len() == 5, p.l[0] == 41, p.l[1] == 1, p.x == Words::Empty, 42 < p.h.len() <= 589890,
    ensures p.run(fs, bytes, 7) == Turn::Go(a),
        a == (Plain { id: 23, pc: 0, x: Words::Empty, depth: 4,
            l: seq![p.h.len() as u64, (p.h.len() + 1) as u64],
            rest: Frames::Above { id: 28, pc: 6, x: Words::Empty, l: start_locals(p), rest: Box::new(p.rest) },
            h: p.h.push(seq![]).push(seq![]), paid: p.paid + 10, ..p }),
{
    let e = Words::Empty;
    let n = p.h.len() as u64;
    let t = (p.h.len() + 1) as u64;
    let b = Plain { pc: 2, l: p.l.update(2, n), h: p.h.push(seq![]), paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 3); }
    let c = Plain { pc: 4, l: start_locals(p), h: b.h.push(seq![]), paid: b.paid + 3, ..b };
    assert(b.run(fs, bytes, 2) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 3); }
    let d = Plain { pc: 6, x: Words::Put(t, Box::new(Words::Put(n, Box::new(e)))),
        paid: c.paid + 2, ..c };
    assert(c.run(fs, bytes, 2) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 3); }
    let a = Plain { id: 23, pc: 0, x: e, depth: 4, l: seq![n, t], paid: d.paid + 2,
        rest: Frames::Above { id: 28, pc: 6, x: e, l: c.l, rest: Box::new(p.rest) }, ..d };
    assert(d.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 3);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(a.l, d.turn(fs, bytes)->Go_0.l));
    }
    c.chain(fs, bytes, 2, d, 1);
    b.chain(fs, bytes, 2, c, 3);
    p.chain(fs, bytes, 2, b, 5);
    a
}
}

verus! {
/// Arithmetic has finished its writes and still holds the caller at PC 6.
/// Its result is discarded before the source text is loaded. No prior
/// contents or charges of the two tables are assumed here.
pub(super) proof fn fetch_source(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, b: Plain, source: Seq<u8>)
    -> (q: Plain)
    requires opening_code(fs, bytes, source), p.id == 28, p.pc == 0, p.depth == 3,
        p.l.len() == 5, p.l[0] == 41, p.l[1] == 1, p.x == Words::Empty, 42 < p.h.len() <= 589890,
        b.id == 23, b.pc == 104, b.depth == 4, b.x == Words::Empty,
        b.l == seq![p.h.len() as u64, (p.h.len() + 1) as u64],
        b.rest == (Frames::Above { id: 28, pc: 6, x: Words::Empty, l: start_locals(p), rest: Box::new(p.rest) }),
        b.h.len() == p.h.len() + 28,
    ensures b.run(fs, bytes, 9) == Turn::Go(q),
        q == (Plain { pc: 12, l: start_locals(p).update(4, (p.h.len() + 28) as u64),
            h: b.h.push(cells(source)), paid: b.paid + 7, used: b.used + 5066, ..p }),
{
    let e = Words::Empty;
    let l = start_locals(p);
    let src = b.h.len() as u64;
    let c = Plain { pc: 8, l, h: b.h, used: b.used, paid: b.paid + 3, ..p };
    assert(b.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
    let d = Plain { id: 18, pc: 0, depth: 4, l: seq![],
        rest: Frames::Above { id: 28, pc: 8, x: e, l, rest: Box::new(p.rest) }, ..c };
    assert(c.run(fs, bytes, 1) == Turn::Go(d)) by {
        reveal_with_fuel(top, 1);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(d.l, c.turn(fs, bytes)->Go_0.l));
    }
    let f = Plain { pc: 9, x: Words::Put(src, Box::new(e)), h: b.h.push(cells(source)),
        paid: c.paid + 1, used: b.used + 5066, ..c };
    assert(d.run(fs, bytes, 2) == Turn::Go(f)) by {
        assert(cells(source).len() == 5066);
        reveal_with_fuel(Plain::run, 3);
    }
    let q = Plain { pc: 12, x: e, l: l.update(4, src), paid: f.paid + 3, ..f };
    assert(f.run(fs, bytes, 3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
    d.chain(fs, bytes, 2, f, 3);
    c.chain(fs, bytes, 1, d, 5);
    b.chain(fs, bytes, 3, c, 6);
    q
}
}


verus! {
/// The same output_line and nl that ordered uses to write a line.
pub(super) open spec fn nt_helpers(fs: Seq<Function>) -> bool {
    let line = fs[13];
    let nl = fs[5];
    &&& 13 < fs.len() && line.args == 2 && line.slots == 2 && line.code@.len() == 8
    &&& forall |i: int| 0 <= i < 7 ==> (#[trigger] line.code@[i]).kind == INDEX_LINE@[i]
    &&& line.code@[7].kind == Kind::Finish
    &&& nl.args == 1 && nl.slots == 1 && nl.code@.len() == 5
    &&& forall |i: int| 0 <= i < 4 ==> (#[trigger] nl.code@[i]).kind == NL_CODE@[i]
    &&& nl.code@[4].kind == Kind::Finish
}

pub(super) proof fn nt_helpers_from_ordered(fs: Seq<Function>, bytes: Seq<u8>, main: usize, id: usize,
    ordered: usize, render: usize)
    requires ordered_publication_code(fs, bytes, main, id, ordered, render),
    ensures nt_helpers(fs),
{
    reveal(ordered_publication_code);
    reveal(ordered_render_code);
    reveal(ordered_index_code);
    reveal(ordered_transition_code);
}

/// machine after the second binding and its drop, up to the call of native.
pub(super) open spec fn native_tail_code(fs: Seq<Function>, bytes: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>)
    -> bool {
    let c = fs[28].code@;
    &&& 28 < fs.len() && fs[28].args == 2 && fs[28].slots == 5 && c.len() == 45
    &&& wrapper.len() == 128 && header.len() == 67
    &&& c[28].kind == Kind::Local(Local::Get(4)) && column_text(c[29].kind, bytes, wrapper)
    &&& c[30].kind == Kind::Op(17) && c[31].kind == Kind::End(None)
    &&& c[32].kind == Kind::Local(Local::Get(0)) && column_text(c[33].kind, bytes, header)
    &&& c[34].kind == Kind::Call(13) && c[35].kind == Kind::Op(22)
    &&& c[36].kind == Kind::Local(Local::Get(4)) && c[37].kind == Kind::Local(Local::Get(0))
    &&& c[38].kind == Kind::Local(Local::Push(0)) && c[39].kind == Kind::Local(Local::Get(2))
    &&& c[40].kind == Kind::Local(Local::Get(3)) && c[41].kind == Kind::Call(27)
    &&& fs[27].args == 5 && fs[27].slots == 30
}

pub(super) open spec fn nt_locals(fs: Seq<Function>, l: Seq<u64>) -> Seq<u64> {
    Seq::new(fs[27].slots as nat, |i: int| if i == 0 { l[4] } else if i == 1 { 41u64 }
        else if i == 3 { l[2] } else if i == 4 { l[3] } else { 0u64 })
}

pub(super) open spec fn native_tail_end(fs: Seq<Function>, p: Plain, wrapper: Seq<u8>, header: Seq<u8>)
    -> Plain {
    let src = p.l[4] as int;
    let h = p.h.update(src, p.h[src] + cells(wrapper))
        .update(41, (p.h[41] + cells(header)).push(10)).push(cells(wrapper)).push(cells(header));
    Plain { id: 27, pc: 0, x: Words::Empty, l: nt_locals(fs, p.l), h, depth: 4,
        rest: Frames::Above { id: 28, pc: 41, x: Words::Empty, l: p.l, rest: Box::new(p.rest) },
        used: p.used + 391, paid: p.paid + 37 }
}

/// Consume output_line's return value, load the five operands, then call native.
proof fn nt_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, wrapper: Seq<u8>, header: Seq<u8>) -> (q: Plain)
    requires native_tail_code(fs, bytes, wrapper, header), p.id == 28, p.pc == 35,
        p.depth == 3, p.x == Words::Put(0, Box::new(Words::Empty)), p.l.len() == 5, p.l[0] == 41,
    ensures p.run(fs, bytes, 7) == Turn::Go(q),
        q == (Plain { id: 27, pc: 0, x: Words::Empty, l: nt_locals(fs, p.l), depth: 4,
            rest: Frames::Above { id: 28, pc: 41, x: Words::Empty, l: p.l, rest: Box::new(p.rest) },
            paid: p.paid + 12, ..p }),
{
    let e = Words::Empty;
    let x = Words::Put(41, Box::new(Words::Put(p.l[4], Box::new(e))));
    let a = Plain { pc: 38, x, paid: p.paid + 4, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 4); }
    let b = Plain { pc: 41, paid: a.paid + 3,
        x: Words::Put(p.l[3], Box::new(Words::Put(p.l[2], Box::new(Words::Put(0, Box::new(x)))))), ..a };
    assert(a.run(fs, bytes, 3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 4); }
    let q = Plain { id: 27, pc: 0, x: e, l: nt_locals(fs, p.l), depth: 4,
        rest: Frames::Above { id: 28, pc: 41, x: e, l: p.l, rest: Box::new(p.rest) },
        paid: b.paid + 5, ..p };
    assert(b.run(fs, bytes, 1) == Turn::Go(q)) by {
        reveal_with_fuel(top, 6);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(q.l, b.turn(fs, bytes)->Go_0.l));
    }
    a.chain(fs, bytes, 3, b, 1);
    p.chain(fs, bytes, 3, a, 4);
    q
}
}

verus! {
/// The LF is a single cell; both Finish instructions leave the clock unchanged.
proof fn nt_lf(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires nt_helpers(fs), p.id == 13, p.pc == 4, p.depth == 4, 41 < p.h.len(),
        p.x == Words::Put(41, Box::new(Words::Empty)),
    ensures p.run(fs, bytes, 6) == Turn::Go(q),
        q == (Plain { pc: 5, x: Words::Put(0, Box::new(Words::Empty)),
            h: p.h.update(41, p.h[41].push(10)), used: p.used + 1, paid: p.paid + 7, ..p }),
{
    let e = Words::Empty;
    let a = Plain { id: 5, pc: 0, x: e, l: seq![41u64], depth: 5, paid: p.paid + 1,
        rest: Frames::Above { id: 13, pc: 4, x: e, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 2);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(a.l, p.turn(fs, bytes)->Go_0.l));
    }
    let q = Plain { pc: 5, x: Words::Put(0, Box::new(e)), h: p.h.update(41, p.h[41].push(10)),
        used: p.used + 1, paid: p.paid + 7, ..p };
    assert(a.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    p.chain(fs, bytes, 1, a, 5);
    q
}

proof fn nt_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, text: u64) -> (q: Plain)
    requires nt_helpers(fs), p.id == 28, p.pc == 34, p.depth == 3,
        fs[28].code@[34].kind == Kind::Call(13), 41 < text < p.h.len(),
        p.x == Words::Put(text, Box::new(Words::Put(41, Box::new(Words::Empty)))),
    ensures p.run(fs, bytes, 14) == Turn::Go(q),
        q == (Plain { pc: 35, x: Words::Put(0, Box::new(Words::Empty)),
            h: p.h.update(41, (p.h[41] + p.h[text as int]).push(10)),
            used: p.used + p.h[text as int].len() + 1, paid: p.paid + 18, ..p }),
{
    let e = Words::Empty;
    let a = Plain { id: 13, pc: 0, x: e, l: seq![41u64, text], depth: 4, paid: p.paid + 2,
        rest: Frames::Above { id: 28, pc: 34, x: e, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 3);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(a.l, p.turn(fs, bytes)->Go_0.l));
    }
    let b = Plain { pc: 4, x: Words::Put(41, Box::new(e)), h: p.h.update(41, p.h[41] + p.h[text as int]),
        used: p.used + p.h[text as int].len(), paid: a.paid + 6, ..a };
    assert(a.run(fs, bytes, 4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 5); }
    let c = nt_lf(fs, bytes, b);
    let q = Plain { pc: 35, x: Words::Put(0, Box::new(e)), h: c.h,
        used: c.used, paid: c.paid + 3, ..p };
    assert(c.run(fs, bytes, 3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
    assert(ext_equal(q.h, p.h.update(41, (p.h[41] + p.h[text as int]).push(10))));
    b.chain(fs, bytes, 6, c, 3);
    a.chain(fs, bytes, 4, b, 9);
    p.chain(fs, bytes, 1, a, 13);
    q
}
}

verus! {
/// Append the row wrapper to the existing source buffer and pass the
/// new header handle, above the destination, to output_line.
proof fn nt_prepare(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, wrapper: Seq<u8>, header: Seq<u8>) -> (q: Plain)
    requires native_tail_code(fs, bytes, wrapper, header), p.id == 28, p.pc == 28,
        p.x == Words::Empty, p.l.len() == 5, p.l[0] == 41, 41 < p.l[4] < p.h.len(),
        p.h.len() + 2 <= u64::MAX,
    ensures p.run(fs, bytes, 6) == Turn::Go(q),
        q == (Plain { pc: 34, x: Words::Put((p.h.len() + 1) as u64,
            Box::new(Words::Put(41, Box::new(Words::Empty)))),
            h: p.h.update(p.l[4] as int, p.h[p.l[4] as int] + cells(wrapper)).push(cells(wrapper)).push(cells(header)),
            used: p.used + 323, paid: p.paid + 7, ..p }),
{
    let src = p.l[4] as int;
    let e = Words::Empty;
    let a = Plain { pc: 30, x: Words::Put(p.h.len() as u64, Box::new(Words::Put(p.l[4], Box::new(e)))),
        h: p.h.push(cells(wrapper)), used: p.used + 128, paid: p.paid + 2, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let b = Plain { pc: 32, h: a.h.update(src, p.h[src] + cells(wrapper)),
        used: a.used + 128, paid: a.paid + 3, ..p };
    assert(a.run(fs, bytes, 2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 3); }
    let q = Plain { pc: 34, x: Words::Put(b.h.len() as u64, Box::new(Words::Put(41, Box::new(e)))),
        h: b.h.push(cells(header)), used: b.used + 67, paid: b.paid + 2, ..b };
    assert(b.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    assert(ext_equal(b.h, p.h.update(src, p.h[src] + cells(wrapper)).push(cells(wrapper))));
    a.chain(fs, bytes, 2, b, 2);
    p.chain(fs, bytes, 2, a, 4);
    q
}

/// No return from native is assumed. Its first instruction has not run.
/// The call itself pays for the five arguments; Finish has no extra cost.
pub(super) proof fn native_tail(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, wrapper: Seq<u8>, header: Seq<u8>)
    requires native_tail_code(fs, bytes, wrapper, header), nt_helpers(fs), p.id == 28, p.pc == 28,
        p.depth == 3, p.x == Words::Empty, p.l.len() == 5, p.l[0] == 41,
        41 < p.l[4] < p.h.len(), p.h.len() + 2 <= u64::MAX,
    ensures p.run(fs, bytes, 27) == Turn::Go(native_tail_end(fs, p, wrapper, header)),
{
    let a = nt_prepare(fs, bytes, p, wrapper, header);
    let b = nt_line(fs, bytes, a, (p.h.len() + 1) as u64);
    let q = nt_enter(fs, bytes, b, wrapper, header);
    let end = native_tail_end(fs, p, wrapper, header);
    assert(ext_equal(q.h, end.h));
    assert(q == end);
    a.chain(fs, bytes, 14, b, 7);
    p.chain(fs, bytes, 6, a, 21);
}
}

verus! {
/// Instruction facts for the selected production generator, including the
/// three caller-supplied template slices. No execution outcome is assumed.
pub(super) open spec fn machine_code(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>) -> bool {
    &&& opening_code(fs, bytes, source)
    &&& arithmetic_code(fs, bytes)
    &&& rule_site(fs[28].code@, bytes, 12, 2, 13)
    &&& rule_site(fs[28].code@, bytes, 20, 2, 14)
    &&& native_tail_code(fs, bytes, wrapper, header)
}

proof fn first_thirteen(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, source: Seq<u8>) -> (q: Plain)
    requires opening_code(fs, bytes, source), arithmetic_code(fs, bytes),
        p.id == 28, p.pc == 0, p.depth == 3, p.x == Words::Empty, p.l.len() == 5,
        p.l[0] == 41, p.l[1] == 1, 42 < p.h.len() <= 589_890,
    ensures p.run(fs, bytes, 302) == Turn::Go(q),
        q == (Plain { pc: 12, l: start_locals(p).update(4, (p.h.len()+28) as u64), h: q.h,
            paid: p.paid+472, used: p.used+5341, ..p }),
        q.h.len() == p.h.len()+29, entries(q.h, p.h.len() as int, 13),
        q.h[p.h.len() as int+28] == cells(source),
        forall |k: int| 0 <= k < p.h.len() ==> #[trigger] q.h[k] == p.h[k],
{
    let n = p.h.len() as int;
    let a = open_rules(fs, bytes, p, source);
    assert(entries(a.h, n, 0));
    let b = arithmetic_rows(fs, bytes, a, n, 0);
    table_bytes();
    assert(literals(0) == 0);
    let q = fetch_source(fs, bytes, p, b, source);
    retain_entries(b.h, q.h, n, 13);
    assert forall |k: int| 0 <= k < n implies #[trigger] q.h[k] == p.h[k] by {
        assert(b.h[k] == a.h[k]);
    }
    a.chain(fs, bytes, 286, b, 9);
    p.chain(fs, bytes, 7, a, 295);
    q
}

proof fn last_two(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: int) -> (q: Plain)
    requires binding_code(fs), 28 < fs.len(), rule_site(fs[28].code@, bytes, 12, 2, 13),
        rule_site(fs[28].code@, bytes, 20, 2, 14),
        p.id == 28, p.pc == 12, p.depth == 3, p.x == Words::Empty, p.l.len() == 5,
        p.l[2] == n, p.l[3] == n+1, n <= 589_890, p.h.len() == n+29, entries(p.h, n, 13),
    ensures p.run(fs, bytes, 44) == Turn::Go(q),
        q == (Plain { pc: 28, h: q.h, paid: p.paid+70, used: p.used+93, ..p }),
        q.h.len() == n+33, entries(q.h, n, 15),
        forall |k: int| 0 <= k < p.h.len() && k != n && k != n+1 ==> #[trigger] q.h[k] == p.h[k],
{
    let a = rule_step(fs, bytes, p, 2, n, 13);
    add_entry(p.h, n, 13);
    let q = rule_step(fs, bytes, a, 2, n, 14);
    add_entry(a.h, n, 14);
    p.chain(fs, bytes, 22, a, 22);
    assert forall |k: int| 0 <= k < p.h.len() && k != n && k != n+1 implies
        #[trigger] q.h[k] == p.h[k] by { assert(a.h[k] == p.h[k]); }
    q
}

/// The runtime header is the only output to a pre-existing buffer.
/// All handles depend on the number of allocations made while parsing.
pub(super) open spec fn native_ready(fs: Seq<Function>, p: Plain, q: Plain, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>) -> bool {
    let n = p.h.len() as int;
    let l = start_locals(p).update(4, (n+28) as u64);
    &&& q.id == 27 && q.pc == 0 && q.depth == 4 && q.x == Words::Empty
    &&& q.l == nt_locals(fs, l) && q.l.len() == 30
    &&& q.l[0] == n+28 && q.l[1] == 41 && q.l[2] == 0 && q.l[3] == n && q.l[4] == n+1
    &&& q.rest == (Frames::Above { id: 28, pc: 41, x: Words::Empty, l, rest: Box::new(p.rest) })
    &&& q.paid == p.paid+579 && q.used == p.used+5825 && q.h.len() == n+35
    &&& entries(q.h, n, 15) && q.h[n+28] == cells(source) + cells(wrapper)
    &&& q.h[n+33] == cells(wrapper) && q.h[n+34] == cells(header)
    &&& q.h[41] == cells(header).push(10)
    &&& forall |k: int| 0 <= k < n && k != 41 ==> #[trigger] q.h[k] == p.h[k]
}

pub(super) proof fn start_native(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>) -> (q: Plain)
    requires machine_code(fs, bytes, source, wrapper, header), nt_helpers(fs),
        p.id == 28, p.pc == 0, p.depth == 3, p.x == Words::Empty, p.l.len() == 5,
        p.l[0] == 41, p.l[1] == 1, 42 < p.h.len() <= 589_890, p.h[41].len() == 0,
    ensures p.run(fs, bytes, 373) == Turn::Go(q), native_ready(fs, p, q, source, wrapper, header),
{
    let n = p.h.len() as int;
    let a = first_thirteen(fs, bytes, p, source);
    let b = last_two(fs, bytes, a, n);
    native_tail(fs, bytes, b, wrapper, header);
    let q = native_tail_end(fs, b, wrapper, header);
    a.chain(fs, bytes, 44, b, 27);
    p.chain(fs, bytes, 302, a, 71);
    assert(b.h[n+28] == a.h[n+28]);
    assert(b.h[41] == a.h[41]);
    assert(ext_equal(b.h[41]+cells(header), cells(header)));
    retain_entries(b.h, q.h, n, 15);
    assert forall |k: int| 0 <= k < n && k != 41 implies #[trigger] q.h[k] == p.h[k] by {
        assert(b.h[k] == a.h[k] && a.h[k] == p.h[k]);
    }
    q
}
}

verus! {
/// No handle in the input dictionary can alias the empty output.
proof fn dictionary_survives(a: Seq<Seq<u64>>, b: Seq<Seq<u64>>)
    requires 41 < a.len() <= b.len(), a[41].len() == 0, named_at(a, 7, names()),
        forall |j: int| 0 <= j < a.len() && j != 41 ==> #[trigger] b[j] == a[j],
    ensures named_at(b, 7, names()),
{
    assert(b[7] == a[7]);
    assert forall |i: int| 0 <= i < names().len() implies held(b, #[trigger] b[7][i])
        && b[b[7][i] as int] == cells(names()[i]) by {
        let k = a[7][i];
        assert(held(a, k));
        name_placed(i);
        assert(a[k as int].len() >= 2);
        assert(b[k as int] == a[k as int]);
    }
}

/// The same legal input runs through the initial selectors, parse, and
/// machine. The replay consumes exactly 373 more steps after machine entry.
/// The body of native and any subsequent publication are outside this prefix.
pub(super) proof fn ordinary_native(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, Plain, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        v[8].b.vm.fuel + 19 == 500_000_000,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        surely(fs, bytes, 500_000_000, v[8], r.0, Turn::Go(r.1)),
        surely(fs, bytes, 500_000_000, v[8], r.0+373, Turn::Go(r.2)),
        exists |p: Plain| poised(fs, 500_000_000, v[8], p)
            && #[trigger] p.run(fs, bytes, r.0) == Turn::Go(r.1)
            && p.run(fs, bytes, r.0+373) == Turn::Go(r.2),
        r.3.id == render, r.3.pc == 13, r.3.depth == 2, suspended_main(r.3, main),
        r.3.l.len() == 12, r.3.l[0] == 1, r.3.l[1] == 6, r.3.l[2] == 7, r.3.l[3] == 41, r.3.l[4] == 42,
        r.1 == runtime_target(fs, r.3, 28), r.1.id == 28, r.1.pc == 0, r.1.h[41].len() == 0,
        r.1.run(fs, bytes, 373) == Turn::Go(r.2), native_ready(fs, r.1, r.2, source, wrapper, header),
        forall |i: nat| i < 373 ==> match (#[trigger] r.1.run(fs, bytes, i)) {
            Turn::Go(z) => z.id != 27, _ => false,
        },
        r.2.paid <= 270_673_291, r.2.used <= 4_151_914+table.len(), 77 < r.2.h.len() <= 589_925,
        within(500_000_000, r.2), r.2.h[1] == cells(s), r.2.h[2] == cells(table),
        r.2.h[4].len() == 0, r.2.h[5].len() == 0, named_at(r.2.h, 7, names()),
        bound_rows(s, r.2.h[42], nodes, obs, views),
{
    let (k, m, a) = ordinary_machine_entry(fs, bytes, s, table, root, heap, h, v, out, w,
        main, id, ordered, render, parent, pc, 28, nodes, obs, views);
    let p = choose |p: Plain| poised(fs, 500_000_000, v[8], p)
        && #[trigger] p.run(fs, bytes, k) == Turn::Go(m);
    nt_helpers_from_ordered(fs, bytes, main, id, ordered, render);
    let q = start_native(fs, bytes, m, source, wrapper, header);
    first_native(fs, bytes, m, source, wrapper, header);
    dictionary_survives(m.h, q.h);
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000, q));
    p.chain(fs, bytes, k, m, 373);
    carry(fs, bytes, 500_000_000, v[8], p, Turn::Go(q), k+373);
    (k, m, q, a)
}
}

verus! {
/// Carry arbitrary older callers below a prefix that succeeds with no
/// caller at its base. Only calls and returns can change the active frame.
spec fn nf_append(r: Frames, base: Frames) -> Frames
    decreases r,
{
    match r {
        Frames::Bottom => base,
        Frames::Above { id, pc, x, l, rest } =>
            Frames::Above { id, pc, x, l, rest: Box::new(nf_append(*rest, base)) },
    }
}

spec fn nf_clear(r: Frames) -> bool
    decreases r,
{
    match r {
        Frames::Bottom => true,
        Frames::Above { id, rest, .. } => id <= 28 && id != 27 && nf_clear(*rest),
    }
}

spec fn nf_extend(p: Plain, base: Frames) -> Plain {
    Plain { rest: nf_append(p.rest, base), ..p }
}

spec fn nf_mark(fs: Seq<Function>) -> Seq<Function> {
    fs.update(27, Function { code: fs[18].code, ..fs[27] })
}

/// Before entering 27, its instructions do not affect a single step.
/// Even a call into 27 uses only the unchanged signature.
proof fn nf_step(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain, base: Frames)
    requires fs.len() > 28, p.id <= 28, p.id != 27, nf_clear(p.rest),
        p.turn(nf_mark(fs), bytes) == Turn::Go(q),
    ensures nf_extend(p, base).turn(fs, bytes) == Turn::Go(nf_extend(q, base)),
        nf_clear(q.rest), q.id <= 28, q.id == 27 ==> q.pc == 0, p.used <= q.used,
{
    let g = nf_mark(fs);
    assert(g[p.id as int] == fs[p.id as int]);
    match fs[p.id as int].code@[p.pc as int].kind {
        Kind::Call(c) => {
            if c < p.id {
                assert(g[c as int].args == fs[c as int].args);
                assert(g[c as int].slots == fs[c as int].slots);
            }
        },
        Kind::Return | Kind::Finish => { match p.rest { Frames::Above { .. } => {}, _ => {} } },
        _ => {},
    }
}
}

verus! {
proof fn nf_growth(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain, k: nat)
    requires p.run(fs, bytes, k) == Turn::Go(q),
    ensures p.used <= q.used,
    decreases k,
{
    if k > 0 {
        if let Turn::Go(y) = p.turn(fs, bytes) { nf_growth(fs, bytes, y, q, (k - 1) as nat); }
    }
}

/// Entry into the replacement would consume another 5066 cells on the
/// very next step. In a cheaper interval it can occur only at the end.
proof fn nf_short(fs: Seq<Function>, bytes: Seq<u8>, src: Seq<u8>, p: Plain, q: Plain,
    base: Frames, k: nat, i: nat)
    requires opening_code(fs, bytes, src), p.id <= 28, p.id == 27 ==> p.pc == 0,
        nf_clear(p.rest), p.run(nf_mark(fs), bytes, k) == Turn::Go(q),
        q.used < p.used + 5066, i <= k,
    ensures nf_extend(p, base).run(fs, bytes, k) == Turn::Go(nf_extend(q, base)),
        nf_clear(q.rest), q.id <= 28, q.id == 27 ==> q.pc == 0,
        i < k ==> match nf_extend(p, base).run(fs, bytes, i) {
            Turn::Go(z) => z.id != 27, _ => false,
        },
    decreases k,
{
    let g = nf_mark(fs);
    if k > 0 {
        if let Turn::Go(y) = p.turn(g, bytes) {
            if p.id == 27 {
                assert(g[27].code == fs[18].code);
                assert(y.used == p.used + 5066);
                nf_growth(g, bytes, y, q, (k - 1) as nat);
                assert(false);
            }
            nf_step(fs, bytes, p, y, base);
            nf_short(fs, bytes, src, y, q, base, (k - 1) as nat, if i > 0 { (i - 1) as nat } else { 0 });
        }
    }
}
}

verus! {
/// The 5066-cell source is loaded exactly at step 298. This splits
/// execution into two intervals too small to execute the marked body.
proof fn nf_source(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, src: Seq<u8>) -> (r: (Plain, Plain))
    requires opening_code(fs, bytes, src), arithmetic_code(fs, bytes),
        p.id == 28, p.pc == 0, p.depth == 3, p.x == Words::Empty, p.l.len() == 5,
        p.l[0] == 41, p.l[1] == 1, 42 < p.h.len() <= 589_890,
    ensures p.run(fs, bytes, 297) == Turn::Go(r.0), r.0.id == 18, r.0.used == p.used + 275,
        r.0.turn(fs, bytes) == Turn::Go(r.1), r.1.used == p.used + 5341,
{
    let n = p.h.len() as int;
    let a = open_rules(fs, bytes, p, src);
    assert(entries(a.h, n, 0));
    let b = arithmetic_rows(fs, bytes, a, n, 0);
    table_bytes();
    assert(literals(0) == 0);
    let z = b.run(fs, bytes, 4);
    assert(z is Go && z->Go_0.id == 18 && z->Go_0.pc == 0 && z->Go_0.used == p.used + 275) by {
        reveal_with_fuel(Plain::run, 5);
        reveal_with_fuel(top, 1);
    }
    a.chain(fs, bytes, 286, b, 4);
    p.chain(fs, bytes, 7, a, 290);
    let x = z->Go_0;
    (x, x.turn(fs, bytes)->Go_0)
}

/// The instruction constraints used by start_native never inspect the body
/// of function 27. Give it the existing machine_source body for this proof.
pub(super) proof fn first_native(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>)
    requires machine_code(fs, bytes, source, wrapper, header), nt_helpers(fs),
        p.id == 28, p.pc == 0, p.depth == 3, p.x == Words::Empty, p.l.len() == 5,
        p.l[0] == 41, p.l[1] == 1, 42 < p.h.len() <= 589_890, p.h[41].len() == 0,
    ensures forall |i: nat| i < 373 ==> match (#[trigger] p.run(fs, bytes, i)) {
        Turn::Go(z) => z.id != 27, _ => false,
    },
{
    let g = nf_mark(fs);
    assert(machine_code(g, bytes, source, wrapper, header));
    assert(nt_helpers(g));
    let base = p.rest;
    let u = Plain { rest: Frames::Bottom, ..p };
    assert(nf_extend(u, base) == p);
    let q = start_native(g, bytes, u, source, wrapper, header);
    let (a, b) = nf_source(g, bytes, u, source);
    u.chain(g, bytes, 297, a, 76);
    assert(b.run(g, bytes, 75) == Turn::Go(q));
    nf_short(fs, bytes, source, u, a, base, 297, 297);
    nf_step(fs, bytes, a, b, base);
    assert forall |i: nat| i < 373 implies match (#[trigger] p.run(fs, bytes, i)) {
        Turn::Go(z) => z.id != 27, _ => false,
    } by {
        if i < 297 {
            nf_short(fs, bytes, source, u, a, base, 297, i);
        } else if i > 297 {
            p.chain(fs, bytes, 297, nf_extend(a, base), (i - 297) as nat);
            nf_short(fs, bytes, source, b, q, base, 75, (i - 298) as nat);
        }
    }
}
}
