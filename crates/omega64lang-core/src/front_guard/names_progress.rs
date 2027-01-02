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
    assert(v as int == n + 1 + i);
    assert(q.h.len() == n + 1 + (i + 1) && t.len() == i + 1);
    assert forall |j: int| 0 <= j < i + 1 implies (#[trigger] t[j]) == n + 1 + j
        && q.h[n + 1 + j] == cells(names()[j]) by {
        let handle = n + 1 + j;
        assert(q.h[handle] == a.h[handle]);
        if j < i {
            assert(t[j] == p.h[n as int][j]);
            assert(p.h[n as int][j] == handle);
            assert(a.h[handle] == p.h[handle]);
        } else {
            assert(j == i);
            assert(t[j] == v && a.h[handle] == cells(word));
        }
    }
    assert forall |j: int| 0 <= j < n implies #[trigger] q.h[j] == old[j] by { assert(p.h[j] == old[j]); }
    assert(listed(old, q.h, i + 1));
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

/// The names stand right behind their table, in the order of the table.
pub(super) open spec fn in_row(h: Seq<Seq<u64>>, n: int) -> bool {
    forall |j: int| 0 <= j < 33 ==> (#[trigger] h[n][j]) == n + 1 + j
}

/// What a call of op_names leaves: the table on the stack, 34 new buffers,
/// and every older buffer as it was.
pub(super) open spec fn names_built(p: Plain, q: Plain) -> bool {
    &&& q == gave(Plain { h: q.h, used: q.used, ..p }, p.h.len() as u64, p.x, p.paid + 169)
    &&& q.h.len() == p.h.len() + 34 && q.used <= p.used + 330
    &&& named_at(q.h, p.h.len() as u64, names()) && in_row(q.h, p.h.len() as int)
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
        in_row(q.h, p.h.len() as int),
        q.x == Words::Put((p.h.len() + 34) as u64, Box::new(Words::Put(p.h.len() as u64,
            Box::new(Words::Put(1, Box::new(Words::Empty)))))),
        q.paid == p.paid + 172, q.h.len() == p.h.len() + 35, q.used <= p.used + 330,
        q.id == main && q.pc == 15 && q.depth == p.depth && q.rest == p.rest,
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
proof fn preserved_names(a: Seq<Seq<u64>>, b: Seq<Seq<u64>>, id: u64, table: Seq<Seq<u8>>)
    requires a.len() <= b.len(), named_at(a, id, table),
        forall |j: int| 0 <= j < a.len() ==> #[trigger] b[j] == a[j],
    ensures named_at(b, id, table),
{
    assert(b[id as int] == a[id as int]);
    assert forall |i: int| 0 <= i < table.len() implies held(b, #[trigger] b[id as int][i])
        && b[b[id as int][i] as int] == cells(table[i]) by {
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
    preserved_names(q.h, z.h, c.names,names());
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

#[verifier::spinoff_prover]
proof fn check_length_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (c: Plain)
    requires render_genesis_code(fs, bytes, p.id), super::neg_code(fs, 0),
        fs[p.id as int].code@[3].kind == Kind::Local(Local::Set(4)),
        p.pc == 3, p.l.len() == 12, 0 < p.id, p.depth < 128,
        p.x == Words::Put(42, Box::new(Words::Empty)),
        42 < p.h.len() < u64::MAX, p.h[2].len() <= u64::MAX,
    ensures p.run(fs, bytes, 10) == Turn::Go(c),
        c == (Plain { pc: 9, l: p.l.update(4, 42), paid: p.paid + 17,
            x: Words::Put(bit(p.h[2].len() != GENESIS_BYTES), Box::new(Words::Empty)), ..p }),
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
    b.chain(fs, bytes, 5, c, 0);
    a.chain(fs, bytes, 3, b, 5);
    p.chain(fs, bytes, 2, a, 8);
    c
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
    let c = check_length_test(fs, bytes, p);
    let tail: nat = if p.h[2].len() == GENESIS_BYTES { 1 } else { 3 };
    assert(c.run(fs, bytes, tail) == length_result(p)) by { reveal_with_fuel(Plain::run, 4); }
    p.chain(fs, bytes, 10, c, tail);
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
    else if i == 12 { seq![b'd',b'r',b'o',b'p'] }
    else if i == 13 { seq![b'r',b'e',b'q',b'u',b'i',b'r',b'e',b'_',b'r',b'o',b'w'] }
    else { seq![b's',b'h',b'o',b'w',b'_',b'r',b'o',b'w'] }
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

/// The table size uses only the two lengths, independently of dispatch.
#[verifier::spinoff_prover]
proof fn literal_width(i: int)
    requires 0 <= i < 12,
    ensures rule_name(i).len() + rule_expr(i).len() ==
        seq![21int,22,22,6,6,33,33,7,5,6,26,25][i],
{
    rule_width(i);
}

#[verifier::spinoff_prover]
proof fn table_bytes()
    ensures literals(13) == 223, literals(15) == 308,
{
    literal_width(0); literal_width(1); literal_width(2); literal_width(3);
    assert(literals(0) == 0);
    assert(literals(1) == 21);
    assert(literals(2) == 43);
    assert(literals(3) == 65);
    assert(literals(4) == 71);
    literal_width(4); literal_width(5); literal_width(6); literal_width(7);
    assert(literals(5) == 77);
    assert(literals(6) == 110);
    assert(literals(7) == 143);
    assert(literals(8) == 150);
    literal_width(8); literal_width(9); literal_width(10); literal_width(11);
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
    requires nt_helpers(fs), p.id == 13, p.pc == 4, p.depth <= 126, 41 < p.h.len(),
        p.x == Words::Put(41, Box::new(Words::Empty)),
    ensures p.run(fs, bytes, 6) == Turn::Go(q),
        q == (Plain { pc: 5, x: Words::Put(0, Box::new(Words::Empty)),
            h: p.h.update(41, p.h[41].push(10)), used: p.used + 1, paid: p.paid + 7, ..p }),
{
    let e = Words::Empty;
    let a = Plain { id: 5, pc: 0, x: e, l: seq![41u64], depth: p.depth + 1, paid: p.paid + 1,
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
    requires nt_helpers(fs), 13 < p.id < fs.len(), p.pc < fs[p.id as int].code@.len(), p.depth <= 125,
        fs[p.id as int].code@[p.pc as int].kind == Kind::Call(13), 41 < text < p.h.len(),
        p.x == Words::Put(text, Box::new(Words::Put(41, Box::new(Words::Empty)))),
    ensures p.run(fs, bytes, 14) == Turn::Go(q),
        q == (Plain { pc: (p.pc + 1) as usize, x: Words::Put(0, Box::new(Words::Empty)),
            h: p.h.update(41, (p.h[41] + p.h[text as int]).push(10)),
            used: p.used + p.h[text as int].len() + 1, paid: p.paid + 18, ..p }),
{
    let e = Words::Empty;
    let a = Plain { id: 13, pc: 0, x: e, l: seq![41u64, text], depth: p.depth + 1, paid: p.paid + 2,
        rest: Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 3);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(a.l, p.turn(fs, bytes)->Go_0.l));
    }
    let b = Plain { pc: 4, x: Words::Put(41, Box::new(e)), h: p.h.update(41, p.h[41] + p.h[text as int]),
        used: p.used + p.h[text as int].len(), paid: a.paid + 6, ..a };
    assert(a.run(fs, bytes, 4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 5); }
    let c = nt_lf(fs, bytes, b);
    let q = Plain { pc: (p.pc + 1) as usize, x: Words::Put(0, Box::new(e)), h: c.h,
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
/// Dictionary words have 2 to 9 bytes. A shorter or longer output is separate.
proof fn dictionary_survives(a: Seq<Seq<u64>>, b: Seq<Seq<u64>>)
    requires 41 < a.len() <= b.len(), (a[41].len() < 2 || a[41].len() > 9), named_at(a, 7, names()),
        forall |j: int| 0 <= j < a.len() && j != 41 ==> #[trigger] b[j] == a[j],
    ensures named_at(b, 7, names()),
{
    assert(b[7] == a[7]);
    assert forall |i: int| 0 <= i < names().len() implies held(b, #[trigger] b[7][i])
        && b[b[7][i] as int] == cells(names()[i]) by {
        let k = a[7][i];
        assert(held(a, k));
        name_placed(i);
        mnemonic_at(i);
        assert(a[k as int].len() <= 9);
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
        r.1 == runtime_target(fs, r.3, 28), r.1.id == 28, r.1.pc == 0,
        r.1.run(fs, bytes, 373) == Turn::Go(r.2), native_ready(fs, r.1, r.2, source, wrapper, header),
        42 < r.1.h.len(), r.1.h[41].len() == 0, named_at(r.1.h,7,names()),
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
verus! {
/// The fixed row runtime uses plain words and line comments. Quoted tokens
/// in other compiler inputs take a different path through lex.
pub(super) open spec fn row_alphabet(s: Seq<u8>) -> bool {
    &&& s.len() <= 5194
    &&& forall |j: int| 0 <= j < s.len() ==> {
        let b = #[trigger] s[j];
        whitespace(b as u64) || (33 <= b <= 126 && b != 64 && b != 96)
    }
}

pub(super) open spec fn lex_end(s: Seq<u8>, i: int) -> int {
    stop(s, i, line_limit(s, i), Scan::Word)
}

proof fn lex_extent(s: Seq<u8>, i: int)
    requires row_alphabet(s), 0 <= i < s.len(), !whitespace(s[i] as u64),
    ensures i < lex_end(s, i) <= s.len(),
        lex_end(s, i) < s.len() ==> whitespace(s[lex_end(s, i)] as u64),
        forall |j:int| i <= j < lex_end(s, i) ==> 33 <= (#[trigger] s[j]) <= 126,
{
    let lf = line_limit(s, i);
    extent(s, i, s.len() as int, Scan::Line);
    extent(s, i, lf, Scan::Word);
    assert(i < lf);
    assert forall |j:int| i <= j < lex_end(s, i) implies 33 <= (#[trigger] s[j]) <= 126 by {
        assert(crate::business_input::continues(s[j], Scan::Line));
        assert(crate::business_input::continues(s[j], Scan::Word));
    }
}

/// Each word has its original half-open byte interval. A comment begins
/// only at the start of a token. Its LF is consumed by the next iteration.
pub(super) open spec fn native_spans(s: Seq<u8>, i: int) -> Seq<(int, int)>
    decreases s.len()-i,
{
    if i >= s.len() || i < 0 { seq![] }
    else if whitespace(s[i] as u64) { native_spans(s, i+1) }
    else if s[i] == 35 {
        let lf = line_limit(s, i);
        if i < lf <= s.len() { native_spans(s, lf) } else { seq![] }
    } else {
        let j = lex_end(s, i);
        if i < j <= s.len() { seq![(i,j)] + native_spans(s, j) } else { seq![] }
    }
}

pub(super) open spec fn lex_store_code(c: Seq<Instruction>) -> bool {
    &&& c.len() == 176
    &&& c[160].kind == Kind::Local(Local::Get(4)) && c[161].kind == Kind::Local(Local::Get(2))
    &&& c[162].kind == Kind::Op(16)
    &&& c[163].kind == Kind::Local(Local::Get(4)) && c[164].kind == Kind::Local(Local::Get(0))
    &&& c[165].kind == Kind::Local(Local::Get(2)) && c[166].kind == Kind::Local(Local::Get(1))
    &&& c[167].kind == Kind::Local(Local::Get(2)) && c[168].kind == Kind::Op(1)
    &&& c[169].kind == Kind::Op(19) && c[170].kind == Kind::Op(16)
    &&& c[171].kind == Kind::End(None) && c[172].kind == Kind::End(None)
    &&& c[173].kind == Kind::End(Some(2))
}

spec fn lex_put(h: Seq<Seq<u64>>, t: int, s: Seq<u8>, i: int, end: int) -> Seq<Seq<u64>> {
    h.update(t, h[t].push(i as u64).push(h.len() as u64)).push(cells(s.subrange(i,end)))
}

/// lex stores the source offset, followed by the fresh slice handle.
#[verifier::spinoff_prover]
proof fn lex_store(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, t: int,
    i: int, end: int) -> (q: Plain)
    requires 9 < fs.len(), lex_store_code(fs[9].code@), p.id == 9, p.pc == 160,
        p.l.len() == 6, p.x == Words::Empty, held(p.h, p.l[0]), p.h[p.l[0] as int] == cells(s),
        0 < t < p.h.len() < u64::MAX, p.l[0] != t, p.l[1] == end, p.l[2] == i, p.l[4] == t,
        0 <= i < end <= s.len() <= 5194,
    ensures q == (Plain { pc: 2, h: lex_put(p.h,t,s,i,end), paid: p.paid+22,
            used: p.used+2+(end-i), ..p }),
        p.run(fs, bytes, 14) == Turn::Go(q),
{
    let e = Words::Empty;
    let h = p.h.update(t, p.h[t].push(i as u64));
    let a = Plain { pc: 163, h, paid: p.paid+5, used: p.used+1, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 4); }
    let out = Words::Put(t as u64, Box::new(e));
    let left = Words::Put(p.l[0], Box::new(out));
    let x = Words::Put(i as u64, Box::new(left));
    let b = Plain { pc: 166, x, paid: a.paid+3, ..a };
    assert(a.run(fs, bytes, 3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 4); }
    let c = Plain { pc: 169, x: Words::Put((end-i) as u64, Box::new(x)), paid: b.paid+6, ..b };
    assert(b.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
    let sl = cells(s.subrange(i, end));
    assert(ext_equal(h[p.l[0] as int].subrange(i, end), sl));
    let d = Plain { pc: 170, h: h.push(sl), x: Words::Put(h.len() as u64, Box::new(out)),
        used: a.used+end-i, paid: c.paid+5, ..c };
    assert(c.run(fs, bytes, 1) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 2); }
    let q = Plain { pc: 2, h: lex_put(p.h,t,s,i,end), paid: d.paid+3, used: d.used+1, ..p };
    assert(ext_equal(d.h.update(t, d.h[t].push(h.len() as u64)), q.h));
    assert(d.run(fs, bytes, 4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 5); }
    c.chain(fs, bytes, 1, d, 4);
    b.chain(fs, bytes, 3, c, 5);
    a.chain(fs, bytes, 3, b, 8);
    p.chain(fs, bytes, 3, a, 11);
    q
}
}

verus! {
/// Both the outer scan and the comment scan test EOF before reading a byte.
pub(super) open spec fn lex_test(c: Seq<Instruction>, pc: int, after: usize, exit: usize) -> bool {
    &&& 0 <= pc && pc+6 < c.len()
    &&& c[pc].kind == Kind::Loop && c[pc+1].kind == Kind::Local(Local::Get(1))
    &&& c[pc+2].kind == Kind::Local(Local::Get(0)) && c[pc+3].kind == Kind::Op(13)
    &&& c[pc+4].kind == Kind::Op(10) && c[pc+5].kind == Kind::If(after)
    &&& c[pc+6].kind == Kind::Break(exit)
}

spec fn lex_frame(p: Plain, s: Seq<u8>, i: int) -> bool {
    &&& p.id == 9 && p.depth == 5 && p.l.len() == 6 && p.x == Words::Empty
    &&& held(p.h, p.l[0]) && p.h[p.l[0] as int] == cells(s)
    &&& p.l[1] == i && 0 <= i <= s.len() <= 5194
}

proof fn lex_test_step(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, i: int,
    after: usize, exit: usize) -> (q: Plain)
    requires 9 < fs.len(), lex_frame(p, s, i), p.pc <= 18,
        lex_test(fs[9].code@, p.pc as int, after, exit),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: if i == s.len() { exit } else { after }, paid: p.paid+11, ..p }),
{
    let q = Plain { pc: if i == s.len() { exit } else { after }, paid: p.paid+11, ..p };
    assert(p.run(fs, bytes, if i == s.len() { 7 } else { 6 }) == Turn::Go(q)) by {
        reveal_with_fuel(Plain::run, 8);
    }
    q
}
}

verus! {
pub(super) open spec fn lex_increment(c: Seq<Instruction>, pc: int) -> bool {
    &&& c[pc].kind == Kind::Local(Local::Get(1)) && c[pc+1].kind == Kind::Local(Local::Push(1))
    &&& c[pc+2].kind == Kind::Op(0) && c[pc+3].kind == Kind::Local(Local::Set(1))
}

/// The literal arm is unreachable for the embedded runtime.
pub(super) open spec fn lex_head(c: Seq<Instruction>) -> bool {
    &&& c.len() == 176 && lex_test(c, 2, 10, 174)
    &&& c[10].kind == Kind::Local(Local::Get(0)) && c[11].kind == Kind::Local(Local::Get(1))
    &&& c[12].kind == Kind::Op(14) && c[13].kind == Kind::Local(Local::Set(3))
    &&& c[14].kind == Kind::Local(Local::Get(3)) && c[15].kind == Kind::Local(Local::Push(35))
    &&& c[16].kind == Kind::Op(10) && c[17].kind == Kind::If(40)
    &&& lex_test(c, 18, 26, 39)
    &&& c[26].kind == Kind::Local(Local::Get(0)) && c[27].kind == Kind::Local(Local::Get(1))
    &&& c[28].kind == Kind::Op(14) && c[29].kind == Kind::Local(Local::Push(10))
    &&& c[30].kind == Kind::Op(10) && c[31].kind == Kind::If(34) && c[32].kind == Kind::Break(39)
    &&& lex_increment(c, 34) && c[38].kind == Kind::End(Some(18)) && c[39].kind == Kind::Else(173)
    &&& c[40].kind == Kind::Local(Local::Get(3)) && c[41].kind == Kind::Call(4)
    &&& c[42].kind == Kind::If(48) && lex_increment(c, 43) && c[47].kind == Kind::Else(172)
    &&& c[48].kind == Kind::Local(Local::Get(1)) && c[49].kind == Kind::Local(Local::Set(2))
    &&& c[50].kind == Kind::Local(Local::Get(3)) && c[51].kind == Kind::Local(Local::Push(96))
    &&& c[52].kind == Kind::Op(10)
    &&& c[53].kind == Kind::Local(Local::Get(3)) && c[54].kind == Kind::Local(Local::Push(64))
    &&& c[55].kind == Kind::Op(10) && c[56].kind == Kind::Op(8)
    &&& c[57].kind == Kind::Local(Local::Set(5)) && c[58].kind == Kind::Local(Local::Get(5))
    &&& c[59].kind == Kind::If(127)
    &&& c[172].kind == Kind::End(None) && c[173].kind == Kind::End(Some(2))
}

/// Once EOF is excluded, testing LF has a fixed price in either direction.
proof fn lex_comment_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, i: int) -> (q: Plain)
    requires 9 < fs.len(), lex_head(fs[9].code@), lex_frame(p, s, i), p.pc == 18,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: if i == s.len() || s[i] == 10 { 39 } else { 34 },
            paid: p.paid + if i == s.len() { 11int } else { 23int }, ..p }),
{
    let a = lex_test_step(fs, bytes, p, s, i, 26, 39);
    if i == s.len() { return a; }
    let b = Plain { pc: 29, x: Words::Put(s[i] as u64, Box::new(Words::Empty)), paid: p.paid+17, ..p };
    assert(a.run(fs, bytes, 3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 4); }
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = Plain { pc: if s[i] == 10 { 39 } else { 34 }, paid: p.paid+23, ..p };
    assert(b.run(fs, bytes, if s[i] == 10 { 4 } else { 3 }) == Turn::Go(q)) by {
        reveal_with_fuel(Plain::run, 5);
    }
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}

/// The inner loop leaves LF for the next outer iteration. At EOF it
/// takes the shorter exit without trying to read a byte.
#[verifier::spinoff_prover]
proof fn lex_comment(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, i: int) -> (q: Plain)
    requires 9 < fs.len(), lex_head(fs[9].code@), lex_frame(p, s, i), p.pc == 18,
    ensures p.leads(fs, bytes, Turn::Go(q)), i <= line_limit(s, i) <= s.len(),
        q == (Plain { pc: 2, l: p.l.update(1, line_limit(s, i) as u64),
            paid: p.paid + 30 * (line_limit(s, i) - i)
                + if line_limit(s, i) == s.len() { 11int } else { 23int }, ..p }),
    decreases s.len() - i,
{
    extent(s, i, s.len() as int, Scan::Line);
    let b = lex_comment_test(fs, bytes, p, s, i);
    if i < s.len() && s[i] != 10 {
        let c = Plain { l: p.l.update(1, (i+1) as u64), paid: p.paid + 30, ..p };
        assert(b.run(fs, bytes, 5) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 6); }
        p.follow(fs, bytes, b, Turn::Go(c));
        let q = lex_comment(fs, bytes, c, s, i+1);
        assert(ext_equal(q.l, p.l.update(1, line_limit(s, i) as u64)));
        p.follow(fs, bytes, c, Turn::Go(q));
        q
    } else {
        let q = Plain { pc: 2, ..b };
        assert(b.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
        p.follow(fs, bytes, b, Turn::Go(q));
        assert(ext_equal(q.l, p.l.update(1, i as u64)));
        q
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn lex_plain(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, i: int) -> (q: Plain)
    requires 9 < fs.len(), space_code(fs, 4), lex_head(fs[9].code@), lex_frame(p, s, i),
        p.pc == 40, i < s.len(), p.l[3] == s[i] as u64, s[i] != 64 && s[i] != 96,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == if whitespace(s[i] as u64) {
            Plain { pc: 2, l: p.l.update(1, (i+1) as u64), paid: p.paid+46, ..p }
        } else {
            Plain { pc: 127, l: p.l.update(2, i as u64).update(5, 0), paid: p.paid+60, ..p }
        },
{
    let b = s[i] as u64;
    let e = Words::Empty;
    let a = Plain { pc: 41, x: Words::Put(b, Box::new(e)), paid: p.paid+1, ..p };
    one_step(fs, bytes, p, a);
    let c = super::field_progress::space_call(fs, bytes, 4, a, b, e);
    p.follow(fs, bytes, a, Turn::Go(c));
    let d = Plain { pc: if whitespace(b) { 43 } else { 48 }, paid: p.paid+39, ..p };
    one_step(fs, bytes, c, d);
    p.follow(fs, bytes, c, Turn::Go(d));
    if whitespace(b) {
        let q = Plain { pc: 2, l: p.l.update(1, (i+1) as u64), paid: p.paid+46, ..p };
        assert(d.run(fs, bytes, 7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 8); }
        p.follow(fs, bytes, d, Turn::Go(q));
        q
    } else {
        let f = Plain { pc: 53, l: p.l.update(2, i as u64), x: Words::Put(0, Box::new(e)),
            paid: d.paid+8, ..p };
        assert(d.run(fs, bytes, 5) == Turn::Go(f)) by { reveal_with_fuel(Plain::run, 6); }
        p.follow(fs, bytes, d, Turn::Go(f));
        let q = Plain { pc: 127, l: f.l.update(5, 0), paid: p.paid+60, ..p };
        assert((0u64 | 0u64) == 0u64) by (compute);
        assert(f.run(fs, bytes, 7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 8); }
        p.follow(fs, bytes, f, Turn::Go(q));
        q
    }
}

/// At the next stopping point, slot 1 either gives the next byte to
/// examine or agrees with the start of the pending word in slot 2.
pub(super) proof fn lex_branch(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, i: int) -> (q: Plain)
    requires space_code(fs, 4), 9 < fs.len(), lex_head(fs[9].code@), p.id == 9, p.pc == 2,
        p.depth == 5, p.l.len() == 6, p.x == Words::Empty, held(p.h, p.l[0]),
        p.h[p.l[0] as int] == cells(s), p.l[1] == i, 0 <= i <= s.len() <= 5194,
        i < s.len() ==> s[i] != 64 && s[i] != 96,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: q.pc, l: q.l, paid: q.paid, ..p }),
        q.l.len() == 6, q.l[0] == p.l[0], q.l[4] == p.l[4],
        i <= q.l[1] <= s.len(), p.paid <= q.paid <= p.paid + 100 + 40*(q.l[1]-i),
        if i == s.len() {
            q.pc == 174 && q.l[1] == i && q.paid == p.paid+11
        } else if s[i] == 35 {
            q.pc == 2 && q.l[1] == line_limit(s, i) && i < q.l[1]
                && q.paid == p.paid + 25 + 30*(line_limit(s, i)-i)
                    + if line_limit(s, i) == s.len() { 11int } else { 23int }
        } else if whitespace(s[i] as u64) {
            q.pc == 2 && q.l[1] == i+1 && q.paid == p.paid+71
        } else {
            q.pc == 127 && q.l[1] == i && q.l[2] == i && q.paid == p.paid+85
        },
{
    let a = lex_test_step(fs, bytes, p, s, i, 10, 174);
    if i == s.len() { return a; }
    let b = s[i] as u64;
    let c = Plain { pc: 14, l: p.l.update(3, b), paid: p.paid+18, ..p };
    assert(a.run(fs, bytes, 4) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 5); }
    p.follow(fs, bytes, a, Turn::Go(c));
    let d = Plain { pc: if b == 35 { 18 } else { 40 }, paid: p.paid+25, ..c };
    assert(c.run(fs, bytes, 4) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 5); }
    p.follow(fs, bytes, c, Turn::Go(d));
    let q = if b == 35 {
        extent(s, i, s.len() as int, Scan::Line);
        lex_comment(fs, bytes, d, s, i)
    } else {
        lex_plain(fs, bytes, d, s, i)
    };
    p.follow(fs, bytes, d, Turn::Go(q));
    q
}
}

verus! {
/// The ordinary-token loop in lex. The two breaks pass the closing
/// conditional, landing on the first push of the source position.
pub(super) open spec fn word_site(c: Seq<Instruction>) -> bool {
    &&& c.len() == 176 && c[127].kind == Kind::Loop
    &&& c[128].kind == Kind::Local(Local::Get(1)) && c[129].kind == Kind::Local(Local::Get(0))
    &&& c[130].kind == Kind::Op(13) && c[131].kind == Kind::Op(10)
    &&& c[132].kind == Kind::If(135) && c[133].kind == Kind::Break(159)
    &&& c[135].kind == Kind::Local(Local::Get(0)) && c[136].kind == Kind::Local(Local::Get(1))
    &&& c[137].kind == Kind::Op(14) && c[138].kind == Kind::Local(Local::Set(3))
    &&& c[139].kind == Kind::Local(Local::Get(3)) && c[140].kind == Kind::Call(4)
    &&& c[141].kind == Kind::If(144) && c[142].kind == Kind::Break(159)
    &&& c[144].kind == Kind::Local(Local::Get(3)) && c[145].kind == Kind::Local(Local::Push(33))
    &&& c[146].kind == Kind::Local(Local::Push(126)) && c[147].kind == Kind::Call(1)
    &&& c[148].kind == Kind::Call(0) && c[149].kind == Kind::If(154)
    &&& c[154].kind == Kind::Local(Local::Get(1)) && c[155].kind == Kind::Local(Local::Push(1))
    &&& c[156].kind == Kind::Op(0) && c[157].kind == Kind::Local(Local::Set(1))
    &&& c[158].kind == Kind::End(Some(127)) && c[159].kind == Kind::End(None)
}

proof fn lex_word_eof(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires 9 < fs.len(), word_site(fs[9].code@), p.id == 9, p.pc == 127,
        p.l.len() == 6, p.x == Words::Empty, held(p.h, p.l[0]),
        p.l[1] == p.h[p.l[0] as int].len(),
    ensures p.run(fs, bytes, 8) == Turn::Go(Plain { pc: 160, paid: p.paid + 11, ..p }),
{
    reveal_with_fuel(Plain::run, 9);
}
}

verus! {
/// A non-EOF iteration peeks at one byte. A separator remains unread
/// for the outer loop, just like a separator after a comment.
#[verifier::spinoff_prover]
proof fn lex_word_peek(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, i: int) -> (q: Plain)
    requires 9 < fs.len(), word_site(fs[9].code@), space_code(fs, 4),
        p.id == 9, p.pc == 127, p.depth == 5, p.l.len() == 6, p.x == Words::Empty,
        held(p.h, p.l[0]), p.h[p.l[0] as int] == cells(s), p.l[1] == i, 0 <= i < s.len() <= 5194,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: if whitespace(s[i] as u64) { 160 } else { 144 },
            l: p.l.update(3, s[i] as u64), paid: p.paid + 57, ..p }),
{
    let e = Words::Empty;
    let v = s[i] as u64;
    let a = Plain { pc: 135, paid: p.paid + 11, ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 7); }
    let b = Plain { pc: 140, x: Words::Put(v, Box::new(e)),
        l: p.l.update(3, v), paid: a.paid + 8, ..a };
    assert(a.run(fs, bytes, 5) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 6); }
    p.follow(fs, bytes, a, Turn::Go(b));
    let c = super::field_progress::space_call(fs, bytes, 4, b, v, e);
    p.follow(fs, bytes, b, Turn::Go(c));
    let q = Plain { pc: if whitespace(v) { 160 } else { 144 }, x: e, paid: c.paid + 1, ..c };
    if whitespace(v) {
        assert(c.run(fs, bytes, 3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
    } else {
        one_step(fs, bytes, c, q);
    }
    p.follow(fs, bytes, c, Turn::Go(q));
    q
}

/// between and not guard the increment of the ordinary-token cursor.
proof fn lex_word_move(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs, bytes, w), w.neg == 0, w.between == 1,
        9 < fs.len(), word_site(fs[9].code@), p.id == 9, p.pc == 144, p.depth == 5,
        p.l.len() == 6, p.x == Words::Empty, 33 <= p.l[3] <= 126, p.l[1] < 5194,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: 127, l: p.l.update(1, (p.l[1]+1) as u64), paid: p.paid + 51, ..p }),
{
    let e = Words::Empty;
    let x = Words::Put(33, Box::new(Words::Put(p.l[3], Box::new(e))));
    let a = Plain { pc: 147, x: Words::Put(126, Box::new(x)), paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 4); }
    between_call(fs, bytes, w, a, e, p.l[3], 33, 126);
    let b = gave(a, 1, e, a.paid + 33);
    p.follow(fs, bytes, a, Turn::Go(b));
    neg_call(fs, bytes, w, b, e, 1);
    let c = gave(b, 0, e, b.paid + 7);
    p.follow(fs, bytes, b, Turn::Go(c));
    let q = Plain { pc: 127, l: p.l.update(1, (p.l[1]+1) as u64), paid: c.paid + 8, ..p };
    assert(c.run(fs, bytes, 6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 7); }
    p.follow(fs, bytes, c, Turn::Go(q));
    q
}

/// Each printable byte costs 57 ticks to read and 51 to advance. The
/// terminal test at EOF stops before the read and costs just 11 ticks.
pub(super) proof fn lex_word(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, end: int) -> (q: Plain)
    requires helper_code(fs, bytes, w), w.neg == 0, w.between == 1, space_code(fs, 4),
        9 < fs.len(), word_site(fs[9].code@), p.id == 9, p.pc == 127, p.depth == 5,
        p.l.len() == 6, p.x == Words::Empty, held(p.h, p.l[0]), p.h[p.l[0] as int] == cells(s),
        p.l[1] == i, 0 <= i <= end <= s.len() <= 5194,
        forall |k: int| i <= k < end ==> 33 <= (#[trigger] s[k]) <= 126,
        end < s.len() ==> whitespace(s[end] as u64),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: 160, l: q.l, paid: q.paid, ..p }), q.l.len() == 6, q.l[1] == end,
        q.l[0] == p.l[0], q.l[2] == p.l[2], q.l[4] == p.l[4], q.l[5] == p.l[5],
        q.paid == p.paid + 108*(end-i) + if end < s.len() { 57int } else { 11int },
    decreases end-i,
{
    if i == s.len() {
        lex_word_eof(fs, bytes, p);
        return Plain { pc: 160, paid: p.paid + 11, ..p };
    }
    let a = lex_word_peek(fs, bytes, p, s, i);
    if i == end { return a; }
    assert(33 <= s[i] <= 126);
    let b = lex_word_move(fs, bytes, w, a);
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = lex_word(fs, bytes, w, b, s, i+1, end);
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}
}

verus! {
pub(super) open spec fn lexical_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    let c = fs[9].code@;
    let d = fs[27].code@;
    &&& 27 < fs.len() && fs[9].args == 1 && fs[9].slots == 6
    &&& helper_code(fs, bytes, w) && w.neg == 0 && w.between == 1 && space_code(fs, 4)
    &&& lex_head(c) && word_site(c) && lex_store_code(c)
    &&& c[0].kind == Kind::Op(12) && c[1].kind == Kind::Local(Local::Set(4))
    &&& c[174].kind == Kind::Local(Local::Get(4)) && c[175].kind == Kind::Finish
    &&& d.len() >= 3 && d[0].kind == Kind::Local(Local::Get(0))
    &&& d[1].kind == Kind::Call(9) && d[2].kind == Kind::Local(Local::Set(5))
}

pub(super) open spec fn lex_pair(g: Seq<Seq<u64>>, t: int, s: Seq<u8>, pos: int, id: int,
    span: (int, int)) -> bool {
    &&& 0 <= span.0 < span.1 <= s.len()
    &&& 0 <= pos && pos+1 < g[t].len() && 0 < id < g.len()
    &&& g[t][pos] == span.0 && g[t][pos+1] == id
    &&& g[id] == cells(s.subrange(span.0, span.1))
}

/// The existing table is extended in place. Each token has a fresh buffer,
/// even when a previous word had the same bytes.
spec fn lex_table(h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, t: int, s: Seq<u8>,
    spans: Seq<(int, int)>) -> bool {
    let n = h.len() as int;
    let b = h[t].len() as int;
    &&& 0 < t < n && g.len() == n+spans.len()
    &&& g[t].len() == b+2*spans.len()
    &&& forall |k: int| 0 <= k < b ==> #[trigger] g[t][k] == h[t][k]
    &&& forall |k: int| 0 <= k < n && k != t ==> #[trigger] g[k] == h[k]
    &&& forall |j: int| 0 <= j < spans.len() ==>
        lex_pair(g,t,s,b+2*j,n+j,#[trigger] spans[j])
}

proof fn lex_prepend(h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, t: int, s: Seq<u8>,
    i: int, end: int, tail: Seq<(int, int)>)
    requires 0 < t < h.len() < u64::MAX, 0 <= i < end <= s.len() <= 5194,
        lex_table(lex_put(h,t,s,i,end),g,t,s,tail),
    ensures lex_table(h,g,t,s,seq![(i,end)] + tail),
{
    let n = h.len() as int;
    let b = h[t].len() as int;
    let a = lex_put(h,t,s,i,end);
    let spans = seq![(i,end)] + tail;
    assert(a[t].len() == b+2);
    assert forall |k: int| 0 <= k < b implies #[trigger] g[t][k] == h[t][k] by {
        assert(g[t][k] == a[t][k]);
    }
    assert forall |k: int| 0 <= k < n && k != t implies #[trigger] g[k] == h[k] by {
        assert(g[k] == a[k]);
    }
    assert forall |j: int| 0 <= j < spans.len() implies
        lex_pair(g,t,s,b+2*j,n+j,#[trigger] spans[j]) by {
        if j == 0 {
            assert(g[t][b] == a[t][b] && g[t][b+1] == a[t][b+1]);
            assert(g[n] == a[n]);
        } else {
            assert(spans[j] == tail[j-1]);
            assert(lex_pair(g,t,s,a[t].len()+2*(j-1),a.len()+(j-1),tail[j-1]));
        }
    }
}
}

verus! {
/// Consume the suffix starting at the next loop test. A non-final
/// iteration consumes at least one byte. Only a word appends a slice.
#[verifier::spinoff_prover]
proof fn lex_scan(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, t: int) -> (q: Plain)
    requires lexical_code(fs,bytes,w), row_alphabet(s), lex_frame(p,s,i), p.pc == 2,
        p.l[4] == t, 0 < t < p.h.len(), p.l[0] != t, p.h.len()+s.len()-i <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)),
        q == (Plain { pc: 174, l: q.l, h: q.h, used: q.used, paid: q.paid, ..p }),
        lex_frame(q,s,s.len() as int), q.l[0] == p.l[0], q.l[4] == t,
        lex_table(p.h,q.h,t,s,native_spans(s,i)),
        p.paid <= q.paid <= p.paid+300*(s.len()-i)+11,
        p.used <= q.used <= p.used+3*(s.len()-i), q.h.len() <= p.h.len()+s.len()-i,
    decreases s.len()-i,
{
    if i < s.len() { assert(s[i] != 64 && s[i] != 96); }
    let a = lex_branch(fs,bytes,p,s,i);
    reveal_with_fuel(native_spans, 2);
    if i == s.len() {
        assert(native_spans(s,i) == seq![]);
        return a;
    }
    if s[i] == 35 || whitespace(s[i] as u64) {
        let k = a.l[1] as int;
        assert(i < k);
        assert(native_spans(s,i) == native_spans(s,k));
        let q = lex_scan(fs,bytes,w,a,s,k,t);
        p.follow(fs,bytes,a,Turn::Go(q));
        return q;
    }
    lex_extent(s,i);
    let end = lex_end(s,i);
    let b = lex_word(fs,bytes,w,a,s,i,end);
    let c = lex_store(fs,bytes,b,s,t,i,end);
    p.follow(fs,bytes,a,Turn::Go(b));
    p.follow(fs,bytes,b,Turn::Go(c));
    assert(c.h[p.l[0] as int] == p.h[p.l[0] as int]);
    let q = lex_scan(fs,bytes,w,c,s,end,t);
    p.follow(fs,bytes,c,Turn::Go(q));
    lex_prepend(p.h,q.h,t,s,i,end,native_spans(s,end));
    q
}
}

verus! {
/// The caller keeps its original locals, including the pointer to the
/// source. The table is the first buffer allocated inside lex.
spec fn lex_stack(p: Plain) -> Frames {
    Frames::Above { id: 27, pc: 1, x: Words::Empty, l: p.l, rest: Box::new(p.rest) }
}

proof fn lex_entry(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>) -> (q: Plain)
    requires lexical_code(fs,bytes,w), row_alphabet(s),
        p.id == 27, p.pc == 0, p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        held(p.h,p.l[0]), p.h[p.l[0] as int] == cells(s), p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,4) == Turn::Go(q),
        lex_frame(q,s,0), q.pc == 2, q.l[0] == p.l[0], q.l[4] == p.h.len(),
        q.rest == lex_stack(p), q.h == p.h.push(seq![]), q.paid == p.paid+5, q.used == p.used,
{
    let l = Seq::new(6, |j:int| if j == 0 { p.l[0] } else { 0u64 });
    let a = Plain { id: 9, pc: 0, depth: 5, l, rest: lex_stack(p), paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by {
        reveal_with_fuel(top, 2);
        reveal_with_fuel(Plain::run, 3);
        assert(ext_equal(l,Seq::new(6,|j:int| if j < 1 { seq![p.l[0]][j] } else { 0u64 })));
    }
    let q = Plain { pc: 2, l: l.update(4,p.h.len() as u64), h: p.h.push(seq![]), paid: a.paid+3, ..a };
    assert(a.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.chain(fs,bytes,2,a,2);
    q
}

proof fn lex_exit(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, a: Plain) -> (q: Plain)
    requires lexical_code(fs,bytes,w), p.id == 27, p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        a.id == 9, a.pc == 174, a.depth == 5, a.x == Words::Empty, a.l.len() == 6, a.rest == lex_stack(p),
    ensures a.run(fs,bytes,3) == Turn::Go(q),
        q == (Plain { pc: 3, l: p.l.update(5,a.l[4]), h: a.h, paid: a.paid+2, used: a.used, ..p }),
{
    let q = Plain { pc: 3, l: p.l.update(5,a.l[4]), h: a.h, paid: a.paid+2, used: a.used, ..p };
    assert(a.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
    q
}
}

verus! {
pub(super) open spec fn tokens_ready(p: Plain, q: Plain, s: Seq<u8>) -> bool {
    let n = p.h.len() as int;
    let spans = native_spans(s,0);
    &&& q == (Plain { pc: 3, l: p.l.update(5,n as u64), paid: q.paid, used: q.used, h: q.h, ..p })
    &&& q.l[5] == n && q.h.len() == n+1+spans.len() && q.h[n].len() == 2*spans.len()
    &&& forall |j:int| 0 <= j < spans.len() ==>
        lex_pair(q.h,n,s,2*j,n+1+j,#[trigger] spans[j])
    &&& forall |k:int| 0 <= k < n ==> #[trigger] q.h[k] == p.h[k]
    &&& p.paid+7 <= q.paid <= p.paid+300*s.len()+18
    &&& p.used <= q.used <= p.used+3*s.len() && spans.len() <= s.len()
}

#[verifier::spinoff_prover]
pub(super) proof fn native_tokens(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>) -> (q: Plain)
    requires lexical_code(fs,bytes,w), row_alphabet(s), p.id == 27, p.pc == 0, p.depth == 4,
        p.x == Words::Empty, p.l.len() == 30, held(p.h,p.l[0]), p.h[p.l[0] as int] == cells(s),
        p.h.len()+1+s.len() <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), tokens_ready(p,q,s),
{
    let n = p.h.len() as int;
    let a = lex_entry(fs,bytes,w,p,s);
    let b = lex_scan(fs,bytes,w,a,s,0,n);
    p.follow(fs,bytes,a,Turn::Go(b));
    let q = lex_exit(fs,bytes,w,p,b);
    p.follow(fs,bytes,b,Turn::Go(q));
    assert forall |k:int| 0 <= k < n implies #[trigger] q.h[k] == p.h[k] by {
        assert(b.h[k] == a.h[k]);
    }
    let spans = native_spans(s,0);
    assert forall |j:int| 0 <= j < spans.len() implies
        lex_pair(q.h,n,s,2*j,n+1+j,#[trigger] spans[j]) by {
        assert(lex_pair(b.h,n,s,a.h[n].len()+2*j,a.h.len()+j,spans[j]));
    }
    q
}
}

verus! {
/// Extend the same replay from the ordinary launch through the return
/// of lex. Alphabet restrictions apply only to the embedded runtime.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_tokens(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, Plain, nat, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        native_ready(fs,r.1,r.2,source,wrapper,header),
        42 < r.1.h.len(), r.1.h[41].len() == 0, named_at(r.1.h,7,names()),
        r.2.run(fs,bytes,r.3) == Turn::Go(r.4), tokens_ready(r.2,r.4,source+wrapper),
        r.4.id == 27, r.4.pc == 3, r.4.depth == 4, r.4.l.len() == 30,
        r.4.l[0] == r.1.h.len()+28, r.4.l[1] == 41, r.4.l[5] == r.2.h.len(),
        r.4.h[r.4.l[0] as int] == cells(source+wrapper),
        r.4.h[41] == cells(header).push(10),
        r.4.paid <= 272_231_509, r.4.used <= 4_167_496+table.len(), 77 < r.4.h.len() <= 595_120,
        within(500_000_000,r.4), r.4.h[1] == cells(s), r.4.h[2] == cells(table),
        r.4.h[4].len() == 0, r.4.h[5].len() == 0, named_at(r.4.h,7,names()),
        bound_rows(s,r.4.h[42],nodes,obs,views),
        surely(fs,bytes,500_000_000,v[8],r.0+373+r.3,Turn::Go(r.4)),
        exists |p: Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+373) == Turn::Go(r.2)
            && p.run(fs,bytes,r.0+373+r.3) == Turn::Go(r.4),
{
    let (k,m,a,_) = ordinary_native(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,
        render,parent,pc,nodes,obs,views,source,wrapper,header);
    cells_add(source,wrapper);
    let q = native_tokens(fs,bytes,w,a,source+wrapper);
    let n = choose |n:nat| #[trigger] a.run(fs,bytes,n) == Turn::Go(q);
    let p = choose |p: Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(m)
        && p.run(fs,bytes,k+373) == Turn::Go(a);
    preserved_names(a.h,q.h,7,names());
    assert(q.h[a.l[0] as int] == a.h[a.l[0] as int]);
    assert(q.h[42] == a.h[42]);
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,q));
    p.chain(fs,bytes,k+373,a,n);
    carry(fs,bytes,500_000_000,v[8],p,Turn::Go(q),k+373+n);
    (k,m,a,n,q)
}
}

verus! {
/// Only the two words used to enter the declaration are required.
pub(super) open spec fn declaration_head(s: Seq<u8>) -> bool {
    s.len() >= 8 && s.take(8) == seq![10u8,102,110,32,110,111,116,32]
}

proof fn first_spans(s: Seq<u8>)
    requires declaration_head(s), row_alphabet(s),
    ensures native_spans(s,0).len() >= 2, native_spans(s,0)[0] == (1int,3int),
        native_spans(s,0)[1] == (4int,7int), s.subrange(1,3) == seq![102u8,110],
        s.subrange(4,7) == seq![110u8,111,116],
        native_spans(s,0) == seq![(1int,3int),(4int,7int)] + native_spans(s,7),
{
    assert(s[0] == 10 && s[1] == 102 && s[2] == 110 && s[3] == 32);
    assert(s[4] == 110 && s[5] == 111 && s[6] == 116 && s[7] == 32);
    assert(ext_equal(s.subrange(1,3),seq![102u8,110]));
    assert(ext_equal(s.subrange(4,7),seq![110u8,111,116]));
    extent(s,1,s.len() as int,Scan::Line);
    extent(s,4,s.len() as int,Scan::Line);
    assert(3 < line_limit(s,1));
    assert(7 < line_limit(s,4));
    assert(lex_end(s,1) == 3 && lex_end(s,4) == 7) by { reveal_with_fuel(stop,5); }
    reveal_with_fuel(native_spans,2);
    assert(native_spans(s,0) == native_spans(s,1));
    assert(native_spans(s,1) == seq![(1int,3int)]+native_spans(s,3));
    assert(native_spans(s,3) == native_spans(s,4));
    assert(native_spans(s,4) == seq![(4int,7int)]+native_spans(s,7));
    assert(ext_equal(native_spans(s,0),seq![(1int,3int),(4int,7int)] + native_spans(s,7)));
}

pub(super) open spec fn error_prefix() -> Seq<u8> {
    seq![105u8,110,118,97,108,105,100,32,115,111,117,114,99,101,32,97,116,32,98,121,116,101,32]
}

pub(super) open spec fn at_error_site(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[8].code@;
    &&& 8 < fs.len() && fs[8].args == 1 && fs[8].slots == 2 && c.len() == 7
    &&& column_text(c[0].kind,bytes,error_prefix()) && c[1].kind == Kind::Local(Local::Set(1))
    &&& c[2].kind == Kind::Local(Local::Get(1)) && c[3].kind == Kind::Local(Local::Get(0))
    &&& c[4].kind == Kind::Op(21) && c[5].kind == Kind::Local(Local::Get(1))
    &&& c[6].kind == Kind::Finish
}

#[verifier::spinoff_prover]
proof fn header_error(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64) -> (q: Plain)
    requires calls(fs,p,8), at_error_site(fs,bytes), 0 < p.h.len() < u64::MAX,
        p.x == Words::Put(pos,Box::new(Words::Empty)),
    ensures p.run(fs,bytes,8) == Turn::Go(q),
        p.leads(fs,bytes,Turn::Go(q)), ({
        let text = error_prefix()+crate::business_render::decimal(pos);
        q == (Plain { h: p.h.push(cells(text)), used: p.used+text.len(),
            ..gave(p,p.h.len() as u64,Words::Empty,p.paid+9) })
    }),
{
    let e = Words::Empty;
    let n = p.h.len() as u64;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 8, pc: 0, x: e, l: seq![pos,0u64], rest, depth: p.depth+1, paid: p.paid+1, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by {
        reveal_with_fuel(top,2);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(a.l,p.turn(fs,bytes)->Go_0.l));
    }
    let b = Plain { pc: 2, l: a.l.update(1,n), h: p.h.push(cells(error_prefix())),
        paid: a.paid+2, used: a.used+23, ..a };
    assert(a.run(fs,bytes,2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,3); }
    let text = error_prefix()+crate::business_render::decimal(pos);
    let q = Plain { h: p.h.push(cells(text)), used: p.used+text.len(),
        ..gave(p,n,e,p.paid+9) };
    cells_add(error_prefix(),crate::business_render::decimal(pos));
    assert(ext_equal(b.h.update(n as int,cells(text)),q.h));
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    a.chain(fs,bytes,2,b,5);
    p.chain(fs,bytes,1,a,7);
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

proof fn header_not(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires calls(fs,p,0), super::neg_code(fs,0), p.x == Words::Put(1u64,Box::new(Words::Empty)),
    ensures p.run(fs,bytes,5) == Turn::Go(gave(p,0,Words::Empty,p.paid+7)),
        p.leads(fs,bytes,Turn::Go(gave(p,0,Words::Empty,p.paid+7))),
{
    let q = gave(p,0,Words::Empty,p.paid+7);
    assert(p.run(fs,bytes,5) == Turn::Go(q)) by {
        reveal_with_fuel(top,2);
        reveal_with_fuel(Plain::run,6);
    }
}

pub(super) open spec fn native_token_code(fs: Seq<Function>) -> bool {
    let c = fs[26].code@;
    &&& 26 < fs.len() && fs[26].args == 2 && fs[26].slots == 2 && c.len() == 13
    &&& c[0].kind == Kind::Local(Local::Get(1)) && c[1].kind == Kind::Local(Local::Get(0))
    &&& c[2].kind == Kind::Op(13) && c[3].kind == Kind::Op(11)
    &&& c[4].kind == Kind::Call(0) && c[5].kind == Kind::If(9)
    &&& c[9].kind == Kind::Local(Local::Get(0)) && c[10].kind == Kind::Local(Local::Get(1))
    &&& c[11].kind == Kind::Op(14) && c[12].kind == Kind::Finish
}

#[verifier::spinoff_prover]
proof fn header_token(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, t: u64, k: u64) -> (q: Plain)
    requires calls(fs,p,26), super::neg_code(fs,0), native_token_code(fs),
        p.x == Words::Put(k,Box::new(Words::Put(t,Box::new(Words::Empty)))),
        held(p.h,t), k < p.h[t as int].len() <= u64::MAX,
    ensures p.run(fs,bytes,15) == Turn::Go(q), p.leads(fs,bytes,Turn::Go(q)),
        q == gave(p,p.h[t as int][k as int],Words::Empty,p.paid+25),
{
    let e = Words::Empty;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 26, pc: 0, x: e, l: seq![t,k], rest, depth: p.depth+1, paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by {
        reveal_with_fuel(top,3);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(a.l,p.turn(fs,bytes)->Go_0.l));
    }
    let b = Plain { pc: 4, x: Words::Put(1u64,Box::new(e)), paid: a.paid+9, ..a };
    assert(a.run(fs,bytes,4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,5); }
    header_not(fs,bytes,b);
    let c = gave(b,0,e,b.paid+7);
    let q = gave(p,p.h[t as int][k as int],e,p.paid+25);
    assert(c.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    b.chain(fs,bytes,5,c,5);
    a.chain(fs,bytes,4,b,10);
    p.chain(fs,bytes,1,a,14);
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}
}

verus! {
/// The entries created by syntax_words in bootstrap/self.o64, in order.
pub(super) open spec fn syntax_words() -> Seq<Seq<u8>> {
    seq![seq![b'i',b'f'], seq![b'l',b'o',b'o',b'p'], seq![b'e',b'l',b's',b'e'],
        seq![b'e',b'n',b'd'], seq![b'r',b'e',b't',b'u',b'r',b'n'], seq![b'b',b'r',b'e',b'a',b'k'],
        seq![b';'], seq![b'f',b'n']]
}

/// One cell for each table entry in addition to its bytes.
spec fn syntax_cells(i: int) -> int
    decreases i when i >= 0
{
    if i == 0 { 0 } else { syntax_cells(i-1) + syntax_words()[i-1].len() + 1 }
}

proof fn syntax_size()
    ensures syntax_cells(8) == 35,
{
    reveal_with_fuel(syntax_cells, 9);
}

pub(super) open spec fn syntax_site(c: Seq<Instruction>, bytes: Seq<u8>, i: int) -> bool {
    let k = 2 + 3*i;
    &&& c[k].kind == Kind::Local(Local::Get(0))
    &&& column_text(c[k+1].kind, bytes, syntax_words()[i])
    &&& c[k+2].kind == Kind::Op(16)
}

pub(super) open spec fn syntax_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[11].code@;
    let d = fs[27].code@;
    &&& 27 < fs.len() && d.len() > 9
    &&& d[3].kind == Kind::Op(12) && d[4].kind == Kind::Local(Local::Set(12))
    &&& d[5].kind == Kind::Op(12) && d[6].kind == Kind::Local(Local::Set(13))
    &&& d[7].kind == Kind::Call(11) && d[8].kind == Kind::Local(Local::Set(14))
    &&& fs[11].args == 0 && fs[11].slots == 1 && c.len() == 28
    &&& c[0].kind == Kind::Op(12) && c[1].kind == Kind::Local(Local::Set(0))
    &&& forall |i: int| 0 <= i < 8 ==> #[trigger] syntax_site(c, bytes, i)
    &&& c[26].kind == Kind::Local(Local::Get(0)) && c[27].kind == Kind::Finish
}

spec fn syntax_listed(old: Seq<Seq<u64>>, h: Seq<Seq<u64>>, i: int) -> bool {
    let n = old.len() as int;
    &&& h.len() == n+1+i && h[n].len() == i
    &&& forall |k: int| 0 <= k < n ==> #[trigger] h[k] == old[k]
    &&& forall |j: int| 0 <= j < i ==> (#[trigger] h[n][j]) == n+1+j
        && h[n+1+j] == cells(syntax_words()[j])
}

/// Read each literal from its actual instruction and append its fresh handle.
/// The earlier buffers include both of native's empty tables.
proof fn syntax_fill(fs: Seq<Function>, bytes: Seq<u8>, old: Seq<Seq<u64>>, p: Plain, i: int)
    -> (q: Plain)
    requires syntax_code(fs,bytes), p.id == 11, 0 <= i <= 8, p.pc == 2+3*i, p.x == Words::Empty,
        p.l == seq![old.len() as u64], syntax_listed(old,p.h,i), 0 < old.len(), old.len()+9 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), syntax_listed(old,q.h,8),
        q == (Plain { pc: 26, h: q.h, used: p.used+syntax_cells(8)-syntax_cells(i),
            paid: p.paid+5*(8-i), ..p }),
    decreases 8-i,
{
    if i == 8 {
        assert(p.run(fs,bytes,0) == Turn::Go(p));
        return p;
    }
    let n = old.len() as int;
    let w = syntax_words()[i];
    let v = p.h.len() as u64;
    let e = Words::Empty;
    assert(syntax_site(fs[11].code@,bytes,i));
    let a = Plain { pc: (p.pc+2) as usize, x: Words::Put(v, Box::new(Words::Put(n as u64, Box::new(e)))),
        h: p.h.push(cells(w)), used: p.used+w.len(), paid: p.paid+2, ..p };
    assert(cells(w).len() == w.len());
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let b = Plain { pc: (p.pc+3) as usize, x: e, h: a.h.update(n,a.h[n].push(v)),
        used: a.used+1, paid: a.paid+3, ..a };
    one_step(fs,bytes,a,b);
    p.follow(fs,bytes,a,Turn::Go(b));
    assert(b.h[n] == p.h[n].push(v));
    assert forall |j:int| 0 <= j < i+1 implies (#[trigger] b.h[n][j]) == n+1+j
        && b.h[n+1+j] == cells(syntax_words()[j]) by {
        if j < i { assert(p.h[n][j] == n+1+j); }
    }
    assert forall |k:int| 0 <= k < n implies #[trigger] b.h[k] == old[k] by {
        assert(p.h[k] == old[k]);
    }
    assert(syntax_cells(i+1) == syntax_cells(i)+w.len()+1);
    let q = syntax_fill(fs,bytes,old,b,i+1);
    p.follow(fs,bytes,b,Turn::Go(q));
    q
}

/// The two lookup tables are allocated before entering syntax_words.
/// Capture the suspended caller before reasoning about the eight literals.
proof fn syntax_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (c: Plain)
    requires syntax_code(fs,bytes), p.id == 27, p.pc == 3, p.l.len() == 30, p.depth == 4,
        p.x == Words::Empty, 0 < p.h.len(), p.h.len()+11 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(c)), ({
        let n = p.h.len() as int;
        let l = p.l.update(12,n as u64).update(13,(n+1) as u64);
        let rest = Frames::Above { id: 27, pc: 7, x: p.x, l, rest: Box::new(p.rest) };
        c == (Plain { id: 11, pc: 2, l: seq![(n+2) as u64], depth: 5, rest,
            h: p.h.push(seq![]).push(seq![]).push(seq![]), paid: p.paid+9, ..p })
    }),
{
    let n = p.h.len() as int;
    let l = p.l.update(12,n as u64).update(13,(n+1) as u64);
    let h = p.h.push(seq![]).push(seq![]);
    let a = Plain { pc: 7, l, h, paid: p.paid+6, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let rest = Frames::Above { id: 27, pc: 7, x: p.x, l, rest: Box::new(p.rest) };
    let b = Plain { id: 11, pc: 0, l: seq![0u64], depth: 5, rest, ..a };
    assert(a.run(fs,bytes,1) == Turn::Go(b)) by {
        reveal_with_fuel(top,1);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(b.l,a.turn(fs,bytes)->Go_0.l));
    }
    p.follow(fs,bytes,a,Turn::Go(b));
    let t = (n+2) as u64;
    let c = Plain { pc: 2, l: seq![t], h: h.push(seq![]), paid: b.paid+3, ..b };
    assert(b.run(fs,bytes,2) == Turn::Go(c)) by {
        reveal_with_fuel(Plain::run,3);
        assert(ext_equal(b.l.update(0,t),c.l));
    }
    p.follow(fs,bytes,b,Turn::Go(c));
    c
}

/// Stop just before the first loop test. Neither of the two empty buffers
/// is the syntax table, and their handles cannot refer to any older word.
#[verifier::spinoff_prover]
pub(super) proof fn syntax_setup(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires syntax_code(fs,bytes), p.id == 27, p.pc == 3, p.l.len() == 30, p.depth == 4,
        p.x == Words::Empty, 0 < p.h.len(), p.h.len()+11 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)),
        q == (Plain { pc: 9, l: p.l.update(12,p.h.len() as u64).update(13,(p.h.len()+1) as u64)
            .update(14,(p.h.len()+2) as u64), h: q.h, used: p.used+35, paid: p.paid+51, ..p }),
        q.h.len() == p.h.len()+11, q.h[p.h.len() as int] == seq![], q.h[p.h.len() as int+1] == seq![],
        forall |k:int| 0 <= k < p.h.len() ==> #[trigger] q.h[k] == p.h[k],
        named_at(q.h,(p.h.len()+2) as u64,syntax_words()),
        forall |j:int| 0 <= j < 8 ==> (#[trigger] q.h[p.h.len() as int+2][j]) == p.h.len()+3+j
            && q.h[p.h.len() as int+3+j] == cells(syntax_words()[j]),
{
    let n = p.h.len() as int;
    let l = p.l.update(12,n as u64).update(13,(n+1) as u64);
    let h = p.h.push(seq![]).push(seq![]);
    let t = (n+2) as u64;
    let c = syntax_enter(fs,bytes,p);
    let d = syntax_fill(fs,bytes,h,c,0);
    p.follow(fs,bytes,c,Turn::Go(d));
    syntax_size();
    let q = Plain { pc: 9, l: l.update(14,t), h: d.h, paid: p.paid+51, used: p.used+35, ..p };
    assert(d.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    p.follow(fs,bytes,d,Turn::Go(q));
    assert forall |k:int| 0 <= k < n implies #[trigger] q.h[k] == p.h[k] by {
        assert(d.h[k] == h[k]);
    }
    assert(d.h[n] == h[n] && d.h[n+1] == h[n+1]);
    assert(q.h[n] == seq![] && q.h[n+1] == seq![]);
    assert(d.h.len() == n+11 && d.h[n+2].len() == 8);
    assert forall |j:int| 0 <= j < 8 implies (#[trigger] q.h[n+2][j]) == n+3+j
        && q.h[n+3+j] == cells(syntax_words()[j]) by {
        assert(d.h[h.len() as int][j] == n+3+j);
    }
    assert forall |j:int| 0 <= j < syntax_words().len() implies held(q.h,#[trigger] q.h[t as int][j])
        && q.h[q.h[t as int][j] as int] == cells(syntax_words()[j]) by {
        assert(q.h[n+2][j] == n+3+j);
    }
    assert(named_at(q.h,t,syntax_words()));
    q
}
}

verus! {
pub(super) open spec fn read_head_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 44 < c.len()
    &&& at_error_site(fs,bytes) && super::neg_code(fs,0) && native_token_code(fs)
    &&& c[9].kind == Kind::Loop && c[10].kind == Kind::Local(Local::Get(6))
    &&& c[11].kind == Kind::Local(Local::Get(5))
    &&& c[12].kind == Kind::Op(13) && c[13].kind == Kind::Op(10) && c[14].kind == Kind::If(17)
    &&& c[17].kind == Kind::Local(Local::Get(5)) && c[18].kind == Kind::Local(Local::Get(6))
    &&& c[19].kind == Kind::Op(14) && c[20].kind == Kind::Call(8)
    &&& c[21].kind == Kind::Local(Local::Set(16))
    &&& c[22].kind == Kind::Local(Local::Get(5)) && c[23].kind == Kind::Local(Local::Get(6))
    &&& c[24].kind == Kind::Local(Local::Push(1)) && c[25].kind == Kind::Op(0)
    &&& c[26].kind == Kind::Op(14) && column_text(c[27].kind,bytes,seq![102u8,110])
    &&& c[28].kind == Kind::Op(20) && c[29].kind == Kind::Call(0) && c[30].kind == Kind::If(34)
    &&& c[34].kind == Kind::Local(Local::Get(5)) && c[35].kind == Kind::Local(Local::Get(6))
    &&& c[36].kind == Kind::Local(Local::Push(3)) && c[37].kind == Kind::Op(0)
    &&& c[38].kind == Kind::Call(26) && c[39].kind == Kind::Local(Local::Set(8))
    &&& c[40].kind == Kind::Local(Local::Get(6)) && c[41].kind == Kind::Local(Local::Push(4))
    &&& c[42].kind == Kind::Op(0) && c[43].kind == Kind::Local(Local::Set(6))
}

/// The first table entry is a byte position. Its partner and the next
/// word are buffer numbers. No program step uses the second position here.
pub(super) open spec fn first_table(h: Seq<Seq<u64>>, t: u64) -> bool {
    let a = h[t as int];
    &&& held(h,t) && 4 <= a.len() <= u64::MAX && a[0] == 1 && a[2] == 4
    &&& held(h,a[1]) && h[a[1] as int] == cells(seq![102u8,110])
    &&& held(h,a[3]) && h[a[3] as int] == cells(seq![110u8,111,116])
}

pub(super) open spec fn diagnostic() -> Seq<u64> {
    cells(error_prefix()+crate::business_render::decimal(1))
}
}

verus! {
/// Read the actual slots from the first two lexical spans. Replacing
/// the second handle by one with equal text does not preserve this fact.
proof fn header_table(p: Plain, q: Plain, s: Seq<u8>)
    requires tokens_ready(p,q,s), 0 < p.h.len(), row_alphabet(s), declaration_head(s),
    ensures first_table(q.h,q.l[5]), q.h[q.l[5] as int][3] == p.h.len()+2,
{
    first_spans(s);
    let a = native_spans(s,0);
    let t = p.h.len() as int;
    assert(lex_pair(q.h,t,s,0,t+1,a[0]));
    assert(lex_pair(q.h,t,s,2,t+2,a[1]));
}

pub(super) open spec fn declaration_ready(p: Plain, q: Plain) -> bool {
    let n = p.h.len() as int;
    let l = p.l.update(12,n as u64).update(13,(n+1) as u64).update(14,(n+2) as u64);
    let t = p.l[5] as int;
    &&& q == (Plain { pc: 44, l: l.update(16,(n+11) as u64).update(8,p.h[t][3]).update(6,4),
        h: q.h, paid: p.paid+142, used: p.used+61, ..p })
    &&& q.h.len() == n+13 && q.h[n] == seq![] && q.h[n+1] == seq![]
    &&& named_at(q.h,(n+2) as u64,syntax_words())
    &&& q.h[n+11] == diagnostic() && q.h[n+12] == cells(seq![102u8,110])
    &&& q.l.len() == 30 && q.l[6] == 4 && q.l[8] == p.h[t][3]
    &&& q.h[q.l[8] as int] == cells(seq![110u8,111,116])
    &&& forall |k:int| 0 <= k < n ==> #[trigger] q.h[k] == p.h[k]
}

#[verifier::spinoff_prover]
proof fn header_read(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires syntax_code(fs,bytes), read_head_code(fs,bytes),
        p.id == 27, p.pc == 3, p.l.len() == 30, p.l[6] == 0, p.depth == 4,
        p.x == Words::Empty, first_table(p.h,p.l[5]), p.h.len()+13 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), declaration_ready(p,q),
{
    let n = p.h.len() as int;
    let t = p.l[5] as int;
    let a = syntax_setup(fs,bytes,p);
    assert(a.h[t] == p.h[t]);
    assert(a.h[p.h[t][1] as int] == p.h[p.h[t][1] as int]);
    assert(a.h[p.h[t][3] as int] == p.h[p.h[t][3] as int]);
    let b = Plain { pc:17, paid:a.paid+11, ..a };
    assert(a.run(fs,bytes,6) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,7); }
    let q = declaration_read(fs,bytes,b,1,p.h[t][3]);
    assert(read_diag(1).len() == 24);
    a.chain(fs,bytes,6,b,49);
    p.follow(fs,bytes,a,Turn::Go(q));
    assert forall |k:int| 0 <= k < n implies #[trigger] q.h[k] == p.h[k] by {
        assert(a.h[k] == p.h[k]);
    }
    assert forall |k:int| 0 <= k < syntax_words().len() implies held(q.h,#[trigger] q.h[n+2][k])
        && q.h[q.h[n+2][k] as int] == cells(syntax_words()[k]) by {
        assert(q.h[n+2][k] == a.h[n+2][k]);
        assert(held(a.h,a.h[n+2][k]));
    }
    assert(q.h[p.h[t][3] as int] == p.h[p.h[t][3] as int]);
    q
}
}

verus! {
/// The declaration only extends the heap. Keep the original word handles and
/// the actual read price separate from the witness for the whole execution.
#[verifier::spinoff_prover]
proof fn ordinary_declaration_read(fs: Seq<Function>, bytes: Seq<u8>, a: Plain, b: Plain,
    source: Seq<u8>) -> (q: Plain)
    requires syntax_code(fs,bytes), read_head_code(fs,bytes),
        tokens_ready(a,b,source), row_alphabet(source), declaration_head(source),
        0 < a.h.len(), a.l.len() == 30, a.l[6] == 0,
        b.id == 27, b.depth == 4, a.x == Words::Empty,
        42 < b.h.len(), b.h.len()+13 <= u64::MAX, a.l[0] < a.h.len(),
        named_at(b.h,7,names()),
    ensures b.leads(fs,bytes,Turn::Go(q)), declaration_ready(b,q),
        q.id == b.id, q.pc == 44, q.depth == b.depth, q.x == Words::Empty,
        q.l[0] == b.l[0], q.l[1] == b.l[1], q.l[5] == b.l[5], q.l[8] == a.h.len()+2,
        first_table(q.h,q.l[5]), named_at(q.h,7,names()),
        q.h[q.l[0] as int] == b.h[b.l[0] as int], q.h[41] == b.h[41], q.h[42] == b.h[42],
        q.h[1] == b.h[1], q.h[2] == b.h[2], q.h[4] == b.h[4], q.h[5] == b.h[5],
        q.paid == b.paid+142, q.used == b.used+61, q.h.len() == b.h.len()+13,
{
    hide(syntax_code);
    hide(read_head_code);
    hide(named_at);
    header_table(a,b,source);
    let q = header_read(fs,bytes,b);
    assert(q.paid == b.paid+142);
    let t = b.l[5] as int;
    assert(q.h[t] == b.h[t]);
    assert(q.h[b.h[t][1] as int] == b.h[b.h[t][1] as int]);
    assert(q.h[b.h[t][3] as int] == b.h[b.h[t][3] as int]);
    preserved_names(b.h,q.h,7,names());
    q
}

/// Same prepared execution through the first name load. The bytes
/// constrain the embedded template, not the business program s.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_declaration(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, Plain, nat, Plain, nat, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
        declaration_head(source+wrapper), syntax_code(fs,bytes), read_head_code(fs,bytes),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        native_ready(fs,r.1,r.2,source,wrapper,header),
        42 < r.1.h.len(), r.1.h[41].len() == 0, named_at(r.1.h,7,names()),
        r.2.run(fs,bytes,r.3) == Turn::Go(r.4), tokens_ready(r.2,r.4,source+wrapper),
        r.4.run(fs,bytes,r.5) == Turn::Go(r.6), declaration_ready(r.4,r.6),
        r.6.id == 27, r.6.pc == 44, r.6.depth == 4, r.6.x == Words::Empty,
        r.6.l[0] == r.1.h.len()+28, r.6.l[1] == 41, r.6.l[5] == r.2.h.len(),
        r.6.l[8] == r.2.h.len()+2, first_table(r.6.h,r.6.l[5]),
        r.6.h[r.6.l[0] as int] == cells(source+wrapper), r.6.h[41] == cells(header).push(10),
        r.6.paid <= 272_231_651, r.6.used <= 4_167_557+table.len(), r.6.h.len() <= 595_133,
        within(500_000_000,r.6), r.6.h[1] == cells(s), r.6.h[2] == cells(table),
        r.6.h[4].len() == 0, r.6.h[5].len() == 0, named_at(r.6.h,7,names()),
        bound_rows(s,r.6.h[42],nodes,obs,views),
        surely(fs,bytes,500_000_000,v[8],r.0+373+r.3+r.5,Turn::Go(r.6)),
        exists |p: Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+373) == Turn::Go(r.2)
            && p.run(fs,bytes,r.0+373+r.3) == Turn::Go(r.4)
            && p.run(fs,bytes,r.0+373+r.3+r.5) == Turn::Go(r.6),
{
    hide(mode_block);
    hide(loaded);
    hide(legal_source);
    hide(lexical_code);
    hide(read_head_code);
    hide(syntax_code);
    hide(tokens_ready);
    hide(declaration_ready);
    hide(first_table);
    hide(named_at);
    hide(entries);
    hide(poised);
    hide(Plain::run);
    hide(surely);
    let (k,m,a,ns,b) = ordinary_tokens(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,
        render,parent,pc,nodes,obs,views,source,wrapper,header);
    let q = ordinary_declaration_read(fs,bytes,a,b,source+wrapper);
    let n = choose |n:nat| #[trigger] b.run(fs,bytes,n) == Turn::Go(q);
    let p = choose |p: Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(m)
        && p.run(fs,bytes,k+373) == Turn::Go(a)
        && p.run(fs,bytes,k+373+ns) == Turn::Go(b);
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,q));
    p.chain(fs,bytes,k+373+ns,b,n);
    carry(fs,bytes,500_000_000,v[8],p,Turn::Go(q),k+373+ns+n);
    (k,m,a,ns,b,n,q)
}
}

verus! {
/// Both reserved-word checks have the same sequence of instructions.
/// At the first call the list is the machine's own instruction table.
pub(super) open spec fn reserved_site(c: Seq<Instruction>, start: int, slot: usize, w: Parser) -> bool {
    &&& c[start].kind == Kind::Local(Local::Get(slot))
    &&& c[start+1].kind == Kind::Local(Local::Get(0))
    &&& c[start+2].kind == Kind::Call(6)
    &&& c[start+3].kind == Kind::Local(Local::Get(slot))
    &&& c[start+4].kind == Kind::Op(13) && c[start+5].kind == Kind::Op(10)
    &&& c[start+6].kind == Kind::Call(w.neg) && c[start+7].kind == Kind::If((start+11) as usize)
}

pub(super) open spec fn identifier_head(fs: Seq<Function>, w: Parser) -> bool {
    let c = fs[12].code@;
    &&& 12 < fs.len() && fs[12].args == 3 && fs[12].slots == 5 && c.len() == 78
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Op(13)
    &&& c[2].kind == Kind::Local(Local::Push(0)) && c[3].kind == Kind::Op(10)
    &&& c[4].kind == Kind::If(8)
    &&& c[8].kind == Kind::Local(Local::Get(0)) && c[9].kind == Kind::Local(Local::Push(0))
    &&& c[10].kind == Kind::Op(14) && c[11].kind == Kind::Local(Local::Push(97))
    &&& c[12].kind == Kind::Local(Local::Push(122)) && c[13].kind == Kind::Call(w.between)
    &&& c[14].kind == Kind::Call(w.neg) && c[15].kind == Kind::If(19)
    &&& reserved_site(c,19,1,w) && reserved_site(c,30,2,w)
}

#[verifier::spinoff_prover]
proof fn initial_letter(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain)
    requires helper_code(fs,bytes,w), w.neg == 0, w.between == 1, identifier_head(fs,w),
        p.id == 12, p.depth == 5, p.pc == 0, p.l.len() == 5, p.x == Words::Empty,
        held(p.h,p.l[0]), 0 < p.h[p.l[0] as int].len() <= u64::MAX,
        97 <= p.h[p.l[0] as int][0] <= 122,
    ensures p.leads(fs,bytes,Turn::Go(Plain { pc: 19, paid: p.paid+59, ..p })),
        p.run(fs,bytes,35) == Turn::Go(Plain { pc: 19, paid: p.paid+59, ..p }),
{
    let e = Words::Empty;
    let u = p.h[p.l[0] as int][0];
    let a = Plain { pc: 8, paid: p.paid+10, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let b = Plain { pc: 13, x: Words::Put(122,Box::new(Words::Put(97,Box::new(Words::Put(u,Box::new(e)))))),
        paid: a.paid+8, ..a };
    assert(a.run(fs,bytes,5) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,6); }
    between_call(fs,bytes,w,b,e,u,97,122);
    let c = gave(b,1,e,b.paid+33);
    neg_call(fs,bytes,w,c,e,1);
    let d = gave(c,0,e,c.paid+7);
    let q = Plain { pc: 19, paid: p.paid+59, ..p };
    one_step(fs,bytes,d,q);
    assert(d.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    c.chain(fs,bytes,5,d,1);
    b.chain(fs,bytes,19,c,6);
    a.chain(fs,bytes,5,b,25);
    p.chain(fs,bytes,5,a,30);
    c.follow(fs,bytes,d,Turn::Go(q));
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
}
}

verus! {
/// The miss path of find tests the length before reading a handle.
pub(super) open spec fn find_code(fs: Seq<Function>) -> bool {
    let c = fs[6].code@;
    &&& 6 < fs.len() && fs[6].args == 2 && fs[6].slots == 3 && c.len() == 24
    &&& c[0].kind == Kind::Loop && c[1].kind == Kind::Local(Local::Get(2))
    &&& c[2].kind == Kind::Local(Local::Get(0)) && c[3].kind == Kind::Op(13)
    &&& c[4].kind == Kind::Op(10) && c[5].kind == Kind::If(8) && c[6].kind == Kind::Break(22)
    &&& c[8].kind == Kind::Local(Local::Get(0)) && c[9].kind == Kind::Local(Local::Get(2))
    &&& c[10].kind == Kind::Op(14) && c[11].kind == Kind::Local(Local::Get(1))
    &&& c[12].kind == Kind::Op(20) && c[13].kind == Kind::If(17)
    &&& c[17].kind == Kind::Local(Local::Get(2)) && c[18].kind == Kind::Local(Local::Push(1))
    &&& c[19].kind == Kind::Op(0) && c[20].kind == Kind::Local(Local::Set(2))
    &&& c[21].kind == Kind::End(Some(0))
    &&& c[22].kind == Kind::Local(Local::Get(2)) && c[23].kind == Kind::Finish
}

/// Two distinct handles can still hold equal words.
pub(super) open spec fn absent(h: Seq<Seq<u64>>, list: u64, word: u64) -> bool {
    let a = h[list as int];
    &&& held(h,list) && held(h,word) && a.len() <= u64::MAX
    &&& forall |i: int| 0 <= i < a.len() ==> held(h,#[trigger] a[i])
        && h[a[i] as int] != h[word as int]
}

/// The length test skips the read when the cursor reaches the end.
proof fn find_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, list: u64, word: u64, i: int) -> (a: Plain)
    requires find_code(fs), held(p.h,list), p.h[list as int].len() <= u64::MAX,
        p.id == 6, p.pc == 0, p.x == Words::Empty,
        p.l == seq![list,word,i as u64], 0 <= i <= p.h[list as int].len(),
    ensures p.run(fs,bytes,if i == p.h[list as int].len() { 7 } else { 6 }) == Turn::Go(a),
        p.leads(fs,bytes,Turn::Go(a)),
        a == (Plain { pc: if i == p.h[list as int].len() { 22 } else { 8 }, paid: p.paid+11, ..p }),
{
    let done = i == p.h[list as int].len();
    let a = Plain { pc: if done { 22 } else { 8 }, paid: p.paid+11, ..p };
    assert(p.run(fs,bytes,if done { 7 } else { 6 }) == Turn::Go(a)) by {
        reveal_with_fuel(Plain::run,8);
    }
    a
}

proof fn find_next(fs: Seq<Function>, bytes: Seq<u8>, a: Plain, list: u64, word: u64, i: int) -> (c: Plain)
    requires find_code(fs), held(a.h,list), held(a.h,word), a.h[list as int].len() <= u64::MAX,
        a.id == 6, a.pc == 8, a.x == Words::Empty,
        a.l == seq![list,word,i as u64], 0 <= i < a.h[list as int].len(),
        held(a.h,a.h[list as int][i]), a.h[a.h[list as int][i] as int] != a.h[word as int],
    ensures a.run(fs,bytes,11) == Turn::Go(c), a.leads(fs,bytes,Turn::Go(c)),
        c == (Plain { pc: 0, l: seq![list,word,(i+1) as u64], paid: a.paid+19, ..a }),
{
    let b = Plain { pc: 17, paid: a.paid+12, ..a };
    assert(a.run(fs,bytes,6) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,7); }
    let c = Plain { pc: 0, l: seq![list,word,(i+1) as u64], paid: b.paid+7, ..a };
    assert(b.run(fs,bytes,5) == Turn::Go(c)) by {
        assert(ext_equal(b.l.update(2,(i+1) as u64),c.l));
        reveal_with_fuel(Plain::run,6);
    }
    a.chain(fs,bytes,6,b,5);
    a.follow(fs,bytes,b,Turn::Go(c));
    c
}

proof fn find_scan(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, list: u64, word: u64, i: int)
    -> (q: Plain)
    requires find_code(fs), absent(p.h,list,word), p.id == 6, p.pc == 0, p.x == Words::Empty,
        p.l == seq![list,word,i as u64], 0 <= i <= p.h[list as int].len(),
    ensures p.run(fs,bytes,(17*(p.h[list as int].len()-i)+7) as nat) == Turn::Go(q),
        p.leads(fs,bytes,Turn::Go(q)), ({
        let n = p.h[list as int].len();
        q == (Plain { pc: 22, l: seq![list,word,n as u64], paid: p.paid+30*(n-i)+11, ..p })
    }),
    decreases p.h[list as int].len()-i,
{
    let a = find_test(fs,bytes,p,list,word,i);
    if i == p.h[list as int].len() { return a; }
    let c = find_next(fs,bytes,a,list,word,i);
    p.chain(fs,bytes,6,a,11);
    p.follow(fs,bytes,a,Turn::Go(c));
    let q = find_scan(fs,bytes,c,list,word,i+1);
    p.chain(fs,bytes,17,c,(17*(p.h[list as int].len()-i-1)+7) as nat);
    p.follow(fs,bytes,c,Turn::Go(q));
    q
}

/// Both searches enter the same two-argument call before selecting a scan.
#[verifier::spinoff_prover]
proof fn find_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, list: u64, word: u64)
    -> (a: Plain)
    requires calls(fs,p,6), find_code(fs),
        p.x == Words::Put(word,Box::new(Words::Put(list,Box::new(Words::Empty)))),
    ensures p.run(fs,bytes,1) == Turn::Go(a),
        a == (Plain { id: 6, pc: 0, l: seq![list,word,0u64], x: Words::Empty, depth: p.depth+1,
            rest: Frames::Above { id: p.id, pc: p.pc, x: Words::Empty, l: p.l, rest: Box::new(p.rest) },
            paid: p.paid+2, ..p }),
{
    let e = Words::Empty;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 6, pc: 0, l: seq![list,word,0u64], x: e, depth: p.depth+1, rest,
        paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by {
        reveal_with_fuel(top,3);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(a.l,p.turn(fs,bytes)->Go_0.l));
    }
    a
}

/// The final loop test is paid even for an empty list.
pub(super) proof fn find_call(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, list: u64, word: u64)
    requires calls(fs,p,6), find_code(fs), absent(p.h,list,word),
        p.x == Words::Put(word,Box::new(Words::Put(list,Box::new(Words::Empty)))),
    ensures p.run(fs,bytes,17*p.h[list as int].len()+10) == Turn::Go(
        gave(p,p.h[list as int].len() as u64,Words::Empty,p.paid+14+30*p.h[list as int].len())),
        p.leads(fs,bytes,Turn::Go(gave(p,p.h[list as int].len() as u64,Words::Empty,
        p.paid+14+30*p.h[list as int].len()))),
{
    let e = Words::Empty;
    let a = find_enter(fs,bytes,p,list,word);
    let b = find_scan(fs,bytes,a,list,word,0);
    let q = gave(p,p.h[list as int].len() as u64,e,b.paid+1);
    assert(b.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    a.chain(fs,bytes,17*p.h[list as int].len()+7,b,2);
    p.chain(fs,bytes,1,a,17*p.h[list as int].len()+9);
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
}
}

verus! {
/// The first-character rule is checked separately before the two lookups.
/// The loop accepts these three classes at every position it visits.
pub(super) open spec fn valid_chars(s: Seq<u64>) -> bool {
    forall |j: int| 0 <= j < s.len() ==> 97 <= (#[trigger] s[j]) <= 122 || 48 <= s[j] <= 57 || s[j] == 95
}

pub(super) open spec fn chars_range(c: Seq<Instruction>, pc: int, w: Parser, a: u64, b: u64) -> bool {
    &&& c[pc].kind == Kind::Local(Local::Get(4))
    &&& c[pc+1].kind == Kind::Local(Local::Push(a)) && c[pc+2].kind == Kind::Local(Local::Push(b))
    &&& c[pc+3].kind == Kind::Call(w.between)
}

pub(super) open spec fn chars_code(fs: Seq<Function>, w: Parser) -> bool {
    let c = fs[12].code@;
    &&& 12 < fs.len() && c.len() == 78
    &&& c[41].kind == Kind::Loop && c[42].kind == Kind::Local(Local::Get(3))
    &&& c[43].kind == Kind::Local(Local::Get(0)) && c[44].kind == Kind::Op(13)
    &&& c[45].kind == Kind::Op(10) && c[46].kind == Kind::If(49) && c[47].kind == Kind::Break(76)
    &&& c[49].kind == Kind::Local(Local::Get(0)) && c[50].kind == Kind::Local(Local::Get(3))
    &&& c[51].kind == Kind::Op(14) && c[52].kind == Kind::Local(Local::Set(4))
    &&& chars_range(c,53,w,97,122) && chars_range(c,57,w,48,57)
    &&& c[61].kind == Kind::Op(8) && c[62].kind == Kind::Local(Local::Get(4))
    &&& c[63].kind == Kind::Local(Local::Push(95)) && c[64].kind == Kind::Op(10)
    &&& c[65].kind == Kind::Op(8) && c[66].kind == Kind::Call(w.neg) && c[67].kind == Kind::If(71)
    &&& c[71].kind == Kind::Local(Local::Get(3)) && c[72].kind == Kind::Local(Local::Push(1))
    &&& c[73].kind == Kind::Op(0) && c[74].kind == Kind::Local(Local::Set(3))
    &&& c[75].kind == Kind::End(Some(41)) && c[76].kind == Kind::Local(Local::Push(1))
    &&& c[77].kind == Kind::Finish
}

spec fn chars_frame(p: Plain, s: Seq<u64>, i: int) -> bool {
    &&& p.id == 12 && p.depth == 5 && p.l.len() == 5 && p.x == Words::Empty
    &&& held(p.h,p.l[0]) && p.h[p.l[0] as int] == s && s.len() <= u64::MAX
    &&& p.l[3] == i && 0 <= i <= s.len()
}

proof fn chars_test(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u64>, i: int)
    -> (q: Plain)
    requires chars_code(fs,w), chars_frame(p,s,i), p.pc == 41,
    ensures p.leads(fs,bytes,Turn::Go(q)),
        p.run(fs,bytes,if i == s.len() { 8 } else { 10 }) == Turn::Go(q),
        q == if i == s.len() {
            Plain { pc: 77, x: Words::Put(1,Box::new(Words::Empty)), paid: p.paid+12, ..p }
        } else {
            Plain { pc: 53, l: p.l.update(4,s[i]), paid: p.paid+18, ..p }
        },
{
    let a = Plain { pc: if i == s.len() { 76 } else { 49 }, paid: p.paid+11, ..p };
    assert(p.run(fs,bytes,if i == s.len() { 7 } else { 6 }) == Turn::Go(a)) by {
        reveal_with_fuel(Plain::run,8);
    }
    let q = if i == s.len() {
        gave(a,1,Words::Empty,a.paid+1)
    } else {
        Plain { pc: 53, l: p.l.update(4,s[i]), paid: a.paid+7, ..a }
    };
    assert(a.run(fs,bytes,if i == s.len() { 1 } else { 4 }) == Turn::Go(q)) by {
        reveal_with_fuel(Plain::run,5);
    }
    p.chain(fs,bytes,if i == s.len() { 7 } else { 6 },a,if i == s.len() { 1 } else { 4 });
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

/// Both calls to between run, even if the letter test already succeeded.
proof fn chars_between(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, a: u64, b: u64)
    -> (q: Plain)
    requires helper_code(fs,bytes,w), w.between == 1, p.id == 12, p.depth == 5, p.l.len() == 5,
        p.pc == 53 || p.pc == 57, chars_range(fs[12].code@,p.pc as int,w,a,b),
    ensures p.leads(fs,bytes,Turn::Go(q)),
        p.run(fs,bytes,22) == Turn::Go(q),
        q == (Plain { pc: (p.pc+4) as usize, x: Words::Put(bit(a <= p.l[4] <= b),Box::new(p.x)),
            paid: p.paid+36, ..p }),
{
    let x = Words::Put(b,Box::new(Words::Put(a,Box::new(Words::Put(p.l[4],Box::new(p.x))))));
    let c = Plain { pc: (p.pc+3) as usize, x, paid: p.paid+3, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    between_call(fs,bytes,w,c,p.x,p.l[4],a,b);
    let q = gave(c,bit(a <= p.l[4] <= b),p.x,c.paid+33);
    p.chain(fs,bytes,3,c,19);
    p.follow(fs,bytes,c,Turn::Go(q));
    q
}

/// Reduce the three independently computed character tests before the branch.
proof fn chars_accepted(v: u64)
    requires 97 <= v <= 122 || 48 <= v <= 57 || v == 95,
    ensures (bit(97 <= v <= 122) | bit(48 <= v <= 57) | bit(v == 95)) == 1u64,
{
    assert((0u64 | 0u64) == 0u64 && (0u64 | 1u64) == 1u64
        && (1u64 | 0u64) == 1u64 && (1u64 | 1u64) == 1u64) by (compute);
}

/// The negation returned zero. Skip the failure and advance the cursor
/// exactly once before taking the loop edge.
proof fn chars_advance(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, d: Plain)
    -> (q: Plain)
    requires chars_code(fs,w), d.id == 12, d.pc == 67, d.l.len() == 5, d.l[3] < u64::MAX,
        d.x == Words::Put(0,Box::new(Words::Empty)),
    ensures d.run(fs,bytes,6) == Turn::Go(q),
        q == (Plain { pc: 41, l: d.l.update(3,(d.l[3]+1) as u64), x: Words::Empty,
            paid: d.paid+8, ..d }),
{
    let q = Plain { pc: 41, l: d.l.update(3,(d.l[3]+1) as u64), x: Words::Empty,
        paid: d.paid+8, ..d };
    assert(d.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
    q
}

/// Both range results and the underscore test contribute to the same bit.
#[verifier::spinoff_prover]
proof fn chars_next(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u64>, i: int)
    -> (q: Plain)
    requires helper_code(fs,bytes,w), w.neg == 0, w.between == 1, chars_code(fs,w),
        chars_frame(p,s,i), p.pc == 53, i < s.len(), p.l[4] == s[i], valid_chars(s),
    ensures p.leads(fs,bytes,Turn::Go(q)),
        p.run(fs,bytes,60) == Turn::Go(q),
        q == (Plain { pc: 41, l: p.l.update(3,(i+1) as u64), paid: p.paid+101, ..p }),
{
    let e = Words::Empty;
    let a = chars_between(fs,bytes,w,p,97,122);
    let b = chars_between(fs,bytes,w,a,48,57);
    p.follow(fs,bytes,a,Turn::Go(b));
    let c = Plain { pc: 66, x: Words::Put(1,Box::new(e)), paid: b.paid+14, ..p };
    assert(97 <= s[i] <= 122 || 48 <= s[i] <= 57 || s[i] == 95);
    chars_accepted(s[i]);
    assert(b.run(fs,bytes,5) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,6); }
    p.follow(fs,bytes,b,Turn::Go(c));
    neg_call(fs,bytes,w,c,e,1);
    let d = gave(c,0,e,c.paid+7);
    p.follow(fs,bytes,c,Turn::Go(d));
    let q = chars_advance(fs,bytes,w,d);
    c.chain(fs,bytes,5,d,6);
    b.chain(fs,bytes,5,c,11);
    a.chain(fs,bytes,22,b,16);
    p.chain(fs,bytes,22,a,38);
    p.follow(fs,bytes,d,Turn::Go(q));
    q
}

/// Each accepted byte costs 18 to test and read, 72 for the two ranges,
/// 22 for the remaining predicate and branch, and 7 to advance the cursor.
proof fn chars_scan(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u64>, i: int)
    -> (q: Plain)
    requires helper_code(fs,bytes,w), w.neg == 0, w.between == 1, chars_code(fs,w),
        chars_frame(p,s,i), p.pc == 41, valid_chars(s),
    ensures p.leads(fs,bytes,Turn::Go(q)),
        p.run(fs,bytes,(70*(s.len()-i)+8) as nat) == Turn::Go(q),
        q == (Plain { pc: 77, x: Words::Put(1,Box::new(Words::Empty)),
            l: q.l, paid: p.paid+119*(s.len()-i)+12, ..p }),
        q.l.len() == 5, q.l[0] == p.l[0], q.l[1] == p.l[1], q.l[2] == p.l[2], q.l[3] == s.len(),
        q.l[4] == if i == s.len() { p.l[4] } else { s.last() },
    decreases s.len()-i,
{
    let a = chars_test(fs,bytes,w,p,s,i);
    if i == s.len() {
        a
    } else {
        let b = chars_next(fs,bytes,w,a,s,i);
        p.follow(fs,bytes,a,Turn::Go(b));
        let q = chars_scan(fs,bytes,w,b,s,i+1);
        p.chain(fs,bytes,10,a,60);
        p.chain(fs,bytes,70,b,(70*(s.len()-i-1)+8) as nat);
        p.follow(fs,bytes,b,Turn::Go(q));
        q
    }
}

pub(super) proof fn chars_end(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs,bytes,w), w.neg == 0, w.between == 1, chars_code(fs,w),
        p.id == 12, p.pc == 41, p.x == Words::Empty, p.l.len() == 5, p.l[3] == 0, p.depth == 5,
        held(p.h,p.l[0]), p.h[p.l[0] as int].len() <= u64::MAX, valid_chars(p.h[p.l[0] as int]),
    ensures p.run(fs,bytes,70*p.h[p.l[0] as int].len()+8) == Turn::Go(q),
        p.leads(fs,bytes,Turn::Go(q)), ({
        let s = p.h[p.l[0] as int];
        &&& q == (Plain { pc: 77, x: Words::Put(1,Box::new(Words::Empty)),
            l: q.l, paid: p.paid+119*s.len()+12, ..p })
        &&& q.l.len() == 5 && q.l[0] == p.l[0] && q.l[1] == p.l[1] && q.l[2] == p.l[2]
        &&& q.l[3] == s.len() && q.l[4] == if s.len() == 0 { p.l[4] } else { s.last() }
    }),
{
    chars_scan(fs,bytes,w,p,p.h[p.l[0] as int],0)
}
}

verus! {
/// Read the list and word from the caller. The value returned by find
/// is compared with the length of that same list.
#[verifier::spinoff_prover]
proof fn reserved_clear(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, slot: usize)
    -> (q: Plain)
    requires helper_code(fs,bytes,w), w.neg == 0, find_code(fs),
        p.id == 12, p.depth == 5, p.x == Words::Empty, p.l.len() == 5, slot < 5,
        p.pc == 19 || p.pc == 30, reserved_site(fs[12].code@,p.pc as int,slot,w),
        absent(p.h,p.l[slot as int],p.l[0]),
    ensures p.run(fs,bytes,21+17*p.h[p.l[slot as int] as int].len()) == Turn::Go(q),
        p.leads(fs,bytes,Turn::Go(q)), q == (Plain { pc: (p.pc+11) as usize,
        paid: p.paid+32+30*p.h[p.l[slot as int] as int].len(), ..p }),
{
    let e = Words::Empty;
    let word = p.l[0];
    let list = p.l[slot as int];
    let n = p.h[list as int].len();
    let x = Words::Put(word,Box::new(Words::Put(list,Box::new(e))));
    let a = Plain { pc: (p.pc+2) as usize, x, paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    find_call(fs,bytes,a,list,word);
    let b = gave(a,n as u64,e,a.paid+14+30*n);
    let c = Plain { pc: (p.pc+6) as usize, x: Words::Put(1,Box::new(e)), paid: b.paid+8, ..p };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    neg_call(fs,bytes,w,c,e,1);
    let d = gave(c,0,e,c.paid+7);
    let q = Plain { pc: (p.pc+11) as usize, paid: p.paid+32+30*n, ..p };
    one_step(fs,bytes,d,q);
    assert(d.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    c.chain(fs,bytes,5,d,1);
    b.chain(fs,bytes,3,c,6);
    a.chain(fs,bytes,10+17*n,b,9);
    p.chain(fs,bytes,2,a,19+17*n);
    c.follow(fs,bytes,d,Turn::Go(q));
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

pub(super) open spec fn identifier_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& helper_code(fs,bytes,w) && w.neg == 0 && w.between == 1
    &&& identifier_head(fs,w) && find_code(fs) && chars_code(fs,w)
}

pub(super) open spec fn valid_identifier(h: Seq<Seq<u64>>, word: u64, ins: u64, syntax: u64) -> bool {
    let s = h[word as int];
    &&& held(h,word) && 0 < s.len() <= u64::MAX && 97 <= s[0] <= 122 && valid_chars(s)
    &&& absent(h,ins,word) && absent(h,syntax,word)
}

pub(super) open spec fn identifier_ticks(h: Seq<Seq<u64>>, word: u64, ins: u64, syntax: u64) -> int {
    138int + 119*h[word as int].len() + 30*(h[ins as int].len()+h[syntax as int].len())
}

pub(super) open spec fn identifier_steps(h: Seq<Seq<u64>>, word: u64, ins: u64, syntax: u64) -> nat {
    87 + 70*h[word as int].len() + 17*(h[ins as int].len()+h[syntax as int].len())
}

#[verifier::spinoff_prover]
pub(super) proof fn identifier_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    word: u64, ins: u64, syntax: u64)
    requires identifier_code(fs,bytes,w), calls(fs,p,12), p.depth == 4,
        p.x == Words::Put(syntax,Box::new(Words::Put(ins,Box::new(Words::Put(word,Box::new(Words::Empty)))))),
        valid_identifier(p.h,word,ins,syntax),
    ensures p.leads(fs,bytes,Turn::Go(gave(p,1,Words::Empty,p.paid+identifier_ticks(p.h,word,ins,syntax)))),
        p.run(fs,bytes,identifier_steps(p.h,word,ins,syntax)) ==
            Turn::Go(gave(p,1,Words::Empty,p.paid+identifier_ticks(p.h,word,ins,syntax))),
{
    let e = Words::Empty;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 12, pc: 0, depth: 5, l: seq![word,ins,syntax,0u64,0u64],
        x: e, rest, paid: p.paid+3, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by {
        reveal_with_fuel(top,4);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(a.l,p.turn(fs,bytes)->Go_0.l));
    }
    initial_letter(fs,bytes,w,a);
    let b = Plain { pc: 19, paid: a.paid+59, ..a };
    let c = reserved_clear(fs,bytes,w,b,1);
    let d = reserved_clear(fs,bytes,w,c,2);
    let f = chars_end(fs,bytes,w,d);
    let q = gave(p,1,e,p.paid+identifier_ticks(p.h,word,ins,syntax));
    one_step(fs,bytes,f,q);
    let x = 21+17*p.h[ins as int].len();
    let y = 21+17*p.h[syntax as int].len();
    let z = 8+70*p.h[word as int].len();
    assert(f.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    d.chain(fs,bytes,z,f,1);
    c.chain(fs,bytes,y,d,z+1);
    b.chain(fs,bytes,x,c,y+z+1);
    a.chain(fs,bytes,35,b,x+y+z+1);
    p.chain(fs,bytes,1,a,x+y+z+36);
    // The exact run already witnesses reachability.
    assert(p.run(fs,bytes,identifier_steps(p.h,word,ins,syntax)) == Turn::Go(q));
    assert(p.leads(fs,bytes,Turn::Go(q)));
}
}

verus! {
/// Arithmetic names differ in their first byte. The other three
/// machine names have lengths 4, 11 and 8, all distinct from 3.
proof fn other_instruction(i: int)
    requires 0 <= i < 15,
    ensures rule_name(i).len() != 3 || rule_name(i)[0] != 110,
{
    if i < 12 { rule_width(i); }
}

/// The handles come from the two original tables. Compare their contents
/// with the word read by the cursor, even when a handle is shared.
#[verifier::spinoff_prover]
proof fn first_identifier(h: Seq<Seq<u64>>, word: u64, ins: u64, syntax: u64)
    requires held(h,word), h[word as int] == cells(seq![110u8,111,116]),
        entries(h,ins as int,15), named_at(h,syntax,syntax_words()),
    ensures valid_identifier(h,word,ins,syntax), identifier_ticks(h,word,ins,syntax) == 1185,
{
    let s = h[word as int];
    let a = h[ins as int];
    let b = h[syntax as int];
    assert(s[0] == 110 && s[1] == 111 && s[2] == 116);
    assert forall |j:int| 0 <= j < s.len() implies 97 <= (#[trigger] s[j]) <= 122 by {
        assert(j == 0 || j == 1 || j == 2);
    }
    assert forall |j:int| 0 <= j < a.len() implies held(h,#[trigger] a[j]) && h[a[j] as int] != s by {
        assert(entry_at(h,ins as int,j));
        other_instruction(j);
        if rule_name(j).len() == 3 { assert(h[a[j] as int][0] == rule_name(j)[0]); }
    }
    assert forall |j:int| 0 <= j < b.len() implies held(h,#[trigger] b[j]) && h[b[j] as int] != s by {
        assert(syntax_words()[j].len() > 0 && syntax_words()[j][0] != 110);
        assert(h[b[j] as int][0] == syntax_words()[j][0]);
    }
}

}

verus! {
/// Validate the name, check it against functions already emitted, then
/// prepare the variables and first-argument flag.
pub(super) open spec fn vars_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && c.len() > 68
    &&& c[44].kind == Kind::Local(Local::Get(8)) && c[45].kind == Kind::Local(Local::Get(3))
    &&& c[46].kind == Kind::Local(Local::Get(14)) && c[47].kind == Kind::Call(12)
    &&& c[48].kind == Kind::Call(0) && c[49].kind == Kind::If(53)
    &&& c[53].kind == Kind::Local(Local::Get(12)) && c[54].kind == Kind::Local(Local::Get(8))
    &&& c[55].kind == Kind::Call(6) && c[56].kind == Kind::Local(Local::Get(12))
    &&& c[57].kind == Kind::Op(13) && c[58].kind == Kind::Op(10)
    &&& c[59].kind == Kind::Call(0) && c[60].kind == Kind::If(64)
    &&& c[64].kind == Kind::Op(12) && c[65].kind == Kind::Local(Local::Set(10))
    &&& c[66].kind == Kind::Local(Local::Push(1)) && c[67].kind == Kind::Local(Local::Set(11))
    &&& c[68].kind == Kind::Loop
}

#[verifier::spinoff_prover]
proof fn accept_name(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires identifier_code(fs,bytes,w), vars_code(fs),
        p.id == 27, p.pc == 44, p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        valid_identifier(p.h,p.l[8],p.l[3],p.l[14]),
    ensures p.run(fs,bytes,9+identifier_steps(p.h,p.l[8],p.l[3],p.l[14])) == Turn::Go(q),
        p.leads(fs,bytes,Turn::Go(q)), q == (Plain { pc: 53,
        paid: p.paid+11+identifier_ticks(p.h,p.l[8],p.l[3],p.l[14]), ..p }),
{
    let e = Words::Empty;
    let x = Words::Put(p.l[14],Box::new(Words::Put(p.l[3],Box::new(Words::Put(p.l[8],Box::new(e))))));
    let a = Plain { pc: 47, x, paid: p.paid+3, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    identifier_call(fs,bytes,w,a,p.l[8],p.l[3],p.l[14]);
    let b = gave(a,1,e,a.paid+identifier_ticks(p.h,p.l[8],p.l[3],p.l[14]));
    neg_call(fs,bytes,w,b,e,1);
    let c = gave(b,0,e,b.paid+7);
    let q = Plain { pc: 53, paid: c.paid+1, ..p };
    one_step(fs,bytes,c,q);
    let moves = identifier_steps(p.h,p.l[8],p.l[3],p.l[14]);
    assert(c.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    b.chain(fs,bytes,5,c,1);
    a.chain(fs,bytes,moves,b,6);
    p.chain(fs,bytes,3,a,moves+6);
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

pub(super) open spec fn vars_ready(p: Plain, q: Plain) -> bool {
    q == (Plain { pc: 68, l: p.l.update(10,p.h.len() as u64).update(11,1), h: p.h.push(seq![]),
        paid: p.paid+1233, ..p })
}

/// The duplicate-name check returned false. Allocate a fresh variable table.
proof fn vars_allocate(fs: Seq<Function>, bytes: Seq<u8>, f: Plain) -> (q: Plain)
    requires vars_code(fs), f.id == 27, f.pc == 60, f.l.len() == 30,
        f.x == Words::Put(0,Box::new(Words::Empty)), f.h.len() < u64::MAX,
    ensures f.run(fs,bytes,5) == Turn::Go(q),
        q == (Plain { pc: 68, l: f.l.update(10,f.h.len() as u64).update(11,1),
            x: Words::Empty, h: f.h.push(seq![]), paid: f.paid+6, ..f }),
{
    let q = Plain { pc: 68, l: f.l.update(10,f.h.len() as u64).update(11,1),
        x: Words::Empty, h: f.h.push(seq![]), paid: f.paid+6, ..f };
    assert(f.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    q
}

#[verifier::spinoff_prover]
proof fn first_vars(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires identifier_code(fs,bytes,w), vars_code(fs),
        p.id == 27, p.pc == 44, p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        p.h.len() < u64::MAX, held(p.h,p.l[8]), p.h[p.l[8] as int] == cells(seq![110u8,111,116]),
        entries(p.h,p.l[3] as int,15), named_at(p.h,p.l[14],syntax_words()),
        held(p.h,p.l[12]), p.h[p.l[12] as int].len() == 0,
    ensures p.leads(fs,bytes,Turn::Go(q)), vars_ready(p,q),
{
    let e = Words::Empty;
    let name = p.l[8];
    let functions = p.l[12];
    first_identifier(p.h,name,p.l[3],p.l[14]);
    let a = accept_name(fs,bytes,w,p);
    let x = Words::Put(name,Box::new(Words::Put(functions,Box::new(e))));
    let b = Plain { pc: 55, x, paid: a.paid+2, ..a };
    assert(a.run(fs,bytes,2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,3); }
    assert(absent(b.h,functions,name));
    find_call(fs,bytes,b,functions,name);
    let c = gave(b,0,e,b.paid+14);
    let d = Plain { pc: 59, x: Words::Put(1,Box::new(e)), paid: c.paid+8, ..a };
    assert(c.run(fs,bytes,3) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,4); }
    neg_call(fs,bytes,w,d,e,1);
    let f = gave(d,0,e,d.paid+7);
    let q = vars_allocate(fs,bytes,f);
    d.follow(fs,bytes,f,Turn::Go(q));
    c.follow(fs,bytes,d,Turn::Go(q));
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}
}

verus! {
/// Derive the lookup premises from this machine's tables. The word
/// handle is fixed by the lexical result, not chosen from equal words.
#[verifier::spinoff_prover]
proof fn original_tables(fs: Seq<Function>, m: Plain, a: Plain, b: Plain, c: Plain,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>)
    requires native_ready(fs,m,a,source,wrapper,header), tokens_ready(a,b,source+wrapper),
        declaration_ready(b,c), first_table(c.h,c.l[5]), c.h.len() < u64::MAX,
    ensures entries(c.h,c.l[3] as int,15), c.l[3] == m.h.len(), c.l[4] == m.h.len()+1,
        held(c.h,c.l[8]), c.h[c.l[8] as int] == cells(seq![110u8,111,116]),
        held(c.h,c.l[12]), c.h[c.l[12] as int].len() == 0,
        named_at(c.h,c.l[14],syntax_words()),
{
    let n = m.h.len() as int;
    retain_entries(a.h,b.h,n,15);
    retain_entries(b.h,c.h,n,15);
    assert(b.l[3] == n && b.l[4] == n+1);
    assert(c.l[12] == b.h.len() && c.l[14] == b.h.len()+2);
    assert(c.h[b.l[5] as int] == b.h[b.l[5] as int]);
    assert(c.l[8] == c.h[c.l[5] as int][3]);
}

/// Extend the ordinary execution to the loop that reads parameters.
/// No premise supplies a completed lookup or a successful translation.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_variables(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, Plain, nat, Plain, nat, Plain, nat, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
        declaration_head(source+wrapper), syntax_code(fs,bytes), read_head_code(fs,bytes),
        identifier_head(fs,w), chars_code(fs,w), find_code(fs), vars_code(fs),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        native_ready(fs,r.1,r.2,source,wrapper,header),
        42 < r.1.h.len(), r.1.h[41].len() == 0, named_at(r.1.h,7,names()),
        r.2.run(fs,bytes,r.3) == Turn::Go(r.4), tokens_ready(r.2,r.4,source+wrapper),
        r.4.run(fs,bytes,r.5) == Turn::Go(r.6), declaration_ready(r.4,r.6),
        r.6.run(fs,bytes,r.7) == Turn::Go(r.8), vars_ready(r.6,r.8),
        named_at(r.6.h,7,names()), entries(r.6.h,r.6.l[3] as int,15), r.8.l[2] == 0,
        r.8.id == 27, r.8.pc == 68, r.8.depth == 4, r.8.x == Words::Empty,
        r.8.l.len() == 30, r.8.l[0] == r.1.h.len()+28, r.8.l[1] == 41,
        r.8.l[3] == r.1.h.len(), r.8.l[4] == r.1.h.len()+1, entries(r.8.h,r.8.l[3] as int,15),
        r.8.l[5] == r.2.h.len(), r.8.l[6] == 4, r.8.l[8] == r.2.h.len()+2,
        r.8.h[r.8.l[8] as int] == cells(seq![110u8,111,116]),
        r.8.l[10] == r.6.h.len(), r.8.l[11] == 1, r.8.h[r.8.l[10] as int] == seq![],
        r.8.h[r.8.l[0] as int] == cells(source+wrapper), r.8.h[41] == cells(header).push(10),
        r.8.paid <= 272_232_884, r.8.used <= 4_167_557+table.len(), r.8.h.len() <= 595_134,
        within(500_000_000,r.8), r.8.h[1] == cells(s), r.8.h[2] == cells(table),
        r.8.h[4].len() == 0, r.8.h[5].len() == 0, named_at(r.8.h,7,names()),
        bound_rows(s,r.8.h[42],nodes,obs,views),
        surely(fs,bytes,500_000_000,v[8],r.0+373+r.3+r.5+r.7,Turn::Go(r.8)),
        exists |p: Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+373) == Turn::Go(r.2)
            && p.run(fs,bytes,r.0+373+r.3) == Turn::Go(r.4)
            && p.run(fs,bytes,r.0+373+r.3+r.5) == Turn::Go(r.6)
            && p.run(fs,bytes,r.0+373+r.3+r.5+r.7) == Turn::Go(r.8),
{
    let (k,m,a,ns,b,n,c) = ordinary_declaration(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,
        render,parent,pc,nodes,obs,views,source,wrapper,header);
    original_tables(fs,m,a,b,c,source,wrapper,header);
    let q = first_vars(fs,bytes,w,c);
    let t = choose |t:nat| #[trigger] c.run(fs,bytes,t) == Turn::Go(q);
    let p = choose |p: Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(m)
        && p.run(fs,bytes,k+373) == Turn::Go(a)
        && p.run(fs,bytes,k+373+ns) == Turn::Go(b)
        && p.run(fs,bytes,k+373+ns+n) == Turn::Go(c);
    assert forall |j:int| 0 <= j < c.h.len() implies #[trigger] q.h[j] == c.h[j] by {}
    retain_entries(c.h,q.h,c.l[3] as int,15);
    preserved_names(c.h,q.h,7,names());
    assert(q.h[c.l[8] as int] == c.h[c.l[8] as int]);
    assert(q.h[c.l[0] as int] == c.h[c.l[0] as int]);
    assert(q.h[41] == c.h[41] && q.h[42] == c.h[42]);
    assert(within(500_000_000,q));
    p.chain(fs,bytes,k+373+ns+n,c,t);
    carry(fs,bytes,500_000_000,v[8],p,Turn::Go(q),k+373+ns+n+t);
    (k,m,a,ns,b,n,c,t,q)
}
}

verus! {
/// The two separators are compared with the word itself. The first
/// comparison can exit the loop before the second literal is allocated.
pub(super) open spec fn arg_read_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 130 < c.len() && native_token_code(fs) && super::neg_code(fs,0)
    &&& c[68].kind == Kind::Loop && c[69].kind == Kind::Local(Local::Get(5))
    &&& c[70].kind == Kind::Local(Local::Get(6)) && c[71].kind == Kind::Local(Local::Push(1))
    &&& c[72].kind == Kind::Op(0) && c[73].kind == Kind::Call(26)
    &&& c[74].kind == Kind::Local(Local::Set(15)) && c[75].kind == Kind::Local(Local::Get(6))
    &&& c[76].kind == Kind::Local(Local::Push(2)) && c[77].kind == Kind::Op(0)
    &&& c[78].kind == Kind::Local(Local::Set(6)) && c[79].kind == Kind::Local(Local::Get(15))
    &&& column_text(c[80].kind,bytes,seq![58u8]) && c[81].kind == Kind::Op(20)
    &&& c[82].kind == Kind::Local(Local::Get(11)) && c[83].kind == Kind::Call(0)
    &&& c[84].kind == Kind::Op(7) && c[85].kind == Kind::If(88) && c[86].kind == Kind::Break(130)
    &&& c[88].kind == Kind::Local(Local::Get(15)) && column_text(c[89].kind,bytes,seq![124u8])
    &&& c[90].kind == Kind::Op(20) && c[91].kind == Kind::Local(Local::Get(11))
    &&& c[92].kind == Kind::Op(7) && c[93].kind == Kind::If(100)
}

/// Consume the returned word and advance over both cells of its token.
proof fn arg_advance(fs: Seq<Function>, bytes: Seq<u8>, b: Plain, v: u64) -> (q: Plain)
    requires arg_read_code(fs,bytes), b.id == 27, b.pc == 74, b.l.len() == 30,
        b.x == Words::Put(v,Box::new(Words::Empty)), b.l[6]+2 <= u64::MAX,
    ensures b.run(fs,bytes,5) == Turn::Go(q),
        q == (Plain { pc: 79, x: Words::Empty, l: b.l.update(15,v).update(6,(b.l[6]+2) as u64),
            paid:b.paid+8, ..b }),
{
    let q = Plain { pc: 79, x: Words::Empty, l: b.l.update(15,v).update(6,(b.l[6]+2) as u64),
        paid:b.paid+8, ..b };
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    q
}

#[verifier::spinoff_prover]
proof fn arg_read_word(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires arg_read_code(fs,bytes), p.id == 27, p.pc == 68, p.depth == 4, p.x == Words::Empty,
        p.l.len() == 30, held(p.h,p.l[5]), p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let v = p.h[p.l[5] as int][p.l[6]+1];
        q == (Plain { pc: 79, l: p.l.update(15,v).update(6,(p.l[6]+2) as u64), paid: p.paid+41, ..p })
    }),
        p.run(fs,bytes,25) == Turn::Go(q),
{
    let t = p.l[5];
    let i = p.l[6] as int;
    let k = (i+1) as u64;
    let x = Words::Put(k,Box::new(Words::Put(t,Box::new(Words::Empty))));
    let a = Plain { pc: 73, x, paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let b = header_token(fs,bytes,a,t,k);
    p.follow(fs,bytes,a,Turn::Go(b));
    let v = p.h[t as int][i+1];
    let q = arg_advance(fs,bytes,b,v);
    a.chain(fs,bytes,15,b,5);
    p.chain(fs,bytes,5,a,20);
    p.follow(fs,bytes,b,Turn::Go(q));
    q
}

/// Both tests allocate a new one-byte literal, compare contents, then
/// place the first-argument flag above the equality bit.
proof fn arg_read_compare(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, sep: u8) -> (q: Plain)
    requires arg_read_code(fs,bytes), p.id == 27, p.x == Words::Empty, p.l.len() == 30,
        (p.pc == 79 && sep == 58) || (p.pc == 88 && sep == 124),
        held(p.h,p.l[15]), p.h.len() < u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let s = seq![sep as u64];
        let equal = bit(p.h[p.l[15] as int] == s);
        let x = Words::Put(p.l[11],Box::new(Words::Put(equal,Box::new(Words::Empty))));
        q == (Plain { pc: (p.pc+4) as usize, x, h: p.h.push(s), paid: p.paid+7, used: p.used+1, ..p })
    }),
        p.run(fs,bytes,4) == Turn::Go(q),
{
    let s = seq![sep as u64];
    let equal = bit(p.h[p.l[15] as int] == s);
    let x = Words::Put(p.l[11],Box::new(Words::Put(equal,Box::new(Words::Empty))));
    let q = Plain { pc: (p.pc+4) as usize, x, h: p.h.push(s), paid: p.paid+7, used: p.used+1, ..p };
    assert(ext_equal(cells(seq![sep]),s));
    assert(column_text(fs[27].code@[p.pc+1].kind,bytes,seq![sep]));
    assert(p.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    q
}

/// Only a colon after the first pipe breaks out. The call to not
/// consumes the flag and leaves the result of same underneath.
proof fn arg_read_colon(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires arg_read_code(fs,bytes), p.id == 27, p.pc == 79, p.depth == 4, p.x == Words::Empty,
        p.l.len() == 30, held(p.h,p.l[15]), p.h.len() < u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let close = p.l[11] == 0 && p.h[p.l[15] as int] == seq![58u64];
        q == (Plain { pc: if close { 130 } else { 88 }, h: p.h.push(seq![58u64]),
            paid: p.paid+19, used: p.used+1, ..p })
    }),
        p.run(fs,bytes,if q.pc == 130 { 12 } else { 11 }) == Turn::Go(q),
{
    let a = arg_read_compare(fs,bytes,p,58);
    let colon = p.h[p.l[15] as int] == seq![58u64];
    let x = Words::Put(bit(colon),Box::new(Words::Empty));
    let b = gave(a,bit(p.l[11] == 0),x,a.paid+7);
    assert(a.run(fs,bytes,5) == Turn::Go(b)) by {
        reveal_with_fuel(top,2);
        reveal_with_fuel(Plain::run,6);
    }
    p.follow(fs,bytes,a,Turn::Go(b));
    let close = p.l[11] == 0 && colon;
    let q = Plain { pc: if close { 130 } else { 88 }, h: p.h.push(seq![58u64]),
        paid: p.paid+19, used: p.used+1, ..p };
    assert((0u64 & 0u64) == 0u64 && (1u64 & 0u64) == 0u64
        && (0u64 & 1u64) == 0u64 && (1u64 & 1u64) == 1u64) by (compute);
    assert(b.run(fs,bytes,if close { 3 } else { 2 }) == Turn::Go(q)) by {
        reveal_with_fuel(Plain::run,4);
    }
    a.chain(fs,bytes,5,b,if close { 3 } else { 2 });
    p.chain(fs,bytes,4,a,if close { 8 } else { 7 });
    p.follow(fs,bytes,b,Turn::Go(q));
    q
}

proof fn arg_read_pipe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires arg_read_code(fs,bytes), p.id == 27, p.pc == 88, p.x == Words::Empty,
        p.l.len() == 30, p.l[11] <= 1, held(p.h,p.l[15]), p.h.len() < u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let split = p.l[11] == 1 && p.h[p.l[15] as int] == seq![124u64];
        q == (Plain { pc: if split { 94 } else { 100 }, h: p.h.push(seq![124u64]),
            paid: p.paid+12, used: p.used+1, ..p })
    }),
        p.run(fs,bytes,6) == Turn::Go(q),
{
    let a = arg_read_compare(fs,bytes,p,124);
    let split = p.l[11] == 1 && p.h[p.l[15] as int] == seq![124u64];
    let q = Plain { pc: if split { 94 } else { 100 }, h: p.h.push(seq![124u64]),
        paid: p.paid+12, used: p.used+1, ..p };
    assert(p.l[11] == 0 || p.l[11] == 1);
    assert((0u64 & 0u64) == 0u64 && (1u64 & 0u64) == 0u64
        && (0u64 & 1u64) == 0u64 && (1u64 & 1u64) == 1u64) by (compute);
    assert(a.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    p.chain(fs,bytes,4,a,2);
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

/// The cursor skips the position and its word together. PC 100 still
/// has to check the word as an identifier, even for a misplaced separator.
pub(super) proof fn arg_read(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires arg_read_code(fs,bytes), p.id == 27, p.pc == 68, p.depth == 4, p.x == Words::Empty,
        p.l.len() == 30, p.l[11] <= 1, held(p.h,p.l[5]),
        p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX,
        held(p.h,p.h[p.l[5] as int][p.l[6]+1]), p.h.len()+2 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let v = p.h[p.l[5] as int][p.l[6]+1];
        let l = p.l.update(15,v).update(6,(p.l[6]+2) as u64);
        let h = p.h.push(seq![58u64]);
        q == if p.l[11] == 0 && p.h[v as int] == seq![58u64] {
            Plain { pc: 130, l, h, paid: p.paid+60, used: p.used+1, ..p }
        } else {
            let split = p.l[11] == 1 && p.h[v as int] == seq![124u64];
            Plain { pc: if split { 94 } else { 100 }, l, h: h.push(seq![124u64]),
                paid: p.paid+72, used: p.used+2, ..p }
        }
    }),
        p.run(fs,bytes,if q.pc == 130 { 37 } else { 42 }) == Turn::Go(q),
{
    let a = arg_read_word(fs,bytes,p);
    let b = arg_read_colon(fs,bytes,a);
    p.follow(fs,bytes,a,Turn::Go(b));
    if b.pc == 130 {
        p.chain(fs,bytes,25,a,12);
        b
    } else {
        assert(b.h[a.l[15] as int] == p.h[a.l[15] as int]);
        let q = arg_read_pipe(fs,bytes,b);
        a.chain(fs,bytes,11,b,6);
        p.chain(fs,bytes,25,a,17);
        p.follow(fs,bytes,b,Turn::Go(q));
        q
    }
}
}

verus! {
/// The ordinary variable arm, from the first name argument back to the loop.
pub(super) open spec fn arg_store_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 129 < c.len() && c[68].kind == Kind::Loop
    &&& c[100].kind == Kind::Local(Local::Get(15)) && c[101].kind == Kind::Local(Local::Get(3))
    &&& c[102].kind == Kind::Local(Local::Get(14)) && c[103].kind == Kind::Call(12)
    &&& c[104].kind == Kind::Call(0) && c[105].kind == Kind::If(109)
    &&& c[109].kind == Kind::Local(Local::Get(10)) && c[110].kind == Kind::Local(Local::Get(15))
    &&& c[111].kind == Kind::Call(6) && c[112].kind == Kind::Local(Local::Get(10))
    &&& c[113].kind == Kind::Op(13) && c[114].kind == Kind::Op(10)
    &&& c[115].kind == Kind::Call(0) && c[116].kind == Kind::Local(Local::Get(10))
    &&& c[117].kind == Kind::Op(13) && c[118].kind == Kind::Local(Local::Push(64))
    &&& c[119].kind == Kind::Op(10) && c[120].kind == Kind::Op(8) && c[121].kind == Kind::If(125)
    &&& c[125].kind == Kind::Local(Local::Get(10)) && c[126].kind == Kind::Local(Local::Get(15))
    &&& c[127].kind == Kind::Op(16)
    &&& c[128].kind == Kind::End(None) && c[129].kind == Kind::End(Some(68))
}

#[verifier::spinoff_prover]
proof fn arg_store_name(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires identifier_code(fs,bytes,w), arg_store_code(fs),
        p.id == 27, p.pc == 100, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        valid_identifier(p.h,p.l[15],p.l[3],p.l[14]),
    ensures p.leads(fs,bytes,Turn::Go(q)), q == (Plain { pc: 109,
        paid: p.paid+11+identifier_ticks(p.h,p.l[15],p.l[3],p.l[14]), ..p }),
        p.run(fs,bytes,9+identifier_steps(p.h,p.l[15],p.l[3],p.l[14])) == Turn::Go(q),
{
    let e = Words::Empty;
    let x = Words::Put(p.l[14],Box::new(Words::Put(p.l[3],Box::new(Words::Put(p.l[15],Box::new(e))))));
    let a = Plain { pc: 103, x, paid: p.paid+3, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    identifier_call(fs,bytes,w,a,p.l[15],p.l[3],p.l[14]);
    let b = gave(a,1,e,a.paid+identifier_ticks(p.h,p.l[15],p.l[3],p.l[14]));
    neg_call(fs,bytes,w,b,e,1);
    let c = gave(b,0,e,b.paid+7);
    let q = Plain { pc: 109, paid: c.paid+1, ..p };
    one_step(fs,bytes,c,q);
    assert(c.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    let n = identifier_steps(p.h,p.l[15],p.l[3],p.l[14]);
    b.chain(fs,bytes,5,c,1);
    a.chain(fs,bytes,n,b,6);
    p.chain(fs,bytes,3,a,n+6);
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

/// Both conditions are false: the word is new and one slot is available.
#[verifier::spinoff_prover]
proof fn arg_store_room(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires identifier_code(fs,bytes,w), arg_store_code(fs),
        p.id == 27, p.pc == 109, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        absent(p.h,p.l[10],p.l[15]), p.h[p.l[10] as int].len() < 64,
    ensures p.leads(fs,bytes,Turn::Go(q)), q == (Plain { pc: 125,
        paid: p.paid+45+30*p.h[p.l[10] as int].len(), ..p }),
        p.run(fs,bytes,26+17*p.h[p.l[10] as int].len()) == Turn::Go(q),
{
    let e = Words::Empty;
    let t = p.l[10];
    let n = p.h[t as int].len();
    let x = Words::Put(p.l[15],Box::new(Words::Put(t,Box::new(e))));
    let a = Plain { pc: 111, x, paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    find_call(fs,bytes,a,t,p.l[15]);
    let b = gave(a,n as u64,e,a.paid+14+30*n);
    let c = Plain { pc: 115, x: Words::Put(1,Box::new(e)), paid: b.paid+8, ..p };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    neg_call(fs,bytes,w,c,e,1);
    let d = gave(c,0,e,c.paid+7);
    let q = Plain { pc: 125, paid: d.paid+14, ..p };
    assert((0u64 | 0u64) == 0u64) by (compute);
    assert(d.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
    c.chain(fs,bytes,5,d,6);
    b.chain(fs,bytes,3,c,11);
    a.chain(fs,bytes,17*n+10,b,14);
    p.chain(fs,bytes,2,a,17*n+24);
    c.follow(fs,bytes,d,Turn::Go(q));
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

/// Append the handle just read from the token table. No copy is allocated.
#[verifier::spinoff_prover]
pub(super) proof fn arg_store(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires identifier_code(fs,bytes,w), arg_store_code(fs),
        p.id == 27, p.pc == 100, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        valid_identifier(p.h,p.l[15],p.l[3],p.l[14]),
        absent(p.h,p.l[10],p.l[15]), p.h[p.l[10] as int].len() < 64,
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let t = p.l[10] as int;
        q == (Plain { pc: 68, h: p.h.update(t,p.h[t].push(p.l[15])), used: p.used+1,
            paid: p.paid+61+identifier_ticks(p.h,p.l[15],p.l[3],p.l[14])+30*p.h[t].len(), ..p })
    }),
        p.run(fs,bytes,40+identifier_steps(p.h,p.l[15],p.l[3],p.l[14])
            +17*p.h[p.l[10] as int].len()) == Turn::Go(q),
{
    let a = arg_store_name(fs,bytes,w,p);
    let b = arg_store_room(fs,bytes,w,a);
    let t = p.l[10] as int;
    let q = Plain { pc: 68, h: p.h.update(t,p.h[t].push(p.l[15])), used: p.used+1,
        paid: b.paid+5, ..p };
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    let n = p.h[t].len();
    a.chain(fs,bytes,26+17*n,b,5);
    p.chain(fs,bytes,9+identifier_steps(p.h,p.l[15],p.l[3],p.l[14]),a,31+17*n);
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}
}

verus! {
pub(super) open spec fn arg_end_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 136 < c.len()
    &&& c[94].kind == Kind::Local(Local::Get(10)) && c[95].kind == Kind::Op(13)
    &&& c[96].kind == Kind::Local(Local::Set(9)) && c[97].kind == Kind::Local(Local::Push(0))
    &&& c[98].kind == Kind::Local(Local::Set(11)) && c[99].kind == Kind::Else(129)
    &&& c[129].kind == Kind::End(Some(68))
    &&& c[130].kind == Kind::Local(Local::Get(1)) && c[131].kind == Kind::Local(Local::Get(8))
    &&& c[132].kind == Kind::Local(Local::Get(9)) && c[133].kind == Kind::Local(Local::Get(10))
    &&& c[134].kind == Kind::Op(13) && c[135].kind == Kind::Local(Local::Get(2))
    &&& c[136].kind == Kind::Call(25)
}

/// The first pipe fixes arity, independent of later local variables.
pub(super) proof fn arg_split(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires arg_end_code(fs), p.id == 27, p.pc == 94, p.x == Words::Empty, p.l.len() == 30,
        held(p.h,p.l[10]), p.h[p.l[10] as int].len() <= 64,
    ensures p.leads(fs,bytes,Turn::Go(q)), q == (Plain { pc: 68,
        l: p.l.update(9,p.h[p.l[10] as int].len() as u64).update(11,0), paid: p.paid+7, ..p }),
        p.run(fs,bytes,7) == Turn::Go(q),
{
    let l = p.l.update(9,p.h[p.l[10] as int].len() as u64).update(11,0);
    let q = Plain { pc: 68, l, paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,8); }
    q
}

pub(super) open spec fn header_args(dst: u64, name: u64, arity: u64, total: u64, mode: u64) -> Words {
    let x = Words::Put(name,Box::new(Words::Put(dst,Box::new(Words::Empty))));
    let y = Words::Put(total,Box::new(Words::Put(arity,Box::new(x))));
    Words::Put(mode,Box::new(y))
}

/// Stop on the call. None of the work of f25 has been charged.
pub(super) proof fn arg_call(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires arg_end_code(fs), p.id == 27, p.pc == 130, p.x == Words::Empty, p.l.len() == 30,
        held(p.h,p.l[10]), p.h[p.l[10] as int].len() <= 64,
    ensures p.leads(fs,bytes,Turn::Go(q)), q == (Plain { pc: 136,
        x: header_args(p.l[1],p.l[8],p.l[9],p.h[p.l[10] as int].len() as u64,p.l[2]),
        paid: p.paid+8, ..p }),
        p.run(fs,bytes,6) == Turn::Go(q),
{
    let x = header_args(p.l[1],p.l[8],p.l[9],p.h[p.l[10] as int].len() as u64,p.l[2]);
    let q = Plain { pc: 136, x, paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
    q
}
}

verus! {
pub(super) open spec fn arg_prefix(s: Seq<u8>) -> bool {
    declaration_head(s) && s.len() >= 14 && s.subrange(8,14) == seq![97u8,32,124,32,58,32]
}

proof fn arg_single(s: Seq<u8>, i: int)
    requires row_alphabet(s), 0 < i && i+1 < s.len(), s[i-1] == 32, s[i+1] == 32,
        33 <= s[i] <= 126, s[i] != 35,
    ensures native_spans(s,i-1) == seq![(i,i+1)] + native_spans(s,i+1),
{
    lex_extent(s,i);
    assert(lex_end(s,i) == i+1);
    reveal_with_fuel(native_spans,2);
    assert(native_spans(s,i-1) == native_spans(s,i));
}

pub(super) open spec fn arg_words(h: Seq<Seq<u64>>, t: int) -> bool {
    &&& 0 < t && t+5 < h.len() && 10 <= h[t].len() <= u64::MAX
    &&& h[t][5] == t+3 && h[t][7] == t+4 && h[t][9] == t+5
    &&& h[t+3] == seq![97u64] && h[t+4] == seq![124u64] && h[t+5] == seq![58u64]
}

proof fn arg_spans(a: Plain, b: Plain, s: Seq<u8>)
    requires tokens_ready(a,b,s), row_alphabet(s), arg_prefix(s),
        0 < a.h.len(), b.h.len() <= 595_134,
    ensures arg_words(b.h,a.h.len() as int),
{
    first_spans(s);
    assert(s[7] == 32 && s[8] == 97 && s[9] == 32);
    assert(s[10] == 124 && s[11] == 32 && s[12] == 58 && s[13] == 32);
    arg_single(s,8);
    arg_single(s,10);
    arg_single(s,12);
    let t = a.h.len() as int;
    let v = native_spans(s,0);
    assert(v.len() >= 5 && v[2] == (8int,9int) && v[3] == (10int,11int) && v[4] == (12int,13int));
    assert(lex_pair(b.h,t,s,4,t+3,v[2]));
    assert(lex_pair(b.h,t,s,6,t+4,v[3]));
    assert(lex_pair(b.h,t,s,8,t+5,v[4]));
    assert(ext_equal(cells(s.subrange(8,9)),seq![97u64]));
    assert(ext_equal(cells(s.subrange(10,11)),seq![124u64]));
    assert(ext_equal(cells(s.subrange(12,13)),seq![58u64]));
}
}

verus! {
/// No machine instruction has a one-byte name. The sole one-byte
/// syntax word is the semicolon, whose byte differs from that of a.
proof fn arg_valid(h: Seq<Seq<u64>>, name: u64, builtins: u64, syntax: u64)
    requires entries(h,builtins as int,15), named_at(h,syntax,syntax_words()),
        held(h,name), h[name as int] == seq![97u64],
    ensures valid_identifier(h,name,builtins,syntax), identifier_ticks(h,name,builtins,syntax) == 947,
{
    let s = h[name as int];
    let a = h[builtins as int];
    let b = h[syntax as int];
    assert(s.len() == 1 && s[0] == 97);
    assert forall |j: int| 0 <= j < a.len() implies held(h,#[trigger] a[j])
        && h[a[j] as int] != s by {
        assert(entry_at(h,builtins as int,j));
        if j < 12 { rule_width(j); }
        assert(rule_name(j).len() > 1);
        assert(held(h,a[j]));
        assert(h[a[j] as int].len() == rule_name(j).len());
        assert(h[a[j] as int] != s);
    }
    assert forall |j: int| 0 <= j < b.len() implies held(h,#[trigger] b[j])
        && h[b[j] as int] != s by {
        assert(syntax_words()[j].len() > 0 && syntax_words()[j][0] != 97);
        assert(h[b[j] as int][0] == syntax_words()[j][0]);
    }
}
}

verus! {
/// Facts about the actual table and the three fresh word handles,
/// before comparison allocates the first two literals.
proof fn arg_tables(a: Plain, b: Plain, c: Plain, p: Plain, s: Seq<u8>)
    requires tokens_ready(a,b,s), declaration_ready(b,c), vars_ready(c,p), row_alphabet(s),
        arg_prefix(s), 0 < a.h.len(), p.h.len() <= 595_134, a.l.len() == 30,
    ensures arg_words(p.h,p.l[5] as int), named_at(p.h,p.l[14],syntax_words()),
        p.l[10]+1 == p.h.len(), p.h[p.l[10] as int] == seq![],
{
    arg_spans(a,b,s);
    let t = a.h.len() as int;
    assert(p.l[5] == t);
    assert(c.h[t] == b.h[t] && c.h[t+3] == b.h[t+3]);
    assert(c.h[t+4] == b.h[t+4] && c.h[t+5] == b.h[t+5]);
    assert forall |j:int| 0 <= j < c.h.len() implies #[trigger] p.h[j] == c.h[j] by {}
    preserved_names(c.h,p.h,p.l[14],syntax_words());
}

/// The first variable is stored by identity. The syntax and builtin
/// tables are both from before the comparison allocated its literals.
#[verifier::spinoff_prover]
proof fn arg_first(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires identifier_code(fs,bytes,w), arg_read_code(fs,bytes), arg_store_code(fs),
        p.id == 27, p.pc == 68, p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        p.l[6] == 4, p.l[11] == 1, p.h.len() <= 595_134, arg_words(p.h,p.l[5] as int),
        p.l[10]+1 == p.h.len(), p.h[p.l[10] as int] == seq![],
        entries(p.h,p.l[3] as int,15), named_at(p.h,p.l[14],syntax_words()),
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let t = (p.l[5]+3) as u64;
        let h = p.h.update(p.l[10] as int,seq![t]).push(seq![58u64]).push(seq![124u64]);
        q == (Plain { h, l: p.l.update(15,t).update(6,6), paid: p.paid+1080, used: p.used+3, ..p })
    }),
{
    let t = p.l[5] as int;
    let a = arg_read(fs,bytes,p);
    assert(p.h[t][5] == t+3);
    assert(p.h[t+3][0] == 97);
    assert(seq![124u64][0] == 124 && seq![58u64][0] == 58);
    assert(p.h[t+3] != seq![124u64] && p.h[t+3] != seq![58u64]);
    assert(a.pc == 100 && a.l[15] == t+3);
    assert forall |j:int| 0 <= j < p.h.len() implies #[trigger] a.h[j] == p.h[j] by {}
    retain_entries(p.h,a.h,p.l[3] as int,15);
    preserved_names(p.h,a.h,p.l[14],syntax_words());
    arg_valid(a.h,a.l[15],a.l[3],a.l[14]);
    assert(absent(a.h,a.l[10],a.l[15]));
    let q = arg_store(fs,bytes,w,a);
    let h = p.h.update(p.l[10] as int,seq![(t+3) as u64]).push(seq![58u64]).push(seq![124u64]);
    assert(ext_equal(q.h[p.l[10] as int],seq![(t+3) as u64]));
    assert(ext_equal(q.h,h));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

/// The next two words are the first pipe and the terminating colon.
#[verifier::spinoff_prover]
proof fn arg_finish(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires arg_end_code(fs), arg_read_code(fs,bytes),
        p.id == 27, p.pc == 68, p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        p.l[6] == 6, p.l[11] == 1, p.h.len() <= 595_136, arg_words(p.h,p.l[5] as int),
        held(p.h,p.l[10]), p.h[p.l[10] as int].len() == 1,
    ensures p.leads(fs,bytes,Turn::Go(q)), ({
        let h = p.h.push(seq![58u64]).push(seq![124u64]).push(seq![58u64]);
        let l = p.l.update(9,1).update(11,0).update(15,(p.l[5]+5) as u64).update(6,10);
        let x = header_args(p.l[1],p.l[8],1,1,p.l[2]);
        q == (Plain { pc: 136, h, l, x, paid: p.paid+147, used: p.used+3, ..p })
    }),
{
    let t = p.l[5] as int;
    let a = arg_read(fs,bytes,p);
    assert(a.pc == 94 && a.l[15] == t+4);
    let b = arg_split(fs,bytes,a);
    assert(b.h[t] == p.h[t] && b.h[t+5] == p.h[t+5]);
    let c = arg_read(fs,bytes,b);
    assert(c.pc == 130 && c.l[15] == t+5);
    let q = arg_call(fs,bytes,c);
    assert(ext_equal(q.l,p.l.update(9,1).update(11,0).update(15,(t+5) as u64).update(6,10)));
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}
}

verus! {
/// Exact loop effect for the initial declaration. Only the new variable
/// table changes in the old heap. Each comparison allocates its own text.
pub(super) open spec fn args_ready(p: Plain, q: Plain) -> bool {
    let t = p.l[5] as int;
    let l = p.l.update(9,1).update(11,0).update(15,(t+5) as u64).update(6,10);
    let x = header_args(p.l[1],p.l[8],1,1,p.l[2]);
    let h = p.h.update(p.l[10] as int,seq![(t+3) as u64]);
    let pair = h.push(seq![58u64]).push(seq![124u64]);
    let end = pair.push(seq![58u64]).push(seq![124u64]).push(seq![58u64]);
    q == (Plain { pc: 136, l, x, h: end, paid: p.paid+1227, used: p.used+6, ..p })
}

#[verifier::spinoff_prover]
proof fn arg_loop(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires identifier_code(fs,bytes,w), arg_read_code(fs,bytes), arg_store_code(fs), arg_end_code(fs),
        p.id == 27, p.pc == 68, p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        p.l[6] == 4, p.l[11] == 1, p.h.len() <= 595_134, arg_words(p.h,p.l[5] as int),
        p.l[10]+1 == p.h.len(), p.h[p.l[10] as int] == seq![],
        entries(p.h,p.l[3] as int,15), named_at(p.h,p.l[14],syntax_words()),
    ensures p.leads(fs,bytes,Turn::Go(q)), args_ready(p,q),
{
    let a = arg_first(fs,bytes,w,p);
    let t = p.l[5] as int;
    assert(t+5 < p.l[10]);
    assert(a.h[t] == p.h[t] && a.h[t+3] == p.h[t+3]);
    assert(a.h[t+4] == p.h[t+4] && a.h[t+5] == p.h[t+5]);
    assert(a.h[p.l[10] as int] == seq![(t+3) as u64]);
    let q = arg_finish(fs,bytes,a);
    assert(ext_equal(q.l,p.l.update(9,1).update(11,0).update(15,(t+5) as u64).update(6,10)));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}

/// The call is reached from the same loaded machine. The proof stops
/// before the native header is emitted and before any subsequent body.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_arguments(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, Plain, nat, Plain, nat, Plain, nat, Plain, nat, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
        arg_prefix(source+wrapper), syntax_code(fs,bytes), read_head_code(fs,bytes),
        identifier_head(fs,w), chars_code(fs,w), find_code(fs), vars_code(fs),
        arg_read_code(fs,bytes), arg_store_code(fs), arg_end_code(fs),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        native_ready(fs,r.1,r.2,source,wrapper,header),
        42 < r.1.h.len(), r.1.h[41].len() == 0, named_at(r.1.h,7,names()),
        r.2.run(fs,bytes,r.3) == Turn::Go(r.4), tokens_ready(r.2,r.4,source+wrapper),
        r.4.run(fs,bytes,r.5) == Turn::Go(r.6), declaration_ready(r.4,r.6),
        r.6.run(fs,bytes,r.7) == Turn::Go(r.8), vars_ready(r.6,r.8),
        r.8.l.len() == 30, r.8.l[10] == r.6.h.len(),
        r.8.run(fs,bytes,r.9) == Turn::Go(r.10), args_ready(r.8,r.10),
        77 < r.2.h.len() < r.4.h.len() < r.6.h.len() < r.10.h.len(),
        r.10.id == 27, r.10.pc == 136, r.10.depth == 4, fs[27].code@[136].kind == Kind::Call(25),
        r.10.x == header_args(41,(r.2.h.len()+2) as u64,1,1,0),
        r.10.l.len() == 30, r.10.l[0] == r.1.h.len()+28, r.10.l[1] == 41,
        r.10.l[3] == r.1.h.len(), r.10.l[4] == r.1.h.len()+1, entries(r.10.h,r.10.l[3] as int,15),
        r.10.l[5] == r.2.h.len(), r.10.l[6] == 10, r.10.l[8] == r.2.h.len()+2,
        r.10.l[9] == 1, r.10.l[10] == r.6.h.len(), r.10.l[11] == 0,
        r.10.h[r.10.l[10] as int] == seq![(r.2.h.len()+3) as u64],
        arg_words(r.10.h,r.2.h.len() as int), named_at(r.10.h,r.10.l[14],syntax_words()),
        r.10.h[r.10.l[8] as int] == cells(seq![110u8,111,116]),
        r.10.h[r.10.l[0] as int] == cells(source+wrapper), r.10.h[41] == cells(header).push(10),
        r.10.paid <= 272_234_111, r.10.used <= 4_167_563+table.len(), r.10.h.len() <= 595_139,
        within(500_000_000,r.10), r.10.h[1] == cells(s), r.10.h[2] == cells(table),
        r.10.h[4].len() == 0, r.10.h[5].len() == 0, named_at(r.10.h,7,names()),
        bound_rows(s,r.10.h[42],nodes,obs,views),
        forall |i:int| 0 <= i < r.6.h.len() ==> #[trigger] r.10.h[i] == r.6.h[i],
        surely(fs,bytes,500_000_000,v[8],r.0+373+r.3+r.5+r.7+r.9,Turn::Go(r.10)),
        exists |p: Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+373) == Turn::Go(r.2)
            && p.run(fs,bytes,r.0+373+r.3) == Turn::Go(r.4)
            && p.run(fs,bytes,r.0+373+r.3+r.5) == Turn::Go(r.6)
            && p.run(fs,bytes,r.0+373+r.3+r.5+r.7) == Turn::Go(r.8)
            && p.run(fs,bytes,r.0+373+r.3+r.5+r.7+r.9) == Turn::Go(r.10),
{
    let (k,m,a,ns,b,n,c,t,d) = ordinary_variables(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,
        render,parent,pc,nodes,obs,views,source,wrapper,header);
    arg_tables(a,b,c,d,source+wrapper);
    let q = arg_loop(fs,bytes,w,d);
    let u = choose |u:nat| #[trigger] d.run(fs,bytes,u) == Turn::Go(q);
    let p = choose |p: Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(m)
        && p.run(fs,bytes,k+373) == Turn::Go(a)
        && p.run(fs,bytes,k+373+ns) == Turn::Go(b)
        && p.run(fs,bytes,k+373+ns+n) == Turn::Go(c)
        && p.run(fs,bytes,k+373+ns+n+t) == Turn::Go(d);
    assert forall |j:int| 0 <= j < c.h.len() implies #[trigger] q.h[j] == c.h[j] by {}
    retain_entries(c.h,q.h,c.l[3] as int,15);
    preserved_names(c.h,q.h,c.l[14],syntax_words());
    preserved_names(c.h,q.h,7,names());
    let id = a.h.len() as int;
    assert(q.h[id] == d.h[id] && q.h[id+2] == d.h[id+2] && q.h[id+3] == d.h[id+3]);
    assert(q.h[id+4] == d.h[id+4] && q.h[id+5] == d.h[id+5]);
    assert(q.h[c.l[0] as int] == d.h[c.l[0] as int]);
    assert(q.h[41] == d.h[41] && q.h[42] == d.h[42]);
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,q));
    p.chain(fs,bytes,k+373+ns+n+t,d,u);
    carry(fs,bytes,500_000_000,v[8],p,Turn::Go(q),k+373+ns+n+t+u);
    (k,m,a,ns,b,n,c,t,d,u,q)
}
}

verus! {
proof fn hdr_start_bytes()
    ensures (cells(seq![102u8,110,32])+cells(seq![110u8,111,116])).push(40) == cells(seq![102u8,110,32,110,111,116,40]),
{
    let a = seq![102u8,110,32];
    let b = seq![110u8,111,116];
    let out = seq![102u8,110,32,110,111,116,40];
    assert forall |j:int| 0 <= j < 7 implies (#[trigger] out[j]) == (a+b).push(40)[j] by {
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5 || j == 6);
    }
    assert(ext_equal(out,(a+b).push(40)));
    cells_add(a,b);
    assert(ext_equal(cells((a+b).push(40)),cells(a+b).push(40)));
}

/// Each special signature is guarded by a literal comparison with slot 1.
pub(super) open spec fn hdr_start_test(c: Seq<Instruction>, bytes: Seq<u8>, pc: int, text: Seq<u8>) -> bool {
    &&& 0 <= pc && pc+8 < c.len()
    &&& c[pc].kind == Kind::Local(Local::Get(1)) && column_text(c[pc+1].kind,bytes,text)
    &&& c[pc+2].kind == Kind::Op(20) && c[pc+3].kind == Kind::If((pc+8) as usize)
}

pub(super) open spec fn hdr_start_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[25].code@;
    &&& 25 < fs.len() && fs[25].args == 5 && fs[25].slots == 6 && 39 < c.len()
    &&& c[0].kind == Kind::Local(Local::Get(0)) && column_text(c[1].kind,bytes,seq![102u8,110,32])
    &&& c[2].kind == Kind::Op(17) && c[3].kind == Kind::Local(Local::Get(0))
    &&& c[4].kind == Kind::Local(Local::Get(1)) && c[5].kind == Kind::Op(17)
    &&& c[6].kind == Kind::Local(Local::Get(0)) && c[7].kind == Kind::Local(Local::Push(40))
    &&& c[8].kind == Kind::Op(16)
    &&& c[9].kind == Kind::Local(Local::Get(4)) && c[10].kind == Kind::If(15)
    &&& hdr_start_test(c,bytes,15,seq![109u8,95,114,111,119])
    &&& hdr_start_test(c,bytes,23,seq![116u8,101,120,116])
    &&& hdr_start_test(c,bytes,31,seq![108u8,97,117,110,99,104])
    &&& c[39].kind == Kind::Loop
}

pub(super) open spec fn hdr_start_heap(h: Seq<Seq<u64>>) -> Seq<Seq<u64>> {
    h.update(41,h[41]+cells(seq![102u8,110,32,110,111,116,40])).push(cells(seq![102u8,110,32]))
        .push(cells(seq![109u8,95,114,111,119])).push(cells(seq![116u8,101,120,116])).push(cells(seq![108u8,97,117,110,99,104]))
}

/// The existing output may already contain a header and a line break.
proof fn hdr_start_write(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_start_code(fs,bytes), p.id == 25, p.pc == 0, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, p.l[4] == 0, 41 < p.l[1] < p.h.len(), p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,11) == Turn::Go(q),
        q == (Plain { pc: 15, paid: p.paid+17, used: p.used+7+p.h[p.l[1] as int].len(),
            h: p.h.update(41,p.h[41]+(cells(seq![102u8,110,32])+p.h[p.l[1] as int]).push(40)).push(cells(seq![102u8,110,32])), ..p }),
{
    let first = cells(seq![102u8,110,32]);
    let name = p.h[p.l[1] as int];
    let h = p.h.push(first);
    let a = Plain { pc: 3, h: h.update(41,p.h[41]+first), paid: p.paid+5, used: p.used+6, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    let b = Plain { pc: 6, h: a.h.update(41,a.h[41]+name), paid: a.paid+5, used: a.used+name.len(), ..a };
    assert(a.h[p.l[1] as int] == name);
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let q = Plain { pc: 15, h: b.h.update(41,b.h[41].push(40)), paid: b.paid+7, used: b.used+1, ..b };
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    assert(ext_equal(q.h[41],p.h[41]+(first+name).push(40)));
    assert(ext_equal(q.h,p.h.update(41,p.h[41]+(cells(seq![102u8,110,32])+p.h[p.l[1] as int]).push(40)).push(first)));
    a.chain(fs,bytes,3,b,5);
    p.chain(fs,bytes,3,a,8);
    q
}

proof fn hdr_start_skip(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, text: Seq<u8>) -> (q: Plain)
    requires 25 < fs.len(), p.id == 25, p.pc <= 31, p.x == Words::Empty,
        hdr_start_test(fs[25].code@,bytes,p.pc as int,text),
        p.l.len() == 6, held(p.h,p.l[1]), p.h.len() < u64::MAX,
        p.h[p.l[1] as int] != cells(text),
    ensures p.run(fs,bytes,4) == Turn::Go(q),
        q == (Plain { pc: (p.pc+8) as usize, h: p.h.push(cells(text)), paid: p.paid+7,
            used: p.used+text.len(), ..p }),
{
    let q = Plain { pc: (p.pc+8) as usize, h: p.h.push(cells(text)), paid: p.paid+7,
        used: p.used+text.len(), ..p };
    assert(q.h[p.l[1] as int] == p.h[p.l[1] as int]);
    assert(q.h[p.l[1] as int] != cells(text));
    assert(p.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    q
}

pub(super) proof fn hdr_start(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_start_code(fs,bytes), p.id == 25, p.pc == 0, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l == seq![41u64,p.l[1],1,1,0,0], 41 < p.l[1] < p.h.len(), p.h.len()+8 <= u64::MAX,
        p.h[p.l[1] as int] == cells(seq![110u8,111,116]),
    ensures p.run(fs,bytes,23) == Turn::Go(q), p.leads(fs,bytes,Turn::Go(q)),
        q == (Plain { pc: 39, h: hdr_start_heap(p.h), used: p.used+25, paid: p.paid+38, ..p }),
{
    hdr_start_bytes();
    let a = hdr_start_write(fs,bytes,p);
    let b = hdr_start_skip(fs,bytes,a,seq![109u8,95,114,111,119]);
    let c = hdr_start_skip(fs,bytes,b,seq![116u8,101,120,116]);
    let q = hdr_start_skip(fs,bytes,c,seq![108u8,97,117,110,99,104]);
    b.chain(fs,bytes,4,c,4);
    a.chain(fs,bytes,4,b,8);
    p.chain(fs,bytes,11,a,12);
    q
}
}

verus! {
pub(super) open spec fn hdr_param_left() -> Seq<u8> { seq![b'm', b'u', b't', b' ', b'r'] }

pub(super) open spec fn hdr_param_right() -> Seq<u8> { seq![b':', b'u', b'6', b'4', b','] }

pub(super) open spec fn hdr_param_text() -> Seq<u8> {
    hdr_param_left() + seq![48u8] + hdr_param_right()
}

pub(super) open spec fn hdr_param_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[25].code@;
    &&& 25 < fs.len() && c.len() > 60
    &&& c[39].kind == Kind::Loop && c[40].kind == Kind::Local(Local::Get(5))
    &&& c[41].kind == Kind::Local(Local::Get(2)) && c[42].kind == Kind::Op(10)
    &&& c[43].kind == Kind::If(46) && c[44].kind == Kind::Break(60)
    &&& c[46].kind == Kind::Local(Local::Get(0)) && column_text(c[47].kind, bytes, hdr_param_left())
    &&& c[48].kind == Kind::Op(17) && c[49].kind == Kind::Local(Local::Get(0))
    &&& c[50].kind == Kind::Local(Local::Get(5)) && c[51].kind == Kind::Op(21)
    &&& c[52].kind == Kind::Local(Local::Get(0)) && column_text(c[53].kind, bytes, hdr_param_right())
    &&& c[54].kind == Kind::Op(17) && c[55].kind == Kind::Local(Local::Get(5))
    &&& c[56].kind == Kind::Local(Local::Push(1)) && c[57].kind == Kind::Op(0)
    &&& c[58].kind == Kind::Local(Local::Set(5)) && c[59].kind == Kind::End(Some(39))
}

/// The two literal instructions each allocate a buffer before copying it to the destination.
proof fn hdr_param_literal(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, text: Seq<u8>) -> (q: Plain)
    requires hdr_param_code(fs, bytes), p.id == 25, p.x == Words::Empty, p.l.len() == 6,
        p.l[0] == 41, 41 < p.h.len() < u64::MAX,
        (p.pc == 46 && text == hdr_param_left()) || (p.pc == 52 && text == hdr_param_right()),
    ensures p.run(fs, bytes, 3) == Turn::Go(q),
        q == (Plain { pc: (p.pc+3) as usize, h: p.h.push(cells(text)).update(41, p.h[41] + cells(text)),
            used: p.used+10, paid: p.paid+5, ..p }),
{
    let a = Plain { pc: (p.pc+2) as usize, h: p.h.push(cells(text)), used: p.used+5,
        x: Words::Put(p.h.len() as u64, Box::new(Words::Put(41, Box::new(Words::Empty)))),
        paid: p.paid+2, ..p };
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let q = Plain { pc: (p.pc+3) as usize, h: a.h.update(41, p.h[41] + cells(text)),
        used: p.used+10, paid: p.paid+5, ..p };
    assert(a.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    p.chain(fs, bytes, 2, a, 1);
    q
}

proof fn hdr_param_write(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_param_code(fs, bytes), p.id == 25, p.pc == 46, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41,
        41 < p.h.len(), p.h.len()+3 <= u64::MAX,
    ensures p.run(fs, bytes, 9) == Turn::Go(q),
        q == (Plain { pc: 55,
            h: p.h.push(cells(hdr_param_left())).push(cells(hdr_param_right()))
                .update(41, p.h[41] + cells(hdr_param_left()+decimal(p.l[5])+hdr_param_right())),
            used: p.used+20+decimal(p.l[5]).len(), paid: p.paid+15, ..p }),
{
    let left = hdr_param_left();
    let right = hdr_param_right();
    let b = hdr_param_literal(fs, bytes, p, left);
    let index = decimal(p.l[5]);
    let c = Plain { pc: 52, h: b.h.update(41, b.h[41] + cells(index)),
        used: b.used+index.len(), paid: b.paid+5, ..b };
    assert(b.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
    let q = hdr_param_literal(fs, bytes, c, right);
    cells_add(left, index);
    cells_add(left + index, right);
    assert(ext_equal(c.h[41], p.h[41] + cells(left + index)));
    assert(ext_equal(q.h[41], p.h[41] + cells(hdr_param_left()+decimal(p.l[5])+hdr_param_right())));
    assert(ext_equal(q.h, p.h.push(cells(left)).push(cells(right)).update(41, q.h[41])));
    b.chain(fs, bytes, 3, c, 3);
    p.chain(fs, bytes, 3, b, 6);
    q
}

proof fn hdr_param_finish(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_param_code(fs, bytes), p.id == 25, p.pc == 55, p.x == Words::Empty,
        p.l.len() == 6, p.l[2] == 1, p.l[5] == 0,
    ensures p.run(fs, bytes, 11) == Turn::Go(q),
        q == (Plain { pc: 60, l: p.l.update(5, 1), paid: p.paid+15, ..p }),
{
    let e = Plain { pc: 39, l: p.l.update(5, 1), paid: p.paid+7, ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(e)) by { reveal_with_fuel(Plain::run, 6); }
    let q = Plain { pc: 60, paid: e.paid+8, ..e };
    assert(e.run(fs, bytes, 6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 7); }
    p.chain(fs, bytes, 5, e, 6);
    q
}

/// The first test enters the loop. The second exits with the parameter index equal to argc.
#[verifier::spinoff_prover]
pub(super) proof fn hdr_param(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_param_code(fs, bytes), p.id == 25, p.pc == 39, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, p.l[2] == 1, p.l[5] == 0,
        41 < p.h.len(), p.h.len()+3 <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), p.run(fs, bytes, 25) == Turn::Go(q),
        q == (Plain { pc: 60, l: p.l.update(5, 1),
            h: p.h.push(cells(hdr_param_left())).push(cells(hdr_param_right()))
                .update(41, p.h[41] + cells(hdr_param_text())),
            used: p.used+21, paid: p.paid+38, ..p }),
{
    let a = Plain { pc: 46, paid: p.paid+8, ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    assert(decimal(0) == seq![48u8]);
    let d = hdr_param_write(fs, bytes, a);
    let q = hdr_param_finish(fs, bytes, d);
    a.chain(fs, bytes, 9, d, 11);
    p.chain(fs, bytes, 5, a, 20);
    assert(p.run(fs, bytes, 25) == Turn::Go(q));
    q
}
}

verus! {
pub(super) open spec fn hdr_tail_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[25].code@;
    let d = fs[27].code@;
    &&& 27 < fs.len() && fs[25].args == 5 && fs[25].slots == 6 && c.len() == 86
    &&& c[60].kind == Kind::Local(Local::Get(0))
    &&& column_text(c[61].kind,bytes,seq![41u8,45,62,117,54,52,123])
    &&& c[62].kind == Kind::Call(13) && c[63].kind == Kind::Op(22)
    &&& c[64].kind == Kind::Loop && c[65].kind == Kind::Local(Local::Get(5))
    &&& c[66].kind == Kind::Local(Local::Get(3)) && c[67].kind == Kind::Op(10)
    &&& c[68].kind == Kind::If(71) && c[69].kind == Kind::Break(84)
    &&& c[84].kind == Kind::Local(Local::Push(0)) && c[85].kind == Kind::Finish
    &&& 142 < d.len() && d[136].kind == Kind::Call(25) && d[137].kind == Kind::Op(22)
    &&& d[138].kind == Kind::Local(Local::Push(0)) && d[139].kind == Kind::Local(Local::Set(18))
    &&& d[140].kind == Kind::Op(12) && d[141].kind == Kind::Local(Local::Set(27))
    &&& d[142].kind == Kind::Loop
}

proof fn hdr_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, name: u64, arity: u64, total: u64) -> (q: Plain)
    requires hdr_tail_code(fs,bytes), p.id == 27, p.pc == 136, p.depth == 4,
        p.x == header_args(41,name,arity,total,0),
    ensures p.run(fs,bytes,1) == Turn::Go(q),
        q == (Plain { id: 25, pc: 0, depth: 5, x: Words::Empty, l: seq![41u64,name,arity,total,0,0],
            rest: Frames::Above { id: 27, pc: 136, x: Words::Empty, l: p.l, rest: Box::new(p.rest) },
            paid: p.paid+5, ..p }),
{
    let e = Words::Empty;
    let q = Plain { id: 25, pc: 0, depth: 5, x: e, l: seq![41u64,name,arity,total,0,0],
        rest: Frames::Above { id: 27, pc: 136, x: e, l: p.l, rest: Box::new(p.rest) },
        paid: p.paid+5, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(q)) by {
        reveal_with_fuel(top,6);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(q.l,p.turn(fs,bytes)->Go_0.l));
    }
    q
}

/// Emit the exact suffix through output_line and its nested newline call.
#[verifier::spinoff_prover]
proof fn hdr_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_tail_code(fs,bytes), nt_helpers(fs), p.id == 25, p.pc == 60, p.depth == 5,
        p.x == Words::Empty, p.l.len() == 6, p.l[0] == 41, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,17) == Turn::Go(q), ({
        let s = seq![41u64,45,62,117,54,52,123];
        q == (Plain { pc: 64, h: p.h.push(s).update(41,(p.h[41]+s).push(10)),
            paid: p.paid+22, used: p.used+15, ..p })
    }),
{
    let s = seq![41u64,45,62,117,54,52,123];
    let t = p.h.len() as u64;
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc: 62, h: p.h.push(s), x, paid: p.paid+2, used: p.used+7, ..p };
    assert(ext_equal(cells(seq![41u8,45,62,117,54,52,123]),s));
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let b = nt_line(fs,bytes,a,t);
    let q = Plain { pc: 64, h: b.h, paid: b.paid+2, used: b.used, ..p };
    assert(b.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    a.chain(fs,bytes,14,b,1);
    p.chain(fs,bytes,2,a,15);
    q
}
}

verus! {
/// The second loop breaks at its first test. The returned zero is on
/// the caller's stack, not a premise about the state after the call.
proof fn hdr_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, parent: Plain) -> (q: Plain)
    requires hdr_tail_code(fs,bytes), p.id == 25, p.pc == 64, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l[5] == p.l[3],
        parent.id == 27, parent.pc == 136, parent.depth == 4,
        p.rest == (Frames::Above { id: 27, pc: 136, x: Words::Empty, l: parent.l, rest: Box::new(parent.rest) }),
    ensures p.run(fs,bytes,8) == Turn::Go(q),
        q == (Plain { pc: 137, h: p.h, x: Words::Put(0,Box::new(Words::Empty)),
            paid: p.paid+9, used: p.used, ..parent }),
{
    let x = Words::Put(0,Box::new(Words::Empty));
    let a = Plain { pc: 69, paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let q = Plain { pc: 137, h: p.h, x, paid: p.paid+9, used: p.used, ..parent };
    assert(a.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    p.chain(fs,bytes,5,a,3);
    q
}

proof fn hdr_body(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_tail_code(fs,bytes), p.id == 27, p.pc == 137, p.l.len() == 30,
        p.x == Words::Put(0,Box::new(Words::Empty)), p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,5) == Turn::Go(q),
        q == (Plain { pc: 142, h: p.h.push(seq![]), x: Words::Empty,
            l: p.l.update(18,0).update(27,p.h.len() as u64), paid: p.paid+7, ..p }),
{
    let q = Plain { pc: 142, h: p.h.push(seq![]), x: Words::Empty,
        l: p.l.update(18,0).update(27,p.h.len() as u64), paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    q
}
}

verus! {
pub(super) open spec fn hdr_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    hdr_start_code(fs,bytes) && hdr_param_code(fs,bytes) && hdr_tail_code(fs,bytes)
}

/// Include the newline in the text consumed by the actual Rust writer.
pub(super) open spec fn hdr_text() -> Seq<u64> {
    ((cells(seq![102u8,110,32,110,111,116,40]) + cells(hdr_param_text()))
        + seq![41u64,45,62,117,54,52,123]).push(10)
}

pub(super) open spec fn hdr_heap(h: Seq<Seq<u64>>) -> Seq<Seq<u64>> {
    hdr_start_heap(h).push(cells(hdr_param_left())).push(cells(hdr_param_right()))
        .push(seq![41u64,45,62,117,54,52,123]).update(41,h[41]+hdr_text()).push(seq![])
}

pub(super) open spec fn body_ready(p: Plain, q: Plain) -> bool {
    let l = p.l.update(18,0).update(27,(p.h.len()+7) as u64);
    q == (Plain { pc: 142, l, h: hdr_heap(p.h), x: Words::Empty,
        paid: p.paid+119, used: p.used+61, ..p })
}

#[verifier::spinoff_prover]
pub(super) proof fn hdr_write(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, name: u64) -> (q: Plain)
    requires hdr_code(fs,bytes), nt_helpers(fs), p.id == 27, p.pc == 136, p.depth == 4,
        p.l.len() == 30, p.x == header_args(41,name,1,1,0), p.h.len()+8 <= u64::MAX,
        41 < name < p.h.len(), p.h[name as int] == cells(seq![110u8,111,116]),
    ensures p.run(fs,bytes,79) == Turn::Go(q), body_ready(p,q),
{
    let a = hdr_enter(fs,bytes,p,name,1,1);
    let b = hdr_start(fs,bytes,a);
    let c = hdr_param(fs,bytes,b);
    let d = hdr_line(fs,bytes,c);
    let e = hdr_return(fs,bytes,d,p);
    let q = hdr_body(fs,bytes,e);
    assert(ext_equal(q.h[41],p.h[41]+hdr_text()));
    assert(ext_equal(q.h,hdr_heap(p.h)));
    d.chain(fs,bytes,8,e,5);
    c.chain(fs,bytes,17,d,13);
    b.chain(fs,bytes,25,c,30);
    a.chain(fs,bytes,23,b,55);
    p.chain(fs,bytes,1,a,78);
    q
}
}

verus! {
/// Re-establish the original dictionary from the empty output buffer at
/// machine entry. A dictionary entry cannot alias that initial buffer.
#[verifier::spinoff_prover]
proof fn hdr_inputs(fs: Seq<Function>, m: Plain, a: Plain, b: Plain, c: Plain, p: Plain, q: Plain,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>)
    requires native_ready(fs,m,a,source,wrapper,header), 42 < m.h.len(),
        m.h[41].len() == 0, named_at(m.h,7,names()),
        tokens_ready(a,b,source+wrapper), declaration_ready(b,c),
        body_ready(p,q), p.l.len() == 30, c.h.len() <= p.h.len(),
        forall |i:int| 0 <= i < c.h.len() ==> #[trigger] p.h[i] == c.h[i],
        p.l[3] == m.h.len(), entries(p.h,p.l[3] as int,15),
        p.l[5] == a.h.len(), arg_words(p.h,a.h.len() as int),
        p.h[41].len() == 68, named_at(p.h,p.l[14],syntax_words()),
    ensures named_at(q.h,7,names()), named_at(q.h,q.l[14],syntax_words()),
        forall |i:int| 0 <= i < m.h.len() && i != 41 ==> #[trigger] q.h[i] == m.h[i],
        entries(q.h,q.l[3] as int,15), arg_words(q.h,a.h.len() as int),
        forall |j:int| 0 <= j < p.h.len() && j != 41 ==> #[trigger] q.h[j] == p.h[j],
{
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 implies #[trigger] q.h[j] == p.h[j] by {}
    retain_entries(p.h,q.h,p.l[3] as int,15);
    assert forall |i:int| 0 <= i < m.h.len() && i != 41 implies #[trigger] q.h[i] == m.h[i] by {
        assert(a.h[i] == m.h[i] && b.h[i] == a.h[i] && c.h[i] == b.h[i]);
    }
    dictionary_survives(m.h,q.h);
    let t = a.h.len() as int;
    assert(q.h[t] == p.h[t] && q.h[t+3] == p.h[t+3]);
    assert(q.h[t+4] == p.h[t+4] && q.h[t+5] == p.h[t+5]);
    let y = p.l[14] as int;
    assert(p.h[y].len() == syntax_words().len() == 8);
    assert(y != 41);
    assert(q.h[y] == p.h[y]);
    assert forall |i:int| 0 <= i < syntax_words().len() implies held(q.h,#[trigger] q.h[y][i])
        && q.h[q.h[y][i] as int] == cells(syntax_words()[i]) by {
        let k = p.h[y][i] as int;
        assert(held(p.h,k as u64));
        assert(p.h[k] == cells(syntax_words()[i]));
        assert(syntax_words()[i].len() < 68);
        assert(q.h[k] == p.h[k]);
    }
}

/// The name, both counts and output pointer come from the same parsed
/// prefix. The 79 instruction steps include the call and the new nest.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_body(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, Plain, nat, Plain, nat, Plain, nat, Plain, nat, Plain, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
        arg_prefix(source+wrapper), syntax_code(fs,bytes), read_head_code(fs,bytes),
        identifier_head(fs,w), chars_code(fs,w), find_code(fs), vars_code(fs),
        arg_read_code(fs,bytes), arg_store_code(fs), arg_end_code(fs),
        hdr_code(fs,bytes),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i: int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        native_ready(fs,r.1,r.2,source,wrapper,header),
        42 < r.1.h.len(), r.1.h[41].len() == 0, named_at(r.1.h,7,names()),
        r.2.run(fs,bytes,r.3) == Turn::Go(r.4), tokens_ready(r.2,r.4,source+wrapper),
        r.4.run(fs,bytes,r.5) == Turn::Go(r.6), declaration_ready(r.4,r.6),
        r.6.run(fs,bytes,r.7) == Turn::Go(r.8), vars_ready(r.6,r.8),
        r.8.run(fs,bytes,r.9) == Turn::Go(r.10), args_ready(r.8,r.10),
        r.10.run(fs,bytes,79) == Turn::Go(r.11), body_ready(r.10,r.11),
        77 < r.2.h.len() < r.4.h.len() < r.6.h.len() < r.10.h.len() < r.11.h.len(),
        r.1.h.len() < r.2.h.len(), r.8.l.len() == 30, r.8.l[10] == r.6.h.len(),
        forall |i:int| 0 <= i < r.1.h.len() && i != 41 ==> #[trigger] r.11.h[i] == r.1.h[i],
        r.11.id == 27, r.11.pc == 142, r.11.depth == 4, r.11.x == Words::Empty,
        r.11.l.len() == 30, r.11.l[0] == r.1.h.len()+28, r.11.l[1] == 41,
        r.11.l[3] == r.1.h.len(), r.11.l[4] == r.1.h.len()+1, entries(r.11.h,r.11.l[3] as int,15),
        r.11.l[5] == r.2.h.len(), r.11.l[6] == 10, r.11.l[8] == r.2.h.len()+2,
        r.11.l[9] == 1, r.11.l[10] == r.6.h.len(), r.11.l[11] == 0,
        r.11.h[r.11.l[10] as int] == seq![(r.2.h.len()+3) as u64],
        r.11.l[18] == 0, r.11.l[27]+1 == r.11.h.len(), r.11.h[r.11.l[27] as int] == seq![],
        arg_words(r.11.h,r.2.h.len() as int), named_at(r.11.h,r.11.l[14],syntax_words()),
        r.11.h[r.11.l[8] as int] == cells(seq![110u8,111,116]),
        r.11.h[r.11.l[0] as int] == cells(source+wrapper),
        r.11.h[41] == cells(header).push(10)+hdr_text(), r.11.h[41].len() == 94,
        r.11.paid <= 272_234_230, r.11.used <= 4_167_624+table.len(), r.11.h.len() <= 595_147,
        within(500_000_000,r.11), r.11.h[1] == cells(s), r.11.h[2] == cells(table),
        r.11.h[4].len() == 0, r.11.h[5].len() == 0, named_at(r.11.h,7,names()),
        bound_rows(s,r.11.h[42],nodes,obs,views),
        forall |i:int| 0 <= i < r.10.h.len() && i != 41 ==> #[trigger] r.11.h[i] == r.10.h[i],
        surely(fs,bytes,500_000_000,v[8],r.0+373+r.3+r.5+r.7+r.9+79,Turn::Go(r.11)),
        exists |p: Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+373) == Turn::Go(r.2)
            && p.run(fs,bytes,r.0+373+r.3) == Turn::Go(r.4)
            && p.run(fs,bytes,r.0+373+r.3+r.5) == Turn::Go(r.6)
            && p.run(fs,bytes,r.0+373+r.3+r.5+r.7) == Turn::Go(r.8)
            && p.run(fs,bytes,r.0+373+r.3+r.5+r.7+r.9) == Turn::Go(r.10)
            && p.run(fs,bytes,r.0+373+r.3+r.5+r.7+r.9+79) == Turn::Go(r.11),
{
    hide(mode_block);
    hide(loaded);
    hide(legal_source);
    hide(identifier_head);
    hide(vars_code);
    hide(find_code);
    hide(tokens_ready);
    hide(vars_ready);
    hide(args_ready);
    hide(arg_words);
    hide(poised);
    hide(Plain::run);
    hide(surely);
    hide(hdr_start_code);
    hide(hdr_param_code);
    hide(hdr_tail_code);
    hide(arg_read_code);
    hide(arg_store_code);
    hide(arg_end_code);
    hide(lexical_code);
    hide(read_head_code);
    hide(chars_code);
    hide(syntax_code);
    hide(entries);
    hide(named_at);
    let (k,m,a,ns,b,n,c,t,d,u,e) = ordinary_arguments(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,
        render,parent,pc,nodes,obs,views,source,wrapper,header);
    nt_helpers_from_ordered(fs,bytes,main,id,ordered,render);
    assert(77 < a.h.len() && a.h.len() < b.h.len() && b.h.len() < c.h.len());
    assert(42 < c.h.len() && c.h.len() < e.h.len());
    assert(header.len() == 67);
    assert(41 < e.l[8] < e.h.len());
    let q = hdr_write(fs,bytes,e,e.l[8]);
    assert(e.h[41].len() == 68);
    hdr_inputs(fs,m,a,b,c,e,q,source,wrapper,header);
    assert(q.h[e.l[0] as int] == e.h[e.l[0] as int]);
    assert(q.h[e.l[8] as int] == e.h[e.l[8] as int]);
    assert(q.h[e.l[10] as int] == e.h[e.l[10] as int]);
    assert(q.h[42] == e.h[42] && q.h[41] == e.h[41]+hdr_text());
    assert(hdr_text().len() == 26);
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,q));
    let p = choose |p: Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(m)
        && p.run(fs,bytes,k+373) == Turn::Go(a)
        && p.run(fs,bytes,k+373+ns) == Turn::Go(b)
        && p.run(fs,bytes,k+373+ns+n) == Turn::Go(c)
        && p.run(fs,bytes,k+373+ns+n+t) == Turn::Go(d)
        && p.run(fs,bytes,k+373+ns+n+t+u) == Turn::Go(e);
    p.chain(fs,bytes,k+373+ns+n+t+u,e,79);
    carry(fs,bytes,500_000_000,v[8],p,Turn::Go(q),k+373+ns+n+t+u+79);
    (k,m,a,ns,b,n,c,t,d,u,e,q)
}
}

verus! {
/// Each body item is read as a position followed by its handle. A diagnostic
/// buffer is built for every item before the instruction class is known.
pub(super) open spec fn body_scan_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 381 < c.len()
    &&& c[142].kind == Kind::Loop && c[143].kind == Kind::Local(Local::Get(5))
    &&& c[144].kind == Kind::Local(Local::Get(6)) && c[145].kind == Kind::Call(26)
    &&& c[146].kind == Kind::Local(Local::Set(7)) && c[147].kind == Kind::Local(Local::Get(5))
    &&& c[148].kind == Kind::Local(Local::Get(6)) && c[149].kind == Kind::Local(Local::Push(1))
    &&& c[150].kind == Kind::Op(0) && c[151].kind == Kind::Op(14)
    &&& c[152].kind == Kind::Local(Local::Set(15)) && c[153].kind == Kind::Local(Local::Get(6))
    &&& c[154].kind == Kind::Local(Local::Push(2)) && c[155].kind == Kind::Op(0)
    &&& c[156].kind == Kind::Local(Local::Set(6)) && c[157].kind == Kind::Local(Local::Get(7))
    &&& c[158].kind == Kind::Call(8) && c[159].kind == Kind::Local(Local::Set(16))
    &&& c[160].kind == Kind::Local(Local::Get(15)) && c[161].kind == Kind::Local(Local::Push(0))
    &&& c[162].kind == Kind::Op(14) && c[163].kind == Kind::Local(Local::Push(96))
    &&& c[164].kind == Kind::Op(10) && c[165].kind == Kind::If(207)
    &&& c[207].kind == Kind::Local(Local::Get(14)) && c[208].kind == Kind::Local(Local::Get(15))
    &&& c[209].kind == Kind::Call(6) && c[210].kind == Kind::Local(Local::Set(19))
    &&& c[211].kind == Kind::Local(Local::Get(19)) && c[212].kind == Kind::Local(Local::Push(7))
    &&& c[213].kind == Kind::Op(11) && c[214].kind == Kind::If(381)
}

#[verifier::spinoff_prover]
proof fn body_select(fs: Seq<Function>, bytes: Seq<u8>, b: Plain, t: u64, i: u64, pos: u64) -> (d: Plain)
    requires body_scan_code(fs), b.id == 27, b.pc == 146, b.l.len() == 30,
        b.x == Words::Put(pos,Box::new(Words::Empty)),
        t == b.l[5], i == b.l[6], held(b.h,t), i+1 < b.h[t as int].len() <= u64::MAX,
    ensures b.run(fs,bytes,7) == Turn::Go(d),
        d == (Plain { pc: 153, l: b.l.update(7,pos).update(15,b.h[t as int][i+1]),
            x: Words::Empty, paid: b.paid+13, ..b }),
{
    let w = b.h[t as int][i+1];
    let d = Plain { pc: 153, l: b.l.update(7,pos).update(15,w), x: Words::Empty, paid: b.paid+13, ..b };
    assert(b.run(fs,bytes,7) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,8); }
    d
}

#[verifier::spinoff_prover]
proof fn body_pair_arguments(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, t: u64, i: u64) -> (a: Plain)
    requires body_scan_code(fs), p.id == 27, p.pc == 142, p.l.len() == 30, p.x == Words::Empty,
        t == p.l[5], i == p.l[6],
    ensures p.run(fs,bytes,3) == Turn::Go(a),
        a == (Plain { pc: 145, paid: p.paid+3,
            x: Words::Put(i,Box::new(Words::Put(t,Box::new(Words::Empty)))), ..p }),
{
    let a = Plain { pc: 145, paid: p.paid+3,
        x: Words::Put(i,Box::new(Words::Put(t,Box::new(Words::Empty)))), ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    a
}

#[verifier::spinoff_prover]
proof fn body_pair_advance(fs: Seq<Function>, bytes: Seq<u8>, d: Plain, pos: u64) -> (q: Plain)
    requires body_scan_code(fs), d.id == 27, d.pc == 153, d.l.len() == 30, d.x == Words::Empty,
        d.l[7] == pos, d.l[6] + 2 <= u64::MAX,
    ensures d.run(fs,bytes,5) == Turn::Go(q),
        q == (Plain { pc: 158, l: d.l.update(6,(d.l[6]+2) as u64), paid: d.paid+8,
            x: Words::Put(pos,Box::new(Words::Empty)), ..d }),
{
    let q = Plain { pc: 158, l: d.l.update(6,(d.l[6]+2) as u64), paid: d.paid+8,
        x: Words::Put(pos,Box::new(Words::Empty)), ..d };
    assert(d.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    q
}

#[verifier::spinoff_prover]
proof fn body_pair(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, t: u64, i: u64) -> (q: Plain)
    requires body_scan_code(fs), native_token_code(fs), super::neg_code(fs,0),
        p.id == 27, p.pc == 142, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        t == p.l[5], i == p.l[6], held(p.h,t), i+1 < p.h[t as int].len() <= u64::MAX,
    ensures p.run(fs,bytes,30) == Turn::Go(q), ({
        let pos = p.h[t as int][i as int];
        let w = p.h[t as int][i+1];
        q == (Plain { pc: 158, l: p.l.update(7,pos).update(15,w).update(6,(i+2) as u64),
            x: Words::Put(pos,Box::new(Words::Empty)), paid: p.paid+49, ..p })
    }),
{
    let a = body_pair_arguments(fs,bytes,p,t,i);
    let b = header_token(fs,bytes,a,t,i);
    let pos = p.h[t as int][i as int];
    let d = body_select(fs,bytes,b,t,i,pos);
    let q = body_pair_advance(fs,bytes,d,pos);
    b.chain(fs,bytes,7,d,5);
    a.chain(fs,bytes,15,b,12);
    p.chain(fs,bytes,3,a,27);
    q
}

#[verifier::spinoff_prover]
proof fn body_unquoted(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64) -> (q: Plain)
    requires body_scan_code(fs), at_error_site(fs,bytes),
        p.id == 27, p.pc == 158, p.depth == 4, p.l.len() == 30,
        p.x == Words::Put(pos,Box::new(Words::Empty)), p.h.len() < u64::MAX, held(p.h,p.l[15]),
        p.h[p.l[15] as int].len() > 0, p.h[p.l[15] as int][0] != 96,
    ensures p.run(fs,bytes,15) == Turn::Go(q), ({
        let text = error_prefix()+crate::business_render::decimal(pos);
        q == (Plain { pc: 207, h: p.h.push(cells(text)), used: p.used+text.len(),
            l: p.l.update(16,p.h.len() as u64), x: Words::Empty, paid: p.paid+22, ..p })
    }),
{
    let a = header_error(fs,bytes,p,pos);
    let q = Plain { pc: 207, l: p.l.update(16,p.h.len() as u64),
        x: Words::Empty, paid: a.paid+13, ..a };
    assert(a.run(fs,bytes,7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,8); }
    p.chain(fs,bytes,8,a,7);
    q
}

/// A non-syntax word reaches the variable and literal dispatcher.
#[verifier::spinoff_prover]
proof fn body_nonkeyword(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), find_code(fs), p.id == 27, p.pc == 207, p.depth == 4,
        p.l.len() == 30, p.x == Words::Empty, absent(p.h,p.l[14],p.l[15]),
        p.h[p.l[14] as int].len() == 8,
    ensures p.run(fs,bytes,153) == Turn::Go(q),
        q == (Plain { pc: 381, l: p.l.update(19,8), paid: p.paid+264, ..p }),
{
    let e = Words::Empty;
    let a = Plain { pc: 209, paid: p.paid+2,
        x: Words::Put(p.l[15],Box::new(Words::Put(p.l[14],Box::new(e)))), ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    find_call(fs,bytes,a,p.l[14],p.l[15]);
    let b = gave(a,8,e,a.paid+254);
    let q = Plain { pc: 381, l: p.l.update(19,8), paid: b.paid+8, ..p };
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    a.chain(fs,bytes,146,b,5);
    p.chain(fs,bytes,2,a,151);
    q
}
}

verus! {
/// The cursor moves in pairs. Every slot refers to the original allocation,
/// even if several words have the same bytes.
pub(super) open spec fn body_words(h: Seq<Seq<u64>>, t: int, s: Seq<u8>) -> bool {
    let spans = native_spans(s,0);
    &&& 41 < t && t + spans.len() < h.len()
    &&& h[t].len() == 2*spans.len() && h[t].len() <= u64::MAX
    &&& forall |i:int| 0 <= i < spans.len() ==>
        lex_pair(h,t,s,2*i,t+1+i,#[trigger] spans[i])
}

#[verifier::spinoff_prover]
proof fn body_keep_words(h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, t: int, s: Seq<u8>)
    requires body_words(h,t,s), h.len() <= g.len(),
        forall |k:int| t <= k <= t+native_spans(s,0).len() ==> #[trigger] g[k] == h[k],
    ensures body_words(g,t,s),
{
    let v = native_spans(s,0);
    assert(g[t] == h[t]);
    assert forall |i:int| 0 <= i < v.len() implies
        lex_pair(g,t,s,2*i,t+1+i,#[trigger] v[i]) by {
        assert(lex_pair(h,t,s,2*i,t+1+i,v[i]));
        assert(g[t+1+i] == h[t+1+i]);
    }
}

/// The argument list contains references into the original word area. Neither
/// output nor the mutable nesting stack can be an entry in the syntax table.
pub(super) open spec fn body_tables(p: Plain, s: Seq<u8>) -> bool {
    let t = p.l[5] as int;
    let a = p.l[10] as int;
    let y = p.l[14] as int;
    let n = p.l[27] as int;
    &&& p.l.len() == 30 && p.l[1] == 41 && body_words(p.h,t,s)
    &&& t+native_spans(s,0).len() < a < n < p.h.len()
    &&& p.h[a].len() <= 64
    &&& forall |i:int| 0 <= i < p.h[a].len() ==>
        t < (#[trigger] p.h[a][i]) <= t+native_spans(s,0).len()
    &&& named_at(p.h,p.l[14],syntax_words()) && y != 41 && y != n
    &&& forall |i:int| 0 <= i < syntax_words().len() ==>
        (#[trigger] p.h[y][i]) != 41 && p.h[y][i] != n
}

/// A 94-byte output and an empty nest are distinct from the eight entries
/// and each nonempty syntax literal. No assumption on their addresses is needed.
#[verifier::spinoff_prover]
proof fn body_initial_tables(p: Plain, s: Seq<u8>)
    requires p.l.len() == 30, p.l[1] == 41, body_words(p.h,p.l[5] as int,s),
        p.l[5]+native_spans(s,0).len() < p.l[10] < p.l[27] < p.h.len(),
        named_at(p.h,p.l[14],syntax_words()), p.h[41].len() == 94,
        p.h[p.l[27] as int].len() == 0, native_spans(s,0).len() >= 3,
        p.h[p.l[10] as int] == seq![(p.l[5]+3) as u64],
    ensures body_tables(p,s),
{
    let y = p.l[14] as int;
    assert(p.h[y].len() == 8);
    assert forall |i:int| 0 <= i < syntax_words().len() implies
        (#[trigger] p.h[y][i]) != 41 && p.h[y][i] != p.l[27] by {
        let k = p.h[y][i] as int;
        assert(held(p.h,p.h[y][i]));
        assert(p.h[k] == cells(syntax_words()[i]));
        assert(0 < syntax_words()[i].len() < 94);
        assert(p.h[k].len() == syntax_words()[i].len());
    }
    let a = p.l[10] as int;
    assert forall |i:int| 0 <= i < p.h[a].len() implies
        p.l[5] < (#[trigger] p.h[a][i]) <= p.l[5]+native_spans(s,0).len() by {
        assert(i == 0 && p.h[a][0] == p.l[5]+3);
    }
}

/// Both a variable read and an end leave these handles in their original
/// slots. This also applies at an unmatched end, without implying a return.
pub(super) open spec fn body_preserved(p: Plain, q: Plain) -> bool {
    &&& q.l.len() == p.l.len() && p.l.len() == 30
    &&& q.l[1] == p.l[1] && q.l[5] == p.l[5] && q.l[10] == p.l[10]
    &&& q.l[14] == p.l[14] && q.l[27] == p.l[27] && p.h.len() <= q.h.len()
    &&& forall |i:int| 0 <= i < p.h.len() && i != 41 && i != p.l[27] ==>
        #[trigger] q.h[i] == p.h[i]
}

#[verifier::spinoff_prover]
pub(super) proof fn body_retain(p: Plain, q: Plain, s: Seq<u8>)
    requires body_tables(p,s), body_preserved(p,q),
    ensures body_tables(q,s), q.h[q.l[10] as int] == p.h[p.l[10] as int],
        q.h[q.l[14] as int] == p.h[p.l[14] as int], q.h[q.l[5] as int] == p.h[p.l[5] as int],
{
    let t = p.l[5] as int;
    let a = p.l[10] as int;
    let y = p.l[14] as int;
    assert forall |j:int| t <= j <= t+native_spans(s,0).len() implies
        #[trigger] q.h[j] == p.h[j] by {}
    body_keep_words(p.h,q.h,t,s);
    assert(q.h[a] == p.h[a] && q.h[y] == p.h[y]);
    assert forall |i:int| 0 <= i < syntax_words().len() implies held(q.h,#[trigger] q.h[y][i])
        && q.h[q.h[y][i] as int] == cells(syntax_words()[i]) by {
        let u = p.h[y][i];
        assert(held(p.h,u));
        assert(u != 41 && u != p.l[27]);
        assert(q.h[u as int] == p.h[u as int]);
    }
}

/// The cursor names an original pair exactly when the word index is in range.
#[verifier::spinoff_prover]
pub(super) proof fn body_at_cursor(p: Plain, s: Seq<u8>, i: int)
    requires body_tables(p,s), p.id == 27, p.pc == 142, p.l[6] == 2*i,
    ensures ({
        let v = native_spans(s,0);
        let t = p.l[5] as int;
        &&& (i < v.len() <==> p.l[6]+1 < p.h[t].len())
        &&& i < v.len() ==> lex_pair(p.h,t,s,p.l[6] as int,t+1+i,v[i])
    }),
{
    let v = native_spans(s,0);
    if i < v.len() {
        assert(lex_pair(p.h,p.l[5] as int,s,2*i,p.l[5]+1+i,v[i]));
    }
}

pub(super) open spec fn first_read_prefix(s: Seq<u8>) -> bool {
    arg_prefix(s) && s.len() >= 16 && s[14] == 97 && s[15] == 32
}

proof fn body_head_spans(s: Seq<u8>)
    requires row_alphabet(s), first_read_prefix(s),
    ensures native_spans(s,0) == seq![(1int,3int),(4int,7int),(8int,9int),
        (10int,11int),(12int,13int),(14int,15int)] + native_spans(s,15),
{
    first_spans(s);
    assert(s[7] == 32 && s[8] == 97 && s[9] == 32);
    assert(s[10] == 124 && s[11] == 32 && s[12] == 58 && s[13] == 32);
    arg_single(s,8);
    arg_single(s,10);
    arg_single(s,12);
    arg_single(s,14);
    assert(ext_equal(native_spans(s,0),seq![(1int,3int),(4int,7int),(8int,9int),
        (10int,11int),(12int,13int),(14int,15int)] + native_spans(s,15)));
}

pub(super) open spec fn body_token(h: Seq<Seq<u64>>, t: int) -> bool {
    &&& 41 < t && t+6 < h.len() && 12 <= h[t].len() <= u64::MAX
    &&& h[t][10] == 14 && h[t][11] == t+6 && h[t+6] == seq![97u64]
}

/// The two occurrences of a are different allocations of the same word.
#[verifier::spinoff_prover]
proof fn body_span(a: Plain, b: Plain, s: Seq<u8>)
    requires tokens_ready(a,b,s), row_alphabet(s), first_read_prefix(s),
        41 < a.h.len(), b.h.len() < u64::MAX,
    ensures body_token(b.h,a.h.len() as int),
{
    body_head_spans(s);
    let v = native_spans(s,0);
    let t = a.h.len() as int;
    assert(v.len() >= 6 && v[5] == (14int,15int));
    assert(lex_pair(b.h,t,s,10,t+6,v[5]));
    assert(ext_equal(cells(s.subrange(14,15)),seq![97u64]));
}

#[verifier::spinoff_prover]
proof fn body_inputs(a: Plain, b: Plain, c: Plain, d: Plain, e: Plain, p: Plain, s: Seq<u8>)
    requires tokens_ready(a,b,s), body_token(b.h,a.h.len() as int),
        declaration_ready(b,c), vars_ready(c,d), args_ready(d,e), body_ready(e,p),
        c.h.len() <= u64::MAX, d.l.len() == 30, d.l[10] == c.h.len(),
        p.l.len() == 30, p.l[1] == 41, p.l[5] == a.h.len(), p.l[10] == c.h.len(),
        p.l[27]+1 == p.h.len(), p.h[p.l[27] as int].len() == 0, p.h[41].len() == 94,
        p.h[p.l[10] as int] == seq![(a.h.len()+3) as u64], named_at(p.h,p.l[14],syntax_words()),
        forall |j:int| 0 <= j < e.h.len() && j != 41 ==> #[trigger] p.h[j] == e.h[j],
    ensures body_token(p.h,a.h.len() as int), body_tables(p,s),
{
    let t = a.h.len() as int;
    let m = native_spans(s,0).len() as int;
    assert(body_words(b.h,t,s));
    assert forall |i:int| t <= i <= t+m implies #[trigger] p.h[i] == b.h[i] by {
        assert(c.h[i] == b.h[i]);
        assert(d.h[i] == c.h[i] && e.h[i] == d.h[i] && p.h[i] == e.h[i]);
    }
    assert(m >= 6 && p.h[t] == b.h[t] && p.h[t+6] == b.h[t+6]);
    body_keep_words(b.h,p.h,t,s);
    body_initial_tables(p,s);
}

/// Only the template prefix fixes the next literal. The first read alone
/// imposes no condition on the bytes following its separator.
#[verifier::spinoff_prover]
proof fn body_zero(p: Plain, s: Seq<u8>)
    requires body_tables(p,s), p.id == 27, p.pc == 142, p.l[6] == 12,
        row_alphabet(s), first_read_prefix(s), s.len() >= 18, s[16] == 48, s[17] == 32,
    ensures lex_pair(p.h,p.l[5] as int,s,12,p.l[5]+7,(16int,17int)),
        p.h[p.l[5]+7] == seq![48u64],
{
    body_head_spans(s);
    arg_single(s,16);
    let v = native_spans(s,0);
    assert(v.len() >= 7 && v[6] == (16int,17int));
    body_at_cursor(p,s,6);
    assert(ext_equal(cells(s.subrange(16,17)),seq![48u64]));
}

/// The first word is a, different from all eight syntax entries.
proof fn body_syntax(h: Seq<Seq<u64>>, y: u64, w: u64)
    requires named_at(h,y,syntax_words()), held(h,w), h[w as int] == seq![97u64],
    ensures absent(h,y,w), h[y as int].len() == 8,
{
    let a = h[y as int];
    assert forall |j:int| 0 <= j < a.len() implies held(h,#[trigger] a[j])
        && h[a[j] as int] != h[w as int] by {
        assert(held(h,a[j]));
        assert(h[a[j] as int] == cells(syntax_words()[j]));
        assert(syntax_words()[j].len() > 0 && syntax_words()[j][0] != 97);
        assert(h[a[j] as int][0] == syntax_words()[j][0]);
    }
}

/// A body item is the actual (byte offset, word handle) pair under the cursor.
/// The syntax table lookup is derived from the item contents, not a branch flag.
pub(super) open spec fn read_pair(p: Plain, pos: u64, w: u64) -> bool {
    let t = p.l[5] as int;
    let i = p.l[6] as int;
    &&& p.id == 27 && p.pc == 142 && p.depth == 4 && p.l.len() == 30 && p.x == Words::Empty
    &&& p.h.len() < u64::MAX && held(p.h,p.l[5]) && i+1 < p.h[t].len() <= u64::MAX
    &&& p.h[t][i] == pos && p.h[t][i+1] == w && held(p.h,w)
    &&& p.h[w as int].len() > 0 && p.h[w as int][0] != 96
    &&& absent(p.h,p.l[14],w) && p.h[p.l[14] as int].len() == 8
}

pub(super) open spec fn read_diag(pos: u64) -> Seq<u64> {
    cells(error_prefix()+crate::business_render::decimal(pos))
}

proof fn read_absent(h: Seq<Seq<u64>>, list: u64, w: u64, text: Seq<u64>)
    requires absent(h,list,w),
    ensures absent(h.push(text),list,w),
{
    let g = h.push(text);
    let a = h[list as int];
    assert(g[list as int] == a);
    assert forall |i: int| 0 <= i < a.len() implies held(g,#[trigger] a[i])
        && g[a[i] as int] != g[w as int] by {
        assert(held(h,a[i]));
    }
}

#[verifier::spinoff_prover]
proof fn body_dispatch(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64, w: u64) -> (q: Plain)
    requires body_scan_code(fs), native_token_code(fs), super::neg_code(fs,0),
        at_error_site(fs,bytes), find_code(fs), read_pair(p,pos,w),
    ensures p.run(fs,bytes,198) == Turn::Go(q),
        q == (Plain { pc: 381, paid: p.paid+335, used: p.used+read_diag(pos).len(),
            l: p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
                .update(16,p.h.len() as u64).update(19,8), h: p.h.push(read_diag(pos)), ..p }),
{
    let a = body_pair(fs,bytes,p,p.l[5],p.l[6]);
    let b = body_unquoted(fs,bytes,a,pos);
    read_absent(p.h,p.l[14],w,read_diag(pos));
    let q = body_nonkeyword(fs,bytes,b);
    a.chain(fs,bytes,15,b,153);
    p.chain(fs,bytes,30,a,168);
    q
}
}

verus! {
/// The first successful lookup takes the early return of find.
pub(super) open spec fn first_key_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 455 < c.len() && find_code(fs)
    &&& fs[6].code@[14].kind == Kind::Local(Local::Get(2)) && fs[6].code@[15].kind == Kind::Return
    &&& c[381].kind == Kind::Local(Local::Get(15)) && c[382].kind == Kind::Local(Local::Push(0))
    &&& c[383].kind == Kind::Op(14) && c[384].kind == Kind::Local(Local::Push(62))
    &&& c[385].kind == Kind::Op(10) && c[386].kind == Kind::Local(Local::Set(21))
    &&& c[387].kind == Kind::Local(Local::Get(15)) && c[388].kind == Kind::Local(Local::Set(23))
    &&& c[389].kind == Kind::Local(Local::Get(21)) && c[390].kind == Kind::If(400)
    &&& c[400].kind == Kind::Local(Local::Get(10)) && c[401].kind == Kind::Local(Local::Get(23))
    &&& c[402].kind == Kind::Call(6) && c[403].kind == Kind::Local(Local::Set(20))
    &&& c[404].kind == Kind::Local(Local::Get(20)) && c[405].kind == Kind::Local(Local::Get(10))
    &&& c[406].kind == Kind::Op(13) && c[407].kind == Kind::Op(11) && c[408].kind == Kind::If(455)
    &&& c[409].kind == Kind::Local(Local::Get(21)) && c[410].kind == Kind::If(435)
}

/// Compare word contents in the visited prefix only. A later duplicate is immaterial.
/// A registered function table can be longer than the local variable table.
pub(super) open spec fn indexed_at(h: Seq<Seq<u64>>, list: u64, word: u64, j: u64) -> bool {
    let a = h[list as int];
    &&& held(h,list) && held(h,word) && j < a.len() <= u64::MAX
    &&& forall |i: int| 0 <= i <= j ==> held(h,#[trigger] a[i])
        && (h[a[i] as int] == h[word as int] <==> i == j)
}
pub(super) open spec fn first_at(h: Seq<Seq<u64>>, list: u64, word: u64, j: u64) -> bool {
    indexed_at(h,list,word,j) && h[list as int].len() <= 64
}

/// Each earlier comparison returns to PC 0. The first equal word takes PC 14.
proof fn read_key_scan(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, list: u64, word: u64, i: int, j: u64)
    -> (q: Plain)
    requires find_code(fs), indexed_at(p.h,list,word,j), p.id == 6, p.pc == 0, p.x == Words::Empty,
        p.l == seq![list,word,i as u64], 0 <= i <= j,
    ensures p.run(fs,bytes,(17*(j-i)+12) as nat) == Turn::Go(q),
        q == (Plain { pc: 14, l: seq![list,word,j], paid: p.paid+30*(j-i)+23, ..p }),
    decreases j-i,
{
    let a = find_test(fs,bytes,p,list,word,i);
    let v = p.h[list as int][i];
    assert(held(p.h,v) && (p.h[v as int] == p.h[word as int] <==> i == j));
    if i == j {
        let b = Plain { pc: 11, x: Words::Put(v,Box::new(Words::Empty)), paid: a.paid+6, ..a };
        assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
        let q = Plain { pc: 14, paid: b.paid+6, ..a };
        assert(b.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
        a.chain(fs,bytes,3,b,3);
        p.chain(fs,bytes,6,a,6);
        return q;
    }
    let c = find_next(fs,bytes,a,list,word,i);
    p.chain(fs,bytes,6,a,11);
    let q = read_key_scan(fs,bytes,c,list,word,i+1,j);
    p.chain(fs,bytes,17,c,(17*(j-i-1)+12) as nat);
    q
}

proof fn read_key_hit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, list: u64, word: u64, j: u64)
    requires first_key_code(fs), calls(fs,p,6), indexed_at(p.h,list,word,j),
        p.x == Words::Put(word,Box::new(Words::Put(list,Box::new(Words::Empty)))),
    ensures p.run(fs,bytes,(15+17*j) as nat) == Turn::Go(gave(p,j,Words::Empty,p.paid+26+30*j)),
{
    let e = Words::Empty;
    let a = find_enter(fs,bytes,p,list,word);
    let d = read_key_scan(fs,bytes,a,list,word,0,j);
    let q = gave(p,j,e,d.paid+1);
    assert(d.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    a.chain(fs,bytes,(12+17*j) as nat,d,2);
    p.chain(fs,bytes,1,a,(14+17*j) as nat);
}

/// The read arm keeps the original word handle and does not slice off a prefix.
proof fn read_key_word(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_key_code(fs), p.id == 27, p.pc == 381, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[15]), p.h[p.l[15] as int].len() > 0, p.h[p.l[15] as int][0] != 62,
    ensures p.run(fs,bytes,10) == Turn::Go(q),
        q == (Plain { pc: 400, l: p.l.update(21,0).update(23,p.l[15]), paid: p.paid+16, ..p }),
{
    let head = p.h[p.l[15] as int][0];
    let a = Plain { pc: 384, x: Words::Put(head,Box::new(Words::Empty)), paid: p.paid+6, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    let b = Plain { pc: 387, l: p.l.update(21,0), paid: a.paid+6, ..p };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let q = Plain { pc: 400, l: b.l.update(23,p.l[15]), paid: b.paid+4, ..b };
    assert(b.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    a.chain(fs,bytes,3,b,4);
    p.chain(fs,bytes,3,a,7);
    q
}

proof fn read_key_result(fs: Seq<Function>, bytes: Seq<u8>, c: Plain, j: u64) -> (q: Plain)
    requires first_key_code(fs), c.id == 27, c.pc == 403, c.l.len() == 30, c.l[21] == 0,
        c.x == Words::Put(j,Box::new(Words::Empty)),
        held(c.h,c.l[10]), j <= c.h[c.l[10] as int].len() <= 64,
        j == c.h[c.l[10] as int].len() ==> decimal_miss_site(fs[27].code@),
    ensures c.run(fs,bytes,8) == Turn::Go(q),
        q == (Plain { pc: if j < c.h[c.l[10] as int].len() { 435 } else { 460 }, l: c.l.update(20,j), x: Words::Empty, paid: c.paid+13, ..c }),
{
    let list = c.l[10];
    let e = Words::Empty;
    let l = c.l.update(20,j);
    let d = Plain { pc: 406, l, x: Words::Put(list,Box::new(Words::Put(j,Box::new(e)))),
        paid: c.paid+3, ..c };
    assert(c.run(fs,bytes,3) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,4); }
    let q = Plain { pc: if j < c.h[c.l[10] as int].len() { 435 } else { 460 }, l, x: e, paid: d.paid+10, ..c };
    assert(d.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    c.chain(fs,bytes,3,d,5);
    q
}

pub(super) proof fn read_key(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, j: u64) -> (q: Plain)
    requires first_key_code(fs), p.id == 27, p.pc == 381, p.depth == 4,
        p.l.len() == 30, p.x == Words::Empty, first_at(p.h,p.l[10],p.l[15],j),
        p.h[p.l[15] as int].len() > 0, p.h[p.l[15] as int][0] != 62,
    ensures p.run(fs,bytes,(35+17*j) as nat) == Turn::Go(q), p.leads(fs,bytes,Turn::Go(q)),
        q == (Plain { pc: 435, l: p.l.update(21,0).update(23,p.l[15]).update(20,j),
            paid: p.paid+57+30*j, ..p }),
{
    let e = Words::Empty;
    let list = p.l[10];
    let word = p.l[15];
    let a = read_key_word(fs,bytes,p);
    let x = Words::Put(word,Box::new(Words::Put(list,Box::new(e))));
    let b = Plain { pc: 402, x, paid: a.paid+2, ..a };
    assert(a.run(fs,bytes,2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,3); }
    read_key_hit(fs,bytes,b,list,word,j);
    let c = gave(b,j,e,b.paid+26+30*j);
    let q = read_key_result(fs,bytes,c,j);
    b.chain(fs,bytes,(15+17*j) as nat,c,8);
    a.chain(fs,bytes,2,b,(23+17*j) as nat);
    p.chain(fs,bytes,10,a,(25+17*j) as nat);
    q
}
}

use crate::business_render::decimal;

verus! {
/// Both the variable and the numeral branches use this exact call.
pub(super) open spec fn let_site(c: Seq<Instruction>, i: int) -> bool {
    &&& 0 <= i && i+4 <= usize::MAX && i+3 < c.len()
    &&& c[i].kind == Kind::Local(Local::Get(1)) && c[i+1].kind == Kind::Local(Local::Get(18))
    &&& c[i+2].kind == Kind::Call(24) && c[i+3].kind == Kind::Op(22)
}

/// The read and builtin paths both finish their result with output_line(";").
pub(super) open spec fn line_site(c: Seq<Instruction>, bytes: Seq<u8>, i: int) -> bool {
    &&& 0 <= i && i+4 <= usize::MAX && i+3 < c.len()
    &&& c[i].kind == Kind::Local(Local::Get(1)) && column_text(c[i+1].kind,bytes,seq![59u8])
    &&& c[i+2].kind == Kind::Call(13) && c[i+3].kind == Kind::Op(22)
}

pub(super) open spec fn first_emit_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let s = fs[20].code@;
    let t = fs[24].code@;
    let c = fs[27].code@;
    &&& 27 < fs.len() && fs[20].args == 2 && fs[20].slots == 2 && s.len() == 8
    &&& s[0].kind == Kind::Local(Local::Get(0)) && s[1].kind == Kind::Local(Local::Push(115))
    &&& s[2].kind == Kind::Op(16) && s[3].kind == Kind::Local(Local::Get(0))
    &&& s[4].kind == Kind::Local(Local::Get(1)) && s[5].kind == Kind::Op(21)
    &&& s[6].kind == Kind::Local(Local::Push(0)) && s[7].kind == Kind::Finish
    &&& fs[24].args == 2 && fs[24].slots == 2 && t.len() == 12
    &&& t[0].kind == Kind::Local(Local::Get(0)) && column_text(t[1].kind,bytes,seq![108u8,101,116,32])
    &&& t[2].kind == Kind::Op(17) && t[3].kind == Kind::Local(Local::Get(0))
    &&& t[4].kind == Kind::Local(Local::Get(1)) && t[5].kind == Kind::Call(20)
    &&& t[6].kind == Kind::Op(22) && t[7].kind == Kind::Local(Local::Get(0))
    &&& t[8].kind == Kind::Local(Local::Push(61)) && t[9].kind == Kind::Op(16)
    &&& t[10].kind == Kind::Local(Local::Push(0)) && t[11].kind == Kind::Finish
    &&& 634 < c.len() && c[142].kind == Kind::Loop
    &&& let_site(c,435)
    &&& c[439].kind == Kind::Local(Local::Get(1)) && c[440].kind == Kind::Local(Local::Push(114))
    &&& c[441].kind == Kind::Op(16) && c[442].kind == Kind::Local(Local::Get(1))
    &&& c[443].kind == Kind::Local(Local::Get(20)) && c[444].kind == Kind::Op(21)
    &&& c[445].kind == Kind::Local(Local::Get(18)) && c[446].kind == Kind::Local(Local::Push(1))
    &&& c[447].kind == Kind::Op(0) && c[448].kind == Kind::Local(Local::Set(18))
    &&& c[449].kind == Kind::End(None) && line_site(c,bytes,450) && c[454].kind == Kind::Else(625)
    &&& c[625].kind == Kind::Local(Local::Push(128)) && c[626].kind == Kind::Local(Local::Get(18))
    &&& c[627].kind == Kind::Op(11) && c[628].kind == Kind::If(632)
    &&& c[632].kind == Kind::End(None) && c[633].kind == Kind::End(None)
    &&& c[634].kind == Kind::End(Some(142))
}

/// The temporary and the local use the same decimal operation, with different register slots.
proof fn emit_read_number(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, prefix: u64, n: u64) -> (q: Plain)
    requires first_emit_code(fs,bytes), p.x == Words::Empty, 41 < p.h.len(),
        (p.id == 20 && p.pc == 0 && p.l == seq![41u64,n] && prefix == 115)
        || (p.id == 27 && p.pc == 439 && p.l.len() == 30 && p.l[1] == 41 && p.l[20] == n && prefix == 114),
    ensures p.run(fs,bytes,6) == Turn::Go(q),
        q == (Plain { pc: (p.pc+6) as usize, h: p.h.update(41,p.h[41].push(prefix)+cells(decimal(n))),
            used: p.used+1+decimal(n).len(), paid: p.paid+10, ..p }),
{
    let a = Plain { pc: (p.pc+3) as usize, h: p.h.update(41,p.h[41].push(prefix)),
        used: p.used+1, paid: p.paid+5, ..p };
    let q = Plain { pc: (p.pc+6) as usize, h: a.h.update(41,a.h[41]+cells(decimal(n))),
        used: a.used+decimal(n).len(), paid: a.paid+5, ..a };
    if p.id == 20 {
        assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    } else {
        assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    }
    if p.id == 20 {
        assert(a.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    } else {
        assert(a.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    }
    assert(ext_equal(q.h,p.h.update(41,q.h[41])));
    p.chain(fs,bytes,3,a,3);
    q
}

proof fn emit_read_s(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: u64) -> (q: Plain)
    requires first_emit_code(fs,bytes), calls(fs,p,20), 41 < p.h.len(),
        p.x == Words::Put(n,Box::new(Words::Put(41,Box::new(Words::Empty)))),
    ensures p.run(fs,bytes,9) == Turn::Go(q),
        q == (Plain { h: p.h.update(41,p.h[41].push(115)+cells(decimal(n))),
            used: p.used+1+decimal(n).len(),
            ..gave(p,0,Words::Empty,p.paid+13) }),
{
    let e = Words::Empty;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 20, pc: 0, l: seq![41u64,n], x: e, depth: p.depth+1, rest, paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by {
        reveal_with_fuel(top,3);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(a.l,p.turn(fs,bytes)->Go_0.l));
    }
    let b = emit_read_number(fs,bytes,a,115,n);
    let q = Plain { h: b.h, used: b.used, ..gave(p,0,e,b.paid+1) };
    assert(b.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    a.chain(fs,bytes,6,b,2);
    p.chain(fs,bytes,1,a,8);
    q
}

#[verifier::spinoff_prover]
proof fn emit_read_let(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), p.id == 27, let_site(fs[27].code@,p.pc as int), p.depth == 4,
        p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,24) == Turn::Go(q), ({
        let s = seq![108u64,101,116,32];
        q == (Plain { pc: (p.pc+4) as usize,
            h: p.h.push(s).update(41,((p.h[41]+s).push(115)+cells(decimal(p.l[18]))).push(61)),
            used: p.used+10+decimal(p.l[18]).len(), paid: p.paid+34, ..p })
    }),
{
    let e = Words::Empty;
    let x = Words::Put(p.l[18],Box::new(Words::Put(41,Box::new(e))));
    let call = Plain { pc: (p.pc+2) as usize, x, paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(call)) by { reveal_with_fuel(Plain::run,3); }
    let rest = Frames::Above { id: 27, pc: (p.pc+2) as usize, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 24, pc: 0, l: seq![41u64,p.l[18]], depth: 5, rest, paid: p.paid+4, ..p };
    assert(call.run(fs,bytes,1) == Turn::Go(a)) by {
        reveal_with_fuel(top,3);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(a.l,call.turn(fs,bytes)->Go_0.l));
    }
    let s = seq![108u64,101,116,32];
    assert(ext_equal(cells(seq![108u8,101,116,32]),s));
    let b = Plain { pc: 5, x, h: p.h.push(s).update(41,p.h[41]+s), used: p.used+8, paid: a.paid+7, ..a };
    assert(a.run(fs,bytes,5) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,6); }
    let c = emit_read_s(fs,bytes,b,p.l[18]);
    let d = Plain { pc: 10, x: e, h: c.h.update(41,c.h[41].push(61)),
        used: c.used+1, paid: c.paid+7, ..c };
    assert(c.run(fs,bytes,4) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,5); }
    let q = Plain { pc: (p.pc+4) as usize, h: d.h, used: d.used, paid: d.paid+3, ..p };
    assert(d.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    assert(ext_equal(q.h,p.h.push(s).update(41,q.h[41])));
    c.chain(fs,bytes,4,d,3);
    b.chain(fs,bytes,9,c,7);
    a.chain(fs,bytes,5,b,16);
    call.chain(fs,bytes,1,a,21);
    p.chain(fs,bytes,2,call,22);
    q
}

proof fn emit_read_rhs(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), p.id == 27, p.pc == 439, p.x == Words::Empty,
        p.l.len() == 30, p.l[1] == 41, p.l[18] < u64::MAX, 41 < p.h.len(),
    ensures p.run(fs,bytes,11) == Turn::Go(q),
        q == (Plain { pc: 450, l: p.l.update(18,(p.l[18]+1) as u64),
            h: p.h.update(41,p.h[41].push(114)+cells(decimal(p.l[20]))),
            used: p.used+1+decimal(p.l[20]).len(), paid: p.paid+17, ..p }),
{
    let a = emit_read_number(fs,bytes,p,114,p.l[20]);
    let q = Plain { pc: 450, l: p.l.update(18,(p.l[18]+1) as u64), paid: a.paid+7, ..a };
    assert(a.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    p.chain(fs,bytes,6,a,5);
    q
}

/// Pass the newly allocated semicolon, above the original destination, to output_line.
proof fn emit_read_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires nt_helpers(fs), 27 < fs.len(), p.id == 27, p.depth == 4,
        line_site(fs[27].code@,bytes,p.pc as int),
        p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,17) == Turn::Go(q),
        q == (Plain { pc: (p.pc+4) as usize, h: p.h.push(seq![59u64]).update(41,p.h[41].push(59).push(10)),
            paid: p.paid+22, used: p.used+3, ..p }),
{
    let t = p.h.len() as u64;
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc: (p.pc+2) as usize, h: p.h.push(seq![59u64]), x, paid: p.paid+2, used: p.used+1, ..p };
    assert(ext_equal(cells(seq![59u8]),seq![59u64]));
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let b = nt_line(fs,bytes,a,t);
    assert(ext_equal(p.h[41]+a.h[t as int],p.h[41].push(59)));
    let q = Plain { pc: (p.pc+4) as usize, h: b.h, paid: b.paid+2, used: b.used, ..p };
    assert(b.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    a.chain(fs,bytes,14,b,1);
    p.chain(fs,bytes,2,a,15);
    q
}

/// The guard tests 128 < height after the increment, so height 128 still returns to the loop.
proof fn emit_read_loop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), p.id == 27, p.x == Words::Empty,
        p.pc == 454 || (p.pc == 624 && fs[27].code@[624].kind == Kind::End(None)),
        p.l.len() == 30, p.l[18] <= 128,
    ensures p.run(fs,bytes,8) == Turn::Go(q), q == (Plain { pc: 142, paid: p.paid+7, ..p }),
{
    let a = Plain { pc: 632, paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let q = Plain { pc: 142, ..a };
    assert(a.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    p.chain(fs,bytes,5,a,3);
    q
}

pub(super) open spec fn first_emit_text() -> Seq<u64> {
    seq![108u64,101,116,32,115,48,61,114,48,59,10]
}

pub(super) open spec fn read_text(d: u64, j: u64) -> Seq<u64> {
    seq![108u64,101,116,32,115]+cells(decimal(d))+seq![61u64,114]+cells(decimal(j))+seq![59u64,10]
}

/// At PC435 the stack height names the temporary and the lookup result names the local.
#[verifier::spinoff_prover]
pub(super) proof fn emit_read(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), nt_helpers(fs), p.id == 27, p.pc == 435,
        p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        p.l[18] < 128, p.l[20] < 64, 41 < p.h.len(), p.h.len()+2 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(q)), p.run(fs,bytes,60) == Turn::Go(q),
        q == (Plain { pc: 142, l: p.l.update(18,(p.l[18]+1) as u64),
            h: p.h.push(seq![108u64,101,116,32]).push(seq![59u64])
                .update(41,p.h[41]+read_text(p.l[18],p.l[20])),
            used: p.used+14+decimal(p.l[18]).len()+decimal(p.l[20]).len(), paid: p.paid+80, ..p }),
{
    let a = emit_read_let(fs,bytes,p);
    let b = emit_read_rhs(fs,bytes,a);
    let c = emit_read_line(fs,bytes,b);
    let q = emit_read_loop(fs,bytes,c);
    assert(ext_equal(q.h,p.h.push(seq![108u64,101,116,32]).push(seq![59u64]).update(41,q.h[41])));
    assert(ext_equal(q.h[41],p.h[41]+read_text(p.l[18],p.l[20])));
    b.chain(fs,bytes,17,c,8);
    a.chain(fs,bytes,11,b,25);
    p.chain(fs,bytes,24,a,36);
    assert(p.run(fs,bytes,60) == Turn::Go(q));
    q
}
}

verus! {
pub(super) open spec fn first_body_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    body_scan_code(fs) && first_key_code(fs) && first_emit_code(fs,bytes)
}

/// The diagnostic is a fresh buffer. In particular it cannot supply any
/// of the handles needed to establish a hit in the old variable table.
proof fn read_push(h: Seq<Seq<u64>>, list: u64, w: u64, j: u64, text: Seq<u64>)
    requires first_at(h,list,w,j),
    ensures first_at(h.push(text),list,w,j),
{
    let g = h.push(text);
    let a = h[list as int];
    assert(g[list as int] == a);
    assert forall |i: int| 0 <= i <= j implies held(g,#[trigger] a[i])
        && (g[a[i] as int] == g[w as int] <==> i == j) by {
        assert(held(h,a[i]));
        assert(g[a[i] as int] == h[a[i] as int]);
    }
}

pub(super) open spec fn read_cells(pos: u64, d: u64, j: u64) -> nat {
    37 + decimal(pos).len() + decimal(d).len() + decimal(j).len()
}

proof fn read_space(pos: u64, d: u64, j: u64)
    requires d < 128, j < 64,
    ensures read_diag(pos).len() == 23 + decimal(pos).len(), read_cells(pos,d,j) <= 62,
{
    crate::business_bounds::decimal_word(pos);
    assert(decimal(d).len() <= 3 && decimal(j).len() <= 2) by {
        reveal_with_fuel(decimal,3);
    }
}

/// One ordinary read, including the lookup and the return to the same loop.
/// The word and its position are constrained by the actual cursor. Only the
/// prefix up to the first match is inspected, even when the list is longer.
#[verifier::spinoff_prover]
pub(super) proof fn body_read(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64, w: u64, j: u64)
    -> (q: Plain)
    requires first_body_code(fs,bytes), read_head_code(fs,bytes), nt_helpers(fs),
        read_pair(p,pos,w), p.h[w as int][0] != 62, first_at(p.h,p.l[10],w,j),
        p.l[18] < 128, p.l[1] == 41, 41 < p.h.len(), p.h.len()+3 <= u64::MAX,
    ensures p.run(fs,bytes,(293+17*j) as nat) == Turn::Go(q), ({
        let l = p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
            .update(16,p.h.len() as u64).update(19,8).update(21,0).update(23,w)
            .update(20,j).update(18,(p.l[18]+1) as u64);
        let h = p.h.push(read_diag(pos)).push(seq![108u64,101,116,32]).push(seq![59u64]);
        q == (Plain { l, h: h.update(41,p.h[41]+read_text(p.l[18],j)),
            paid: p.paid+472+30*j, used: p.used+read_cells(pos,p.l[18],j), ..p })
    }),
        body_preserved(p,q),
        q.l[6] == p.l[6]+2, q.l[18] == p.l[18]+1, q.l[20] == j,
        q.paid <= p.paid+2362, q.used <= p.used+62, q.h.len() == p.h.len()+3,
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(first_emit_code);
    hide(read_text);
    let a = body_dispatch(fs,bytes,p,pos,w);
    read_push(p.h,p.l[10],w,j,read_diag(pos));
    let b = read_key(fs,bytes,a,j);
    let q = emit_read(fs,bytes,b);
    read_space(pos,p.l[18],j);
    assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] q.h[i] == p.h[i] by {}
    a.chain(fs,bytes,(35+17*j) as nat,b,60);
    p.chain(fs,bytes,198,a,(95+17*j) as nat);
    q
}

pub(super) open spec fn body_diag() -> Seq<u64> { read_diag(14) }

pub(super) open spec fn read_result(p: Plain, q: Plain) -> bool {
    let w = (p.l[5]+6) as u64;
    let l = p.l.update(7,14).update(15,w).update(6,12).update(16,p.h.len() as u64)
        .update(19,8).update(21,0).update(23,w).update(20,0).update(18,1);
    let h = p.h.push(body_diag()).push(seq![108u64,101,116,32]).push(seq![59u64]);
    q == (Plain { l, h: h.update(41,p.h[41]+first_emit_text()),
        paid: p.paid+472, used: p.used+41, ..p })
}

/// One complete trip through the actual body loop. Neither the value of
/// find nor the selected branch is part of the input contract.
#[verifier::spinoff_prover]
proof fn body_first_read(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_body_code(fs,bytes), read_head_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 142, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.h.len()+3 <= u64::MAX, p.l[1] == 41, p.l[6] == 10, p.l[18] == 0,
        body_token(p.h,p.l[5] as int), arg_words(p.h,p.l[5] as int),
        named_at(p.h,p.l[14],syntax_words()), held(p.h,p.l[10]),
        p.h[p.l[10] as int] == seq![(p.l[5]+3) as u64],
    ensures p.run(fs,bytes,293) == Turn::Go(q), read_result(p,q),
        q.l[15] != p.h[p.l[10] as int][0], q.h[q.l[15] as int] == seq![97u64],
        q.l[20] == 0, q.l[21] == 0, q.l[18] == 1, q.l[6] == 12,
        q.h.len() == p.h.len()+3, q.h[41] == p.h[41]+first_emit_text(),
        forall |j:int| 0 <= j < p.h.len() && j != 41 ==> #[trigger] q.h[j] == p.h[j],
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(first_emit_code);
    let t = p.l[5] as int;
    let w = (t+6) as u64;
    let list = p.l[10];
    let a = p.h[list as int];
    assert(a[0] == t+3 && p.h[t+3] == p.h[t+6]);
    assert forall |i: int| 0 <= i <= 0 implies held(p.h,#[trigger] a[i])
        && (p.h[a[i] as int] == p.h[w as int] <==> i == 0) by {}
    body_syntax(p.h,p.l[14],w);
    let q = body_read(fs,bytes,p,14,w,0);
    assert(read_cells(14,0,0) == 41) by { reveal_with_fuel(decimal,2); }
    assert(ext_equal(read_text(0,0),first_emit_text()));
    q
}
}

verus! {
/// Ordinary mode and addresses shared by the declaration loop, together
/// with the suspended machine caller on this execution.
pub(super) open spec fn carried_layout(q: Plain) -> bool {
    &&& q.l.len() == 30 && q.l[2] == 0
    &&& q.l[4] == q.l[3]+1 && q.l[5] == q.l[3]+35 && q.l[14] == q.l[12]+2
    &&& match q.rest {
        Frames::Above { id, pc, x, .. } => id == 28 && pc == 41 && x == Words::Empty,
        Frames::Bottom => false,
    }
}

/// The token array starts at the end of the native heap. The syntax
/// table is the third allocation after all tokens, before any variables.
#[verifier::spinoff_prover]
proof fn layout_after_read(fs: Seq<Function>, m: Plain, a: Plain, b: Plain, c: Plain,
    d: Plain, e: Plain, f: Plain, q: Plain, source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>)
    requires native_ready(fs,m,a,source,wrapper,header), tokens_ready(a,b,source+wrapper),
        declaration_ready(b,c), vars_ready(c,d), args_ready(d,e), body_ready(e,f),
        read_result(f,q), c.h.len() <= u64::MAX,
    ensures carried_layout(q),
{
    hide(named_at);
    hide(entries);
    hide(cells);
    hide(lex_pair);
    hide(native_spans);
    let n = b.h.len() as int;
    assert(c.l[12] == n && c.l[14] == n+2);
    assert(f.l[2] == 0 && f.l[3] == m.h.len() && f.l[4] == m.h.len()+1);
    assert(f.l[5] == a.h.len() && f.l[12] == n && f.l[14] == n+2);
    assert(q.rest == a.rest);
}

/// Reach the next body item from the original ordinary entry. Keep the
/// pre-read state for consumers that need the exact append or the old heap.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_first_read(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
        first_read_prefix(source+wrapper), syntax_code(fs,bytes), read_head_code(fs,bytes),
        identifier_head(fs,w), chars_code(fs,w), find_code(fs), vars_code(fs),
        arg_read_code(fs,bytes), arg_store_code(fs), arg_end_code(fs),
        hdr_code(fs,bytes), first_body_code(fs,bytes),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i:int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        r.1.id == 27, r.1.pc == 142, r.1.l[6] == 10, r.1.l[18] == 0,
        r.1.h[41] == cells(header).push(10)+hdr_text(), r.1.h[41].len() == 94,
        r.1.run(fs,bytes,293) == Turn::Go(r.2), read_result(r.1,r.2),
        first_pending(r.2,source+wrapper),
        carried_layout(r.2),
        body_tables(r.1,source+wrapper), body_tables(r.2,source+wrapper),
        42 < r.2.l[3], r.2.l[4] == r.2.l[3]+1, entries(r.2.h,r.2.l[3] as int,15),
        ({
            let text = source+wrapper;
            text.len() >= 18 && text[16] == 48 && text[17] == 32 ==>
                lex_pair(r.2.h,r.2.l[5] as int,text,12,r.2.l[5]+7,(16int,17int))
                && r.2.h[r.2.l[5]+7] == seq![48u64]
        }),
        r.2.id == 27, r.2.pc == 142, r.2.depth == 4, r.2.x == Words::Empty, r.2.l.len() == 30,
        r.2.l[1] == 41, r.2.l[6] == 12, r.2.l[7] == 14, r.2.l[18] == 1, r.2.l[19] == 8,
        r.2.l[20] == 0, r.2.l[21] == 0, r.2.l[15] == r.2.l[5]+6, r.2.l[23] == r.2.l[15],
        r.2.h[r.2.l[10] as int] == seq![(r.2.l[5]+3) as u64],
        r.2.h[r.2.l[15] as int] == seq![97u64], r.2.h[r.2.l[5]+3] == seq![97u64],
        r.2.h[r.2.l[16] as int] == body_diag(), r.2.h[r.2.l[27] as int] == seq![],
        r.2.h[41] == r.1.h[41]+first_emit_text(), r.2.h[41].len() == 105,
        r.2.paid <= 272_234_702, r.2.used <= 4_167_665+table.len(), r.2.h.len() <= 595_150,
        within(500_000_000,r.2), r.2.h[1] == cells(s), r.2.h[2] == cells(table),
        r.2.h[4].len() == 0, r.2.h[5].len() == 0, named_at(r.2.h,7,names()),
        bound_rows(s,r.2.h[42],nodes,obs,views),
        forall |i:int| 0 <= i < r.1.h.len() && i != 41 ==> #[trigger] r.2.h[i] == r.1.h[i],
        surely(fs,bytes,500_000_000,v[8],r.0+293,Turn::Go(r.2)),
        exists |p:Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+293) == Turn::Go(r.2),
{
    hide(mode_block);
    hide(body_words);
    hide(body_tables);
    hide(loaded);
    hide(legal_source);
    hide(identifier_head);
    hide(vars_code);
    hide(find_code);
    hide(tokens_ready);
    hide(first_pending);
    hide(carried_layout);
    hide(vars_ready);
    hide(ordered_publication_code);
    hide(args_ready);
    hide(arg_words);
    hide(poised);
    hide(Plain::run);
    hide(surely);
    hide(hdr_start_code);
    hide(hdr_param_code);
    hide(hdr_tail_code);
    hide(arg_read_code);
    hide(arg_store_code);
    hide(arg_end_code);
    hide(lexical_code);
    hide(read_head_code);
    hide(chars_code);
    hide(syntax_code);
    hide(entries);
    hide(named_at);
    hide(body_scan_code);
    hide(first_emit_code);
    hide(first_key_code);
    hide(declaration_ready);
    hide(body_ready);
    let (k,m,a,ns,b,n,c,t,d,u,e,f) = ordinary_body(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,
        render,parent,pc,nodes,obs,views,source,wrapper,header);
    nt_helpers_from_ordered(fs,bytes,main,id,ordered,render);
    body_span(a,b,source+wrapper);
    body_inputs(a,b,c,d,e,f,source+wrapper);
    pending_at_header(a,b,c,d,e,f,source+wrapper);
    assert(held(f.h,f.l[10]));
    let q = body_first_read(fs,bytes,f);
    layout_after_read(fs,m,a,b,c,d,e,f,q,source,wrapper,header);
    keep_pending(f,q,source+wrapper);
    retain_entries(f.h,q.h,f.l[3] as int,15);
    assert(body_preserved(f,q));
    body_retain(f,q,source+wrapper);
    let text = source+wrapper;
    if text.len() >= 18 && text[16] == 48 && text[17] == 32 {
        body_zero(q,text);
    }
    assert(q.h[42] == f.h[42]);
    assert(q.h[f.l[10] as int] == f.h[f.l[10] as int]);
    assert(q.h[f.l[27] as int] == f.h[f.l[27] as int]);
    assert(q.h[f.l[5]+3] == f.h[f.l[5]+3]);
    assert(f.h[f.l[5]+3] == seq![97u64]) by { reveal(arg_words); }
    assert forall |i:int| 0 <= i < m.h.len() && i != 41 implies #[trigger] q.h[i] == m.h[i] by {
        assert(q.h[i] == f.h[i]);
    }
    dictionary_survives(m.h,q.h);
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,q));
    let steps = k+373+ns+n+t+u+79;
    let p = choose |p: Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(m)
        && p.run(fs,bytes,k+373) == Turn::Go(a)
        && p.run(fs,bytes,k+373+ns) == Turn::Go(b)
        && p.run(fs,bytes,k+373+ns+n) == Turn::Go(c)
        && p.run(fs,bytes,k+373+ns+n+t) == Turn::Go(d)
        && p.run(fs,bytes,k+373+ns+n+t+u) == Turn::Go(e)
        && p.run(fs,bytes,k+373+ns+n+t+u+79) == Turn::Go(f);
    assert(p.run(fs,bytes,steps) == Turn::Go(f));
    p.chain(fs,bytes,steps,f,293);
    assert(p.run(fs,bytes,steps+293) == Turn::Go(q));
    carry(fs,bytes,500_000_000,v[8],p,Turn::Go(q),steps+293);
    (steps,f,q)
}
}

verus! {
/// Each pair of syntax entries differs in one of the first two bytes.
/// The condition is on the bytes behind the actual input token.
pub(super) open spec fn control_key(k: u64, word: Seq<u64>) -> bool {
    k < 7 && word == cells(syntax_words()[k as int])
}

#[verifier::spinoff_prover]
proof fn syntax_index(h: Seq<Seq<u64>>, y: u64, w: u64, k: u64)
    requires named_at(h,y,syntax_words()), held(h,w), control_key(k,h[w as int]),
    ensures first_at(h,y,w,k),
{
    let a = h[y as int];
    assert forall |i:int| 0 <= i <= k implies held(h,#[trigger] a[i])
        && (h[a[i] as int] == h[w as int] <==> i == k) by {
        assert(held(h,a[i]));
        let u = syntax_words()[i];
        let v = syntax_words()[k as int];
        assert(h[a[i] as int] == cells(u));
        if i != k {
            assert(u.len() > 0 && v.len() > 0);
            if u[0] == v[0] {
                assert(i == 2 && k == 3);
                assert(cells(u)[1] != cells(v)[1]);
            } else {
                assert(cells(u)[0] != cells(v)[0]);
            }
        }
    }
}

/// Find the real syntax index of the current control word. All cases
/// reuse the exact first-match loop that also finds variables.
#[verifier::spinoff_prover]
proof fn control_lookup(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64) -> (q: Plain)
    requires body_scan_code(fs), first_key_code(fs), p.id == 27, p.pc == 207, p.depth == 4,
        p.l.len() == 30, p.x == Words::Empty, named_at(p.h,p.l[14],syntax_words()),
        held(p.h,p.l[15]),
        control_key(k,p.h[p.l[15] as int]),
    ensures p.run(fs,bytes,(18+17*k) as nat) == Turn::Go(q),
        q == (Plain { pc: 211, l: p.l.update(19,k), paid: p.paid+29+30*k, ..p }),
{
    let e = Words::Empty;
    let a = Plain { pc: 209, paid: p.paid+2,
        x: Words::Put(p.l[15],Box::new(Words::Put(p.l[14],Box::new(e)))), ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    syntax_index(p.h,p.l[14],p.l[15],k);
    read_key_hit(fs,bytes,a,p.l[14],p.l[15],k);
    let b = gave(a,k,e,a.paid+26+30*k);
    let q = Plain { pc: 211, l: p.l.update(19,k), paid: b.paid+1, ..p };
    assert(b.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    a.chain(fs,bytes,(15+17*k) as nat,b,1);
    p.chain(fs,bytes,2,a,(16+17*k) as nat);
    q
}
}

verus! {
/// Each comparison tests the same syntax index. A mismatch skips the arm.
pub(super) open spec fn end_test(c: Seq<Instruction>, i: int, k: u64, to: usize) -> bool {
    &&& 0 <= i && i+3 < c.len()
    &&& c[i].kind == Kind::Local(Local::Get(19)) && c[i+1].kind == Kind::Local(Local::Push(k))
    &&& c[i+2].kind == Kind::Op(10) && c[i+3].kind == Kind::If(to)
}

pub(super) open spec fn end_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 634 < c.len()
    &&& c[215].kind == Kind::Local(Local::Get(18)) && c[216].kind == Kind::Local(Local::Get(19))
    &&& c[217].kind == Kind::Local(Local::Push(0)) && c[218].kind == Kind::Op(10)
    &&& c[219].kind == Kind::Local(Local::Get(19)) && c[220].kind == Kind::Local(Local::Push(4))
    &&& c[221].kind == Kind::Op(10) && c[222].kind == Kind::Op(8)
    &&& c[223].kind == Kind::Local(Local::Get(19)) && c[224].kind == Kind::Local(Local::Push(6))
    &&& c[225].kind == Kind::Op(10) && c[226].kind == Kind::Op(8) && c[227].kind == Kind::Op(10)
    &&& c[228].kind == Kind::Call(0) && c[229].kind == Kind::If(233)
    &&& c[233].kind == Kind::Local(Local::Push(0)) && c[234].kind == Kind::Local(Local::Set(18))
    &&& end_test(c,235,6,251) && end_test(c,251,0,263) && end_test(c,263,1,275)
    &&& c[275].kind == Kind::Local(Local::Push(64)) && c[276].kind == Kind::Local(Local::Get(27))
    &&& c[277].kind == Kind::Op(13) && c[278].kind == Kind::Op(11) && c[279].kind == Kind::If(283)
    &&& end_test(c,283,2,316) && end_test(c,316,3,338)
    &&& c[320].kind == Kind::Local(Local::Get(27)) && c[321].kind == Kind::Op(13)
    &&& c[322].kind == Kind::Call(0) && c[323].kind == Kind::If(327)
    &&& c[324].kind == Kind::Local(Local::Get(16)) && c[325].kind == Kind::Op(23)
    &&& c[327].kind == Kind::Local(Local::Get(27)) && c[328].kind == Kind::Local(Local::Get(27))
    &&& c[329].kind == Kind::Op(13) && c[330].kind == Kind::Local(Local::Push(1))
    &&& c[331].kind == Kind::Op(1) && c[332].kind == Kind::Op(18)
    &&& c[333].kind == Kind::Local(Local::Get(1)) && column_text(c[334].kind,bytes,seq![125u8])
    &&& c[335].kind == Kind::Call(13) && c[336].kind == Kind::Op(22) && c[337].kind == Kind::End(None)
    &&& end_test(c,338,4,347) && end_test(c,347,5,380)
    &&& c[380].kind == Kind::Else(633) && c[633].kind == Kind::End(None)
    &&& c[634].kind == Kind::End(Some(142))
}

/// Syntax index three requires no operand. Both disjunctions are zero.
#[verifier::spinoff_prover]
proof fn end_stack(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), end_code(fs,bytes), super::neg_code(fs,0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[18] == 0, p.l[19] == 3,
    ensures p.run(fs,bytes,25) == Turn::Go(q), q == (Plain { pc: 235, paid: p.paid+48, ..p }),
{
    let e = Words::Empty;
    let z = Words::Put(0,Box::new(e));
    let zz = Words::Put(0,Box::new(z));
    let a = Plain { pc: 215, paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let b = Plain { pc: 219, x: zz, paid: a.paid+7, ..a };
    assert(a.run(fs,bytes,4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,5); }
    assert((0u64 | 0u64) == 0u64) by (compute);
    let c = Plain { pc: 223, paid: b.paid+10, ..b };
    assert(b.run(fs,bytes,4) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,5); }
    let d = Plain { pc: 228, x: Words::Put(1,Box::new(e)), paid: c.paid+14, ..c };
    assert(c.run(fs,bytes,5) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,6); }
    header_not(fs,bytes,d);
    let f = gave(d,0,e,d.paid+7);
    let q = Plain { pc: 235, paid: f.paid+3, ..p };
    assert(ext_equal(p.l.update(18,0),p.l));
    assert(f.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    d.chain(fs,bytes,5,f,3);
    c.chain(fs,bytes,5,d,8);
    b.chain(fs,bytes,4,c,13);
    a.chain(fs,bytes,4,b,17);
    p.chain(fs,bytes,4,a,21);
    q
}

proof fn end_compare(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64, to: usize) -> (q: Plain)
    requires p.id == 27, p.pc <= 347, p.l.len() == 30, p.x == Words::Empty,
        27 < fs.len(), end_test(fs[27].code@,p.pc as int,k,to),
    ensures p.run(fs,bytes,4) == Turn::Go(q),
        q == (Plain { pc: if k == p.l[19] { (p.pc+4) as usize } else { to }, paid: p.paid+7, ..p }),
{
    let q = Plain { pc: if k == p.l[19] { (p.pc+4) as usize } else { to }, paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    q
}

/// Dispatch to end only after checking the depth limit on the current nest.
proof fn end_select(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires end_code(fs,bytes), p.id == 27, p.pc == 235, p.l.len() == 30, p.l[19] == 3,
        p.x == Words::Empty, held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= 64,
    ensures p.run(fs,bytes,25) == Turn::Go(q), q == (Plain { pc: 320, paid: p.paid+45, ..p }),
{
    let a = end_compare(fs,bytes,p,6,251);
    let b = end_compare(fs,bytes,a,0,263);
    let c = end_compare(fs,bytes,b,1,275);
    let d = Plain { pc: 283, paid: c.paid+10, ..c };
    assert(c.run(fs,bytes,5) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,6); }
    let e = end_compare(fs,bytes,d,2,316);
    let q = end_compare(fs,bytes,e,3,338);
    d.chain(fs,bytes,4,e,4);
    c.chain(fs,bytes,5,d,8);
    b.chain(fs,bytes,4,c,13);
    a.chain(fs,bytes,4,b,17);
    p.chain(fs,bytes,4,a,21);
    q
}

/// Inspect the current length before subtracting. An empty nest takes the diagnostic branch.
#[verifier::spinoff_prover]
proof fn end_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), end_code(fs,bytes), super::neg_code(fs,0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[18] == 0, p.l[19] == 3, held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= 64,
    ensures p.run(fs,bytes,58) == Turn::Go(q),
        q == (Plain { pc: if p.h[p.l[27] as int].len() == 0 { 324 } else { 327 }, paid: p.paid+105, ..p }),
{
    let a = end_stack(fs,bytes,p);
    let b = end_select(fs,bytes,a);
    let n = p.h[p.l[27] as int].len();
    let c = Plain { pc: 322, x: Words::Put(n as u64,Box::new(Words::Empty)), paid: b.paid+4, ..b };
    assert(b.run(fs,bytes,2) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,3); }
    let d = gave(c,if n == 0 { 1 } else { 0 },Words::Empty,c.paid+7);
    assert(c.run(fs,bytes,5) == Turn::Go(d)) by {
        reveal_with_fuel(top,2);
        reveal_with_fuel(Plain::run,6);
    }
    let q = Plain { pc: if n == 0 { 324 } else { 327 }, paid: d.paid+1, ..p };
    assert(d.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    c.chain(fs,bytes,5,d,1);
    b.chain(fs,bytes,2,c,6);
    a.chain(fs,bytes,25,b,8);
    p.chain(fs,bytes,25,a,33);
    q
}

proof fn end_empty(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires body_scan_code(fs), end_code(fs,bytes), super::neg_code(fs,0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[18] == 0, p.l[19] == 3, held(p.h,p.l[27]), p.h[p.l[27] as int].len() == 0,
    ensures p.run(fs,bytes,60) == Turn::Fail(p.l[16],Plain { pc: 325, paid: p.paid+108, ..p }),
{
    let a = end_guard(fs,bytes,p);
    let q = Plain { pc: 325, paid: p.paid+108, ..p };
    assert(a.run(fs,bytes,2) == Turn::Fail(p.l[16],q)) by { reveal_with_fuel(Plain::run,3); }
    p.chain(fs,bytes,58,a,2);
}

/// Remove exactly the final entry, leaving any outer nesting in place.
proof fn end_cut(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires p.id == 27, p.pc == 327, p.x == Words::Empty, p.l.len() == 30,
        held(p.h,p.l[27]), 0 < p.h[p.l[27] as int].len() <= 64,
        end_code(fs,bytes),
    ensures p.run(fs,bytes,6) == Turn::Go(q), ({
        let n = p.l[27] as int;
        q == (Plain { pc: 333, h: p.h.update(n,p.h[n].take(p.h[n].len()-1)), paid: p.paid+13, ..p })
    }),
{
    let n = p.l[27] as int;
    let q = Plain { pc: 333, h: p.h.update(n,p.h[n].take(p.h[n].len()-1)), paid: p.paid+13, ..p };
    assert(p.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
    q
}

/// Pass the new closing brace to output_line and discard the return value.
proof fn end_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires end_code(fs,bytes), nt_helpers(fs), p.id == 27, p.pc == 333, p.depth == 4,
        p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,17) == Turn::Go(q),
        q == (Plain { pc: 337, h: p.h.push(seq![125u64]).update(41,p.h[41].push(125).push(10)),
            paid: p.paid+22, used: p.used+3, ..p }),
{
    let t = p.h.len() as u64;
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc: 335, h: p.h.push(seq![125u64]), x, paid: p.paid+2, used: p.used+1, ..p };
    assert(ext_equal(cells(seq![125u8]),seq![125u64]));
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let b = nt_line(fs,bytes,a,t);
    assert(ext_equal(p.h[41]+a.h[t as int],p.h[41].push(125)));
    let q = Plain { pc: 337, h: b.h, paid: b.paid+2, used: b.used, ..p };
    assert(b.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    a.chain(fs,bytes,14,b,1);
    p.chain(fs,bytes,2,a,15);
    q
}

/// Neither return nor break applies. The syntax arm jumps over the non-keyword dispatcher.
proof fn end_loop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires end_code(fs,bytes), p.id == 27, p.pc == 337, p.l.len() == 30, p.l[19] == 3,
        p.x == Words::Empty,
    ensures p.run(fs,bytes,12) == Turn::Go(q), q == (Plain { pc: 142, paid: p.paid+14, ..p }),
{
    let a = Plain { pc: 338, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,2); }
    let b = end_compare(fs,bytes,a,4,347);
    let c = end_compare(fs,bytes,b,5,380);
    let q = Plain { pc: 142, ..c };
    assert(c.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    b.chain(fs,bytes,4,c,3);
    a.chain(fs,bytes,4,b,7);
    p.chain(fs,bytes,1,a,11);
    q
}

/// After the syntax lookup, a matching end consumes one nesting entry, appends a
/// closing brace and LF to the target, and preserves the surrounding nesting.
pub(super) proof fn end_body(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), end_code(fs,bytes), super::neg_code(fs,0), nt_helpers(fs),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[1] == 41, p.l[18] == 0, p.l[19] == 3, 41 < p.h.len() < u64::MAX,
        held(p.h,p.l[27]), p.l[27] != 41, 0 < p.h[p.l[27] as int].len() <= 64,
    ensures p.run(fs,bytes,93) == Turn::Go(q), ({
        let n = p.l[27] as int;
        let h = p.h.update(n,p.h[n].take(p.h[n].len()-1));
        q == (Plain { pc: 142, h: h.push(seq![125u64]).update(41,p.h[41].push(125).push(10)),
            paid: p.paid+154, used: p.used+3, ..p })
    }),
{
    let a = end_guard(fs,bytes,p);
    let b = end_cut(fs,bytes,a);
    let c = end_line(fs,bytes,b);
    let q = end_loop(fs,bytes,c);
    b.chain(fs,bytes,17,c,12);
    a.chain(fs,bytes,6,b,29);
    p.chain(fs,bytes,58,a,35);
    q
}
}

verus! {
/// Read the control word and position from the current token pair.
/// Syntax is looked up in the original table before the nesting buffer changes.
#[verifier::spinoff_prover]
proof fn control_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64, w: u64, k: u64) -> (q: Plain)
    requires body_scan_code(fs), read_head_code(fs,bytes), first_key_code(fs),
        p.id == 27, p.pc == 142, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[5]), p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX,
        p.h[p.l[5] as int][p.l[6] as int] == pos, p.h[p.l[5] as int][p.l[6]+1] == w,
        held(p.h,w), p.h.len() < u64::MAX,
        control_key(k,p.h[w as int]),
        named_at(p.h,p.l[14],syntax_words()),
    ensures p.run(fs,bytes,(63+17*k) as nat) == Turn::Go(q),
        q == (Plain { pc: 211, paid: p.paid+100+30*k, used: p.used+read_diag(pos).len(),
            l: p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
                .update(16,p.h.len() as u64).update(19,k), h: p.h.push(read_diag(pos)), ..p }),
{
    let a = body_pair(fs,bytes,p,p.l[5],p.l[6]);
    let b = body_unquoted(fs,bytes,a,pos);
    let names = p.l[14] as int;
    let table = p.h[names];
    assert(b.h[names] == table);
    assert forall |i: int| 0 <= i < syntax_words().len() implies held(b.h,#[trigger] table[i])
        && b.h[table[i] as int] == cells(syntax_words()[i]) by {
        assert(held(p.h,table[i]));
    }
    let q = control_lookup(fs,bytes,b,k);
    a.chain(fs,bytes,15,b,(18+17*k) as nat);
    p.chain(fs,bytes,30,a,(33+17*k) as nat);
    q
}

/// One complete iteration, or the first explicit failure on an unmatched end.
#[verifier::spinoff_prover]
pub(super) proof fn end_item(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64, w: u64)
    -> (q: Plain)
    requires body_scan_code(fs), read_head_code(fs,bytes), first_key_code(fs),
        end_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 142, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[5]), p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX,
        p.h[p.l[5] as int][p.l[6] as int] == pos, p.h[p.l[5] as int][p.l[6]+1] == w,
        held(p.h,w), p.h[w as int] == seq![101u64,110,100], named_at(p.h,p.l[14],syntax_words()),
        p.l[1] == 41, 41 < p.h.len(), p.h.len()+2 <= u64::MAX, p.l[18] == 0,
        held(p.h,p.l[27]), p.l[27] != 41, p.h[p.l[27] as int].len() <= 64,
    ensures ({
        let n = p.l[27] as int;
        let l = p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
            .update(16,p.h.len() as u64).update(19,3);
        let h = p.h.push(read_diag(pos));
        let used = p.used+read_diag(pos).len();
        if p.h[n].len() == 0 {
            &&& p.run(fs,bytes,174) == Turn::Fail(p.h.len() as u64,q)
            &&& q == (Plain { pc: 325, l, h, used, paid:p.paid+298, ..p })
        } else {
            let g = h.update(n,p.h[n].take(p.h[n].len()-1));
            &&& p.run(fs,bytes,207) == Turn::Go(q)
            &&& q == (Plain { l, h:g.push(seq![125u64]).update(41,p.h[41].push(125).push(10)),
                paid:p.paid+344, used:used+3, ..p })
        }
    }),
        body_preserved(p,q),
        q.l[6] == p.l[6]+2, q.h[q.l[16] as int] == read_diag(pos),
        q.h.len() <= p.h.len()+2, q.paid <= p.paid+344, q.used <= p.used+46,
        forall |i:int| 0 <= i < p.h.len() && i != 41 && i != p.l[27] ==> #[trigger] q.h[i] == p.h[i],
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(end_code);
    hide(first_key_code);
    assert(ext_equal(cells(syntax_words()[3]),seq![101u64,110,100]));
    let a = control_enter(fs,bytes,p,pos,w,3);
    let n = p.l[27] as int;
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    if p.h[n].len() == 0 {
        end_empty(fs,bytes,a);
        p.chain(fs,bytes,114,a,60);
        Plain { pc: 325, paid:a.paid+108, ..a }
    } else {
        let b = end_body(fs,bytes,a);
        p.chain(fs,bytes,114,a,93);
        assert forall |i:int| 0 <= i < p.h.len() && i != 41 && i != n implies
            #[trigger] b.h[i] == p.h[i] by {}
        b
    }
}
}

verus! {
/// A failed lookup skips the binding check when the word is not a write.
pub(super) open spec fn decimal_miss_site(c: Seq<Instruction>) -> bool {
    456 < c.len() && c[455].kind == Kind::Local(Local::Get(21)) && c[456].kind == Kind::If(460)
}

pub(super) open spec fn decimal_path(fs: Seq<Function>, w: Parser) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 476 < c.len() && w.between == 1 && w.number == 3
    &&& decimal_miss_site(c)
    &&& c[460].kind == Kind::Local(Local::Get(15)) && c[461].kind == Kind::Local(Local::Push(0))
    &&& c[462].kind == Kind::Op(14) && c[463].kind == Kind::Local(Local::Push(48))
    &&& c[464].kind == Kind::Local(Local::Push(57)) && c[465].kind == Kind::Call(w.between)
    &&& c[466].kind == Kind::If(485) && let_site(c,467)
    &&& c[471].kind == Kind::Local(Local::Get(1)) && c[472].kind == Kind::Local(Local::Get(15))
    &&& c[473].kind == Kind::Local(Local::Push(0)) && c[474].kind == Kind::Local(Local::Push(10))
    &&& c[475].kind == Kind::Local(Local::Get(16)) && c[476].kind == Kind::Call(w.number)
}


#[verifier::spinoff_prover]
proof fn unbound_key(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires first_key_code(fs), decimal_path(fs,w), p.id == 27, p.pc == 381,
        p.depth == 4, p.l.len() == 30, p.x == Words::Empty, absent(p.h,p.l[10],p.l[15]),
        p.h[p.l[10] as int].len() <= 64, p.h[p.l[15] as int].len() > 0,
        p.h[p.l[15] as int][0] != 62,
    ensures ({
        let m = p.h[p.l[10] as int].len();
        &&& p.run(fs,bytes,30+17*m) == Turn::Go(q)
        &&& q == (Plain { pc: 460, paid: p.paid+45+30*m,
            l: p.l.update(21,0).update(23,p.l[15]).update(20,m as u64), ..p })
    }),
{
    let a = read_key_word(fs,bytes,p);
    let list = p.l[10];
    let token = p.l[15];
    let m = p.h[list as int].len();
    let x = Words::Put(token,Box::new(Words::Put(list,Box::new(Words::Empty))));
    let b = Plain { pc: 402, paid: a.paid+2, x, ..a };
    assert(a.run(fs,bytes,2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,3); }
    find_call(fs,bytes,b,list,token);
    let c = gave(b,m as u64,Words::Empty,b.paid+14+30*m);
    let q = read_key_result(fs,bytes,c,m as u64);
    b.chain(fs,bytes,17*m+10,c,8);
    a.chain(fs,bytes,2,b,17*m+18);
    p.chain(fs,bytes,10,a,17*m+20);
    q
}

#[verifier::spinoff_prover]
proof fn digit_branch(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires decimal_path(fs,w), helper_code(fs,bytes,w), p.id == 27, p.pc == 460,
        p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[15]), p.h[p.l[15] as int].len() > 0,
    ensures p.leads(fs,bytes,Turn::Go(q)), q == (Plain { pc: if 48 <= p.h[p.l[15] as int][0] <= 57 { 467 } else { 485 }, paid: p.paid+42, ..p }),
        p.run(fs,bytes,25) == Turn::Go(q),
{
    let v = p.h[p.l[15] as int][0];
    let e = Words::Empty;
    let x = Words::Put(57,Box::new(Words::Put(48,Box::new(Words::Put(v,Box::new(e))))));
    let a = Plain { pc: 465, paid: p.paid+8, x, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    between_call(fs,bytes,w,a,e,v,48,57);
    let b = gave(a,if 48 <= v <= 57 { 1 } else { 0 },e,a.paid+33);
    let q = Plain { pc: if 48 <= v <= 57 { 467 } else { 485 }, paid: b.paid+1, ..p };
    one_step(fs,bytes,b,q);
    assert(b.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    a.chain(fs,bytes,19,b,1);
    p.chain(fs,bytes,5,a,20);
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}
}

verus! {
/// number is called with a fresh diagnostic and the original word. Its
/// result will sit on top of the output handle, even if the value is zero.
spec fn decimal_args(token: u64, err: u64) -> Words {
    Words::Put(err,Box::new(Words::Put(10,Box::new(Words::Put(0,
        Box::new(Words::Put(token,Box::new(Words::Put(41,Box::new(Words::Empty))))))))))
}

pub(super) open spec fn decimal_open(h: Seq<Seq<u64>>, d: u64) -> Seq<Seq<u64>> {
    let s = seq![108u64,101,116,32];
    h.push(s).update(41,((h[41]+s).push(115)+cells(decimal(d))).push(61))
}

#[verifier::spinoff_prover]
proof fn decimal_prepare(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), decimal_path(fs,w),
        p.id == 27, p.pc == 467, p.depth == 4, p.l.len() == 30, p.l[1] == 41,
        41 < p.h.len() < u64::MAX, p.x == Words::Empty,
    ensures p.run(fs,bytes,29) == Turn::Go(q),
        q == (Plain { pc: 476, x: decimal_args(p.l[15],p.l[16]),
            h: decimal_open(p.h,p.l[18]), paid: p.paid+39,
            used: p.used+10+decimal(p.l[18]).len(), ..p }),
{
    let a = emit_read_let(fs,bytes,p);
    let q = Plain { pc: 476, x: decimal_args(p.l[15],p.l[16]), paid: a.paid+5, ..a };
    assert(a.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    p.chain(fs,bytes,24,a,5);
    q
}

pub(super) open spec fn unbound_slots(p: Plain, pos: u64, token: u64) -> Seq<u64> {
    p.l.update(7,pos).update(15,token).update(6,(p.l[6]+2) as u64)
        .update(16,p.h.len() as u64).update(19,8).update(21,0).update(23,token)
        .update(20,p.h[p.l[10] as int].len() as u64)
}

spec fn decimal_enter(p: Plain, pos: u64, token: u64) -> Plain {
    Plain { pc: 476, x: decimal_args(token,p.h.len() as u64), l: unbound_slots(p,pos,token),
        h: decimal_open(p.h.push(read_diag(pos)),p.l[18]),
        paid: p.paid+461+30*p.h[p.l[10] as int].len(),
        used: p.used+read_diag(pos).len()+10+decimal(p.l[18]).len(), ..p }
}

pub(super) open spec fn decimal_entry(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    first_body_code(fs,bytes) && read_head_code(fs,bytes) && decimal_path(fs,w)
        && helper_code(fs,bytes,w) && number_code(fs,bytes,w)
}

pub(super) open spec fn decimal_input(p: Plain, pos: u64, token: u64, text: Seq<u8>) -> bool {
    &&& read_pair(p,pos,token) && token != 41 && p.l[1] == 41 && 41 < p.h.len()
    &&& p.h.len()+3 <= u64::MAX && p.l[18] < 128
    &&& absent(p.h,p.l[10],token) && p.h[p.l[10] as int].len() <= 64
    &&& 0 < text.len() <= u64::MAX && p.h[token as int] == cells(text)
    &&& 48 <= text[0] <= 57
}

#[verifier::spinoff_prover]
proof fn decimal_start(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, pos: u64,
    token: u64, text: Seq<u8>)
    requires decimal_entry(fs,bytes,w), decimal_input(p,pos,token,text),
    ensures ({
        let q = decimal_enter(p,pos,token);
        &&& p.leads(fs,bytes,Turn::Go(q)) && q.h[token as int] == cells(text)
        &&& q.h[p.h.len() as int] == read_diag(pos)
        &&& q.h.len() == p.h.len()+2 && q.l.len() == 30 && q.l[1] == 41 && q.l[18] == p.l[18]
        &&& forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i]
    }),
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(first_emit_code);
    let a = body_dispatch(fs,bytes,p,pos,token);
    assert(p.h[token as int][0] == text[0]);
    read_absent(p.h,p.l[10],token,read_diag(pos));
    let b = unbound_key(fs,bytes,w,a);
    let c = digit_branch(fs,bytes,w,b);
    let q = decimal_prepare(fs,bytes,w,c);
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    assert(q == decimal_enter(p,pos,token));
    assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] q.h[i] == p.h[i] by {}
}
}

verus! {
pub(super) open spec fn decimal_suffix_body(fs: Seq<Function>) -> bool {
    let s = fs[14].code@;
    &&& 14 < fs.len() && fs[14].args == 3 && fs[14].slots == 3 && s.len() == 9
    &&& s[0].kind == Kind::Local(Local::Get(0)) && s[1].kind == Kind::Local(Local::Get(1))
    &&& s[2].kind == Kind::Op(21) && s[3].kind == Kind::Local(Local::Get(0))
    &&& s[4].kind == Kind::Local(Local::Get(2)) && s[5].kind == Kind::Call(13)
    &&& s[6].kind == Kind::Op(22) && s[7].kind == Kind::Local(Local::Push(0))
    &&& s[8].kind == Kind::Finish
}

pub(super) open spec fn decimal_suffix_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && decimal_suffix_body(fs)
    &&& 624 < c.len() && column_text(c[477].kind,bytes,seq![117u8,54,52,59])
    &&& c[478].kind == Kind::Call(14) && c[479].kind == Kind::Op(22)
    &&& c[480].kind == Kind::Local(Local::Get(18)) && c[481].kind == Kind::Local(Local::Push(1))
    &&& c[482].kind == Kind::Op(0) && c[483].kind == Kind::Local(Local::Set(18))
    &&& c[484].kind == Kind::Else(624) && c[624].kind == Kind::End(None)
}

/// The three arguments of suffix are destination, number and text handle.
proof fn decimal_suffix_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, val: u64, t: u64)
    -> (q: Plain)
    requires decimal_suffix_body(fs), nt_helpers(fs), p.id == 14, p.pc == 0,
        p.depth <= 125, p.x == Words::Empty, p.l == seq![41u64,val,t], 41 < t < p.h.len(),
    ensures p.run(fs,bytes,19) == Turn::Go(q),
        q == (Plain { pc: 6, x: Words::Put(0,Box::new(Words::Empty)),
            h: p.h.update(41,(p.h[41]+cells(decimal(val))+p.h[t as int]).push(10)),
            used: p.used+decimal(val).len()+p.h[t as int].len()+1, paid: p.paid+25, ..p }),
{
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc: 5, x, h: p.h.update(41,p.h[41]+cells(decimal(val))),
        used: p.used+decimal(val).len(), paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let q = nt_line(fs,bytes,a,t);
    assert(ext_equal(q.h,p.h.update(41,q.h[41])));
    p.chain(fs,bytes,5,a,14);
    q
}

/// Both native_header and native call suffix, then drop its return value.
/// Two calls inside suffix lead to output_line and its newline helper.
proof fn decimal_suffix_call(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: u64, t: u64)
    -> (q: Plain)
    requires decimal_suffix_body(fs), nt_helpers(fs), 14 < p.id < fs.len(), p.depth <= 124, p.pc+2 <= usize::MAX,
        p.pc+1 < fs[p.id as int].code@.len(), fs[p.id as int].code@[p.pc as int].kind == Kind::Call(14),
        fs[p.id as int].code@[p.pc+1].kind == Kind::Op(22),
        p.x == Words::Put(t,Box::new(Words::Put(i,Box::new(Words::Put(41,Box::new(Words::Empty)))))),
        41 < t < p.h.len(),
    ensures p.run(fs,bytes,24) == Turn::Go(q),
        q == (Plain { pc: (p.pc+2) as usize, x: Words::Empty,
            h: p.h.update(41,(p.h[41]+cells(decimal(i))+p.h[t as int]).push(10)),
            used: p.used+decimal(i).len()+p.h[t as int].len()+1, paid: p.paid+33, ..p }),
{
    let e = Words::Empty;
    let rest = Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: 14, pc: 0, l: seq![41u64,i,t], x: e, depth: p.depth+1, rest, paid: p.paid+3, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by {
        reveal_with_fuel(top,4);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(a.l,p.turn(fs,bytes)->Go_0.l));
    }
    let b = decimal_suffix_line(fs,bytes,a,i,t);
    let q = Plain { pc: (p.pc+2) as usize, x: e, h: b.h, used: b.used, paid: b.paid+5, ..p };
    assert(b.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    a.chain(fs,bytes,19,b,4);
    p.chain(fs,bytes,1,a,23);
    q
}

/// The else skips the nonnumeric path and reaches the enclosing end.
proof fn decimal_suffix_next(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires decimal_suffix_code(fs,bytes), first_emit_code(fs,bytes), p.id == 27,
        p.pc == 480, p.x == Words::Empty, p.l.len() == 30, p.l[18] < 128,
    ensures p.run(fs,bytes,13) == Turn::Go(q),
        q == (Plain { pc: 142, l: p.l.update(18,(p.l[18]+1) as u64), paid: p.paid+14, ..p }),
{
    let a = Plain { pc: 624, l: p.l.update(18,(p.l[18]+1) as u64), paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let q = emit_read_loop(fs,bytes,a);
    p.chain(fs,bytes,5,a,8);
    q
}

/// The returned value supplies the number. The literal contributes four
/// fresh cells, four copied cells and a newline on the destination.
#[verifier::spinoff_prover]
pub(super) proof fn decimal_suffix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, val: u64)
    -> (q: Plain)
    requires decimal_suffix_code(fs,bytes), first_emit_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 477, p.depth == 4, p.l.len() == 30, p.l[1] == 41,
        p.l[18] < 128, 41 < p.h.len() < u64::MAX,
        p.x == Words::Put(val,Box::new(Words::Put(41,Box::new(Words::Empty)))),
    ensures p.run(fs,bytes,38) == Turn::Go(q),
        q == (Plain { pc: 142, x: Words::Empty, l: p.l.update(18,(p.l[18]+1) as u64),
            h: p.h.push(seq![117u64,54,52,59])
                .update(41,p.h[41]+cells(decimal(val))+seq![117u64,54,52,59,10]),
            used: p.used+9+decimal(val).len(), paid: p.paid+48, ..p }),
{
    hide(first_emit_code);
    hide(nt_helpers);
    let t = p.h.len() as u64;
    let text = seq![117u64,54,52,59];
    assert(ext_equal(cells(seq![117u8,54,52,59]),text));
    let a = Plain { pc: 478, x: Words::Put(t,Box::new(p.x)), h: p.h.push(text),
        used: p.used+4, paid: p.paid+1, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,2); }
    let d = decimal_suffix_call(fs,bytes,a,val,t);
    let q = decimal_suffix_next(fs,bytes,d);
    assert(ext_equal(q.h,p.h.push(text).update(41,q.h[41])));
    assert(ext_equal(q.h[41],p.h[41]+cells(decimal(val))+seq![117u64,54,52,59,10]));
    a.chain(fs,bytes,24,d,13);
    p.chain(fs,bytes,1,a,37);
    q
}
}

verus! {
pub(super) open spec fn local_values_left() -> Seq<u8> {
    seq![b'l', b'e', b't', b' ', b'm', b'u', b't', b' ', b'r']
}

pub(super) open spec fn local_values_right() -> Seq<u8> {
    seq![b'=', b'0', b'u', b'6', b'4', b';']
}

pub(super) open spec fn local_values_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[25].code@;
    &&& hdr_tail_code(fs,bytes) && decimal_suffix_body(fs)
    &&& c[71].kind == Kind::Local(Local::Get(0)) && column_text(c[72].kind,bytes,local_values_left())
    &&& c[73].kind == Kind::Op(17) && c[74].kind == Kind::Local(Local::Get(0))
    &&& c[75].kind == Kind::Local(Local::Get(5)) && column_text(c[76].kind,bytes,local_values_right())
    &&& c[77].kind == Kind::Call(14) && c[78].kind == Kind::Op(22)
    &&& c[79].kind == Kind::Local(Local::Get(5)) && c[80].kind == Kind::Local(Local::Push(1))
    &&& c[81].kind == Kind::Op(0) && c[82].kind == Kind::Local(Local::Set(5))
    &&& c[83].kind == Kind::End(Some(64))
}

pub(super) open spec fn local_values_line(i: u64) -> Seq<u64> {
    (cells(local_values_left()) + cells(decimal(i)) + cells(local_values_right())).push(10)
}

pub(super) open spec fn local_values_text(i: u64, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] }
    else { local_values_line(i) + local_values_text((i+1) as u64,(n-1) as nat) }
}

pub(super) open spec fn local_values_fresh(n: nat) -> Seq<Seq<u64>>
    decreases n,
{
    if n == 0 { seq![] }
    else { seq![cells(local_values_left()),cells(local_values_right())] + local_values_fresh((n-1) as nat) }
}

/// Each iteration allocates both literal buffers. The decimal digits and
/// newline go straight to the original destination.
#[verifier::spinoff_prover]
proof fn local_values_write(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires local_values_code(fs,bytes), nt_helpers(fs), p.id == 25, p.pc == 71, p.depth == 5,
        p.x == Words::Empty, p.l.len() == 6, p.l[0] == 41, 41 < p.h.len(), p.h.len()+2 <= u64::MAX,
    ensures p.run(fs,bytes,30) == Turn::Go(q), ({
        let line = local_values_line(p.l[5]);
        q == (Plain { pc: 79,
            h: p.h.push(cells(local_values_left())).push(cells(local_values_right())).update(41,p.h[41]+line),
            used: p.used+15+line.len(), paid: p.paid+41, ..p })
    }),
{
    hide(nt_helpers);
    hide(decimal_suffix_body);
    let i = p.l[5];
    let left = cells(local_values_left());
    let right = cells(local_values_right());
    let a = Plain { pc: 74, h: p.h.push(left).update(41,p.h[41]+left),
        used: p.used+18, paid: p.paid+5, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    let t = a.h.len() as u64;
    let x = Words::Put(t,Box::new(Words::Put(i,Box::new(Words::Put(41,Box::new(Words::Empty))))));
    let b = Plain { pc: 77, x, h: a.h.push(right), used: a.used+6, paid: a.paid+3, ..a };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let q = decimal_suffix_call(fs,bytes,b,i,t);
    assert(ext_equal(q.h[41],p.h[41]+local_values_line(i)));
    assert(ext_equal(q.h,p.h.push(left).push(right).update(41,q.h[41])));
    a.chain(fs,bytes,3,b,24);
    p.chain(fs,bytes,3,a,27);
    q
}

#[verifier::spinoff_prover]
proof fn local_values_one(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires local_values_code(fs,bytes), nt_helpers(fs), p.id == 25, p.pc == 64, p.depth == 5,
        p.x == Words::Empty, p.l.len() == 6, p.l[0] == 41, p.l[5] < p.l[3] <= 64,
        41 < p.h.len(), p.h.len()+2 <= u64::MAX,
    ensures p.run(fs,bytes,40) == Turn::Go(q), ({
        let i = p.l[5];
        let line = local_values_line(i);
        &&& line.len() == 16+decimal(i).len() && line.len() <= 18
        &&& q == (Plain { l: p.l.update(5,(i+1) as u64),
            h: p.h.push(cells(local_values_left())).push(cells(local_values_right())).update(41,p.h[41]+line),
            used: p.used+15+line.len(), paid: p.paid+56, ..p })
    }),
{
    hide(nt_helpers);
    hide(decimal_suffix_body);
    let i = p.l[5];
    let a = Plain { pc: 71, paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let b = local_values_write(fs,bytes,a);
    let q = Plain { pc: 64, l: p.l.update(5,(i+1) as u64), paid: b.paid+7, ..b };
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    assert(decimal(i).len() <= 2) by { reveal_with_fuel(decimal,2); }
    a.chain(fs,bytes,30,b,5);
    p.chain(fs,bytes,5,a,35);
    q
}
}

verus! {
/// Stop before testing equality at PC64. With no locals this costs zero
/// steps and leaves the heap untouched.
#[verifier::spinoff_prover]
pub(super) proof fn local_values(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires local_values_code(fs,bytes), nt_helpers(fs), p.id == 25, p.pc == 64, p.depth == 5,
        p.x == Words::Empty, p.l.len() == 6, p.l[0] == 41, p.l[5] <= p.l[3] <= 64,
        41 < p.h.len(), p.h.len()+2*(p.l[3]-p.l[5]) <= u64::MAX,
    ensures ({
        let n = (p.l[3]-p.l[5]) as nat;
        let text = local_values_text(p.l[5],n);
        let fresh = local_values_fresh(n);
        &&& p.run(fs,bytes,40*n) == Turn::Go(q)
        &&& text.len() <= 18*n && fresh.len() == 2*n
        &&& q == (Plain { l: p.l.update(5,p.l[3]), h: (p.h+fresh).update(41,p.h[41]+text),
            used: p.used+15*n+text.len(), paid: p.paid+56*n, ..p })
    }),
    decreases p.l[3]-p.l[5],
{
    hide(local_values_code);
    hide(nt_helpers);
    hide(Plain::turn);
    let n = (p.l[3]-p.l[5]) as nat;
    let text = local_values_text(p.l[5],n);
    let fresh = local_values_fresh(n);
    if n == 0 {
        assert(ext_equal(p.l,p.l.update(5,p.l[3])));
        assert(ext_equal(p.h[41],p.h[41]+text));
        assert(ext_equal(p.h,(p.h+fresh).update(41,p.h[41]+text)));
        return p;
    }
    let a = local_values_one(fs,bytes,p);
    let q = local_values(fs,bytes,a);
    assert(ext_equal(q.l,p.l.update(5,p.l[3])));
    assert(ext_equal(q.h[41],p.h[41]+text));
    assert(ext_equal(q.h,(p.h+fresh).update(41,q.h[41])));
    p.chain(fs,bytes,40,a,40*((n-1) as nat));
    q
}
}

verus! {
/// Execute the original decimal parser. In particular, the assignment
/// prefix is already on the output on either of its error paths.
#[verifier::spinoff_prover]
proof fn decimal_parse(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, pos: u64,
    token: u64, text: Seq<u8>) -> (q: Plain)
    requires decimal_entry(fs,bytes,w), decimal_input(p,pos,token,text),
    ensures ({
        let a = decimal_enter(p,pos,token);
        let n = crate::numeral(text,0,text.len() as int,10) as u64;
        &&& q.h == a.h && q.used == a.used && q.paid <= a.paid+230*text.len()+40
        &&& q.h.len() == p.h.len()+2 && q.h[p.h.len() as int] == read_diag(pos)
        &&& forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i]
        &&& if crate::number_valid(text,0,10) {
            &&& p.leads(fs,bytes,Turn::Go(q))
            &&& q == gave(a,n,Words::Put(41,Box::new(Words::Empty)),q.paid)
            &&& q.l.len() == 30 && q.l[1] == 41 && q.l[18] == p.l[18]
        } else {
            &&& p.leads(fs,bytes,Turn::Fail(p.h.len() as u64,q))
            &&& q.id == w.number && q.pc == super::number_progress::number_site(text,0,10,0)
        }
    }),
{
    hide(Plain::run);
    hide(read_head_code);
    hide(first_emit_code);
    hide(decimal_open);
    decimal_start(fs,bytes,w,p,pos,token,text);
    let a = decimal_enter(p,pos,token);
    let rest = Words::Put(41,Box::new(Words::Empty));
    assert(calls(fs,a,w.number));
    let q = super::number_progress::number_call(fs,bytes,w,a,rest,text,token,0,10,p.h.len() as u64);
    if crate::number_valid(text,0,10) {
        p.follow(fs,bytes,a,Turn::Go(q));
    } else {
        p.follow(fs,bytes,a,Turn::Fail(p.h.len() as u64,q));
    }
    q
}

pub(super) open spec fn decimal_text(d: u64, n: u64) -> Seq<u64> {
    seq![108u64,101,116,32,115]+cells(decimal(d))+seq![61u64]
        +cells(decimal(n))+seq![117u64,54,52,59,10]
}

/// Quantify the complete iteration independently of spelling. For example,
/// leading zeroes affect parser cost but do not add digits to the output.
#[verifier::spinoff_prover]
pub(super) proof fn decimal_item(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    pos: u64, token: u64, text: Seq<u8>) -> (q: Plain)
    requires decimal_entry(fs,bytes,w), decimal_suffix_code(fs,bytes), nt_helpers(fs),
        decimal_input(p,pos,token,text),
    ensures q.paid <= p.paid+549+30*p.h[p.l[10] as int].len()+230*text.len(),
        q.h[p.h.len() as int] == read_diag(pos), q.used <= p.used+85,
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
        ({
            let n = crate::numeral(text,0,text.len() as int,10) as u64;
            let d = p.l[18];
            if crate::number_valid(text,0,10) {
                &&& p.leads(fs,bytes,Turn::Go(q))
                &&& q == (Plain { l: unbound_slots(p,pos,token).update(18,(d+1) as u64),
                    h: q.h, paid: q.paid, used: p.used+read_diag(pos).len()+19
                        +decimal(d).len()+decimal(n).len(), ..p })
                &&& q.h[41] == p.h[41]+decimal_text(d,n)
                &&& q.h.len() == p.h.len()+3 && q.l[6] == p.l[6]+2 && q.l[18] == d+1
                &&& body_preserved(p,q)
            } else {
                &&& p.leads(fs,bytes,Turn::Fail(p.h.len() as u64,q))
                &&& q.id == w.number && q.pc == super::number_progress::number_site(text,0,10,0)
                &&& q.h == decimal_open(p.h.push(read_diag(pos)),d)
                &&& q.used == p.used+read_diag(pos).len()+10+decimal(d).len()
            }
        }),
{
    hide(Plain::run);
    hide(first_emit_code);
    hide(body_scan_code);
    hide(first_key_code);
    hide(helper_code);
    hide(number_code);
    hide(read_head_code);
    let a = decimal_parse(fs,bytes,w,p,pos,token,text);
    crate::business_bounds::decimal_word(pos);
    assert(decimal(p.l[18]).len() <= 3) by { reveal_with_fuel(decimal,3); }
    assert(read_diag(pos).len() <= 43);
    if !crate::number_valid(text,0,10) { return a; }
    let n = crate::numeral(text,0,text.len() as int,10) as u64;
    let q = decimal_suffix(fs,bytes,a,n);
    p.follow(fs,bytes,a,Turn::Go(q));
    crate::business_bounds::decimal_word(n);
    assert(ext_equal(q.h[41],p.h[41]+decimal_text(p.l[18],n)));
    assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] q.h[i] == p.h[i] by {
        assert(a.h[i] == p.h[i]);
    }
    q
}
}

verus! {
pub(super) open spec fn zero_text() -> Seq<u64> {
    seq![108u64,101,116,32,115,49,61,48,117,54,52,59,10]
}

/// In a table of parsed identifiers every initial byte is a lower-case
/// letter. A decimal can match neither those names nor a syntax keyword.
#[verifier::spinoff_prover]
pub(super) proof fn decimal_from_tables(p: Plain, s: Seq<u8>, i: int, pos: u64, token: u64, text: Seq<u8>)
    requires body_tables(p,s), p.id == 27, p.pc == 142, p.depth == 4, p.x == Words::Empty,
        p.h.len()+3 <= u64::MAX, p.l[18] < 128, p.l[6] == 2*i,
        0 <= i < native_spans(s,0).len(), token == p.l[5]+1+i,
        ({
            let span = native_spans(s,0)[i];
            &&& 0 <= span.0 < span.1 <= s.len()
            &&& pos == span.0 && text == s.subrange(span.0,span.1)
        }),
        0 < text.len() <= u64::MAX, 48 <= text[0] <= 57,
        forall |i:int| 0 <= i < p.h[p.l[10] as int].len() ==> ({
            let k = #[trigger] p.h[p.l[10] as int][i];
            0 < p.h[k as int].len() && 97 <= p.h[k as int][0] <= 122
        }),
    ensures decimal_input(p,pos,token,text),
{
    body_at_cursor(p,s,i);
    assert(lex_pair(p.h,p.l[5] as int,s,2*i,token as int,native_spans(s,0)[i]));
    let y = p.h[p.l[14] as int];
    assert(p.h[token as int][0] == text[0]);
    assert forall |j:int| 0 <= j < y.len() implies held(p.h,#[trigger] y[j])
        && p.h[y[j] as int] != p.h[token as int] by {
        assert(held(p.h,y[j]));
        assert(p.h[y[j] as int] == cells(syntax_words()[j]));
        assert(syntax_words()[j].len() > 0 && syntax_words()[j][0] > 57);
        assert(p.h[y[j] as int][0] == syntax_words()[j][0]);
    }
    let a = p.h[p.l[10] as int];
    assert forall |j:int| 0 <= j < a.len() implies held(p.h,#[trigger] a[j])
        && p.h[a[j] as int] != p.h[token as int] by {
        assert(p.l[5] < a[j] < p.l[10]);
        assert(p.h[a[j] as int][0] >= 97);
    }
}

/// The preceding declaration bound only "a". The unquoted 0 cannot be a
/// keyword or a variable, so the decimal arm receives this very word.
#[verifier::spinoff_prover]
proof fn decimal_zero_input(p: Plain, s: Seq<u8>)
    requires p.id == 27, p.pc == 142, p.depth == 4, p.x == Words::Empty,
        body_tables(p,s), p.l[6] == 12, p.l[18] == 1, p.h.len()+3 <= u64::MAX,
        lex_pair(p.h,p.l[5] as int,s,12,p.l[5]+7,(16int,17int)),
        p.h[p.l[5]+7] == seq![48u64], p.h[p.l[5]+3] == seq![97u64],
        p.h[p.l[10] as int] == seq![(p.l[5]+3) as u64],
    ensures decimal_input(p,16,(p.l[5]+7) as u64,seq![48u8]),
        crate::number_valid(seq![48u8],0,10), crate::numeral(seq![48u8],0,1,10) == 0,
        decimal_text(1,0) == zero_text(), read_diag(16).len() == 25,
{
    let t = p.l[5] as int;
    let word = (t+7) as u64;
    let a = p.h[p.l[10] as int];
    assert forall |i:int| 0 <= i < a.len() implies
        0 < p.h[(#[trigger] a[i]) as int].len() && 97 <= p.h[a[i] as int][0] <= 122 by {
        assert(i == 0 && a[i] == t+3);
    }
    assert(ext_equal(p.h[t+7],cells(seq![48u8])));
    body_at_cursor(p,s,6);
    let spans = native_spans(s,0);
    assert(6 < spans.len() && lex_pair(p.h,t,s,12,t+7,spans[6]));
    super::number_progress::cells_same(s.subrange(spans[6].0,spans[6].1),seq![48u8]);
    decimal_from_tables(p,s,6,16,word,seq![48u8]);
    reveal_with_fuel(crate::numeral,2);
    assert forall |i:int| 0 <= i < 1 implies crate::ascii_digit((#[trigger] seq![48u8][i]) as u64) < 10 by {}
    reveal_with_fuel(decimal,2);
    assert(ext_equal(decimal_text(1,0),zero_text()));
}

/// Bind the same text, first variable table and output to the next loop
/// state. Costs use the existing parser bound, not a measured execution.
#[verifier::spinoff_prover]
proof fn decimal_zero(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>)
    -> (q: Plain)
    requires decimal_entry(fs,bytes,w), decimal_suffix_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 142, p.depth == 4, p.x == Words::Empty,
        body_tables(p,s), p.l[6] == 12, p.l[18] == 1, p.h.len()+3 <= u64::MAX,
        lex_pair(p.h,p.l[5] as int,s,12,p.l[5]+7,(16int,17int)),
        p.h[p.l[5]+7] == seq![48u64], p.h[p.l[5]+3] == seq![97u64],
        p.h[p.l[10] as int] == seq![(p.l[5]+3) as u64],
    ensures p.leads(fs,bytes,Turn::Go(q)), body_tables(q,s),
        q.id == 27, q.pc == 142, q.depth == 4, q.x == Words::Empty, q.rest == p.rest,
        carried_layout(p) ==> carried_layout(q),
        q.l.len() == 30, q.l[1] == 41, q.l[5] == p.l[5], q.l[6] == 14, q.l[7] == 16,
        q.l[3] == p.l[3], q.l[4] == p.l[4],
        q.l[8] == p.l[8], q.l[9] == p.l[9], q.l[12] == p.l[12], q.l[13] == p.l[13],
        q.l[10] == p.l[10], q.l[14] == p.l[14], q.l[15] == p.l[5]+7, q.l[16] == p.h.len(),
        q.l[18] == 2, q.l[19] == 8, q.l[20] == 1, q.l[21] == 0, q.l[23] == q.l[15],
        q.l[27] == p.l[27], q.h[41] == p.h[41]+zero_text(),
        q.h.len() == p.h.len()+3, q.paid <= p.paid+809, q.used == p.used+46,
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
{
    hide(first_body_code);
    hide(helper_code);
    hide(number_code);
    hide(decimal_suffix_code);
    hide(Plain::run);
    decimal_zero_input(p,s);
    let q = decimal_item(fs,bytes,w,p,16,(p.l[5]+7) as u64,seq![48u8]);
    assert(body_preserved(p,q));
    body_retain(p,q,s);
    q
}
}

verus! {
/// The first literal is on the operand stack. Use one postcondition for
/// the local state, so the next word can take that same state as input.
pub(super) open spec fn zero_state(a: Plain, text: Seq<u8>, table: Seq<u8>) -> bool {
    &&& body_tables(a,text) && a.id == 27 && a.pc == 142 && a.depth == 4 && a.x == Words::Empty
    &&& 42 < a.l[3] && a.l[4] == a.l[3]+1 && entries(a.h,a.l[3] as int,15)
    &&& a.l.len() == 30 && a.l[1] == 41 && a.l[6] == 14 && a.l[7] == 16
    &&& a.l[15] == a.l[5]+7 && a.h[a.l[15] as int] == seq![48u64] && a.h[a.l[5]+3] == seq![97u64]
    &&& a.l[18] == 2 && a.l[19] == 8 && a.l[20] == 1 && a.l[21] == 0
    &&& a.h[a.l[10] as int] == seq![(a.l[5]+3) as u64] && a.h[a.l[27] as int] == seq![]
    &&& a.h[41].len() == 118 && named_at(a.h,7,names())
    &&& a.paid <= 272_235_511 && a.used <= 4_167_711+table.len() && a.h.len() <= 595_153
}

/// Contents of every older buffer other than the output are unchanged.
/// Keep this statement separate so later steps can reuse the old path
/// without instantiating all the earlier heap equalities again.
pub(super) open spec fn native_kept(p: Plain, q: Plain) -> bool {
    forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i]
}

/// Continue the same run from the ordinary entry past the first read and
/// the following decimal. The parser bounds its cost for all digit strings.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_zero(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, nat, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
        first_read_prefix(source+wrapper), syntax_code(fs,bytes), read_head_code(fs,bytes),
        identifier_head(fs,w), chars_code(fs,w), find_code(fs), vars_code(fs),
        arg_read_code(fs,bytes), arg_store_code(fs), arg_end_code(fs),
        hdr_code(fs,bytes), first_body_code(fs,bytes),
        decimal_path(fs,w), decimal_suffix_code(fs,bytes),
        (source+wrapper).len() >= 18, (source+wrapper)[16] == 48, (source+wrapper)[17] == 32,
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i:int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        r.1.h[41] == cells(header).push(10)+hdr_text()+first_emit_text(), r.1.h[41].len() == 105,
        r.1.run(fs,bytes,r.2) == Turn::Go(r.3), zero_state(r.3,source+wrapper,table),
        first_pending(r.3,source+wrapper),
        carried_layout(r.3),
        r.3.h[41] == r.1.h[41]+zero_text(), r.3.h[41].len() == 118,
        within(500_000_000,r.3), r.3.h[1] == cells(s), r.3.h[2] == cells(table),
        r.3.h[4].len() == 0, r.3.h[5].len() == 0,
        bound_rows(s,r.3.h[42],nodes,obs,views),
        native_kept(r.1,r.3),
        surely(fs,bytes,500_000_000,v[8],r.0+r.2,Turn::Go(r.3)),
        exists |p:Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+r.2) == Turn::Go(r.3),
{
    hide(loaded);
    hide(first_pending);
    hide(carried_layout);
    hide(legal_source);
    hide(mode_block);
    hide(chars_code);
    hide(first_body_code);
    hide(find_code);
    hide(lexical_code);
    hide(read_head_code);
    hide(syntax_code);
    hide(vars_code);
    hide(decimal_entry);
    hide(decimal_suffix_code);
    hide(read_result);
    hide(surely);
    hide(poised);
    hide(Plain::run);
    let (k,f,a) = ordinary_first_read(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,
        render,parent,pc,nodes,obs,views,source,wrapper,header);
    nt_helpers_from_ordered(fs,bytes,main,id,ordered,render);
    assert(decimal_entry(fs,bytes,w)) by {
        reveal(decimal_entry);
        super::row_code::parser_facts(fs,bytes,w);
    }
    let q = decimal_zero(fs,bytes,w,a,source+wrapper);
    keep_pending(a,q,source+wrapper);
    retain_entries(a.h,q.h,a.l[3] as int,15);
    assert(41 < a.l[5] && a.l[5]+7 < a.h.len());
    assert(a.l[5] < a.l[10] < a.l[27] < a.h.len());
    assert(q.h[42] == a.h[42]);
    assert(q.h[a.l[10] as int] == a.h[a.l[10] as int]);
    assert(q.h[a.l[27] as int] == a.h[a.l[27] as int]);
    assert(q.h[a.l[5]+7] == a.h[a.l[5]+7]);
    assert(q.h[a.l[5]+3] == a.h[a.l[5]+3]);
    dictionary_survives(a.h,q.h);
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,q));
    let p = choose |p:Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(f)
        && p.run(fs,bytes,k+293) == Turn::Go(a);
    let n = choose |n:nat| #[trigger] a.run(fs,bytes,n) == Turn::Go(q);
    p.chain(fs,bytes,k+293,a,n);
    carry(fs,bytes,500_000_000,v[8],p,Turn::Go(q),k+293+n);
    (k+293,a,n,q)
}
}


verus! {
/// A name which was neither a keyword nor a variable can reach a
/// built-in only through the false branch of the decimal test.
pub(super) open spec fn binary_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 520 < c.len()
    &&& c[485].kind == Kind::Local(Local::Get(3))
    &&& c[486].kind == Kind::Local(Local::Get(15))
    &&& c[487].kind == Kind::Call(6)
    &&& c[488].kind == Kind::Local(Local::Set(19))
    &&& c[489].kind == Kind::Local(Local::Get(19))
    &&& c[490].kind == Kind::Local(Local::Get(3))
    &&& c[491].kind == Kind::Op(13)
    &&& c[492].kind == Kind::Op(11)
    &&& c[493].kind == Kind::If(576)
    &&& c[494].kind == Kind::Local(Local::Get(19))
    &&& c[495].kind == Kind::Local(Local::Push(3))
    &&& c[496].kind == Kind::Op(2)
    &&& c[497].kind == Kind::Local(Local::Set(29))
    &&& c[498].kind == Kind::Local(Local::Get(4))
    &&& c[499].kind == Kind::Local(Local::Get(29))
    &&& c[500].kind == Kind::Op(14)
    &&& c[501].kind == Kind::Local(Local::Set(24))
    &&& c[502].kind == Kind::Local(Local::Get(4))
    &&& c[503].kind == Kind::Local(Local::Get(29))
    &&& c[504].kind == Kind::Local(Local::Push(1))
    &&& c[505].kind == Kind::Op(0)
    &&& c[506].kind == Kind::Op(14)
    &&& c[507].kind == Kind::Local(Local::Set(25))
    &&& c[508].kind == Kind::Local(Local::Get(18))
    &&& c[509].kind == Kind::Local(Local::Get(24))
    &&& c[510].kind == Kind::Op(11)
    &&& c[511].kind == Kind::If(515)
    &&& c[512].kind == Kind::Local(Local::Get(16))
    &&& c[513].kind == Kind::Op(23)
    &&& c[514].kind == Kind::End(None)
    &&& c[515].kind == Kind::Local(Local::Get(18))
    &&& c[516].kind == Kind::Local(Local::Get(24))
    &&& c[517].kind == Kind::Op(1)
    &&& c[518].kind == Kind::Local(Local::Set(18))
    &&& c[519].kind == Kind::Local(Local::Push(0))
    &&& c[520].kind == Kind::Local(Local::Set(26))
}

#[verifier::spinoff_prover]
proof fn binary_lookup(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64) -> (q: Plain)
    requires binary_code(fs), first_key_code(fs), p.id == 27, p.pc == 485,
        p.depth == 4, p.l.len() == 30, p.x == Words::Empty, first_at(p.h,p.l[3],p.l[15],k),
    ensures p.run(fs,bytes,(23+17*k) as nat) == Turn::Go(q),
        q == (Plain { pc: 494, paid: p.paid+39+30*k, l: p.l.update(19,k), ..p }),
{
    let list = p.l[3];
    let word = p.l[15];
    let e = Words::Empty;
    let x = Words::Put(word,Box::new(Words::Put(list,Box::new(e))));
    let a = Plain { pc: 487, x, paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    read_key_hit(fs,bytes,a,list,word,k);
    let b = gave(a,k,e,a.paid+26+30*k);
    let c = Plain { pc: 491, l: p.l.update(19,k), paid: b.paid+3,
        x: Words::Put(list,Box::new(Words::Put(k,Box::new(e)))), ..p };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    let q = Plain { pc: 494, x: e, paid: c.paid+8, ..c };
    assert(c.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    b.chain(fs,bytes,3,c,3);
    a.chain(fs,bytes,(15+17*k) as nat,b,6);
    p.chain(fs,bytes,2,a,(21+17*k) as nat);
    q
}

/// The triple belongs to the index returned by the lookup. Both the
/// number of arguments and the result count are read from this triple.
#[verifier::spinoff_prover]
proof fn binary_rule(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64) -> (q: Plain)
    requires binary_code(fs), p.id == 27, p.pc == 494, p.l.len() == 30, p.x == Words::Empty,
        p.l[19] == k, k < 15, p.l[4] == p.l[3]+1, entries(p.h,p.l[3] as int,15),
    ensures p.run(fs,bytes,14) == Turn::Go(q),
        q == (Plain { pc: 508, paid: p.paid+26, l: p.l.update(29,(3*k) as u64)
            .update(24,rule_take(k as int)).update(25,rule_give(k as int)), ..p }),
{
    assert(entry_at(p.h,p.l[3] as int,k as int));
    let j = (3*k) as u64;
    assert((k*3)%0x10000000000000000 == j);
    let a = Plain { pc: 498, paid: p.paid+7, l: p.l.update(29,j), ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let b = Plain { pc: 502, paid: a.paid+7, l: a.l.update(24,rule_take(k as int)), ..a };
    assert(a.run(fs,bytes,4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,5); }
    let q = Plain { pc: 508, paid: b.paid+12, l: b.l.update(25,rule_give(k as int)), ..b };
    assert(b.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
    a.chain(fs,bytes,4,b,6);
    p.chain(fs,bytes,4,a,10);
    q
}

/// Check the stack before subtracting. On underflow even the first
/// parameter assignment is absent and the original word owns the error.
#[verifier::spinoff_prover]
proof fn primitive_stack(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires binary_code(fs), p.id == 27, p.pc == 508, p.l.len() == 30, p.x == Words::Empty,
        p.l[24] == 2 || p.l[24] == 4,
    ensures if p.l[18] < p.l[24] {
        &&& p.run(fs,bytes,6) == Turn::Fail(p.l[16],q)
        &&& branch_error(fs,bytes,p,6,p.l[16],q)
        &&& q == (Plain { pc: 513, paid: p.paid+10, ..p })
    } else {
        &&& p.run(fs,bytes,10) == Turn::Go(q)
        &&& q == (Plain { pc: 521, paid: p.paid+16,
            l: p.l.update(18,(p.l[18]-p.l[24]) as u64).update(26,0), ..p })
    },
{
    let d = p.l[18];
    let a = Plain { pc: if d < p.l[24] { 512 } else { 515 }, paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    if d < p.l[24] {
        let q = branch_failure(fs,bytes,a);
        branch_chain(fs,bytes,p,a,4,2,p.l[16],q);
        return q;
    }
    let q = Plain { pc: 521, paid: a.paid+9, l: p.l.update(18,(d-p.l[24]) as u64).update(26,0), ..a };
    assert(a.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
    p.chain(fs,bytes,4,a,6);
    q
}
}

verus! {
proof fn binary_letters(k: int)
    requires 0 <= k < 15, rule_take(k) == 2 || k == 14,
    ensures rule_name(k).len() > 1, 97 <= rule_name(k)[0] <= 122,
        k != 10 ==> rule_name(k)[0] != 101,
{
    if k < 12 { rule_width(k); }
    else if k == 14 {
        assert(rule_name(14)[0] == 115);
    } else {
        assert(k == 13);
        assert(rule_name(13)[0] == 114);
    }
}

/// The original word selects the first matching built-in. In particular
/// identical text in a fresh token buffer need not share the name handle.
pub(super) open spec fn primitive_input(p: Plain, s: Seq<u8>, i: int, k: u64) -> bool {
    let v = native_spans(s,0);
    let text = rule_name(k as int);
    let vars = p.h[p.l[10] as int];
    &&& body_tables(p,s) && p.id == 27 && p.pc == 142 && p.depth == 4 && p.x == Words::Empty
    &&& p.l[6] == 2*i && 0 <= i < v.len() && 0 <= v[i].0 < v[i].1 <= s.len()
    &&& s.subrange(v[i].0,v[i].1) == text
    &&& p.h.len()+5 <= u64::MAX && p.l[18] <= 128
    &&& 42 < p.l[3] && p.l[4] == p.l[3]+1 && entries(p.h,p.l[3] as int,15)
    &&& k < 15 && (rule_take(k as int) == 2 || k == 14)
    &&& forall |j:int| 0 <= j < k ==> #[trigger] rule_name(j) != text
    &&& forall |j:int| 0 <= j < syntax_words().len() ==> #[trigger] syntax_words()[j] != text
    &&& forall |j:int| 0 <= j < vars.len() ==> p.h[(#[trigger] vars[j]) as int] != cells(text)
}

pub(super) open spec fn binary_input(p: Plain, s: Seq<u8>, i: int, k: u64) -> bool {
    primitive_input(p,s,i,k) && rule_take(k as int) == 2
}

#[verifier::spinoff_prover]
proof fn primitive_word(p: Plain, s: Seq<u8>, i: int, k: u64, pos: u64, token: u64)
    requires primitive_input(p,s,i,k), pos == native_spans(s,0)[i].0, token == p.l[5]+1+i,
    ensures read_pair(p,pos,token), absent(p.h,p.l[10],token), p.h[p.l[10] as int].len() <= 64,
        p.h[token as int][0] > 96, first_at(p.h,p.l[3],token,k),
        p.h[token as int] == cells(rule_name(k as int)),
{
    let n = p.l[3] as int;
    let text = rule_name(k as int);
    body_at_cursor(p,s,i);
    assert(lex_pair(p.h,p.l[5] as int,s,2*i,token as int,native_spans(s,0)[i]));
    assert(p.h[token as int] == cells(text));
    binary_letters(k as int);
    assert(text.len() > 0 && text[0] > 96);
    assert(p.h[token as int][0] == text[0]);
    let y = p.h[p.l[14] as int];
    assert forall |j:int| 0 <= j < y.len() implies held(p.h,#[trigger] y[j])
        && p.h[y[j] as int] != p.h[token as int] by {
        assert(held(p.h,y[j]) && p.h[y[j] as int] == cells(syntax_words()[j]));
        super::number_progress::cells_same(syntax_words()[j],text);
    }
    let a = p.h[p.l[10] as int];
    assert forall |j:int| 0 <= j < a.len() implies held(p.h,#[trigger] a[j])
        && p.h[a[j] as int] != p.h[token as int] by {
        assert(p.l[5] < a[j] < p.l[10]);
    }
    let b = p.h[n];
    assert forall |j:int| 0 <= j <= k implies held(p.h,#[trigger] b[j])
        && (p.h[b[j] as int] == p.h[token as int] <==> j == k) by {
        assert(entry_at(p.h,n,j));
        assert(p.h[b[j] as int] == cells(rule_name(j)));
        super::number_progress::cells_same(rule_name(j),text);
    }
}

#[verifier::spinoff_prover]
proof fn binary_first_eq(p: Plain, s: Seq<u8>)
    requires body_tables(p,s), p.id == 27, p.pc == 142, p.depth == 4, p.x == Words::Empty,
        p.l[6] == 14, p.l[18] == 2, p.h.len()+5 <= u64::MAX,
        42 < p.l[3], p.l[4] == p.l[3]+1, entries(p.h,p.l[3] as int,15),
        p.h[p.l[10] as int] == seq![(p.l[5]+3) as u64], p.h[p.l[5]+3] == seq![97u64],
        row_alphabet(s), first_read_prefix(s), s.len() >= 23, s[16] == 48, s[17] == 32,
        s[18] == 101, s[19] == 113, s[20] == 32, s[21] == 59, whitespace(s[22] as u64),
    ensures binary_input(p,s,7,10), native_spans(s,0)[7] == (18int,20int),
        native_spans(s,0).len() > 8, native_spans(s,0)[8] == (21int,22int), p.l[5]+9 < p.h.len(),
        rule_expr(10).len() == 24, rule_name(10) == seq![101u8,113],
{
    body_head_spans(s);
    arg_single(s,16);
    lex_extent(s,18);
    lex_extent(s,21);
    assert(lex_end(s,18) == 20 && lex_end(s,21) == 22);
    reveal_with_fuel(native_spans,2);
    assert(native_spans(s,17) == seq![(18int,20int)] + native_spans(s,20));
    assert(native_spans(s,20).len() > 0 && native_spans(s,20)[0].0 == 21);
    let v = native_spans(s,0);
    assert(v.len() > 8 && v[7] == (18int,20int) && v[8].0 == 21);
    rule_width(10);
    assert(rule_name(10).len() == 2);
    assert(rule_name(10)[0] == 101 && rule_name(10)[1] == 113);
    assert(ext_equal(rule_name(10),seq![101u8,113]));
    assert(ext_equal(s.subrange(18,20),rule_name(10)));
    assert forall |j:int| 0 <= j < 10 implies #[trigger] rule_name(j) != rule_name(10) by {
        rule_width(j);
    }
    assert forall |j:int| 0 <= j < syntax_words().len() implies
        #[trigger] syntax_words()[j] != rule_name(10) by {
        assert(syntax_words()[j].len() != 2 || syntax_words()[j][0] != 101);
    }
    let a = p.h[p.l[10] as int];
    assert forall |j:int| 0 <= j < a.len() implies
        p.h[(#[trigger] a[j]) as int] != cells(rule_name(10)) by {
        assert(a[j] == p.l[5]+3 && cells(rule_name(10)).len() == 2);
    }
}
}

verus! {
/// The source cursor and the table built by machine reach the test at
/// PC 508. So far only a diagnostic buffer has been allocated.
#[verifier::spinoff_prover]
proof fn primitive_select(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>,
    i: int, k: u64) -> (q: Plain)
    requires decimal_entry(fs,bytes,w), binary_code(fs), primitive_input(p,s,i,k),
    ensures p.leads(fs,bytes,Turn::Go(q)),
        p.run(fs,bytes,(290+17*(p.h[p.l[10] as int].len()+k)) as nat) == Turn::Go(q), ({
        let pos = native_spans(s,0)[i].0 as u64;
        let word = (p.l[5]+1+i) as u64;
        let give = rule_give(k as int);
        &&& pos == native_spans(s,0)[i].0 && word == p.l[5]+1+i
        &&& p.h[word as int] == cells(rule_name(k as int))
        &&& q == (Plain { pc: 508, l: unbound_slots(p,pos,word).update(19,k)
            .update(29,(3*k) as u64).update(24,rule_take(k as int)).update(25,give),
            h: p.h.push(read_diag(pos)), used: p.used+read_diag(pos).len(),
            paid: p.paid+487+30*(p.h[p.l[10] as int].len()+k), ..p })
    }),
{
    hide(Plain::run);
    hide(first_emit_code);
    hide(body_scan_code);
    hide(helper_code);
    hide(number_code);
    hide(binary_code);
    let span = native_spans(s,0)[i];
    body_at_cursor(p,s,i);
    assert(lex_pair(p.h,p.l[5] as int,s,2*i,p.l[5]+1+i,span));
    let pos = span.0 as u64;
    let token = (p.l[5]+1+i) as u64;
    primitive_word(p,s,i,k,pos,token);
    let a = body_dispatch(fs,bytes,p,pos,token);
    read_absent(p.h,p.l[10],token,read_diag(pos));
    read_push(p.h,p.l[3],token,k,read_diag(pos));
    retain_entries(p.h,a.h,p.l[3] as int,15);
    let b = unbound_key(fs,bytes,w,a);
    let c = digit_branch(fs,bytes,w,b);
    let d = binary_lookup(fs,bytes,c,k);
    let q = binary_rule(fs,bytes,d,k);
    c.follow(fs,bytes,d,Turn::Go(q));
    b.follow(fs,bytes,c,Turn::Go(q));
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    let n = (23+17*k) as nat;
    c.chain(fs,bytes,n,d,14);
    b.chain(fs,bytes,25,c,n+14);
    let m = 30+17*p.h[p.l[10] as int].len();
    a.chain(fs,bytes,m,b,n+39);
    p.chain(fs,bytes,198,a,m+n+39);
    q
}
}

verus! {
/// f27 assigns the operands in stack order before writing the expression.
pub(super) open spec fn op_args_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 552 < c.len() && c[521].kind == Kind::Loop
    &&& c[522].kind == Kind::Local(Local::Get(26)) && c[523].kind == Kind::Local(Local::Get(24))
    &&& c[524].kind == Kind::Op(10) && c[525].kind == Kind::If(528) && c[526].kind == Kind::Break(553)
    &&& c[528].kind == Kind::Local(Local::Get(1))
    &&& column_text(c[529].kind,bytes,seq![108u8,101,116,32]) && c[530].kind == Kind::Op(17)
    &&& c[531].kind == Kind::Local(Local::Get(1)) && c[532].kind == Kind::Local(Local::Push(97))
    &&& c[533].kind == Kind::Local(Local::Get(26)) && c[534].kind == Kind::Op(0)
    &&& c[535].kind == Kind::Op(16) && c[536].kind == Kind::Local(Local::Get(1))
    &&& c[537].kind == Kind::Local(Local::Push(61)) && c[538].kind == Kind::Op(16)
    &&& c[539].kind == Kind::Local(Local::Get(1)) && c[540].kind == Kind::Local(Local::Get(18))
    &&& c[541].kind == Kind::Local(Local::Get(26)) && c[542].kind == Kind::Op(0)
    &&& c[543].kind == Kind::Call(20) && c[544].kind == Kind::Op(22)
    &&& c[545].kind == Kind::Local(Local::Get(1)) && c[546].kind == Kind::Local(Local::Push(59))
    &&& c[547].kind == Kind::Op(16) && c[548].kind == Kind::Local(Local::Get(26))
    &&& c[549].kind == Kind::Local(Local::Push(1)) && c[550].kind == Kind::Op(0)
    &&& c[551].kind == Kind::Local(Local::Set(26)) && c[552].kind == Kind::End(Some(521))
}

pub(super) open spec fn op_arg_text(d: u64, i: u64) -> Seq<u64> {
    seq![108u64,101,116,32]+seq![(97+i) as u64,61,115]+cells(decimal((d+i) as u64))+seq![59u64]
}

pub(super) open spec fn op_args_text(d: u64) -> Seq<u64> {
    op_arg_text(d,0)+op_arg_text(d,1)
}

/// With an operand left, the test skips Break. The letter is 97 plus the counter.
#[verifier::spinoff_prover]
proof fn op_arg_head(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires op_args_code(fs,bytes), p.id == 27, p.pc == 521, p.x == Words::Empty,
        p.l.len() == 30, p.l[1] == 41, p.l[26] < p.l[24] <= 4, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,16) == Turn::Go(q), ({
        let s = seq![108u64,101,116,32];
        q == (Plain { pc: 539, h: p.h.push(s).update(41,(p.h[41]+s).push((97+p.l[26]) as u64).push(61)),
            used: p.used+10, paid: p.paid+28, ..p })
    }),
{
    let s = seq![108u64,101,116,32];
    assert(ext_equal(cells(seq![108u8,101,116,32]),s));
    let a = Plain { pc: 528, paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let b = Plain { pc: 531, h: p.h.push(s).update(41,p.h[41]+s), used: p.used+8, paid: a.paid+5, ..a };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let c = Plain { pc: 536, h: b.h.update(41,b.h[41].push((97+p.l[26]) as u64)),
        used: b.used+1, paid: b.paid+10, ..b };
    assert(b.run(fs,bytes,5) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,6); }
    let q = Plain { pc: 539, h: c.h.update(41,c.h[41].push(61)), used: c.used+1, paid: c.paid+5, ..c };
    assert(c.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    assert(ext_equal(q.h,p.h.push(s).update(41,q.h[41])));
    b.chain(fs,bytes,5,c,3);
    a.chain(fs,bytes,3,b,8);
    p.chain(fs,bytes,5,a,11);
    q
}

/// Discard the native_arg return value, append the semicolon and increment the counter.
proof fn op_arg_next(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires op_args_code(fs,bytes), p.id == 27, p.pc == 544, p.x == Words::Put(0,Box::new(Words::Empty)),
        p.l.len() == 30, p.l[1] == 41, p.l[26] < 4, 41 < p.h.len(),
    ensures p.run(fs,bytes,9) == Turn::Go(q),
        q == (Plain { pc: 521, x: Words::Empty, l: p.l.update(26,(p.l[26]+1) as u64),
            h: p.h.update(41,p.h[41].push(59)), used: p.used+1, paid: p.paid+14, ..p }),
{
    let a = Plain { pc: 548, x: Words::Empty, h: p.h.update(41,p.h[41].push(59)),
        used: p.used+1, paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let q = Plain { pc: 521, l: p.l.update(26,(p.l[26]+1) as u64), paid: a.paid+7, ..a };
    assert(a.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    p.chain(fs,bytes,4,a,5);
    q
}

/// The same counter selects the stack index. Increment it only after the semicolon.
#[verifier::spinoff_prover]
proof fn op_arg(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_args_code(fs,bytes), p.id == 27, p.pc == 521,
        p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        p.l[18]+p.l[24] <= 128, p.l[26] < p.l[24] <= 4, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,38) == Turn::Go(q), ({
        let i = p.l[26];
        let n = (p.l[18]+i) as u64;
        let s = seq![108u64,101,116,32];
        q == (Plain { l: p.l.update(26,(i+1) as u64),
            h: p.h.push(s).update(41,p.h[41]+op_arg_text(p.l[18],i)),
            used: p.used+12+decimal(n).len(), paid: p.paid+62, ..p })
    }),
{
    hide(first_emit_code);
    let a = op_arg_head(fs,bytes,p);
    let n = (p.l[18]+p.l[26]) as u64;
    let x = Words::Put(n,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let b = Plain { pc: 543, x, paid: a.paid+7, ..a };
    assert(a.run(fs,bytes,4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,5); }
    let c = emit_read_s(fs,bytes,b,n);
    let q = op_arg_next(fs,bytes,c);
    let s = seq![108u64,101,116,32];
    assert(ext_equal(q.h,p.h.push(s).update(41,q.h[41])));
    assert(ext_equal(q.h[41],p.h[41]+op_arg_text(p.l[18],p.l[26])));
    b.chain(fs,bytes,9,c,9);
    a.chain(fs,bytes,4,b,18);
    p.chain(fs,bytes,16,a,22);
    q
}

proof fn op_arg_exit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires op_args_code(fs,bytes), p.id == 27, p.pc == 521, p.x == Words::Empty,
        p.l.len() == 30, p.l[26] == p.l[24],
    ensures p.run(fs,bytes,6) == Turn::Go(q), q == (Plain { pc: 553, paid: p.paid+8, ..p }),
{
    let q = Plain { pc: 553, paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
    q
}

/// Two iterations followed by the terminating test and Break. PC 553 has not run.
#[verifier::spinoff_prover]
pub(super) proof fn op_args(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_args_code(fs,bytes), p.id == 27, p.pc == 521,
        p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        p.l[18] <= 126, p.l[24] == 2, p.l[26] == 0, 41 < p.h.len(), p.h.len()+2 <= u64::MAX,
    ensures p.run(fs,bytes,82) == Turn::Go(q), p.leads(fs,bytes,Turn::Go(q)), ({
        let d = p.l[18];
        let s = seq![108u64,101,116,32];
        q == (Plain { pc: 553, l: p.l.update(26,2),
            h: p.h.push(s).push(s).update(41,p.h[41]+op_args_text(d)),
            used: p.used+24+decimal(d).len()+decimal((d+1) as u64).len(), paid: p.paid+132, ..p })
    }),
        q.l[26] == 2, q.h.len() == p.h.len()+2,
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
{
    hide(first_emit_code);
    hide(op_args_code);
    hide(op_arg_text);
    hide(Plain::run);
    let a = op_arg(fs,bytes,p);
    let b = op_arg(fs,bytes,a);
    let q = op_arg_exit(fs,bytes,b);
    let s = seq![108u64,101,116,32];
    assert(ext_equal(q.l,p.l.update(26,2)));
    assert(ext_equal(q.h,p.h.push(s).push(s).update(41,q.h[41])));
    assert(ext_equal(q.h[41],p.h[41]+op_args_text(p.l[18])));
    a.chain(fs,bytes,38,b,6);
    p.chain(fs,bytes,38,a,44);
    assert(p.run(fs,bytes,82) == Turn::Go(q));
    q
}
}

verus! {
pub(super) open spec fn op_emit_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 624 < c.len()
    &&& c[553].kind == Kind::Local(Local::Get(25)) && c[554].kind == Kind::If(560)
    &&& let_site(c,555) && c[559].kind == Kind::End(None)
    &&& c[560].kind == Kind::Local(Local::Get(1)) && c[561].kind == Kind::Local(Local::Get(4))
    &&& c[562].kind == Kind::Local(Local::Get(29)) && c[563].kind == Kind::Local(Local::Push(2))
    &&& c[564].kind == Kind::Op(0) && c[565].kind == Kind::Op(14) && c[566].kind == Kind::Op(17)
    &&& line_site(c,bytes,567)
    &&& c[571].kind == Kind::Local(Local::Get(18)) && c[572].kind == Kind::Local(Local::Get(25))
    &&& c[573].kind == Kind::Op(0) && c[574].kind == Kind::Local(Local::Set(18))
    &&& c[575].kind == Kind::Else(623) && c[623].kind == Kind::End(None)
    &&& c[624].kind == Kind::End(None)
}

pub(super) open spec fn op_emit_text(d: u64, give: u64, expr: Seq<u64>) -> Seq<u64> {
    let prefix = if give == 0 { seq![] } else {
        seq![108u64,101,116,32,115]+cells(decimal(d))+seq![61u64]
    };
    prefix+expr+seq![59u64,10]
}

proof fn op_emit_prefix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_emit_code(fs,bytes),
        p.id == 27, p.pc == 553, p.depth == 4, p.x == Words::Empty,
        p.l.len() == 30, p.l[1] == 41, p.l[25] <= 1, 41 < p.h.len() < u64::MAX,
    ensures if p.l[25] == 0 {
        &&& p.run(fs,bytes,2) == Turn::Go(q)
        &&& q == (Plain { pc: 560, paid: p.paid+2, ..p })
    } else {
        let s = seq![108u64,101,116,32];
        &&& p.run(fs,bytes,27) == Turn::Go(q)
        &&& q == (Plain { pc: 560,
            h: p.h.push(s).update(41,((p.h[41]+s).push(115)+cells(decimal(p.l[18]))).push(61)),
            used: p.used+10+decimal(p.l[18]).len(), paid: p.paid+36, ..p })
    },
{
    hide(first_emit_code);
    let a = Plain { pc: if p.l[25] == 0 { 560 } else { 555 }, paid: p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    if p.l[25] == 0 {
        a
    } else {
        let b = emit_read_let(fs,bytes,a);
        let q = Plain { pc: 560, ..b };
        assert(b.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
        a.chain(fs,bytes,24,b,1);
        p.chain(fs,bytes,2,a,25);
        q
    }
}

proof fn op_emit_expr(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires op_emit_code(fs,bytes), p.id == 27, p.pc == 560, p.x == Words::Empty,
        p.l.len() == 30, p.l[1] == 41, 41 < p.h.len(),
        held(p.h,p.l[4]), p.l[29]+2 <= u64::MAX, p.l[29]+2 < p.h[p.l[4] as int].len(),
        held(p.h,p.h[p.l[4] as int][p.l[29]+2]),
    ensures p.run(fs,bytes,7) == Turn::Go(q), ({
        let e = p.h[p.h[p.l[4] as int][p.l[29]+2] as int];
        q == (Plain { pc: 567, h: p.h.update(41,p.h[41]+e), used: p.used+e.len(), paid: p.paid+15, ..p })
    }),
{
    let x = Words::Put(p.l[4],Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc: 565, x: Words::Put((p.l[29]+2) as u64,Box::new(x)), paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let e = p.h[p.h[p.l[4] as int][p.l[29]+2] as int];
    let q = Plain { pc: 567, h: p.h.update(41,p.h[41]+e), used: p.used+e.len(), paid: p.paid+15, ..p };
    assert(a.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    p.chain(fs,bytes,5,a,2);
    q
}

proof fn op_emit_next(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_emit_code(fs,bytes), p.id == 27, p.pc == 571,
        p.x == Words::Empty, p.l.len() == 30, p.l[18] <= 126, p.l[25] <= 1,
    ensures p.run(fs,bytes,14) == Turn::Go(q),
        q == (Plain { pc: 142, l: p.l.update(18,(p.l[18]+p.l[25]) as u64), paid: p.paid+14, ..p }),
{
    hide(first_emit_code);
    let a = Plain { pc: 575, l: p.l.update(18,(p.l[18]+p.l[25]) as u64), paid: p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let b = Plain { pc: 624, ..a };
    assert(a.run(fs,bytes,2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,3); }
    let q = emit_read_loop(fs,bytes,b);
    a.chain(fs,bytes,2,b,8);
    p.chain(fs,bytes,4,a,10);
    q
}

/// The expression comes from the third cell of the selected rule. A
/// zero-result instruction skips just the assignment, including its allocation.
#[verifier::spinoff_prover]
pub(super) proof fn op_emit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_emit_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 553, p.depth == 4, p.x == Words::Empty,
        p.l.len() == 30, p.l[1] == 41, p.l[18] <= 126, p.l[25] <= 1,
        41 < p.h.len(), p.h.len()+1+p.l[25] <= u64::MAX,
        held(p.h,p.l[4]), p.l[4] != 41, p.l[29]+2 <= u64::MAX, p.l[29]+2 < p.h[p.l[4] as int].len(),
        held(p.h,p.h[p.l[4] as int][p.l[29]+2]), p.h[p.l[4] as int][p.l[29]+2] != 41,
    ensures p.leads(fs,bytes,Turn::Go(q)), q.h.len() == p.h.len()+1+p.l[25],
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
        ({
            let d = p.l[18];
            let give = p.l[25];
            let expr = p.h[p.h[p.l[4] as int][p.l[29]+2] as int];
            let h = if give == 0 { p.h } else { p.h.push(seq![108u64,101,116,32]) };
            &&& p.run(fs,bytes,if give == 0 { 40 } else { 65 }) == Turn::Go(q)
            &&& q == (Plain { pc: 142, l: p.l.update(18,(d+give) as u64),
                h: h.push(seq![59u64]).update(41,p.h[41]+op_emit_text(d,give,expr)),
                used: p.used+3+expr.len()+if give == 0 { 0 } else { 10+decimal(d).len() },
                paid: p.paid+if give == 0 { 53int } else { 87int }, ..p })
        }),
{
    hide(first_emit_code);
    hide(nt_helpers);
    let a = op_emit_prefix(fs,bytes,p);
    let t = p.h[p.l[4] as int][p.l[29]+2];
    assert(a.h[p.l[4] as int] == p.h[p.l[4] as int] && a.h[t as int] == p.h[t as int]);
    let b = op_emit_expr(fs,bytes,a);
    let c = emit_read_line(fs,bytes,b);
    let q = op_emit_next(fs,bytes,c);
    b.chain(fs,bytes,17,c,14);
    a.chain(fs,bytes,7,b,31);
    let h = if p.l[25] == 0 { p.h } else { p.h.push(seq![108u64,101,116,32]) };
    assert(ext_equal(q.h,h.push(seq![59u64]).update(41,q.h[41])));
    assert(ext_equal(q.h[41],p.h[41]+op_emit_text(p.l[18],p.l[25],p.h[t as int])));
    if p.l[25] == 0 {
        p.chain(fs,bytes,2,a,38);
        assert(p.run(fs,bytes,40) == Turn::Go(q));
    } else {
        p.chain(fs,bytes,27,a,38);
        assert(p.run(fs,bytes,65) == Turn::Go(q));
    }
    q
}
}

verus! {
pub(super) open spec fn binary_text(d: u64, k: u64) -> Seq<u64> {
    op_args_text(d)+op_emit_text(d,rule_give(k as int),cells(rule_expr(k as int)))
}

pub(super) open spec fn binary_cells(d: u64, k: u64) -> int {
    27int+decimal(d).len()+decimal((d+1) as u64).len()+rule_expr(k as int).len()
        + if rule_give(k as int) == 0 { 0 } else { 10+decimal(d).len() }
}

#[verifier::spinoff_prover]
proof fn binary_write(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_args_code(fs,bytes), op_emit_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 521, p.depth == 4, p.x == Words::Empty,
        p.l.len() == 30, p.l[1] == 41, p.l[18] <= 126, p.l[24] == 2, p.l[26] == 0,
        p.h.len()+4 <= u64::MAX, k < 15, p.l[25] == rule_give(k as int),
        p.l[29] == 3*k, 42 < p.l[3], p.l[4] == p.l[3]+1, entries(p.h,p.l[3] as int,15),
    ensures p.run(fs,bytes,if p.l[25] == 0 {122nat} else {147nat}) == Turn::Go(q),
        p.leads(fs,bytes,Turn::Go(q)), ({
        let d = p.l[18];
        let g = p.l[25];
        &&& q == (Plain { pc: 142, h: q.h, l: p.l.update(26,2).update(18,(d+g) as u64),
            used: p.used+binary_cells(d,k), paid: p.paid+185+34*g, ..p })
        &&& q.h[41] == p.h[41]+binary_text(d,k) && q.h.len() == p.h.len()+3+g
    }),
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
{
    hide(Plain::run);
    hide(first_emit_code);
    hide(op_arg_text);
    hide(op_emit_text);
    hide(op_emit_code);
    hide(op_args_code);
    hide(nt_helpers);
    let n = p.l[3] as int;
    let t = name_handle(n,k as int)+1;
    let g = p.l[25];
    assert(entry_at(p.h,n,k as int));
    let a = op_args(fs,bytes,p);
    assert(a.h[n+1] == p.h[n+1] && a.h[t] == p.h[t]);
    assert(a.h[n+1][3*k+2] == t && a.h[t] == cells(rule_expr(k as int)));
    let q = op_emit(fs,bytes,a);
    p.chain(fs,bytes,82,a,if g == 0 {40nat} else {65nat});
    assert(ext_equal(q.h[41],p.h[41]+binary_text(p.l[18],k)));
    assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] q.h[i] == p.h[i] by {
        assert(q.h[i] == a.h[i] && a.h[i] == p.h[i]);
    }
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}
}

verus! {
pub(super) open spec fn binary_sites(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    decimal_entry(fs,bytes,w) && binary_code(fs) && op_args_code(fs,bytes)
        && op_emit_code(fs,bytes) && nt_helpers(fs)
}

/// The depth check is the only remaining decision after loading a binary
/// rule. Even the no-result row assertion consumes its two operands.
#[verifier::spinoff_prover]
pub(super) proof fn binary_item(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, k: u64) -> (q: Plain)
    requires binary_sites(fs,bytes,w), binary_input(p,s,i,k),
    ensures ({
        let pos = native_spans(s,0)[i].0 as u64;
        let token = (p.l[5]+1+i) as u64;
        let m = p.h[p.l[10] as int].len();
        let cost = p.paid+30*(m+k);
        let g = rule_give(k as int);
        let l = unbound_slots(p,pos,token).update(19,k).update(29,(3*k) as u64)
            .update(24,2).update(25,g);
        &&& pos == native_spans(s,0)[i].0 && token == p.l[5]+1+i
        &&& q.h[p.h.len() as int] == read_diag(pos)
        &&& q.h[token as int] == cells(rule_name(k as int))
        &&& if p.l[18] < 2 {
            &&& p.leads(fs,bytes,Turn::Fail(p.h.len() as u64,q))
            &&& q == (Plain { pc: 513, l, h: p.h.push(read_diag(pos)),
                paid: cost+497, used: p.used+read_diag(pos).len(), ..p })
        } else {
            let d = (p.l[18]-2) as u64;
            &&& p.run(fs,bytes,(422+17*(m+k)+25*g) as nat) == Turn::Go(q)
            &&& p.leads(fs,bytes,Turn::Go(q))
            &&& q == (Plain { l: l.update(26,2).update(18,(d+g) as u64), h: q.h,
                paid: cost+688+34*g, used: p.used+read_diag(pos).len()+binary_cells(d,k), ..p })
            &&& q.h[41] == p.h[41]+binary_text(d,k) && q.h.len() == p.h.len()+4+g
            &&& q.l[6] == p.l[6]+2 && q.l[18] == p.l[18]-2+g
            &&& body_tables(q,s) && entries(q.h,q.l[3] as int,15)
        }
    }),
        forall |j:int| 0 <= j < p.h.len() && j != 41 ==> #[trigger] q.h[j] == p.h[j],
{
    hide(Plain::run);
    hide(binary_code);
    hide(first_emit_code);
    hide(op_emit_code);
    hide(op_args_code);
    hide(nt_helpers);
    hide(number_code);
    hide(helper_code);
    hide(body_scan_code);
    hide(binary_text);
    hide(binary_cells);
    let a = primitive_select(fs,bytes,w,p,s,i,k);
    let b = primitive_stack(fs,bytes,a);
    let token = (p.l[5]+1+i) as u64;
    assert(p.l[5] > 41 && token < p.h.len());
    if p.l[18] < 2 {
        p.follow(fs,bytes,a,Turn::Fail(p.h.len() as u64,b));
        assert forall |j:int| 0 <= j < p.h.len() && j != 41 implies #[trigger] b.h[j] == p.h[j] by {}
        return b;
    }
    retain_entries(p.h,b.h,p.l[3] as int,15);
    let q = binary_write(fs,bytes,b,k);
    assert(q.h[p.h.len() as int] == b.h[p.h.len() as int] && q.h[token as int] == b.h[token as int]);
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 implies #[trigger] q.h[j] == p.h[j] by {
        assert(q.h[j] == b.h[j]);
    }
    assert(ext_equal(q.l,a.l.update(26,2).update(18,q.l[18])));
    assert(body_preserved(p,q));
    body_retain(p,q,s);
    retain_entries(p.h,q.h,p.l[3] as int,15);
    let steps = (290+17*(p.h[p.l[10] as int].len()+k)) as nat;
    p.chain(fs,bytes,steps,a,10);
    p.chain(fs,bytes,steps+10,b,if rule_give(k as int) == 0 {122nat} else {147nat});
    a.follow(fs,bytes,b,Turn::Go(q));
    p.follow(fs,bytes,a,Turn::Go(q));
    q
}
}

verus! {
/// The actual first comparison. The following separator is needed to
/// distinguish the semicolon from a longer word beginning with it.
#[verifier::spinoff_prover]
proof fn binary_eq(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>) -> (q: Plain)
    requires binary_sites(fs,bytes,w), body_tables(p,s), p.id == 27, p.pc == 142,
        p.depth == 4, p.x == Words::Empty, p.l[6] == 14, p.l[18] == 2,
        p.h.len()+5 <= u64::MAX, 42 < p.l[3], p.l[4] == p.l[3]+1, entries(p.h,p.l[3] as int,15),
        p.h[p.l[10] as int] == seq![(p.l[5]+3) as u64], p.h[p.l[5]+3] == seq![97u64],
        row_alphabet(s), first_read_prefix(s), s.len() >= 23, s[16] == 48, s[17] == 32,
        s[18] == 101, s[19] == 113, s[20] == 32, s[21] == 59, whitespace(s[22] as u64),
    ensures p.leads(fs,bytes,Turn::Go(q)), body_tables(q,s), q.l[5] == p.l[5],
        q.id == 27, q.pc == 142, q.depth == 4, q.x == Words::Empty, q.rest == p.rest,
        carried_layout(p) ==> carried_layout(q),
        q.l.len() == 30, q.l[1] == 41, q.l[6] == 16, q.l[7] == 18, q.l[15] == q.l[5]+8,
        q.l[18] == 1, q.l[19] == 10, q.l[24] == 2, q.l[25] == 1, q.l[26] == 2, q.l[29] == 30,
        q.l[3] == p.l[3], q.l[4] == p.l[4], entries(q.h,q.l[3] as int,15),
        q.l[8] == p.l[8], q.l[9] == p.l[9], q.l[12] == p.l[12], q.l[13] == p.l[13],
        q.l[10] == p.l[10], q.l[27] == p.l[27], q.h[q.l[10] as int] == p.h[p.l[10] as int],
        q.h[q.l[27] as int] == p.h[p.l[27] as int], q.h[q.l[5]+8] == seq![101u64,113],
        lex_pair(q.h,q.l[5] as int,s,16,q.l[5]+9,(21int,22int)), q.h[q.l[5]+9] == seq![59u64],
        q.h[41] == p.h[41]+binary_text(0,10), q.h[41].len() == p.h[41].len()+51,
        q.paid == p.paid+1052, q.used == p.used+89, q.h.len() == p.h.len()+5,
        native_kept(p,q),
{
    hide(binary_sites);
    hide(Plain::run);
    hide(binary_input);
    binary_first_eq(p,s);
    let q = binary_item(fs,bytes,w,p,s,7,10);
    assert(ext_equal(cells(rule_name(10)),seq![101u64,113]));
    assert(q.l[5] == p.l[5] && q.l[6] == 16 && q.l[18] == 1);
    assert(41 < p.l[10] < p.l[27] < p.h.len());
    assert(q.h[p.l[10] as int] == p.h[p.l[10] as int]);
    assert(q.h[p.l[27] as int] == p.h[p.l[27] as int]);
    body_at_cursor(q,s,8);
    assert(ext_equal(cells(s.subrange(21,22)),seq![59u64]));
    reveal_with_fuel(decimal,2);
    assert(read_diag(18).len() == 25 && binary_cells(0,10) == 64);
    assert(binary_text(0,10).len() == 51);
    q
}
}

verus! {
/// Extend an already witnessed path with a finite suffix. Keep the
/// original prepared state as witness for both observation points.
#[verifier::spinoff_prover]
proof fn link_eq(fs: Seq<Function>, bytes: Seq<u8>, m: Machine, p: Plain, a: Plain, q: Plain, k: nat)
    -> (n: nat)
    requires poised(fs,500_000_000,m,p), p.run(fs,bytes,k) == Turn::Go(a),
        a.leads(fs,bytes,Turn::Go(q)), within(500_000_000,q),
    ensures a.run(fs,bytes,n) == Turn::Go(q), p.run(fs,bytes,k+n) == Turn::Go(q),
        surely(fs,bytes,500_000_000,m,k+n,Turn::Go(q)),
{
    hide(Plain::run);
    hide(poised);
    hide(surely);
    let n = choose |n:nat| #[trigger] a.run(fs,bytes,n) == Turn::Go(q);
    p.chain(fs,bytes,k,a,n);
    carry(fs,bytes,500_000_000,m,p,Turn::Go(q),k+n);
    n
}
}

verus! {
#[verifier::spinoff_prover]
proof fn restore_eq(a: Plain, q: Plain)
    requires native_kept(a,q), 42 < a.h.len() <= q.h.len(), a.h[41].len() == 118,
        named_at(a.h,7,names()),
    ensures q.h[42] == a.h[42], q.h[1] == a.h[1], q.h[2] == a.h[2],
        q.h[4] == a.h[4], q.h[5] == a.h[5], named_at(q.h,7,names()),
{
    hide(named_at);
    dictionary_survives(a.h,q.h);
}
}
verus! {
/// Byte conditions on the unmodified source, including the separator
/// after the first semicolon. These imply the earlier decimal prefix.
pub(super) open spec fn equality_prefix(s: Seq<u8>) -> bool {
    s.len() >= 23 && s[16] == 48 && s[17] == 32 && s[18] == 101 && s[19] == 113
        && s[20] == 32 && s[21] == 59 && whitespace(s[22] as u64)
}

proof fn before_eq(s: Seq<u8>)
    requires equality_prefix(s),
    ensures s.len() >= 18, s[16] == 48, s[17] == 32,
{
}
}
verus! {
/// State after the first equality, relative to the very same execution
/// that has just emitted the zero literal.
pub(super) open spec fn comparison(a: Plain, q: Plain, text: Seq<u8>, table: Seq<u8>) -> bool {
    &&& q.id == 27 && q.pc == 142 && q.depth == 4 && q.x == Words::Empty
    &&& body_tables(q,text) && q.l.len() == 30 && q.l[1] == 41
    &&& q.l[6] == 16 && q.l[7] == 18 && q.l[15] == q.l[5]+8 && q.l[18] == 1
    &&& q.l[19] == 10 && q.l[24] == 2 && q.l[25] == 1 && q.l[26] == 2 && q.l[29] == 30
    &&& 42 < q.l[3] && q.l[4] == q.l[3]+1 && entries(q.h,q.l[3] as int,15)
    &&& q.h[q.l[10] as int] == seq![(q.l[5]+3) as u64] && q.h[q.l[27] as int] == seq![]
    &&& q.h[q.l[5]+8] == seq![101u64,113] && q.h[q.l[5]+9] == seq![59u64]
    &&& lex_pair(q.h,q.l[5] as int,text,16,q.l[5]+9,(21int,22int))
    &&& q.h[41] == a.h[41]+binary_text(0,10) && q.h[41].len() == 169
    &&& q.paid == a.paid+1052 && q.used == a.used+89 && q.h.len() == a.h.len()+5
    &&& q.paid <= 272_236_563 && q.used <= 4_167_800+table.len() && q.h.len() <= 595_158
    &&& within(500_000_000,q)
    &&& native_kept(a,q)
}

#[verifier::spinoff_prover]
proof fn compare_after_zero(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    a: Plain, s: Seq<u8>, table: Seq<u8>) -> (q: Plain)
    requires binary_sites(fs,bytes,w), zero_state(a,s,table), table.len() == GENESIS_BYTES,
        first_pending(a,s),
        row_alphabet(s), first_read_prefix(s), equality_prefix(s),
    ensures a.leads(fs,bytes,Turn::Go(q)), comparison(a,q,s,table),
        first_pending(q,s),
        carried_layout(a) ==> carried_layout(q),
        q.h[42] == a.h[42], q.h[1] == a.h[1], q.h[2] == a.h[2],
        q.h[4] == a.h[4], q.h[5] == a.h[5], named_at(q.h,7,names()),
        within(500_000_000,q),
{
    hide(native_kept);
    hide(first_pending);
    hide(carried_layout);
    hide(binary_sites);
    hide(Plain::leads);
    hide(row_alphabet);
    hide(first_read_prefix);
    hide(named_at);
    hide(body_tables);
    hide(entries);
    hide(binary_text);
    hide(lex_pair);
    assert(42 < a.h.len()) by { reveal(entries); }
    let q = binary_eq(fs,bytes,w,a,s);
    keep_pending(a,q,s);
    restore_eq(a,q);
    crate::business_bounds::genesis_table_fits();
    q
}
}
verus! {
#[verifier::spinoff_prover]
proof fn equality_sites(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    main:usize, id:usize, ordered:usize, render:usize)
    requires ordered_publication_code(fs, bytes, main, id, ordered, render),
        reads(fs, bytes, w), first_body_code(fs,bytes), read_head_code(fs,bytes),
        decimal_path(fs,w), binary_code(fs), op_args_code(fs,bytes), op_emit_code(fs,bytes),
    ensures binary_sites(fs,bytes,w), nt_helpers(fs),
{
    hide(ordered_publication_code);
    hide(first_body_code);
    hide(read_head_code);
    hide(decimal_path);
    hide(binary_code);
    hide(op_args_code);
    hide(op_emit_code);
    hide(nt_helpers);
    hide(helper_code);
    hide(number_code);
    nt_helpers_from_ordered(fs,bytes,main,id,ordered,render);
    super::row_code::parser_facts(fs,bytes,w);
}
}

verus! {
/// Link the comparison to the same execution as the first read and zero.
/// All conditions on the template are on its original bytes.
#[verifier::spinoff_prover]
pub(super) proof fn ordinary_eq(fs: Seq<Function>, bytes: Seq<u8>, s: Seq<u8>, table: Seq<u8>,
    root: crate::procedure::ReplayStart, heap: ReplayHeap, h: crate::mode_heap::ModeHeap,
    v: Seq<Machine>, out: Seq<Answer>, w: Parser, main: usize, id: usize, ordered: usize,
    render: usize, parent: usize, pc: int, nodes: Seq<RawNode>, obs: Seq<Goal>, views: Seq<Layout>,
    source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>) -> (r: (nat, Plain, nat, Plain))
    requires root.initial(fs, s, 500_000_000), main < 127, table.len() == GENESIS_BYTES,
        loaded(0, s, table, &heap, &h),
        mode_block(fs, bytes, 0, v, out, 0), v[0] == prepared(root, heap),
        out.len() >= 4 && out[3] == Answer::Moved ==> mode_block(fs, bytes, 0, v, out, 4),
        ordered_publication_code(fs, bytes, main, id, ordered, render),
        render_rows(fs, w.parse, render, parent, pc), reads(fs, bytes, w),
        render_genesis_code(fs, bytes, render), super::neg_code(fs, 0),
        render_runtime_code(fs, bytes, render, 28), legal_source(s, nodes, obs, views),
        machine_code(fs, bytes, source, wrapper, header),
        lexical_code(fs,bytes,w), row_alphabet(source+wrapper),
        syntax_code(fs,bytes), read_head_code(fs,bytes),
        identifier_head(fs,w), chars_code(fs,w), find_code(fs), vars_code(fs),
        arg_read_code(fs,bytes), arg_store_code(fs), arg_end_code(fs),
        hdr_code(fs,bytes), first_body_code(fs,bytes),
        decimal_path(fs,w), decimal_suffix_code(fs,bytes),
        predicate_column(fs,bytes) || (first_read_prefix(source+wrapper) && equality_prefix(source+wrapper)),
        binary_code(fs), op_args_code(fs,bytes), op_emit_code(fs,bytes),
    ensures v.len() > 8, out.len() >= 8, v[8].id == main, v[8].b.vm.frame.pc == 18,
        forall |i:int| 0 <= i < 8 ==> #[trigger] out[i] == Answer::Moved,
        r.1.h[41] == cells(header).push(10)+hdr_text()+first_emit_text()+zero_text(),
        r.1.h[41].len() == 118, r.1.run(fs,bytes,r.2) == Turn::Go(r.3),
        comparison(r.1,r.3,source+wrapper,table),
        first_pending(r.3,source+wrapper),
        carried_layout(r.3),
        cross_input(r.3,source+wrapper,8), cross_ok(r.3),
        semi_code(fs,bytes) && register_code(fs) ==> cross_code(fs,bytes),
        within(500_000_000,r.3), r.3.h[1] == cells(s), r.3.h[2] == cells(table),
        r.3.h[4].len() == 0, r.3.h[5].len() == 0, named_at(r.3.h,7,names()),
        bound_rows(s,r.3.h[42],nodes,obs,views),
        next_declaration(source+wrapper) && semi_code(fs,bytes) && register_code(fs)
            ==> published_first(fs,bytes,source+wrapper,table,v[8],r.1,r.3,r.0+r.2),
        predicate_column(fs,bytes) ==> between_source(source+wrapper),
        predicate_column(fs,bytes) && semi_code(fs,bytes) && register_code(fs)
            && start_code(fs,bytes,w) && walk_code(fs,bytes,w)
            ==> predicate_run(fs,bytes,v[8],r.3,source+wrapper,r.0+r.2),
        predicate_column(fs,bytes) && semi_code(fs,bytes) && register_code(fs)
            && start_code(fs,bytes,w) && walk_code(fs,bytes,w)
            && placed_code(fs,bytes) && swap_source(source+wrapper)
            ==> third_run(fs,bytes,v[8],r.1,r.3,source+wrapper,r.0,r.2),
        note_execution(fs,bytes,w,v[8],r.1,r.3,source+wrapper,r.0,r.2),
        surely(fs,bytes,500_000_000,v[8],r.0+r.2,Turn::Go(r.3)),
        exists |p:Plain| poised(fs,500_000_000,v[8],p)
            && #[trigger] p.run(fs,bytes,r.0) == Turn::Go(r.1)
            && p.run(fs,bytes,r.0+r.2) == Turn::Go(r.3),
{
    hide(third_run);
    hide(fourth_run);
    hide(fourth_source);
    hide(note_execution);
    hide(swap_source);
    hide(placed_code);
    hide(predicate_column);
    hide(predicate_run);
    hide(between_source);
    hide(start_code);
    hide(walk_code);
    hide(next_declaration);
    hide(semi_code);
    hide(register_code);
    hide(published_first);
    hide(cross_input);
    hide(cross_ok);
    hide(cross_code);
    hide(loaded);
    hide(equality_prefix);
    hide(cells);
    hide(names);
    hide(super::neg_code);
    hide(crate::procedure::ReplayStart::initial);
    hide(comparison);
    hide(first_pending);
    hide(carried_layout);
    hide(zero_state);
    hide(reads);
    hide(Plain::leads);
    hide(native_kept);
    hide(machine_code);
    hide(render_genesis_code);
    hide(render_runtime_code);
    hide(render_rows);
    hide(ordered_publication_code);
    hide(first_read_prefix);
    hide(row_alphabet);
    hide(chars_code);
    hide(vars_code);
    hide(find_code);
    hide(identifier_head);
    hide(arg_read_code);
    hide(arg_store_code);
    hide(arg_end_code);
    hide(zero_text);
    hide(first_emit_text);
    hide(hdr_text);
    hide(hdr_code);
    hide(named_at);
    hide(helper_code);
    hide(number_code);
    hide(decimal_path);
    hide(nt_helpers);
    hide(lex_pair);
    hide(mode_block);
    hide(legal_source);
    hide(first_body_code);
    hide(lexical_code);
    hide(syntax_code);
    hide(read_head_code);
    hide(decimal_suffix_code);
    hide(binary_code);
    hide(decimal_entry);
    hide(binary_sites);
    hide(binary_text);
    hide(op_emit_code);
    hide(op_args_code);
    hide(body_tables);
    hide(entries);
    hide(Plain::run);
    hide(poised);
    hide(surely);
    predicate_from_text(fs,bytes,source,wrapper,header);
    before_eq(source+wrapper);
    let (k,f,m,a) = ordinary_zero(fs,bytes,s,table,root,heap,h,v,out,w,main,id,ordered,render,
        parent,pc,nodes,obs,views,source,wrapper,header);
    equality_sites(fs,bytes,w,main,id,ordered,render);
    let q = compare_after_zero(fs,bytes,w,a,source+wrapper,table);
    let p = choose |p:Plain| poised(fs,500_000_000,v[8],p)
        && #[trigger] p.run(fs,bytes,k) == Turn::Go(f)
        && p.run(fs,bytes,k+m) == Turn::Go(a);
    let n = link_eq(fs,bytes,v[8],p,a,q,k+m);
    assert(p.run(fs,bytes,k+m+n) == Turn::Go(q));
    assert(exists |z:Plain| poised(fs,500_000_000,v[8],z)
        && #[trigger] z.run(fs,bytes,k+m) == Turn::Go(a)
        && z.run(fs,bytes,k+m+n) == Turn::Go(q)) by {
        assert(p.run(fs,bytes,k+m) == Turn::Go(a));
    }
    predicate_after(fs,bytes,w,source+wrapper,table,v[8],p,a,q,k+m+n);
    note_after(fs,bytes,w,v[8],p,a,q,source,wrapper,header,table,k+m,n);
    (k+m,a,n,q)
}
}

verus! {
/// The first declaration has not been published yet. Its name is the
/// second original token. Both destination tables follow all tokens.
pub(super) open spec fn first_pending(p: Plain, s: Seq<u8>) -> bool {
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    &&& p.l.len() == 30 && 42 < t && t+2 < f && f == t+1+native_spans(s,0).len()
    &&& f+1 < p.h.len() && p.l[13] == f+1
    &&& p.h[f] == seq![] && p.h[f+1] == seq![]
    &&& p.l[8] == t+2 && p.l[9] == 1 && p.h[t+2] == cells(seq![110u8,111,116])
}

#[verifier::spinoff_prover]
proof fn pending_at_header(a: Plain, b: Plain, c: Plain, d: Plain, e: Plain, p: Plain, s: Seq<u8>)
    requires tokens_ready(a,b,s), declaration_ready(b,c), vars_ready(c,d), args_ready(d,e),
        body_ready(e,p), 77 < a.h.len(), b.h.len() < c.h.len() <= u64::MAX,
        d.l.len() == 30, d.l[10] == c.h.len(), p.l.len() == 30, p.l[5] == a.h.len(),
        p.l[8] == a.h.len()+2, p.l[9] == 1, p.h[p.l[8] as int] == cells(seq![110u8,111,116]),
        body_token(b.h,a.h.len() as int),
        forall |i:int| 0 <= i < e.h.len() && i != 41 ==> #[trigger] p.h[i] == e.h[i],
    ensures first_pending(p,s),
{
    hide(cells);
    let n = b.h.len() as int;
    assert(c.l[12] == n && c.l[13] == n+1);
    assert(d.h[n] == c.h[n] && d.h[n+1] == c.h[n+1]);
    assert(e.h[n] == d.h[n] && e.h[n+1] == d.h[n+1]);
    assert(p.h[n] == e.h[n] && p.h[n+1] == e.h[n+1]);
}

/// Neither the literal nor the comparison writes a declaration slot.
proof fn keep_pending(p: Plain, q: Plain, s: Seq<u8>)
    requires first_pending(p,s), q.l.len() == 30, p.h.len() <= q.h.len(), native_kept(p,q),
        q.l[5] == p.l[5], q.l[8] == p.l[8], q.l[9] == p.l[9],
        q.l[12] == p.l[12], q.l[13] == p.l[13],
    ensures first_pending(q,s),
{
    let f = p.l[12] as int;
    assert(q.h[f] == p.h[f] && q.h[f+1] == p.h[f+1]);
    assert(q.h[p.l[5]+2] == p.h[p.l[5]+2]);
}
}

verus! {
pub(super) open spec fn semi_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& end_code(fs,bytes)
    &&& c[230].kind == Kind::Local(Local::Get(16)) && c[231].kind == Kind::Op(23)
    &&& c[239].kind == Kind::Local(Local::Get(27)) && c[240].kind == Kind::Op(13)
    &&& c[241].kind == Kind::If(245) && c[242].kind == Kind::Local(Local::Get(16))
    &&& c[243].kind == Kind::Op(23) && c[245].kind == Kind::Local(Local::Get(1))
    &&& column_text(c[246].kind,bytes,seq![115u8,48,125])
    &&& c[247].kind == Kind::Call(13) && c[248].kind == Kind::Op(22)
    &&& c[249].kind == Kind::Break(635)
}
/// run stops as soon as a failure is reached. Proving Go immediately
/// before the failing operation distinguishes its exact step from an upper bound.
pub(super) open spec fn before_control_fail(q: Plain) -> Plain {
    Plain { x:Words::Put(q.l[16],Box::new(Words::Empty)), paid:q.paid-2, ..q }
}


pub(super) open spec fn control_need(k: u64) -> u64 {
    if k == 0 || k == 4 || k == 6 { 1 } else { 0 }
}

#[verifier::spinoff_prover]
proof fn control_height_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (f: Plain)
    requires body_scan_code(fs), semi_code(fs,bytes), super::neg_code(fs,0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[19] < 7,
    ensures p.run(fs,bytes,22) == Turn::Go(f),
        f == (Plain { pc:229, paid:p.paid+45,
            x:Words::Put(if p.l[18] == control_need(p.l[19]) { 0 } else { 1 },Box::new(Words::Empty)), ..p }),
{
    let e = Words::Empty;
    let a = Plain { pc:215, paid:p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let k = p.l[19];
    let x = Words::Put(if k == 0 { 1 } else { 0 },Box::new(Words::Put(p.l[18],Box::new(e))));
    let b = Plain { pc:219, x, paid:a.paid+7, ..a };
    assert(a.run(fs,bytes,4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,5); }
    assert((0u64 | 0u64) == 0u64 && (0u64 | 1u64) == 1u64 && (1u64 | 0u64) == 1u64) by (compute);
    let y = Words::Put(if k == 0 || k == 4 { 1 } else { 0 },Box::new(Words::Put(p.l[18],Box::new(e))));
    let c = Plain { pc:223, paid:b.paid+10, x:y, ..b };
    assert(b.run(fs,bytes,4) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,5); }
    let ok = p.l[18] == control_need(k);
    let d = Plain { pc:228, x:Words::Put(if ok { 1 } else { 0 },Box::new(e)), paid:c.paid+14, ..c };
    assert(c.run(fs,bytes,5) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,6); }
    let f = gave(d,if ok { 0 } else { 1 },e,d.paid+7);
    assert(d.run(fs,bytes,5) == Turn::Go(f)) by {
        reveal_with_fuel(top,2);
        reveal_with_fuel(Plain::run,6);
    }
    d.chain(fs,bytes,5,f,0);
    c.chain(fs,bytes,5,d,5);
    b.chain(fs,bytes,4,c,10);
    a.chain(fs,bytes,4,b,14);
    p.chain(fs,bytes,4,a,18);
    f
}

/// The stack comparison precedes the nest check, even when both would fail.
#[verifier::spinoff_prover]
proof fn control_height(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), semi_code(fs,bytes), super::neg_code(fs,0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[19] < 7,
    ensures (if p.l[18] == control_need(p.l[19]) {
        p.run(fs,bytes,25) == Turn::Go(q)
            && q == (Plain { pc:235, paid:p.paid+48, l:p.l.update(18,0), ..p })
    } else {
        p.run(fs,bytes,25) == Turn::Fail(p.l[16],q)
            && p.run(fs,bytes,24) == Turn::Go(before_control_fail(q))
            && before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.l[16],q)
            && q == (Plain { pc:231, paid:p.paid+49, ..p })
    }),
{
    let f = control_height_test(fs,bytes,p);
    let ok = p.l[18] == control_need(p.l[19]);
    let q;
    if ok {
        q = Plain { pc:235, paid:f.paid+3, l:p.l.update(18,0), ..p };
        assert(f.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    } else {
        q = Plain { pc:231, paid:f.paid+4, ..p };
        assert(f.run(fs,bytes,2) == Turn::Go(before_control_fail(q))) by {
            reveal_with_fuel(Plain::run,3);
        }
        p.chain(fs,bytes,22,f,2);
        assert(f.run(fs,bytes,3) == Turn::Fail(p.l[16],q)) by { reveal_with_fuel(Plain::run,4); }
    }
    p.chain(fs,bytes,22,f,3);
    q
}

#[verifier::spinoff_prover]
proof fn semi_nest(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires semi_code(fs,bytes), p.id == 27, p.pc == 235, p.x == Words::Empty,
        p.l.len() == 30, p.l[19] == 6, held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= u64::MAX,
    ensures (if p.h[p.l[27] as int].len() == 0 {
        p.run(fs,bytes,7) == Turn::Go(q) && q == (Plain { pc:245, paid:p.paid+12, ..p })
    } else {
        p.run(fs,bytes,9) == Turn::Fail(p.l[16],q) && q == (Plain { pc:243, paid:p.paid+15, ..p })
    }),
{
    let a = end_compare(fs,bytes,p,6,251);
    let ok = p.h[p.l[27] as int].len() == 0;
    let b = Plain { pc:if ok { 245 } else { 242 }, paid:a.paid+5, ..a };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    if ok {
        p.chain(fs,bytes,4,a,3);
        b
    } else {
        let q = Plain { pc:243, paid:b.paid+3, ..p };
        assert(b.run(fs,bytes,2) == Turn::Fail(p.l[16],q)) by { reveal_with_fuel(Plain::run,3); }
        a.chain(fs,bytes,3,b,2);
        p.chain(fs,bytes,4,a,5);
        q
    }
}
}

verus! {
/// The native loop appends the declaration's saved name and its
/// argument count before returning to the token cursor.
pub(super) open spec fn register_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 643 < c.len()
    &&& c[635].kind == Kind::Local(Local::Get(12))
    &&& c[636].kind == Kind::Local(Local::Get(8))
    &&& c[637].kind == Kind::Op(16)
    &&& c[638].kind == Kind::Local(Local::Get(13)) && c[639].kind == Kind::Local(Local::Get(9))
    &&& c[640].kind == Kind::Op(16) && c[641].kind == Kind::End(Some(9))
    &&& c[15].kind == Kind::Break(642) && c[642].kind == Kind::Local(Local::Push(0))
    &&& c[643].kind == Kind::Finish
}

#[verifier::spinoff_prover]
pub(super) proof fn register_tables(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires register_code(fs), p.id == 27, p.pc == 635, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[12]), held(p.h,p.l[13]), p.l[12] != p.l[13],
    ensures p.run(fs,bytes,7) == Turn::Go(q), q.h.len() == p.h.len(),
        ({
            let f = p.l[12] as int;
            let a = p.l[13] as int;
            &&& q == (Plain { pc: 9, paid: p.paid+10, used: p.used+2,
                h: p.h.update(f,p.h[f].push(p.l[8])).update(a,p.h[a].push(p.l[9])), ..p })
            &&& q.h[f] == p.h[f].push(p.l[8]) && q.h[a] == p.h[a].push(p.l[9])
            &&& q.h[f].len() == p.h[f].len()+1 && q.h[a].len() == p.h[a].len()+1
            &&& q.h[f][p.h[f].len() as int] == p.l[8] && q.h[a][p.h[a].len() as int] == p.l[9]
            &&& forall |i:int| 0 <= i < p.h[f].len() ==> #[trigger] q.h[f][i] == p.h[f][i]
            &&& forall |i:int| 0 <= i < p.h[a].len() ==> #[trigger] q.h[a][i] == p.h[a][i]
            &&& forall |i:int| 0 <= i < p.h.len() && i != f && i != a ==> #[trigger] q.h[i] == p.h[i]
        }),
{
    let f = p.l[12] as int;
    let a = p.l[13] as int;
    let t = Plain { pc: 638, h: p.h.update(f,p.h[f].push(p.l[8])),
        paid: p.paid+5, used: p.used+1, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(t)) by { reveal_with_fuel(Plain::run,4); }
    let q = Plain { pc: 9, h: t.h.update(a,p.h[a].push(p.l[9])),
        paid: t.paid+5, used: t.used+1, ..t };
    assert(t.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    p.chain(fs,bytes,3,t,4);
    q
}

/// At an in-range cursor the equality test recognizes precisely the
/// exhausted table. Both arms have the same price: break costs zero.
#[verifier::spinoff_prover]
pub(super) proof fn register_next(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires read_head_code(fs,bytes), register_code(fs),
        p.id == 27, p.pc == 9, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[5]), p.l[6] <= p.h[p.l[5] as int].len() <= u64::MAX,
    ensures (if p.l[6] < p.h[p.l[5] as int].len() {
        p.run(fs,bytes,6) == Turn::Go(q) && q == (Plain { pc: 17, paid: p.paid+11, ..p })
    } else {
        p.run(fs,bytes,7) == Turn::Go(q) && q == (Plain { pc: 642, paid: p.paid+11, ..p })
    }),
{
    if p.l[6] < p.h[p.l[5] as int].len() {
        let q = Plain { pc: 17, paid: p.paid+11, ..p };
        assert(p.run(fs,bytes,6) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,7); }
        q
    } else {
        let q = Plain { pc: 642, paid: p.paid+11, ..p };
        assert(p.run(fs,bytes,7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,8); }
        q
    }
}

/// With the frame saved by nt_enter, the last declaration returns zero
/// to machine immediately after its call, keeping both completed tables.
pub(super) proof fn register_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    locals: Seq<u64>, rest: Frames) -> (q: Plain)
    requires register_code(fs), p.id == 27, p.pc == 642, p.depth == 4, p.x == Words::Empty,
        p.rest == (Frames::Above { id: 28, pc: 41, x: Words::Empty, l: locals, rest: Box::new(rest) }),
    ensures p.run(fs,bytes,2) == Turn::Go(q),
        q == (Plain { id: 28, pc: 42, x: Words::Put(0,Box::new(Words::Empty)), l: locals,
            depth: 3, rest, paid: p.paid+1, ..p }),
{
    let q = Plain { id: 28, pc: 42, x: Words::Put(0,Box::new(Words::Empty)), l: locals,
        depth: 3, rest, paid: p.paid+1, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    q
}
}

verus! {
/// The break is a separate zero-cost instruction after output_line.
#[verifier::spinoff_prover]
proof fn semi_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires semi_code(fs,bytes), nt_helpers(fs), p.id == 27, p.pc == 245, p.depth == 4,
        p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,18) == Turn::Go(q),
        q == (Plain { pc:635, h:p.h.push(seq![115u64,48,125]).update(41,
            p.h[41]+seq![115u64,48,125,10]), paid:p.paid+22, used:p.used+7, ..p }),
{
    let t = p.h.len() as u64;
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc:247, h:p.h.push(seq![115u64,48,125]), x, paid:p.paid+2, used:p.used+3, ..p };
    assert(ext_equal(cells(seq![115u8,48,125]),seq![115u64,48,125]));
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let b = nt_line(fs,bytes,a,t);
    assert(ext_equal((p.h[41]+a.h[t as int]).push(10),p.h[41]+seq![115u64,48,125,10]));
    let q = Plain { pc:635, h:b.h, paid:b.paid+2, used:b.used, ..p };
    assert(b.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    a.chain(fs,bytes,14,b,2);
    p.chain(fs,bytes,2,a,16);
    q
}
}

verus! {
/// A malformed return stack stops at the earlier diagnostic. The
/// nested-block diagnostic is reachable only with one return value.
#[verifier::spinoff_prover]
proof fn semi_body(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), semi_code(fs,bytes), super::neg_code(fs,0), nt_helpers(fs),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[19] == 6, p.l[1] == 41, 41 < p.h.len() < u64::MAX,
        held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= u64::MAX,
    ensures (if p.l[18] != 1 {
        p.run(fs,bytes,25) == Turn::Fail(p.l[16],q)
            && q == (Plain { pc:231, paid:p.paid+49, ..p })
    } else if p.h[p.l[27] as int].len() != 0 {
        p.run(fs,bytes,34) == Turn::Fail(p.l[16],q)
            && q == (Plain { pc:243, l:p.l.update(18,0), paid:p.paid+63, ..p })
    } else {
        p.run(fs,bytes,50) == Turn::Go(q)
            && q == (Plain { pc:635, l:p.l.update(18,0), paid:p.paid+82, used:p.used+7,
                h:p.h.push(seq![115u64,48,125]).update(41,p.h[41]+seq![115u64,48,125,10]), ..p })
    }),
{
    hide(Plain::run);
    hide(nt_helpers);
    hide(semi_code);
    hide(body_scan_code);
    let a = control_height(fs,bytes,p);
    if p.l[18] == 1 {
        let b = semi_nest(fs,bytes,a);
        if p.h[p.l[27] as int].len() == 0 {
            let q = semi_line(fs,bytes,b);
            a.chain(fs,bytes,7,b,18);
            p.chain(fs,bytes,25,a,25);
            q
        } else {
            p.chain(fs,bytes,25,a,9);
            b
        }
    } else {
        a
    }
}
}

verus! {
/// Scan the terminator and leave on the first failing instruction or
/// at the registration site. The word is obtained from the current pair.
#[verifier::spinoff_prover]
pub(super) proof fn semi_item(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64, w: u64)
    -> (q: Plain)
    requires body_scan_code(fs), read_head_code(fs,bytes), first_key_code(fs),
        semi_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 142, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[5]), p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX,
        p.h[p.l[5] as int][p.l[6] as int] == pos, p.h[p.l[5] as int][p.l[6]+1] == w,
        held(p.h,w), p.h[w as int] == seq![59u64], named_at(p.h,p.l[14],syntax_words()),
        p.l[1] == 41, 41 < p.h.len(), p.h.len()+2 <= u64::MAX,
        held(p.h,p.l[27]), p.l[27] != 41, p.h[p.l[27] as int].len() <= u64::MAX,
    ensures ({
        let l = p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
            .update(16,p.h.len() as u64).update(19,6);
        let h = p.h.push(read_diag(pos));
        let used = p.used+read_diag(pos).len();
        if p.l[18] != 1 {
            &&& p.run(fs,bytes,190) == Turn::Fail(p.h.len() as u64,q)
            &&& q == (Plain { pc:231, l, h, used, paid:p.paid+329, ..p })
        } else if p.h[p.l[27] as int].len() != 0 {
            &&& p.run(fs,bytes,199) == Turn::Fail(p.h.len() as u64,q)
            &&& q == (Plain { pc:243, l:l.update(18,0), h, used, paid:p.paid+343, ..p })
        } else {
            &&& p.run(fs,bytes,215) == Turn::Go(q)
            &&& q == (Plain { pc:635, l:l.update(18,0), paid:p.paid+362, used:used+7,
                h:h.push(seq![115u64,48,125]).update(41,p.h[41]+seq![115u64,48,125,10]), ..p })
        }
    }),
        q.l[6] == p.l[6]+2, q.h[q.l[16] as int] == read_diag(pos),
        q.h.len() <= p.h.len()+2, q.paid <= p.paid+362, q.used <= p.used+50,
        native_kept(p,q),
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(semi_code);
    hide(nt_helpers);
    hide(first_key_code);
    assert(ext_equal(cells(syntax_words()[6]),seq![59u64]));
    let a = control_enter(fs,bytes,p,pos,w,6);
    assert(a.h[p.l[27] as int] == p.h[p.l[27] as int]);
    let q = semi_body(fs,bytes,a);
    if p.l[18] != 1 {
        p.chain(fs,bytes,165,a,25);
    } else if p.h[p.l[27] as int].len() != 0 {
        p.chain(fs,bytes,165,a,34);
    } else {
        p.chain(fs,bytes,165,a,50);
    }
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    q
}
}

verus! {
/// After the two appends the token table still has the original spans,
/// while the function and arity tables each have exactly one entry.
pub(super) open spec fn first_registered(p: Plain, q: Plain, s: Seq<u8>) -> bool {
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    &&& q.id == 27 && q.pc == 9 && q.depth == 4 && q.x == Words::Empty && q.rest == p.rest
    &&& q.l.len() == 30 && q.l[1] == 41 && q.l[5] == t && q.l[6] == 18
    &&& q.l[7] == 21 && q.l[15] == t+9 && q.l[18] == 0 && q.l[19] == 6
    &&& q.l[8] == t+2 && q.l[9] == 1 && q.h[t+2] == cells(seq![110u8,111,116])
    &&& q.l[12] == f && q.l[13] == f+1 && f+1 < q.h.len()
    &&& q.h[f] == seq![q.l[8]] && q.h[f+1] == seq![1u64]
    &&& f == t+1+native_spans(s,0).len() && body_words(q.h,t,s)
    &&& q.h[41] == p.h[41]+seq![115u64,48,125,10] && q.h[41].len() == 173
    &&& q.paid == p.paid+372 && q.used == p.used+34 && q.h.len() == p.h.len()+2
    &&& forall |j:int| 0 <= j < p.h.len() && j != 41 && j != f && j != f+1
        ==> #[trigger] q.h[j] == p.h[j]
}

#[verifier::spinoff_prover]
proof fn publish_first(fs: Seq<Function>, bytes: Seq<u8>, a: Plain, p: Plain,
    s: Seq<u8>, table: Seq<u8>) -> (q: Plain)
    requires comparison(a,p,s,table), first_pending(p,s), first_body_code(fs,bytes),
        read_head_code(fs,bytes), semi_code(fs,bytes), register_code(fs), nt_helpers(fs),
    ensures p.run(fs,bytes,222) == Turn::Go(q), first_registered(p,q,s),
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(read_head_code);
    hide(first_key_code);
    hide(first_emit_code);
    hide(semi_code);
    hide(register_code);
    hide(nt_helpers);
    hide(named_at);
    hide(binary_text);
    hide(entries);
    hide(cells);
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    assert(held(p.h,p.l[5]) && p.h[t].len() <= u64::MAX);
    let b = semi_item(fs,bytes,p,21,(t+9) as u64);
    assert(b.h[f] == p.h[f] && b.h[f+1] == p.h[f+1]);
    let q = register_tables(fs,bytes,b);
    p.chain(fs,bytes,215,b,7);
    assert(ext_equal(q.h[f],seq![q.l[8]]));
    assert(ext_equal(q.h[f+1],seq![1u64]));
    assert(q.h[41] == b.h[41]);
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 && j != f && j != f+1
        implies #[trigger] q.h[j] == p.h[j] by {
        assert(q.h[j] == b.h[j] && b.h[j] == p.h[j]);
    }
    assert forall |j:int| t <= j <= t+native_spans(s,0).len()
        implies #[trigger] q.h[j] == p.h[j] by {}
    body_keep_words(p.h,q.h,t,s);
    assert(q.h[t+2] == p.h[t+2]);
    reveal_with_fuel(decimal,2);
    assert(read_diag(21).len() == 25) by { reveal(cells); }
    q
}
}

verus! {
pub(super) open spec fn next_declaration(s: Seq<u8>) -> bool {
    s.len() >= 26 && s[23] == 102 && s[24] == 110 && whitespace(s[25] as u64)
}

/// A new fn must really start at byte 23. Knowing only that byte 22
/// is a separator would allow the template to finish at that point.
#[verifier::spinoff_prover]
proof fn second_fn(s: Seq<u8>)
    requires row_alphabet(s), first_read_prefix(s), equality_prefix(s), next_declaration(s),
    ensures native_spans(s,0).len() > 9, native_spans(s,0)[9] == (23int,25int),
        cells(s.subrange(23,25)) == seq![102u64,110],
{
    body_head_spans(s);
    arg_single(s,16);
    lex_extent(s,18);
    lex_extent(s,21);
    lex_extent(s,23);
    assert(lex_end(s,18) == 20 && lex_end(s,21) == 22 && lex_end(s,23) == 25);
    reveal_with_fuel(native_spans,2);
    assert(native_spans(s,17) == seq![(18int,20int)] + native_spans(s,20));
    assert(native_spans(s,20) == seq![(21int,22int)] + native_spans(s,22));
    assert(native_spans(s,22) == seq![(23int,25int)] + native_spans(s,25));
    assert(ext_equal(cells(s.subrange(23,25)),seq![102u64,110]));
}

#[verifier::spinoff_prover]
proof fn second_cursor(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain,
    s: Seq<u8>) -> (r: Plain)
    requires first_registered(p,q,s), row_alphabet(s), first_read_prefix(s),
        equality_prefix(s), next_declaration(s), register_code(fs), read_head_code(fs,bytes),
    ensures q.run(fs,bytes,6) == Turn::Go(r),
        r == (Plain { pc:17, paid:q.paid+11, ..q }),
        lex_pair(r.h,r.l[5] as int,s,18,r.l[5]+10,(23int,25int)),
        r.h[r.l[5]+10] == seq![102u64,110],
{
    hide(Plain::run);
    hide(read_head_code);
    hide(register_code);
    hide(first_read_prefix);
    hide(row_alphabet);
    hide(next_declaration);
    hide(equality_prefix);
    second_fn(s);
    let t = q.l[5] as int;
    assert(lex_pair(q.h,t,s,18,t+10,native_spans(s,0)[9]));
    register_next(fs,bytes,q)
}
}

verus! {
/// The exact end of the first function and the next iteration on the same buffers.
pub(super) open spec fn after_semicolon(p: Plain, q: Plain, r: Plain, text: Seq<u8>, table: Seq<u8>) -> bool {
    &&& first_registered(p,q,text)
    &&& r == (Plain { pc:17, paid:q.paid+11, ..q })
    &&& lex_pair(r.h,r.l[5] as int,text,18,r.l[5]+10,(23int,25int))
    &&& r.h[r.l[5]+10] == seq![102u64,110]
    &&& r.paid == p.paid+383 && r.paid <= 272_236_946 && r.used <= 4_167_834+table.len()
    &&& r.h.len() <= 595_160 && within(500_000_000,r)
    &&& r.h[1] == p.h[1] && r.h[2] == p.h[2] && r.h[4] == p.h[4]
    &&& r.h[5] == p.h[5] && r.h[42] == p.h[42] && named_at(r.h,7,names())
}
}

verus! {
/// The two modified tables held no entries, whereas every mnemonic in
/// the old dictionary has a nonempty name of at most nine bytes.
#[verifier::spinoff_prover]
proof fn registered_buffers(p: Plain, q: Plain, s: Seq<u8>)
    requires first_registered(p,q,s), first_pending(p,s), named_at(p.h,7,names()),
        p.h[41].len() == 169,
    ensures q.h[1] == p.h[1], q.h[2] == p.h[2], q.h[4] == p.h[4],
        q.h[5] == p.h[5], q.h[42] == p.h[42], named_at(q.h,7,names()),
{
    hide(body_words);
    assert(q.h[7] == p.h[7]);
    assert forall |i:int| 0 <= i < names().len() implies held(q.h, #[trigger] q.h[7][i])
        && q.h[q.h[7][i] as int] == cells(names()[i]) by {
        let k = p.h[7][i];
        assert(held(p.h,k));
        name_placed(i);
        mnemonic_at(i);
        assert(2 <= p.h[k as int].len() <= 9);
        assert(k != 41 && k != p.l[12] && k != p.l[13]);
        assert(q.h[k as int] == p.h[k as int]);
    }
}

/// Keep both observation points on the original run. The continuation
/// retains all output and the same number of charged cells at PC17.
#[verifier::spinoff_prover]
proof fn publish_next(fs: Seq<Function>, bytes: Seq<u8>, a: Plain, p: Plain, text: Seq<u8>,
    table: Seq<u8>) -> (z: (Plain, Plain))
    requires comparison(a,p,text,table), first_pending(p,text), named_at(p.h,7,names()),
        read_head_code(fs,bytes), first_body_code(fs,bytes), semi_code(fs,bytes),
        register_code(fs), nt_helpers(fs), row_alphabet(text), first_read_prefix(text),
        equality_prefix(text), next_declaration(text), table.len() == GENESIS_BYTES,
    ensures p.run(fs,bytes,222) == Turn::Go(z.0), z.0.run(fs,bytes,6) == Turn::Go(z.1),
        p.run(fs,bytes,228) == Turn::Go(z.1), after_semicolon(p,z.0,z.1,text,table),
        within(500_000_000,z.1),
        p.h[41] == a.h[41]+binary_text(0,10), p.h[41].len() == 169,
{
    hide(Plain::run);
    hide(named_at);
    hide(body_words);
    hide(body_tables);
    hide(native_kept);
    hide(binary_text);
    hide(entries);
    hide(first_pending);
    hide(lex_pair);
    hide(semi_code);
    hide(register_code);
    hide(nt_helpers);
    hide(read_head_code);
    hide(first_body_code);
    hide(row_alphabet);
    hide(first_read_prefix);
    hide(equality_prefix);
    hide(next_declaration);
    let q = publish_first(fs,bytes,a,p,text,table);
    registered_buffers(p,q,text);
    let r = second_cursor(fs,bytes,p,q,text);
    p.chain(fs,bytes,222,q,6);
    crate::business_bounds::genesis_table_fits();
    (q,r)
}
}

verus! {
/// One witness covers the semicolon, the new table entries and the next header.
pub(super) open spec fn registered_run(fs: Seq<Function>, bytes: Seq<u8>, m: Machine,
    n: nat, b: Plain, q: Plain, r: Plain) -> bool {
    exists |p:Plain| poised(fs,500_000_000,m,p)
        && #[trigger] p.run(fs,bytes,n) == Turn::Go(b)
        && p.run(fs,bytes,n+222) == Turn::Go(q)
        && p.run(fs,bytes,n+228) == Turn::Go(r)
}
}

verus! {
/// Both observations are on the execution issued from the same host state.
#[verifier::spinoff_prover]
proof fn link_registered(fs: Seq<Function>, bytes: Seq<u8>, m: Machine, p: Plain,
    b: Plain, q: Plain, r: Plain, n: nat)
    requires poised(fs,500_000_000,m,p), p.run(fs,bytes,n) == Turn::Go(b),
        b.run(fs,bytes,222) == Turn::Go(q), b.run(fs,bytes,228) == Turn::Go(r),
        within(500_000_000,r),
    ensures surely(fs,bytes,500_000_000,m,n+228,Turn::Go(r)),
        registered_run(fs,bytes,m,n,b,q,r),
{
    hide(Plain::run);
    hide(poised);
    hide(surely);
    p.chain(fs,bytes,n,b,222);
    p.chain(fs,bytes,n,b,228);
    assert(p.run(fs,bytes,n+222) == Turn::Go(q));
    assert(p.run(fs,bytes,n+228) == Turn::Go(r));
    carry(fs,bytes,500_000_000,m,p,Turn::Go(r),n+228);
}
}

verus! {
/// If another declaration follows the semicolon, the same host execution
/// reaches both the first published tables and the next declaration.
pub(super) open spec fn published_first(fs: Seq<Function>, bytes: Seq<u8>, text: Seq<u8>,
    table: Seq<u8>, m: Machine, a: Plain, b: Plain, n: nat) -> bool {
    &&& b.h[41] == a.h[41]+binary_text(0,10) && b.h[41].len() == 169
    &&& exists |q:Plain, r:Plain| #[trigger] after_semicolon(b,q,r,text,table)
        && b.run(fs,bytes,222) == Turn::Go(q) && q.run(fs,bytes,6) == Turn::Go(r)
        && surely(fs,bytes,500_000_000,m,n+228,Turn::Go(r))
        && registered_run(fs,bytes,m,n,b,q,r)
}

#[verifier::spinoff_prover]
proof fn ordinary_semicolon(fs: Seq<Function>, bytes: Seq<u8>, text: Seq<u8>,
    table: Seq<u8>, m: Machine, p: Plain, a: Plain, b: Plain, n: nat)
    requires comparison(a,b,text,table), first_pending(b,text), named_at(b.h,7,names()),
        read_head_code(fs,bytes), first_body_code(fs,bytes), semi_code(fs,bytes),
        register_code(fs), nt_helpers(fs), row_alphabet(text), first_read_prefix(text),
        equality_prefix(text), next_declaration(text), table.len() == GENESIS_BYTES,
        poised(fs,500_000_000,m,p), p.run(fs,bytes,n) == Turn::Go(b),
    ensures published_first(fs,bytes,text,table,m,a,b,n),
{
    hide(registered_run);
    hide(after_semicolon);
    hide(Plain::run);
    hide(within);
    hide(surely);
    hide(poised);
    hide(named_at);
    hide(comparison);
    hide(binary_text);
    hide(first_pending);
    hide(semi_code);
    hide(register_code);
    hide(nt_helpers);
    hide(read_head_code);
    hide(first_body_code);
    hide(row_alphabet);
    hide(first_read_prefix);
    hide(equality_prefix);
    hide(next_declaration);
    let (q,r) = publish_next(fs,bytes,a,b,text,table);
    link_registered(fs,bytes,m,p,b,q,r,n);
    assert(after_semicolon(b,q,r,text,table));
}
}
verus! {
/// The three literals passed to output_line. That call supplies the LF.
pub(super) open spec fn control_literal(k: u64) -> Seq<u8> {
    if k == 0 {
        seq![b'i',b'f',b' ',b's',b'0',b'!',b'=',b'0',b'{']
    } else if k == 1 {
        seq![b'l',b'o',b'o',b'p',b'{']
    } else {
        seq![b'r',b'e',b't',b'u',b'r',b'n',b' ',b's',b'0',b';']
    }
}

pub(super) open spec fn control_text(k: u64) -> Seq<u64> {
    cells(control_literal(k))
}

/// Both opening arms push their own syntax index after dropping the call result.
pub(super) open spec fn control_line_site(c: Seq<Instruction>, bytes: Seq<u8>, i: int, k: u64) -> bool {
    &&& 0 <= i && i+4 < c.len()
    &&& c[i].kind == Kind::Local(Local::Get(1))
    &&& column_text(c[i+1].kind,bytes,control_literal(k))
    &&& c[i+2].kind == Kind::Call(13) && c[i+3].kind == Kind::Op(22)
    &&& if k == 4 {
        c[i+4].kind == Kind::End(None)
    } else {
        &&& i+7 < c.len()
        &&& c[i+4].kind == Kind::Local(Local::Get(27))
        &&& c[i+5].kind == Kind::Local(Local::Push(k))
        &&& c[i+6].kind == Kind::Op(16) && c[i+7].kind == Kind::End(None)
    }
}

pub(super) open spec fn control_lines(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len()
    &&& control_line_site(c,bytes,255,0)
    &&& control_line_site(c,bytes,267,1)
    &&& control_line_site(c,bytes,342,4)
}

/// One copy for the literal, one for the output, LF, and an optional marker.
pub(super) open spec fn control_used(k: u64) -> nat {
    if k == 0 { 20 } else if k == 1 { 12 } else { 21 }
}

pub(super) open spec fn control_heap(h: Seq<Seq<u64>>, n: int, k: u64) -> Seq<Seq<u64>> {
    let text = control_text(k);
    let g = h.push(text).update(41,(h[41]+text).push(10));
    if k == 4 { g } else { g.update(n,h[n].push(k)) }
}

/// Enter after the syntax comparison. The depth test is later for if and
/// loop, so even a push from depth 64 has already changed both buffers.
#[verifier::spinoff_prover]
pub(super) proof fn control_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64) -> (q: Plain)
    requires control_lines(fs,bytes), nt_helpers(fs),
        p.id == 27, p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        41 < p.h.len() < u64::MAX, held(p.h,p.l[27]), p.l[27] != 41,
        (k == 0 && p.pc == 255) || (k == 1 && p.pc == 267) || (k == 4 && p.pc == 342),
    ensures p.run(fs,bytes,if k == 4 { 18 } else { 21 }) == Turn::Go(q),
        q == (Plain { pc: if k == 0 { 263 } else if k == 1 { 275 } else { 347 },
            h: control_heap(p.h,p.l[27] as int,k), used: p.used+control_used(k),
            paid: p.paid+(if k == 4 { 22nat } else { 27 }), ..p }),
        q.h.len() == p.h.len()+1, q.h[p.h.len() as int] == control_text(k),
        q.h[41] == (p.h[41]+control_text(k)).push(10),
        q.h[p.l[27] as int] == (if k == 4 { p.h[p.l[27] as int] } else { p.h[p.l[27] as int].push(k) }),
{
    hide(nt_helpers);
    let i = p.pc as int;
    let n = p.l[27] as int;
    let t = p.h.len() as u64;
    let text = control_text(k);
    assert(control_line_site(fs[27].code@,bytes,i,k));
    assert(control_used(k) == 2*text.len()+(if k == 4 { 1nat } else { 2 }));
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc: (i+2) as usize, h: p.h.push(text), x,
        paid: p.paid+2, used: p.used+text.len(), ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let b = nt_line(fs,bytes,a,t);
    assert(b.pc == i+3 && b.h[n] == p.h[n]);
    let q = Plain { pc: if k == 0 { 263 } else if k == 1 { 275 } else { 347 },
        h: control_heap(p.h,n,k), used: p.used+control_used(k),
        paid: p.paid+(if k == 4 { 22nat } else { 27 }), ..p };
    if k == 4 {
        assert(b.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
        a.chain(fs,bytes,14,b,2);
        p.chain(fs,bytes,2,a,16);
    } else {
        assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
        a.chain(fs,bytes,14,b,5);
        p.chain(fs,bytes,2,a,19);
    }
    q
}
}

verus! {
pub(super) open spec fn control_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& semi_code(fs,bytes) && control_lines(fs,bytes)
    &&& fs[27].code@[280].kind == Kind::Local(Local::Get(16))
    &&& fs[27].code@[281].kind == Kind::Op(23)
}

pub(super) open spec fn open_kind(k: u64) -> bool {
    k == 0 || k == 1 || k == 4
}

/// Two independent tests precede the depth check. An if still executes the
/// loop comparison even after pushing its own marker. Return skips both writes.
#[verifier::spinoff_prover]
proof fn control_open(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires control_code(fs,bytes), nt_helpers(fs), p.id == 27, p.depth == 4, p.pc == 235,
        p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41, open_kind(p.l[19]),
        41 < p.h.len() < u64::MAX, held(p.h,p.l[27]), p.l[27] != 41,
    ensures ({
        let k = p.l[19];
        let n = p.l[27] as int;
        &&& p.run(fs,bytes,if k == 4 { 12 } else { 33 }) == Turn::Go(q)
        &&& q == (if k == 4 { Plain { pc:275, paid:p.paid+21, ..p } }
            else { Plain { pc:275, paid:p.paid+48, used:p.used+control_used(k),
                h:control_heap(p.h,n,k), ..p } })
        &&& q.h.len() == p.h.len()+(if k == 4 { 0nat } else { 1 })
        &&& q.h[n].len() == p.h[n].len()+(if k == 4 { 0nat } else { 1 })
    }),
{
    hide(Plain::run);
    hide(nt_helpers);
    hide(control_heap);
    hide(control_lines);
    let k = p.l[19];
    let a = end_compare(fs,bytes,p,6,251);
    let b = end_compare(fs,bytes,a,0,263);
    if k == 4 {
        let q = end_compare(fs,bytes,b,1,275);
        a.chain(fs,bytes,4,b,4);
        p.chain(fs,bytes,4,a,8);
        q
    } else {
        let q;
        if k == 0 {
            let c = control_line(fs,bytes,b,k);
            q = end_compare(fs,bytes,c,1,275);
            b.chain(fs,bytes,21,c,4);
        } else {
            let c = end_compare(fs,bytes,b,1,275);
            q = control_line(fs,bytes,c,k);
            b.chain(fs,bytes,4,c,21);
        }
        a.chain(fs,bytes,4,b,25);
        p.chain(fs,bytes,4,a,29);
        q
    }
}

/// The two opening words reach this check after writing the line and marker.
#[verifier::spinoff_prover]
proof fn control_depth(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires control_code(fs,bytes), p.id == 27, p.pc == 275, p.x == Words::Empty,
        p.l.len() == 30, held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= u64::MAX,
    ensures (if p.h[p.l[27] as int].len() <= 64 {
        p.run(fs,bytes,5) == Turn::Go(q) && q == (Plain { pc:283, paid:p.paid+10, ..p })
    } else {
        p.run(fs,bytes,7) == Turn::Fail(p.l[16],q) && q == (Plain { pc:281, paid:p.paid+13, ..p })
            && p.run(fs,bytes,6) == Turn::Go(before_control_fail(q))
            && before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.l[16],q)
    }),
{
    hide(control_lines);
    if p.h[p.l[27] as int].len() <= 64 {
        let q = Plain { pc:283, paid:p.paid+10, ..p };
        assert(p.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
        q
    } else {
        let a = Plain { pc:280, paid:p.paid+10, ..p };
        assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
        let q = Plain { pc:281, paid:a.paid+3, ..p };
        assert(a.run(fs,bytes,1) == Turn::Go(before_control_fail(q))) by { reveal_with_fuel(Plain::run,2); }
        p.chain(fs,bytes,5,a,1);
        assert(a.run(fs,bytes,2) == Turn::Fail(p.l[16],q)) by { reveal_with_fuel(Plain::run,3); }
        p.chain(fs,bytes,5,a,2);
        q
    }
}
}

verus! {
/// Return emits after the depth check. All three kinds skip the break scan
/// and re-enter the outer word loop without changing the word cursor.
#[verifier::spinoff_prover]
proof fn control_close(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires control_code(fs,bytes), nt_helpers(fs), p.id == 27, p.depth == 4, p.pc == 283,
        p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41, open_kind(p.l[19]),
        held(p.h,p.l[27]), p.l[27] != 41, 41 < p.h.len(),
        p.l[19] == 4 ==> p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,if p.l[19] == 4 { 37 } else { 19 }) == Turn::Go(q),
        q == (if p.l[19] == 4 { Plain { pc:142, paid:p.paid+50, used:p.used+control_used(4),
            h:control_heap(p.h,p.l[27] as int,4), ..p } }
            else { Plain { pc:142, paid:p.paid+28, ..p } }),
{
    hide(nt_helpers);
    hide(control_heap);
    hide(control_lines);
    let a = end_compare(fs,bytes,p,2,316);
    let b = end_compare(fs,bytes,a,3,338);
    let c = end_compare(fs,bytes,b,4,347);
    let e = if p.l[19] == 4 { control_line(fs,bytes,c,4) } else { c };
    let f = end_compare(fs,bytes,e,5,380);
    let q = Plain { pc:142, ..f };
    assert(f.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    e.chain(fs,bytes,4,f,3);
    if p.l[19] == 4 { c.chain(fs,bytes,18,e,7); }
    let n: nat = if p.l[19] == 4 { 25 } else { 7 };
    b.chain(fs,bytes,4,c,n);
    a.chain(fs,bytes,4,b,n+4);
    p.chain(fs,bytes,4,a,n+8);
    q
}
}

verus! {
/// Start after syntax lookup. With one operand for if or return (none for
/// loop), the operand count is cleared by PC235 before either possible write.
#[verifier::spinoff_prover]
proof fn control_body(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), control_code(fs,bytes), super::neg_code(fs,0), nt_helpers(fs),
        p.id == 27, p.depth == 4, p.pc == 211, p.x == Words::Empty, p.l.len() == 30,
        p.l[1] == 41, open_kind(p.l[19]), 41 < p.h.len() < u64::MAX,
        held(p.h,p.l[27]), p.l[27] != 41, p.h[p.l[27] as int].len() <= 65,
    ensures ({
        let k = p.l[19];
        let n = p.l[27] as int;
        let l = p.l.update(18,0);
        let out = control_heap(p.h,n,k);
        let used = p.used+control_used(k);
        if p.l[18] != control_need(k) {
            &&& p.run(fs,bytes,25) == Turn::Fail(p.l[16],q)
            &&& p.run(fs,bytes,24) == Turn::Go(before_control_fail(q))
            &&& before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.l[16],q)
            &&& q == (Plain { pc:231, paid:p.paid+49, ..p })
        } else if p.h[n].len() + (if k == 4 { 0nat } else { 1 }) > 64 {
            &&& p.run(fs,bytes,if k == 4 { 44 } else { 65 }) == Turn::Fail(p.l[16],q)
            &&& p.run(fs,bytes,if k == 4 { 43 } else { 64 }) == Turn::Go(before_control_fail(q))
            &&& before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.l[16],q)
            &&& q == (if k == 4 { Plain { pc:281, l, paid:p.paid+82, ..p } }
                    else { Plain { pc:281, l, h:out, used, paid:p.paid+109, ..p } })
        } else {
            &&& p.run(fs,bytes,if k == 4 { 79 } else { 82 }) == Turn::Go(q)
            &&& q == (Plain { pc:142, l, h:out, used,
                paid:p.paid+(if k == 4 { 129nat } else { 134 }), ..p })
        }
    }),
{
    hide(Plain::run);
    hide(Plain::turn);
    hide(before_control_fail);
    hide(nt_helpers);
    hide(body_scan_code);
    hide(semi_code);
    hide(control_lines);
    hide(control_heap);
    let k = p.l[19];
    let a = control_height(fs,bytes,p);
    if p.l[18] != control_need(k) { return a; }
    let b = control_open(fs,bytes,a);
    let n = p.l[27] as int;
    let c = control_depth(fs,bytes,b);
    if b.h[n].len() > 64 {
        if k == 4 {
            a.chain(fs,bytes,12,b,6);
            p.chain(fs,bytes,25,a,18);
            a.chain(fs,bytes,12,b,7);
            p.chain(fs,bytes,25,a,19);
        } else {
            a.chain(fs,bytes,33,b,6);
            p.chain(fs,bytes,25,a,39);
            a.chain(fs,bytes,33,b,7);
            p.chain(fs,bytes,25,a,40);
        }
        c
    } else {
        let q = control_close(fs,bytes,c);
        if k == 4 {
            b.chain(fs,bytes,5,c,37);
            a.chain(fs,bytes,12,b,42);
            p.chain(fs,bytes,25,a,54);
        } else {
            b.chain(fs,bytes,5,c,19);
            a.chain(fs,bytes,33,b,24);
            p.chain(fs,bytes,25,a,57);
        }
        q
    }
}
}

verus! {
/// One iteration reads the token and position from the supplied pair, constructs
/// its own diagnostic and looks up the input bytes before testing the stack.
/// Depth 65 covers the local return check, without claiming it is reachable.
#[verifier::spinoff_prover]
pub(super) proof fn control_item(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64,
    w: u64, k: u64) -> (q: Plain)
    requires body_scan_code(fs), read_head_code(fs,bytes), first_key_code(fs),
        control_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 142, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[5]), p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX,
        p.h[p.l[5] as int][p.l[6] as int] == pos, p.h[p.l[5] as int][p.l[6]+1] == w,
        held(p.h,w), control_key(k,p.h[w as int]), open_kind(k), named_at(p.h,p.l[14],syntax_words()),
        p.l[1] == 41, 41 < p.h.len(), p.h.len()+2 <= u64::MAX,
        held(p.h,p.l[27]), p.l[27] != 41, p.h[p.l[27] as int].len() <= 65,
    ensures ({
        let n = p.l[27] as int;
        let l = p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
            .update(16,p.h.len() as u64).update(19,k);
        let h = p.h.push(read_diag(pos));
        let used = p.used+read_diag(pos).len();
        let cost = p.paid+30*k;
        if p.l[18] != control_need(k) {
            &&& p.run(fs,bytes,(88+17*k) as nat) == Turn::Fail(p.h.len() as u64,q)
            &&& p.run(fs,bytes,(87+17*k) as nat) == Turn::Go(before_control_fail(q))
            &&& before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.h.len() as u64,q)
            &&& q == (Plain { pc:231, l, h, used, paid:cost+149, ..p })
        } else if p.h[n].len() + (if k == 4 { 0nat } else { 1 }) > 64 {
            &&& p.run(fs,bytes,if k == 4 { 174 } else { (127+17*k) as nat })
                == Turn::Go(before_control_fail(q))
            &&& before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.h.len() as u64,q)
            &&& p.run(fs,bytes,if k == 4 { 175 } else { (128+17*k) as nat })
                == Turn::Fail(p.h.len() as u64,q)
            &&& q == (if k == 4 { Plain { pc:281, l:l.update(18,0), h, used, paid:p.paid+302, ..p } }
                else { Plain { pc:281, l:l.update(18,0), h:control_heap(h,n,k),
                    used:used+control_used(k), paid:cost+209, ..p } })
        } else {
            &&& p.run(fs,bytes,if k == 4 { 210 } else { (145+17*k) as nat }) == Turn::Go(q)
            &&& q == (Plain { l:l.update(18,0), h:control_heap(h,n,k), used:used+control_used(k),
                paid:if k == 4 { p.paid+349 } else { cost+234 }, ..p })
        }
    }),
        q.l[6] == p.l[6]+2, q.h[q.l[16] as int] == read_diag(pos),
        q.h.len() <= p.h.len()+2, q.paid <= p.paid+349, q.used <= p.used+64,
        body_preserved(p,q),
{
    hide(Plain::run);
    hide(Plain::turn);
    hide(before_control_fail);
    hide(body_scan_code);
    hide(control_code);
    hide(nt_helpers);
    hide(first_key_code);
    hide(control_key);
    hide(control_text);
    let a = control_enter(fs,bytes,p,pos,w,k);
    let n = p.l[27] as int;
    assert(a.h[n] == p.h[n]);
    let q = control_body(fs,bytes,a);
    let count = (63+17*k) as nat;
    if p.l[18] != control_need(k) {
        p.chain(fs,bytes,count,a,24);
        p.chain(fs,bytes,count,a,25);
    } else if p.h[n].len() + (if k == 4 { 0nat } else { 1 }) > 64 {
        p.chain(fs,bytes,count,a,if k == 4 { 43 } else { 64 });
        p.chain(fs,bytes,count,a,if k == 4 { 44 } else { 65 });
    } else {
        p.chain(fs,bytes,count,a,if k == 4 { 79 } else { 82 });
    }
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    q
}
}

verus! {
/// These two control words use the same output helper, with six bytes
/// before the newline in both cases.
pub(super) open spec fn branch_literal(k: u64) -> Seq<u8> {
    if k == 2 { seq![b'}',b'e',b'l',b's',b'e',b'{'] }
    else { seq![b'b',b'r',b'e',b'a',b'k',b';'] }
}

pub(super) open spec fn branch_site(c: Seq<Instruction>, bytes: Seq<u8>, i: int, k: u64) -> bool {
    &&& 0 <= i && i+4 < c.len()
    &&& c[i].kind == Kind::Local(Local::Get(1))
    &&& column_text(c[i+1].kind,bytes,branch_literal(k))
    &&& c[i+2].kind == Kind::Call(13) && c[i+3].kind == Kind::Op(22)
    &&& c[i+4].kind == Kind::End(None)
}

/// Load the diagnostic and stop. The stack must be empty on entry.
pub(super) open spec fn branch_stop(c: Seq<Instruction>, i: int) -> bool {
    &&& 0 <= i && i+1 < c.len()
    &&& c[i].kind == Kind::Local(Local::Get(16)) && c[i+1].kind == Kind::Op(23)
}

pub(super) open spec fn branch_top(c: Seq<Instruction>, i: int) -> bool {
    &&& 0 <= i && i+4 < c.len()
    &&& c[i].kind == Kind::Local(Local::Get(27)) && c[i+1].kind == Kind::Local(Local::Get(27))
    &&& c[i+2].kind == Kind::Op(13) && c[i+3].kind == Kind::Local(Local::Push(1))
    &&& c[i+4].kind == Kind::Op(1)
}

pub(super) open spec fn else_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 315 < c.len()
    &&& c[287].kind == Kind::Local(Local::Get(27)) && c[288].kind == Kind::Op(13)
    &&& c[289].kind == Kind::Call(0) && c[290].kind == Kind::If(294) && branch_stop(c,291)
    &&& branch_top(c,294) && c[299].kind == Kind::Op(14)
    &&& c[300].kind == Kind::If(304) && branch_stop(c,301)
    &&& branch_top(c,304) && c[309].kind == Kind::Local(Local::Push(2))
    &&& c[310].kind == Kind::Op(15) && branch_site(c,bytes,311,2)
}

pub(super) open spec fn break_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 379 < c.len()
    &&& c[351].kind == Kind::Local(Local::Push(0)) && c[352].kind == Kind::Local(Local::Set(26))
    &&& c[353].kind == Kind::Loop && c[354].kind == Kind::Local(Local::Get(26))
    &&& c[355].kind == Kind::Local(Local::Get(27)) && c[356].kind == Kind::Op(13)
    &&& c[357].kind == Kind::Op(10) && c[358].kind == Kind::If(362) && branch_stop(c,359)
    &&& c[362].kind == Kind::Local(Local::Get(27)) && c[363].kind == Kind::Local(Local::Get(26))
    &&& c[364].kind == Kind::Op(14) && c[365].kind == Kind::Local(Local::Push(1))
    &&& c[366].kind == Kind::Op(10) && c[367].kind == Kind::If(370)
    &&& c[368].kind == Kind::Break(375)
    &&& c[370].kind == Kind::Local(Local::Get(26)) && c[371].kind == Kind::Local(Local::Push(1))
    &&& c[372].kind == Kind::Op(0) && c[373].kind == Kind::Local(Local::Set(26))
    &&& c[374].kind == Kind::End(Some(353)) && branch_site(c,bytes,375,5)
}

pub(super) open spec fn branch_out(h: Seq<Seq<u64>>, k: u64) -> Seq<Seq<u64>> {
    let text = cells(branch_literal(k));
    h.push(text).update(41,(h[41]+text).push(10))
}

#[verifier::spinoff_prover]
proof fn branch_line(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64) -> (q: Plain)
    requires p.id == 27, p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        (k == 2 && p.pc == 311) || (k == 5 && p.pc == 375),
        41 < p.h.len() < u64::MAX, nt_helpers(fs), 27 < fs.len(),
        branch_site(fs[27].code@,bytes,p.pc as int,k),
    ensures p.run(fs,bytes,18) == Turn::Go(q),
        q == (Plain { pc:(p.pc+5) as usize, h:branch_out(p.h,k), paid:p.paid+22,
            used:p.used+13, ..p }),
{
    hide(nt_helpers);
    let t = p.h.len() as u64;
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let a = Plain { pc:(p.pc+2) as usize, h:p.h.push(cells(branch_literal(k))), x,
        paid:p.paid+2, used:p.used+6, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let b = nt_line(fs,bytes,a,t);
    let q = Plain { pc:(p.pc+5) as usize, h:b.h, paid:b.paid+2, used:b.used, ..p };
    assert(b.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    a.chain(fs,bytes,14,b,2);
    p.chain(fs,bytes,2,a,16);
    q
}

proof fn branch_failure(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires p.id == 27, p.pc < usize::MAX, p.x == Words::Empty, p.l.len() == 30,
        27 < fs.len(), branch_stop(fs[27].code@,p.pc as int),
    ensures p.run(fs,bytes,2) == Turn::Fail(p.l[16],q),
        branch_error(fs,bytes,p,2,p.l[16],q),
        p.run(fs,bytes,1) == Turn::Go(before_control_fail(q)),
        before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.l[16],q),
        q == (Plain { pc:(p.pc+1) as usize, paid:p.paid+3, ..p }),
{
    let q = Plain { pc:(p.pc+1) as usize, paid:p.paid+3, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(before_control_fail(q))) by { reveal_with_fuel(Plain::run,2); }
    assert(p.run(fs,bytes,2) == Turn::Fail(p.l[16],q)) by { reveal_with_fuel(Plain::run,3); }
    q
}
}

verus! {
// The mismatch arm only increments the cursor and returns to the loop head.
#[verifier::spinoff_prover]
proof fn break_step_continue(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires break_code(fs,bytes), p.id == 27, p.pc == 370, p.x == Words::Empty,
        p.l.len() == 30, p.l[26] < 64,
    ensures p.run(fs,bytes,5) == Turn::Go(Plain {
        pc:353, l:p.l.update(26,(p.l[26]+1) as u64), paid:p.paid+7, ..p
    }),
{
    reveal_with_fuel(Plain::run,6);
}

/// PC353 checks for exhaustion before reading the current marker.
/// The mismatch case advances exactly one slot.
#[verifier::spinoff_prover]
proof fn break_step(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: int) -> (q: Plain)
    requires break_code(fs,bytes), p.id == 27, p.pc == 353, p.x == Words::Empty, p.l.len() == 30,
        held(p.h,p.l[27]), p.l[26] == i, 0 <= i <= p.h[p.l[27] as int].len() <= 64,
    ensures ({
        let s = p.h[p.l[27] as int];
        if i == s.len() {
            &&& p.run(fs,bytes,8) == Turn::Fail(p.l[16],q)
            &&& q == (Plain { pc:360, paid:p.paid+14, ..p })
            &&& p.run(fs,bytes,7) == Turn::Go(before_control_fail(q))
            &&& before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.l[16],q)
        } else if s[i] == 1 {
            &&& p.run(fs,bytes,13) == Turn::Go(q)
            &&& q == (Plain { pc:375, paid:p.paid+23, ..p })
        } else {
            &&& p.run(fs,bytes,17) == Turn::Go(q)
            &&& q == (Plain { l:p.l.update(26,(i+1) as u64), paid:p.paid+30, ..p })
        }
    }),
{
    let s = p.h[p.l[27] as int];
    let a = Plain { pc:if i == s.len() { 359 } else { 362 }, paid:p.paid+11, ..p };
    assert(p.run(fs,bytes,6) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,7); }
    if i == s.len() {
        let q = branch_failure(fs,bytes,a);
        p.chain(fs,bytes,6,a,1);
        p.chain(fs,bytes,6,a,2);
        return q;
    }
    let b = Plain { pc:365, paid:a.paid+6, x:Words::Put(s[i],Box::new(Words::Empty)), ..a };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let c = Plain { pc:if s[i] == 1 { 368 } else { 370 }, paid:b.paid+6, ..a };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    a.chain(fs,bytes,3,b,3);
    p.chain(fs,bytes,6,a,6);
    if s[i] == 1 {
        let q = Plain { pc:375, ..c };
        assert(c.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
        p.chain(fs,bytes,12,c,1);
        q
    } else {
        let q = Plain { l:p.l.update(26,(i+1) as u64), paid:p.paid+30, ..p };
        break_step_continue(fs,bytes,c);
        p.chain(fs,bytes,12,c,5);
        q
    }
}

/// The result j is derived by the trace. j == len denotes exhaustion.
/// No prior marker between i and j can be a loop.
pub(super) open spec fn loop_stop(s: Seq<u64>, i: int, j: int) -> bool {
    &&& 0 <= i <= j <= s.len()
    &&& j < s.len() ==> s[j] == 1
    &&& forall |t:int| i <= t < j ==> #[trigger] s[t] != 1
}

#[verifier::spinoff_prover]
proof fn break_scan(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: int) -> (z: (int, Plain))
    requires break_code(fs,bytes), p.id == 27, p.pc == 353, p.x == Words::Empty, p.l.len() == 30,
        held(p.h,p.l[27]), p.l[26] == i, 0 <= i <= p.h[p.l[27] as int].len() <= 64,
    ensures ({
        let s = p.h[p.l[27] as int];
        let j = z.0;
        let q = z.1;
        let l = p.l.update(26,j as u64);
        &&& loop_stop(s,i,j)
        &&& if j == s.len() {
            &&& p.run(fs,bytes,(17*(j-i)+8) as nat) == Turn::Fail(p.l[16],q)
            &&& q == (Plain { pc:360, l, paid:p.paid+30*(j-i)+14, ..p })
            &&& p.run(fs,bytes,(17*(j-i)+7) as nat) == Turn::Go(before_control_fail(q))
            &&& before_control_fail(q).turn(fs,bytes) == Turn::Fail(p.l[16],q)
        } else {
            &&& p.run(fs,bytes,(17*(j-i)+13) as nat) == Turn::Go(q)
            &&& q == (Plain { pc:375, l, paid:p.paid+30*(j-i)+23, ..p })
        }
    }),
    decreases p.h[p.l[27] as int].len()-i,
{
    hide(Plain::run);
    hide(Plain::turn);
    hide(before_control_fail);
    hide(break_code);
    let s = p.h[p.l[27] as int];
    let a = break_step(fs,bytes,p,i);
    if i == s.len() || s[i] == 1 {
        assert(ext_equal(p.l.update(26,i as u64),p.l));
        return (i,a);
    }
    let (j,q) = break_scan(fs,bytes,a,i+1);
    assert(loop_stop(s,i+1,j));
    assert forall |t:int| i <= t < j implies #[trigger] s[t] != 1 by {
        if t != i { assert(i+1 <= t); }
    }
    assert(ext_equal(a.l.update(26,j as u64),p.l.update(26,j as u64)));
    if j == s.len() {
        p.chain(fs,bytes,17,a,(17*(j-i-1)+7) as nat);
        p.chain(fs,bytes,17,a,(17*(j-i-1)+8) as nat);
    } else {
        p.chain(fs,bytes,17,a,(17*(j-i-1)+13) as nat);
    }
    (j,q)
}
}

verus! {
/// A failing run alone is insensitive to unused steps. Keep the last
/// successful state as well as the actual diagnostic instruction.
pub(super) open spec fn branch_error(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    steps: nat, d: u64, q: Plain) -> bool {
    &&& steps > 0
    &&& p.run(fs,bytes,steps) == Turn::Fail(d,q)
    &&& p.run(fs,bytes,(steps-1) as nat) == Turn::Go(before_control_fail(q))
    &&& before_control_fail(q).turn(fs,bytes) == Turn::Fail(d,q)
}

proof fn branch_chain(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, a: Plain,
    i: nat, j: nat, d: u64, q: Plain)
    requires p.run(fs,bytes,i) == Turn::Go(a), branch_error(fs,bytes,a,j,d,q),
    ensures branch_error(fs,bytes,p,i+j,d,q),
{
    hide(Plain::run);
    p.chain(fs,bytes,i,a,j);
    p.chain(fs,bytes,i,a,(j-1) as nat);
}

#[verifier::spinoff_prover]
proof fn branch_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires body_scan_code(fs), control_code(fs,bytes), super::neg_code(fs,0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[19] == 2 || p.l[19] == 5, held(p.h,p.l[27]),
        p.h[p.l[27] as int].len() <= u64::MAX,
    ensures (if p.l[18] != 0 {
        branch_error(fs,bytes,p,25,p.l[16],q) && q == (Plain { pc:231, paid:p.paid+49, ..p })
    } else if p.h[p.l[27] as int].len() > 64 {
        branch_error(fs,bytes,p,44,p.l[16],q) && q == (Plain { pc:281, paid:p.paid+82, ..p })
    } else if p.l[19] == 2 {
        p.run(fs,bytes,46) == Turn::Go(q) && q == (Plain { pc:287, paid:p.paid+86, ..p })
    } else {
        p.run(fs,bytes,58) == Turn::Go(q) && q == (Plain { pc:351, paid:p.paid+107, ..p })
    }),
{
    hide(Plain::run);
    hide(Plain::turn);
    hide(before_control_fail);
    hide(control_lines);
    let a = control_height(fs,bytes,p);
    if p.l[18] != 0 { return a; }
    assert(ext_equal(p.l.update(18,0),p.l));
    let b = end_compare(fs,bytes,a,6,251);
    let c = end_compare(fs,bytes,b,0,263);
    let e = end_compare(fs,bytes,c,1,275);
    b.chain(fs,bytes,4,c,4);
    a.chain(fs,bytes,4,b,8);
    p.chain(fs,bytes,25,a,12);
    let f = control_depth(fs,bytes,e);
    if p.h[p.l[27] as int].len() > 64 {
        branch_chain(fs,bytes,p,e,37,7,p.l[16],f);
        return f;
    }
    p.chain(fs,bytes,37,e,5);
    let g = end_compare(fs,bytes,f,2,316);
    p.chain(fs,bytes,42,f,4);
    if p.l[19] == 2 { return g; }
    let h = end_compare(fs,bytes,g,3,338);
    let r = end_compare(fs,bytes,h,4,347);
    let q = end_compare(fs,bytes,r,5,380);
    h.chain(fs,bytes,4,r,4);
    g.chain(fs,bytes,4,h,8);
    p.chain(fs,bytes,46,g,12);
    q
}
}

verus! {
pub(super) open spec fn marked_else(h: Seq<Seq<u64>>, n: int) -> Seq<Seq<u64>> {
    h.update(n,h[n].update(h[n].len()-1,2))
}

/// Only the innermost marker is eligible. A second else must not
/// fall back to an if further out.
#[verifier::spinoff_prover]
proof fn else_mark(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires else_code(fs,bytes), super::neg_code(fs,0),
        p.id == 27, p.pc == 287, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= 64,
    ensures ({
        let n = p.l[27] as int;
        let s = p.h[n];
        if s.len() == 0 {
            branch_error(fs,bytes,p,10,p.l[16],q) && q == (Plain { pc:292, paid:p.paid+15, ..p })
        } else if s.last() != 0 {
            branch_error(fs,bytes,p,17,p.l[16],q) && q == (Plain { pc:302, paid:p.paid+30, ..p })
        } else {
            p.run(fs,bytes,22) == Turn::Go(q)
                && q == (Plain { pc:311, h:marked_else(p.h,n), paid:p.paid+42, ..p })
        }
    }),
{
    let n = p.l[27] as int;
    let s = p.h[n];
    let c = Plain { pc:289, x:Words::Put(s.len() as u64,Box::new(Words::Empty)), paid:p.paid+4, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,3); }
    let d = gave(c,if s.len() == 0 { 1 } else { 0 },Words::Empty,c.paid+7);
    assert(c.run(fs,bytes,5) == Turn::Go(d)) by {
        reveal_with_fuel(top,2);
        reveal_with_fuel(Plain::run,6);
    }
    let a = Plain { pc:if s.len() == 0 { 291 } else { 294 }, paid:p.paid+12, ..p };
    assert(d.run(fs,bytes,1) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,2); }
    c.chain(fs,bytes,5,d,1);
    p.chain(fs,bytes,2,c,6);
    if s.len() == 0 {
        let q = branch_failure(fs,bytes,a);
        branch_chain(fs,bytes,p,a,8,2,p.l[16],q);
        return q;
    }
    let x = Words::Put((s.len()-1) as u64,Box::new(Words::Put(p.l[27],Box::new(Words::Empty))));
    let e = Plain { pc:299, x, paid:a.paid+10, ..p };
    assert(a.run(fs,bytes,5) == Turn::Go(e)) by { reveal_with_fuel(Plain::run,6); }
    let b = Plain { pc:if s.last() != 0 { 301 } else { 304 }, paid:e.paid+5, ..p };
    assert(e.run(fs,bytes,2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,3); }
    a.chain(fs,bytes,5,e,2);
    p.chain(fs,bytes,8,a,7);
    if s.last() != 0 {
        let q = branch_failure(fs,bytes,b);
        branch_chain(fs,bytes,p,b,15,2,p.l[16],q);
        return q;
    }
    let f = Plain { pc:309, x, paid:b.paid+10, ..p };
    assert(b.run(fs,bytes,5) == Turn::Go(f)) by { reveal_with_fuel(Plain::run,6); }
    let q = Plain { pc:311, h:marked_else(p.h,n), paid:f.paid+5, ..p };
    assert(f.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    b.chain(fs,bytes,5,f,2);
    p.chain(fs,bytes,15,b,7);
    q
}

#[verifier::spinoff_prover]
proof fn else_body(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires else_code(fs,bytes), end_code(fs,bytes), super::neg_code(fs,0), nt_helpers(fs),
        p.id == 27, p.pc == 287, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[19] == 2, p.l[1] == 41, 41 < p.h.len() < u64::MAX,
        held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= 64,
    ensures ({
        let n = p.l[27] as int;
        let s = p.h[n];
        if s.len() == 0 {
            branch_error(fs,bytes,p,10,p.l[16],q) && q == (Plain { pc:292, paid:p.paid+15, ..p })
        } else if s.last() != 0 {
            branch_error(fs,bytes,p,17,p.l[16],q) && q == (Plain { pc:302, paid:p.paid+30, ..p })
        } else {
            p.run(fs,bytes,55) == Turn::Go(q)
                && q == (Plain { pc:142, h:branch_out(marked_else(p.h,n),2),
                    used:p.used+13, paid:p.paid+85, ..p })
        }
    }),
{
    hide(nt_helpers);
    hide(branch_out);
    hide(branch_error);
    let s = p.h[p.l[27] as int];
    let a = else_mark(fs,bytes,p);
    if s.len() == 0 || s.last() != 0 { return a; }
    let b = branch_line(fs,bytes,a,2);
    let c = end_compare(fs,bytes,b,3,338);
    let d = end_compare(fs,bytes,c,4,347);
    let e = end_compare(fs,bytes,d,5,380);
    let q = Plain { pc:142, ..e };
    assert(e.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    d.chain(fs,bytes,4,e,3);
    c.chain(fs,bytes,4,d,7);
    b.chain(fs,bytes,4,c,11);
    a.chain(fs,bytes,18,b,15);
    p.chain(fs,bytes,22,a,33);
    q
}
}

verus! {
/// Scan from the first slot, independently of the incoming scratch value.
/// The successful branch exits the search, not the enclosing token reader.
#[verifier::spinoff_prover]
proof fn break_body(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (z: (int, Plain))
    requires break_code(fs,bytes), end_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 351, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[1] == 41, 41 < p.h.len() < u64::MAX,
        held(p.h,p.l[27]), p.h[p.l[27] as int].len() <= 64,
    ensures ({
        let s = p.h[p.l[27] as int];
        let j = z.0;
        let q = z.1;
        let l = p.l.update(26,j as u64);
        &&& loop_stop(s,0,j)
        &&& if j == s.len() {
            branch_error(fs,bytes,p,(17*j+10) as nat,p.l[16],q)
                && q == (Plain { pc:360, l, paid:p.paid+30*j+16, ..p })
        } else {
            p.run(fs,bytes,(17*j+36) as nat) == Turn::Go(q)
                && q == (Plain { pc:142, l, h:branch_out(p.h,5),
                    used:p.used+13, paid:p.paid+30*j+47, ..p })
        }
    }),
{
    hide(nt_helpers);
    hide(branch_out);
    let a = Plain { pc:353, l:p.l.update(26,0), paid:p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let (j,b) = break_scan(fs,bytes,a,0);
    assert(ext_equal(a.l.update(26,j as u64),p.l.update(26,j as u64)));
    if j == p.h[p.l[27] as int].len() {
        branch_chain(fs,bytes,p,a,2,(17*j+8) as nat,p.l[16],b);
        return (j,b);
    }
    let c = branch_line(fs,bytes,b,5);
    let q = Plain { pc:142, ..c };
    assert(c.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    b.chain(fs,bytes,18,c,3);
    a.chain(fs,bytes,(17*j+13) as nat,b,21);
    p.chain(fs,bytes,2,a,(17*j+34) as nat);
    (j,q)
}
}

verus! {
/// Execute one original else or break. The index j is meaningful only
/// on the break search path and is derived from the current nesting.
/// The handle containing the diagnostic is fresh even in failure cases.
#[verifier::spinoff_prover]
pub(super) proof fn branch_item(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64,
    w: u64, k: u64) -> (z: (int, Plain))
    requires body_scan_code(fs), read_head_code(fs,bytes), first_key_code(fs),
        control_code(fs,bytes), else_code(fs,bytes), break_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 142, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[5]), p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX,
        p.h[p.l[5] as int][p.l[6] as int] == pos, p.h[p.l[5] as int][p.l[6]+1] == w,
        held(p.h,w), control_key(k,p.h[w as int]), k == 2 || k == 5,
        named_at(p.h,p.l[14],syntax_words()),
        p.l[1] == 41, 41 < p.h.len(), p.h.len()+2 <= u64::MAX,
        held(p.h,p.l[27]), p.l[27] != 41, p.h[p.l[27] as int].len() <= u64::MAX,
    ensures ({
        let n = p.l[27] as int;
        let s = p.h[n];
        let j = z.0;
        let q = z.1;
        let d = p.h.len() as u64;
        let l = p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
            .update(16,d).update(19,k);
        let h = p.h.push(read_diag(pos));
        let used = p.used+read_diag(pos).len();
        &&& if p.l[18] != 0 {
            &&& branch_error(fs,bytes,p,(88+17*k) as nat,d,q)
            &&& q == (Plain { pc:231, l, h, used, paid:p.paid+149+30*k, ..p })
        } else if s.len() > 64 {
            &&& branch_error(fs,bytes,p,(107+17*k) as nat,d,q)
            &&& q == (Plain { pc:281, l, h, used, paid:p.paid+182+30*k, ..p })
        } else if k == 2 {
            if s.len() == 0 {
                branch_error(fs,bytes,p,153,d,q)
                    && q == (Plain { pc:292, l, h, used, paid:p.paid+261, ..p })
            } else if s.last() != 0 {
                branch_error(fs,bytes,p,160,d,q)
                    && q == (Plain { pc:302, l, h, used, paid:p.paid+276, ..p })
            } else {
                p.run(fs,bytes,198) == Turn::Go(q)
                    && q == (Plain { l, h:branch_out(marked_else(h,n),2),
                        paid:p.paid+331, used:used+13, ..p })
            }
        } else {
            let r = l.update(26,j as u64);
            &&& loop_stop(s,0,j)
            &&& if j == s.len() {
                &&& 216+17*j <= 1313
                &&& branch_error(fs,bytes,p,(216+17*j) as nat,d,q)
                &&& q == (Plain { pc:360, l:r, h, used, paid:p.paid+373+30*j, ..p })
            } else {
                &&& 242+17*j <= 1313
                &&& p.run(fs,bytes,(242+17*j) as nat) == Turn::Go(q)
                &&& q == (Plain { l:r, h:branch_out(h,5), paid:p.paid+404+30*j, used:used+13, ..p })
            }
        }
        &&& body_preserved(p,q)
        &&& q.l[6] == p.l[6]+2 && q.l[16] == d && q.h[d as int] == read_diag(pos)
        &&& q.h.len() <= p.h.len()+2 && q.used <= p.used+56 && q.paid <= p.paid+2294
        &&& q.pc != 142 ==> q.h[41] == p.h[41] && q.h[n] == s
        &&& q.pc == 142 ==> q.h[41] == (p.h[41]+cells(branch_literal(k))).push(10)
            && q.h[n] == (if k == 2 { s.update(s.len()-1,2) } else { s })
    }),
{
    hide(Plain::run);
    hide(Plain::turn);
    hide(branch_error);
    hide(body_scan_code);
    hide(control_code);
    hide(nt_helpers);
    hide(else_code);
    hide(break_code);
    hide(first_key_code);
    hide(control_key);
    hide(branch_literal);
    assert(end_code(fs,bytes)) by { reveal(control_code); }
    let a = control_enter(fs,bytes,p,pos,w,k);
    let n = p.l[27] as int;
    let s = p.h[n];
    let d = p.h.len() as u64;
    assert(a.h[n] == s);
    let b = branch_guard(fs,bytes,a);
    let count = (63+17*k) as nat;
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    if p.l[18] != 0 {
        branch_chain(fs,bytes,p,a,count,25,d,b);
        return (0,b);
    }
    if s.len() > 64 {
        branch_chain(fs,bytes,p,a,count,44,d,b);
        return (0,b);
    }
    if k == 2 {
        p.chain(fs,bytes,count,a,46);
        let q = else_body(fs,bytes,b);
        if s.len() == 0 {
            branch_chain(fs,bytes,p,b,143,10,d,q);
        } else if s.last() != 0 {
            branch_chain(fs,bytes,p,b,143,17,d,q);
        } else {
            p.chain(fs,bytes,143,b,55);
        }
        (0,q)
    } else {
        p.chain(fs,bytes,count,a,58);
        let (j,q) = break_body(fs,bytes,b);
        if j == s.len() {
            branch_chain(fs,bytes,p,b,206,(17*j+10) as nat,d,q);
        } else {
            p.chain(fs,bytes,206,b,(17*j+36) as nat);
        }
        (j,q)
    }
}
}

verus! {
pub(super) open spec fn assign_key_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& first_key_code(fs)
    &&& c[391].kind == Kind::Local(Local::Get(15)) && c[392].kind == Kind::Local(Local::Push(1))
    &&& c[393].kind == Kind::Local(Local::Get(15)) && c[394].kind == Kind::Op(13)
    &&& c[395].kind == Kind::Local(Local::Push(1)) && c[396].kind == Kind::Op(1)
    &&& c[397].kind == Kind::Op(19) && c[398].kind == Kind::Local(Local::Set(23))
    &&& c[399].kind == Kind::End(None)
    &&& decimal_miss_site(c) && branch_stop(c,457)
}

/// A table of actual name handles, not a claimed answer from find.
pub(super) open spec fn indexed_slots(h: Seq<Seq<u64>>, a: u64) -> bool {
    &&& held(h,a) && h[a as int].len() <= u64::MAX
    &&& forall |i:int| 0 <= i < h[a as int].len() ==> held(h,#[trigger] h[a as int][i])
}
pub(super) open spec fn slot_table(h: Seq<Seq<u64>>, a: u64) -> bool {
    indexed_slots(h,a) && h[a as int].len() <= 64
}

pub(super) open spec fn slot_result(h: Seq<Seq<u64>>, a: u64, text: Seq<u64>, j: int) -> bool {
    let keys = h[a as int];
    &&& 0 <= j <= keys.len()
    &&& j < keys.len() ==> h[keys[j] as int] == text
    &&& forall |i:int| 0 <= i < j ==> h[#[trigger] keys[i] as int] != text
}

/// Induct on the table, before constructing either machine trace.
proof fn slot_index(h: Seq<Seq<u64>>, a: u64, text: Seq<u64>, end: int) -> (j: int)
    requires indexed_slots(h,a), 0 <= end <= h[a as int].len(),
    ensures 0 <= j <= end, j < end ==> h[h[a as int][j] as int] == text,
        forall |i:int| 0 <= i < j ==> h[#[trigger] h[a as int][i] as int] != text,
    decreases end,
{
    if end == 0 { return 0; }
    let keys = h[a as int];
    let r = slot_index(h,a,text,end-1);
    if r < end-1 || h[keys[end-1] as int] == text {
        r
    } else {
        assert forall |i:int| 0 <= i < end implies h[#[trigger] keys[i] as int] != text by {
            if i != end-1 { assert(i < r); }
        }
        end
    }
}

proof fn slot_answer(h: Seq<Seq<u64>>, a: u64, w: u64) -> (j: u64)
    requires indexed_slots(h,a), held(h,w),
    ensures slot_result(h,a,h[w as int],j as int),
        j < h[a as int].len() ==> indexed_at(h,a,w,j),
        j == h[a as int].len() ==> absent(h,a,w),
{
    let keys = h[a as int];
    let j = slot_index(h,a,h[w as int],keys.len() as int);
    assert forall |i:int| 0 <= i < keys.len() && i <= j implies
        held(h,#[trigger] keys[i]) && (h[keys[i] as int] == h[w as int] <==> i == j) by {}
    j as u64
}

/// A write slices off exactly one byte, also when the suffix is empty.
#[verifier::spinoff_prover]
proof fn assign_key(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires assign_key_code(fs), p.id == 27, p.pc == 381, p.l.len() == 30, p.x == Words::Empty,
        held(p.h,p.l[15]), p.h.len() < u64::MAX,
        0 < p.h[p.l[15] as int].len() <= u64::MAX, p.h[p.l[15] as int][0] == 62,
    ensures p.run(fs,bytes,19) == Turn::Go(q), ({
        let word = p.h[p.l[15] as int];
        let text = word.subrange(1,word.len() as int);
        q == (Plain { pc:400, h:p.h.push(text), l:p.l.update(21,1).update(23,p.h.len() as u64),
            paid:p.paid+33, used:p.used+text.len(), ..p })
    }),
{
    let w = p.l[15];
    let word = p.h[w as int];
    let text = word.subrange(1,word.len() as int);
    let e = Words::Empty;
    let a = Plain { pc:384, x:Words::Put(62,Box::new(e)), paid:p.paid+6, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    let b = Plain { pc:387, l:p.l.update(21,1), paid:a.paid+6, ..p };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let c = Plain { pc:391, l:b.l.update(23,w), paid:b.paid+4, ..b };
    assert(b.run(fs,bytes,4) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,5); }
    let x = Words::Put((word.len()-1) as u64,Box::new(Words::Put(1,Box::new(Words::Put(w,Box::new(e))))));
    let d = Plain { pc:397, x, paid:c.paid+11, ..c };
    assert(c.run(fs,bytes,6) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,7); }
    let q = Plain { pc:400, h:p.h.push(text), l:c.l.update(23,p.h.len() as u64),
        paid:d.paid+6, used:p.used+text.len(), ..p };
    assert(d.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    assert(ext_equal(q.l,b.l.update(23,p.h.len() as u64)));
    c.chain(fs,bytes,6,d,3);
    b.chain(fs,bytes,4,c,9);
    a.chain(fs,bytes,3,b,13);
    p.chain(fs,bytes,3,a,16);
    q
}
}

verus! {
/// Compare the returned index with the table length before reading the
/// height. A miss on a write stops here, unlike the non-write fallback.
proof fn assign_route(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, j: u64) -> (q: Plain)
    requires assign_key_code(fs), p.id == 27, p.pc == 403, p.l.len() == 30, p.l[21] == 1,
        p.x == Words::Put(j,Box::new(Words::Empty)),
        held(p.h,p.l[10]), j <= p.h[p.l[10] as int].len() <= 64,
    ensures ({
        let a = Plain { x:Words::Empty, l:p.l.update(20,j), ..p };
        if j == p.h[p.l[10] as int].len() {
            branch_error(fs,bytes,p,10,p.l[16],q) && q == (Plain { pc:458, paid:p.paid+16, ..a })
        } else {
            p.run(fs,bytes,8) == Turn::Go(q) && q == (Plain { pc:411, paid:p.paid+13, ..a })
        }
    }),
{
    let empty = Words::Empty;
    let miss = j == p.h[p.l[10] as int].len();
    let l = p.l.update(20,j);
    let x = Words::Put(p.l[10],Box::new(Words::Put(j,Box::new(empty))));
    let a = Plain { pc:406, x, l, paid:p.paid+3, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    let b = Plain { pc:if miss { 455 } else { 409 }, l, x:empty, paid:a.paid+8, ..p };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let c = Plain { pc:if miss { 457 } else { 411 }, paid:b.paid+2, ..b };
    assert(b.run(fs,bytes,2) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,3); }
    a.chain(fs,bytes,3,b,2);
    p.chain(fs,bytes,3,a,5);
    if !miss { return c; }
    let q = branch_failure(fs,bytes,c);
    branch_chain(fs,bytes,p,c,8,2,p.l[16],q);
    q
}

#[verifier::spinoff_prover]
proof fn assign_find(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (z: (u64, Plain))
    requires assign_key_code(fs), p.id == 27, p.pc == 400, p.depth == 4, p.x == Words::Empty,
        p.l.len() == 30, p.l[21] == 1, held(p.h,p.l[23]), slot_table(p.h,p.l[10]),
    ensures ({
        let j = z.0;
        let q = z.1;
        let l = p.l.update(20,j);
        &&& slot_result(p.h,p.l[10],p.h[p.l[23] as int],j as int)
        &&& if j == p.h[p.l[10] as int].len() {
            branch_error(fs,bytes,p,(22+17*j) as nat,p.l[16],q)
                && q == (Plain { pc:458, l, paid:p.paid+32+30*j, ..p })
        } else {
            p.run(fs,bytes,(25+17*j) as nat) == Turn::Go(q)
                && q == (Plain { pc:411, l, paid:p.paid+41+30*j, ..p })
        }
    }),
{
    hide(branch_error);
    let list = p.l[10];
    let key = p.l[23];
    let j = slot_answer(p.h,list,key);
    let e = Words::Empty;
    let x = Words::Put(key,Box::new(Words::Put(list,Box::new(e))));
    let a = Plain { pc:402, x, paid:p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    if j == p.h[list as int].len() {
        find_call(fs,bytes,a,list,key);
        let b = gave(a,j,e,a.paid+14+30*j);
        let q = assign_route(fs,bytes,b,j);
        p.chain(fs,bytes,2,a,(10+17*j) as nat);
        branch_chain(fs,bytes,p,b,(12+17*j) as nat,10,p.l[16],q);
        (j,q)
    } else {
        read_key_hit(fs,bytes,a,list,key,j);
        let b = gave(a,j,e,a.paid+26+30*j);
        let q = assign_route(fs,bytes,b,j);
        a.chain(fs,bytes,(15+17*j) as nat,b,8);
        p.chain(fs,bytes,2,a,(23+17*j) as nat);
        (j,q)
    }
}
}

verus! {
pub(super) open spec fn assign_emit_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& first_emit_code(fs,bytes)
    &&& c[411].kind == Kind::Local(Local::Get(18)) && c[412].kind == Kind::Call(0)
    &&& c[413].kind == Kind::If(417) && branch_stop(c,414)
    &&& c[417].kind == Kind::Local(Local::Get(18)) && c[418].kind == Kind::Local(Local::Push(1))
    &&& c[419].kind == Kind::Op(1) && c[420].kind == Kind::Local(Local::Set(18))
    &&& c[421].kind == Kind::Local(Local::Get(1)) && c[422].kind == Kind::Local(Local::Push(114))
    &&& c[423].kind == Kind::Op(16) && c[424].kind == Kind::Local(Local::Get(1))
    &&& c[425].kind == Kind::Local(Local::Get(20)) && c[426].kind == Kind::Op(21)
    &&& c[427].kind == Kind::Local(Local::Get(1)) && c[428].kind == Kind::Local(Local::Push(61))
    &&& c[429].kind == Kind::Op(16) && c[430].kind == Kind::Local(Local::Get(1))
    &&& c[431].kind == Kind::Local(Local::Get(18)) && c[432].kind == Kind::Call(20)
    &&& c[433].kind == Kind::Op(22) && c[434].kind == Kind::Else(450)
}

#[verifier::spinoff_prover]
proof fn assign_height(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires assign_emit_code(fs,bytes), super::neg_code(fs,0), p.id == 27, p.pc == 411,
        p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
    ensures (if p.l[18] == 0 {
        branch_error(fs,bytes,p,9,p.l[16],q) && q == (Plain { pc:415, paid:p.paid+12, ..p })
    } else {
        p.run(fs,bytes,11) == Turn::Go(q)
            && q == (Plain { pc:421, l:p.l.update(18,(p.l[18]-1) as u64), paid:p.paid+16, ..p })
    }),
{
    let d = p.l[18];
    let a = Plain { pc:412, x:Words::Put(d,Box::new(Words::Empty)), paid:p.paid+1, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,2); }
    let b = gave(a,if d == 0 { 1 } else { 0 },Words::Empty,a.paid+7);
    assert(a.run(fs,bytes,5) == Turn::Go(b)) by {
        reveal_with_fuel(top,2);
        reveal_with_fuel(Plain::run,6);
    }
    let c = Plain { pc:if d == 0 { 414 } else { 417 }, paid:b.paid+1, ..p };
    assert(b.run(fs,bytes,1) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,2); }
    a.chain(fs,bytes,5,b,1);
    p.chain(fs,bytes,1,a,6);
    if d == 0 {
        let q = branch_failure(fs,bytes,c);
        branch_chain(fs,bytes,p,c,7,2,p.l[16],q);
        return q;
    }
    let q = Plain { pc:421, l:p.l.update(18,(d-1) as u64), paid:c.paid+7, ..c };
    assert(c.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    p.chain(fs,bytes,7,c,4);
    q
}

/// The index on the left is the lookup result. The temporary on the
/// right is numbered by the already decremented stack height.
spec fn assign_prefix(j: u64, t: u64) -> Seq<u64> {
    seq![114u64]+cells(decimal(j))+seq![61u64,115]+cells(decimal(t))
}

pub(super) open spec fn assign_text(j: u64, t: u64) -> Seq<u64> {
    seq![114u64]+cells(decimal(j))+seq![61u64,115]+cells(decimal(t))+seq![59u64,10]
}

#[verifier::spinoff_prover]
proof fn assign_emit_prefix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (f: Plain)
    requires assign_emit_code(fs,bytes), p.id == 27, p.pc == 421,
        p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        p.l[18] < 128, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,22) == Turn::Go(f),
        f == (Plain { pc:450, h:p.h.update(41,p.h[41]+assign_prefix(p.l[20],p.l[18])),
            used:p.used+3+decimal(p.l[20]).len()+decimal(p.l[18]).len(), paid:p.paid+32, ..p }),
{
    let t = p.l[18];
    let j = p.l[20];
    let a = Plain { pc:424, h:p.h.update(41,p.h[41].push(114)),
        used:p.used+1, paid:p.paid+5, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    let b = Plain { pc:427, h:a.h.update(41,a.h[41]+cells(decimal(j))),
        used:a.used+decimal(j).len(), paid:a.paid+5, ..a };
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    let c = Plain { pc:430, h:b.h.update(41,b.h[41].push(61)),
        used:b.used+1, paid:b.paid+5, ..b };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    let x = Words::Put(t,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let d = Plain { pc:432, x, paid:c.paid+2, ..c };
    assert(c.run(fs,bytes,2) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,3); }
    let e = emit_read_s(fs,bytes,d,t);
    let f = Plain { pc:450, x:Words::Empty, paid:e.paid+2, ..e };
    assert(e.run(fs,bytes,2) == Turn::Go(f)) by { reveal_with_fuel(Plain::run,3); }
    assert(ext_equal(f.h[41],p.h[41]+assign_prefix(j,t)));
    assert(ext_equal(f.h,p.h.update(41,f.h[41])));
    d.chain(fs,bytes,9,e,2);
    c.chain(fs,bytes,2,d,11);
    b.chain(fs,bytes,3,c,13);
    a.chain(fs,bytes,3,b,16);
    p.chain(fs,bytes,3,a,19);
    f
}

#[verifier::spinoff_prover]
proof fn assign_emit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires assign_emit_code(fs,bytes), nt_helpers(fs), p.id == 27, p.pc == 421,
        p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        p.l[18] < 128, 41 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,47) == Turn::Go(q),
        q == (Plain { pc:142,
            h:p.h.push(seq![59u64]).update(41,p.h[41]+assign_text(p.l[20],p.l[18])),
            used:p.used+6+decimal(p.l[20]).len()+decimal(p.l[18]).len(), paid:p.paid+61, ..p }),
{
    let t = p.l[18];
    let j = p.l[20];
    let f = assign_emit_prefix(fs,bytes,p);
    let g = emit_read_line(fs,bytes,f);
    let q = emit_read_loop(fs,bytes,g);
    assert(ext_equal(q.h,p.h.push(seq![59u64]).update(41,q.h[41])));
    assert(ext_equal(q.h[41],p.h[41]+assign_text(j,t)));
    f.chain(fs,bytes,17,g,8);
    p.chain(fs,bytes,22,f,25);
    q
}
}

verus! {
/// At a lexer-produced assignment there is no matching syntax word.
/// Membership of the variable suffix is deliberately left open.
#[verifier::spinoff_prover]
pub(super) proof fn assign_from_tables(p: Plain, s: Seq<u8>, i: int, pos: u64, w: u64)
    requires body_tables(p,s), p.id == 27, p.pc == 142, p.depth == 4, p.x == Words::Empty,
        p.h.len()+3 <= u64::MAX, p.l[6] == 2*i, 0 <= i < native_spans(s,0).len(),
        w == p.l[5]+1+i, s.len() <= u64::MAX, ({
            let span = native_spans(s,0)[i];
            &&& 0 <= span.0 < span.1 <= s.len()
            &&& pos == span.0 && s[span.0] == b'>'
        }),
    ensures read_pair(p,pos,w), p.h[w as int][0] == 62, p.h[w as int].len() <= u64::MAX,
        slot_table(p.h,p.l[10]), ({
            let span = native_spans(s,0)[i];
            p.h[w as int].subrange(1,p.h[w as int].len() as int)
                == cells(s.subrange(span.0+1,span.1))
        }),
{
    body_at_cursor(p,s,i);
    let span = native_spans(s,0)[i];
    assert(lex_pair(p.h,p.l[5] as int,s,2*i,w as int,span));
    let text = s.subrange(span.0,span.1);
    assert(text[0] == b'>');
    assert(p.h[w as int][0] == 62);
    let y = p.h[p.l[14] as int];
    assert forall |j:int| 0 <= j < y.len() implies held(p.h,#[trigger] y[j])
        && p.h[y[j] as int] != p.h[w as int] by {
        assert(held(p.h,y[j]));
        assert(p.h[y[j] as int] == cells(syntax_words()[j]));
        assert(syntax_words()[j].len() > 0 && syntax_words()[j][0] != b'>');
        assert(p.h[y[j] as int][0] == syntax_words()[j][0]);
    }
    let vars = p.h[p.l[10] as int];
    assert forall |j:int| 0 <= j < vars.len() implies held(p.h,#[trigger] vars[j]) by {
        assert(p.l[5] < vars[j] < p.l[10]);
    }
    assert(ext_equal(p.h[w as int].subrange(1,p.h[w as int].len() as int),
        cells(s.subrange(span.0+1,span.1))));
}

/// Two fresh allocations (diagnostic and key) cannot affect a lookup
/// through slots that already referred to the old heap.
proof fn assign_table(h: Seq<Seq<u64>>, a: u64, diag: Seq<u64>, key: Seq<u64>)
    requires slot_table(h,a),
    ensures ({
        let g = h.push(diag).push(key);
        &&& slot_table(g,a)
        &&& forall |i:int| 0 <= i < h[a as int].len() ==>
            g[#[trigger] h[a as int][i] as int] == h[h[a as int][i] as int]
    }),
{
    let g = h.push(diag).push(key);
    let vars = h[a as int];
    assert(g[a as int] == vars);
    assert forall |i:int| 0 <= i < vars.len() implies
        held(g,#[trigger] vars[i]) && g[vars[i] as int] == h[vars[i] as int] by {
        assert(held(h,vars[i]));
    }
}

#[verifier::spinoff_prover]
proof fn assign_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64, w: u64)
    -> (z: (u64, Plain))
    requires body_scan_code(fs), read_head_code(fs,bytes), assign_key_code(fs),
        read_pair(p,pos,w), p.h[w as int][0] == 62, p.h[w as int].len() <= u64::MAX,
        p.h.len()+2 <= u64::MAX, slot_table(p.h,p.l[10]),
    ensures ({
        let j = z.0;
        let q = z.1;
        let key = p.h[w as int].subrange(1,p.h[w as int].len() as int);
        let l = p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
            .update(16,p.h.len() as u64).update(19,8).update(21,1)
            .update(23,(p.h.len()+1) as u64).update(20,j);
        let h = p.h.push(read_diag(pos)).push(key);
        let used = p.used+read_diag(pos).len()+key.len();
        &&& slot_result(p.h,p.l[10],key,j as int)
        &&& if j == p.h[p.l[10] as int].len() {
            branch_error(fs,bytes,p,(239+17*j) as nat,p.h.len() as u64,q)
                && q == (Plain { pc:458, l, h, used, paid:p.paid+400+30*j, ..p })
        } else {
            p.run(fs,bytes,(242+17*j) as nat) == Turn::Go(q)
                && q == (Plain { pc:411, l, h, used, paid:p.paid+409+30*j, ..p })
        }
    }),
{
    hide(Plain::run);
    hide(branch_error);
    hide(body_scan_code);
    let word = p.h[w as int];
    let key = word.subrange(1,word.len() as int);
    let a = body_dispatch(fs,bytes,p,pos,w);
    let b = assign_key(fs,bytes,a);
    let list = p.l[10];
    assign_table(p.h,list,read_diag(pos),key);
    let (j,q) = assign_find(fs,bytes,b);
    let vars = p.h[list as int];
    assert(b.h[list as int] == vars);
    assert(slot_result(b.h,list,key,j as int));
    assert forall |i:int| 0 <= i < j implies p.h[#[trigger] vars[i] as int] != key by {
        assert(b.h[vars[i] as int] == p.h[vars[i] as int]);
    }
    if j == vars.len() {
        p.chain(fs,bytes,198,a,19);
        branch_chain(fs,bytes,p,b,217,(22+17*j) as nat,p.h.len() as u64,q);
    } else {
        assert(b.h[vars[j as int] as int] == p.h[vars[j as int] as int]);
        a.chain(fs,bytes,19,b,(25+17*j) as nat);
        p.chain(fs,bytes,198,a,(44+17*j) as nat);
    }
    (j,q)
}
}

verus! {
/// The diagnostic and the sliced key exist even on a failed write.
/// Neither a lookup miss nor a pop from an empty stack emits any Rust.
#[verifier::spinoff_prover]
pub(super) proof fn assign_item(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, pos: u64, w: u64)
    -> (z: (u64, Plain))
    requires body_scan_code(fs), read_head_code(fs,bytes), assign_key_code(fs),
        assign_emit_code(fs,bytes), nt_helpers(fs),
        read_pair(p,pos,w), p.h[w as int][0] == 62, p.h[w as int].len() <= u64::MAX,
        p.h.len()+3 <= u64::MAX, slot_table(p.h,p.l[10]),
        p.l[1] == 41, 41 < p.h.len(), p.l[18] <= 128,
    ensures ({
        let j = z.0;
        let q = z.1;
        let d = p.h.len() as u64;
        let key = p.h[w as int].subrange(1,p.h[w as int].len() as int);
        let l = p.l.update(7,pos).update(15,w).update(6,(p.l[6]+2) as u64)
            .update(16,d).update(19,8).update(21,1).update(23,(d+1) as u64).update(20,j);
        let h = p.h.push(read_diag(pos)).push(key);
        let used = p.used+read_diag(pos).len()+key.len();
        &&& slot_result(p.h,p.l[10],key,j as int)
        &&& if j == p.h[p.l[10] as int].len() {
            &&& 239+17*j <= 1327 && branch_error(fs,bytes,p,(239+17*j) as nat,d,q)
            &&& q == (Plain { pc:458, l, h, used, paid:p.paid+400+30*j, ..p })
        } else if p.l[18] == 0 {
            &&& 251+17*j <= 1322 && branch_error(fs,bytes,p,(251+17*j) as nat,d,q)
            &&& q == (Plain { pc:415, l, h, used, paid:p.paid+421+30*j, ..p })
        } else {
            let t = (p.l[18]-1) as u64;
            &&& 300+17*j <= 1371 && p.run(fs,bytes,(300+17*j) as nat) == Turn::Go(q)
            &&& q == (Plain { l:l.update(18,t),
                h:h.push(seq![59u64]).update(41,p.h[41]+assign_text(j,t)),
                used:used+6+decimal(j).len()+decimal(t).len(), paid:p.paid+486+30*j, ..p })
        }
        &&& body_preserved(p,q)
        &&& q.l[6] == p.l[6]+2 && q.l[16] == d && q.h[d as int] == read_diag(pos)
        &&& q.h[q.l[23] as int] == key && q.l[20] == j
        &&& q.h.len() <= p.h.len()+3 && q.used <= p.used+53+p.h[w as int].len()
        &&& q.paid <= p.paid+2376
        &&& forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i]
    }),
{
    hide(Plain::run);
    hide(branch_error);
    hide(body_scan_code);
    hide(assign_key_code);
    hide(assign_emit_code);
    hide(nt_helpers);
    hide(assign_text);
    let (j,a) = assign_enter(fs,bytes,p,pos,w);
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    if j == p.h[p.l[10] as int].len() { return (j,a); }
    let b = assign_height(fs,bytes,a);
    let steps = (242+17*j) as nat;
    if p.l[18] == 0 {
        branch_chain(fs,bytes,p,a,steps,9,p.h.len() as u64,b);
        return (j,b);
    }
    let q = assign_emit(fs,bytes,b);
    a.chain(fs,bytes,11,b,47);
    p.chain(fs,bytes,steps,a,58);
    read_space(pos,b.l[18],j);
    assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] q.h[i] == p.h[i] by {}
    (j,q)
}
}

verus! {
pub(super) open spec fn show_args_text(d: u64) -> Seq<u64> {
    op_args_text(d)+op_arg_text(d,2)+op_arg_text(d,3)
}

pub(super) open spec fn show_digits(d: u64) -> nat {
    decimal(d).len()+decimal((d+1) as u64).len()
        +decimal((d+2) as u64).len()+decimal((d+3) as u64).len()
}

/// PC521 tests the actual arity on every iteration. Four arguments are
/// emitted low to high, then a fifth test exits without reading another slot.
#[verifier::spinoff_prover]
proof fn show_args(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_args_code(fs,bytes), p.id == 27, p.pc == 521,
        p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        p.l[18] <= 124, p.l[24] == 4, p.l[26] == 0, 41 < p.h.len(), p.h.len()+4 <= u64::MAX,
    ensures p.run(fs,bytes,158) == Turn::Go(q), ({
        let s = seq![108u64,101,116,32];
        q == (Plain { pc:553, l:p.l.update(26,4),
            h:p.h.push(s).push(s).push(s).push(s).update(41,p.h[41]+show_args_text(p.l[18])),
            used:p.used+48+show_digits(p.l[18]), paid:p.paid+256, ..p })
    }),
        q.h.len() == p.h.len()+4,
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
{
    hide(first_emit_code);
    hide(op_args_code);
    hide(op_arg_text);
    hide(Plain::run);
    let a = op_arg(fs,bytes,p);
    let b = op_arg(fs,bytes,a);
    let c = op_arg(fs,bytes,b);
    let e = op_arg(fs,bytes,c);
    let q = op_arg_exit(fs,bytes,e);
    let s = seq![108u64,101,116,32];
    assert(ext_equal(q.l,p.l.update(26,4)));
    assert(ext_equal(q.h,p.h.push(s).push(s).push(s).push(s).update(41,q.h[41])));
    assert(ext_equal(q.h[41],p.h[41]+show_args_text(p.l[18])));
    c.chain(fs,bytes,38,e,6);
    b.chain(fs,bytes,38,c,44);
    a.chain(fs,bytes,38,b,82);
    p.chain(fs,bytes,38,a,120);
    q
}

pub(super) open spec fn show_text(d: u64) -> Seq<u64> {
    show_args_text(d)+op_emit_text(d,0,cells(rule_expr(14)))
}

/// No result temporary is allocated. The expression comes from the same
/// rule table used for the arity and result flag.
#[verifier::spinoff_prover]
proof fn show_write(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), op_args_code(fs,bytes), op_emit_code(fs,bytes), nt_helpers(fs),
        p.id == 27, p.pc == 521, p.depth == 4, p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41,
        p.l[18] <= 124, p.l[24] == 4, p.l[25] == 0, p.l[26] == 0, p.l[29] == 42,
        p.h.len()+5 <= u64::MAX, 42 < p.l[3], p.l[4] == p.l[3]+1, entries(p.h,p.l[3] as int,15),
    ensures p.run(fs,bytes,198) == Turn::Go(q),
        q == (Plain { pc:142, h:q.h, l:p.l.update(26,4), paid:p.paid+309,
            used:p.used+51+show_digits(p.l[18])+rule_expr(14).len(), ..p }),
        q.h[41] == p.h[41]+show_text(p.l[18]), q.h.len() == p.h.len()+5,
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i],
{
    hide(Plain::run);
    hide(first_emit_code);
    hide(op_arg_text);
    hide(op_emit_text);
    hide(op_emit_code);
    hide(op_args_code);
    hide(nt_helpers);
    let n = p.l[3] as int;
    let t = name_handle(n,14)+1;
    assert(entry_at(p.h,n,14));
    let a = show_args(fs,bytes,p);
    assert(a.h[n+1] == p.h[n+1] && a.h[t] == p.h[t]);
    assert(a.h[n+1][44] == t && a.h[t] == cells(rule_expr(14)));
    let q = op_emit(fs,bytes,a);
    assert(ext_equal(q.h[41],p.h[41]+show_text(p.l[18])));
    assert(ext_equal(q.l,p.l.update(26,4)));
    assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] q.h[i] == p.h[i] by {
        assert(q.h[i] == a.h[i] && a.h[i] == p.h[i]);
    }
    p.chain(fs,bytes,158,a,40);
    q
}
}

verus! {
/// The original word show_row consumes four temporaries and returns
/// none. The same ordered expression table supplies both facts and text.
#[verifier::spinoff_prover]
pub(super) proof fn show_item(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int) -> (q: Plain)
    requires binary_sites(fs,bytes,w), primitive_input(p,s,i,14), p.h.len()+6 <= u64::MAX,
    ensures ({
        let pos = native_spans(s,0)[i].0 as u64;
        let token = (p.l[5]+1+i) as u64;
        let m = p.h[p.l[10] as int].len();
        let l = unbound_slots(p,pos,token).update(19,14).update(29,42).update(24,4).update(25,0);
        &&& pos == native_spans(s,0)[i].0 && token == p.l[5]+1+i
        &&& q.h[p.h.len() as int] == read_diag(pos) && q.h[token as int] == cells(rule_name(14))
        &&& q.l[6] == p.l[6]+2 && body_tables(q,s) && entries(q.h,q.l[3] as int,15)
        &&& if p.l[18] < 4 {
            &&& branch_error(fs,bytes,p,534+17*m,p.h.len() as u64,q)
            &&& q == (Plain { pc:513, l, h:p.h.push(read_diag(pos)),
                paid:p.paid+917+30*m, used:p.used+read_diag(pos).len(), ..p })
        } else {
            let d = (p.l[18]-4) as u64;
            &&& p.run(fs,bytes,736+17*m) == Turn::Go(q)
            &&& q == (Plain { l:l.update(26,4).update(18,d), h:q.h, paid:p.paid+1232+30*m,
                used:p.used+read_diag(pos).len()+51+show_digits(d)+rule_expr(14).len(), ..p })
            &&& q.h[41] == p.h[41]+show_text(d) && q.h.len() == p.h.len()+6
            &&& q.l[18]+4 == p.l[18]
        }
        &&& 736+17*m <= 1824 && q.paid <= p.paid+3152 && q.used <= p.used+141
    }),
        forall |j:int| 0 <= j < p.h.len() && j != 41 ==> #[trigger] q.h[j] == p.h[j],
{
    hide(Plain::run);
    hide(branch_error);
    hide(binary_code);
    hide(first_emit_code);
    hide(op_emit_code);
    hide(op_args_code);
    hide(nt_helpers);
    hide(number_code);
    hide(helper_code);
    hide(body_scan_code);
    hide(show_text);
    let a = primitive_select(fs,bytes,w,p,s,i,14);
    let b = primitive_stack(fs,bytes,a);
    let token = (p.l[5]+1+i) as u64;
    let pos = native_spans(s,0)[i].0 as u64;
    let m = p.h[p.l[10] as int].len();
    assert(p.l[5] > 41 && token < p.h.len());
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    retain_entries(p.h,b.h,p.l[3] as int,15);
    if p.l[18] < 4 {
        branch_chain(fs,bytes,p,a,528+17*m,6,p.h.len() as u64,b);
        assert forall |j:int| 0 <= j < p.h.len() && j != 41 implies #[trigger] b.h[j] == p.h[j] by {}
        assert(body_preserved(p,b));
        body_retain(p,b,s);
        return b;
    }
    let q = show_write(fs,bytes,b);
    assert(q.h[p.h.len() as int] == b.h[p.h.len() as int] && q.h[token as int] == b.h[token as int]);
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 implies #[trigger] q.h[j] == p.h[j] by {
        assert(q.h[j] == b.h[j]);
    }
    assert(ext_equal(q.l,a.l.update(26,4).update(18,q.l[18])));
    assert(body_preserved(p,q));
    body_retain(p,q,s);
    retain_entries(p.h,q.h,p.l[3] as int,15);
    a.chain(fs,bytes,10,b,198);
    p.chain(fs,bytes,528+17*m,a,208);
    assert(rule_expr(14).len() == 35);
    assert(show_digits(b.l[18]) <= 12) by { reveal_with_fuel(decimal,3); }
    q
}
}

verus! {
/// No built-in operation has this spelling. The comparison at 492
/// therefore transfers control directly to the function-name lookup.
#[verifier::spinoff_prover]
proof fn function_builtin(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires binary_code(fs), find_code(fs), p.id == 27, p.pc == 485,
        p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        absent(p.h,p.l[3],p.l[15]), p.h[p.l[3] as int].len() == 15,
    ensures p.run(fs,bytes,273) == Turn::Go(q),
        q == (Plain { pc:576, paid:p.paid+477, l:p.l.update(19,15), ..p }),
{
    let list = p.l[3];
    let word = p.l[15];
    let e = Words::Empty;
    let x = Words::Put(word,Box::new(Words::Put(list,Box::new(e))));
    let a = Plain { pc:487, x, paid:p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    find_call(fs,bytes,a,list,word);
    let b = gave(a,15,e,a.paid+464);
    let c = Plain { pc:491, l:p.l.update(19,15), paid:b.paid+3,
        x:Words::Put(list,Box::new(Words::Put(15,Box::new(e)))), ..p };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    let q = Plain { pc:576, x:e, paid:c.paid+8, ..c };
    assert(c.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    b.chain(fs,bytes,3,c,3);
    a.chain(fs,bytes,265,b,6);
    p.chain(fs,bytes,2,a,271);
    q
}

pub(super) open spec fn function_word(p: Plain, pos: u64, token: u64) -> bool {
    let c = p.h[token as int][0];
    &&& read_pair(p,pos,token) && c != 62 && !(48 <= c <= 57)
    &&& absent(p.h,p.l[10],token) && p.h[p.l[10] as int].len() <= 64
    &&& absent(p.h,p.l[3],token) && p.h[p.l[3] as int].len() == 15
}

#[verifier::spinoff_prover]
proof fn function_enter(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, pos: u64, token: u64) -> (q: Plain)
    requires decimal_entry(fs,bytes,w), binary_code(fs), function_word(p,pos,token),
    ensures ({
        let m = p.h[p.l[10] as int].len();
        &&& p.run(fs,bytes,526+17*m) == Turn::Go(q)
        &&& q == (Plain { pc:576, l:unbound_slots(p,pos,token).update(19,15),
            h:p.h.push(read_diag(pos)), used:p.used+read_diag(pos).len(),
            paid:p.paid+899+30*m, ..p })
    }),
{
    hide(Plain::run);
    hide(binary_code);
    hide(helper_code);
    hide(number_code);
    hide(body_scan_code);
    let a = body_dispatch(fs,bytes,p,pos,token);
    read_absent(p.h,p.l[10],token,read_diag(pos));
    read_absent(p.h,p.l[3],token,read_diag(pos));
    let b = unbound_key(fs,bytes,w,a);
    let c = digit_branch(fs,bytes,w,b);
    let q = function_builtin(fs,bytes,c);
    let m = p.h[p.l[10] as int].len();
    b.chain(fs,bytes,25,c,273);
    a.chain(fs,bytes,30+17*m,b,298);
    p.chain(fs,bytes,198,a,328+17*m);
    q
}

pub(super) open spec fn function_lookup_code(fs: Seq<Function>) -> bool {
    let c = fs[27].code@;
    &&& 27 < fs.len() && 602 < c.len()
    &&& c[576].kind == Kind::Local(Local::Get(12)) && c[577].kind == Kind::Local(Local::Get(15))
    &&& c[578].kind == Kind::Call(6) && c[579].kind == Kind::Local(Local::Set(20))
    &&& c[580].kind == Kind::Local(Local::Get(20)) && c[581].kind == Kind::Local(Local::Get(12))
    &&& c[582].kind == Kind::Op(13) && c[583].kind == Kind::Op(10)
    &&& c[584].kind == Kind::If(588) && branch_stop(c,585)
    &&& c[588].kind == Kind::Local(Local::Get(13)) && c[589].kind == Kind::Local(Local::Get(20))
    &&& c[590].kind == Kind::Op(14) && c[591].kind == Kind::Local(Local::Set(24))
    &&& c[592].kind == Kind::Local(Local::Get(18)) && c[593].kind == Kind::Local(Local::Get(24))
    &&& c[594].kind == Kind::Op(11) && c[595].kind == Kind::If(599) && branch_stop(c,596)
    &&& c[599].kind == Kind::Local(Local::Get(18)) && c[600].kind == Kind::Local(Local::Get(24))
    &&& c[601].kind == Kind::Op(1) && c[602].kind == Kind::Local(Local::Set(18))
}

/// The search computes j, including the sentinel for a missing name.
#[verifier::spinoff_prover]
proof fn function_find(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (z: (u64,Plain))
    requires first_key_code(fs), function_lookup_code(fs), p.id == 27, p.pc == 576,
        p.depth == 4, p.x == Words::Empty, p.l.len() == 30,
        indexed_slots(p.h,p.l[12]), held(p.h,p.l[15]),
    ensures ({
        let j = z.0;
        let q = z.1;
        let l = p.l.update(20,j);
        &&& slot_result(p.h,p.l[12],p.h[p.l[15] as int],j as int)
        &&& if j == p.h[p.l[12] as int].len() {
            branch_error(fs,bytes,p,(20+17*j) as nat,p.l[16],q)
                && q == (Plain { pc:586, l, paid:p.paid+30+30*j, ..p })
        } else {
            p.run(fs,bytes,(23+17*j) as nat) == Turn::Go(q)
                && q == (Plain { pc:588, l, paid:p.paid+39+30*j, ..p })
        }
    }),
{
    let list = p.l[12];
    let token = p.l[15];
    let j = slot_answer(p.h,list,token);
    let e = Words::Empty;
    let x = Words::Put(token,Box::new(Words::Put(list,Box::new(e))));
    let a = Plain { pc:578, x, paid:p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let miss = j == p.h[list as int].len();
    if miss { find_call(fs,bytes,a,list,token); }
    else { read_key_hit(fs,bytes,a,list,token,j); }
    let n = ((if miss { 10int } else { 15 })+17*j) as nat;
    let b = gave(a,j,e,a.paid+(if miss { 14nat } else { 26 })+30*j);
    assert(a.run(fs,bytes,n) == Turn::Go(b));
    let c = Plain { pc:582, l:p.l.update(20,j), paid:b.paid+3,
        x:Words::Put(list,Box::new(Words::Put(j,Box::new(e)))), ..p };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    let t = Plain { pc:if miss { 585 } else { 588 }, x:e, paid:c.paid+8, ..c };
    assert(c.run(fs,bytes,3) == Turn::Go(t)) by { reveal_with_fuel(Plain::run,4); }
    b.chain(fs,bytes,3,c,3);
    a.chain(fs,bytes,n,b,6);
    p.chain(fs,bytes,2,a,n+6);
    if miss {
        let q = branch_failure(fs,bytes,t);
        branch_chain(fs,bytes,p,t,n+8,2,p.l[16],q);
        (j,q)
    } else { (j,t) }
}

/// Read the arity only after finding a name. Underflow leaves the
/// temporary height and emitted text unchanged.
#[verifier::spinoff_prover]
proof fn function_take(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires function_lookup_code(fs), p.id == 27, p.pc == 588, p.x == Words::Empty,
        p.l.len() == 30, held(p.h,p.l[13]), p.l[20] < p.h[p.l[13] as int].len(),
    ensures ({
        let n = p.h[p.l[13] as int][p.l[20] as int];
        let l = p.l.update(24,n);
        if p.l[18] < n {
            branch_error(fs,bytes,p,10,p.l[16],q)
                && q == (Plain { pc:597, l, paid:p.paid+17, ..p })
        } else {
            p.run(fs,bytes,12) == Turn::Go(q)
                && q == (Plain { pc:603, l:l.update(18,(p.l[18]-n) as u64), paid:p.paid+21, ..p })
        }
    }),
{
    let n = p.h[p.l[13] as int][p.l[20] as int];
    let a = Plain { pc:592, l:p.l.update(24,n), paid:p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let b = Plain { pc:if p.l[18] < n { 596 } else { 599 }, paid:a.paid+7, ..a };
    assert(a.run(fs,bytes,4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,5); }
    p.chain(fs,bytes,4,a,4);
    if p.l[18] < n {
        let q = branch_failure(fs,bytes,b);
        branch_chain(fs,bytes,p,b,8,2,p.l[16],q);
        return q;
    }
    let q = Plain { pc:603, l:b.l.update(18,(p.l[18]-n) as u64), paid:b.paid+7, ..b };
    assert(b.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    p.chain(fs,bytes,8,b,4);
    q
}
}

verus! {
/// Both tables are the ones built before the current diagnostic was allocated.
/// Their validity is a premise, whereas the selected index and arity are not.
pub(super) open spec fn function_tables(p: Plain) -> bool {
    &&& indexed_slots(p.h,p.l[12]) && held(p.h,p.l[13])
    &&& p.h[p.l[12] as int].len() == p.h[p.l[13] as int].len()
}

#[verifier::spinoff_prover]
proof fn function_pick(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, pos: u64, token: u64) -> (z: (u64,Plain))
    requires decimal_entry(fs,bytes,w), binary_code(fs), function_lookup_code(fs),
        function_word(p,pos,token), function_tables(p),
    ensures ({
        let j = z.0;
        let q = z.1;
        let m = p.h[p.l[10] as int].len() + (j as nat);
        let d = p.h.len() as u64;
        let h = p.h.push(read_diag(pos));
        let used = p.used + read_diag(pos).len();
        let l = unbound_slots(p,pos,token).update(19,15).update(20,j);
        &&& slot_result(p.h,p.l[12],p.h[token as int],j as int)
        &&& if j == p.h[p.l[12] as int].len() {
            branch_error(fs,bytes,p,546+17*m,d,q)
                && q == (Plain { pc:586, l, h, used, paid:p.paid+929+30*m, ..p })
        } else {
            let n = p.h[p.l[13] as int][j as int];
            if p.l[18] < n {
                branch_error(fs,bytes,p,559+17*m,d,q)
                    && q == (Plain { pc:597, l:l.update(24,n), h, used, paid:p.paid+955+30*m, ..p })
            } else {
                p.run(fs,bytes,561+17*m) == Turn::Go(q)
                    && q == (Plain { pc:603, l:l.update(24,n).update(18,(p.l[18]-n) as u64),
                        h, used, paid:p.paid+959+30*m, ..p })
            }
        }
    }),
{
    hide(Plain::run);
    hide(branch_error);
    hide(binary_code);
    hide(function_lookup_code);
    let a = function_enter(fs,bytes,w,p,pos,token);
    let names = p.h[p.l[12] as int];
    assert forall |i:int| 0 <= i < names.len() implies
        held(a.h,#[trigger] names[i]) && a.h[names[i] as int] == p.h[names[i] as int] by {
        assert(held(p.h,names[i]));
    }
    assert(indexed_slots(a.h,a.l[12]));
    let (j,b) = function_find(fs,bytes,a);
    assert(slot_result(p.h,p.l[12],p.h[token as int],j as int)) by {
        if j < names.len() { assert(a.h[names[j as int] as int] == p.h[names[j as int] as int]); }
        assert forall |i:int| 0 <= i < j implies
            p.h[#[trigger] names[i] as int] != p.h[token as int] by {
            assert(a.h[names[i] as int] != a.h[token as int]);
        }
    }
    let steps = 526+17*p.h[p.l[10] as int].len();
    let d = p.h.len() as u64;
    if j == names.len() {
        branch_chain(fs,bytes,p,a,steps,(20+17*j) as nat,d,b);
        return (j,b);
    }
    let f = (23+17*j) as nat;
    p.chain(fs,bytes,steps,a,f);
    let q = function_take(fs,bytes,b);
    if p.l[18] < p.h[p.l[13] as int][j as int] {
        branch_chain(fs,bytes,p,b,steps+f,10,d,q);
    } else {
        p.chain(fs,bytes,steps+f,b,12);
    }
    (j,q)
}
}

verus! {
/// The ordinary call skips the method prefix and leaves the counter at zero.
/// Only instructions reached with method = 0 are used below.
pub(super) open spec fn function_native_code(fs: Seq<Function>) -> bool {
    let c = fs[21].code@;
    let d = fs[27].code@;
    &&& 27 < fs.len() && d.len() > 613 && d[612].kind == Kind::Call(21) && d[613].kind == Kind::Op(22)
    &&& fs[21].args == 5 && fs[21].slots == 6 && c.len() == 38
    &&& c[0].kind == Kind::Local(Local::Get(4)) && c[1].kind == Kind::If(6)
    &&& c[6].kind == Kind::Local(Local::Get(0)) && c[7].kind == Kind::Local(Local::Get(1))
    &&& c[8].kind == Kind::Op(17) && c[9].kind == Kind::Local(Local::Get(0))
    &&& c[10].kind == Kind::Local(Local::Push(40)) && c[11].kind == Kind::Op(16)
    &&& c[12].kind == Kind::Loop && c[13].kind == Kind::Local(Local::Get(5))
    &&& c[14].kind == Kind::Local(Local::Get(2)) && c[15].kind == Kind::Op(10)
    &&& c[16].kind == Kind::If(19) && c[17].kind == Kind::Break(33)
    &&& c[19].kind == Kind::Local(Local::Get(0)) && c[20].kind == Kind::Local(Local::Get(3))
    &&& c[21].kind == Kind::Local(Local::Get(5)) && c[22].kind == Kind::Op(0)
    &&& c[23].kind == Kind::Call(20) && c[24].kind == Kind::Op(22)
    &&& c[25].kind == Kind::Local(Local::Get(0)) && c[26].kind == Kind::Local(Local::Push(44))
    &&& c[27].kind == Kind::Op(16) && c[28].kind == Kind::Local(Local::Get(5))
    &&& c[29].kind == Kind::Local(Local::Push(1)) && c[30].kind == Kind::Op(0)
    &&& c[31].kind == Kind::Local(Local::Set(5)) && c[32].kind == Kind::End(Some(12))
    &&& c[33].kind == Kind::Local(Local::Get(0)) && c[34].kind == Kind::Local(Local::Push(41))
    &&& c[35].kind == Kind::Op(16) && c[36].kind == Kind::Local(Local::Push(0))
    &&& c[37].kind == Kind::Finish
}

/// Starting at slot d, append each argument to the preceding arguments.
pub(super) open spec fn function_native_args(d: u64, n: u64) -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] } else {
        (function_native_args(d,(n-1) as u64).push(115)+cells(decimal((d+n-1) as u64))).push(44)
    }
}

pub(super) open spec fn function_native_text(name: Seq<u64>, d: u64, n: u64) -> Seq<u64> {
    (name.push(40)+function_native_args(d,n)).push(41)
}

/// PC612 supplies the five arguments. The sixth local is the loop counter.
proof fn function_native_enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires function_native_code(fs), p.id == 27, p.pc == 612, p.depth == 4, p.l.len() == 30,
        p.x == header_args(41,p.l[15],p.l[24],p.l[18],0),
    ensures p.run(fs,bytes,1) == Turn::Go(q),
        q == (Plain { id: 21, pc: 0, x: Words::Empty, depth: 5,
            l: seq![41u64,p.l[15],p.l[24],p.l[18],0,0],
            rest: Frames::Above { id: 27, pc: 612, x: Words::Empty, l: p.l, rest: Box::new(p.rest) },
            paid: p.paid+5, ..p }),
{
    let e = Words::Empty;
    let q = Plain { id: 21, pc: 0, x: e, depth: 5, l: seq![41u64,p.l[15],p.l[24],p.l[18],0,0],
        rest: Frames::Above { id: 27, pc: 612, x: e, l: p.l, rest: Box::new(p.rest) },
        paid: p.paid+5, ..p };
    assert(p.run(fs,bytes,1) == Turn::Go(q)) by {
        reveal_with_fuel(top,6);
        reveal_with_fuel(Plain::run,2);
        assert(ext_equal(q.l,p.turn(fs,bytes)->Go_0.l));
    }
    q
}

/// The spelling comes from the actual token, even when its handle differs from the declaration.
proof fn function_native_open(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires function_native_code(fs), p.id == 21, p.pc == 0, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, p.l[4] == 0, 41 < p.l[1] < p.h.len(),
    ensures p.run(fs,bytes,8) == Turn::Go(q), ({
        let name = p.h[p.l[1] as int];
        q == (Plain { pc: 12, h: p.h.update(41,(p.h[41]+name).push(40)),
            used: p.used+name.len()+1, paid: p.paid+12, ..p })
    }),
{
    let name = p.h[p.l[1] as int];
    let a = Plain { pc: 6, paid: p.paid+2, ..p };
    let b = Plain { pc: 9, h: p.h.update(41,p.h[41]+name), used: p.used+name.len(), paid: a.paid+5, ..a };
    let q = Plain { pc: 12, h: b.h.update(41,b.h[41].push(40)), used: b.used+1, paid: b.paid+5, ..b };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    assert(b.run(fs,bytes,3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,4); }
    assert(ext_equal(q.h,p.h.update(41,q.h[41])));
    a.chain(fs,bytes,3,b,3);
    p.chain(fs,bytes,2,a,6);
    q
}

/// The argument starts at depth plus the current index. f20 writes s and the digits.
/// Drop its zero, write the comma, then advance the index.
#[verifier::spinoff_prover]
proof fn function_native_one(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), function_native_code(fs),
        p.id == 21, p.pc == 12, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, 41 < p.h.len(),
        p.l[5] < p.l[2], p.l[3]+p.l[2] <= 128,
    ensures p.run(fs,bytes,27) == Turn::Go(q), ({
        let digits = decimal((p.l[3]+p.l[5]) as u64);
        q == (Plain { l: p.l.update(5,(p.l[5]+1) as u64),
            h: p.h.update(41,(p.h[41].push(115)+cells(digits)).push(44)),
            used: p.used+digits.len()+2, paid: p.paid+42, ..p })
    }),
{
    hide(first_emit_code);
    let n = (p.l[3]+p.l[5]) as u64;
    let a = Plain { pc: 19, paid: p.paid+8, ..p };
    let x = Words::Put(n,Box::new(Words::Put(41,Box::new(Words::Empty))));
    let b = Plain { pc: 23, x, paid: a.paid+7, ..a };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    assert(a.run(fs,bytes,4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,5); }
    let c = emit_read_s(fs,bytes,b,n);
    let d = Plain { pc: 28, x: Words::Empty, h: c.h.update(41,c.h[41].push(44)),
        used: c.used+1, paid: c.paid+7, ..c };
    let q = Plain { pc: 12, l: p.l.update(5,(p.l[5]+1) as u64), paid: d.paid+7, ..d };
    assert(c.run(fs,bytes,4) == Turn::Go(d)) by { reveal_with_fuel(Plain::run,5); }
    assert(d.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    assert(ext_equal(q.h,p.h.update(41,q.h[41])));
    c.chain(fs,bytes,4,d,5);
    b.chain(fs,bytes,9,c,9);
    a.chain(fs,bytes,4,b,18);
    p.chain(fs,bytes,5,a,22);
    q
}

/// Every prefix is reached at the loop head. Each iteration spends 42 ticks;
/// its only new cells are the letter s, the decimal digits and the comma.
#[verifier::spinoff_prover]
proof fn function_native_prefix(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: u64) -> (q: Plain)
    requires first_emit_code(fs,bytes), function_native_code(fs),
        p.id == 21, p.pc == 12, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, 41 < p.h.len(),
        p.l[5] == 0, n <= p.l[2], p.l[3]+p.l[2] <= 128,
    ensures p.run(fs,bytes,27*(n as nat)) == Turn::Go(q), ({
        let t = function_native_args(p.l[3],n);
        &&& q == (Plain { l: p.l.update(5,n), h: p.h.update(41,p.h[41]+t),
            used: p.used+t.len(), paid: p.paid+42*n, ..p })
        &&& t.len() <= 5*n
    }),
    decreases n,
{
    hide(first_emit_code);
    hide(function_native_code);
    hide(Plain::run);
    let t = function_native_args(p.l[3],n);
    if n == 0 {
        reveal(Plain::run);
        assert(ext_equal(p.l,p.l.update(5,n)));
        assert(ext_equal(p.h[41],p.h[41]+t));
        assert(ext_equal(p.h,p.h.update(41,p.h[41])));
        p
    } else {
        let i = (n-1) as u64;
        let a = function_native_prefix(fs,bytes,p,i);
        let q = function_native_one(fs,bytes,a);
        let k = (p.l[3]+i) as u64;
        assert(decimal(k).len() <= 3) by { reveal_with_fuel(decimal,3); }
        assert(ext_equal(q.l,p.l.update(5,n)));
        assert(ext_equal(q.h[41],p.h[41]+t));
        assert(ext_equal(q.h,p.h.update(41,q.h[41])));
        p.chain(fs,bytes,27*(i as nat),a,27);
        q
    }
}

/// The terminating test takes Break. f21 appends the right parenthesis, returns
/// zero to the saved f27 frame and the caller consumes that zero at PC613.
proof fn function_native_close(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, parent: Plain) -> (q: Plain)
    requires function_native_code(fs), p.id == 21, p.pc == 12, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, 41 < p.h.len(), p.l[5] == p.l[2],
        parent.id == 27, parent.depth == 4,
        p.rest == (Frames::Above { id: 27, pc: 612, x: Words::Empty, l: parent.l, rest: Box::new(parent.rest) }),
    ensures p.run(fs,bytes,12) == Turn::Go(q),
        q == (Plain { pc: 614, x: Words::Empty, h: p.h.update(41,p.h[41].push(41)),
            paid: p.paid+16, used: p.used+1, ..parent }),
{
    let a = Plain { pc: 33, paid: p.paid+8, ..p };
    let b = Plain { pc: 36, h: a.h.update(41,a.h[41].push(41)), used: a.used+1, paid: a.paid+5, ..a };
    let c = Plain { pc: 613, h: b.h, x: Words::Put(0,Box::new(Words::Empty)),
        used: b.used, paid: b.paid+1, ..parent };
    let q = Plain { pc: 614, x: Words::Empty, paid: c.paid+2, ..c };
    assert(p.run(fs,bytes,6) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,7); }
    assert(a.run(fs,bytes,3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,4); }
    assert(b.run(fs,bytes,2) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,3); }
    assert(c.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    b.chain(fs,bytes,2,c,1);
    a.chain(fs,bytes,3,b,3);
    p.chain(fs,bytes,6,a,6);
    q
}

#[verifier::spinoff_prover]
pub(super) proof fn function_native(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires first_emit_code(fs,bytes), function_native_code(fs), p.id == 27, p.pc == 612, p.depth == 4,
        p.l.len() == 30, p.l[1] == 41, p.l[2] == 0, 41 < p.l[15] < p.h.len(),
        p.l[18]+p.l[24] <= 128, p.x == header_args(41,p.l[15],p.l[24],p.l[18],0),
    ensures p.run(fs,bytes,21+27*(p.l[24] as nat)) == Turn::Go(q), ({
        let name = p.h[p.l[15] as int];
        let t = function_native_text(name,p.l[18],p.l[24]);
        &&& q == (Plain { pc: 614, x: Words::Empty, h: p.h.update(41,p.h[41]+t),
            used: p.used+t.len(), paid: p.paid+33+42*p.l[24], ..p })
        &&& t.len() <= name.len()+2+5*p.l[24]
    }),
{
    hide(first_emit_code);
    hide(function_native_code);
    hide(Plain::run);
    let a = function_native_enter(fs,bytes,p);
    let b = function_native_open(fs,bytes,a);
    let c = function_native_prefix(fs,bytes,b,p.l[24]);
    let q = function_native_close(fs,bytes,c,p);
    let t = function_native_text(p.h[p.l[15] as int],p.l[18],p.l[24]);
    assert(ext_equal(q.h[41],p.h[41]+t));
    assert(ext_equal(q.h,p.h.update(41,q.h[41])));
    let moves = 27*(p.l[24] as nat);
    b.chain(fs,bytes,moves,c,12);
    a.chain(fs,bytes,8,b,moves+12);
    p.chain(fs,bytes,1,a,moves+20);
    q
}
}

verus! {
pub(super) open spec fn function_emit_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[27].code@;
    &&& first_emit_code(fs,bytes) && nt_helpers(fs) && function_native_code(fs)
    &&& let_site(c,603) && c[607].kind == Kind::Local(Local::Get(1))
    &&& c[608].kind == Kind::Local(Local::Get(15)) && c[609].kind == Kind::Local(Local::Get(24))
    &&& c[610].kind == Kind::Local(Local::Get(18)) && c[611].kind == Kind::Local(Local::Get(2))
    &&& c[612].kind == Kind::Call(21) && c[613].kind == Kind::Op(22) && line_site(c,bytes,614)
    &&& c[618].kind == Kind::Local(Local::Get(18)) && c[619].kind == Kind::Local(Local::Push(1))
    &&& c[620].kind == Kind::Op(0) && c[621].kind == Kind::Local(Local::Set(18))
    &&& c[622].kind == Kind::End(None) && c[623].kind == Kind::End(None)
    &&& c[624].kind == Kind::End(None) && branch_stop(c,629)
}

pub(super) open spec fn function_text(name: Seq<u64>, d: u64, n: u64) -> Seq<u64> {
    (seq![108u64,101,116,32,115]+cells(decimal(d))).push(61)
        +function_native_text(name,d,n)+seq![59u64,10]
}

/// The two fresh buffers contain "let " and ";". The expression is
/// appended to the existing destination, with no fresh argument buffers.
pub(super) open spec fn function_heap(h: Seq<Seq<u64>>, text: Seq<u64>) -> Seq<Seq<u64>> {
    h.push(seq![108u64,101,116,32]).push(seq![59u64]).update(41,h[41]+text)
}

#[verifier::spinoff_prover]
proof fn function_arguments(fs: Seq<Function>, bytes: Seq<u8>, a: Plain) -> (b: Plain)
    requires function_emit_code(fs,bytes), a.id == 27, a.pc == 607, a.x == Words::Empty,
        a.l.len() == 30, a.l[1] == 41, a.l[2] == 0,
    ensures a.run(fs,bytes,5) == Turn::Go(b),
        b == (Plain { pc:612, x:header_args(41,a.l[15],a.l[24],a.l[18],0), paid:a.paid+5, ..a }),
{
    let b = Plain { pc:612, x:header_args(41,a.l[15],a.l[24],a.l[18],0), paid:a.paid+5, ..a };
    assert(a.run(fs,bytes,5) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,6); }
    b
}

#[verifier::spinoff_prover]
proof fn function_increment(fs: Seq<Function>, bytes: Seq<u8>, t: Plain) -> (q: Plain)
    requires function_emit_code(fs,bytes), t.id == 27, t.pc == 618,
        t.l.len() == 30, t.l[18] <= 128, t.x == Words::Empty,
    ensures t.run(fs,bytes,6) == Turn::Go(q),
        q == (Plain { pc:624, l:t.l.update(18,(t.l[18]+1) as u64), paid:t.paid+7, ..t }),
{
    let r = Plain { pc:622, l:t.l.update(18,(t.l[18]+1) as u64), paid:t.paid+7, ..t };
    assert(t.run(fs,bytes,4) == Turn::Go(r)) by { reveal_with_fuel(Plain::run,5); }
    let q = Plain { pc:624, ..r };
    assert(r.run(fs,bytes,2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,3); }
    t.chain(fs,bytes,4,r,2);
    q
}

#[verifier::spinoff_prover]
proof fn function_write(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires function_emit_code(fs,bytes), p.id == 27, p.depth == 4, p.pc == 603,
        p.l.len() == 30, p.l[1] == 41, p.l[2] == 0, p.x == Words::Empty,
        41 < p.l[15] < p.h.len(), p.h.len()+2 <= u64::MAX, p.l[18]+p.l[24] <= 128,
    ensures ({
        let d = p.l[18];
        let n = p.l[24];
        let name = p.h[p.l[15] as int];
        let text = function_text(name,d,n);
        &&& p.run(fs,bytes,73+27*(n as nat)) == Turn::Go(q)
        &&& q == (Plain { pc:624, l:p.l.update(18,(d+1) as u64),
            h:function_heap(p.h,text), used:p.used+5+text.len(), paid:p.paid+101+42*n, ..p })
        &&& text.len() <= name.len()+13+5*n
    }),
{
    hide(Plain::run);
    hide(function_native_code);
    hide(function_native_args);
    hide(nt_helpers);
    assert(27 < fs.len());
    let d = p.l[18];
    let n = p.l[24];
    let name = p.h[p.l[15] as int];
    let a = emit_read_let(fs,bytes,p);
    let b = function_arguments(fs,bytes,a);
    let c = function_native(fs,bytes,b);
    let t = emit_read_line(fs,bytes,c);
    let q = function_increment(fs,bytes,t);
    c.chain(fs,bytes,17,t,6);
    b.chain(fs,bytes,21+27*(n as nat),c,23);
    a.chain(fs,bytes,5,b,44+27*(n as nat));
    p.chain(fs,bytes,24,a,49+27*(n as nat));
    let text = function_text(name,d,n);
    assert(b.h[p.l[15] as int] == name);
    assert(ext_equal(a.h[41],p.h[41]+(seq![108u64,101,116,32,115]+cells(decimal(d))).push(61)));
    assert(ext_equal(q.h[41],p.h[41]+text));
    assert(ext_equal(q.h,function_heap(p.h,text)));
    assert(decimal(d).len() <= 3) by { reveal_with_fuel(decimal,3); }
    q
}

/// PC624 is reached after the write even if the result is temporary 128.
#[verifier::spinoff_prover]
proof fn function_limit(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires function_emit_code(fs,bytes), p.id == 27, p.pc == 624,
        p.x == Words::Empty, p.l.len() == 30,
    ensures if p.l[18] > 128 {
        branch_error(fs,bytes,p,7,p.l[16],q) && q == (Plain { pc:630, paid:p.paid+10, ..p })
    } else {
        p.run(fs,bytes,8) == Turn::Go(q) && q == (Plain { pc:142, paid:p.paid+7, ..p })
    },
{
    if p.l[18] <= 128 { return emit_read_loop(fs,bytes,p); }
    let a = Plain { pc:629, paid:p.paid+7, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let q = branch_failure(fs,bytes,a);
    branch_chain(fs,bytes,p,a,5,2,p.l[16],q);
    q
}
}

verus! {
/// The lookup bound is linear in the actual number of preceding names.
/// The callee emits at most five bytes per operand, each addressed below
/// 128. Only a zero-argument function can overflow a valid incoming stack.
#[verifier::spinoff_prover]
pub(super) proof fn function_item(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, pos: u64, token: u64) -> (z: (u64,Plain))
    requires decimal_entry(fs,bytes,w), binary_code(fs), function_lookup_code(fs),
        function_emit_code(fs,bytes), function_word(p,pos,token), function_tables(p),
        p.l[1] == 41, p.l[2] == 0, token > 41, p.h.len()+3 <= u64::MAX, p.l[18] <= 128,
    ensures ({
        let j = z.0;
        let q = z.1;
        let m = p.h[p.l[10] as int].len()+(j as nat);
        let d = p.h.len() as u64;
        let h = p.h.push(read_diag(pos));
        let used = p.used+read_diag(pos).len();
        let l = unbound_slots(p,pos,token).update(19,15).update(20,j);
        let name = p.h[token as int];
        &&& slot_result(p.h,p.l[12],name,j as int)
        &&& q.l[6] == p.l[6]+2 && q.h[d as int] == read_diag(pos)
        &&& q.h[token as int] == name && body_preserved(p,q)
        &&& q.h.len() <= p.h.len()+3 && q.used <= p.used+701+name.len()
        &&& q.paid <= p.paid+8366+30*j
        &&& if j == p.h[p.l[12] as int].len() {
            branch_error(fs,bytes,p,546+17*m,d,q)
                && q == (Plain { pc:586, l, h, used, paid:p.paid+929+30*m, ..p })
        } else {
            let n = p.h[p.l[13] as int][j as int];
            if p.l[18] < n {
                branch_error(fs,bytes,p,559+17*m,d,q)
                    && q == (Plain { pc:597, l:l.update(24,n), h, used, paid:p.paid+955+30*m, ..p })
            } else {
                let t = (p.l[18]-n) as u64;
                let text = function_text(name,t,n);
                let slots = l.update(24,n).update(18,(t+1) as u64);
                let heap = function_heap(h,text);
                let cells = used+5+text.len();
                let steps = 642+17*m+27*(n as nat);
                let ticks = p.paid+1067+30*m+42*n;
                &&& steps <= 5186+17*j && text.len() <= name.len()+13+5*n
                &&& q.h[41] == p.h[41]+text && q.l[18]+n == p.l[18]+1
                &&& if p.l[18] == 128 && n == 0 {
                    branch_error(fs,bytes,p,(steps-1) as nat,d,q)
                        && q == (Plain { pc:630, l:slots, h:heap, used:cells, paid:ticks+3, ..p })
                } else {
                    p.run(fs,bytes,steps) == Turn::Go(q) && q.l[18] <= 128
                        && q == (Plain { l:slots, h:heap, used:cells, paid:ticks, ..p })
                }
            }
        }
    }),
        forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] z.1.h[i] == p.h[i],
{
    hide(Plain::run);
    hide(branch_error);
    hide(decimal_entry);
    hide(binary_code);
    hide(function_lookup_code);
    hide(function_emit_code);
    hide(function_text);
    let (j,a) = function_pick(fs,bytes,w,p,pos,token);
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    let names = p.h[p.l[12] as int];
    let n = p.h[p.l[13] as int][j as int];
    if j == names.len() || p.l[18] < n {
        assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] a.h[i] == p.h[i] by {}
        assert(body_preserved(p,a));
        return (j,a);
    }
    let b = function_write(fs,bytes,a);
    let q = function_limit(fs,bytes,b);
    let m = p.h[p.l[10] as int].len()+(j as nat);
    let t = (p.l[18]-n) as u64;
    let text = function_text(p.h[token as int],t,n);
    assert(b.l[18] == t+1);
    assert(b.h == function_heap(a.h,text));
    assert(q.h[p.h.len() as int] == read_diag(pos));
    assert forall |i:int| 0 <= i < p.h.len() && i != 41 implies #[trigger] q.h[i] == p.h[i] by {}
    assert(body_preserved(p,q));
    assert(ext_equal(q.l,a.l.update(18,(t+1) as u64)));
    assert(ext_equal(q.l,unbound_slots(p,pos,token).update(19,15).update(20,j)
        .update(24,n).update(18,(t+1) as u64)));
    let to_limit = 634+17*m+27*(n as nat);
    p.chain(fs,bytes,561+17*m,a,73+27*(n as nat));
    if b.l[18] > 128 {
        branch_chain(fs,bytes,p,b,to_limit,7,p.h.len() as u64,q);
    } else {
        p.chain(fs,bytes,to_limit,b,8);
    }
    (j,q)
}
}

verus! {
/// PC17 is reached for every nonempty declaration, not just at cursor zero.
/// The table stores source positions and word handles in adjacent slots.
pub(super) open spec fn declaration_pair(p: Plain, pos: u64, name: u64) -> bool {
    let t = p.l[5];
    let i = p.l[6] as int;
    let a = p.h[t as int];
    &&& p.id == 27 && p.depth == 4 && p.x == Words::Empty && p.pc == 17 && p.l.len() == 30
    &&& held(p.h,t) && i+3 < a.len() <= u64::MAX && a[i] == pos
    &&& held(p.h,a[i+1]) && p.h[a[i+1] as int] == cells(seq![102u8,110])
    &&& a[i+3] == name && held(p.h,name)
}

#[verifier::spinoff_prover]
pub(super) proof fn declaration_origin(p: Plain, s: Seq<u8>, i: int)
    requires p.id == 27, p.depth == 4, p.x == Words::Empty, p.pc == 17, p.l.len() == 30,
        body_words(p.h,p.l[5] as int,s), p.l[6] == 2*i,
        0 <= i, i+1 < native_spans(s,0).len(), p.h.len() <= u64::MAX,
        s.subrange(native_spans(s,0)[i].0,native_spans(s,0)[i].1) == seq![102u8,110],
    ensures ({
        let spans = native_spans(s,0);
        let name = p.l[5]+2+i;
        &&& declaration_pair(p,spans[i].0 as u64,name as u64)
        &&& 0 <= spans[i].0 <= u64::MAX && 41 < name < p.h.len()
        &&& p.h[name] == cells(s.subrange(spans[i+1].0,spans[i+1].1))
    }),
{
    let t = p.l[5] as int;
    let spans = native_spans(s,0);
    assert(lex_pair(p.h,t,s,2*i,t+1+i,spans[i]));
    assert(lex_pair(p.h,t,s,2*(i+1),t+2+i,spans[i+1]));
}

#[verifier::spinoff_prover]
proof fn declaration_position(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    pos: u64, name: u64) -> (q: Plain)
    requires read_head_code(fs,bytes), declaration_pair(p,pos,name), 0 < p.h.len() < u64::MAX,
    ensures p.run(fs,bytes,12) == Turn::Go(q),
        q == (Plain { pc:22, l:p.l.update(16,p.h.len() as u64), h:p.h.push(read_diag(pos)),
            used:p.used+read_diag(pos).len(), paid:p.paid+16, ..p }),
{
    let a = Plain { pc:20, x:Words::Put(pos,Box::new(Words::Empty)), paid:p.paid+6, ..p };
    assert(p.run(fs,bytes,3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,4); }
    let b = header_error(fs,bytes,a,pos);
    let q = Plain { pc:22, l:p.l.update(16,p.h.len() as u64), h:p.h.push(read_diag(pos)),
        used:p.used+read_diag(pos).len(), paid:p.paid+16, ..p };
    assert(b.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    a.chain(fs,bytes,8,b,1);
    p.chain(fs,bytes,3,a,9);
    q
}

#[verifier::spinoff_prover]
proof fn declaration_keyword(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires read_head_code(fs,bytes), p.id == 27, p.depth == 4, p.pc == 22,
        p.l.len() == 30, p.x == Words::Empty, p.h.len() < u64::MAX, held(p.h,p.l[5]),
        p.l[6]+1 < p.h[p.l[5] as int].len() <= u64::MAX, held(p.h,p.h[p.l[5] as int][p.l[6]+1]),
        p.h[p.h[p.l[5] as int][p.l[6]+1] as int] == cells(seq![102u8,110]),
    ensures p.run(fs,bytes,13) == Turn::Go(q),
        q == (Plain { pc:34, h:p.h.push(cells(seq![102u8,110])), used:p.used+2, paid:p.paid+24, ..p }),
{
    let token = p.h[p.l[5] as int][p.l[6]+1];
    let e = Words::Empty;
    let a = Plain { pc:27, x:Words::Put(token,Box::new(e)), paid:p.paid+11, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let b = Plain { pc:29, h:p.h.push(cells(seq![102u8,110])), used:a.used+2,
        x:Words::Put(1u64,Box::new(e)), paid:a.paid+5, ..a };
    assert(a.run(fs,bytes,2) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,3); }
    header_not(fs,bytes,b);
    let c = gave(b,0,e,b.paid+7);
    let q = Plain { pc:34, x:e, paid:c.paid+1, ..b };
    assert(c.run(fs,bytes,1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,2); }
    b.chain(fs,bytes,5,c,1);
    a.chain(fs,bytes,2,b,6);
    p.chain(fs,bytes,5,a,8);
    q
}

#[verifier::spinoff_prover]
proof fn declaration_name(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires read_head_code(fs,bytes), p.id == 27, p.depth == 4, p.pc == 34,
        p.l.len() == 30, p.x == Words::Empty, held(p.h,p.l[5]),
        p.l[6]+3 < p.h[p.l[5] as int].len() <= u64::MAX,
    ensures p.run(fs,bytes,24) == Turn::Go(q),
        q == (Plain { pc:44, l:p.l.update(8,p.h[p.l[5] as int][p.l[6]+3])
            .update(6,(p.l[6]+4) as u64), paid:p.paid+40, ..p }),
{
    let t = p.l[5];
    let k = (p.l[6]+3) as u64;
    let x = Words::Put(k,Box::new(Words::Put(t,Box::new(Words::Empty))));
    let a = Plain { pc:38, x, paid:p.paid+7, ..p };
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let b = header_token(fs,bytes,a,t,k);
    let q = Plain { pc:44, l:p.l.update(8,p.h[t as int][k as int]).update(6,(p.l[6]+4) as u64),
        paid:p.paid+40, ..p };
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    a.chain(fs,bytes,15,b,5);
    p.chain(fs,bytes,4,a,20);
    q
}

#[verifier::spinoff_prover]
proof fn declaration_read(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    pos: u64, name: u64) -> (q: Plain)
    requires declaration_pair(p,pos,name), read_head_code(fs,bytes), p.h.len()+2 <= u64::MAX,
    ensures p.run(fs,bytes,49) == Turn::Go(q),
        q == (Plain { pc:44, l:p.l.update(16,p.h.len() as u64).update(8,name)
            .update(6,(p.l[6]+4) as u64), paid:p.paid+80, used:p.used+read_diag(pos).len()+2,
            h:p.h.push(read_diag(pos)).push(cells(seq![102u8,110])), ..p }),
{
    hide(Plain::run);
    hide(read_head_code);
    let a = declaration_position(fs,bytes,p,pos,name);
    let b = declaration_keyword(fs,bytes,a);
    let q = declaration_name(fs,bytes,b);
    a.chain(fs,bytes,13,b,24);
    p.chain(fs,bytes,12,a,37);
    q
}
}

verus! {
/// A declaration checks all earlier names, including names with a
/// different handle but the same text. Only a miss allocates the table.
#[verifier::spinoff_prover]
proof fn declaration_find(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (z: (u64,Plain))
    requires vars_code(fs), first_key_code(fs), helper_code(fs,bytes,w), w.neg == 0,
        branch_stop(fs[27].code@,61), p.id == 27, p.pc == 53, p.depth == 4,
        p.x == Words::Empty, p.l.len() == 30, indexed_slots(p.h,p.l[12]),
        held(p.h,p.l[8]), p.h.len() < u64::MAX,
    ensures ({
        let j = z.0;
        let q = z.1;
        &&& slot_result(p.h,p.l[12],p.h[p.l[8] as int],j as int)
        &&& if j < p.h[p.l[12] as int].len() {
            branch_error(fs,bytes,p,(28+17*j) as nat,p.l[16],q)
                && q == (Plain { pc:62, paid:p.paid+47+30*j, ..p })
        } else {
            p.run(fs,bytes,(25+17*j) as nat) == Turn::Go(q)
                && q == (Plain { pc:68, paid:p.paid+37+30*j, h:p.h.push(seq![]),
                    l:p.l.update(10,p.h.len() as u64).update(11,1), ..p })
        }
    }),
{
    hide(branch_error);
    let name = p.l[8];
    let table = p.l[12];
    let j = slot_answer(p.h,table,name);
    let e = Words::Empty;
    let x = Words::Put(name,Box::new(Words::Put(table,Box::new(e))));
    let a = Plain { pc:55, x, paid:p.paid+2, ..p };
    assert(p.run(fs,bytes,2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,3); }
    let miss = j == p.h[table as int].len();
    if miss { find_call(fs,bytes,a,table,name); }
    else { read_key_hit(fs,bytes,a,table,name,j); }
    let moves = ((if miss { 10int } else { 15 })+17*j) as nat;
    let b = gave(a,j,e,a.paid+(if miss { 14nat } else { 26 })+30*j);
    assert(a.run(fs,bytes,moves) == Turn::Go(b));
    let c = Plain { pc:59, x:Words::Put(bit(miss),Box::new(e)), paid:b.paid+8, ..p };
    assert(b.run(fs,bytes,3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run,4); }
    neg_call(fs,bytes,w,c,e,bit(miss));
    let d = gave(c,bit(!miss),e,c.paid+7);
    b.chain(fs,bytes,3,c,5);
    a.chain(fs,bytes,moves,b,8);
    p.chain(fs,bytes,2,a,moves+8);
    if miss {
        let q = vars_allocate(fs,bytes,d);
        p.chain(fs,bytes,moves+10,d,5);
        (j,q)
    } else {
        let t = Plain { pc:61, paid:d.paid+1, ..p };
        assert(d.run(fs,bytes,1) == Turn::Go(t)) by { reveal_with_fuel(Plain::run,2); }
        p.chain(fs,bytes,moves+10,d,1);
        let q = branch_failure(fs,bytes,t);
        branch_chain(fs,bytes,p,t,moves+11,2,p.l[16],q);
        (j,q)
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn declaration_item(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, pos: u64, name: u64) -> (z: (u64,Plain))
    requires declaration_pair(p,pos,name), read_head_code(fs,bytes), identifier_code(fs,bytes,w),
        first_key_code(fs), vars_code(fs), branch_stop(fs[27].code@,61),
        p.h.len()+3 <= u64::MAX, p.l[1] == 41, 41 < p.h.len(),
        valid_identifier(p.h,name,p.l[3],p.l[14]), indexed_slots(p.h,p.l[12]),
    ensures ({
        let j = z.0;
        let q = z.1;
        let d = p.h.len() as u64;
        let g = p.h.push(read_diag(pos)).push(cells(seq![102u8,110]));
        let l = p.l.update(16,d).update(8,name).update(6,(p.l[6]+4) as u64);
        let used = p.used+read_diag(pos).len()+2;
        let steps = identifier_steps(p.h,name,p.l[3],p.l[14])+17*(j as nat);
        let ticks = p.paid+identifier_ticks(p.h,name,p.l[3],p.l[14])+30*j;
        &&& slot_result(p.h,p.l[12],p.h[name as int],j as int)
        &&& q.l[6] == p.l[6]+4 && q.l[8] == name && q.h[41] == p.h[41]
        &&& q.h[d as int] == read_diag(pos) && q.used <= p.used+45
        &&& if j < p.h[p.l[12] as int].len() {
            branch_error(fs,bytes,p,86+steps,d,q)
                && q == (Plain { pc:62, l, h:g, used, paid:ticks+138, ..p })
        } else {
            p.run(fs,bytes,83+steps) == Turn::Go(q)
                && q == (Plain { pc:68, l:l.update(10,g.len() as u64).update(11,1),
                    h:g.push(seq![]), used, paid:ticks+128, ..p })
        }
    }),
        forall |k:int| 0 <= k < p.h.len() ==> #[trigger] z.1.h[k] == p.h[k],
{
    hide(Plain::run);
    hide(branch_error);
    hide(read_head_code);
    hide(first_key_code);
    hide(vars_code);
    hide(helper_code);
    hide(chars_code);
    hide(identifier_head);
    let a = declaration_read(fs,bytes,p,pos,name);
    let ins = p.l[3];
    let syn = p.l[14];
    let diag = read_diag(pos);
    let keyword = cells(seq![102u8,110]);
    read_absent(p.h,ins,name,diag);
    read_absent(p.h,syn,name,diag);
    read_absent(p.h.push(diag),ins,name,keyword);
    read_absent(p.h.push(diag),syn,name,keyword);
    assert(valid_identifier(a.h,name,ins,syn));
    let b = accept_name(fs,bytes,w,a);
    let list = p.l[12];
    let names = p.h[list as int];
    assert forall |i:int| 0 <= i < names.len() implies
        held(b.h,#[trigger] names[i]) && b.h[names[i] as int] == p.h[names[i] as int] by {
        assert(held(p.h,names[i]));
    }
    assert(indexed_slots(b.h,b.l[12]));
    let (j,q) = declaration_find(fs,bytes,w,b);
    assert(slot_result(p.h,list,p.h[name as int],j as int)) by {
        if j < names.len() { assert(b.h[names[j as int] as int] == p.h[names[j as int] as int]); }
        assert forall |k:int| 0 <= k < j implies
            p.h[#[trigger] names[k] as int] != p.h[name as int] by {
            assert(b.h[names[k] as int] != b.h[name as int]);
        }
    }
    let n = identifier_steps(p.h,name,ins,syn);
    p.chain(fs,bytes,49,a,9+n);
    if j < names.len() {
        branch_chain(fs,bytes,p,b,58+n,(28+17*j) as nat,p.h.len() as u64,q);
    } else {
        p.chain(fs,bytes,58+n,b,(25+17*j) as nat);
    }
    crate::business_bounds::decimal_word(pos);
    assert(read_diag(pos).len() <= 43);
    assert forall |k:int| 0 <= k < p.h.len() implies #[trigger] q.h[k] == p.h[k] by {}
    (j,q)
}
}

verus! {
/// The sequence contains the original argument handles followed by the
/// local handles, excluding the two separators. The source still contains
/// both separators, even when either sequence is empty.
pub(super) open spec fn parameter_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    arg_read_code(fs,bytes) && arg_store_code(fs) && arg_end_code(fs) && identifier_code(fs,bytes,w)
}

pub(super) open spec fn parameter_table(h: Seq<Seq<u64>>, table: u64, dst: u64) -> bool {
    &&& table < dst && held(h,table)
    &&& forall |j:int| 0 <= j < h[table as int].len() ==>
        (#[trigger] h[table as int][j]) < dst
}

pub(super) open spec fn parameter_token(p: Plain, k: int) -> u64 {
    p.h[p.l[5] as int][p.l[6]+2*k+1]
}

pub(super) open spec fn parameter_key(p: Plain, names: Seq<u64>, a: int, j: int) -> bool {
    let v = names[j];
    &&& v == parameter_token(p,if j < a { j } else { j+1 })
    &&& v < p.l[10] && valid_identifier(p.h,v,p.l[3],p.l[14])
    &&& forall |i:int| 0 <= i < j ==> p.h[#[trigger] names[i] as int] != p.h[v as int]
}

pub(super) open spec fn parameter_input(p: Plain, names: Seq<u64>, a: int) -> bool {
    let t = p.l[5];
    let dst = p.l[10];
    let n = names.len() as int;
    let pipe = parameter_token(p,a);
    let colon = parameter_token(p,n+1);
    &&& p.id == 27 && p.depth == 4 && p.pc == 68 && p.x == Words::Empty
    &&& p.l.len() == 30 && p.l[11] == 1 && 0 <= a <= n <= 64
    &&& held(p.h,dst) && p.h[dst as int].len() == 0 && 0 < t < dst && 41 < dst
    &&& p.h.len()+2*n+4 <= u64::MAX
    &&& p.l[6]+2*n+4 <= p.h[t as int].len() <= u64::MAX
    &&& parameter_table(p.h,p.l[3],dst) && parameter_table(p.h,p.l[14],dst)
    &&& p.h[p.l[3] as int].len() == 15 && p.h[p.l[14] as int].len() == 8
    &&& 0 < pipe < dst && p.h[pipe as int] == seq![124u64]
    &&& 0 < colon < dst && p.h[colon as int] == seq![58u64]
    &&& forall |j:int| 0 <= j < n ==> #[trigger] parameter_key(p,names,a,j)
}

/// Sum only lengths and preceding-name counts, without executing a parser.
pub(super) open spec fn parameter_bytes(h: Seq<Seq<u64>>, names: Seq<u64>, j: int) -> nat
    decreases j,
{
    if j <= 0 { 0 } else { parameter_bytes(h,names,j-1)+h[names[j-1] as int].len() }
}

pub(super) open spec fn parameter_pairs(j: int) -> nat
    decreases j,
{
    if j <= 0 { 0 } else { parameter_pairs(j-1)+(j-1) as nat }
}

pub(super) open spec fn parameter_moves(p: Plain, names: Seq<u64>, j: int) -> nat {
    560*(j as nat)+70*parameter_bytes(p.h,names,j)+17*parameter_pairs(j)
}

pub(super) open spec fn parameter_ticks(p: Plain, names: Seq<u64>, j: int) -> nat {
    961*(j as nat)+119*parameter_bytes(p.h,names,j)+30*parameter_pairs(j)
}

/// k is the number of words consumed, excluding the final colon. Once
/// the pipe has been consumed, exactly k-1 names are in the table.
pub(super) open spec fn parameter_state(p: Plain, q: Plain, names: Seq<u64>, a: int, k: int) -> bool {
    let split = k > a;
    let j = if split { k-1 } else { k };
    let t = p.l[10] as int;
    let v = if k == 0 { p.l[15] } else { parameter_token(p,k-1) };
    let l = p.l.update(6,(p.l[6]+2*k) as u64).update(15,v);
    &&& 0 <= k <= names.len()+1
    &&& q == (Plain { h:q.h, l:if split { l.update(9,a as u64).update(11,0) } else { l },
        used:p.used+2*k+j, paid:p.paid+parameter_ticks(p,names,j)+(if split { 79int } else { 0 }), ..p })
    &&& q.h.len() == p.h.len()+2*k
    &&& q.h[t] == names.subrange(0,j)
    &&& forall |i:int| 0 <= i < p.h.len() && i != t ==> #[trigger] q.h[i] == p.h[i]
    &&& forall |i:int| 0 <= i < k ==> #[trigger] q.h[p.h.len()+2*i] == seq![58u64]
        && q.h[p.h.len()+2*i+1] == seq![124u64]
}

proof fn parameter_clear(h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, list: u64, v: u64, dst: u64)
    requires parameter_table(h,list,dst), absent(h,list,v), v < dst, dst < g.len(),
        forall |i:int| 0 <= i < dst ==> #[trigger] g[i] == h[i],
    ensures absent(g,list,v),
{
    assert(g[list as int] == h[list as int] && g[v as int] == h[v as int]);
    assert forall |i:int| 0 <= i < g[list as int].len() implies
        held(g,#[trigger] g[list as int][i]) && g[g[list as int][i] as int] != g[v as int] by {
        let key = h[list as int][i];
        assert(key < dst && h[key as int] != h[v as int]);
    }
}

#[verifier::spinoff_prover]
proof fn parameter_valid(p: Plain, g: Seq<Seq<u64>>, names: Seq<u64>, a: int, j: int)
    requires parameter_input(p,names,a), 0 <= j < names.len(),
        p.l[10] < g.len(), g[p.l[10] as int] == names.subrange(0,j),
        forall |i:int| 0 <= i < p.l[10] ==> #[trigger] g[i] == p.h[i],
    ensures valid_identifier(g,names[j],p.l[3],p.l[14]), absent(g,p.l[10],names[j]),
        names[j] < p.l[10], 97 <= g[names[j] as int][0] <= 122,
{
    let dst = p.l[10];
    let v = names[j];
    assert(parameter_key(p,names,a,j));
    parameter_clear(p.h,g,p.l[3],v,dst);
    parameter_clear(p.h,g,p.l[14],v,dst);
    let vars = g[dst as int];
    assert forall |i:int| 0 <= i < vars.len() implies
        held(g,#[trigger] vars[i]) && g[vars[i] as int] != g[v as int] by {
        assert(parameter_key(p,names,a,i));
        assert(vars[i] == names[i] && names[i] < dst);
        assert(p.h[names[i] as int] != p.h[v as int]);
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn parameter_read(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain,
    names: Seq<u64>, a: int, k: int) -> (b: Plain)
    requires parameter_input(p,names,a), parameter_state(p,q,names,a,k), arg_read_code(fs,bytes),
    ensures ({
        let v = parameter_token(p,k);
        let l = q.l.update(15,v).update(6,(q.l[6]+2) as u64);
        let g = q.h.push(seq![58u64]);
        let n = names.len();
        &&& q.run(fs,bytes,if k == n+1 { 37 } else { 42 }) == Turn::Go(b)
        &&& if k == n+1 {
            b == (Plain {pc:130, l, h:g, paid:q.paid+60, used:q.used+1, ..q})
        } else {
            b == (Plain {pc:if k == a {94} else {100}, l, h:g.push(seq![124u64]),
                paid:q.paid+72, used:q.used+2, ..q})
        }
    }),
{
    hide(Plain::run);
    hide(arg_read_code);
    let v = parameter_token(p,k);
    let dst = p.l[10];
    let m = names.len();
    if k != a && k != m+1 {
        let j = if k < a { k } else { k-1 };
        assert(parameter_key(p,names,a,j));
        assert(names[j] == v && held(p.h,v));
        assert(p.h[v as int] != seq![58u64] && p.h[v as int] != seq![124u64]) by {
            assert(97 <= p.h[v as int][0] <= 122);
        }
    }
    assert(0 < v < dst);
    assert(q.h[v as int] == p.h[v as int]);
    assert(q.h[p.l[5] as int] == p.h[p.l[5] as int]);
    assert(q.h[q.l[5] as int][q.l[6]+1] == v);
    arg_read(fs,bytes,q)
}

#[verifier::spinoff_prover]
proof fn parameter_append(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, q: Plain,
    b: Plain, names: Seq<u64>, a: int, k: int) -> (r: Plain)
    requires parameter_code(fs,bytes,w), parameter_input(p,names,a), parameter_state(p,q,names,a,k),
        k != a, k <= names.len(),
        b == (Plain { pc:100, l:q.l.update(15,parameter_token(p,k)).update(6,(q.l[6]+2) as u64),
            h:q.h.push(seq![58u64]).push(seq![124u64]), paid:q.paid+72, used:q.used+2, ..q }),
    ensures ({
        let j = if k < a { k } else { k-1 };
        &&& b.run(fs,bytes,((parameter_moves(p,names,j+1)-parameter_moves(p,names,j))-42) as nat)
            == Turn::Go(r)
        &&& parameter_state(p,r,names,a,k+1)
    }),
{
    hide(Plain::run);
    hide(arg_read_code);
    hide(arg_store_code);
    hide(identifier_code);
    let j = if k < a { k } else { k-1 };
    let dst = p.l[10];
    assert(parameter_key(p,names,a,j));
    assert(names[j] == b.l[15]);
    assert forall |i:int| 0 <= i < dst implies #[trigger] b.h[i] == p.h[i] by { assert(q.h[i] == p.h[i]); }
    parameter_valid(p,b.h,names,a,j);
    let r = arg_store(fs,bytes,w,b);
    let v = names[j];
    assert(b.h[v as int] == p.h[v as int]);
    assert(b.h[p.l[3] as int] == p.h[p.l[3] as int]);
    assert(b.h[p.l[14] as int] == p.h[p.l[14] as int]);
    assert(parameter_pairs(j+1) == parameter_pairs(j)+j);
    assert(parameter_bytes(p.h,names,j+1) == parameter_bytes(p.h,names,j)+p.h[v as int].len());
    assert(ext_equal(r.h[dst as int],names.subrange(0,j+1)));
    assert forall |i:int| 0 <= i < p.h.len() && i != dst implies #[trigger] r.h[i] == p.h[i] by {
        assert(q.h[i] == p.h[i]);
    }
    assert forall |i:int| 0 <= i < k+1 implies #[trigger] r.h[p.h.len()+2*i] == seq![58u64]
        && r.h[p.h.len()+2*i+1] == seq![124u64] by {
        if i < k { assert(q.h[p.h.len()+2*i] == seq![58u64]); }
    }
    let l = p.l.update(6,(p.l[6]+2*(k+1)) as u64).update(15,v);
    assert(ext_equal(r.l,if k < a {l} else {l.update(9,a as u64).update(11,0)}));
    r
}
}

verus! {
#[verifier::spinoff_prover]
proof fn parameter_pipe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain, b: Plain,
    names: Seq<u64>, a: int) -> (r: Plain)
    requires arg_end_code(fs), parameter_input(p,names,a), parameter_state(p,q,names,a,a),
        b == (Plain { pc:94, l:q.l.update(15,parameter_token(p,a)).update(6,(q.l[6]+2) as u64),
            h:q.h.push(seq![58u64]).push(seq![124u64]), paid:q.paid+72, used:q.used+2, ..q }),
    ensures b.run(fs,bytes,7) == Turn::Go(r), parameter_state(p,r,names,a,a+1),
{
    hide(Plain::run);
    hide(arg_end_code);
    let dst = p.l[10];
    let r = arg_split(fs,bytes,b);
    let l = p.l.update(6,(p.l[6]+2*(a+1)) as u64).update(15,parameter_token(p,a));
    assert(ext_equal(r.l,l.update(9,a as u64).update(11,0)));
    assert forall |i:int| 0 <= i < p.h.len() && i != dst implies #[trigger] r.h[i] == p.h[i] by {
        assert(q.h[i] == p.h[i]);
    }
    assert forall |i:int| 0 <= i < a+1 implies #[trigger] r.h[p.h.len()+2*i] == seq![58u64]
        && r.h[p.h.len()+2*i+1] == seq![124u64] by {
        if i < a { assert(q.h[p.h.len()+2*i] == seq![58u64]); }
    }
    r
}

pub(super) open spec fn parameter_prefix(p: Plain, names: Seq<u64>, a: int, k: int) -> nat {
    if k <= a { parameter_moves(p,names,k) } else { parameter_moves(p,names,k-1)+49 }
}

#[verifier::spinoff_prover]
proof fn parameter_loop(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    names: Seq<u64>, a: int, k: int) -> (q: Plain)
    requires parameter_code(fs,bytes,w), parameter_input(p,names,a), 0 <= k <= names.len()+1,
    ensures parameter_state(p,q,names,a,k),
        p.run(fs,bytes,parameter_prefix(p,names,a,k)) == Turn::Go(q),
    decreases k,
{
    hide(arg_read_code);
    hide(arg_store_code);
    hide(arg_end_code);
    hide(identifier_code);
    if k == 0 {
        assert(ext_equal(p.l,p.l.update(6,p.l[6]).update(15,p.l[15])));
        assert(ext_equal(p.h[p.l[10] as int],names.subrange(0,0)));
        assert(p.run(fs,bytes,0) == Turn::Go(p));
        return p;
    }
    let r = parameter_loop(fs,bytes,w,p,names,a,k-1);
    let b = parameter_read(fs,bytes,p,r,names,a,k-1);
    let q = if k-1 == a { parameter_pipe(fs,bytes,p,r,b,names,a) }
        else { parameter_append(fs,bytes,w,p,r,b,names,a,k-1) };
    let x = parameter_prefix(p,names,a,k-1);
    let y = parameter_prefix(p,names,a,k);
    if k-1 != a {
        let j = if k-1 < a { k-1 } else { k-2 };
        assert(0 <= j < names.len());
        assert(parameter_pairs(j+1) == parameter_pairs(j)+j);
        assert(parameter_bytes(p.h,names,j+1) == parameter_bytes(p.h,names,j)+p.h[names[j] as int].len());
    }
    assert(y >= x+42);
    assert(b.run(fs,bytes,(y-x-42) as nat) == Turn::Go(q));
    r.chain(fs,bytes,42,b,(y-x-42) as nat);
    p.chain(fs,bytes,x,r,(y-x) as nat);
    q
}
}

verus! {
/// The colon closes the declaration. The arity passed to f25 comes
/// from the pipe; total is read from the completed table.
#[verifier::spinoff_prover]
pub(super) proof fn parameter_item(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, names: Seq<u64>, a: int) -> (q: Plain)
    requires parameter_code(fs,bytes,w), parameter_input(p,names,a),
    ensures ({
        let n = names.len() as int;
        let dst = p.l[10] as int;
        let l = p.l.update(6,(p.l[6]+2*n+4) as u64).update(15,parameter_token(p,n+1))
            .update(9,a as u64).update(11,0);
        let x = header_args(p.l[1],p.l[8],a as u64,n as u64,p.l[2]);
        &&& p.run(fs,bytes,92+parameter_moves(p,names,n as int)) == Turn::Go(q)
        &&& q == (Plain {pc:136, l, x, h:q.h, used:p.used+3*n+3,
            paid:p.paid+147+parameter_ticks(p,names,n as int), ..p})
        &&& q.h.len() == p.h.len()+2*n+3 && q.h[dst] == names
        &&& q.l[6] == p.l[6]+2*n+4 && q.l[9] == a && q.h[41] == p.h[41]
        &&& q.h[q.h.len()-1] == seq![58u64]
        &&& forall |i:int| 0 <= i < p.h.len() && i != dst ==> #[trigger] q.h[i] == p.h[i]
        &&& forall |i:int| 0 <= i <= n ==> #[trigger] q.h[p.h.len()+2*i] == seq![58u64]
            && q.h[p.h.len()+2*i+1] == seq![124u64]
    }),
{
    hide(Plain::run);
    hide(arg_end_code);
    hide(arg_read_code);
    hide(arg_store_code);
    hide(identifier_code);
    let n = names.len() as int;
    let r = parameter_loop(fs,bytes,w,p,names,a,n+1);
    let b = parameter_read(fs,bytes,p,r,names,a,n+1);
    assert(ext_equal(names.subrange(0,n as int),names));
    let q = arg_call(fs,bytes,b);
    let dst = p.l[10] as int;
    let l = p.l.update(6,(p.l[6]+2*n+4) as u64).update(15,parameter_token(p,n+1));
    assert(ext_equal(q.l,l.update(9,a as u64).update(11,0)));
    assert forall |i:int| 0 <= i < p.h.len() && i != dst implies #[trigger] q.h[i] == p.h[i] by {
        assert(r.h[i] == p.h[i]);
    }
    assert forall |i:int| 0 <= i <= n implies #[trigger] q.h[p.h.len()+2*i] == seq![58u64]
        && q.h[p.h.len()+2*i+1] == seq![124u64] by {
        assert(r.h[p.h.len()+2*i] == seq![58u64]);
    }
    r.chain(fs,bytes,37,b,6);
    p.chain(fs,bytes,parameter_prefix(p,names,a,n+1),r,43);
    q
}
}

verus! {
pub(super) open spec fn signature_row() -> Seq<u8> {
    seq![b'm',b'_',b'r',b'o',b'w']
}

pub(super) open spec fn signature_label() -> Seq<u8> {
    seq![b'l',b'a',b'b',b'e',b'l',b':',b'&',b's',b't',b'r',b',']
}

/// Only the row branch can emit an extra argument in the ordinary template.
pub(super) open spec fn signature_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    let c = fs[25].code@;
    &&& hdr_start_code(fs,bytes) && hdr_tail_code(fs,bytes)
    &&& c[19].kind == Kind::Local(Local::Get(0))
    &&& column_text(c[20].kind,bytes,signature_label())
    &&& c[21].kind == Kind::Op(17) && c[22].kind == Kind::End(None)
}

pub(super) open spec fn signature_is_row(s: Seq<u64>) -> bool {
    s == cells(signature_row())
}

pub(super) open spec fn signature_extra(s: Seq<u64>) -> Seq<u64> {
    if signature_is_row(s) { cells(signature_label()) } else { Seq::empty() }
}

#[verifier::spinoff_prover]
proof fn signature_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires signature_code(fs,bytes), p.id == 25, p.pc == 15, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, 41 < p.l[1] < p.h.len(), p.h.len()+2 <= u64::MAX,
    ensures ({
        let s = p.h[p.l[1] as int];
        let h = p.h.push(cells(signature_row()));
        &&& p.run(fs,bytes,if signature_is_row(s) {8} else {4}) == Turn::Go(q)
        &&& q == (Plain { pc: 23, h: if signature_is_row(s) {
                h.push(cells(signature_label())).update(41,p.h[41]+cells(signature_label()))
            } else { h }, paid: p.paid+if signature_is_row(s) {12int} else {7int},
            used: p.used+if signature_is_row(s) {27int} else {5int}, ..p })
    }),
{
    let name = p.l[1] as int;
    if !signature_is_row(p.h[name]) {
        return hdr_start_skip(fs,bytes,p,signature_row());
    }
    let h = p.h.push(cells(signature_row()));
    let a = Plain { pc: 19, h, paid: p.paid+7, used: p.used+5, ..p };
    assert(h[name] == cells(signature_row()));
    assert(p.run(fs,bytes,4) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,5); }
    let label = cells(signature_label());
    let q = Plain { pc: 23, h: h.push(label).update(41,p.h[41]+label),
        paid: p.paid+12, used: p.used+27, ..p };
    assert(a.run(fs,bytes,4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,5); }
    p.chain(fs,bytes,4,a,4);
    q
}
}

verus! {
pub(super) open spec fn signature_name(s: Seq<u64>) -> bool {
    s != cells(seq![b't',b'e',b'x',b't']) && s != cells(seq![b'l',b'a',b'u',b'n',b'c',b'h'])
}

pub(super) open spec fn signature_text(s: Seq<u64>) -> Seq<u64> {
    (cells(seq![b'f',b'n',b' '])+s).push(40)+signature_extra(s)
}

pub(super) open spec fn signature_heap(h: Seq<Seq<u64>>, s: Seq<u64>) -> Seq<Seq<u64>> {
    let k = h.update(41,h[41]+signature_text(s))
        .push(cells(seq![b'f',b'n',b' '])).push(cells(signature_row()));
    let g = if signature_is_row(s) { k.push(cells(signature_label())) } else { k };
    g.push(cells(seq![b't',b'e',b'x',b't'])).push(cells(seq![b'l',b'a',b'u',b'n',b'c',b'h']))
}

/// Includes the call at the caller's PC136, excludes the first loop instruction.
pub(super) open spec fn signature_steps(s: Seq<u64>) -> nat {
    if signature_is_row(s) { 28 } else { 24 }
}

pub(super) open spec fn signature_fee(s: Seq<u64>) -> int {
    if signature_is_row(s) { 48 } else { 43 }
}

pub(super) open spec fn signature_used(s: Seq<u64>) -> int {
    22int+s.len()+2*signature_extra(s).len()
}

#[verifier::spinoff_prover]
proof fn signature_run(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, name: u64, a: u64, n: u64) -> (q: Plain)
    requires signature_code(fs,bytes), p.id == 27, p.pc == 136, p.depth == 4,
        p.x == header_args(41,name,a,n,0), 41 < name < p.h.len(), p.h.len()+5 <= u64::MAX,
        signature_name(p.h[name as int]),
    ensures ({
        let s = p.h[name as int];
        &&& p.run(fs,bytes,signature_steps(s)) == Turn::Go(q)
        &&& q == (Plain { id: 25, pc: 39, depth: 5, x: Words::Empty, l: seq![41u64,name,a,n,0,0],
            rest: Frames::Above { id: 27, pc: 136, x: Words::Empty, l: p.l, rest: Box::new(p.rest) },
            paid: p.paid+signature_fee(s), used: p.used+signature_used(s), h: signature_heap(p.h,s) })
    }),
{
    hide(Plain::run);
    let s = p.h[name as int];
    let r = hdr_enter(fs,bytes,p,name,a,n);
    let b = hdr_start_write(fs,bytes,r);
    assert(b.h[name as int] == s);
    let c = signature_test(fs,bytes,b);
    assert(c.h[name as int] == s);
    let d = hdr_start_skip(fs,bytes,c,seq![116u8,101,120,116]);
    assert(d.h[name as int] == s);
    let q = hdr_start_skip(fs,bytes,d,seq![108u8,97,117,110,99,104]);
    assert(ext_equal(q.h[41],p.h[41]+signature_text(s)));
    assert(ext_equal(q.h,signature_heap(p.h,s)));
    let test: nat = if signature_is_row(s) {8} else {4};
    c.chain(fs,bytes,4,d,4);
    b.chain(fs,bytes,test,c,8);
    r.chain(fs,bytes,11,b,test+8);
    p.chain(fs,bytes,1,r,test+19);
    q
}
}

verus! {
/// Retain the parameter table and the actual caller while emitting the
/// prefix. The following loop starts at index zero, even for empty tables.
#[verifier::spinoff_prover]
pub(super) proof fn signature_item(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, names: Seq<u64>, a: int) -> (r: (Plain, Plain))
    requires parameter_code(fs,bytes,w), parameter_input(p,names,a), signature_code(fs,bytes),
        p.l[1] == 41, p.l[2] == 0, 41 < p.l[8] < p.l[10], signature_name(p.h[p.l[8] as int]),
        p.h.len()+2*names.len()+8 <= u64::MAX,
    ensures ({
        let n = names.len() as int;
        let s = p.h[p.l[8] as int];
        let m = 92+parameter_moves(p,names,n);
        let b = r.0;
        let q = r.1;
        &&& p.run(fs,bytes,m) == Turn::Go(b)
        &&& b.id == 27 && b.depth == 4 && b.rest == p.rest && b.l.len() == 30
        &&& b.pc == 136 && b.x == header_args(41,p.l[8],a as u64,n as u64,0)
        &&& b.l == p.l.update(6,(p.l[6]+2*n+4) as u64).update(15,parameter_token(p,n+1))
            .update(9,a as u64).update(11,0)
        &&& b.l[6] == p.l[6]+2*n+4 && b.l[9] == a
        &&& p.run(fs,bytes,m+signature_steps(s)) == Turn::Go(q)
        &&& q.id == 25 && q.pc == 39 && q.depth == 5 && q.x == Words::Empty
        &&& q.l == seq![41u64,p.l[8],a as u64,n as u64,0,0]
        &&& q.rest == (Frames::Above { id: 27, pc: 136, x: Words::Empty, l: b.l, rest: Box::new(p.rest) })
        &&& q.h == signature_heap(b.h,s) && q.h[41] == p.h[41]+signature_text(s)
        &&& q.h[p.l[10] as int] == names
        &&& q.used == p.used+3*n+3+signature_used(s)
        &&& q.paid == p.paid+147+parameter_ticks(p,names,n)+signature_fee(s)
        &&& q.h.len() == p.h.len()+2*n+7+if signature_is_row(s) {1int} else {0int}
        &&& forall |i:int| 0 <= i < p.h.len() && i != p.l[10] && i != 41 ==> #[trigger] q.h[i] == p.h[i]
    }),
{
    hide(Plain::run);
    let n = names.len() as int;
    let b = parameter_item(fs,bytes,w,p,names,a);
    let s = p.h[p.l[8] as int];
    assert(b.h[p.l[8] as int] == s);
    let q = signature_run(fs,bytes,b,p.l[8],a as u64,n as u64);
    p.chain(fs,bytes,92+parameter_moves(p,names,n),b,signature_steps(s));
    assert forall |i:int| 0 <= i < p.h.len() && i != p.l[10] && i != 41 implies
        #[trigger] q.h[i] == p.h[i] by {
        assert(b.h[i] == p.h[i]);
    }
    (b,q)
}
}

verus! {
pub(super) open spec fn numbered_text(n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        numbered_text((n-1) as nat)+cells(hdr_param_left()+decimal((n-1) as u64)+hdr_param_right())
    }
}

pub(super) open spec fn numbered_fresh(n: nat) -> Seq<Seq<u64>>
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        numbered_fresh((n-1) as nat).push(cells(hdr_param_left())).push(cells(hdr_param_right()))
    }
}

#[verifier::spinoff_prover]
proof fn numbered_iteration(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_param_code(fs,bytes), p.id == 25, p.pc == 39, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, p.l[5] < p.l[2] <= 64,
        41 < p.h.len(), p.h.len()+3 <= u64::MAX,
    ensures ({
        let text = cells(hdr_param_left()+decimal(p.l[5])+hdr_param_right());
        &&& p.run(fs,bytes,19) == Turn::Go(q)
        &&& q == (Plain { l: p.l.update(5,(p.l[5]+1) as u64),
            h: p.h.push(cells(hdr_param_left())).push(cells(hdr_param_right()))
                .update(41,p.h[41]+text), used: p.used+10+text.len(), paid: p.paid+30, ..p })
        &&& text.len() <= 12
    }),
{
    let a = Plain { pc: 46, paid: p.paid+8, ..p };
    assert(p.run(fs,bytes,5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run,6); }
    let b = hdr_param_write(fs,bytes,a);
    let q = Plain { pc: 39, l: p.l.update(5,(p.l[5]+1) as u64), paid: b.paid+7, ..b };
    assert(b.run(fs,bytes,5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run,6); }
    assert(decimal(p.l[5]).len() <= 2) by { reveal_with_fuel(decimal,2); }
    a.chain(fs,bytes,9,b,5);
    p.chain(fs,bytes,5,a,14);
    q
}

#[verifier::spinoff_prover]
proof fn numbered_loop(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat) -> (q: Plain)
    requires hdr_param_code(fs,bytes), p.id == 25, p.pc == 39, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, p.l[5] == 0, n <= p.l[2] <= 64,
        41 < p.h.len(), p.h.len()+2*n+1 <= u64::MAX,
    ensures p.run(fs,bytes,19*n) == Turn::Go(q), numbered_fresh(n).len() == 2*n,
        numbered_text(n).len() <= 12*n,
        q == (Plain { l: p.l.update(5,n as u64),
            h: (p.h+numbered_fresh(n)).update(41,p.h[41]+numbered_text(n)),
            used: p.used+10*n+numbered_text(n).len(), paid: p.paid+30*n, ..p }),
    decreases n,
{
    hide(Plain::run);
    if n == 0 {
        assert(ext_equal(p.l,p.l.update(5,0)));
        assert(ext_equal(p.h[41],p.h[41]+numbered_text(n)));
        assert(ext_equal(p.h,(p.h+numbered_fresh(n)).update(41,p.h[41]+numbered_text(n))));
        assert(p.run(fs,bytes,0) == Turn::Go(p)) by { reveal(Plain::run); }
        return p;
    }
    let k = (n-1) as nat;
    let a = numbered_loop(fs,bytes,p,k);
    let q = numbered_iteration(fs,bytes,a);
    assert(ext_equal(q.l,p.l.update(5,n as u64)));
    assert(ext_equal(q.h[41],p.h[41]+numbered_text(n)));
    assert(ext_equal(q.h,(p.h+numbered_fresh(n)).update(41,q.h[41])));
    p.chain(fs,bytes,19*k,a,19);
    q
}
}

verus! {
pub(super) open spec fn numbered_line(n: nat) -> Seq<u64> {
    numbered_text(n)+seq![41u64,45,62,117,54,52,123,10]
}

pub(super) open spec fn numbered_buffers(n: nat) -> Seq<Seq<u64>> {
    numbered_fresh(n).push(seq![41u64,45,62,117,54,52,123])
}

#[verifier::spinoff_prover]
proof fn numbered_parameters(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires hdr_param_code(fs,bytes), hdr_tail_code(fs,bytes), nt_helpers(fs),
        p.id == 25, p.pc == 39, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, p.l[5] == 0, p.l[2] <= 64,
        41 < p.h.len(), p.h.len()+2*p.l[2]+1 <= u64::MAX,
    ensures ({
        let n = p.l[2] as nat;
        &&& p.run(fs,bytes,23+19*n) == Turn::Go(q)
        &&& numbered_buffers(n).len() == 2*n+1 && numbered_line(n).len() <= 12*n+8
        &&& q == (Plain { pc:64, l:p.l.update(5,p.l[2]),
            h:(p.h+numbered_buffers(n)).update(41,p.h[41]+numbered_line(n)),
            used:p.used+10*n+7+numbered_line(n).len(), paid:p.paid+30+30*n, ..p })
    }),
{
    let n = p.l[2] as nat;
    let a = numbered_loop(fs,bytes,p,n);
    let b = Plain { pc:60, paid:a.paid+8, ..a };
    assert(a.run(fs,bytes,6) == Turn::Go(b)) by { reveal_with_fuel(Plain::run,7); }
    let q = hdr_line(fs,bytes,b);
    assert(ext_equal(q.h[41],p.h[41]+numbered_line(n)));
    assert(ext_equal(q.h,(p.h+numbered_buffers(n)).update(41,q.h[41])));
    a.chain(fs,bytes,6,b,17);
    p.chain(fs,bytes,19*n,a,23);
    q
}
}

verus! {
/// The two loops share the index, but their generated bytes and prices differ.
pub(super) open spec fn numbered_output(a: u64, k: nat) -> Seq<u64> {
    numbered_line(a as nat)+local_values_text(a,k)
}

pub(super) open spec fn numbered_heap(h: Seq<Seq<u64>>, a: u64, k: nat) -> Seq<Seq<u64>> {
    (h+numbered_buffers(a as nat)+local_values_fresh(k)).push(seq![])
        .update(41,h[41]+numbered_output(a,k))
}

#[verifier::spinoff_prover]
pub(super) proof fn numbered_body(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, parent: Plain) -> (q: Plain)
    requires hdr_param_code(fs,bytes), hdr_tail_code(fs,bytes), nt_helpers(fs), local_values_code(fs,bytes),
        p.id == 25, p.pc == 39, p.depth == 5, p.x == Words::Empty,
        p.l.len() == 6, p.l[0] == 41, p.l[5] == 0, p.l[2] <= p.l[3] <= 64,
        41 < p.h.len(), p.h.len()+2*p.l[3]+2 <= u64::MAX,
        parent.id == 27, parent.pc == 136, parent.depth == 4, parent.l.len() == 30,
        p.rest == (Frames::Above { id:27, pc:136, l:parent.l, x:Words::Empty, rest:Box::new(parent.rest) }),
    ensures ({
        let a = p.l[2] as nat;
        let k = (p.l[3]-a) as nat;
        let h = numbered_heap(p.h,p.l[2],k);
        let text = numbered_output(p.l[2],k);
        &&& p.run(fs,bytes,36+19*a+40*k) == Turn::Go(q)
        &&& q == (Plain { pc:142, l:parent.l.update(18,0).update(27,(h.len()-1) as u64),
            x:Words::Empty, h, paid:p.paid+46+30*a+56*k, used:p.used+7+10*a+15*k+text.len(), ..parent })
        &&& h.len() == p.h.len()+2*p.l[3]+2 && h[h.len()-1] == seq![]
        &&& text.len() <= 8+12*a+18*k && h[41] == p.h[41]+text
        &&& forall |i:int| 0 <= i < p.h.len() && i != 41 ==> #[trigger] q.h[i] == p.h[i]
    }),
{
    hide(Plain::run);
    let a = p.l[2] as nat;
    let k = (p.l[3]-a) as nat;
    let b = numbered_parameters(fs,bytes,p);
    let c = local_values(fs,bytes,b);
    let d = hdr_return(fs,bytes,c,parent);
    let q = hdr_body(fs,bytes,d);
    assert(ext_equal(q.h[41],p.h[41]+numbered_output(p.l[2],k)));
    assert(ext_equal(q.h,numbered_heap(p.h,p.l[2],k)));
    c.chain(fs,bytes,8,d,5);
    b.chain(fs,bytes,40*k,c,13);
    p.chain(fs,bytes,23+19*a,b,40*k+13);
    q
}
}

verus! {
/// PC68 to PC142 with one original declaration, including both delimiters,
/// the label when appropriate, and the same saved caller on return.
#[verifier::spinoff_prover]
pub(super) proof fn numbered_declaration(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, names: Seq<u64>, a: int) -> (q: Plain)
    requires parameter_code(fs,bytes,w), parameter_input(p,names,a), signature_code(fs,bytes),
        hdr_param_code(fs,bytes), nt_helpers(fs), local_values_code(fs,bytes),
        p.l[1] == 41, p.l[2] == 0, 41 < p.l[8] < p.l[10], signature_name(p.h[p.l[8] as int]),
        p.h.len()+4*names.len()+10 <= u64::MAX,
    ensures ({
        let n = names.len() as int;
        let k = (n-a) as nat;
        let s = p.h[p.l[8] as int];
        let text = numbered_output(a as u64,k);
        &&& p.run(fs,bytes,92+parameter_moves(p,names,n)+signature_steps(s)+36+19*(a as nat)+40*k)
            == Turn::Go(q)
        &&& q.id == 27 && q.pc == 142 && q.depth == 4 && q.rest == p.rest && q.x == Words::Empty
        &&& q.l == p.l.update(6,(p.l[6]+2*n+4) as u64).update(15,parameter_token(p,n+1))
            .update(9,a as u64).update(11,0).update(18,0).update(27,(q.h.len()-1) as u64)
        &&& q.l.len() == 30 && q.l[6] == p.l[6]+2*n+4 && q.l[9] == a && q.l[18] == 0
        &&& q.l[27] == q.h.len()-1 && q.h[q.h.len()-1] == seq![]
        &&& q.h[p.l[10] as int] == names && q.h[41] == p.h[41]+signature_text(s)+text
        &&& q.h.len() == p.h.len()+4*n+9+if signature_is_row(s) {1int} else {0int}
        &&& q.paid == p.paid+147+parameter_ticks(p,names,n)+signature_fee(s)+46+30*a+56*k
        &&& q.used == p.used+3*n+3+signature_used(s)+7+10*a+15*k+text.len()
        &&& forall |i:int| 0 <= i < p.h.len() && i != p.l[10] && i != 41 ==> #[trigger] q.h[i] == p.h[i]
    }),
{
    hide(Plain::run);
    hide(parameter_code);
    hide(signature_code);
    let n = names.len() as int;
    let k = (n-a) as nat;
    let s = p.h[p.l[8] as int];
    let (b,c) = signature_item(fs,bytes,w,p,names,a);
    reveal(signature_code);
    let q = numbered_body(fs,bytes,c,b);
    p.chain(fs,bytes,92+parameter_moves(p,names,n)+signature_steps(s),c,36+19*(a as nat)+40*k);
    assert forall |i:int| 0 <= i < p.h.len() && i != p.l[10] && i != 41 implies
        #[trigger] q.h[i] == p.h[i] by {
        assert(c.h[i] == p.h[i]);
    }
    q
}
}

verus! {
/// The lookup records are outside buffer 41. For name lists, preserve
/// referents as well as the list; the arity and descriptor tables store values.
pub(super) open spec fn entry_separate(h: Seq<Seq<u64>>, t: u64) -> bool {
    &&& held(h,t) && t != 41
    &&& forall |k:int| 0 <= k < h[t as int].len() ==>
        held(h,#[trigger] h[t as int][k]) && h[t as int][k] != 41
}

#[verifier::spinoff_prover]
proof fn entry_preserve(h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, t: u64)
    requires entry_separate(h,t), h.len() <= g.len(),
        forall |x:int| 0 <= x < h.len() && x != 41 ==> #[trigger] g[x] == h[x],
    ensures entry_separate(g,t), g[t as int] == h[t as int],
        forall |k:int| 0 <= k < h[t as int].len() ==>
            g[#[trigger] h[t as int][k] as int] == h[h[t as int][k] as int],
{
    assert(g[t as int] == h[t as int]);
    assert forall |k:int| 0 <= k < g[t as int].len() implies
        held(g,#[trigger] g[t as int][k]) && g[t as int][k] != 41 by {
        assert(g[t as int][k] == h[t as int][k]);
    }
}
}

verus! {
/// A lexical position is a word index, before conversion to the pair cursor.
pub(super) open spec fn entry_word(s: Seq<u8>, i: int) -> Seq<u8> {
    let span = native_spans(s,0)[i];
    s.subrange(span.0,span.1)
}

pub(super) open spec fn entry_names(t: u64, i: int, n: nat, a: int) -> Seq<u64> {
    Seq::new(n,|j:int| (t+3+i+j+if j < a {0int} else {1int}) as u64)
}

pub(super) open spec fn entry_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& read_head_code(fs,bytes) && first_key_code(fs) && vars_code(fs)
    &&& branch_stop(fs[27].code@,61)
    &&& parameter_code(fs,bytes,w) && signature_code(fs,bytes)
    &&& hdr_param_code(fs,bytes) && nt_helpers(fs) && local_values_code(fs,bytes)
}

/// All name checks here refer to the original tables. No result of executing
/// the declaration, searching previous definitions or allocating locals is assumed.
pub(super) open spec fn entry_source(p: Plain, s: Seq<u8>, i: int, n: nat, a: int) -> bool {
    let t = p.l[5];
    let name = (t+2+i) as u64;
    let vars = entry_names(t,i,n,a);
    &&& p.id == 27 && p.depth == 4 && p.pc == 17 && p.x == Words::Empty
    &&& p.l.len() == 30 && p.l[1] == 41 && p.l[2] == 0 && p.l[6] == 2*i
    &&& p.h.len()+4*n+13 <= u64::MAX && 0 <= a <= n <= 64
    &&& body_words(p.h,t as int,s) && 0 <= i && i+4+n < native_spans(s,0).len()
    &&& entry_word(s,i) == seq![b'f',b'n']
    &&& entry_word(s,i+2+a) == seq![b'|'] && entry_word(s,i+3+n) == seq![b':']
    &&& entry_separate(p.h,p.l[3]) && entry_separate(p.h,p.l[12]) && entry_separate(p.h,p.l[14])
    &&& held(p.h,p.l[4]) && p.l[4] != 41 && held(p.h,p.l[13]) && p.l[13] != 41
    &&& indexed_slots(p.h,p.l[3]) && p.h[p.l[3] as int].len() == 15
    &&& indexed_slots(p.h,p.l[14]) && p.h[p.l[14] as int].len() == 8
    &&& absent(p.h,p.l[12],name) && valid_identifier(p.h,name,p.l[3],p.l[14])
    &&& signature_name(p.h[name as int])
    &&& forall |j:int| 0 <= j < n ==> valid_identifier(p.h,#[trigger] vars[j],p.l[3],p.l[14])
        && (forall |u:int| 0 <= u < j ==> p.h[#[trigger] vars[u] as int] != p.h[vars[j] as int])
}

pub(super) open spec fn entry_distance(p: Plain, name: u64) -> nat {
    83+identifier_steps(p.h,name,p.l[3],p.l[14])+17*p.h[p.l[12] as int].len()
}

pub(super) open spec fn entry_allocated(p: Plain, b: Plain, i: int, pos: u64) -> bool {
    let name = (p.l[5]+2+i) as u64;
    let d = p.h.len() as u64;
    let g = p.h.push(read_diag(pos)).push(cells(seq![102u8,110]));
    let l = p.l.update(16,d).update(8,name).update(6,(p.l[6]+4) as u64);
    let ticks = identifier_ticks(p.h,name,p.l[3],p.l[14])+30*p.h[p.l[12] as int].len();
    b == (Plain { pc:68, l:l.update(10,g.len() as u64).update(11,1), h:g.push(seq![]),
        used:p.used+read_diag(pos).len()+2, paid:p.paid+ticks+128, ..p })
}

#[verifier::spinoff_prover]
proof fn entry_allocate(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, n: nat, a: int) -> (b: Plain)
    requires entry_code(fs,bytes,w), entry_source(p,s,i,n,a),
    ensures entry_allocated(p,b,i,native_spans(s,0)[i].0 as u64),
        p.run(fs,bytes,entry_distance(p,(p.l[5]+2+i) as u64)) == Turn::Go(b),
{
    hide(Plain::run);
    let pos = native_spans(s,0)[i].0 as u64;
    let name = (p.l[5]+2+i) as u64;
    declaration_origin(p,s,i);
    assert(indexed_slots(p.h,p.l[12]));
    let (j,b) = declaration_item(fs,bytes,w,p,pos,name);
    let keys = p.h[p.l[12] as int];
    if j < keys.len() {
        assert(p.h[keys[j as int] as int] != p.h[name as int]);
        assert(false);
    }
    b
}
}

verus! {
#[verifier::spinoff_prover]
proof fn entry_table(h: Seq<Seq<u64>>, g: Seq<Seq<u64>>, table: u64, dst: u64)
    requires indexed_slots(h,table), h.len() < dst < g.len(),
        forall |i:int| 0 <= i < h.len() ==> #[trigger] g[i] == h[i],
    ensures parameter_table(g,table,dst), g[table as int] == h[table as int],
{
    assert(g[table as int] == h[table as int]);
    assert forall |j:int| 0 <= j < g[table as int].len() implies
        (#[trigger] g[table as int][j]) < dst by {
        assert(held(h,h[table as int][j]));
    }
}

#[verifier::spinoff_prover]
proof fn entry_var(p: Plain, s: Seq<u8>, i: int, n: nat, a: int, b: Plain, j: int)
    requires entry_source(p,s,i,n,a), entry_allocated(p,b,i,native_spans(s,0)[i].0 as u64), 0 <= j < n,
    ensures parameter_key(b,entry_names(p.l[5],i,n,a),a,j),
{
    let vars = entry_names(p.l[5],i,n,a);
    let v = vars[j];
    let t = p.l[5] as int;
    let k = if j < a { j } else { j+1 };
    let z = i+2+k;
    let spans = native_spans(s,0);
    assert(lex_pair(p.h,t,s,2*z,t+1+z,spans[z]));
    assert(v == t+1+z);
    assert(v == parameter_token(b,k));
    assert(valid_identifier(p.h,v,p.l[3],p.l[14]));
    let d = p.h.len() as u64;
    assert forall |x:int| 0 <= x < d implies #[trigger] b.h[x] == p.h[x] by {}
    assert(parameter_table(p.h,p.l[3],d));
    assert(parameter_table(p.h,p.l[14],d));
    parameter_clear(p.h,b.h,p.l[3],v,d);
    parameter_clear(p.h,b.h,p.l[14],v,d);
    assert forall |u:int| 0 <= u < j implies b.h[#[trigger] vars[u] as int] != b.h[v as int] by {
        assert(valid_identifier(p.h,vars[u],p.l[3],p.l[14]));
        assert(p.h[vars[u] as int] != p.h[v as int]);
    }
}

#[verifier::spinoff_prover]
proof fn entry_parameters(p: Plain, s: Seq<u8>, i: int, n: nat, a: int, b: Plain)
    requires entry_source(p,s,i,n,a), entry_allocated(p,b,i,native_spans(s,0)[i].0 as u64),
    ensures parameter_input(b,entry_names(p.l[5],i,n,a),a),
        b.l[1] == 41, b.l[2] == 0, 41 < b.l[8] < b.l[10], signature_name(b.h[b.l[8] as int]),
        b.h.len()+4*n+10 <= u64::MAX,
{
    let t = p.l[5];
    let spans = native_spans(s,0);
    let k = i+2+a;
    let z = i+3+n;
    assert(lex_pair(p.h,t as int,s,2*k,t+1+k,spans[k]));
    assert(lex_pair(p.h,t as int,s,2*z,t+1+z,spans[z]));
    assert(parameter_token(b,a) == t+1+k);
    assert(parameter_token(b,(n+1) as int) == t+1+z);
    assert(ext_equal(cells(seq![124u8]),seq![124u64]));
    assert(ext_equal(cells(seq![58u8]),seq![58u64]));
    let vars = entry_names(t,i,n,a);
    assert forall |j:int| 0 <= j < n implies #[trigger] parameter_key(b,vars,a,j) by {
        entry_var(p,s,i,n,a,b,j);
    }
    assert forall |x:int| 0 <= x < p.h.len() implies #[trigger] b.h[x] == p.h[x] by {}
    entry_table(p.h,b.h,p.l[3],b.l[10]);
    entry_table(p.h,b.h,p.l[14],b.l[10]);
    assert(b.l[8] == t+i+2);
}
}

verus! {
/// Reading a first body word is an extra fact beyond reaching the dispatch PC.
pub(super) open spec fn entry_first(q: Plain, t: u64, s: Seq<u8>, z: int) -> bool {
    let spans = native_spans(s,0);
    let token = t+1+z;
    let offset = q.l[6] as int;
    &&& body_words(q.h,t as int,s) && q.l[5] == t && 0 <= z < spans.len()
    &&& offset == 2*z && offset+1 < q.h[t as int].len() <= u64::MAX
    &&& q.h[t as int][offset] == spans[z].0 && q.h[t as int][offset+1] == token
    &&& 41 < token < q.h.len() && q.h[token] == cells(entry_word(s,z))
}

#[verifier::spinoff_prover]
proof fn entry_keep(p: Plain, s: Seq<u8>, i: int, n: nat, a: int, q: Plain)
    requires entry_source(p,s,i,n,a), q.l.len() == 30, q.l[5] == p.l[5], q.l[6] == p.l[6]+2*n+8,
        p.h.len() <= q.h.len(),
        forall |x:int| 0 <= x < p.h.len() && x != 41 ==> #[trigger] q.h[x] == p.h[x],
    ensures entry_first(q,p.l[5],s,i+4+n),
{
    let t = p.l[5] as int;
    let z = i+4+n;
    let spans = native_spans(s,0);
    assert forall |x:int| t <= x <= t+spans.len() implies #[trigger] q.h[x] == p.h[x] by {}
    body_keep_words(p.h,q.h,t,s);
    assert(lex_pair(q.h,t,s,2*z,t+1+z,spans[z]));
}

#[verifier::spinoff_prover]
pub(super) proof fn entry_select(fs: Seq<Function>, bytes: Seq<u8>, q: Plain, s: Seq<u8>, z: int) -> (r: Plain)
    requires body_scan_code(fs), native_token_code(fs), super::neg_code(fs,0),
        q.id == 27, q.depth == 4, q.pc == 142, q.x == Words::Empty, q.l.len() == 30,
        entry_first(q,q.l[5],s,z),
    ensures q.run(fs,bytes,30) == Turn::Go(r), r.pc == 158, r.h == q.h, r.l[7] == native_spans(s,0)[z].0,
        r.l[15] == q.l[5]+1+z, r.h[r.l[15] as int] == cells(entry_word(s,z)),
        r.l[6] == q.l[6]+2, r.used == q.used, r.paid == q.paid+49,
{
    body_pair(fs,bytes,q,q.l[5],q.l[6])
}
}

verus! {
pub(super) open spec fn entry_moves(b: Plain, vars: Seq<u64>, a: int) -> nat {
    92+parameter_moves(b,vars,vars.len() as int)+signature_steps(b.h[b.l[8] as int])
        +36+19*(a as nat)+40*((vars.len()-a) as nat)
}

/// The new variable table comes after the diagnostic and the fn literal.
/// Restoring the saved frame exposes the original token table at the first
/// word beyond the colon, and a separate, empty control stack.
#[verifier::spinoff_prover]
pub(super) proof fn entry_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>, i: int, n: nat, a: int) -> (r: (Plain,Plain))
    requires entry_code(fs,bytes,w), entry_source(p,s,i,n,a),
    ensures ({
        let b = r.0;
        let q = r.1;
        let k = (n-a) as nat;
        let vars = entry_names(p.l[5],i,n,a);
        let name = (p.l[5]+i+2) as u64;
        let word = p.h[name as int];
        let text = numbered_output(a as u64,k);
        &&& entry_allocated(p,b,i,native_spans(s,0)[i].0 as u64)
        &&& p.run(fs,bytes,entry_distance(p,name)+entry_moves(b,vars,a)) == Turn::Go(q)
        &&& q.id == 27 && q.pc == 142 && q.depth == 4 && q.rest == p.rest && q.x == Words::Empty
        &&& q.l.len() == 30 && q.l[1] == 41 && q.l[2] == 0 && q.l[3] == p.l[3] && q.l[4] == p.l[4]
        &&& q.l[8] == name && q.l[9] == a && q.l[10] == p.h.len()+2 && q.l[11] == 0
        &&& q.l[12] == p.l[12] && q.l[13] == p.l[13] && q.l[14] == p.l[14] && q.l[18] == 0
        &&& q.l[10] < q.l[27] && q.l[27] == q.h.len()-1 && q.h[q.l[27] as int] == seq![]
        &&& q.h[q.l[10] as int] == vars && q.h[41] == p.h[41]+signature_text(word)+text
        &&& q.h.len() == p.h.len()+4*n+12+if signature_is_row(word) {1int} else {0int}
        &&& q.paid == b.paid+147+parameter_ticks(b,vars,n as int)+signature_fee(word)+46+30*a+56*k
        &&& q.used == b.used+3*n+3+signature_used(word)+7+10*a+15*k+text.len()
        &&& forall |x:int| 0 <= x < p.h.len() && x != 41 ==> #[trigger] q.h[x] == p.h[x]
        &&& entry_separate(q.h,q.l[3]) && entry_separate(q.h,q.l[12]) && entry_separate(q.h,q.l[14])
        &&& q.h[q.l[4] as int] == p.h[p.l[4] as int] && q.h[q.l[13] as int] == p.h[p.l[13] as int]
        &&& entry_first(q,p.l[5],s,i+4+n)
    }),
{
    hide(Plain::run);
    hide(parameter_input);
    let b = entry_allocate(fs,bytes,w,p,s,i,n,a);
    entry_parameters(p,s,i,n,a,b);
    let name = (p.l[5]+2+i) as u64;
    let vars = entry_names(p.l[5],i,n,a);
    assert(b.h[b.l[8] as int] == p.h[name as int]);
    let q = numbered_declaration(fs,bytes,w,b,vars,a);
    assert forall |x:int| 0 <= x < p.h.len() && x != 41 implies #[trigger] q.h[x] == p.h[x] by {
        assert(b.h[x] == p.h[x]);
        assert(q.h[x] == b.h[x]);
    }
    entry_preserve(p.h,q.h,p.l[3]);
    entry_preserve(p.h,q.h,p.l[12]);
    entry_preserve(p.h,q.h,p.l[14]);
    entry_keep(p,s,i,n,a,q);
    p.chain(fs,bytes,entry_distance(p,name),b,entry_moves(b,vars,a));
    (b,q)
}
}

verus! {
/// The argument index describes the declaration in the source, never the
/// result of a machine lookup. Non-argument starts in the template are loop
/// and unsigned decimal literals.
pub(super) open spec fn start_kind(s: Seq<u8>, i: int, n: nat, a: int, arg: Option<u64>) -> bool {
    let text = entry_word(s,i+4+n);
    match arg {
        Some(j) => j < a && text == entry_word(s,i+2+j),
        None => text == syntax_words()[1] || (0 < text.len() <= u64::MAX
            && 48 <= text[0] <= 57 && crate::number_valid(text,0,10)),
    }
}

spec fn start_frame(p: Plain, s: Seq<u8>, z: int) -> bool {
    &&& p.id == 27 && p.pc == 142 && p.depth == 4 && p.x == Words::Empty
    &&& p.l.len() == 30 && p.l[1] == 41 && p.l[2] == 0 && p.l[18] == 0
    &&& entry_first(p,p.l[5],s,z) && p.h.len()+3 <= u64::MAX
    &&& body_tables(p,s)
    &&& 41 < p.l[10] < p.l[27] < p.h.len() && p.h[p.l[27] as int] == seq![]
}

#[verifier::spinoff_prover]
proof fn start_frame_at(p: Plain, q: Plain, s: Seq<u8>, i: int, n: nat, a: int)
    requires entry_source(p,s,i,n,a), named_at(p.h,p.l[14],syntax_words()),
        q.id == 27, q.pc == 142, q.depth == 4, q.x == Words::Empty, q.l.len() == 30,
        q.l[1] == 41, q.l[2] == 0, q.l[18] == 0, q.l[14] == p.l[14],
        entry_first(q,p.l[5],s,i+4+n), q.h.len()+3 <= u64::MAX,
        q.h[q.l[10] as int] == entry_names(p.l[5],i,n,a),
        p.h.len() < q.l[10] < q.l[27] < q.h.len(), q.h[q.l[27] as int] == seq![],
        forall |x:int| 0 <= x < p.h.len() && x != 41 ==> #[trigger] q.h[x] == p.h[x],
    ensures start_frame(q,s,i+4+n),
{
    let vars = entry_names(p.l[5],i,n,a);
    assert forall |x:int| 0 <= x < n implies p.l[5] < (#[trigger] vars[x])
            <= p.l[5]+native_spans(s,0).len() by {}
    let t = p.l[14];
    entry_preserve(p.h,q.h,t);
    assert forall |x:int| 0 <= x < syntax_words().len() implies
        held(q.h,#[trigger] q.h[t as int][x])
        && q.h[q.h[t as int][x] as int] == cells(syntax_words()[x]) by {
        assert(q.h[t as int][x] == p.h[t as int][x]);
    }
    assert forall |x:int| 0 <= x < syntax_words().len() implies
        (#[trigger] q.h[t as int][x]) != 41 && q.h[t as int][x] != q.l[27] by {
        assert(q.h[t as int][x] == p.h[t as int][x]);
        assert(held(p.h,p.h[t as int][x]));
    }
}

/// The word's own handle follows the declaration. The table contains earlier
/// handles, so compare their contents and exclude every earlier equal name.
#[verifier::spinoff_prover]
proof fn start_argument(p: Plain, q: Plain, s: Seq<u8>, i: int, n: nat, a: int, j: u64)
    requires entry_source(p,s,i,n,a), start_kind(s,i,n,a,Some(j)),
        start_frame(q,s,i+4+n), q.l[5] == p.l[5], q.l[14] == p.l[14],
        q.h[q.l[10] as int] == entry_names(p.l[5],i,n,a), p.h.len() <= q.h.len(),
        forall |x:int| 0 <= x < p.h.len() && x != 41 ==> #[trigger] q.h[x] == p.h[x],
    ensures ({
        let token = (q.l[5]+1+i+4+n) as u64;
        let pos = native_spans(s,0)[i+4+n].0 as u64;
        &&& read_pair(q,pos,token) && q.h[token as int][0] != 62
        &&& first_at(q.h,q.l[10],token,j)
    }),
{
    let t = p.l[5] as int;
    let z = i+4+n;
    let v = entry_names(p.l[5],i,n,a);
    let key = v[j as int];
    let token = (t+1+z) as u64;
    let k = i+2+j;
    let spans = native_spans(s,0);
    assert(lex_pair(p.h,t,s,2*k,t+1+k,spans[k]));
    assert(key == t+1+k);
    assert(valid_identifier(p.h,key,p.l[3],p.l[14]));
    assert(p.h[key as int] == q.h[token as int]);
    assert forall |x:int| 0 <= x <= j implies
        held(q.h,#[trigger] v[x]) && (q.h[v[x] as int] == q.h[token as int] <==> x == j) by {
        assert(v[x] == t+3+i+x);
        assert(valid_identifier(p.h,v[x],p.l[3],p.l[14]));
        if x < j { assert(p.h[v[x] as int] != p.h[key as int]); }
    }
    let names = p.l[14];
    entry_preserve(p.h,q.h,names);
    assert forall |x:int| 0 <= x < q.h[names as int].len() implies
        held(q.h,#[trigger] q.h[names as int][x])
        && q.h[q.h[names as int][x] as int] != q.h[token as int] by {
        assert(q.h[names as int][x] == p.h[names as int][x]);
        assert(p.h[p.h[names as int][x] as int] != p.h[key as int]);
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn start_digits(p: Plain, q: Plain, s: Seq<u8>, i: int, n: nat, a: int)
    requires entry_source(p,s,i,n,a), start_kind(s,i,n,a,None), entry_word(s,i+4+n) != syntax_words()[1],
        start_frame(q,s,i+4+n), q.l[5] == p.l[5],
        q.h[q.l[10] as int] == entry_names(p.l[5],i,n,a), p.h.len() <= q.h.len(),
        forall |x:int| 0 <= x < p.h.len() && x != 41 ==> #[trigger] q.h[x] == p.h[x],
    ensures decimal_input(q,native_spans(s,0)[i+4+n].0 as u64,
        (q.l[5]+1+i+4+n) as u64,entry_word(s,i+4+n)),
{
    let z = i+4+n;
    let token = (q.l[5]+1+z) as u64;
    let v = entry_names(p.l[5],i,n,a);
    let text = entry_word(s,z);
    assert(q.h[token as int][0] == text[0]);
    assert forall |x:int| 0 <= x < n implies held(q.h,#[trigger] v[x])
            && q.h[v[x] as int] != q.h[token as int] by {
        assert(valid_identifier(p.h,v[x],p.l[3],p.l[14]));
        assert(v[x] > 41);
        assert(q.h[v[x] as int][0] >= 97);
    }
    let keys = q.h[q.l[14] as int];
    assert forall |x:int| 0 <= x < keys.len() implies held(q.h,#[trigger] keys[x])
            && q.h[keys[x] as int] != q.h[token as int] by {
        assert(q.h[keys[x] as int] == cells(syntax_words()[x]));
        assert(syntax_words()[x].len() > 0 && syntax_words()[x][0] > 57);
        assert(q.h[keys[x] as int][0] == syntax_words()[x][0]);
    }
}
}

verus! {
/// One complete word starts at PC142. Its cost already includes fetching the
/// position / token pair. In particular entry_select is not an extra charge.
pub(super) open spec fn start_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& entry_code(fs,bytes,w) && decimal_entry(fs,bytes,w)
    &&& decimal_suffix_code(fs,bytes) && control_code(fs,bytes)
}

pub(super) open spec fn start_effect(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, r: Plain,
    text: Seq<u8>, arg: Option<u64>) -> bool {
    let nest = p.l[27] as int;
    let old = p.h[41];
    match arg {
        Some(j) => {
            &&& p.run(fs,bytes,(293+17*j) as nat) == Turn::Go(r)
            &&& r.h[41] == old+read_text(0,j) && r.l[18] == 1 && r.l[20] == j
            &&& r.h[nest] == seq![] && r.paid == p.paid+472+30*j
        },
        None => if text == syntax_words()[1] {
            &&& p.run(fs,bytes,162) == Turn::Go(r)
            &&& r.h[41] == (old+control_text(1)).push(10) && r.l[18] == 0
            &&& r.h[nest] == seq![1u64] && r.paid == p.paid+264
        } else {
            let value = crate::numeral(text,0,text.len() as int,10) as u64;
            &&& r.h[41] == old+decimal_text(0,value) && r.l[18] == 1 && r.h[nest] == seq![]
            &&& r.paid <= p.paid+549+30*p.h[p.l[10] as int].len()+230*text.len()
        },
    }
}

#[verifier::spinoff_prover]
proof fn start_step(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, q: Plain, s: Seq<u8>, i: int, n: nat, a: int, arg: Option<u64>) -> (r: Plain)
    requires start_code(fs,bytes,w), entry_source(p,s,i,n,a), start_kind(s,i,n,a,arg),
        start_frame(q,s,i+4+n), q.l[5] == p.l[5], q.l[14] == p.l[14],
        q.h[q.l[10] as int] == entry_names(p.l[5],i,n,a), p.h.len() <= q.h.len(),
        forall |x:int| 0 <= x < p.h.len() && x != 41 ==> #[trigger] q.h[x] == p.h[x],
    ensures q.leads(fs,bytes,Turn::Go(r)), start_effect(fs,bytes,q,r,entry_word(s,i+4+n),arg),
        body_preserved(q,r), r.pc == 142, r.id == 27, r.depth == 4, r.x == Words::Empty, r.rest == q.rest,
        r.l[6] == q.l[6]+2, r.l[2] == q.l[2], r.l[3] == q.l[3], r.l[4] == q.l[4],
        r.l[8] == q.l[8], r.l[9] == q.l[9], r.l[12] == q.l[12], r.l[13] == q.l[13],
        r.h.len() <= q.h.len()+3, r.used <= q.used+85,
{
    hide(Plain::run);
    hide(control_code);
    hide(decimal_suffix_code);
    hide(Plain::turn);
    hide(control_text);
    hide(read_text);
    hide(decimal_text);
    let z = i+4+n;
    let text = entry_word(s,z);
    let pos = native_spans(s,0)[z].0 as u64;
    let token = (q.l[5]+1+z) as u64;
    match arg {
        Some(j) => {
            start_argument(p,q,s,i,n,a,j);
            let r = body_read(fs,bytes,q,pos,token,j);
            assert(q.run(fs,bytes,(293+17*j) as nat) == Turn::Go(r));
            r
        },
        None => if text == syntax_words()[1] {
            let r = control_item(fs,bytes,q,pos,token,1);
            assert(q.run(fs,bytes,162) == Turn::Go(r));
            assert(ext_equal(q.h[q.l[27] as int].push(1),seq![1u64]));
            r
        } else {
            start_digits(p,q,s,i,n,a);
            let r = decimal_item(fs,bytes,w,q,pos,token,text);
            assert(crate::number_valid(text,0,10));
            assert(r.h[q.l[27] as int] == q.h[q.l[27] as int]);
            r
        },
    }
}
}

verus! {
/// The three additional handles cover the largest successful first-word
/// branch. The original sources, including the name tables and their keys,
/// remain available to the next iteration.
#[verifier::spinoff_prover]
pub(super) proof fn start_iteration(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>, i: int, n: nat, a: int, arg: Option<u64>) -> (pair: (Plain,Plain,Plain))
    requires start_code(fs,bytes,w), entry_source(p,s,i,n,a), start_kind(s,i,n,a,arg),
        named_at(p.h,p.l[14],syntax_words()), p.h.len()+4*n+16 <= u64::MAX,
    ensures ({
        let b = pair.0;
        let q = pair.1;
        let r = pair.2;
        let z = i+4+n;
        let k = (n-a) as nat;
        let name = (p.l[5]+2+i) as u64;
        let word = p.h[name as int];
        let vars = entry_names(p.l[5],i,n,a);
        &&& entry_allocated(p,b,i,native_spans(s,0)[i].0 as u64)
        &&& p.run(fs,bytes,entry_distance(p,name)+entry_moves(b,vars,a)) == Turn::Go(q)
        &&& q.pc == 142 && q.l[18] == 0 && q.l[6] == 2*z && q.l[27] == r.l[27]
        &&& q.l.len() == 30 && q.h[q.l[10] as int] == vars
        &&& q.h[41] == p.h[41]+signature_text(word)+numbered_output(a as u64,k)
        &&& q.paid == b.paid+147+parameter_ticks(b,vars,n as int)+signature_fee(word)+46+30*a+56*k
        &&& q.used == b.used+3*n+3+signature_used(word)+7+10*a+15*k+numbered_output(a as u64,k).len()
        &&& q.leads(fs,bytes,Turn::Go(r)) && p.leads(fs,bytes,Turn::Go(r))
        &&& start_effect(fs,bytes,q,r,entry_word(s,z),arg)
        &&& r.id == 27 && r.depth == 4 && r.rest == p.rest && r.x == Words::Empty && r.pc == 142
        &&& body_tables(r,s) && r.l[5] == p.l[5] && r.l[6] == 2*(z+1)
        &&& (z+1 < native_spans(s,0).len() ==> entry_first(r,p.l[5],s,z+1))
        &&& r.l[2] == 0 && r.l[3] == p.l[3] && r.l[4] == p.l[4]
        &&& r.l[8] == name && r.l[9] == a && r.l[10] == p.h.len()+2
        &&& r.l[12] == p.l[12] && r.l[13] == p.l[13] && r.l[14] == p.l[14]
        &&& r.h[r.l[10] as int] == vars && r.used <= q.used+85 && r.h.len() <= p.h.len()+4*n+16
        &&& forall |x:int| 0 <= x < p.h.len() && x != 41 ==> #[trigger] r.h[x] == p.h[x]
        &&& entry_separate(r.h,r.l[3]) && entry_separate(r.h,r.l[12]) && entry_separate(r.h,r.l[14])
    }),
{
    hide(Plain::run);
    hide(start_effect);
    hide(parameter_ticks);
    hide(entry_moves);
    let (b,q) = entry_body(fs,bytes,w,p,s,i,n,a);
    start_frame_at(p,q,s,i,n,a);
    let r = start_step(fs,bytes,w,p,q,s,i,n,a,arg);
    let name = (p.l[5]+2+i) as u64;
    let vars = entry_names(p.l[5],i,n,a);
    assert(p.run(fs,bytes,entry_distance(p,name)+entry_moves(b,vars,a)) == Turn::Go(q));
    p.follow(fs,bytes,q,Turn::Go(r));
    body_retain(q,r,s);
    body_at_cursor(r,s,i+5+n);
    assert forall |x:int| 0 <= x < p.h.len() && x != 41 implies #[trigger] r.h[x] == p.h[x] by {
        assert(r.h[x] == q.h[x]);
        assert(q.h[x] == p.h[x]);
    }
    entry_preserve(p.h,r.h,p.l[3]);
    entry_preserve(p.h,r.h,p.l[12]);
    entry_preserve(p.h,r.h,p.l[14]);
    (b,q,r)
}
}

verus! {
/// Layout of the read-only word areas and the two growing columns. A lookup
/// on two empty lists does not establish that two writes will be independent.
pub(super) open spec fn cross_tables(p: Plain, s: Seq<u8>) -> bool {
    let n = p.l[3] as int;
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    let y = p.l[14] as int;
    &&& p.l.len() == 30 && p.l[1] == 41 && p.l[2] == 0
    &&& 42 < n && p.l[4] == n+1 && t == n+35 && entries(p.h,n,15)
    &&& body_words(p.h,t,s) && f == t+1+native_spans(s,0).len()
    &&& p.l[13] == f+1 && y == f+2 && named_at(p.h,p.l[14],syntax_words())
    &&& forall |j:int| 0 <= j < syntax_words().len() ==>
        (#[trigger] p.h[y][j]) != 41 && p.h[y][j] != f && p.h[y][j] != f+1
    &&& function_tables(p)
    &&& forall |j:int| 0 <= j < p.h[f].len() ==>
        t < (#[trigger] p.h[f][j]) < f && p.h[f+1][j] <= 64
}

pub(super) open spec fn cross_slots(p: Plain, q: Plain) -> bool {
    &&& q.l.len() == 30 && q.l[1] == p.l[1] && q.l[2] == p.l[2]
    &&& q.l[3] == p.l[3] && q.l[4] == p.l[4] && q.l[5] == p.l[5]
    &&& q.l[12] == p.l[12] && q.l[13] == p.l[13] && q.l[14] == p.l[14]
}

pub(super) open spec fn cross_input(p: Plain, s: Seq<u8>, z: int) -> bool {
    &&& cross_tables(p,s) && p.id == 27 && p.pc == 142 && p.depth == 4 && p.x == Words::Empty
    &&& entry_first(p,p.l[5],s,z) && entry_word(s,z) == seq![b';']
    &&& p.l[5] < p.l[8] < p.l[12] && p.l[9] <= 64
    &&& p.h[p.l[12] as int].len() < u64::MAX && p.h.len()+2 <= u64::MAX
    &&& held(p.h,p.l[27]) && p.l[27] != 41 && p.h[p.l[27] as int].len() <= u64::MAX
}

pub(super) open spec fn cross_saved(p: Plain, q: Plain) -> bool {
    let f = p.l[12] as int;
    &&& cross_slots(p,q) && p.h.len() <= q.h.len()
    &&& forall |j:int| 0 <= j < p.h.len() && j != 41 && j != f && j != f+1 ==>
        #[trigger] q.h[j] == p.h[j]
}

#[verifier::spinoff_prover]
proof fn cross_retain(p: Plain, q: Plain, s: Seq<u8>)
    requires cross_tables(p,s), cross_saved(p,q),
        q.h[p.l[12] as int].len() == q.h[p.l[13] as int].len() <= u64::MAX,
        forall |j:int| 0 <= j < q.h[p.l[12] as int].len() ==>
            p.l[5] < (#[trigger] q.h[p.l[12] as int][j]) < p.l[12] && q.h[p.l[13] as int][j] <= 64,
    ensures cross_tables(q,s),
{
    hide(cells);
    let n = p.l[3] as int;
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    let y = p.l[14] as int;
    assert(q.h[n] == p.h[n] && q.h[n+1] == p.h[n+1]);
    assert forall |j:int| 0 <= j < 15 implies #[trigger] entry_at(q.h,n,j) by {
        assert(entry_at(p.h,n,j));
        let k = name_handle(n,j);
        assert(n+1 < k && k+1 < t);
        assert(q.h[k] == p.h[k] && q.h[k+1] == p.h[k+1]);
    }
    assert forall |j:int| t <= j < f implies #[trigger] q.h[j] == p.h[j] by {}
    body_keep_words(p.h,q.h,t,s);
    assert(q.h[y] == p.h[y]);
    assert forall |j:int| 0 <= j < syntax_words().len() implies
        held(q.h,#[trigger] q.h[y][j]) && q.h[q.h[y][j] as int] == cells(syntax_words()[j]) by {
        assert(q.h[y][j] == p.h[y][j]);
        assert(q.h[p.h[y][j] as int] == p.h[p.h[y][j] as int]);
    }
    assert forall |j:int| 0 <= j < q.h[f].len() implies held(q.h,#[trigger] q.h[f][j]) by {}
}

#[verifier::spinoff_prover]
proof fn cross_lookup(p: Plain, s: Seq<u8>)
    requires cross_tables(p,s),
    ensures entry_separate(p.h,p.l[3]), indexed_slots(p.h,p.l[3]),
        entry_separate(p.h,p.l[12]), entry_separate(p.h,p.l[14]), indexed_slots(p.h,p.l[14]),
        p.h[p.l[14] as int].len() == 8,
{
    let n = p.l[3] as int;
    assert forall |j:int| 0 <= j < 15 implies
        held(p.h,#[trigger] p.h[n][j]) && p.h[n][j] != 41 by {
        assert(entry_at(p.h,n,j));
    }
    assert(syntax_words().len() == 8);
}
}

verus! {
pub(super) open spec fn cross_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& body_scan_code(fs) && read_head_code(fs,bytes) && first_key_code(fs)
    &&& semi_code(fs,bytes) && nt_helpers(fs) && register_code(fs)
}

pub(super) open spec fn cross_ok(p: Plain) -> bool {
    p.l[18] == 1 && p.h[p.l[27] as int].len() == 0
}

pub(super) open spec fn cross_written(p: Plain, q: Plain, s: Seq<u8>, z: int) -> bool {
    let f = p.l[12] as int;
    &&& cross_saved(p,q) && cross_tables(q,s)
    &&& q.id == 27 && q.pc == 9 && q.depth == 4 && q.rest == p.rest && q.x == Words::Empty
    &&& q.l[6] == 2*(z+1) && q.l[8] == p.l[8] && q.l[9] == p.l[9]
    &&& q.h[f] == p.h[f].push(p.l[8]) && q.h[f+1] == p.h[f+1].push(p.l[9])
    &&& q.h[41] == p.h[41]+seq![115u64,48,125,10] && q.h.len() == p.h.len()+2
    &&& q.paid == p.paid+372 && q.used == p.used+read_diag(native_spans(s,0)[z].0 as u64).len()+9
}

/// The diagnostic is allocated even on failure. No entry is appended on
/// either error. The height check has priority over the nesting check.
#[verifier::spinoff_prover]
pub(super) proof fn cross_register(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>, z: int)
    -> (q: Plain)
    requires cross_input(p,s,z), cross_code(fs,bytes),
    ensures (if cross_ok(p) {
        p.run(fs,bytes,222) == Turn::Go(q) && cross_written(p,q,s,z)
    } else {
        let d = read_diag(native_spans(s,0)[z].0 as u64);
        let height = p.l[18] != 1;
        &&& p.run(fs,bytes,if height {190nat} else {199nat}) == Turn::Fail(p.h.len() as u64,q)
        &&& q.pc == (if height {231int} else {243int}) && q.h == p.h.push(d)
        &&& q.paid == p.paid+(if height {329nat} else {343nat}) && q.used == p.used+d.len()
        &&& q.rest == p.rest && q.l[6] == 2*(z+1)
    }),
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(read_head_code);
    hide(first_key_code);
    hide(semi_code);
    hide(register_code);
    hide(nt_helpers);
    hide(named_at);
    hide(entries);
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    let pos = native_spans(s,0)[z].0 as u64;
    assert(ext_equal(cells(entry_word(s,z)),seq![59u64]));
    let b = semi_item(fs,bytes,p,pos,(t+1+z) as u64);
    if !cross_ok(p) { return b; }
    assert(b.l[12] == f && b.l[13] == f+1 && b.l[8] == p.l[8] && b.l[9] == p.l[9]);
    assert(b.h[f] == p.h[f] && b.h[f+1] == p.h[f+1]);
    let q = register_tables(fs,bytes,b);
    p.chain(fs,bytes,215,b,7);
    assert(q.h[41] == b.h[41]);
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 && j != f && j != f+1
        implies #[trigger] q.h[j] == p.h[j] by {
        assert(q.h[j] == b.h[j] && b.h[j] == p.h[j]);
    }
    assert(cross_saved(p,q));
    assert forall |j:int| 0 <= j < q.h[f].len() implies
        t < (#[trigger] q.h[f][j]) < f && q.h[f+1][j] <= 64 by {
        if j < p.h[f].len() {
            assert(q.h[f][j] == p.h[f][j] && q.h[f+1][j] == p.h[f+1][j]);
        }
    }
    cross_retain(p,q,s);
    q
}

/// Return the registration witness and the actual next state. At end of
/// input the second witness restores exactly the pending caller, including
/// its locals and the remaining stack. No synthetic sentinel word is read.
#[verifier::spinoff_prover]
pub(super) proof fn cross_boundary(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    s: Seq<u8>, z: int, locals: Seq<u64>, rest: Frames) -> (r: (Plain, Plain))
    requires cross_input(p,s,z), cross_code(fs,bytes), cross_ok(p),
        z+1 == native_spans(s,0).len() ==> p.rest == (Frames::Above {
            id:28, pc:41, x:Words::Empty, l:locals, rest:Box::new(rest) }),
    ensures ({
        let q = r.0;
        let b = r.1;
        &&& p.run(fs,bytes,222) == Turn::Go(q) && cross_written(p,q,s,z)
        &&& (if z+1 < native_spans(s,0).len() {
            &&& p.run(fs,bytes,228) == Turn::Go(b)
            &&& b == (Plain { pc:17, paid:p.paid+383, ..q })
        } else {
            &&& p.run(fs,bytes,231) == Turn::Go(b)
            &&& b == (Plain { id:28, pc:42, depth:3, paid:p.paid+384,
                x:Words::Put(0,Box::new(Words::Empty)), l:locals, rest, ..q })
        })
    }),
{
    hide(Plain::run);
    hide(register_code);
    hide(read_head_code);
    let q = cross_register(fs,bytes,p,s,z);
    let b = register_next(fs,bytes,q);
    if z+1 < native_spans(s,0).len() {
        p.chain(fs,bytes,222,q,6);
        (q,b)
    } else {
        p.chain(fs,bytes,222,q,7);
        let c = register_return(fs,bytes,b,locals,rest);
        p.chain(fs,bytes,229,b,2);
        (q,c)
    }
}
}

verus! {
/// Static conditions on the original spelling. The new name must also
/// differ from the pending name, which is not yet in the lookup table.
pub(super) open spec fn cross_identifier(w: Seq<u64>) -> bool {
    &&& 0 < w.len() <= u64::MAX && 97 <= w[0] <= 122 && valid_chars(w)
    &&& forall |k:int| 0 <= k < 15 ==> w != cells(#[trigger] rule_name(k))
    &&& forall |k:int| 0 <= k < syntax_words().len() ==> w != cells(#[trigger] syntax_words()[k])
}

pub(super) open spec fn cross_var(s: Seq<u8>, i: int, j: int, a: int) -> Seq<u64> {
    cells(entry_word(s,i+2+j+if j < a {0int} else {1int}))
}

pub(super) open spec fn cross_source(p: Plain, s: Seq<u8>, i: int, n: nat, a: int) -> bool {
    let name = cells(entry_word(s,i+1));
    let old = p.h[p.l[12] as int];
    &&& 0 <= i && i+4+n < native_spans(s,0).len() && 0 <= a <= n <= 64
    &&& entry_word(s,i) == seq![b'f',b'n'] && entry_word(s,i+2+a) == seq![b'|']
    &&& entry_word(s,i+3+n) == seq![b':']
    &&& cross_identifier(name) && signature_name(name) && p.h[p.l[8] as int] != name
    &&& forall |k:int| 0 <= k < old.len() ==> p.h[#[trigger] old[k] as int] != name
    &&& forall |j:int| 0 <= j < n ==> cross_identifier(#[trigger] cross_var(s,i,j,a))
        && (forall |u:int| 0 <= u < j ==> #[trigger] cross_var(s,i,u,a) != cross_var(s,i,j,a))
}

#[verifier::spinoff_prover]
proof fn cross_word(q: Plain, s: Seq<u8>, i: int)
    requires cross_tables(q,s), 0 <= i < native_spans(s,0).len(),
        cross_identifier(cells(entry_word(s,i))),
    ensures ({
        let w = (q.l[5]+1+i) as u64;
        &&& q.h[w as int] == cells(entry_word(s,i))
        &&& valid_identifier(q.h,w,q.l[3],q.l[14])
    }),
{
    hide(cells);
    let t = q.l[5] as int;
    let n = q.l[3] as int;
    let y = q.l[14] as int;
    let w = t+1+i;
    assert(lex_pair(q.h,t,s,2*i,w,native_spans(s,0)[i]));
    assert(q.h[w] == cells(entry_word(s,i)));
    assert forall |k:int| 0 <= k < q.h[n].len() implies held(q.h,#[trigger] q.h[n][k])
        && q.h[q.h[n][k] as int] != q.h[w] by {
        assert(entry_at(q.h,n,k));
        assert(cells(rule_name(k)) != q.h[w]);
    }
    assert(syntax_words().len() == 8);
    assert forall |k:int| 0 <= k < q.h[y].len() implies held(q.h,#[trigger] q.h[y][k])
        && q.h[q.h[y][k] as int] != q.h[w] by {
        assert(cells(syntax_words()[k]) != q.h[w]);
    }
}

#[verifier::spinoff_prover]
proof fn cross_entry(p: Plain, q: Plain, b: Plain, s: Seq<u8>, z: int, n: nat, a: int)
    requires cross_input(p,s,z), cross_source(p,s,z+1,n,a),
        p.h.len()+4*n+18 <= u64::MAX,
        cross_written(p,q,s,z), b == (Plain { pc:17, paid:p.paid+383, ..q }),
    ensures entry_source(b,s,z+1,n,a), cross_tables(b,s), b.h.len()+4*n+16 <= u64::MAX,
{
    hide(cells);
    let i = z+1;
    let t = p.l[5];
    let f = p.l[12] as int;
    let v = entry_names(t,i,n,a);
    let name = (t+2+i) as u64;
    assert(cross_tables(b,s));
    cross_lookup(b,s);
    cross_word(b,s,i+1);
    assert forall |j:int| 0 <= j < b.h[f].len() implies held(b.h,#[trigger] b.h[f][j])
        && b.h[b.h[f][j] as int] != b.h[name as int] by {
        if j < p.h[f].len() {
            assert(b.h[f][j] == p.h[f][j]);
            let u = p.h[f][j] as int;
            assert(t < u < f && b.h[u] == p.h[u]);
        } else {
            assert(j == p.h[f].len() && b.h[f][j] == p.l[8]);
            assert(b.h[p.l[8] as int] == p.h[p.l[8] as int]);
        }
    }
    assert forall |j:int| 0 <= j < n implies
        valid_identifier(b.h,#[trigger] v[j],b.l[3],b.l[14])
        && b.h[v[j] as int] == cross_var(s,i,j,a) by {
        assert(cross_identifier(cross_var(s,i,j,a)));
        cross_word(b,s,i+2+j+if j < a {0int} else {1int});
    }
    assert forall |j:int| 0 <= j < n implies
        valid_identifier(b.h,#[trigger] v[j],b.l[3],b.l[14])
        && (forall |u:int| 0 <= u < j ==> b.h[#[trigger] v[u] as int] != b.h[v[j] as int]) by {
        assert(b.h[v[j] as int] == cross_var(s,i,j,a));
        assert forall |u:int| 0 <= u < j implies b.h[#[trigger] v[u] as int] != b.h[v[j] as int] by {
            assert(b.h[v[u] as int] == cross_var(s,i,u,a));
            assert(cross_var(s,i,u,a) != cross_var(s,i,j,a));
        }
    }
}
}

verus! {
/// Continue from the semicolon, not a fresh caller at PC17. The header
/// has n slots but only the first a of them count toward the arity.
#[verifier::spinoff_prover]
pub(super) proof fn cross_iteration(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, z: int, n: nat, a: int, arg: Option<u64>) -> (result: (Plain, Plain, Plain, Plain))
    requires cross_code(fs,bytes), start_code(fs,bytes,w), cross_input(p,s,z), cross_ok(p),
        cross_source(p,s,z+1,n,a), start_kind(s,z+1,n,a,arg), p.h.len()+4*n+18 <= u64::MAX,
    ensures ({
        let b = result.0;
        let c = result.1;
        let d = result.2;
        let r = result.3;
        let i = z+1;
        let k = (n-a) as nat;
        let f = p.l[12] as int;
        let name = (p.l[5]+2+i) as u64;
        let word = cells(entry_word(s,i+1));
        let vars = entry_names(p.l[5],i,n,a);
        &&& p.run(fs,bytes,228) == Turn::Go(b) && entry_source(b,s,i,n,a)
        &&& cross_saved(p,b) && b.h[f] == p.h[f].push(p.l[8]) && b.h[f+1] == p.h[f+1].push(p.l[9])
        &&& b.h[41] == p.h[41]+seq![115u64,48,125,10] && b.paid == p.paid+383
        &&& b.used == p.used+read_diag(native_spans(s,0)[z].0 as u64).len()+9
        &&& b.h.len() == p.h.len()+2 && b.h[name as int] == word
        &&& entry_allocated(b,c,i,native_spans(s,0)[i].0 as u64)
        &&& p.run(fs,bytes,228+entry_distance(b,name)+entry_moves(c,vars,a)) == Turn::Go(d)
        &&& d.l.len() == 30 && d.pc == 142 && d.l[18] == 0 && d.l[6] == 2*(i+4+n)
        &&& d.h[41] == b.h[41]+signature_text(word)+numbered_output(a as u64,k)
        &&& d.paid == c.paid+147+parameter_ticks(c,vars,n as int)+signature_fee(word)+46+30*a+56*k
        &&& d.used == c.used+3*n+3+signature_used(word)+7+10*a+15*k+numbered_output(a as u64,k).len()
        &&& d.h[d.l[10] as int] == vars && d.l[27] == r.l[27]
        &&& d.leads(fs,bytes,Turn::Go(r)) && p.leads(fs,bytes,Turn::Go(r))
        &&& start_effect(fs,bytes,d,r,entry_word(s,i+4+n),arg)
        &&& r.id == 27 && r.pc == 142 && r.depth == 4 && r.x == Words::Empty && r.rest == p.rest
        &&& body_tables(r,s) && cross_tables(r,s) && cross_saved(p,r)
        &&& r.l[6] == 2*(i+5+n) && r.l[8] == name && r.l[9] == a
        &&& r.l[10] == b.h.len()+2
        &&& (i+5+n < native_spans(s,0).len() ==> entry_first(r,p.l[5],s,i+5+n))
        &&& r.h[r.l[10] as int] == vars && r.h.len() <= p.h.len()+4*n+18 && r.used <= d.used+85
        &&& r.h[f] == p.h[f].push(p.l[8]) && r.h[f+1] == p.h[f+1].push(p.l[9])
    }),
{
    hide(Plain::run);
    hide(start_effect);
    hide(parameter_ticks);
    hide(entry_moves);
    hide(cells);
    hide(entries);
    hide(named_at);
    let i = z+1;
    let f = p.l[12] as int;
    let (q,b) = cross_boundary(fs,bytes,p,s,z,seq![],Frames::Bottom);
    cross_entry(p,q,b,s,z,n,a);
    let (c,d,r) = start_iteration(fs,bytes,w,b,s,i,n,a,arg);
    let name = (p.l[5]+2+i) as u64;
    let vars = entry_names(p.l[5],i,n,a);
    assert(lex_pair(b.h,b.l[5] as int,s,2*(i+1),b.l[5]+2+i,native_spans(s,0)[i+1]));
    assert(b.h[name as int] == cells(entry_word(s,i+1)));
    assert(p.run(fs,bytes,228) == Turn::Go(b));
    p.chain(fs,bytes,228,b,entry_distance(b,name)+entry_moves(c,vars,a));
    p.follow(fs,bytes,b,Turn::Go(r));
    assert(r.h[f] == b.h[f] && r.h[f+1] == b.h[f+1]);
    assert(cross_saved(b,r));
    cross_retain(b,r,s);
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 && j != f && j != f+1
        implies #[trigger] r.h[j] == p.h[j] by {
        assert(r.h[j] == b.h[j] && q.h[j] == p.h[j]);
    }
    (b,c,d,r)
}
}

verus! {
/// Instantiate the boundary on the actual comparison result. The syntax
/// keys are nonempty, so neither empty column can also be a syntax key.
#[verifier::spinoff_prover]
proof fn cross_initial(fs: Seq<Function>, bytes: Seq<u8>, a: Plain, p: Plain,
    s: Seq<u8>, table: Seq<u8>)
    requires comparison(a,p,s,table), first_pending(p,s), carried_layout(p),
        first_body_code(fs,bytes), read_head_code(fs,bytes), nt_helpers(fs),
    ensures cross_input(p,s,8), cross_ok(p),
        semi_code(fs,bytes) && register_code(fs) ==> cross_code(fs,bytes),
{
    hide(native_kept);
    hide(binary_text);
    hide(entries);
    hide(first_emit_code);
    hide(first_key_code);
    hide(body_scan_code);
    hide(read_head_code);
    hide(nt_helpers);
    hide(register_code);
    hide(semi_code);
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    let y = p.l[14] as int;
    assert forall |j:int| 0 <= j < syntax_words().len() implies
        (#[trigger] p.h[y][j]) != 41 && p.h[y][j] != f && p.h[y][j] != f+1 by {
        let k = p.h[y][j] as int;
        assert(p.h[k] == cells(syntax_words()[j]));
        assert(p.h[k].len() == syntax_words()[j].len() && syntax_words()[j].len() > 0);
    }
    assert(cross_tables(p,s));
    let v = native_spans(s,0);
    assert(8 < v.len());
    body_at_cursor(p,s,8);
    assert(lex_pair(p.h,t,s,16,t+9,v[8]));
    assert(ext_equal(cells(seq![b';']),seq![59u64]));
    super::number_progress::cells_same(entry_word(s,8),seq![b';']);
    assert(entry_first(p,p.l[5],s,8));
}
}

verus! {
/// A description of a word, checked against its spelling and the tables
/// at the beginning of the segment. The call carries its declared arity.
pub(super) enum WalkStep { Read(u64), Binary(u64), Call(u64,u64) }

pub(super) open spec fn walk_frame(p: Plain, s: Seq<u8>) -> bool {
    &&& p.id == 27 && p.pc == 142 && p.x == Words::Empty && p.depth == 4
    &&& cross_tables(p,s) && body_tables(p,s)
    &&& p.l[14] < p.l[10] && p.l[5] < p.l[8] < p.l[12] && p.l[9] <= 64
    &&& p.h[p.l[12] as int].len() < u64::MAX && p.l[18] <= 128
}

/// The pending name and arity, locals, caller and original lookup areas
/// are shared. In particular retaining the spelling alone is insufficient.
pub(super) open spec fn walk_saved(p: Plain, q: Plain) -> bool {
    &&& cross_slots(p,q) && q.rest == p.rest && p.h.len() <= q.h.len()
    &&& q.l[8] == p.l[8] && q.l[9] == p.l[9] && q.l[10] == p.l[10] && q.l[27] == p.l[27]
    &&& native_kept(p,q)
}

pub(super) open spec fn walk_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    &&& binary_sites(fs,bytes,w) && first_body_code(fs,bytes) && read_head_code(fs,bytes)
    &&& function_lookup_code(fs) && function_emit_code(fs,bytes)
}

pub(super) open spec fn walk_height(d: u64, op: WalkStep) -> u64 {
    match op {
        WalkStep::Read(_) => (d+1) as u64,
        WalkStep::Binary(k) => (d-2+rule_give(k as int)) as u64,
        WalkStep::Call(_,a) => (d-a+1) as u64,
    }
}

pub(super) open spec fn walk_valid(p: Plain, s: Seq<u8>, i: int, d: u64, op: WalkStep) -> bool {
    let word = cells(entry_word(s,i));
    let v = p.h[p.l[10] as int];
    let f = p.h[p.l[12] as int];
    &&& 0 <= i < native_spans(s,0).len() && d <= 128
    &&& match op {
        WalkStep::Read(j) => {
            &&& d < 128 && j < v.len() && cross_identifier(word)
            &&& p.h[v[j as int] as int] == word
            &&& forall |u:int| 0 <= u < j ==> p.h[#[trigger] v[u] as int] != word
        },
        WalkStep::Binary(k) => {
            &&& 2 <= d && k < 15 && rule_take(k as int) == 2 && entry_word(s,i) == rule_name(k as int)
            &&& forall |u:int| 0 <= u < k ==> #[trigger] rule_name(u) != entry_word(s,i)
            &&& forall |u:int| 0 <= u < syntax_words().len() ==> #[trigger] syntax_words()[u] != entry_word(s,i)
            &&& forall |u:int| 0 <= u < v.len() ==> p.h[#[trigger] v[u] as int] != word
        },
        WalkStep::Call(j,a) => {
            &&& a <= d && d-a < 128 && j < f.len() && cross_identifier(word)
            &&& p.h[f[j as int] as int] == word && p.h[p.l[13] as int][j as int] == a
            &&& forall |u:int| 0 <= u < j ==> p.h[#[trigger] f[u] as int] != word
            &&& forall |u:int| 0 <= u < v.len() ==> p.h[#[trigger] v[u] as int] != word
        },
    }
}

pub(super) open spec fn walk_plan(p: Plain, s: Seq<u8>, i: int, d: u64, ops: Seq<WalkStep>) -> bool
    decreases ops.len()
{
    ops.len() == 0 || (walk_valid(p,s,i,d,ops[0])
        && walk_plan(p,s,i+1,walk_height(d,ops[0]),ops.drop_first()))
}
}

verus! {
#[verifier::spinoff_prover]
proof fn walk_preserve(p: Plain, q: Plain, s: Seq<u8>)
    requires walk_frame(p,s), walk_saved(p,q), q.id == 27, q.pc == 142, q.depth == 4,
        q.x == Words::Empty, q.l[18] <= 128,
    ensures walk_frame(q,s), q.h[p.l[27] as int] == p.h[p.l[27] as int],
        q.h[p.l[12] as int] == p.h[p.l[12] as int], q.h[p.l[13] as int] == p.h[p.l[13] as int],
        q.h[p.l[10] as int] == p.h[p.l[10] as int],
{
    hide(cells);
    let f = p.l[12] as int;
    assert(q.h[f] == p.h[f] && q.h[f+1] == p.h[f+1]);
    assert(q.h[p.l[27] as int] == p.h[p.l[27] as int]);
    assert(cross_saved(p,q));
    cross_retain(p,q,s);
    body_retain(p,q,s);
}

#[verifier::spinoff_prover]
proof fn walk_transfer(p: Plain, q: Plain, s: Seq<u8>, i: int, d: u64, op: WalkStep)
    requires walk_frame(p,s), walk_saved(p,q), walk_valid(p,s,i,d,op),
    ensures walk_valid(q,s,i,d,op),
{
    hide(cells);
    let v = p.h[p.l[10] as int];
    let f = p.l[12] as int;
    assert(q.h[p.l[10] as int] == v);
    assert(q.h[f] == p.h[f] && q.h[f+1] == p.h[f+1]);
    assert forall |j:int| 0 <= j < v.len() implies
        q.h[#[trigger] v[j] as int] == p.h[v[j] as int] by {
        assert(p.l[5] < v[j] < f);
    }
    assert forall |j:int| 0 <= j < p.h[f].len() implies
        q.h[#[trigger] p.h[f][j] as int] == p.h[p.h[f][j] as int] by {
        assert(p.l[5] < p.h[f][j] < f);
    }
    match op {
        WalkStep::Read(j) => { assert(q.h[v[j as int] as int] == p.h[v[j as int] as int]); },
        WalkStep::Binary(_) => {},
        WalkStep::Call(j,_) => {
            assert(q.h[p.h[f][j as int] as int] == p.h[p.h[f][j as int] as int]);
        },
    }
}

/// Before the next dispatch all three branches share the original cursor.
/// Name lookup uses contents, while the cursor still points to the token
/// at this occurrence, not the declaration with equal contents.
#[verifier::spinoff_prover]
proof fn walk_dispatch(p: Plain, s: Seq<u8>, i: int, op: WalkStep, pos: u64, token: u64)
    requires walk_frame(p,s), p.l[6] == 2*i, p.h.len()+5 <= u64::MAX,
        walk_valid(p,s,i,p.l[18],op), pos == native_spans(s,0)[i].0, token == p.l[5]+1+i,
    ensures p.h[token as int] == cells(entry_word(s,i)), token > 41,
        (match op {
            WalkStep::Read(j) => read_pair(p,pos,token) && p.h[token as int][0] != 62
                && first_at(p.h,p.l[10],token,j),
            WalkStep::Binary(k) => binary_input(p,s,i,k),
            WalkStep::Call(j,_) => function_word(p,pos,token)
                && indexed_at(p.h,p.l[12],token,j),
        }),
{
    hide(cells);
    let t = p.l[5] as int;
    assert(lex_pair(p.h,t,s,2*i,t+1+i,native_spans(s,0)[i]));
    let v = p.h[p.l[10] as int];
    let f = p.h[p.l[12] as int];
    cross_lookup(p,s);
    match op {
        WalkStep::Read(j) => {
            cross_word(p,s,i);
            assert forall |u:int| 0 <= u <= j implies held(p.h,#[trigger] v[u])
                && (p.h[v[u] as int] == p.h[token as int] <==> u == j) by {
                assert(t < v[u] < p.h.len());
            }
        },
        WalkStep::Binary(_) => {},
        WalkStep::Call(j,_) => {
            cross_word(p,s,i);
            assert forall |u:int| 0 <= u < v.len() implies held(p.h,#[trigger] v[u])
                && p.h[v[u] as int] != p.h[token as int] by {
                assert(t < v[u] < p.h.len());
            }
            assert forall |u:int| 0 <= u <= j implies held(p.h,#[trigger] f[u])
                && (p.h[f[u] as int] == p.h[token as int] <==> u == j) by {
                assert(t < f[u] < p.h.len());
            }
        },
    }
}
}

verus! {
/// Exact changes for a successful word. The first item in a segment is
/// charged at the same cursor as all subsequent items.
pub(super) struct WalkCost {
    pub height: u64,
    pub moves: nat,
    pub text: Seq<u64>,
    pub paid: int,
    pub used: int,
    pub handles: int,
}

pub(super) open spec fn walk_cost(s: Seq<u8>, i: int, d: u64, m: int, op: WalkStep) -> WalkCost {
    let pos = native_spans(s,0)[i].0 as u64;
    let diag = read_diag(pos).len();
    let height = walk_height(d,op);
    match op {
        WalkStep::Read(j) => WalkCost { height, moves:(293+17*j) as nat, text:read_text(d,j), paid:472+30*j,
            used:read_cells(pos,d,j) as int, handles:3 },
        WalkStep::Binary(k) => {
            let g = rule_give(k as int);
            let t = (d-2) as u64;
            WalkCost { height, moves:(422+17*(m+k)+25*g) as nat, text:binary_text(t,k), paid:30*(m+k)+688+34*g,
                used:diag+binary_cells(t,k), handles:4+g }
        },
        WalkStep::Call(j,a) => {
            let text = function_text(cells(entry_word(s,i)),(d-a) as u64,a);
            WalkCost { height, moves:(642+17*(m+j)+27*a) as nat, text, paid:1067+30*(m+j)+42*a, used:diag+5+text.len() as int, handles:3 }
        },
    }
}

pub(super) open spec fn walk_effect(p: Plain, q: Plain, c: WalkCost) -> bool {
    &&& q.l[18] == c.height && q.h[41] == p.h[41]+c.text
    &&& q.paid == p.paid+c.paid && q.used == p.used+c.used && q.h.len() == p.h.len()+c.handles
}

#[verifier::spinoff_prover]
proof fn walk_one(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>,
    i: int, op: WalkStep) -> (q: Plain)
    requires walk_code(fs,bytes,w), walk_frame(p,s), p.l[6] == 2*i, p.h.len()+5 <= u64::MAX,
        walk_valid(p,s,i,p.l[18],op),
    ensures p.leads(fs,bytes,Turn::Go(q)), walk_saved(p,q), walk_frame(q,s),
        q.l[6] == 2*(i+1), q.h.len() <= p.h.len()+5,
        p.run(fs,bytes,walk_cost(s,i,p.l[18],p.h[p.l[10] as int].len() as int,op).moves) == Turn::Go(q),
        walk_effect(p,q,walk_cost(s,i,p.l[18],p.h[p.l[10] as int].len() as int,op)),
{
    hide(Plain::run);
    hide(first_body_code);
    hide(read_head_code);
    hide(decimal_entry);
    hide(binary_code);
    hide(function_emit_code);
    hide(function_lookup_code);
    hide(binary_cells);
    hide(binary_text);
    hide(read_text);
    hide(read_cells);
    hide(function_text);
    hide(cells);
    hide(nt_helpers);
    hide(entries);
    let pos = native_spans(s,0)[i].0 as u64;
    let token = (p.l[5]+1+i) as u64;
    let name = cells(entry_word(s,i));
    let m = p.h[p.l[10] as int].len();
    walk_dispatch(p,s,i,op,pos,token);
    let q = match op {
        WalkStep::Read(j) => {
            let r = body_read(fs,bytes,p,pos,token,j);
            assert(p.run(fs,bytes,(293+17*j) as nat) == Turn::Go(r));
            r
        },
        WalkStep::Binary(k) => binary_item(fs,bytes,w,p,s,i,k),
        WalkStep::Call(j,a) => {
            let (k,r) = function_item(fs,bytes,w,p,pos,token);
            let f = p.h[p.l[12] as int];
            if k < j {
                assert(p.h[f[k as int] as int] == name && p.h[f[k as int] as int] != name);
            } else if k > j {
                assert(p.h[f[j as int] as int] == name && p.h[f[j as int] as int] != name);
            }
            assert(k == j);
            assert(p.run(fs,bytes,642+17*(m+(j as nat))+27*(a as nat)) == Turn::Go(r));
            r
        },
    };
    assert(walk_saved(p,q));
    walk_preserve(p,q,s);
    q
}
}

verus! {
pub(super) open spec fn walk_sum(s: Seq<u8>, i: int, d: u64, m: int, ops: Seq<WalkStep>) -> WalkCost
    decreases ops.len()
{
    if ops.len() == 0 {
        WalkCost { height:d, moves:0, text:seq![], paid:0, used:0, handles:0 }
    } else {
        let c = walk_cost(s,i,d,m,ops[0]);
        let rest = walk_sum(s,i+1,c.height,m,ops.drop_first());
        WalkCost { height:rest.height, moves:c.moves+rest.moves, text:c.text+rest.text, paid:c.paid+rest.paid,
            used:c.used+rest.used, handles:c.handles+rest.handles }
    }
}

#[verifier::spinoff_prover]
proof fn walk_suffix(p: Plain, q: Plain, s: Seq<u8>, i: int, d: u64, ops: Seq<WalkStep>)
    requires walk_frame(p,s), walk_saved(p,q), walk_plan(p,s,i,d,ops),
    ensures walk_plan(q,s,i,d,ops),
    decreases ops.len(),
{
    if ops.len() != 0 {
        walk_transfer(p,q,s,i,d,ops[0]);
        walk_suffix(p,q,s,i+1,walk_height(d,ops[0]),ops.drop_first());
    }
}

/// All selections refer to the initial tables. No intermediate execution
/// results are supplied to the induction, even for a later user call.
#[verifier::spinoff_prover]
pub(super) proof fn walk_segment(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, ops: Seq<WalkStep>) -> (r: Plain)
    requires walk_code(fs,bytes,w), walk_frame(p,s), p.l[6] == 2*i,
        p.h.len()+5*ops.len() <= u64::MAX, walk_plan(p,s,i,p.l[18],ops),
    ensures p.leads(fs,bytes,Turn::Go(r)), walk_saved(p,r), walk_frame(r,s),
        r.l[6] == 2*(i+ops.len()), r.h.len() <= p.h.len()+5*ops.len(),
        p.run(fs,bytes,walk_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops).moves) == Turn::Go(r),
        walk_effect(p,r,walk_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops)),
    decreases ops.len(),
{
    hide(binary_sites);
    hide(first_body_code);
    hide(nt_helpers);
    hide(read_head_code);
    hide(entries);
    hide(body_words);
    hide(named_at);
    hide(cells);
    if ops.len() == 0 {
        assert(p.run(fs,bytes,0) == Turn::Go(p));
        assert(ext_equal(p.h[41]+Seq::<u64>::empty(),p.h[41]));
        return p;
    }
    let m = p.h[p.l[10] as int].len() as int;
    let c = walk_cost(s,i,p.l[18],m,ops[0]);
    let tail = ops.drop_first();
    let q = walk_one(fs,bytes,w,p,s,i,ops[0]);
    assert(q.h[q.l[10] as int] == p.h[p.l[10] as int]);
    assert(q.l[18] == walk_height(p.l[18],ops[0])) by {
        match ops[0] {
            WalkStep::Read(_) => {},
            WalkStep::Binary(_) => {},
            WalkStep::Call(_,_) => {},
        }
    }
    walk_suffix(p,q,s,i+1,q.l[18],tail);
    let r = walk_segment(fs,bytes,w,q,s,i+1,tail);
    p.follow(fs,bytes,q,Turn::Go(r));
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 implies #[trigger] r.h[j] == p.h[j] by {
        assert(q.h[j] == p.h[j] && r.h[j] == q.h[j]);
    }
    let end = walk_sum(s,i+1,c.height,m,tail);
    p.chain(fs,bytes,c.moves,q,end.moves);
    assert(ext_equal((p.h[41]+c.text)+end.text,p.h[41]+(c.text+end.text)));
    r
}
}

verus! {
/// Only spellings in the original token stream. In particular, the two
/// calls spell the pending first name without reusing its handle.
pub(super) open spec fn between_source(s: Seq<u8>) -> bool {
    &&& 25 < native_spans(s,0).len()
    &&& entry_word(s,9) == seq![b'f',b'n'] && entry_word(s,10) == seq![b'b',b'e',b't',b'w',b'e',b'e',b'n']
    &&& entry_word(s,11) == seq![b'x'] && entry_word(s,12) == seq![b'l',b'o']
    &&& entry_word(s,13) == seq![b'h',b'i'] && entry_word(s,14) == seq![b'|']
    &&& entry_word(s,15) == seq![b':'] && entry_word(s,16) == entry_word(s,11)
    &&& entry_word(s,17) == entry_word(s,12) && entry_word(s,18) == seq![b'l',b't']
    &&& entry_word(s,19) == seq![b'n',b'o',b't'] && entry_word(s,20) == entry_word(s,13)
    &&& entry_word(s,21) == entry_word(s,11) && entry_word(s,22) == entry_word(s,18)
    &&& entry_word(s,23) == entry_word(s,19) && entry_word(s,24) == seq![b'm',b'e',b'e',b't']
    &&& entry_word(s,25) == seq![b';']
}

pub(super) open spec fn between_ops() -> Seq<WalkStep> {
    seq![WalkStep::Read(1), WalkStep::Binary(11), WalkStep::Call(0,1),
        WalkStep::Read(2), WalkStep::Read(0), WalkStep::Binary(11),
        WalkStep::Call(0,1), WalkStep::Binary(7)]
}

/// Unlike a table miss, a hit need only exclude earlier candidates.
/// For the three machine-only names their lengths suffice here.
#[verifier::spinoff_prover]
proof fn between_rule(k: int)
    requires 0 <= k < 15,
    ensures ({
        let w = rule_name(k);
        &&& w.len() > 1 && w.len() != 7 && (w.len() == 3 ==> w[0] != b'n')
        &&& w != seq![b'l',b'o'] && w != seq![b'h',b'i']
        &&& (k <= 11 ==> (w == seq![b'l',b't'] <==> k == 11))
        &&& (k <= 7 ==> (w == seq![b'm',b'e',b'e',b't'] <==> k == 7))
    }),
{
    if k >= 12 { return; }
    rule_width(k);
    let w = rule_name(k);
    if k == 11 { assert(w[1] == b't'); }
    if k < 7 { assert(w[0] != b'm' || w[1] != b'e'); }
}

#[verifier::spinoff_prover]
proof fn between_identifier(w: Seq<u8>)
    requires w == seq![b'b',b'e',b't',b'w',b'e',b'e',b'n'] || w == seq![b'x'] || w == seq![b'l',b'o'] || w == seq![b'h',b'i'] || w == seq![b'n',b'o',b't'],
    ensures cross_identifier(cells(w)),
{
    assert forall |j:int| 0 <= j < w.len() implies 97 <= (#[trigger] w[j]) <= 122 by {
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5 || j == 6);
    }
    assert forall |k:int| 0 <= k < 15 implies cells(w) != cells(#[trigger] rule_name(k)) by {
        between_rule(k);
        super::number_progress::cells_same(w,rule_name(k));
    }
    assert forall |k:int| 0 <= k < syntax_words().len()
        implies cells(w) != cells(#[trigger] syntax_words()[k]) by {
        let t = syntax_words()[k];
        assert(w.len() != t.len() || w[0] != t[0]);
        super::number_progress::cells_same(w,t);
    }
}

/// The old lists are still empty. The pending name, unlike a list
/// entry, must be compared separately to the new declaration.
#[verifier::spinoff_prover]
pub(super) proof fn between_head(p: Plain, s: Seq<u8>)
    requires first_pending(p,s), cross_input(p,s,8), between_source(s),
    ensures cross_source(p,s,9,3,3), start_kind(s,9,3,3,Some(0)),
        25 < native_spans(s,0).len(), entry_word(s,25) == seq![b';'],
{
    hide(cross_input);
    hide(entry_word);
    hide(cross_identifier);
    let name = entry_word(s,10);
    between_identifier(name);
    assert(cells(name).len() == 7);
    assert(cells(seq![b't',b'e',b'x',b't']).len() == 4);
    assert(cells(seq![b'l',b'a',b'u',b'n',b'c',b'h']).len() == 6);
    assert(p.h[p.l[8] as int].len() == 3);
    assert(signature_name(cells(name)));
    assert(p.h[p.l[8] as int] != cells(name));
    assert forall |j:int| 0 <= j < 3 implies cross_identifier(#[trigger] cross_var(s,9,j,3))
        && (forall |u:int| 0 <= u < j ==> #[trigger] cross_var(s,9,u,3) != cross_var(s,9,j,3)) by {
        let a = entry_word(s,11+j);
        assert(j == 0 || j == 1 || j == 2);
        between_identifier(a);
        assert forall |u:int| 0 <= u < j implies #[trigger] cross_var(s,9,u,3) != cross_var(s,9,j,3) by {
            assert(entry_word(s,11+u)[0] != a[0]);
            super::number_progress::cells_same(entry_word(s,11+u),a);
        }
    }
}

/// Names here denote contents, never handle equality. For instance the
/// variable table contains the *declaration* occurrence of x.
spec fn between_tables(r: Plain) -> bool {
    let v = r.h[r.l[10] as int];
    let f = r.h[r.l[12] as int];
    &&& v.len() == 3 && r.h[v[0] as int] == cells(seq![b'x'])
    &&& r.h[v[1] as int] == cells(seq![b'l',b'o']) && r.h[v[2] as int] == cells(seq![b'h',b'i'])
    &&& f.len() == 1 && r.h[f[0] as int] == cells(seq![b'n',b'o',b't'])
    &&& r.h[r.l[13] as int][0] == 1
}

#[verifier::spinoff_prover]
proof fn between_bindings(p: Plain, r: Plain, s: Seq<u8>)
    requires first_pending(p,s), between_source(s), cross_tables(r,s), cross_saved(p,r),
        r.h[r.l[10] as int] == entry_names(p.l[5],9,3,3),
        r.h[p.l[12] as int] == p.h[p.l[12] as int].push(p.l[8]),
        r.h[p.l[12]+1] == p.h[p.l[12]+1].push(p.l[9]),
    ensures between_tables(r),
{
    hide(entries);
    hide(named_at);
    hide(cells);
    let t = p.l[5] as int;
    let v = r.h[r.l[10] as int];
    assert(v[0] == t+12 && v[1] == t+13 && v[2] == t+14);
    assert(lex_pair(r.h,t,s,22,t+12,native_spans(s,0)[11]));
    assert(lex_pair(r.h,t,s,24,t+13,native_spans(s,0)[12]));
    assert(lex_pair(r.h,t,s,26,t+14,native_spans(s,0)[13]));
    assert(r.h[t+2] == p.h[t+2]);
    assert(ext_equal(seq![110u8,111,116],seq![b'n',b'o',b't']));
}

/// The source identifiers and primitive spellings select exactly these
/// slots. The variable search always precedes the two operator searches.
#[verifier::spinoff_prover]
proof fn between_move(r: Plain, s: Seq<u8>, i: int, d: u64, op: WalkStep)
    requires between_tables(r), 0 <= i < native_spans(s,0).len(), d <= 3,
        match op {
            WalkStep::Read(j) => (j == 0 && entry_word(s,i) == seq![b'x'])
                || (j == 1 && entry_word(s,i) == seq![b'l',b'o'])
                || (j == 2 && entry_word(s,i) == seq![b'h',b'i']),
            WalkStep::Binary(k) => d >= 2 && ((k == 11 && entry_word(s,i) == seq![b'l',b't'])
                || (k == 7 && entry_word(s,i) == seq![b'm',b'e',b'e',b't'])),
            WalkStep::Call(j,a) => j == 0 && a == 1 && d >= 1 && entry_word(s,i) == seq![b'n',b'o',b't'],
        },
    ensures walk_valid(r,s,i,d,op),
{
    hide(entry_word);
    hide(cross_identifier);
    let v = r.h[r.l[10] as int];
    let w = entry_word(s,i);
    let lim = match op {
        WalkStep::Read(j) => j as int,
        _ => v.len() as int,
    };
    assert forall |u:int| 0 <= u < lim implies r.h[#[trigger] v[u] as int] != cells(w) by {
        assert(u == 0 || u == 1 || u == 2);
        super::number_progress::cells_same(seq![b'x'],w);
        super::number_progress::cells_same(seq![b'l',b'o'],w);
        super::number_progress::cells_same(seq![b'h',b'i'],w);
    }
    match op {
        WalkStep::Read(_) | WalkStep::Call(_,_) => { between_identifier(w); },
        WalkStep::Binary(k) => {
            between_rule(k as int);
            assert forall |u:int| 0 <= u < k implies #[trigger] rule_name(u) != w by {
                between_rule(u);
            }
            assert forall |u:int| 0 <= u < syntax_words().len()
                implies #[trigger] syntax_words()[u] != w by {
                assert(syntax_words()[u].len() != w.len() || syntax_words()[u][0] != w[0]);
            }
        },
    }
}

/// The start iteration consumed word 16 (x). Derive the remaining
/// eight choices before applying the step theorem to any of them.
#[verifier::spinoff_prover]
pub(super) proof fn between_plan(p: Plain, r: Plain, s: Seq<u8>)
    requires first_pending(p,s), between_source(s), cross_tables(r,s), cross_saved(p,r),
        r.h[r.l[10] as int] == entry_names(p.l[5],9,3,3),
        r.h[p.l[12] as int] == p.h[p.l[12] as int].push(p.l[8]),
        r.h[p.l[12]+1] == p.h[p.l[12]+1].push(p.l[9]),
    ensures walk_plan(r,s,17,1,between_ops()), between_ops().len() == 8,
{
    hide(cross_tables);
    hide(cross_saved);
    hide(first_pending);
    hide(between_tables);
    hide(entry_word);
    hide(walk_valid);
    between_bindings(p,r,s);
    between_move(r,s,17,1,WalkStep::Read(1));
    between_move(r,s,18,2,WalkStep::Binary(11));
    between_move(r,s,19,1,WalkStep::Call(0,1));
    between_move(r,s,20,1,WalkStep::Read(2));
    between_move(r,s,21,2,WalkStep::Read(0));
    between_move(r,s,22,3,WalkStep::Binary(11));
    between_move(r,s,23,2,WalkStep::Call(0,1));
    between_move(r,s,24,2,WalkStep::Binary(7));
    reveal_with_fuel(walk_plan,9);
}
}

verus! {
/// The final word is checked in the original source and fetched at the
/// actual final cursor. In particular, a semicolon in a later function
/// cannot serve as the delimiter here.
#[verifier::spinoff_prover]
pub(super) proof fn walk_finish(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, ops: Seq<WalkStep>) -> (r: Plain)
    requires walk_code(fs,bytes,w), walk_frame(p,s), p.l[6] == 2*i, p.h[p.l[27] as int].len() == 0,
        p.h.len()+5*ops.len()+2 <= u64::MAX, walk_plan(p,s,i,p.l[18],ops),
        i+ops.len() < native_spans(s,0).len(), entry_word(s,i+ops.len()) == seq![b';'],
        walk_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops).height == 1,
    ensures p.leads(fs,bytes,Turn::Go(r)), walk_saved(p,r), cross_input(r,s,i+ops.len()), cross_ok(r),
        p.run(fs,bytes,walk_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops).moves) == Turn::Go(r),
        walk_effect(p,r,walk_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops)),
        r.h[p.l[12] as int] == p.h[p.l[12] as int], r.h[p.l[13] as int] == p.h[p.l[13] as int],
{
    hide(walk_sum);
    hide(walk_plan);
    hide(walk_code);
    hide(cells);
    hide(entries);
    hide(named_at);
    let r = walk_segment(fs,bytes,w,p,s,i,ops);
    pending_end(p,r,s,i+ops.len());
    r
}

/// Evaluate only the finite meter and stack expressions. Byte strings
/// and source offsets remain those of the original words.
#[verifier::spinoff_prover]
proof fn walk_between_cost(s: Seq<u8>)
    ensures walk_sum(s,17,1,3,between_ops()).height == 1,
        walk_sum(s,17,1,3,between_ops()).moves == 4357,
        walk_sum(s,17,1,3,between_ops()).paid == 7210,
        walk_sum(s,17,1,3,between_ops()).handles == 30,
{
    hide(cells);
    hide(binary_text);
    hide(function_text);
    hide(read_text);
    hide(read_cells);
    hide(read_diag);
    hide(binary_cells);
    hide(entry_word);
    hide(native_spans);
    reveal_with_fuel(walk_sum,10);
}
}

verus! {
/// Derive the costs of the declaration from the actual original word
/// lengths and the table after publishing the first function.
#[verifier::spinoff_prover]
proof fn walk_header_cost(b: Plain, c: Plain, s: Seq<u8>)
    requires entry_source(b,s,9,3,3), between_source(s), b.h[b.l[12] as int].len() == 1,
        entry_allocated(b,c,9,native_spans(s,0)[9].0 as u64),
    ensures ({
        let name = (b.l[5]+11) as u64;
        let vars = entry_names(b.l[5],9,3,3);
        &&& entry_distance(b,name) == 1068 && entry_moves(c,vars,3) == 2290
        &&& c.paid == b.paid+1819 && signature_fee(cells(entry_word(s,10))) == 43
        &&& parameter_ticks(c,vars,3) == 3568
    }),
{
    hide(valid_identifier);
    hide(absent);
    let t = b.l[5] as int;
    let vars = entry_names(b.l[5],9,3,3);
    let spans = native_spans(s,0);
    assert forall |j:int| 10 <= j <= 13 implies
        c.h[t+1+j] == cells(#[trigger] entry_word(s,j)) && b.h[t+1+j] == c.h[t+1+j] by {
        assert(lex_pair(b.h,t,s,2*j,t+1+j,spans[j]));
    }
    assert(c.h[t+11].len() == 7 && c.h[t+12].len() == 1);
    assert(c.h[t+13].len() == 2 && c.h[t+14].len() == 2);
    assert(cells(signature_row()).len() == 5);
    assert(vars[0] == t+12 && vars[1] == t+13 && vars[2] == t+14);
    reveal_with_fuel(parameter_bytes,4);
    reveal_with_fuel(parameter_pairs,4);
    assert(parameter_bytes(c.h,vars,3) == 5);
    assert(parameter_pairs(3) == 3);
}

pub(super) open spec fn walk_header_text(s: Seq<u8>) -> Seq<u64> {
    seq![115u64,48,125,10]+signature_text(cells(entry_word(s,10)))+numbered_output(3,0)+read_text(0,0)
}

#[verifier::spinoff_prover]
proof fn walk_between_start(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>) -> (r: Plain)
    requires cross_code(fs,bytes), start_code(fs,bytes,w), cross_input(p,s,8), cross_ok(p),
        first_pending(p,s), between_source(s), p.h.len()+30 <= u64::MAX,
    ensures p.run(fs,bytes,3879) == Turn::Go(r), walk_frame(r,s), r.l[6] == 34, r.l[18] == 1,
        cross_saved(p,r), r.rest == p.rest, r.l[8] == p.l[5]+11, r.l[9] == 3,
        r.h[p.l[12] as int] == p.h[p.l[12] as int].push(p.l[8]),
        r.h[p.l[12]+1] == p.h[p.l[12]+1].push(p.l[9]),
        r.h[r.l[10] as int] == entry_names(p.l[5],9,3,3), r.h[r.l[27] as int].len() == 0,
        r.paid == p.paid+6568, r.h.len() <= p.h.len()+30,
        r.used <= p.used+400,
        r.h[41] == p.h[41]+walk_header_text(s),
{
    hide(cross_code);
    hide(start_code);
    hide(Plain::run);
    hide(entry_allocated);
    hide(entry_distance);
    hide(entry_moves);
    hide(parameter_ticks);
    hide(lex_pair);
    hide(named_at);
    hide(entries);
    hide(cells);
    hide(signature_text);
    hide(numbered_output);
    hide(read_text);
    hide(between_source);
    hide(entry_source);
    between_head(p,s);
    let (b,c,d,r) = cross_iteration(fs,bytes,w,p,s,8,3,3,Some(0));
    walk_header_cost(b,c,s);
    predicate_header_units(b,c,s);
    predicate_diag(native_spans(s,0)[8].0 as u64);
    assert(r.used <= p.used+400);
    assert(p.run(fs,bytes,3586) == Turn::Go(d));
    assert(d.run(fs,bytes,293) == Turn::Go(r));
    p.chain(fs,bytes,3586,d,293);
    assert(r.l[14] < r.l[10]);
    assert(ext_equal(r.h[41],p.h[41]+walk_header_text(s)));
    r
}
}

verus! {
/// From the end of not to the end of between. All lookups in the
/// remaining eight words use the tables produced by the first crossing.
#[verifier::spinoff_prover]
pub(super) proof fn walk_between_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>) -> (pair: (Plain,Plain))
    requires cross_code(fs,bytes), start_code(fs,bytes,w), walk_code(fs,bytes,w),
        cross_input(p,s,8), cross_ok(p), first_pending(p,s), between_source(s),
        p.h.len()+72 <= u64::MAX,
    ensures ({
        let r = pair.0;
        let q = pair.1;
        let f = p.l[12] as int;
        &&& p.run(fs,bytes,3879) == Turn::Go(r) && p.run(fs,bytes,8236) == Turn::Go(q)
        &&& r.run(fs,bytes,4357) == Turn::Go(q) && walk_saved(r,q)
        &&& r.h[41] == p.h[41]+walk_header_text(s)
        &&& walk_effect(r,q,walk_sum(s,17,1,3,between_ops()))
        &&& r.paid == p.paid+6568 && q.paid == p.paid+13778 && q.h.len() == r.h.len()+30
        &&& q.used <= p.used+1200
        &&& q.h.len() <= p.h.len()+60 && q.rest == p.rest && cross_saved(p,q)
        &&& cross_input(q,s,25) && cross_ok(q) && q.l[8] == p.l[5]+11 && q.l[9] == 3
        &&& q.h[f] == seq![p.l[8]] && q.h[f+1] == seq![1u64]
    }),
{
    hide(cross_code);
    hide(start_code);
    hide(walk_code);
    hide(Plain::run);
    hide(cells);
    hide(entries);
    hide(named_at);
    hide(body_words);
    hide(walk_sum);
    hide(walk_plan);
    hide(walk_header_text);
    hide(between_ops);
    let r = walk_between_start(fs,bytes,w,p,s);
    let f = p.l[12] as int;
    assert(ext_equal(r.h[f],seq![p.l[8]]));
    assert(ext_equal(r.h[f+1],seq![1u64]));
    between_plan(p,r,s);
    walk_between_cost(s);
    predicate_body_units(s);
    assert(r.h[r.l[10] as int].len() == 3);
    let q = walk_finish(fs,bytes,w,r,s,17,between_ops());
    p.chain(fs,bytes,3879,r,4357);
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 && j != f && j != f+1
        implies #[trigger] q.h[j] == p.h[j] by {
        assert(q.h[j] == r.h[j] && r.h[j] == p.h[j]);
    }
    (r,q)
}

/// Continue by registering the original declaration occurrence of between,
/// not any of the equal spellings elsewhere. If the source stops here the
/// actual caller is restored. Otherwise word 26 is still unread.
#[verifier::spinoff_prover]
pub(super) proof fn walk_between(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>, locals: Seq<u64>, rest: Frames) -> (out: (Plain,Plain,Plain))
    requires cross_code(fs,bytes), start_code(fs,bytes,w), walk_code(fs,bytes,w),
        cross_input(p,s,8), cross_ok(p), first_pending(p,s), between_source(s),
        p.h.len()+72 <= u64::MAX,
        native_spans(s,0).len() == 26 ==> p.rest == (Frames::Above {
            id:28, pc:41, x:Words::Empty, l:locals, rest:Box::new(rest) }),
    ensures ({
        let q = out.0;
        let b = out.1;
        let r = out.2;
        let f = p.l[12] as int;
        &&& p.run(fs,bytes,8236) == Turn::Go(q) && p.run(fs,bytes,8458) == Turn::Go(b)
        &&& q.h[41] == (p.h[41]+walk_header_text(s))+walk_sum(s,17,1,3,between_ops()).text
        &&& q.l[8] == p.l[5]+11 && q.l[9] == 3 && cross_input(q,s,25) && cross_ok(q)
        &&& cross_written(q,b,s,25) && b.l[6] == 52 && b.rest == p.rest
        &&& r.h[f] == seq![(p.l[5]+2) as u64,(p.l[5]+11) as u64] && r.h[f+1] == seq![1u64,3]
        &&& r.h[41] == q.h[41]+seq![115u64,48,125,10] && r.h.len() <= p.h.len()+62
        &&& b.paid == p.paid+14150
        &&& r.used <= p.used+1252
        &&& if 26 < native_spans(s,0).len() {
            &&& p.run(fs,bytes,8464) == Turn::Go(r)
            &&& r == (Plain { pc:17, paid:p.paid+14161, ..b })
        } else {
            &&& p.run(fs,bytes,8467) == Turn::Go(r)
            &&& r == (Plain { id:28, pc:42, depth:3, paid:p.paid+14162,
                x:Words::Put(0,Box::new(Words::Empty)), l:locals, rest, ..b })
        }
    }),
{
    hide(cross_code);
    hide(start_code);
    hide(walk_code);
    hide(Plain::run);
    hide(cells);
    hide(entries);
    hide(named_at);
    hide(body_words);
    hide(walk_sum);
    hide(walk_header_text);
    hide(between_ops);
    hide(between_source);
    let (a,q) = walk_between_body(fs,bytes,w,p,s);
    let (b,r) = cross_boundary(fs,bytes,q,s,25,locals,rest);
    predicate_diag(native_spans(s,0)[25].0 as u64);
    let f = p.l[12] as int;
    p.chain(fs,bytes,8236,q,222);
    if 26 < native_spans(s,0).len() {
        p.chain(fs,bytes,8236,q,228);
    } else {
        p.chain(fs,bytes,8236,q,231);
    }
    assert(ext_equal(b.h[f],seq![(p.l[5]+2) as u64,(p.l[5]+11) as u64]));
    assert(ext_equal(b.h[f+1],seq![1u64,3]));
    (q,b,r)
}
}

verus! {
/// LF from the wrapper, then the two complete predicate lines. The
/// suffix of the machine's source is not a part of this equality.
pub(super) open spec fn predicate_prefix(s: Seq<u8>) -> bool {
    s.len() >= 77 && s.take(77) ==
        "\nfn not a | : a 0 eq ;\nfn between x lo hi | : x lo lt not hi x lt not meet ;\n".spec_bytes()
}

#[verifier::spinoff_prover]
proof fn predicate_bytes(s: Seq<u8>)
    requires predicate_prefix(s),
    ensures s.len() >= 77, first_read_prefix(s), equality_prefix(s), next_declaration(s),
        s[22] == 10, s[25] == 32,
        s.subrange(26,48) == seq![98u8,101,116,119,101,101,110,32,120,32,108,111,32,
            104,105,32,124,32,58,32,120,32],
        s.subrange(48,77) == seq![108u8,111,32,108,116,32,110,111,116,32,104,105,32,120,32,
            108,116,32,110,111,116,32,109,101,101,116,32,59,10],
{
    let text = "\nfn not a | : a 0 eq ;\nfn between x lo hi | : x lo lt not hi x lt not meet ;\n";
    reveal_strlit("\nfn not a | : a 0 eq ;\nfn between x lo hi | : x lo lt not hi x lt not meet ;\n");
    assert(vstd::string::is_ascii(text));
    vstd::string::is_ascii_spec_bytes(text);
    assert forall |j:int| 0 <= j < 77 implies #[trigger] s[j] == text@[j] as u8 by {
        assert(text.spec_bytes()[j] == s.take(77)[j]);
    }
    assert(ext_equal(s.take(8),seq![10u8,102,110,32,110,111,116,32]));
    assert(ext_equal(s.subrange(8,14),seq![97u8,32,124,32,58,32]));
    assert(ext_equal(s.subrange(26,48),seq![98u8,101,116,119,101,101,110,32,120,32,108,111,32,
        104,105,32,124,32,58,32,120,32]));
    assert(ext_equal(s.subrange(48,77),seq![108u8,111,32,108,116,32,110,111,116,32,104,105,32,
        120,32,108,116,32,110,111,116,32,109,101,101,116,32,59,10]));
}

/// Exactly i words have been consumed before this separator. The rest
/// is the actual scanner's result on the unchanged source at offset k.
spec fn predicate_cursor(s: Seq<u8>, i: int, k: int) -> bool {
    let v = native_spans(s,0);
    0 <= i <= v.len() && v.skip(i) == native_spans(s,k)
}

#[verifier::spinoff_prover]
proof fn predicate_next(s: Seq<u8>, i: int, a: int, b: int)
    requires row_alphabet(s), predicate_cursor(s,i,a-1), 0 < a < b < s.len(),
        whitespace(s[a-1] as u64), whitespace(s[b] as u64), s[a] != b'#',
        forall |j:int| a <= j < b ==> 33 <= (#[trigger] s[j]) <= 126,
    ensures predicate_cursor(s,i+1,b), i < native_spans(s,0).len(),
        native_spans(s,0)[i] == (a,b), entry_word(s,i) == s.subrange(a,b),
{
    lex_extent(s,a);
    let j = lex_end(s,a);
    if j < b { assert(33 <= s[j] <= 126); }
    if j > b { assert(33 <= s[b] <= 126); }
    assert(j == b);
    reveal_with_fuel(native_spans,2);
    let v = native_spans(s,0);
    assert(v.skip(i) == seq![(a,b)] + native_spans(s,b));
    assert(i < v.len());
    assert(v[i] == v.skip(i)[0]);
    assert forall |k:int| 0 <= k < native_spans(s,b).len() implies
        #[trigger] v.skip(i+1)[k] == native_spans(s,b)[k] by {
        assert(v.skip(i)[k+1] == v[i+1+k]);
    }
    assert(ext_equal(v.skip(i+1),native_spans(s,b)));
}

#[verifier::spinoff_prover]
proof fn predicate_declaration(s: Seq<u8>)
    requires row_alphabet(s), predicate_prefix(s),
    ensures first_read_prefix(s), equality_prefix(s), next_declaration(s),
        predicate_cursor(s,17,47), entry_word(s,9) == seq![b'f',b'n'],
        entry_word(s,10) == seq![b'b',b'e',b't',b'w',b'e',b'e',b'n'],
        entry_word(s,11) == seq![b'x'], entry_word(s,12) == seq![b'l',b'o'],
        entry_word(s,13) == seq![b'h',b'i'], entry_word(s,14) == seq![b'|'],
        entry_word(s,15) == seq![b':'], entry_word(s,16) == entry_word(s,11),
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_prefix);
    predicate_bytes(s);
    body_head_spans(s);
    assert(predicate_cursor(s,6,15)) by {
        let v = native_spans(s,0);
        assert(ext_equal(v.skip(6),native_spans(s,15)));
    }
    predicate_next(s,6,16,17);
    predicate_next(s,7,18,20);
    predicate_next(s,8,21,22);
    predicate_next(s,9,23,25);
    predicate_next(s,10,26,33);
    predicate_next(s,11,34,35);
    predicate_next(s,12,36,38);
    predicate_next(s,13,39,41);
    predicate_next(s,14,42,43);
    predicate_next(s,15,44,45);
    predicate_next(s,16,46,47);
    assert(ext_equal(s.subrange(23,25),seq![b'f',b'n']));
    assert(ext_equal(s.subrange(26,33),seq![b'b',b'e',b't',b'w',b'e',b'e',b'n']));
    assert(ext_equal(s.subrange(34,35),seq![b'x']));
    assert(ext_equal(s.subrange(36,38),seq![b'l',b'o']));
    assert(ext_equal(s.subrange(39,41),seq![b'h',b'i']));
    assert(ext_equal(s.subrange(42,43),seq![b'|']));
    assert(ext_equal(s.subrange(44,45),seq![b':']));
    assert(ext_equal(s.subrange(46,47),seq![b'x']));
}

#[verifier::spinoff_prover]
pub(super) proof fn predicate_words(s: Seq<u8>)
    requires row_alphabet(s), predicate_prefix(s),
    ensures first_read_prefix(s), equality_prefix(s), next_declaration(s), between_source(s), native_spans(s,0).skip(26) == native_spans(s,76),
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_prefix);
    hide(predicate_cursor);
    predicate_bytes(s);
    predicate_declaration(s);
    predicate_next(s,17,48,50);
    predicate_next(s,18,51,53);
    predicate_next(s,19,54,57);
    predicate_next(s,20,58,60);
    predicate_next(s,21,61,62);
    predicate_next(s,22,63,65);
    predicate_next(s,23,66,69);
    predicate_next(s,24,70,74);
    predicate_next(s,25,75,76);
    assert(native_spans(s,0).skip(26) == native_spans(s,76)) by { reveal(predicate_cursor); }
    assert(ext_equal(s.subrange(48,50),entry_word(s,12)));
    assert(ext_equal(s.subrange(51,53),seq![b'l',b't']));
    assert(ext_equal(s.subrange(54,57),seq![b'n',b'o',b't']));
    assert(ext_equal(s.subrange(58,60),entry_word(s,13)));
    assert(ext_equal(s.subrange(61,62),entry_word(s,11)));
    assert(ext_equal(s.subrange(63,65),entry_word(s,18)));
    assert(ext_equal(s.subrange(66,69),entry_word(s,19)));
    assert(ext_equal(s.subrange(70,74),seq![b'm',b'e',b'e',b't']));
    assert(ext_equal(s.subrange(75,76),seq![b';']));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn predicate_diag(pos: u64)
    ensures read_diag(pos).len() <= 43,
{
    crate::business_bounds::decimal_word(pos);
}

#[verifier::spinoff_prover]
proof fn predicate_header_units(b: Plain, c: Plain, s: Seq<u8>)
    requires between_source(s), entry_allocated(b,c,9,native_spans(s,0)[9].0 as u64),
    ensures c.used <= b.used+45, signature_used(cells(entry_word(s,10))) == 29,
        numbered_output(3,0).len() <= 48,
{
    hide(native_spans);
    predicate_diag(native_spans(s,0)[9].0 as u64);
    assert(cells(entry_word(s,10)).len() == 7);
    assert(cells(signature_row()).len() == 5);
    reveal_with_fuel(numbered_text,4);
}

#[verifier::spinoff_prover]
proof fn predicate_binary_units(k: u64, d: u64)
    requires k == 7 || k == 11, d <= 1,
    ensures binary_cells(d,k) <= 70,
{
    crate::audit_rules::rule_width(k as int);
    assert(rule_expr(k as int).len() <= 25);
}

#[verifier::spinoff_prover]
proof fn predicate_calls(s: Seq<u8>)
    requires between_source(s),
    ensures function_text(cells(entry_word(s,19)),0,1).len() == 17,
        function_text(cells(entry_word(s,23)),1,1).len() == 17,
{
    hide(entry_word);
    hide(native_spans);
    reveal_with_fuel(function_native_args,2);
}

/// Bound the fresh cells, including diagnostics on successful words.
/// The positions need not be replaced by sample offsets.
#[verifier::spinoff_prover]
proof fn predicate_body_units(s: Seq<u8>)
    requires between_source(s),
    ensures walk_sum(s,17,1,3,between_ops()).used <= 800,
{
    hide(native_spans);
    hide(entry_word);
    hide(binary_cells);
    hide(read_diag);
    hide(read_cells);
    hide(binary_text);
    hide(read_text);
    hide(cells);
    hide(function_text);
    hide(between_source);
    predicate_calls(s);
    let v = native_spans(s,0);
    read_space(v[17].0 as u64,1,1);
    read_space(v[20].0 as u64,1,2);
    read_space(v[21].0 as u64,2,0);
    predicate_diag(v[18].0 as u64);
    predicate_diag(v[19].0 as u64);
    predicate_diag(v[22].0 as u64);
    predicate_diag(v[23].0 as u64);
    predicate_diag(v[24].0 as u64);
    predicate_binary_units(11,0);
    predicate_binary_units(11,1);
    predicate_binary_units(7,0);
    reveal_with_fuel(walk_sum,10);
}
}

verus! {
/// This is an observation about the bytes of the actual Text operand.
/// Neither token positions nor a parse result are supplied by the caller.
pub(super) open spec fn predicate_column(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& 18 < fs.len() && fs[18].code@.len() > 0
    &&& match fs[18].code@[0].kind {
        Kind::Text { start, end } => start <= end <= bytes.len()
            && predicate_prefix(bytes.subrange(start as int,end as int)),
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn predicate_from_text(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>)
    requires machine_code(fs,bytes,source,wrapper,header),
        predicate_column(fs,bytes) || (first_read_prefix(source+wrapper) && equality_prefix(source+wrapper)),
        row_alphabet(source+wrapper),
    ensures first_read_prefix(source+wrapper), equality_prefix(source+wrapper),
        predicate_column(fs,bytes) ==> next_declaration(source+wrapper) && between_source(source+wrapper),
{
    hide(first_read_prefix);
    hide(equality_prefix);
    hide(next_declaration);
    hide(between_source);
    hide(row_alphabet);
    hide(arithmetic_code);
    hide(native_tail_code);
    if !predicate_column(fs,bytes) { return; }
    assert(predicate_prefix(source)) by {
        match fs[18].code@[0].kind {
            Kind::Text { start,end } => {
                assert(source == bytes.subrange(start as int,end as int));
            },
            _ => {},
        }
    }
    assert(ext_equal((source+wrapper).take(77),source.take(77)));
    predicate_words(source+wrapper);
}

pub(super) open spec fn predicate_result(fs: Seq<Function>, bytes: Seq<u8>, m: Machine,
    p: Plain, s: Seq<u8>, n: nat, q: Plain, b: Plain, r: Plain) -> bool {
    let f = p.l[12] as int;
    let more = 26 < native_spans(s,0).len();
    let steps = if more {8464nat} else {8467nat};
    &&& p.run(fs,bytes,8236) == Turn::Go(q) && p.run(fs,bytes,8458) == Turn::Go(b)
    &&& q.h[41] == (p.h[41]+walk_header_text(s))+walk_sum(s,17,1,3,between_ops()).text
    &&& q.l[8] == p.l[5]+11 && q.l[9] == 3 && cross_input(q,s,25) && cross_ok(q)
    &&& cross_written(q,b,s,25) && b.l[6] == 52 && b.rest == p.rest
    &&& r.h[f] == seq![(p.l[5]+2) as u64,(p.l[5]+11) as u64] && r.h[f+1] == seq![1u64,3]
    &&& r.h[41] == q.h[41]+seq![115u64,48,125,10] && r.h.len() <= p.h.len()+62
    &&& r.used <= p.used+1252 && within(500_000_000,r)
    &&& (if more {
        r == (Plain { pc:17, paid:p.paid+14161, ..b })
    } else {
        match p.rest {
            Frames::Above { l, rest, .. } =>
                r == (Plain { id:28, pc:42, depth:3, paid:p.paid+14162,
                    x:Words::Put(0,Box::new(Words::Empty)), l, rest:*rest, ..b }),
            Frames::Bottom => false,
        }
    })
    &&& p.run(fs,bytes,steps) == Turn::Go(r)
    &&& surely(fs,bytes,500_000_000,m,n+steps,Turn::Go(r))
    &&& exists |z:Plain| poised(fs,500_000_000,m,z)
        && #[trigger] z.run(fs,bytes,n) == Turn::Go(p)
        && z.run(fs,bytes,n+steps) == Turn::Go(r)
}

pub(super) open spec fn predicate_run(fs: Seq<Function>, bytes: Seq<u8>, m: Machine,
    p: Plain, s: Seq<u8>, n: nat) -> bool {
    exists |q:Plain,b:Plain,r:Plain| #[trigger] predicate_result(fs,bytes,m,p,s,n,q,b,r)
}

/// Carry the endpoint to the real host relation at the original quota.
/// Both branches use the exact same suspended caller and initial witness.
#[verifier::spinoff_prover]
proof fn predicate_link(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Machine,
    z: Plain, a: Plain, p: Plain, s: Seq<u8>, table: Seq<u8>, n: nat)
    requires poised(fs,500_000_000,m,z), z.run(fs,bytes,n) == Turn::Go(p),
        comparison(a,p,s,table), table.len() == GENESIS_BYTES, carried_layout(p),
        cross_code(fs,bytes), start_code(fs,bytes,w), walk_code(fs,bytes,w),
        cross_input(p,s,8), cross_ok(p), first_pending(p,s), between_source(s),
    ensures predicate_run(fs,bytes,m,p,s,n),
{
    hide(Plain::run);
    hide(poised);
    hide(surely);
    hide(cross_code);
    hide(start_code);
    hide(walk_code);
    hide(cross_input);
    hide(cross_ok);
    hide(cross_written);
    hide(walk_sum);
    hide(walk_header_text);
    hide(between_ops);
    hide(between_source);
    hide(first_pending);
    hide(native_spans);
    hide(body_tables);
    hide(entries);
    hide(binary_text);
    let (l,rest) = match p.rest {
        Frames::Above { l, rest, .. } => (l,*rest),
        Frames::Bottom => { assert(false); (seq![],Frames::Bottom) },
    };
    let (q,b,r) = walk_between(fs,bytes,w,p,s,l,rest);
    let steps = if 26 < native_spans(s,0).len() {8464nat} else {8467nat};
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,r));
    assert(p.run(fs,bytes,steps) == Turn::Go(r));
    z.chain(fs,bytes,n,p,steps);
    carry(fs,bytes,500_000_000,m,z,Turn::Go(r),n+steps);
    assert(predicate_result(fs,bytes,m,p,s,n,q,b,r));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn predicate_after(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, text: Seq<u8>,
    table: Seq<u8>, m: Machine, z: Plain, a: Plain, p: Plain, n: nat)
    requires comparison(a,p,text,table), first_pending(p,text), carried_layout(p), named_at(p.h,7,names()),
        read_head_code(fs,bytes), first_body_code(fs,bytes), nt_helpers(fs),
        row_alphabet(text), first_read_prefix(text), equality_prefix(text),
        table.len() == GENESIS_BYTES, poised(fs,500_000_000,m,z), z.run(fs,bytes,n) == Turn::Go(p),
    ensures cross_input(p,text,8), cross_ok(p),
        semi_code(fs,bytes) && register_code(fs) ==> cross_code(fs,bytes),
        next_declaration(text) && semi_code(fs,bytes) && register_code(fs)
            ==> published_first(fs,bytes,text,table,m,a,p,n),
        between_source(text) && semi_code(fs,bytes) && register_code(fs)
            && start_code(fs,bytes,w) && walk_code(fs,bytes,w) ==> predicate_run(fs,bytes,m,p,text,n),
{
    hide(Plain::run);
    hide(poised);
    hide(comparison);
    hide(first_pending);
    hide(carried_layout);
    hide(named_at);
    hide(read_head_code);
    hide(first_body_code);
    hide(nt_helpers);
    hide(row_alphabet);
    hide(first_read_prefix);
    hide(equality_prefix);
    hide(next_declaration);
    hide(between_source);
    hide(cross_input);
    hide(cross_ok);
    hide(cross_code);
    hide(semi_code);
    hide(register_code);
    hide(start_code);
    hide(walk_code);
    hide(published_first);
    hide(predicate_run);
    cross_initial(fs,bytes,a,p,text,table);
    if semi_code(fs,bytes) && register_code(fs) {
        if next_declaration(text) {
            ordinary_semicolon(fs,bytes,text,table,m,z,a,p,n);
        }
        if between_source(text) && start_code(fs,bytes,w) && walk_code(fs,bytes,w) {
            predicate_link(fs,bytes,w,m,z,a,p,text,table,n);
        }
    }
}
}

verus! {
/// The '>' belongs to the source token, but not to the key looked up
/// in the local table. The declaration and the use have separate handles.
pub(super) open spec fn placed_key(s: Seq<u8>, i: int) -> Seq<u64> {
    let span = native_spans(s,0)[i];
    cells(s.subrange(span.0+1,span.1))
}

pub(super) open spec fn placed_target(p: Plain, s: Seq<u8>, i: int, j: u64) -> bool {
    &&& 0 <= i < native_spans(s,0).len() && s.len() <= u64::MAX
    &&& s[native_spans(s,0)[i].0] == b'>'
    &&& slot_result(p.h,p.l[10],placed_key(s,i),j as int)
}

pub(super) open spec fn placed_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    body_scan_code(fs) && read_head_code(fs,bytes) && assign_key_code(fs)
        && assign_emit_code(fs,bytes) && nt_helpers(fs)
}

pub(super) open spec fn placed_cost(s: Seq<u8>, i: int, d: u64, j: u64) -> WalkCost {
    let t = (d-1) as u64;
    WalkCost { moves:(300+17*j) as nat, paid:486+30*j, height:t, handles:3,
        used:read_diag(native_spans(s,0)[i].0 as u64).len() as int+placed_key(s,i).len()
            +6+decimal(j).len()+decimal(t).len(),
        text:assign_text(j,t) }
}

/// A key which is absent has index equal to the table length, even
/// when there is no value on the stack. The empty-stack error is later.
#[verifier::spinoff_prover]
pub(super) proof fn placed_item(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    s: Seq<u8>, i: int, j: u64) -> (q: Plain)
    requires placed_code(fs,bytes), walk_frame(p,s), p.l[6] == 2*i,
        p.h.len()+3 <= u64::MAX, placed_target(p,s,i,j),
    ensures ({
        let d = p.h.len() as u64;
        let cost = placed_cost(s,i,p.l[18],j);
        &&& q.l[15] == p.l[5]+1+i && q.l[20] == j && q.h[q.l[23] as int] == placed_key(s,i)
        &&& q.l[6] == 2*(i+1) && walk_saved(p,q)
        &&& (if j == p.h[p.l[10] as int].len() {
            &&& branch_error(fs,bytes,p,(239+17*j) as nat,d,q)
            &&& q.pc == 458 && q.paid == p.paid+400+30*j && q.h[41] == p.h[41]
        } else if p.l[18] == 0 {
            &&& branch_error(fs,bytes,p,(251+17*j) as nat,d,q)
            &&& q.pc == 415 && q.paid == p.paid+421+30*j && q.h[41] == p.h[41]
        } else {
            &&& p.run(fs,bytes,cost.moves) == Turn::Go(q) && walk_frame(q,s)
            &&& walk_effect(p,q,cost) && q.h.len() == p.h.len()+3
        })
    }),
{
    hide(Plain::run);
    hide(branch_error);
    hide(body_scan_code);
    hide(read_head_code);
    hide(assign_key_code);
    hide(assign_emit_code);
    hide(nt_helpers);
    hide(read_diag);
    hide(assign_text);
    hide(cells);
    hide(decimal);
    let t = p.l[5] as int;
    let span = native_spans(s,0)[i];
    let pos = span.0 as u64;
    let token = (t+1+i) as u64;
    assert(lex_pair(p.h,t,s,2*i,t+1+i,span));
    assign_from_tables(p,s,i,pos,token);
    let (k,q) = assign_item(fs,bytes,p,pos,token);
    let keys = p.h[p.l[10] as int];
    let key = placed_key(s,i);
    if k < j {
        assert(p.h[keys[k as int] as int] == key && p.h[keys[k as int] as int] != key);
    } else if j < k {
        assert(p.h[keys[j as int] as int] == key && p.h[keys[j as int] as int] != key);
    }
    assert(k == j);
    assert(walk_saved(p,q));
    if j < keys.len() && p.l[18] != 0 {
        walk_preserve(p,q,s);
    }
    q
}
}

verus! {
#[verifier::spinoff_prover]
proof fn placed_transfer(p: Plain, q: Plain, s: Seq<u8>, i: int, j: u64)
    requires walk_frame(p,s), walk_saved(p,q), placed_target(p,s,i,j),
    ensures placed_target(q,s,i,j), q.h[q.l[10] as int] == p.h[p.l[10] as int],
{
    hide(placed_key);
    let v = p.h[p.l[10] as int];
    assert(q.h[q.l[10] as int] == v);
    assert forall |k:int| 0 <= k < v.len() implies
        q.h[#[trigger] v[k] as int] == p.h[v[k] as int] by {
        assert(p.l[5] < v[k] < p.l[12]);
    }
    if j < v.len() {
        assert(q.h[v[j as int] as int] == p.h[v[j as int] as int]);
    }
}

pub(super) open spec fn placed_plan(p: Plain, s: Seq<u8>, i: int,
    left: Seq<WalkStep>, j: u64, right: Seq<WalkStep>) -> bool {
    let m = p.h[p.l[10] as int].len() as int;
    let at = i+left.len();
    let last = at+1+right.len();
    let a = walk_sum(s,i,p.l[18],m,left);
    let b = placed_cost(s,at,a.height,j);
    &&& walk_plan(p,s,i,p.l[18],left) && a.height > 0
    &&& placed_target(p,s,at,j) && j < m
    &&& walk_plan(p,s,at+1,b.height,right)
    &&& walk_sum(s,at+1,b.height,m,right).height == 1
    &&& last < native_spans(s,0).len() && entry_word(s,last) == seq![b';']
}

/// A description entirely in terms of the initial table and token stream.
/// Both sides may have any length, including zero.
#[verifier::spinoff_prover]
pub(super) proof fn placed_finish(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, left: Seq<WalkStep>, j: u64, right: Seq<WalkStep>)
    -> (out: (Plain, Plain, Plain))
    requires walk_code(fs,bytes,w), placed_code(fs,bytes), walk_frame(p,s), p.l[6] == 2*i,
        p.h[p.l[27] as int].len() == 0, p.h.len()+5*(left.len()+right.len())+5 <= u64::MAX,
        placed_plan(p,s,i,left,j,right),
    ensures ({
        let (x,y,r) = out;
        let m = p.h[p.l[10] as int].len() as int;
        let at = i+left.len();
        let a = walk_sum(s,i,p.l[18],m,left);
        let b = placed_cost(s,at,a.height,j);
        let c = walk_sum(s,at+1,b.height,m,right);
        &&& p.run(fs,bytes,a.moves) == Turn::Go(x) && x.l[6] == 2*at
        &&& p.run(fs,bytes,a.moves+b.moves) == Turn::Go(y)
        &&& y.l[15] == p.l[5]+1+at && y.l[20] == j && y.l[6] == 2*(at+1)
        &&& y.h[y.l[23] as int] == placed_key(s,at)
        &&& p.run(fs,bytes,a.moves+b.moves+c.moves) == Turn::Go(r)
        &&& cross_input(r,s,at+1+right.len()) && cross_ok(r) && walk_saved(p,r)
        &&& r.h[41] == ((p.h[41]+a.text)+b.text)+c.text
        &&& r.paid == p.paid+a.paid+b.paid+c.paid && r.used == p.used+a.used+b.used+c.used
        &&& r.h.len() == p.h.len()+a.handles+b.handles+c.handles
        &&& r.h[p.l[10] as int] == p.h[p.l[10] as int]
        &&& r.h[p.l[12] as int] == p.h[p.l[12] as int] && r.h[p.l[13] as int] == p.h[p.l[13] as int]
    }),
{
    hide(Plain::run);
    hide(Plain::leads);
    hide(placed_code);
    hide(walk_code);
    hide(walk_plan);
    hide(walk_sum);
    hide(placed_cost);
    hide(placed_key);
    hide(placed_target);
    hide(branch_error);
    hide(cross_input);
    hide(cross_ok);
    hide(entries);
    hide(cells);
    hide(body_words);
    hide(named_at);
    let m = p.h[p.l[10] as int].len() as int;
    let at = i+left.len();
    let a = walk_sum(s,i,p.l[18],m,left);
    let b = placed_cost(s,at,a.height,j);
    let c = walk_sum(s,at+1,b.height,m,right);
    let x = walk_segment(fs,bytes,w,p,s,i,left);
    placed_transfer(p,x,s,at,j);
    let y = placed_item(fs,bytes,x,s,at,j);
    p.chain(fs,bytes,a.moves,x,b.moves);
    assert(y.h[y.l[10] as int] == p.h[p.l[10] as int]);
    assert(y.h[y.l[27] as int] == p.h[p.l[27] as int]);
    walk_suffix(p,x,s,at+1,b.height,right);
    walk_suffix(x,y,s,at+1,b.height,right);
    let r = walk_finish(fs,bytes,w,y,s,at+1,right);
    p.chain(fs,bytes,a.moves+b.moves,y,c.moves);
    assert forall |k:int| 0 <= k < p.h.len() && k != 41 implies #[trigger] r.h[k] == p.h[k] by {
        assert(x.h[k] == p.h[k] && y.h[k] == x.h[k] && r.h[k] == y.h[k]);
    }
    (x,y,r)
}
}

verus! {
/// The slots for parameters precede the slots for locals. The separator
/// takes a token position without taking a slot.
pub(super) open spec fn swap_slot(k: int) -> Seq<u8> {
    if k == 0 {
        seq![b'w',b'o',b'r',b'd']
    } else if k == 1 {
        seq![b's',b'h',b'i',b'f',b't']
    } else if k == 2 {
        seq![b'm',b'a',b's',b'k']
    } else {
        seq![b'd',b'e',b'l',b't',b'a']
    }
}

spec fn swap_names(p: Plain) -> bool {
    let v = p.h[p.l[10] as int];
    &&& v.len() == 4
    &&& forall |k:int| 0 <= k < 4 ==> p.h[#[trigger] v[k] as int] == cells(swap_slot(k))
}

pub(super) open spec fn swap_source(s: Seq<u8>) -> bool {
    &&& s.len() <= u64::MAX && 49 < native_spans(s,0).len()
    &&& entry_word(s,26) == seq![b'f',b'n']
    &&& entry_word(s,27) == seq![b'm',b'_',b's',b'w',b'a',b'p']
    &&& entry_word(s,28) == swap_slot(0) && entry_word(s,29) == swap_slot(1)
    &&& entry_word(s,30) == swap_slot(2) && entry_word(s,31) == seq![b'|']
    &&& entry_word(s,32) == swap_slot(3) && entry_word(s,33) == seq![b':']
    &&& entry_word(s,34) == swap_slot(0) && entry_word(s,35) == swap_slot(0)
    &&& entry_word(s,36) == swap_slot(1) && entry_word(s,37) == seq![b's',b'h',b'r']
    &&& entry_word(s,38) == seq![b'x',b'o',b'r'] && entry_word(s,39) == swap_slot(2)
    &&& entry_word(s,40) == seq![b'm',b'e',b'e',b't']
    &&& entry_word(s,41) == seq![b'>',b'd',b'e',b'l',b't',b'a']
    &&& entry_word(s,42) == swap_slot(0) && entry_word(s,43) == swap_slot(3)
    &&& entry_word(s,44) == entry_word(s,38) && entry_word(s,45) == swap_slot(3)
    &&& entry_word(s,46) == swap_slot(1) && entry_word(s,47) == seq![b's',b'h',b'l']
    &&& entry_word(s,48) == entry_word(s,38) && entry_word(s,49) == seq![b';']
}

pub(super) open spec fn swap_left() -> Seq<WalkStep> {
    seq![WalkStep::Read(0),WalkStep::Read(0),WalkStep::Read(1),WalkStep::Binary(6),
        WalkStep::Binary(9),WalkStep::Read(2),WalkStep::Binary(7)]
}

pub(super) open spec fn swap_right() -> Seq<WalkStep> {
    seq![WalkStep::Read(0),WalkStep::Read(3),WalkStep::Binary(9),WalkStep::Read(3),
        WalkStep::Read(1),WalkStep::Binary(5),WalkStep::Binary(9)]
}

#[verifier::spinoff_prover]
proof fn swap_assign(p: Plain, s: Seq<u8>)
    requires walk_frame(p,s), swap_source(s), p.h[p.l[10] as int] == entry_names(p.l[5],26,4,3),
    ensures swap_names(p), placed_target(p,s,41,3), placed_key(s,41) == cells(swap_slot(3)),
{
    hide(cells);
    hide(entries);
    hide(named_at);
    hide(native_spans);
    let t = p.l[5] as int;
    let v = p.h[p.l[10] as int];
    assert forall |k:int| 0 <= k < 4 implies p.h[#[trigger] v[k] as int] == cells(swap_slot(k)) by {
        let i = 28+k+if k < 3 {0int} else {1int};
        assert(k == 0 || k == 1 || k == 2 || k == 3);
        assert(v[k] == t+1+i);
        assert(lex_pair(p.h,t,s,2*i,t+1+i,native_spans(s,0)[i]));
        assert(entry_word(s,i) == swap_slot(k));
    }
    let span = native_spans(s,0)[41];
    assert(lex_pair(p.h,t,s,82,t+42,span));
    assert(s[span.0] == b'>');
    assert(ext_equal(s.subrange(span.0+1,span.1),swap_slot(3))) by {
        assert(ext_equal(s.subrange(span.0+1,span.1),entry_word(s,41).drop_first()));
    }
    assert forall |k:int| 0 <= k < 3 implies p.h[#[trigger] v[k] as int] != placed_key(s,41) by {
        assert(swap_slot(k)[0] != swap_slot(3)[0]);
        super::number_progress::cells_same(swap_slot(k),swap_slot(3));
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn swap_identifier(j: u64)
    requires j < 4,
    ensures cross_identifier(cells(swap_slot(j as int))),
{
    let w = swap_slot(j as int);
    assert(j == 0 || j == 1 || j == 2 || j == 3);
    assert forall |k:int| 0 <= k < w.len() implies 97 <= (#[trigger] w[k]) <= 122 by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4);
    }
    assert forall |k:int| 0 <= k < 15 implies cells(w) != cells(#[trigger] rule_name(k)) by {
        if k < 12 { rule_width(k); }
        let t = rule_name(k);
        assert(w.len() != t.len() || w[0] != t[0] || w[1] != t[1]);
        super::number_progress::cells_same(w,t);
    }
    assert forall |k:int| 0 <= k < syntax_words().len()
        implies cells(w) != cells(#[trigger] syntax_words()[k]) by {
        let t = syntax_words()[k];
        assert(w.len() != t.len() || w[0] != t[0]);
        super::number_progress::cells_same(w,t);
    }
}

#[verifier::spinoff_prover]
proof fn swap_move(p: Plain, s: Seq<u8>, i: int, d: u64, op: WalkStep)
    requires swap_names(p), 0 <= i < native_spans(s,0).len(), d <= 3,
        match op {
            WalkStep::Read(j) => j < 4 && entry_word(s,i) == swap_slot(j as int),
            WalkStep::Binary(k) => d >= 2 && (
                (k == 5 && entry_word(s,i) == seq![b's',b'h',b'l'])
                || (k == 6 && entry_word(s,i) == seq![b's',b'h',b'r'])
                || (k == 7 && entry_word(s,i) == seq![b'm',b'e',b'e',b't'])
                || (k == 9 && entry_word(s,i) == seq![b'x',b'o',b'r'])),
            _ => false,
        },
    ensures walk_valid(p,s,i,d,op),
{
    hide(entry_word);
    hide(cross_identifier);
    let v = p.h[p.l[10] as int];
    let w = entry_word(s,i);
    let lim = match op {
        WalkStep::Read(j) => j as int,
        _ => v.len() as int,
    };
    assert forall |u:int| 0 <= u < lim implies p.h[#[trigger] v[u] as int] != cells(w) by {
        assert(u == 0 || u == 1 || u == 2 || u == 3);
        assert(swap_slot(u).len() != w.len() || swap_slot(u)[0] != w[0] || swap_slot(u)[1] != w[1]);
        super::number_progress::cells_same(swap_slot(u),w);
    }
    match op {
        WalkStep::Read(j) => {
            swap_identifier(j);
            assert(p.h[v[j as int] as int] == cells(w));
        },
        WalkStep::Binary(k) => {
            rule_width(k as int);
            assert forall |u:int| 0 <= u < k implies #[trigger] rule_name(u) != w by {
                rule_width(u);
                if k == 7 { assert(rule_name(u)[0] != b'm' || rule_name(u)[1] != b'e'); }
            }
            assert forall |u:int| 0 <= u < syntax_words().len()
                implies #[trigger] syntax_words()[u] != w by {
                assert(syntax_words()[u].len() != w.len() || syntax_words()[u][0] != w[0]);
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn swap_fees(s: Seq<u8>)
    ensures ({
        let a = walk_sum(s,34,0,4,swap_left());
        let b = placed_cost(s,41,1,3);
        let c = walk_sum(s,42,0,4,swap_right());
        &&& a.height == 1 && a.moves == 3142 && a.paid == 5164 && a.handles == 27
        &&& b.height == 0 && b.moves == 351 && b.paid == 576 && b.handles == 3
        &&& c.height == 1 && c.moves == 3227 && c.paid == 5314 && c.handles == 27
    }),
{
    hide(cells);
    hide(binary_text);
    hide(read_text);
    hide(read_cells);
    hide(read_diag);
    hide(binary_cells);
    hide(entry_word);
    hide(native_spans);
    hide(placed_key);
    hide(assign_text);
    reveal_with_fuel(walk_sum,8);
}

#[verifier::spinoff_prover]
proof fn swap_plan(p: Plain, s: Seq<u8>)
    requires walk_frame(p,s), swap_source(s), p.h[p.l[10] as int] == entry_names(p.l[5],26,4,3),
        p.l[18] == 0,
    ensures placed_plan(p,s,34,swap_left(),3,swap_right()),
{
    hide(walk_frame);
    hide(swap_names);
    hide(entry_word);
    hide(walk_valid);
    hide(walk_sum);
    hide(placed_cost);
    hide(placed_target);
    swap_assign(p,s);
    swap_fees(s);
    swap_move(p,s,34,0,WalkStep::Read(0));
    swap_move(p,s,35,1,WalkStep::Read(0));
    swap_move(p,s,36,2,WalkStep::Read(1));
    swap_move(p,s,37,3,WalkStep::Binary(6));
    swap_move(p,s,38,2,WalkStep::Binary(9));
    swap_move(p,s,39,1,WalkStep::Read(2));
    swap_move(p,s,40,2,WalkStep::Binary(7));
    swap_move(p,s,42,0,WalkStep::Read(0));
    swap_move(p,s,43,1,WalkStep::Read(3));
    swap_move(p,s,44,2,WalkStep::Binary(9));
    swap_move(p,s,45,1,WalkStep::Read(3));
    swap_move(p,s,46,2,WalkStep::Read(1));
    swap_move(p,s,47,3,WalkStep::Binary(5));
    swap_move(p,s,48,2,WalkStep::Binary(9));
    reveal_with_fuel(walk_plan,8);
}
}

verus! {
/// Start at the body of the third declaration. Four slots participate
/// in lookup, but only three are parameters when the name is registered.
#[verifier::spinoff_prover]
pub(super) proof fn swap_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>) -> (out: (Plain, Plain, Plain))
    requires walk_code(fs,bytes,w), placed_code(fs,bytes), walk_frame(p,s), swap_source(s),
        p.l[6] == 68, p.l[18] == 0, p.l[8] == p.l[5]+28, p.l[9] == 3,
        p.h[p.l[10] as int] == entry_names(p.l[5],26,4,3),
        p.h[p.l[27] as int].len() == 0, p.h.len()+75 <= u64::MAX,
    ensures ({
        let (x,y,r) = out;
        let a = walk_sum(s,34,0,4,swap_left());
        let b = placed_cost(s,41,1,3);
        let c = walk_sum(s,42,0,4,swap_right());
        &&& p.run(fs,bytes,3142) == Turn::Go(x) && x.l[6] == 82
        &&& p.run(fs,bytes,3493) == Turn::Go(y) && y.l[6] == 84
        &&& y.l[15] == p.l[5]+42 && y.l[20] == 3
        &&& y.h[y.l[23] as int] == cells(swap_slot(3))
        &&& p.run(fs,bytes,6720) == Turn::Go(r) && walk_saved(p,r)
        &&& r.l[8] == p.l[5]+28 && r.l[9] == 3 && cross_input(r,s,49) && cross_ok(r)
        &&& r.h[41] == ((p.h[41]+a.text)+assign_text(3,0))+c.text
        &&& r.paid == p.paid+11054 && r.h.len() == p.h.len()+57
        &&& r.used == p.used+a.used+b.used+c.used
    }),
{
    hide(walk_code);
    hide(placed_code);
    hide(walk_frame);
    hide(walk_sum);
    hide(placed_plan);
    hide(placed_key);
    hide(cross_input);
    hide(cross_ok);
    hide(swap_source);
    hide(Plain::run);
    hide(cells);
    hide(read_diag);
    hide(assign_text);
    swap_plan(p,s);
    swap_assign(p,s);
    swap_fees(s);
    placed_finish(fs,bytes,w,p,s,34,swap_left(),3,swap_right())
}
}

verus! {
/// The underscore belongs to the body of the name. The first byte
/// must independently satisfy the lower-case test.
#[verifier::spinoff_prover]
proof fn third_identifier(w: Seq<u8>)
    requires w == seq![b'm',b'_',b's',b'w',b'a',b'p'],
    ensures cross_identifier(cells(w)), signature_name(cells(w)),
{
    assert forall |j:int| 0 <= j < w.len() implies
        97 <= (#[trigger] w[j]) <= 122 || w[j] == 95 by {
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5);
    }
    let launch = seq![b'l',b'a',b'u',b'n',b'c',b'h'];
    assert(w[0] != launch[0]);
    super::number_progress::cells_same(w,launch);
    assert forall |k:int| 0 <= k < 15 implies cells(w) != cells(#[trigger] rule_name(k)) by {
        if k < 12 { rule_width(k); }
        let t = rule_name(k);
        assert(w.len() != t.len() || w[0] != t[0]);
        super::number_progress::cells_same(w,t);
    }
    assert forall |k:int| 0 <= k < syntax_words().len()
        implies cells(w) != cells(#[trigger] syntax_words()[k]) by {
        let t = syntax_words()[k];
        assert(w.len() != t.len() || w[0] != t[0]);
        super::number_progress::cells_same(w,t);
    }
}

/// Check both names in the order visible at the second semicolon.
/// Only the first old name is present in the lookup table at that point.
#[verifier::spinoff_prover]
proof fn third_source(p: Plain, q: Plain, s: Seq<u8>)
    requires first_pending(p,s), between_source(s), swap_source(s),
        cross_input(q,s,25), cross_saved(p,q), q.l[8] == p.l[5]+11,
        q.h[p.l[12] as int] == seq![p.l[8]],
    ensures cross_source(q,s,26,4,3),
{
    hide(cross_identifier);
    hide(entries);
    hide(named_at);
    let t = p.l[5] as int;
    let name = entry_word(s,27);
    third_identifier(name);
    assert(lex_pair(q.h,t,s,20,t+11,native_spans(s,0)[10]));
    assert(q.h[t+11] == cells(entry_word(s,10)));
    assert(q.h[t+2] == p.h[t+2]);
    assert(q.h[t+2].len() == 3 && q.h[t+11].len() == 7 && cells(name).len() == 6);
    let old = q.h[q.l[12] as int];
    assert forall |k:int| 0 <= k < old.len() implies q.h[#[trigger] old[k] as int] != cells(name) by {
        assert(k == 0 && old[k] == t+2);
    }
    assert forall |j:int| 0 <= j < 4 implies cross_identifier(#[trigger] cross_var(s,26,j,3))
        && (forall |u:int| 0 <= u < j ==> #[trigger] cross_var(s,26,u,3) != cross_var(s,26,j,3)) by {
        assert(j == 0 || j == 1 || j == 2 || j == 3);
        swap_identifier(j as u64);
        assert(cross_var(s,26,j,3) == cells(swap_slot(j)));
        assert forall |u:int| 0 <= u < j implies #[trigger] cross_var(s,26,u,3) != cross_var(s,26,j,3) by {
            assert(u == 0 || u == 1 || u == 2);
            assert(cross_var(s,26,u,3) == cells(swap_slot(u)));
            assert(swap_slot(u)[0] != swap_slot(j)[0]);
            super::number_progress::cells_same(swap_slot(u),swap_slot(j));
        }
    }
}

#[verifier::spinoff_prover]
proof fn third_cost(b: Plain, c: Plain, s: Seq<u8>)
    requires entry_source(b,s,26,4,3), swap_source(s), b.h[b.l[12] as int].len() == 2,
        entry_allocated(b,c,26,native_spans(s,0)[26].0 as u64),
    ensures ({
        let name = (b.l[5]+28) as u64;
        let vars = entry_names(b.l[5],26,4,3);
        &&& entry_distance(b,name) == 1015 && entry_moves(c,vars,3) == 3851
        &&& c.paid == b.paid+1730 && signature_fee(cells(entry_word(s,27))) == 43
        &&& parameter_ticks(c,vars,4) == 6166
        &&& b.h[name as int] == cells(entry_word(s,27))
        &&& !signature_is_row(cells(entry_word(s,27)))
    }),
{
    hide(valid_identifier);
    hide(absent);
    let t = b.l[5] as int;
    let vars = entry_names(b.l[5],26,4,3);
    let spans = native_spans(s,0);
    assert forall |j:int| 27 <= j <= 32 implies
        c.h[t+1+j] == cells(#[trigger] entry_word(s,j)) && b.h[t+1+j] == c.h[t+1+j] by {
        assert(lex_pair(b.h,t,s,2*j,t+1+j,spans[j]));
    }
    assert(c.h[t+28].len() == 6 && c.h[t+29].len() == 4);
    assert(c.h[t+30].len() == 5 && c.h[t+31].len() == 4 && c.h[t+33].len() == 5);
    assert(cells(signature_row()).len() == 5);
    assert(vars[0] == t+29 && vars[1] == t+30 && vars[2] == t+31 && vars[3] == t+33);
    reveal_with_fuel(parameter_bytes,5);
    reveal_with_fuel(parameter_pairs,5);
    assert(parameter_bytes(c.h,vars,4) == 18);
    assert(parameter_pairs(4) == 6);
}

#[verifier::spinoff_prover]
proof fn third_units(b: Plain, c: Plain, s: Seq<u8>)
    requires swap_source(s), entry_allocated(b,c,26,native_spans(s,0)[26].0 as u64),
    ensures c.used <= b.used+45, signature_used(cells(entry_word(s,27))) == 28,
        numbered_output(3,1).len() == 58,
{
    hide(native_spans);
    predicate_diag(native_spans(s,0)[26].0 as u64);
    assert(cells(entry_word(s,27)).len() == 6);
    assert(cells(signature_row()).len() == 5);
    reveal_with_fuel(numbered_text,5);
    reveal_with_fuel(local_values_text,2);
}
}

verus! {
/// Stop at the colon, before reading either of the two consecutive
/// occurrences of word. They have equal spellings but different handles.
pub(super) open spec fn third_frame(r: Plain, d: Plain, s: Seq<u8>) -> bool {
    &&& walk_frame(d,s) && d.l[6] == 68 && d.l[18] == 0
    &&& d.l[8] == r.l[5]+28 && d.l[9] == 3 && d.rest == r.rest
    &&& d.h[d.l[10] as int] == entry_names(r.l[5],26,4,3)
    &&& d.h[d.l[27] as int].len() == 0
    &&& cross_slots(r,d) && native_kept(r,d)
    &&& d.h[41] == r.h[41]+signature_text(cells(entry_word(s,27)))+numbered_output(3,1)
    &&& d.h.len() == r.h.len()+28 && d.used <= r.used+200 && d.paid == r.paid+8278
}

#[verifier::spinoff_prover]
proof fn third_declare(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, r: Plain, s: Seq<u8>) -> (d: Plain)
    requires entry_code(fs,bytes,w), entry_source(r,s,26,4,3), cross_tables(r,s), swap_source(s),
        r.h[r.l[12] as int].len() == 2, r.h.len()+32 <= u64::MAX,
    ensures r.run(fs,bytes,4866) == Turn::Go(d), third_frame(r,d,s),
{
    hide(Plain::run);
    hide(entry_code);
    hide(entry_source);
    hide(entry_allocated);
    hide(entry_moves);
    hide(entry_distance);
    hide(parameter_ticks);
    hide(signature_fee);
    hide(signature_used);
    hide(signature_is_row);
    hide(signature_text);
    hide(numbered_output);
    hide(entries);
    hide(named_at);
    hide(lex_pair);
    hide(cells);
    hide(swap_source);
    hide(entry_word);
    let (c,d) = entry_body(fs,bytes,w,r,s,26,4,3);
    third_cost(r,c,s);
    third_units(r,c,s);
    assert(d.h.len() == r.h.len()+28);
    start_frame_at(r,d,s,26,4,3);
    let f = r.l[12] as int;
    assert(d.h[f] == r.h[f] && d.h[f+1] == r.h[f+1]);
    assert(cross_saved(r,d));
    cross_retain(r,d,s);
    assert(d.l[14] < d.l[10]);
    assert(walk_frame(d,s));
    d
}

/// Reuse the uniquely determined state at 8236 steps. No extra
/// execution or charge is introduced by projecting the old table.
#[verifier::spinoff_prover]
proof fn third_before(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>,
    q: Plain, b: Plain, r: Plain)
    requires cross_code(fs,bytes), start_code(fs,bytes,w), walk_code(fs,bytes,w),
        cross_input(p,s,8), cross_ok(p), first_pending(p,s), between_source(s), swap_source(s),
        p.h.len()+94 <= u64::MAX, p.run(fs,bytes,8236) == Turn::Go(q),
        cross_written(q,b,s,25), r == (Plain {pc:17,paid:p.paid+14161,..b}),
    ensures entry_source(r,s,26,4,3), cross_tables(r,s), cross_slots(p,r),
        r.h[r.l[12] as int].len() == 2, r.rest == p.rest, q.paid == p.paid+13778,
{
    hide(Plain::run);
    hide(cross_code);
    hide(start_code);
    hide(walk_code);
    hide(cross_input);
    hide(cross_tables);
    hide(cross_source);
    hide(cross_ok);
    hide(swap_source);
    hide(between_source);
    hide(entry_source);
    hide(first_pending);
    hide(walk_effect);
    hide(walk_sum);
    let (_,u) = walk_between_body(fs,bytes,w,p,s);
    assert(u == q);
    third_source(p,q,s);
    cross_entry(q,b,r,s,25,4,3);
}
}

verus! {
#[verifier::spinoff_prover]
proof fn third_binary(k: u64, t: u64)
    requires 5 <= k <= 7 || k == 9, t <= 1,
    ensures binary_cells(t,k) <= 80,
{
    rule_width(k as int);
    assert(rule_expr(k as int).len() <= 40);
}

#[verifier::spinoff_prover]
proof fn third_left(s: Seq<u8>)
    requires swap_source(s),
    ensures walk_sum(s,34,0,4,swap_left()).used <= 617,
{
    hide(native_spans);
    hide(entry_word);
    hide(binary_cells);
    hide(read_diag);
    hide(read_cells);
    hide(binary_text);
    hide(read_text);
    hide(cells);
    hide(swap_source);
    let v = native_spans(s,0);
    read_space(v[34].0 as u64,0,0);
    read_space(v[35].0 as u64,1,0);
    read_space(v[36].0 as u64,2,1);
    read_space(v[39].0 as u64,1,2);
    predicate_diag(v[37].0 as u64);
    predicate_diag(v[38].0 as u64);
    predicate_diag(v[40].0 as u64);
    third_binary(6,1);
    third_binary(9,0);
    third_binary(7,0);
    reveal_with_fuel(walk_sum,8);
}

#[verifier::spinoff_prover]
proof fn third_right(s: Seq<u8>)
    requires swap_source(s),
    ensures walk_sum(s,42,0,4,swap_right()).used <= 617,
{
    hide(native_spans);
    hide(entry_word);
    hide(binary_cells);
    hide(read_diag);
    hide(read_cells);
    hide(binary_text);
    hide(read_text);
    hide(cells);
    hide(swap_source);
    let v = native_spans(s,0);
    read_space(v[42].0 as u64,0,0);
    read_space(v[43].0 as u64,1,3);
    read_space(v[45].0 as u64,1,3);
    read_space(v[46].0 as u64,2,1);
    predicate_diag(v[44].0 as u64);
    predicate_diag(v[47].0 as u64);
    predicate_diag(v[48].0 as u64);
    third_binary(9,0);
    third_binary(5,1);
    reveal_with_fuel(walk_sum,8);
}

#[verifier::spinoff_prover]
proof fn third_assignment(p: Plain, s: Seq<u8>)
    requires swap_source(s), walk_frame(p,s), p.h[p.l[10] as int] == entry_names(p.l[5],26,4,3),
    ensures placed_cost(s,41,1,3).used <= 56,
{
    hide(placed_key);
    hide(native_spans);
    hide(walk_frame);
    hide(swap_source);
    swap_assign(p,s);
    predicate_diag(native_spans(s,0)[41].0 as u64);
    assert(placed_key(s,41).len() == 5);
}
}

verus! {
/// The cursor at 68 precedes both reads. The stored key is the
/// fourth local, whereas only three names belong to the signature.
pub(super) open spec fn third_segment(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, s: Seq<u8>,
    d: Plain, x: Plain, y: Plain, e: Plain) -> bool {
    let f = r.l[12] as int;
    let left = walk_sum(s,34,0,4,swap_left());
    let right = walk_sum(s,42,0,4,swap_right());
    &&& r.run(fs,bytes,4866) == Turn::Go(d) && third_frame(r,d,s)
    &&& r.run(fs,bytes,8008) == Turn::Go(x) && x.l[6] == 82
    &&& r.run(fs,bytes,8359) == Turn::Go(y) && y.l[6] == 84
    &&& y.l[15] == r.l[5]+42 && y.l[20] == 3 && y.h[y.l[23] as int] == cells(swap_slot(3))
    &&& r.run(fs,bytes,11586) == Turn::Go(e) && cross_input(e,s,49) && cross_ok(e)
    &&& cross_slots(r,e) && native_kept(r,e) && e.rest == r.rest
    &&& e.h[f] == r.h[f] && e.h[f+1] == r.h[f+1]
    &&& e.l[8] == r.l[5]+28 && e.l[9] == 3
    &&& e.h[41] == ((d.h[41]+left.text)+assign_text(3,0))+right.text
    &&& e.paid == r.paid+19332 && e.used <= r.used+1490 && e.h.len() == r.h.len()+85
}

#[verifier::spinoff_prover]
proof fn third_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, r: Plain, s: Seq<u8>)
    -> (out: (Plain,Plain,Plain,Plain))
    requires start_code(fs,bytes,w), walk_code(fs,bytes,w), placed_code(fs,bytes),
        entry_source(r,s,26,4,3), cross_tables(r,s), swap_source(s),
        r.h[r.l[12] as int].len() == 2, r.h.len()+103 <= u64::MAX,
    ensures third_segment(fs,bytes,r,s,out.0,out.1,out.2,out.3),
{
    hide(walk_code);
    hide(entry_code);
    hide(entry_source);
    hide(placed_code);
    hide(Plain::run);
    hide(walk_frame);
    hide(walk_sum);
    hide(placed_cost);
    hide(cells);
    hide(cross_input);
    hide(cross_ok);
    hide(swap_source);
    hide(lex_pair);
    hide(entries);
    hide(named_at);
    hide(signature_text);
    hide(numbered_output);
    let d = third_declare(fs,bytes,w,r,s);
    let (x,y,e) = swap_body(fs,bytes,w,d,s);
    third_assignment(d,s);
    third_left(s);
    third_right(s);
    assert(e.used <= r.used+1490);
    r.chain(fs,bytes,4866,d,3142);
    r.chain(fs,bytes,4866,d,3493);
    r.chain(fs,bytes,4866,d,6720);
    assert forall |i:int| 0 <= i < r.h.len() && i != 41 implies #[trigger] e.h[i] == r.h[i] by {
        assert(e.h[i] == d.h[i] && d.h[i] == r.h[i]);
    }
    let f = r.l[12] as int;
    assert(e.h[f] == r.h[f] && e.h[f+1] == r.h[f+1]);
    (d,x,y,e)
}

/// The semicolon itself adds two buffers; the return case restores
/// precisely the suspended caller, not a second copy of the callee.
pub(super) open spec fn third_published(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, s: Seq<u8>,
    e: Plain, c: Plain, u: Plain) -> bool {
    let f = r.l[12] as int;
    let more = 50 < native_spans(s,0).len();
    &&& cross_written(e,c,s,49) && c.l[6] == 100
    &&& r.run(fs,bytes,11808) == Turn::Go(c)
    &&& r.run(fs,bytes,if more {11814nat} else {11817nat}) == Turn::Go(u)
    &&& u.h[f] == r.h[f].push((r.l[5]+28) as u64) && u.h[f+1] == r.h[f+1].push(3)
    &&& u.h[41] == e.h[41]+seq![115u64,48,125,10]
    &&& u.h.len() == r.h.len()+87 && u.used <= r.used+1542
    &&& if more {
        u == (Plain { pc:17, paid:r.paid+19715, ..c })
    } else {
        match r.rest {
            Frames::Above { l, rest, .. } =>
                u == (Plain { id:28, pc:42, depth:3, paid:r.paid+19716,
                    x:Words::Put(0,Box::new(Words::Empty)), l, rest:*rest, ..c }),
            Frames::Bottom => false,
        }
    }
}

#[verifier::spinoff_prover]
proof fn third_publish(fs: Seq<Function>, bytes: Seq<u8>, r: Plain, s: Seq<u8>,
    d: Plain, x: Plain, y: Plain, e: Plain) -> (out: (Plain,Plain))
    requires cross_code(fs,bytes), third_segment(fs,bytes,r,s,d,x,y,e),
        49 < native_spans(s,0).len(), match r.rest {
            Frames::Above { id, pc, x, .. } => id == 28 && pc == 41 && x == Words::Empty,
            Frames::Bottom => false,
        },
    ensures third_published(fs,bytes,r,s,e,out.0,out.1),
{
    hide(cross_code);
    hide(Plain::run);
    hide(cross_tables);
    hide(cross_input);
    hide(cross_ok);
    hide(walk_sum);
    hide(third_frame);
    hide(native_kept);
    hide(native_spans);
    hide(cells);
    hide(read_diag);
    let (l,v) = match r.rest {
        Frames::Above { l, rest, .. } => (l,*rest),
        Frames::Bottom => { assert(false); (seq![],Frames::Bottom) },
    };
    let (c,u) = cross_boundary(fs,bytes,e,s,49,l,v);
    predicate_diag(native_spans(s,0)[49].0 as u64);
    r.chain(fs,bytes,11586,e,222);
    if 50 < native_spans(s,0).len() {
        r.chain(fs,bytes,11586,e,228);
    } else {
        r.chain(fs,bytes,11586,e,231);
    }
    (c,u)
}
}

verus! {
/// The same witness starts in the host, reaches the equality, and
/// traverses all three declarations. Counts are relative to the first
/// semicolon, so neither of the two shared boundaries is paid twice.
pub(super) open spec fn third_run(fs: Seq<Function>, bytes: Seq<u8>, m: Machine,
    a: Plain, p: Plain, s: Seq<u8>, k: nat, j: nat) -> bool {
    let steps = if 50 < native_spans(s,0).len() {20278nat} else {20281nat};
    let n = k+j;
    let f = p.l[12] as int;
    let t = p.l[5] as int;
    exists |z:Plain,q:Plain,b:Plain,r:Plain,d:Plain,x:Plain,y:Plain,e:Plain,c:Plain,u:Plain|
        #![trigger z.run(fs,bytes,k), predicate_result(fs,bytes,m,p,s,n,q,b,r),
            third_segment(fs,bytes,r,s,d,x,y,e), third_published(fs,bytes,r,s,e,c,u)]
        {
            &&& poised(fs,500_000_000,m,z) && z.run(fs,bytes,k) == Turn::Go(a)
            &&& z.run(fs,bytes,n) == Turn::Go(p) && z.run(fs,bytes,n+8464) == Turn::Go(r)
            &&& predicate_result(fs,bytes,m,p,s,n,q,b,r)
            &&& third_segment(fs,bytes,r,s,d,x,y,e) && third_published(fs,bytes,r,s,e,c,u)
            &&& cross_slots(p,r) && r.rest == p.rest && c.rest == p.rest
            &&& u.h[f] == seq![(t+2) as u64,(t+11) as u64,(t+28) as u64]
            &&& u.h[f+1] == seq![1u64,3,3]
            &&& u.paid == p.paid+(if 50 < native_spans(s,0).len() {33876int} else {33877int})
            &&& u.h.len() <= p.h.len()+149 && u.used <= p.used+2794 && within(500_000_000,u)
            &&& p.run(fs,bytes,steps) == Turn::Go(u)
            &&& z.run(fs,bytes,n+steps) == Turn::Go(u)
            &&& surely(fs,bytes,500_000_000,m,n+steps,Turn::Go(u))
        }
}

#[verifier::spinoff_prover]
proof fn third_link(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Machine,
    z: Plain, a: Plain, p: Plain, s: Seq<u8>, table: Seq<u8>, k: nat, j: nat)
    requires poised(fs,500_000_000,m,z), z.run(fs,bytes,k) == Turn::Go(a),
        z.run(fs,bytes,k+j) == Turn::Go(p), comparison(a,p,s,table), table.len() == GENESIS_BYTES,
        cross_code(fs,bytes), start_code(fs,bytes,w), walk_code(fs,bytes,w), placed_code(fs,bytes),
        carried_layout(p), cross_input(p,s,8), cross_ok(p), first_pending(p,s),
        between_source(s), swap_source(s), predicate_run(fs,bytes,m,p,s,k+j),
    ensures third_run(fs,bytes,m,a,p,s,k,j),
        fourth_source(s) ==> fourth_run(fs,bytes,m,a,p,s,k,j),
        fifth_source(s) && nest_code(fs,bytes) ==> fifth_run(fs,bytes,m,a,p,s,k,j),
{
    hide(Plain::run);
    hide(poised);
    hide(surely);
    hide(cross_code);
    hide(start_code);
    hide(walk_code);
    hide(placed_code);
    hide(entry_source);
    hide(cross_input);
    hide(cross_ok);
    hide(cross_tables);
    hide(between_source);
    hide(first_pending);
    hide(walk_sum);
    hide(walk_header_text);
    hide(third_frame);
    hide(native_spans);
    hide(native_kept);
    hide(lex_pair);
    hide(entries);
    hide(named_at);
    hide(body_tables);
    hide(cells);
    hide(entry_word);
    let n = k+j;
    let (q,b,r) = choose |q:Plain,b:Plain,r:Plain| #[trigger] predicate_result(fs,bytes,m,p,s,n,q,b,r);
    assert(49 < native_spans(s,0).len());
    third_before(fs,bytes,w,p,s,q,b,r);
    let (d,x,y,e) = third_body(fs,bytes,w,r,s);
    let (c,u) = third_publish(fs,bytes,r,s,d,x,y,e);
    let f = p.l[12] as int;
    let t = p.l[5] as int;
    assert(ext_equal(u.h[f],seq![(t+2) as u64,(t+11) as u64,(t+28) as u64]));
    assert(ext_equal(u.h[f+1],seq![1u64,3,3]));
    let more = 50 < native_spans(s,0).len();
    let steps = if more {20278nat} else {20281nat};
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,u));
    z.chain(fs,bytes,n,p,8464);
    p.chain(fs,bytes,8464,r,if more {11814nat} else {11817nat});
    assert(p.run(fs,bytes,steps) == Turn::Go(u));
    z.chain(fs,bytes,n,p,steps);
    carry(fs,bytes,500_000_000,m,z,Turn::Go(u),n+steps);
    if fourth_source(s) {
        assert(65 < native_spans(s,0).len());
        fourth_link(fs,bytes,w,m,z,a,p,s,table,k,j,r,d,x,y,e,c,u);
    }
}
}

verus! {
/// Only the comment marker and the first line break matter. In
/// particular a name in the middle of a comment is not looked up.
pub(super) open spec fn note_line(s: Seq<u8>, i: int, lf: int) -> bool {
    &&& 0 <= i < lf < s.len() && s[i] == b'#' && s[lf] == 10
    &&& forall |j:int| i <= j < lf ==> #[trigger] s[j] != 10
}

pub(super) open spec fn note_block(s: Seq<u8>) -> bool {
    &&& 278 < s.len() && s[76] == 10 && s[205] == 10
    &&& note_line(s,77,147) && note_line(s,148,204) && note_line(s,206,278)
}

#[verifier::spinoff_prover]
proof fn note_skip(s: Seq<u8>, n: int, i: int, lf: int)
    requires predicate_cursor(s,n,i-1), note_line(s,i,lf), i > 0, s[i-1] == 10,
    ensures predicate_cursor(s,n,lf),
{
    extent(s,i,s.len() as int,Scan::Line);
    let end = line_limit(s,i);
    if end < lf { assert(s[end] != 10); }
    if end > lf { assert(crate::business_input::continues(s[lf],Scan::Line)); }
    assert(end == lf);
    reveal_with_fuel(native_spans,2);
    assert(native_spans(s,i-1) == native_spans(s,i));
    assert(native_spans(s,i) == native_spans(s,lf));
}

proof fn note_space(s: Seq<u8>, n: int, i: int)
    requires predicate_cursor(s,n,i), 0 <= i < s.len(), whitespace(s[i] as u64),
    ensures predicate_cursor(s,n,i+1),
{}

#[verifier::spinoff_prover]
proof fn note_start(s: Seq<u8>)
    requires row_alphabet(s), predicate_prefix(s), note_block(s),
    ensures predicate_cursor(s,26,278),
{
    hide(native_spans);
    hide(entry_word);
    predicate_words(s);
    assert(predicate_cursor(s,26,76));
    note_skip(s,26,77,147);
    note_skip(s,26,148,204);
    note_space(s,26,204);
    note_skip(s,26,206,278);
}
}

verus! {
/// The byte test stops just after the semicolon and its delimiter.
/// It places no constraints on words belonging to the next declaration.
pub(super) open spec fn note_literal(s: Seq<u8>) -> bool {
    &&& note_block(s) && s.len() >= 397
    &&& s.subrange(279,315) == "fn m_swap word shift mask | delta :\n".spec_bytes()
    &&& s.subrange(315,358) == "  word word shift shr xor mask meet >delta\n".spec_bytes()
    &&& s.subrange(358,397) == "  word delta xor delta shift shl xor\n;\n".spec_bytes()
}

#[verifier::spinoff_prover]
proof fn note_header(s: Seq<u8>)
    requires row_alphabet(s), note_literal(s), predicate_cursor(s,26,278),
    ensures predicate_cursor(s,34,314), s[314] == 10,
        entry_word(s,26) == seq![b'f',b'n'],
        entry_word(s,27) == seq![b'm',b'_',b's',b'w',b'a',b'p'],
        entry_word(s,28) == swap_slot(0), entry_word(s,29) == swap_slot(1),
        entry_word(s,30) == swap_slot(2), entry_word(s,31) == seq![b'|'],
        entry_word(s,32) == swap_slot(3), entry_word(s,33) == seq![b':'],
{
    hide(native_spans);
    hide(predicate_cursor);
    hide(entry_word);
    let text = "fn m_swap word shift mask | delta :\n";
    reveal_strlit("fn m_swap word shift mask | delta :\n");
    assert(vstd::string::is_ascii(text));
    vstd::string::is_ascii_spec_bytes(text);
    assert forall |j:int| 279 <= j < 315 implies #[trigger] s[j] == text@[j-279] as u8 by {
        assert(text.spec_bytes()[j-279] == s.subrange(279,315)[j-279]);
    }
    predicate_next(s,26,279,281);
    predicate_next(s,27,282,288);
    predicate_next(s,28,289,293);
    predicate_next(s,29,294,299);
    predicate_next(s,30,300,304);
    predicate_next(s,31,305,306);
    predicate_next(s,32,307,312);
    predicate_next(s,33,313,314);
    assert(ext_equal(s.subrange(279,281),seq![b'f',b'n']));
    assert(ext_equal(s.subrange(282,288),seq![b'm',b'_',b's',b'w',b'a',b'p']));
    assert(ext_equal(s.subrange(289,293),swap_slot(0)));
    assert(ext_equal(s.subrange(294,299),swap_slot(1)));
    assert(ext_equal(s.subrange(300,304),swap_slot(2)));
    assert(ext_equal(s.subrange(305,306),seq![b'|']));
    assert(ext_equal(s.subrange(307,312),swap_slot(3)));
    assert(ext_equal(s.subrange(313,314),seq![b':']));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn note_first_line(s: Seq<u8>)
    requires row_alphabet(s), note_literal(s), predicate_cursor(s,34,314), s[314] == 10,
    ensures predicate_cursor(s,42,357), s[357] == 10,
        entry_word(s,34) == swap_slot(0), entry_word(s,35) == swap_slot(0),
        entry_word(s,36) == swap_slot(1), entry_word(s,37) == seq![b's',b'h',b'r'],
        entry_word(s,38) == seq![b'x',b'o',b'r'], entry_word(s,39) == swap_slot(2),
        entry_word(s,40) == seq![b'm',b'e',b'e',b't'],
        entry_word(s,41) == seq![b'>',b'd',b'e',b'l',b't',b'a'],
        native_spans(s,0)[34] == (317int,321int), native_spans(s,0)[35] == (322int,326int),
{
    hide(native_spans);
    hide(predicate_cursor);
    hide(entry_word);
    let text = "  word word shift shr xor mask meet >delta\n";
    reveal_strlit("  word word shift shr xor mask meet >delta\n");
    assert(vstd::string::is_ascii(text));
    vstd::string::is_ascii_spec_bytes(text);
    assert forall |j:int| 315 <= j < 358 implies #[trigger] s[j] == text@[j-315] as u8 by {
        assert(text.spec_bytes()[j-315] == s.subrange(315,358)[j-315]);
    }
    note_space(s,34,314);
    note_space(s,34,315);
    predicate_next(s,34,317,321);
    predicate_next(s,35,322,326);
    predicate_next(s,36,327,332);
    predicate_next(s,37,333,336);
    predicate_next(s,38,337,340);
    predicate_next(s,39,341,345);
    predicate_next(s,40,346,350);
    predicate_next(s,41,351,357);
    assert(ext_equal(s.subrange(317,321),swap_slot(0)));
    assert(ext_equal(s.subrange(322,326),swap_slot(0)));
    assert(ext_equal(s.subrange(327,332),swap_slot(1)));
    assert(ext_equal(s.subrange(333,336),seq![b's',b'h',b'r']));
    assert(ext_equal(s.subrange(337,340),seq![b'x',b'o',b'r']));
    assert(ext_equal(s.subrange(341,345),swap_slot(2)));
    assert(ext_equal(s.subrange(346,350),seq![b'm',b'e',b'e',b't']));
    assert(ext_equal(s.subrange(351,357),seq![b'>',b'd',b'e',b'l',b't',b'a']));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn note_second_line(s: Seq<u8>)
    requires row_alphabet(s), note_literal(s), predicate_cursor(s,42,357), s[357] == 10,
    ensures predicate_cursor(s,50,396), s[396] == 10,
        entry_word(s,42) == swap_slot(0), entry_word(s,43) == swap_slot(3),
        entry_word(s,44) == seq![b'x',b'o',b'r'], entry_word(s,45) == swap_slot(3),
        entry_word(s,46) == swap_slot(1), entry_word(s,47) == seq![b's',b'h',b'l'],
        entry_word(s,48) == seq![b'x',b'o',b'r'], entry_word(s,49) == seq![b';'],
{
    hide(native_spans);
    hide(predicate_cursor);
    hide(entry_word);
    let text = "  word delta xor delta shift shl xor\n;\n";
    reveal_strlit("  word delta xor delta shift shl xor\n;\n");
    assert(vstd::string::is_ascii(text));
    vstd::string::is_ascii_spec_bytes(text);
    assert forall |j:int| 358 <= j < 397 implies #[trigger] s[j] == text@[j-358] as u8 by {
        assert(text.spec_bytes()[j-358] == s.subrange(358,397)[j-358]);
    }
    note_space(s,42,357);
    note_space(s,42,358);
    predicate_next(s,42,360,364);
    predicate_next(s,43,365,370);
    predicate_next(s,44,371,374);
    predicate_next(s,45,375,380);
    predicate_next(s,46,381,386);
    predicate_next(s,47,387,390);
    predicate_next(s,48,391,394);
    predicate_next(s,49,395,396);
    assert(ext_equal(s.subrange(360,364),swap_slot(0)));
    assert(ext_equal(s.subrange(365,370),swap_slot(3)));
    assert(ext_equal(s.subrange(371,374),seq![b'x',b'o',b'r']));
    assert(ext_equal(s.subrange(375,380),swap_slot(3)));
    assert(ext_equal(s.subrange(381,386),swap_slot(1)));
    assert(ext_equal(s.subrange(387,390),seq![b's',b'h',b'l']));
    assert(ext_equal(s.subrange(391,394),seq![b'x',b'o',b'r']));
    assert(ext_equal(s.subrange(395,396),seq![b';']));
}

#[verifier::spinoff_prover]
proof fn note_words(s: Seq<u8>)
    requires row_alphabet(s), predicate_prefix(s), note_literal(s),
    ensures swap_source(s), predicate_cursor(s,50,396),
        native_spans(s,0)[34] == (317int,321int), native_spans(s,0)[35] == (322int,326int),
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_prefix);
    note_start(s);
    note_header(s);
    note_first_line(s);
    note_second_line(s);
}
}

verus! {
/// Inspect the source of the machine itself, before the generated
/// row wrapper. No token table or intermediate success is supplied.
pub(super) open spec fn third_column(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& predicate_column(fs,bytes)
    &&& match fs[18].code@[0].kind {
        Kind::Text { start,end } => note_literal(bytes.subrange(start as int,end as int)),
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn note_copy(a: Seq<u8>, b: Seq<u8>, i: int, lf: int)
    requires note_line(a,i,lf),
    ensures note_line(a+b,i,lf),
{}

#[verifier::spinoff_prover]
proof fn note_from_text(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>)
    requires machine_code(fs,bytes,source,wrapper,header), row_alphabet(source+wrapper),
        third_column(fs,bytes),
    ensures predicate_column(fs,bytes), swap_source(source+wrapper),
        native_spans(source+wrapper,0).skip(50) == native_spans(source+wrapper,396),
        native_spans(source+wrapper,0)[34] == (317int,321int),
        native_spans(source+wrapper,0)[35] == (322int,326int),
{
    hide(native_spans);
    hide(row_alphabet);
    hide(swap_source);
    hide(arithmetic_code);
    hide(native_tail_code);
    assert(note_literal(source) && predicate_prefix(source)) by {
        match fs[18].code@[0].kind {
            Kind::Text { start,end } => {
                assert(source == bytes.subrange(start as int,end as int));
            },
            _ => {},
        }
    }
    let s = source+wrapper;
    note_copy(source,wrapper,77,147);
    note_copy(source,wrapper,148,204);
    note_copy(source,wrapper,206,278);
    assert(ext_equal(s.take(77),source.take(77)));
    assert(ext_equal(s.subrange(279,315),source.subrange(279,315)));
    assert(ext_equal(s.subrange(315,358),source.subrange(315,358)));
    assert(ext_equal(s.subrange(358,397),source.subrange(358,397)));
    note_words(s);
}
}

verus! {
/// Package the two sufficient conditions without changing the
/// preconditions of the earlier equality theorem.
#[verifier::spinoff_prover]
proof fn note_after(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Machine,
    z: Plain, a: Plain, p: Plain, source: Seq<u8>, wrapper: Seq<u8>, header: Seq<u8>,
    table: Seq<u8>, k: nat, j: nat)
    requires machine_code(fs,bytes,source,wrapper,header), row_alphabet(source+wrapper),
        poised(fs,500_000_000,m,z), z.run(fs,bytes,k) == Turn::Go(a),
        z.run(fs,bytes,k+j) == Turn::Go(p), comparison(a,p,source+wrapper,table),
        table.len() == GENESIS_BYTES, carried_layout(p), cross_input(p,source+wrapper,8),
        cross_ok(p), first_pending(p,source+wrapper),
        semi_code(fs,bytes) && register_code(fs) ==> cross_code(fs,bytes),
        predicate_column(fs,bytes) ==> between_source(source+wrapper),
        predicate_column(fs,bytes) && semi_code(fs,bytes) && register_code(fs)
            && start_code(fs,bytes,w) && walk_code(fs,bytes,w)
            ==> predicate_run(fs,bytes,m,p,source+wrapper,k+j),
    ensures note_execution(fs,bytes,w,m,a,p,source+wrapper,k,j),
        predicate_column(fs,bytes) && semi_code(fs,bytes) && register_code(fs)
            && start_code(fs,bytes,w) && walk_code(fs,bytes,w)
            && placed_code(fs,bytes) && swap_source(source+wrapper)
            ==> third_run(fs,bytes,m,a,p,source+wrapper,k,j),
{
    hide(machine_code);
    hide(row_alphabet);
    hide(Plain::run);
    hide(poised);
    hide(comparison);
    hide(cross_code);
    hide(cross_input);
    hide(cross_ok);
    hide(first_pending);
    hide(carried_layout);
    hide(native_spans);
    hide(semi_code);
    hide(register_code);
    hide(start_code);
    hide(walk_code);
    hide(placed_code);
    hide(between_source);
    hide(predicate_column);
    hide(predicate_run);
    hide(swap_source);
    hide(third_column);
    hide(fourth_spans);
    hide(fifth_spans);
    hide(fifth_source);
    hide(third_run);
    hide(fourth_run);
    hide(fourth_source);
    if fourth_column(fs,bytes) {
        slice_machine(fs,bytes,source,wrapper,header);
        if fifth_column(fs,bytes) {
            column_machine(fs,bytes,source,wrapper,header);
        }
    }
    if third_column(fs,bytes) {
        note_from_text(fs,bytes,source,wrapper,header);
    }
    if predicate_column(fs,bytes) && semi_code(fs,bytes) && register_code(fs)
        && start_code(fs,bytes,w) && walk_code(fs,bytes,w)
        && placed_code(fs,bytes) && swap_source(source+wrapper) {
        third_link(fs,bytes,w,m,z,a,p,source+wrapper,table,k,j);
    }
}
}

verus! {
pub(super) open spec fn note_execution(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    m: Machine, a: Plain, p: Plain, s: Seq<u8>, k: nat, j: nat) -> bool {
    third_column(fs,bytes) ==> {
        &&& fourth_column(fs,bytes) ==> (fourth_source(s) && fourth_spans(s))
        &&& fifth_column(fs,bytes) ==> (fifth_source(s) && fifth_spans(s))
        &&& swap_source(s) && native_spans(s,0).skip(50) == native_spans(s,396)
        &&& native_spans(s,0)[34] == (317int,321int)
        &&& native_spans(s,0)[35] == (322int,326int)
        &&& semi_code(fs,bytes) && register_code(fs) && start_code(fs,bytes,w)
            && walk_code(fs,bytes,w) && placed_code(fs,bytes)
            ==> third_run(fs,bytes,m,a,p,s,k,j)
        &&& semi_code(fs,bytes) && register_code(fs) && start_code(fs,bytes,w)
            && walk_code(fs,bytes,w) && placed_code(fs,bytes) && fourth_source(s)
            ==> fourth_run(fs,bytes,m,a,p,s,k,j)
        &&& semi_code(fs,bytes) && register_code(fs) && start_code(fs,bytes,w)
            && walk_code(fs,bytes,w) && placed_code(fs,bytes) && nest_code(fs,bytes) && fifth_source(s)
            ==> fifth_run(fs,bytes,m,a,p,s,k,j)
    }
}
}

verus! {
/// A decimal is selected by its spelling in the original source, not
/// by an independently supplied value. Store selects the first local.
pub(super) enum BodyStep { Word(WalkStep), Decimal, Store(u64) }

/// Numeric parsing supplies a tick bound, not an exact instruction
/// count. Keep it separate from the exact changes to both allocations.
pub(super) struct BodyChange {
    pub height: u64,
    pub text: Seq<u64>,
    pub ticks: int,
    pub handles: int,
    pub used: int,
}

pub(super) open spec fn bounded_word(c: WalkCost) -> BodyChange {
    BodyChange { height:c.height, text:c.text, ticks:c.paid, handles:c.handles, used:c.used }
}

pub(super) open spec fn body_change(s: Seq<u8>, i: int, d: u64, m: int, op: BodyStep) -> BodyChange {
    match op {
        BodyStep::Word(k) => bounded_word(walk_cost(s,i,d,m,k)),
        BodyStep::Store(j) => bounded_word(placed_cost(s,i,d,j)),
        BodyStep::Decimal => {
            let word = entry_word(s,i);
            let value = crate::numeral(word,0,word.len() as int,10) as u64;
            let diag = read_diag(native_spans(s,0)[i].0 as u64);
            BodyChange { height:(d+1) as u64, text:decimal_text(d,value),
                ticks:549+30*m+230*word.len(), handles:3,
                used:diag.len() as int+19+decimal(d).len()+decimal(value).len() }
        },
    }
}

pub(super) open spec fn body_changed(p: Plain, q: Plain, c: BodyChange) -> bool {
    &&& q.l[18] == c.height && q.h[41] == p.h[41]+c.text
    &&& q.paid <= p.paid+c.ticks && q.used == p.used+c.used && q.h.len() == p.h.len()+c.handles
}

pub(super) open spec fn mixed_valid(p: Plain, s: Seq<u8>, i: int, d: u64, op: BodyStep) -> bool {
    let locals = p.h[p.l[10] as int];
    match op {
        BodyStep::Word(k) => walk_valid(p,s,i,d,k),
        BodyStep::Store(j) => d > 0 && j < locals.len() && placed_target(p,s,i,j),
        BodyStep::Decimal => {
            let text = entry_word(s,i);
            &&& 0 <= i < native_spans(s,0).len() && s.len() <= u64::MAX && d < 128
            &&& 0 < text.len() && 48 <= text[0] <= 57 && crate::number_valid(text,0,10)
            &&& forall |j:int| 0 <= j < locals.len() ==> ({
                let name = p.h[#[trigger] locals[j] as int];
                0 < name.len() && 97 <= name[0] <= 122
            })
        },
    }
}

#[verifier::spinoff_prover]
proof fn mixed_decimal(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int) -> (q: Plain)
    requires decimal_entry(fs,bytes,w), decimal_suffix_code(fs,bytes), nt_helpers(fs),
        walk_frame(p,s), p.l[6] == 2*i, p.h.len()+3 <= u64::MAX,
        mixed_valid(p,s,i,p.l[18],BodyStep::Decimal),
    ensures p.leads(fs,bytes,Turn::Go(q)), walk_saved(p,q), walk_frame(q,s),
        q.l[6] == 2*(i+1), q.l[15] == p.l[5]+1+i, q.l[7] == native_spans(s,0)[i].0,
        q.h.len() == p.h.len()+3, q.used <= p.used+85,
        body_changed(p,q,body_change(s,i,p.l[18],p.h[p.l[10] as int].len() as int,BodyStep::Decimal)),
{
    hide(decimal_entry);
    hide(decimal_suffix_code);
    hide(nt_helpers);
    hide(Plain::leads);
    hide(decimal_input);
    hide(crate::number_valid);
    hide(crate::numeral);
    hide(native_spans);
    hide(entries);
    hide(named_at);
    hide(cells);
    hide(decimal);
    hide(decimal_text);
    hide(read_diag);
    let text = entry_word(s,i);
    let span = native_spans(s,0)[i];
    let t = p.l[5] as int;
    body_at_cursor(p,s,i);
    assert(lex_pair(p.h,t,s,2*i,t+1+i,span));
    let token = (t+1+i) as u64;
    let pos = span.0 as u64;
    decimal_from_tables(p,s,i,pos,token,text);
    let q = decimal_item(fs,bytes,w,p,pos,token,text);
    assert(walk_saved(p,q));
    walk_preserve(p,q,s);
    q
}
}

verus! {
pub(super) open spec fn mixed_code(fs: Seq<Function>, bytes: Seq<u8>, w: Parser) -> bool {
    walk_code(fs,bytes,w) && placed_code(fs,bytes) && decimal_entry(fs,bytes,w)
        && decimal_suffix_code(fs,bytes)
}

/// Lookup decisions refer to the initial table even when the actual
/// dispatch follows earlier assignments or literal emission.
#[verifier::spinoff_prover]
proof fn mixed_keep(p: Plain, q: Plain, s: Seq<u8>, i: int, d: u64, op: BodyStep)
    requires walk_frame(p,s), walk_saved(p,q), mixed_valid(p,s,i,d,op),
    ensures mixed_valid(q,s,i,d,op),
{
    hide(walk_valid);
    hide(placed_target);
    hide(crate::number_valid);
    hide(native_spans);
    hide(entry_word);
    hide(cells);
    hide(named_at);
    hide(entries);
    match op {
        BodyStep::Word(k) => walk_transfer(p,q,s,i,d,k),
        BodyStep::Store(j) => placed_transfer(p,q,s,i,j),
        BodyStep::Decimal => {
            let locals = p.h[p.l[10] as int];
            assert(q.h[q.l[10] as int] == locals);
            assert forall |j:int| 0 <= j < locals.len() implies
                q.h[#[trigger] locals[j] as int] == p.h[locals[j] as int] by {
                assert(p.l[5] < locals[j] < p.l[10]);
            }
        },
    }
}

#[verifier::spinoff_prover]
proof fn mixed_one(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, op: BodyStep) -> (q: Plain)
    requires mixed_code(fs,bytes,w), walk_frame(p,s), p.l[6] == 2*i,
        p.h.len()+5 <= u64::MAX, mixed_valid(p,s,i,p.l[18],op),
    ensures p.leads(fs,bytes,Turn::Go(q)), walk_saved(p,q), walk_frame(q,s),
        q.l[6] == 2*(i+1), q.h.len() <= p.h.len()+5,
        body_changed(p,q,body_change(s,i,p.l[18],p.h[p.l[10] as int].len() as int,op)),
{
    hide(Plain::run);
    hide(walk_frame);
    hide(walk_saved);
    hide(walk_valid);
    hide(walk_code);
    hide(walk_cost);
    hide(nt_helpers);
    hide(assign_key_code);
    hide(assign_emit_code);
    hide(read_head_code);
    hide(body_scan_code);
    hide(decimal_entry);
    hide(decimal_suffix_code);
    hide(placed_target);
    hide(placed_cost);
    hide(crate::numeral);
    hide(decimal_text);
    hide(branch_error);
    match op {
        BodyStep::Word(k) => walk_one(fs,bytes,w,p,s,i,k),
        BodyStep::Decimal => mixed_decimal(fs,bytes,w,p,s,i),
        BodyStep::Store(j) => {
            let q = placed_item(fs,bytes,p,s,i,j);
            let cost = placed_cost(s,i,p.l[18],j);
            assert(p.run(fs,bytes,cost.moves) == Turn::Go(q));
            q
        },
    }
}
}

verus! {
pub(super) open spec fn mixed_plan(p: Plain, s: Seq<u8>, i: int, d: u64, m: int, ops: Seq<BodyStep>) -> bool
    decreases ops.len(),
{
    ops.len() == 0 || (mixed_valid(p,s,i,d,ops[0])
        && mixed_plan(p,s,i+1,body_change(s,i,d,m,ops[0]).height,m,ops.drop_first()))
}

pub(super) open spec fn mixed_sum(s: Seq<u8>, i: int, d: u64, m: int, ops: Seq<BodyStep>) -> BodyChange
    decreases ops.len(),
{
    if ops.len() == 0 {
        BodyChange { height:d, text:seq![], ticks:0, handles:0, used:0 }
    } else {
        let a = body_change(s,i,d,m,ops[0]);
        let b = mixed_sum(s,i+1,a.height,m,ops.drop_first());
        BodyChange { height:b.height, text:a.text+b.text, ticks:a.ticks+b.ticks,
            handles:a.handles+b.handles, used:a.used+b.used }
    }
}

#[verifier::spinoff_prover]
proof fn mixed_tail(p: Plain, q: Plain, s: Seq<u8>, i: int, d: u64, m: int, ops: Seq<BodyStep>)
    requires walk_frame(p,s), walk_saved(p,q), mixed_plan(p,s,i,d,m,ops),
    ensures mixed_plan(q,s,i,d,m,ops),
    decreases ops.len(),
{
    hide(body_change);
    hide(mixed_valid);
    hide(walk_frame);
    hide(walk_saved);
    reveal_with_fuel(mixed_plan, 1);
    if ops.len() != 0 {
        mixed_keep(p,q,s,i,d,ops[0]);
        mixed_tail(p,q,s,i+1,body_change(s,i,d,m,ops[0]).height,m,ops.drop_first());
    }
}

/// Use one run through the head and the suffix. The segment has a
/// finite step witness and a separate bound on the amount charged.
#[verifier::spinoff_prover]
pub(super) proof fn mixed_segment(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>, i: int, ops: Seq<BodyStep>) -> (r: Plain)
    requires mixed_code(fs,bytes,w), walk_frame(p,s), p.l[6] == 2*i,
        p.h.len()+5*ops.len() <= u64::MAX,
        mixed_plan(p,s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops),
    ensures p.leads(fs,bytes,Turn::Go(r)), walk_saved(p,r), walk_frame(r,s),
        r.l[6] == 2*(i+ops.len()), r.h.len() <= p.h.len()+5*ops.len(),
        body_changed(p,r,mixed_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops)),
    decreases ops.len(),
{
    hide(mixed_code);
    hide(body_change);
    hide(mixed_valid);
    hide(cross_tables);
    hide(lex_pair);
    hide(named_at);
    hide(cells);
    if ops.len() == 0 {
        assert(p.run(fs,bytes,0) == Turn::Go(p));
        assert(ext_equal(p.h[41]+Seq::<u64>::empty(),p.h[41]));
        return p;
    }
    let m = p.h[p.l[10] as int].len() as int;
    let a = body_change(s,i,p.l[18],m,ops[0]);
    let tail = ops.drop_first();
    let q = mixed_one(fs,bytes,w,p,s,i,ops[0]);
    assert(q.h[q.l[10] as int] == p.h[p.l[10] as int]);
    mixed_tail(p,q,s,i+1,a.height,m,tail);
    let r = mixed_segment(fs,bytes,w,q,s,i+1,tail);
    p.follow(fs,bytes,q,Turn::Go(r));
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 implies #[trigger] r.h[j] == p.h[j] by {
        assert(q.h[j] == p.h[j] && r.h[j] == q.h[j]);
    }
    let b = mixed_sum(s,i+1,a.height,m,tail);
    assert(ext_equal((p.h[41]+a.text)+b.text,p.h[41]+(a.text+b.text)));
    r
}
}

verus! {
/// All straight-line segments expose the pending name and arity at
/// the same semicolon. No publication is assumed to have happened yet.
#[verifier::spinoff_prover]
proof fn pending_end(p: Plain, r: Plain, s: Seq<u8>, z: int)
    requires walk_frame(p,s), walk_saved(p,r), walk_frame(r,s), r.l[6] == 2*z,
        r.l[18] == 1, p.h[p.l[27] as int].len() == 0, r.h.len()+2 <= u64::MAX,
        z < native_spans(s,0).len(), entry_word(s,z) == seq![b';'],
    ensures cross_input(r,s,z), cross_ok(r), r.h[p.l[12] as int] == p.h[p.l[12] as int],
        r.h[p.l[13] as int] == p.h[p.l[13] as int],
{
    hide(cells);
    hide(entries);
    hide(named_at);
    assert(r.h[p.l[27] as int] == p.h[p.l[27] as int]);
    assert(r.h[p.l[12] as int] == p.h[p.l[12] as int]);
    assert(r.h[p.l[13] as int] == p.h[p.l[13] as int]);
    let t = r.l[5] as int;
    body_at_cursor(r,s,z);
    assert(lex_pair(r.h,t,s,2*z,t+1+z,native_spans(s,0)[z]));
    assert(entry_first(r,r.l[5],s,z));
}

#[verifier::spinoff_prover]
pub(super) proof fn mixed_finish(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain,
    s: Seq<u8>, i: int, ops: Seq<BodyStep>) -> (r: Plain)
    requires mixed_code(fs,bytes,w), walk_frame(p,s), p.l[6] == 2*i, p.h[p.l[27] as int].len() == 0,
        p.h.len()+5*ops.len()+2 <= u64::MAX,
        mixed_plan(p,s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops),
        i+ops.len() < native_spans(s,0).len(), entry_word(s,i+ops.len()) == seq![b';'],
        mixed_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops).height == 1,
    ensures p.leads(fs,bytes,Turn::Go(r)), walk_saved(p,r), cross_input(r,s,i+ops.len()), cross_ok(r),
        body_changed(p,r,mixed_sum(s,i,p.l[18],p.h[p.l[10] as int].len() as int,ops)),
        r.h[p.l[12] as int] == p.h[p.l[12] as int], r.h[p.l[13] as int] == p.h[p.l[13] as int],
{
    hide(mixed_sum);
    hide(mixed_plan);
    hide(mixed_code);
    hide(walk_frame);
    hide(walk_saved);
    hide(cross_input);
    hide(cross_ok);
    hide(Plain::leads);
    let r = mixed_segment(fs,bytes,w,p,s,i,ops);
    pending_end(p,r,s,i+ops.len());
    r
}
}

verus! {
/// The parser uses a prefix index, whereas the renderer removes the
/// last digit. The same argument works for noncanonical decimal words.
proof fn literal_prefix(w: Seq<u8>, n: int)
    requires 0 <= n <= w.len(),
        forall |j:int| 0 <= j < w.len() ==> 48 <= #[trigger] w[j] <= 57,
    ensures crate::numeral(w,0,n,10) == crate::business_render::decimal_value(w.take(n)),
    decreases n,
{
    if n > 0 {
        literal_prefix(w,n-1);
        assert(ext_equal(w.take(n).drop_last(),w.take(n-1)));
        assert(w.take(n).last() == w[n-1]);
        assert(48 <= w[n-1] <= 57);
    }
}

/// A fixed canonical literal satisfies the production test and has the
/// intended value, irrespective of the height at which it will be emitted.
proof fn literal_roundtrip(v: u64)
    ensures crate::number_valid(decimal(v),0,10),
        0 < decimal(v).len(), 48 <= decimal(v)[0] <= 57,
        crate::numeral(decimal(v),0,decimal(v).len() as int,10) == v,
{
    crate::business_render::decimal_law(v);
    let w = decimal(v);
    literal_prefix(w,w.len() as int);
    assert(ext_equal(w.take(w.len() as int),w));
    assert forall |j:int| 0 <= j < w.len() implies
        crate::ascii_digit(#[trigger] w[j] as u64) < 10 by {
        assert(48 <= w[j] <= 57);
    }
}
}

verus! {
/// Only source content and incoming handles. In particular the repeated
/// occurrences of "word" and "m_swap" do not use their declaration handles.
pub(super) open spec fn transpose_source(s: Seq<u8>) -> bool {
    &&& s.len() <= u64::MAX && 65 < native_spans(s,0).len()
    &&& entry_word(s,1) == seq![b'n',b'o',b't']
    &&& entry_word(s,10) == seq![b'b',b'e',b't',b'w',b'e',b'e',b'n']
    &&& entry_word(s,27) == seq![b'm',b'_',b's',b'w',b'a',b'p']
    &&& entry_word(s,52) == swap_slot(0) && entry_word(s,55) == entry_word(s,52)
    &&& entry_word(s,56) == seq![b'7']
    &&& entry_word(s,57) == seq![b'4',b'7',b'8',b'5',b'1',b'4',b'7',b'6',b'1',b'9',b'6',b'3',b'9',b'3',b'1',b'3',b'0']
    &&& entry_word(s,58) == entry_word(s,27)
    &&& entry_word(s,59) == seq![b'1',b'4']
    &&& entry_word(s,60) == seq![b'2',b'2',b'5',b'1',b'7',b'6',b'5',b'4',b'5',b'4',b'4',b'7',b'1',b'1',b'6']
    &&& entry_word(s,61) == entry_word(s,27)
    &&& entry_word(s,62) == seq![b'2',b'8']
    &&& entry_word(s,63) == seq![b'4',b'0',b'4',b'2',b'3',b'2',b'2',b'1',b'6',b'0']
    &&& entry_word(s,64) == entry_word(s,27)
    &&& entry_word(s,65) == seq![b';']
}

pub(super) open spec fn transpose_slots(p: Plain) -> bool {
    let t = p.l[5] as int;
    &&& p.h[p.l[10] as int] == entry_names(p.l[5],50,1,1)
    &&& p.h[p.l[12] as int] == seq![(t+2) as u64,(t+11) as u64,(t+28) as u64]
    &&& p.h[p.l[13] as int] == seq![1u64,3,3]
}

spec fn transpose_tables(p: Plain, s: Seq<u8>) -> bool {
    let v = p.h[p.l[10] as int];
    let f = p.h[p.l[12] as int];
    &&& v.len() == 1 && p.h[v[0] as int] == cells(swap_slot(0))
    &&& f.len() == 3 && p.h[f[0] as int].len() == 3 && p.h[f[1] as int].len() == 7
    &&& p.h[f[2] as int] == cells(entry_word(s,27)) && p.h[p.l[13] as int][2] == 3
}

#[verifier::spinoff_prover]
proof fn transpose_bindings(p: Plain, s: Seq<u8>)
    requires walk_frame(p,s), transpose_source(s), transpose_slots(p),
    ensures transpose_tables(p,s),
{
    hide(named_at);
    hide(entries);
    hide(native_spans);
    let t = p.l[5] as int;
    assert(lex_pair(p.h,t,s,2,t+2,native_spans(s,0)[1]));
    assert(lex_pair(p.h,t,s,20,t+11,native_spans(s,0)[10]));
    assert(lex_pair(p.h,t,s,54,t+28,native_spans(s,0)[27]));
    assert(lex_pair(p.h,t,s,104,t+53,native_spans(s,0)[52]));
}

#[verifier::spinoff_prover]
proof fn transpose_spellings(s: Seq<u8>)
    requires transpose_source(s),
    ensures entry_word(s,56) == decimal(7), entry_word(s,57) == decimal(47851476196393130),
        entry_word(s,59) == decimal(14), entry_word(s,60) == decimal(225176545447116),
        entry_word(s,62) == decimal(28), entry_word(s,63) == decimal(4042322160),
        entry_word(s,56).len()+entry_word(s,57).len()+entry_word(s,59).len()
            +entry_word(s,60).len()+entry_word(s,62).len()+entry_word(s,63).len() == 47,
{
    hide(entry_word);
    reveal_with_fuel(decimal,17);
}
}

verus! {
#[verifier::spinoff_prover]
proof fn transpose_names(p: Plain, s: Seq<u8>, i: int)
    requires transpose_tables(p,s), transpose_source(s), i == 58 || i == 61 || i == 64,
    ensures mixed_valid(p,s,55,0,BodyStep::Word(WalkStep::Read(0))),
        mixed_valid(p,s,i,3,BodyStep::Word(WalkStep::Call(2,3))),
{
    hide(entry_word);
    hide(cross_identifier);
    let v = p.h[p.l[10] as int];
    let f = p.h[p.l[12] as int];
    let key = cells(entry_word(s,27));
    swap_identifier(0);
    third_identifier(entry_word(s,27));
    assert(key.len() == 6);
    assert forall |j:int| 0 <= j < v.len() implies p.h[#[trigger] v[j] as int] != key by {
        assert(p.h[v[j] as int].len() == 4);
    }
    assert forall |j:int| 0 <= j < 2 implies p.h[#[trigger] f[j] as int] != key by {
        assert(j == 0 || j == 1);
    }
}

#[verifier::spinoff_prover]
proof fn transpose_digit(p: Plain, s: Seq<u8>, i: int, d: u64, v: u64)
    requires transpose_tables(p,s), s.len() <= u64::MAX,
        0 <= i < native_spans(s,0).len(), entry_word(s,i) == decimal(v), d == 1 || d == 2,
    ensures mixed_valid(p,s,i,d,BodyStep::Decimal),
        body_change(s,i,d,1,BodyStep::Decimal).text == decimal_text(d,v),
        body_change(s,i,d,1,BodyStep::Decimal).used <= 63 + entry_word(s,i).len(),
        body_change(s,i,d,1,BodyStep::Decimal).text.len() == 12 + entry_word(s,i).len(),
{
    hide(entry_word);
    hide(native_spans);
    literal_roundtrip(v);
    predicate_diag(native_spans(s,0)[i].0 as u64);
    let a = p.h[p.l[10] as int];
    assert forall |j:int| 0 <= j < a.len() implies ({
        let name = p.h[#[trigger] a[j] as int];
        0 < name.len() && 97 <= name[0] <= 122
    }) by {
        assert(j == 0 && p.h[a[j] as int][0] == 119);
    }
}

/// Two literals are pushed above the accumulated word. The three-argument
/// call produces the sole argument to the next group.
pub(super) open spec fn transpose_group(tail: Seq<BodyStep>) -> Seq<BodyStep> {
    seq![BodyStep::Decimal,BodyStep::Decimal,BodyStep::Word(WalkStep::Call(2,3))]+tail
}

pub(super) open spec fn transpose_ops() -> Seq<BodyStep> {
    seq![BodyStep::Word(WalkStep::Read(0))]+transpose_group(transpose_group(transpose_group(seq![])))
}

#[verifier::spinoff_prover]
proof fn transpose_call(s: Seq<u8>, i: int)
    requires transpose_source(s), i == 58 || i == 61 || i == 64,
    ensures body_change(s,i,3,1,BodyStep::Word(WalkStep::Call(2,3))).text.len() == 26,
        body_change(s,i,3,1,BodyStep::Word(WalkStep::Call(2,3))).used <= 74,
{
    hide(entry_word);
    hide(native_spans);
    predicate_diag(native_spans(s,0)[i].0 as u64);
    reveal_with_fuel(function_native_args,4);
}
}

verus! {
/// Only the static source and table information is required. The effect
/// on the stack, including the arity of each call, follows from that data.
/// Six digit strings contribute 47 bytes. Allowing diagnostic offsets
/// up to u64::MAX costs at most 62 + (6*63 + 47) + 3*74 cells.
/// The charge bound is 472 + (6*579 + 47*230) + 3*1283.
#[verifier::spinoff_prover]
proof fn transpose_plan(p: Plain, s: Seq<u8>)
    requires transpose_tables(p,s), transpose_source(s),
    ensures mixed_plan(p,s,55,0,1,transpose_ops()),
        mixed_sum(s,55,0,1,transpose_ops()).height == 1,
        mixed_sum(s,55,0,1,transpose_ops()).ticks == 18605,
        mixed_sum(s,55,0,1,transpose_ops()).handles == 30,
        mixed_sum(s,55,0,1,transpose_ops()).text.len() == 208,
        mixed_sum(s,55,0,1,transpose_ops()).used <= 709,
{
    hide(entry_word);
    hide(native_spans);
    hide(mixed_valid);
    hide(crate::numeral);
    hide(read_diag);
    hide(read_cells);
    hide(function_text);
    hide(decimal_text);
    hide(cells);
    hide(decimal);
    transpose_spellings(s);
    transpose_names(p,s,58);
    transpose_names(p,s,61);
    transpose_names(p,s,64);
    transpose_digit(p,s,56,1,7);
    transpose_digit(p,s,57,2,47851476196393130);
    transpose_digit(p,s,59,1,14);
    transpose_digit(p,s,60,2,225176545447116);
    transpose_digit(p,s,62,1,28);
    transpose_digit(p,s,63,2,4042322160);
    transpose_call(s,58);
    transpose_call(s,61);
    transpose_call(s,64);
    read_space(native_spans(s,0)[55].0 as u64,0,0);
    assert(read_text(0,0).len() == 11) by { reveal(cells); reveal(decimal); }
    reveal_with_fuel(mixed_plan,11);
    reveal_with_fuel(mixed_sum,11);
}

#[verifier::spinoff_prover]
pub(super) proof fn transpose_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>) -> (r: Plain)
    requires mixed_code(fs,bytes,w), walk_frame(p,s), transpose_source(s), transpose_slots(p),
        p.l[6] == 110, p.l[18] == 0, p.h[p.l[27] as int].len() == 0,
        p.h.len()+52 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(r)), walk_saved(p,r), cross_input(r,s,65), cross_ok(r),
        r.h[p.l[12] as int] == p.h[p.l[12] as int], r.h[p.l[13] as int] == p.h[p.l[13] as int],
        body_changed(p,r,mixed_sum(s,55,0,1,transpose_ops())),
        r.h[41].len() == p.h[41].len()+208, r.paid <= p.paid+18605,
        r.h.len() == p.h.len()+30, r.used <= p.used+709,
{
    hide(mixed_plan);
    hide(mixed_sum);
    hide(mixed_code);
    hide(walk_frame);
    hide(walk_saved);
    hide(Plain::leads);
    hide(cross_input);
    hide(cross_ok);
    hide(entry_word);
    hide(native_spans);
    transpose_bindings(p,s);
    transpose_plan(p,s);
    mixed_finish(fs,bytes,w,p,s,55,transpose_ops())
}
}

verus! {
/// The header introduces one argument. The old names used below are
/// read from the table created when the preceding semicolon was crossed.
pub(super) open spec fn fourth_source(s: Seq<u8>) -> bool {
    &&& transpose_source(s)
    &&& entry_word(s,50) == seq![b'f',b'n']
    &&& entry_word(s,51) == seq![b'm',b'_',b't',b'r',b'a',b'n',b's',b'p',b'o',b's',b'e']
    &&& entry_word(s,53) == seq![b'|'] && entry_word(s,54) == seq![b':']
}

#[verifier::spinoff_prover]
proof fn fourth_name(s: Seq<u8>)
    requires fourth_source(s),
    ensures cross_identifier(cells(entry_word(s,51))), signature_name(cells(entry_word(s,51))),
{
    hide(transpose_source);
    let w = entry_word(s,51);
    assert forall |i:int| 0 <= i < w.len() implies
        97 <= (#[trigger] w[i]) <= 122 || w[i] == 95 by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 ||
            i == 6 || i == 7 || i == 8 || i == 9 || i == 10);
    }
    assert forall |k:int| 0 <= k < 15 implies cells(w) != cells(#[trigger] rule_name(k)) by {
        if k < 12 { rule_width(k); }
        let t = rule_name(k);
        assert(t.len() != w.len() || t[0] != w[0]);
        super::number_progress::cells_same(w,t);
    }
    assert forall |k:int| 0 <= k < syntax_words().len()
        implies cells(w) != cells(#[trigger] syntax_words()[k]) by {
        let t = syntax_words()[k];
        assert(t.len() < 11);
        super::number_progress::cells_same(w,t);
    }
}

#[verifier::spinoff_prover]
proof fn fourth_header(e: Plain, s: Seq<u8>)
    requires cross_input(e,s,49), fourth_source(s), e.l[8] == e.l[5]+28,
        e.h[e.l[12] as int] == seq![(e.l[5]+2) as u64,(e.l[5]+11) as u64],
    ensures cross_source(e,s,50,1,1),
{
    hide(native_spans);
    hide(cross_identifier);
    hide(signature_name);
    hide(entries);
    hide(named_at);
    fourth_name(s);
    swap_identifier(0);
    let t = e.l[5] as int;
    let old = e.h[e.l[12] as int];
    assert(lex_pair(e.h,t,s,2,t+2,native_spans(s,0)[1]));
    assert(lex_pair(e.h,t,s,20,t+11,native_spans(s,0)[10]));
    assert(lex_pair(e.h,t,s,54,t+28,native_spans(s,0)[27]));
    let w = cells(entry_word(s,51));
    assert(w.len() == 11);
    assert(e.h[t+2].len() == 3 && e.h[t+11].len() == 7 && e.h[t+28].len() == 6);
    assert forall |k:int| 0 <= k < old.len() implies e.h[#[trigger] old[k] as int] != w by {
        assert(k == 0 || k == 1);
    }
    assert forall |j:int| 0 <= j < 1 implies cross_identifier(#[trigger] cross_var(s,50,j,1))
        && (forall |u:int| 0 <= u < j ==> #[trigger] cross_var(s,50,u,1) != cross_var(s,50,j,1)) by {
        assert(j == 0);
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn fourth_cost(u: Plain, v: Plain, s: Seq<u8>)
    requires entry_source(u,s,50,1,1), fourth_source(s), u.h[u.l[12] as int].len() == 3,
        entry_allocated(u,v,50,native_spans(s,0)[50].0 as u64),
    ensures ({
        let name = (u.l[5]+52) as u64;
        let vars = entry_names(u.l[5],50,1,1);
        &&& entry_distance(u,name) == 1382 && entry_moves(v,vars,1) == 1011
        &&& v.paid == u.paid+2355 && signature_fee(cells(entry_word(s,51))) == 43
        &&& parameter_ticks(v,vars,1) == 1437
        &&& u.h[name as int] == cells(entry_word(s,51))
        &&& !signature_is_row(cells(entry_word(s,51)))
    }),
{
    hide(valid_identifier);
    hide(absent);
    hide(native_spans);
    let t = u.l[5] as int;
    let vars = entry_names(u.l[5],50,1,1);
    assert(lex_pair(u.h,t,s,102,t+52,native_spans(s,0)[51]));
    assert(lex_pair(u.h,t,s,104,t+53,native_spans(s,0)[52]));
    assert(v.h[t+52].len() == 11 && v.h[t+53].len() == 4);
    assert(cells(signature_row()).len() == 5 && vars[0] == t+53);
    reveal_with_fuel(parameter_bytes,2);
    reveal_with_fuel(parameter_pairs,2);
}

#[verifier::spinoff_prover]
proof fn fourth_units(u: Plain, v: Plain, s: Seq<u8>)
    requires fourth_source(s), entry_allocated(u,v,50,native_spans(s,0)[50].0 as u64),
    ensures v.used <= u.used+45, signature_used(cells(entry_word(s,51))) == 33,
        signature_text(cells(entry_word(s,51))).len() == 15,
        numbered_output(1,0).len() == 19,
{
    hide(entry_word);
    hide(native_spans);
    predicate_diag(native_spans(s,0)[50].0 as u64);
    assert(cells(entry_word(s,51)).len() == 11);
    assert(cells(signature_row()).len() == 5);
    reveal_with_fuel(numbered_text,2);
    reveal_with_fuel(local_values_text,1);
}
}

verus! {
/// The three function handles are the original declarations, including
/// the one just registered. The local is the declaration at 52, not the
/// equally spelled use at 55.
pub(super) open spec fn fourth_prior(u: Plain) -> bool {
    let t = u.l[5] as int;
    &&& u.h[u.l[12] as int] == seq![(t+2) as u64,(t+11) as u64,(t+28) as u64]
    &&& u.h[u.l[13] as int] == seq![1u64,3,3]
}

pub(super) open spec fn fourth_frame(u: Plain, d: Plain, s: Seq<u8>) -> bool {
    &&& walk_frame(d,s) && transpose_slots(d) && d.l[6] == 110 && d.l[18] == 0
    &&& d.h[u.l[12] as int] == u.h[u.l[12] as int] && d.h[u.l[13] as int] == u.h[u.l[13] as int]
    &&& d.l[8] == u.l[5]+52 && d.l[9] == 1 && d.rest == u.rest
    &&& d.h[d.l[27] as int].len() == 0 && cross_slots(u,d) && native_kept(u,d)
    &&& d.h[41] == u.h[41]+signature_text(cells(entry_word(s,51)))+numbered_output(1,0)
    &&& d.h[41].len() == u.h[41].len()+34 && d.h.len() == u.h.len()+16
    &&& d.paid == u.paid+4058 && d.used <= u.used+120
}

#[verifier::spinoff_prover]
proof fn fourth_declare(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, u: Plain, s: Seq<u8>) -> (d: Plain)
    requires entry_code(fs,bytes,w), entry_source(u,s,50,1,1), cross_tables(u,s),
        fourth_source(s), fourth_prior(u), u.h.len()+20 <= u64::MAX,
    ensures u.run(fs,bytes,2393) == Turn::Go(d), fourth_frame(u,d,s),
{
    hide(Plain::run);
    hide(entry_code);
    hide(entry_source);
    hide(entry_allocated);
    hide(entry_moves);
    hide(entry_distance);
    hide(parameter_ticks);
    hide(signature_fee);
    hide(signature_used);
    hide(signature_is_row);
    hide(signature_text);
    hide(numbered_output);
    hide(entries);
    hide(named_at);
    hide(lex_pair);
    hide(cells);
    hide(fourth_source);
    hide(entry_word);
    let (v,d) = entry_body(fs,bytes,w,u,s,50,1,1);
    fourth_cost(u,v,s);
    fourth_units(u,v,s);
    assert(d.h.len() == u.h.len()+16);
    start_frame_at(u,d,s,50,1,1);
    let f = u.l[12] as int;
    assert(d.h[f] == u.h[f] && d.h[f+1] == u.h[f+1]);
    assert(cross_saved(u,d));
    cross_retain(u,d,s);
    assert(d.l[14] < d.l[10]);
    assert(walk_frame(d,s));
    d
}
}

verus! {
/// Reuse the actual third registration. Its first two table entries
/// precede the pending name, so no lookup can be shadowed by an earlier
/// declaration or by the pending entry itself.
#[verifier::spinoff_prover]
proof fn fourth_begin(e: Plain, c: Plain, u: Plain, s: Seq<u8>)
    requires fourth_source(s), cross_input(e,s,49), e.l[8] == e.l[5]+28, e.l[9] == 3,
        cross_written(e,c,s,49), u == (Plain { pc:17, paid:e.paid+383, ..c }),
        fourth_prior(u), u.h.len()+68 <= u64::MAX,
    ensures cross_tables(u,s), entry_source(u,s,50,1,1),
{
    hide(cross_tables);
    hide(entry_source);
    hide(entry_word);
    hide(fourth_source);
    hide(cross_source);
    hide(read_diag);
    let f = e.l[12] as int;
    let t = e.l[5] as int;
    assert(u.h[f] == e.h[f].push(e.l[8]));
    assert(e.h[f].len() == 2);
    assert(ext_equal(e.h[f],seq![(t+2) as u64,(t+11) as u64]));
    fourth_header(e,s);
    cross_entry(e,c,u,s,49,1,1);
}

pub(super) open spec fn fourth_pending(u: Plain, b: Plain, s: Seq<u8>) -> bool {
    let name = (u.l[5]+52) as u64;
    let f = u.l[12] as int;
    &&& cross_input(b,s,65) && cross_ok(b) && cross_slots(u,b) && b.rest == u.rest
    &&& b.l[8] == name && b.l[9] == 1 && b.h[f] == u.h[f] && b.h[f+1] == u.h[f+1]
    &&& b.h[41].len() == u.h[41].len()+242 && b.h.len() == u.h.len()+46
    &&& b.paid <= u.paid+22663 && b.used <= u.used+829
}

#[verifier::spinoff_prover]
proof fn fourth_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, u: Plain, s: Seq<u8>)
    -> (out: (Plain,Plain,nat))
    requires entry_code(fs,bytes,w), mixed_code(fs,bytes,w), entry_source(u,s,50,1,1),
        cross_tables(u,s), fourth_source(s), fourth_prior(u), u.h.len()+68 <= u64::MAX,
    ensures u.run(fs,bytes,2393) == Turn::Go(out.0), fourth_frame(u,out.0,s),
        out.0.run(fs,bytes,out.2) == Turn::Go(out.1),
        body_changed(out.0,out.1,mixed_sum(s,55,0,1,transpose_ops())),
        u.run(fs,bytes,2393+out.2) == Turn::Go(out.1), fourth_pending(u,out.1,s),
{
    hide(Plain::run);
    hide(entry_code);
    hide(mixed_code);
    hide(mixed_sum);
    hide(body_changed);
    hide(transpose_ops);
    hide(entry_source);
    hide(cross_input);
    hide(cross_tables);
    hide(cross_ok);
    hide(walk_frame);
    hide(transpose_source);
    hide(transpose_slots);
    hide(native_kept);
    hide(signature_text);
    hide(numbered_output);
    let d = fourth_declare(fs,bytes,w,u,s);
    let b = transpose_body(fs,bytes,w,d,s);
    let n = choose |n:nat| #[trigger] d.run(fs,bytes,n) == Turn::Go(b);
    u.chain(fs,bytes,2393,d,n);
    let f = u.l[12] as int;
    assert(u.l[13] == f+1) by { reveal(cross_tables); }
    assert(b.h[f] == d.h[f] && d.h[f] == u.h[f]);
    assert(b.h[f+1] == d.h[f+1] && d.h[f+1] == u.h[f+1]);
    (d,b,n)
}
}

verus! {
/// The end cursor is 132 in either case in the parser. The return
/// branch exposes the caller's own locals instead of the parser's.
pub(super) open spec fn fourth_published(fs: Seq<Function>, bytes: Seq<u8>, u: Plain, s: Seq<u8>,
    b: Plain, g: Plain, t: Plain, n: nat) -> bool {
    let f = u.l[12] as int;
    let more = 66 < native_spans(s,0).len();
    &&& cross_written(b,g,s,65) && g.l[6] == 132
    &&& u.run(fs,bytes,2615+n) == Turn::Go(g)
    &&& u.run(fs,bytes,n+if more {2621nat} else {2624nat}) == Turn::Go(t)
    &&& t.h[f] == u.h[f].push((u.l[5]+52) as u64) && t.h[f+1] == u.h[f+1].push(1)
    &&& t.h[41] == b.h[41]+seq![115u64,48,125,10] && t.h[41].len() == u.h[41].len()+246
    &&& t.h.len() == u.h.len()+48 && t.used <= u.used+881
    &&& t.paid <= u.paid+if more {23046int} else {23047int}
    &&& if more {
        t == (Plain {pc:17,paid:b.paid+383,..g})
    } else {
        match u.rest {
            Frames::Above { l,rest,.. } => t == (Plain {id:28,pc:42,depth:3,paid:b.paid+384,
                x:Words::Put(0,Box::new(Words::Empty)),l,rest:*rest,..g}),
            Frames::Bottom => false,
        }
    }
}

#[verifier::spinoff_prover]
proof fn fourth_publish(fs: Seq<Function>, bytes: Seq<u8>, u: Plain, s: Seq<u8>,
    b: Plain, n: nat) -> (out: (Plain,Plain))
    requires cross_code(fs,bytes), fourth_pending(u,b,s), u.run(fs,bytes,2393+n) == Turn::Go(b),
        65 < native_spans(s,0).len(), match u.rest {
            Frames::Above { id, pc, x, .. } => id == 28 && pc == 41 && x == Words::Empty,
            Frames::Bottom => false,
        },
    ensures fourth_published(fs,bytes,u,s,b,out.0,out.1,n),
{
    hide(cross_code);
    hide(Plain::run);
    hide(cross_tables);
    hide(cross_input);
    hide(cross_ok);
    hide(native_spans);
    hide(read_diag);
    let (l,v) = match u.rest {
        Frames::Above { l, rest, .. } => (l,*rest),
        Frames::Bottom => { assert(false); (seq![],Frames::Bottom) },
    };
    let (g,t) = cross_boundary(fs,bytes,b,s,65,l,v);
    predicate_diag(native_spans(s,0)[65].0 as u64);
    u.chain(fs,bytes,2393+n,b,222);
    if 66 < native_spans(s,0).len() {
        u.chain(fs,bytes,2393+n,b,228);
    } else {
        u.chain(fs,bytes,2393+n,b,231);
    }
    (g,t)
}
}

verus! {
/// The prefix has already paid for the third semicolon. Start at its
/// real successor, then chain the finite witness for the literal body.
pub(super) open spec fn fourth_run(fs: Seq<Function>, bytes: Seq<u8>, m: Machine,
    a: Plain, p: Plain, s: Seq<u8>, k: nat, j: nat) -> bool {
    let prefix = k+j+20278;
    let more = 66 < native_spans(s,0).len();
    exists |z:Plain,e:Plain,c:Plain,u:Plain,d:Plain,b:Plain,g:Plain,t:Plain,n:nat|
        #![trigger z.run(fs,bytes,k), cross_written(e,c,s,49),
            fourth_frame(u,d,s), fourth_published(fs,bytes,u,s,b,g,t,n)]
        {
            let len = n + if more {2621nat} else {2624nat};
            &&& poised(fs,500_000_000,m,z) && z.run(fs,bytes,k) == Turn::Go(a)
            &&& z.run(fs,bytes,k+j) == Turn::Go(p)
            &&& z.run(fs,bytes,k+j+20050) == Turn::Go(e) && cross_input(e,s,49)
            &&& cross_written(e,c,s,49) && u == (Plain { pc:17,paid:e.paid+383,..c })
            &&& z.run(fs,bytes,prefix) == Turn::Go(u) && fourth_prior(u) && u.rest == p.rest
            &&& u.run(fs,bytes,2393) == Turn::Go(d) && fourth_frame(u,d,s)
            &&& d.run(fs,bytes,n) == Turn::Go(b) && fourth_pending(u,b,s)
            &&& body_changed(d,b,mixed_sum(s,55,0,1,transpose_ops()))
            &&& fourth_published(fs,bytes,u,s,b,g,t,n) && g.rest == p.rest
            &&& t.h.len() <= p.h.len()+197 && t.used <= p.used+3675
            &&& t.paid <= p.paid+if more {56922int} else {56923int}
            &&& within(500_000_000,t) && z.run(fs,bytes,prefix+len) == Turn::Go(t)
            &&& surely(fs,bytes,500_000_000,m,prefix+len,Turn::Go(t))
        }
}

#[verifier::spinoff_prover]
proof fn fourth_chain(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Machine,
    z: Plain, a: Plain, p: Plain, s: Seq<u8>, table: Seq<u8>, k: nat, j: nat,
    e: Plain, c: Plain, u: Plain)
    requires poised(fs,500_000_000,m,z), z.run(fs,bytes,k) == Turn::Go(a),
        z.run(fs,bytes,k+j) == Turn::Go(p), comparison(a,p,s,table), table.len() == GENESIS_BYTES,
        carried_layout(p), fourth_source(s), cross_code(fs,bytes), entry_code(fs,bytes,w),
        mixed_code(fs,bytes,w), z.run(fs,bytes,k+j+20050) == Turn::Go(e),
        cross_input(e,s,49), e.l[8] == e.l[5]+28, e.l[9] == 3, cross_written(e,c,s,49),
        u == (Plain { pc:17,paid:e.paid+383,..c }), fourth_prior(u), u.rest == p.rest,
        z.run(fs,bytes,k+j+20278) == Turn::Go(u), u.h.len() <= p.h.len()+149,
        u.used <= p.used+2794, u.paid == p.paid+33876,
    ensures fourth_run(fs,bytes,m,a,p,s,k,j),
        fifth_source(s) && nest_code(fs,bytes) ==> fifth_run(fs,bytes,m,a,p,s,k,j),
{
    hide(Plain::run);
    hide(poised);
    hide(surely);
    hide(cross_code);
    hide(entry_code);
    hide(mixed_code);
    hide(entry_source);
    hide(cross_input);
    hide(cross_tables);
    hide(fourth_frame);
    hide(fourth_prior);
    hide(mixed_sum);
    hide(body_changed);
    hide(transpose_ops);
    hide(native_spans);
    hide(entry_word);
    hide(native_kept);
    hide(body_tables);
    hide(read_diag);
    fourth_begin(e,c,u,s);
    let (d,b,n) = fourth_body(fs,bytes,w,u,s);
    let (g,t) = fourth_publish(fs,bytes,u,s,b,n);
    let more = 66 < native_spans(s,0).len();
    let len = n + if more {2621nat} else {2624nat};
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,t));
    z.chain(fs,bytes,k+j+20278,u,len);
    carry(fs,bytes,500_000_000,m,z,Turn::Go(t),k+j+20278+len);
    if fifth_source(s) && nest_code(fs,bytes) {
        assert(more);
        fifth_link(fs,bytes,w,m,z,a,p,s,table,k,j,u,b,g,t,n);
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn fourth_link(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Machine,
    z: Plain, a: Plain, p: Plain, s: Seq<u8>, table: Seq<u8>, k: nat, j: nat, r: Plain,
    d: Plain, x: Plain, y: Plain, e: Plain, c: Plain, u: Plain)
    requires poised(fs,500_000_000,m,z), z.run(fs,bytes,k) == Turn::Go(a),
        z.run(fs,bytes,k+j) == Turn::Go(p), comparison(a,p,s,table), table.len() == GENESIS_BYTES,
        carried_layout(p), cross_code(fs,bytes), start_code(fs,bytes,w), walk_code(fs,bytes,w),
        placed_code(fs,bytes), fourth_source(s), z.run(fs,bytes,k+j+8464) == Turn::Go(r),
        third_segment(fs,bytes,r,s,d,x,y,e), third_published(fs,bytes,r,s,e,c,u),
        z.run(fs,bytes,k+j+20278) == Turn::Go(u), cross_slots(p,r), r.rest == p.rest,
        u.h[p.l[12] as int] == seq![(p.l[5]+2) as u64,(p.l[5]+11) as u64,(p.l[5]+28) as u64],
        u.h[p.l[12]+1] == seq![1u64,3,3], u.h.len() <= p.h.len()+149,
        u.used <= p.used+2794, u.paid == p.paid+33876,
    ensures fourth_run(fs,bytes,m,a,p,s,k,j),
        fifth_source(s) && nest_code(fs,bytes) ==> fifth_run(fs,bytes,m,a,p,s,k,j),
{
    hide(Plain::run);
    hide(poised);
    hide(comparison);
    hide(carried_layout);
    hide(cross_code);
    hide(walk_code);
    hide(placed_code);
    hide(entry_code);
    hide(decimal_entry);
    hide(decimal_suffix_code);
    hide(cross_tables);
    hide(cross_ok);
    hide(third_frame);
    hide(walk_sum);
    hide(placed_cost);
    hide(native_spans);
    hide(native_kept);
    hide(cells);
    hide(entry_word);
    hide(read_diag);
    hide(fourth_run);
    z.chain(fs,bytes,k+j+8464,r,11586);
    assert(u.l[13] == u.l[12]+1) by { reveal(cross_tables); }
    assert(fourth_prior(u));
    fourth_chain(fs,bytes,w,m,z,a,p,s,table,k,j,e,c,u);
}
}

verus! {
/// Start on the LF after the third semicolon. Only these 113 bytes
/// are constrained here, including the LF at offset 508.
pub(super) open spec fn fourth_literal(s: Seq<u8>) -> bool {
    &&& s.len() >= 509
    &&& s.subrange(396,422) == "\n\nfn m_transpose word | :\n".spec_bytes()
    &&& s.subrange(422,456) == "  word 7 47851476196393130 m_swap\n".spec_bytes()
    &&& s.subrange(456,484) == "  14 225176545447116 m_swap\n".spec_bytes()
    &&& s.subrange(484,509) == "  28 4042322160 m_swap\n;\n".spec_bytes()
}

/// Relate each source slice to its characters before applying the
/// actual word scanner. No offsets in the suffix enter this relation.
proof fn slice_ascii(s: Seq<u8>, i: int, j: int, text: &str)
    requires 0 <= i <= j <= s.len(), vstd::string::is_ascii(text),
        s.subrange(i,j) == text.spec_bytes(),
    ensures forall |k:int| i <= k < j ==> #[trigger] s[k] == text@[k-i] as u8,
{
    vstd::string::is_ascii_spec_bytes(text);
    assert(text.spec_bytes().len() == j-i);
    assert(text@.len() == j-i);
    assert forall |k:int| i <= k < j implies #[trigger] s[k] == text@[k-i] as u8 by {
        assert(0 <= k-i < text@.len());
        assert(s.subrange(i,j)[k-i] == s[k]);
        assert(text.spec_bytes()[k-i] == text@[k-i] as u8);
        assert(text.spec_bytes()[k-i] == s.subrange(i,j)[k-i]);
    }
}

#[verifier::spinoff_prover]
proof fn slice_header(s: Seq<u8>)
    requires row_alphabet(s), fourth_literal(s), predicate_cursor(s,50,396),
    ensures predicate_cursor(s,55,421), s[421] == 10,
        native_spans(s,0)[50] == (398int,400int), native_spans(s,0)[51] == (401int,412int),
        native_spans(s,0)[52] == (413int,417int), native_spans(s,0)[53] == (418int,419int),
        native_spans(s,0)[54] == (420int,421int),
        entry_word(s,50) == seq![b'f',b'n'],
        entry_word(s,51) == seq![b'm',b'_',b't',b'r',b'a',b'n',b's',b'p',b'o',b's',b'e'],
        entry_word(s,52) == swap_slot(0), entry_word(s,53) == seq![b'|'], entry_word(s,54) == seq![b':'],
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("\n\nfn m_transpose word | :\n");
    slice_ascii(s,396,422,"\n\nfn m_transpose word | :\n");
    note_space(s,50,396);
    predicate_next(s,50,398,400);
    predicate_next(s,51,401,412);
    predicate_next(s,52,413,417);
    predicate_next(s,53,418,419);
    predicate_next(s,54,420,421);
    assert(ext_equal(s.subrange(398,400),seq![b'f',b'n']));
    assert(ext_equal(s.subrange(401,412),seq![b'm',b'_',b't',b'r',b'a',b'n',b's',b'p',b'o',b's',b'e']));
    assert(ext_equal(s.subrange(413,417),swap_slot(0)));
    assert(ext_equal(s.subrange(418,419),seq![b'|']));
    assert(ext_equal(s.subrange(420,421),seq![b':']));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn slice_first(s: Seq<u8>)
    requires row_alphabet(s), fourth_literal(s), predicate_cursor(s,55,421), s[421] == 10,
    ensures predicate_cursor(s,59,455), s[455] == 10,
        native_spans(s,0)[55] == (424int,428int), native_spans(s,0)[56] == (429int,430int),
        native_spans(s,0)[57] == (431int,448int), native_spans(s,0)[58] == (449int,455int),
        entry_word(s,55) == swap_slot(0), entry_word(s,56) == seq![b'7'],
        entry_word(s,57) == seq![b'4',b'7',b'8',b'5',b'1',b'4',b'7',b'6',b'1',b'9',b'6',b'3',b'9',b'3',b'1',b'3',b'0'],
        entry_word(s,58) == seq![b'm',b'_',b's',b'w',b'a',b'p'],
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("  word 7 47851476196393130 m_swap\n");
    slice_ascii(s,422,456,"  word 7 47851476196393130 m_swap\n");
    note_space(s,55,421);
    note_space(s,55,422);
    predicate_next(s,55,424,428);
    predicate_next(s,56,429,430);
    predicate_next(s,57,431,448);
    predicate_next(s,58,449,455);
    assert(ext_equal(s.subrange(424,428),swap_slot(0)));
    assert(ext_equal(s.subrange(429,430),seq![b'7']));
    assert(ext_equal(s.subrange(431,448),
        seq![b'4',b'7',b'8',b'5',b'1',b'4',b'7',b'6',b'1',b'9',b'6',b'3',b'9',b'3',b'1',b'3',b'0']));
    assert(ext_equal(s.subrange(449,455),seq![b'm',b'_',b's',b'w',b'a',b'p']));
}

#[verifier::spinoff_prover]
proof fn slice_second(s: Seq<u8>)
    requires row_alphabet(s), fourth_literal(s), predicate_cursor(s,59,455), s[455] == 10,
    ensures predicate_cursor(s,62,483), s[483] == 10,
        native_spans(s,0)[59] == (458int,460int), native_spans(s,0)[60] == (461int,476int),
        native_spans(s,0)[61] == (477int,483int), entry_word(s,59) == seq![b'1',b'4'],
        entry_word(s,60) == seq![b'2',b'2',b'5',b'1',b'7',b'6',b'5',b'4',b'5',b'4',b'4',b'7',b'1',b'1',b'6'],
        entry_word(s,61) == seq![b'm',b'_',b's',b'w',b'a',b'p'],
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("  14 225176545447116 m_swap\n");
    slice_ascii(s,456,484,"  14 225176545447116 m_swap\n");
    note_space(s,59,455);
    note_space(s,59,456);
    predicate_next(s,59,458,460);
    predicate_next(s,60,461,476);
    predicate_next(s,61,477,483);
    assert(ext_equal(s.subrange(458,460),seq![b'1',b'4']));
    assert(ext_equal(s.subrange(461,476),
        seq![b'2',b'2',b'5',b'1',b'7',b'6',b'5',b'4',b'5',b'4',b'4',b'7',b'1',b'1',b'6']));
    assert(ext_equal(s.subrange(477,483),seq![b'm',b'_',b's',b'w',b'a',b'p']));
}

#[verifier::spinoff_prover]
proof fn slice_last(s: Seq<u8>)
    requires row_alphabet(s), fourth_literal(s), predicate_cursor(s,62,483), s[483] == 10,
    ensures predicate_cursor(s,66,509),
        native_spans(s,0)[62] == (486int,488int), native_spans(s,0)[63] == (489int,499int),
        native_spans(s,0)[64] == (500int,506int), native_spans(s,0)[65] == (507int,508int),
        entry_word(s,62) == seq![b'2',b'8'],
        entry_word(s,63) == seq![b'4',b'0',b'4',b'2',b'3',b'2',b'2',b'1',b'6',b'0'],
        entry_word(s,64) == seq![b'm',b'_',b's',b'w',b'a',b'p'], entry_word(s,65) == seq![b';'],
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("  28 4042322160 m_swap\n;\n");
    slice_ascii(s,484,509,"  28 4042322160 m_swap\n;\n");
    note_space(s,62,483);
    note_space(s,62,484);
    predicate_next(s,62,486,488);
    predicate_next(s,63,489,499);
    predicate_next(s,64,500,506);
    predicate_next(s,65,507,508);
    note_space(s,66,508);
    assert(ext_equal(s.subrange(486,488),seq![b'2',b'8']));
    assert(ext_equal(s.subrange(489,499),seq![b'4',b'0',b'4',b'2',b'3',b'2',b'2',b'1',b'6',b'0']));
    assert(ext_equal(s.subrange(500,506),seq![b'm',b'_',b's',b'w',b'a',b'p']));
    assert(ext_equal(s.subrange(507,508),seq![b';']));
}
}

verus! {
/// In particular the three call sites and the two occurrences of
/// "word" have distinct offsets, even when their contents agree.
pub(super) open spec fn fourth_spans(s: Seq<u8>) -> bool {
    let a = native_spans(s,0);
    &&& a.len() >= 66 && a.skip(66) == native_spans(s,509)
    &&& a[50] == (398int,400int) && a[51] == (401int,412int)
    &&& a[52] == (413int,417int) && a[53] == (418int,419int) && a[54] == (420int,421int)
    &&& a[55] == (424int,428int) && a[56] == (429int,430int)
    &&& a[57] == (431int,448int) && a[58] == (449int,455int)
    &&& a[59] == (458int,460int) && a[60] == (461int,476int)
    &&& a[61] == (477int,483int) && a[62] == (486int,488int)
    &&& a[63] == (489int,499int) && a[64] == (500int,506int)
    &&& a[65] == (507int,508int)
}

#[verifier::spinoff_prover]
proof fn slice_words(s: Seq<u8>)
    requires row_alphabet(s), first_read_prefix(s), between_source(s), swap_source(s),
        predicate_cursor(s,50,396), fourth_literal(s),
    ensures fourth_source(s), fourth_spans(s),
{
    hide(native_spans);
    hide(entry_word);
    hide(fourth_literal);
    body_head_spans(s);
    assert(entry_word(s,1) == seq![b'n',b'o',b't']) by {
        assert(native_spans(s,0)[1] == (4int,7int));
        assert(ext_equal(s.subrange(4,7),seq![b'n',b'o',b't']));
        reveal(entry_word);
    }
    slice_header(s);
    slice_first(s);
    slice_second(s);
    slice_last(s);
}
}

verus! {
/// Inspect the Text operand before the wrapper is appended. The
/// existing spelling-based theorem also applies to other separators.
pub(super) open spec fn fourth_column(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& third_column(fs,bytes)
    &&& match fs[18].code@[0].kind {
        Kind::Text { start,end } => fourth_literal(bytes.subrange(start as int,end as int)),
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn slice_machine(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>)
    requires machine_code(fs,bytes,source,wrapper,header), row_alphabet(source+wrapper),
        fourth_column(fs,bytes),
    ensures fourth_source(source+wrapper), fourth_spans(source+wrapper),
{
    hide(native_spans);
    hide(row_alphabet);
    hide(swap_source);
    hide(between_source);
    hide(first_read_prefix);
    hide(fourth_source);
    hide(fourth_spans);
    hide(arithmetic_code);
    hide(native_tail_code);
    let s = source+wrapper;
    assert(fourth_literal(source)) by {
        match fs[18].code@[0].kind {
            Kind::Text { start,end } => {
                assert(source == bytes.subrange(start as int,end as int));
            },
            _ => {},
        }
    }
    assert(ext_equal(s.subrange(396,422),source.subrange(396,422)));
    assert(ext_equal(s.subrange(422,456),source.subrange(422,456)));
    assert(ext_equal(s.subrange(456,484),source.subrange(456,484)));
    assert(ext_equal(s.subrange(484,509),source.subrange(484,509)));
    predicate_from_text(fs,bytes,source,wrapper,header);
    note_from_text(fs,bytes,source,wrapper,header);
    assert(50 <= native_spans(s,0).len()) by { reveal(swap_source); }
    slice_words(s);
}
}

verus! {
/// While compiling a block, the old nesting buffer may change as well
/// as the output. The locations of both and the caller stay fixed.
pub(super) open spec fn nest_saved(p: Plain, q: Plain) -> bool {
    &&& body_preserved(p,q) && cross_slots(p,q)
    &&& q.l[8] == p.l[8] && q.l[9] == p.l[9] && q.rest == p.rest
}

#[verifier::spinoff_prover]
proof fn nest_preserve(p: Plain, q: Plain, s: Seq<u8>)
    requires walk_frame(p,s), nest_saved(p,q), q.id == 27, q.pc == 142, q.depth == 4,
        q.x == Words::Empty, q.l[18] <= 128,
    ensures walk_frame(q,s), q.h[p.l[12] as int] == p.h[p.l[12] as int],
        q.h[p.l[13] as int] == p.h[p.l[13] as int], q.h[p.l[10] as int] == p.h[p.l[10] as int],
{
    hide(cells);
    body_retain(p,q,s);
    let n = p.l[3] as int;
    let t = p.l[5] as int;
    let f = p.l[12] as int;
    assert(q.h[n] == p.h[n] && q.h[n+1] == p.h[n+1]);
    assert forall |j:int| 0 <= j < 15 implies #[trigger] entry_at(q.h,n,j) by {
        assert(entry_at(p.h,n,j));
        let k = name_handle(n,j);
        assert(n+1 < k && k+1 < t);
        assert(q.h[k] == p.h[k] && q.h[k+1] == p.h[k+1]);
    }
    assert(q.h[f] == p.h[f] && q.h[f+1] == p.h[f+1]);
    assert forall |j:int| 0 <= j < q.h[f].len() implies held(q.h,#[trigger] q.h[f][j]) by {}
}

/// Compose straight and control steps. Only a balanced block gives
/// the stronger relation used to finish an ordinary function.
#[verifier::spinoff_prover]
pub(super) proof fn nest_chain(p: Plain, q: Plain, r: Plain)
    requires p.l.len() == 30, held(p.h,p.l[27]),
        nest_saved(p,q) || walk_saved(p,q), nest_saved(q,r) || walk_saved(q,r),
    ensures nest_saved(p,r),
        r.h[p.l[27] as int] == p.h[p.l[27] as int] ==> walk_saved(p,r),
{
    assert forall |j:int| 0 <= j < p.h.len() && j != 41 && j != p.l[27]
        implies #[trigger] r.h[j] == p.h[j] by {
        assert(q.h[j] == p.h[j] && r.h[j] == q.h[j]);
    }
    if r.h[p.l[27] as int] == p.h[p.l[27] as int] {
        assert forall |j:int| 0 <= j < p.h.len() && j != 41
            implies #[trigger] r.h[j] == p.h[j] by {
            if j == p.l[27] { assert(r.h[j] == p.h[j]); }
        }
    }
}

#[verifier::spinoff_prover]
proof fn nest_word(p: Plain, s: Seq<u8>, i: int, k: u64)
    requires walk_frame(p,s), p.l[6] == 2*i, 0 <= i < native_spans(s,0).len(),
        k < 7, entry_word(s,i) == syntax_words()[k as int],
    ensures entry_first(p,p.l[5],s,i), control_key(k,p.h[p.l[5]+1+i]),
        k == 3 ==> p.h[p.l[5]+1+i] == seq![101u64,110,100],
{
    let t = p.l[5] as int;
    body_at_cursor(p,s,i);
    assert(lex_pair(p.h,t,s,2*i,t+1+i,native_spans(s,0)[i]));
    if k == 3 {
        assert(ext_equal(cells(syntax_words()[3]),seq![101u64,110,100]));
    }
}
}

verus! {
/// The scan checks whether a loop exists, in table order. It does not
/// resolve which Rust loop a break will leave when the program runs.
pub(super) open spec fn nest_ready(s: Seq<u8>, i: int, k: u64, d: u64,
    stack: Seq<u64>, j: int) -> bool {
    &&& 0 <= i < native_spans(s,0).len()
    &&& k == 0 || k == 1 || k == 3 || k == 5
    &&& entry_word(s,i) == syntax_words()[k as int]
    &&& d == control_need(k)
    &&& stack.len() <= 64
    &&& k <= 1 ==> stack.len() < 64
    &&& k == 3 ==> stack.len() > 0
    &&& k == 5 ==> loop_stop(stack,0,j) && j < stack.len()
}

pub(super) open spec fn nest_code(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& body_scan_code(fs) && read_head_code(fs,bytes) && first_key_code(fs) && nt_helpers(fs)
    &&& control_code(fs,bytes) && end_code(fs,bytes) && else_code(fs,bytes) && break_code(fs,bytes)
}

pub(super) open spec fn nest_next(stack: Seq<u64>, k: u64) -> Seq<u64> {
    if k <= 1 { stack.push(k) }
    else if k == 3 { stack.take(stack.len()-1) }
    else { stack }
}

pub(super) open spec fn nest_cost(s: Seq<u8>, i: int, k: u64, j: int) -> WalkCost {
    let diag = read_diag(native_spans(s,0)[i].0 as u64).len() as int;
    if k <= 1 {
        WalkCost { height:0, handles:2, moves:(145+17*k) as nat, paid:234+30*k,
            text:control_text(k).push(10), used:diag+control_used(k) }
    } else if k == 3 {
        WalkCost { height:0, handles:2, moves:207, paid:344,
            text:seq![125u64,10], used:diag+3 }
    } else {
        WalkCost { height:0, handles:2, moves:(242+17*j) as nat, paid:404+30*j,
            text:cells(branch_literal(5)).push(10), used:diag+13 }
    }
}

/// Each step re-enters the real parser with the next pair. The caller
/// supplies the first marker index for break, not an execution result.
#[verifier::spinoff_prover]
pub(super) proof fn nest_one(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>,
    i: int, k: u64, j: int) -> (q: Plain)
    requires nest_code(fs,bytes), walk_frame(p,s), p.l[6] == 2*i, p.h.len()+2 <= u64::MAX,
        nest_ready(s,i,k,p.l[18],p.h[p.l[27] as int],j),
    ensures walk_frame(q,s), nest_saved(p,q), q.l[6] == 2*(i+1),
        q.l[7] == native_spans(s,0)[i].0, q.l[15] == p.l[5]+1+i, q.l[19] == k,
        k == 5 ==> q.l[26] == j,
        q.h[q.l[27] as int] == nest_next(p.h[p.l[27] as int],k),
        p.run(fs,bytes,nest_cost(s,i,k,j).moves) == Turn::Go(q),
        p.leads(fs,bytes,Turn::Go(q)), walk_effect(p,q,nest_cost(s,i,k,j)),
{
    hide(Plain::run);
    hide(body_scan_code);
    hide(read_head_code);
    hide(first_key_code);
    hide(nt_helpers);
    hide(control_code);
    hide(end_code);
    hide(else_code);
    hide(break_code);
    hide(entries);
    hide(cells);
    hide(control_literal);
    hide(branch_literal);
    hide(branch_error);
    hide(read_diag);
    let a = p.h[41];
    let stack = p.h[p.l[27] as int];
    let pos = native_spans(s,0)[i].0 as u64;
    let token = (p.l[5]+1+i) as u64;
    nest_word(p,s,i,k);
    let q = if k <= 1 {
        let r = control_item(fs,bytes,p,pos,token,k);
        let x = control_text(k);
        assert(ext_equal((a+x).push(10),a+x.push(10)));
        r
    } else if k == 3 {
        let r = end_item(fs,bytes,p,pos,token);
        assert(ext_equal(a.push(125).push(10),a+seq![125u64,10]));
        r
    } else {
        let (u,r) = branch_item(fs,bytes,p,pos,token,5);
        if u < j { assert(stack[u] != 1); }
        if j < u { assert(stack[j] != 1); }
        assert(u == j);
        let x = cells(branch_literal(5));
        assert(ext_equal((a+x).push(10),a+x.push(10)));
        r
    };
    assert(nest_saved(p,q));
    assert(p.run(fs,bytes,nest_cost(s,i,k,j).moves) == Turn::Go(q));
    nest_preserve(p,q,s);
    q
}
}

verus! {
/// The actual three-token guard in m_count. Closing the if restores
/// the surrounding loop, so straight-line assignments can follow.
#[verifier::spinoff_prover]
pub(super) proof fn nest_guard(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, s: Seq<u8>,
    i: int) -> (r: Plain)
    requires nest_code(fs,bytes), walk_frame(p,s), p.l[6] == 2*i, p.h.len()+6 <= u64::MAX,
        p.h[p.l[27] as int] == seq![1u64], p.l[18] == 1, 0 <= i, i+2 < native_spans(s,0).len(),
        entry_word(s,i) == syntax_words()[0], entry_word(s,i+1) == syntax_words()[5],
        entry_word(s,i+2) == syntax_words()[3],
    ensures p.run(fs,bytes,594) == Turn::Go(r), p.leads(fs,bytes,Turn::Go(r)),
        walk_frame(r,s), walk_saved(p,r), r.h[r.l[27] as int] == seq![1u64],
        r.l[6] == 2*(i+3), r.l[18] == 0, r.paid == p.paid+982, r.h.len() == p.h.len()+6,
        r.used == p.used+36+read_diag(native_spans(s,0)[i].0 as u64).len()
            +read_diag(native_spans(s,0)[i+1].0 as u64).len()
            +read_diag(native_spans(s,0)[i+2].0 as u64).len(),
        r.h[41] == p.h[41]+(control_text(0).push(10)+cells(branch_literal(5)).push(10)+seq![125u64,10]),
{
    hide(nest_code);
    hide(Plain::run);
    hide(cells);
    hide(read_diag);
    hide(control_literal);
    hide(branch_literal);
    hide(entries);
    hide(named_at);
    let a = nest_one(fs,bytes,p,s,i,0,0);
    let stack = a.h[a.l[27] as int];
    assert(stack.len() == 2 && stack[0] == 1 && stack[1] == 0);
    assert(loop_stop(stack,0,0));
    let b = nest_one(fs,bytes,a,s,i+1,5,0);
    let r = nest_one(fs,bytes,b,s,i+2,3,0);
    assert(ext_equal(stack.take(1),seq![1u64]));
    nest_chain(p,a,b);
    nest_chain(p,b,r);
    p.chain(fs,bytes,145,a,242);
    p.chain(fs,bytes,387,b,207);
    let text = control_text(0).push(10)+cells(branch_literal(5)).push(10)+seq![125u64,10];
    assert(ext_equal(r.h[41],p.h[41]+text));
    r
}
}

verus! {
pub(super) open spec fn count_name() -> Seq<u8> {
    seq![b'c',b'o',b'u',b'n',b't']
}

/// Original word indices, including the declarations read by the body.
pub(super) open spec fn count_source(s: Seq<u8>) -> bool {
    &&& s.len() <= u64::MAX && 90 < native_spans(s,0).len()
    &&& entry_word(s,1) == seq![b'n',b'o',b't']
    &&& entry_word(s,68) == swap_slot(0) && entry_word(s,70) == count_name()
    &&& entry_word(s,72) == syntax_words()[1]
    &&& entry_word(s,73) == swap_slot(0) && entry_word(s,74) == entry_word(s,1)
    &&& entry_word(s,75) == syntax_words()[0] && entry_word(s,76) == syntax_words()[5]
    &&& entry_word(s,77) == syntax_words()[3]
    &&& entry_word(s,78) == swap_slot(0) && entry_word(s,79) == swap_slot(0)
    &&& entry_word(s,80) == seq![b'1'] && entry_word(s,81) == seq![b'm',b'i',b'n',b'u',b's']
    &&& entry_word(s,82) == seq![b'm',b'e',b'e',b't']
    &&& entry_word(s,83) == seq![b'>']+swap_slot(0)
    &&& entry_word(s,84) == count_name() && entry_word(s,85) == seq![b'1']
    &&& entry_word(s,86) == seq![b'p',b'l',b'u',b's'] && entry_word(s,87) == seq![b'>']+count_name()
    &&& entry_word(s,88) == syntax_words()[3] && entry_word(s,89) == count_name()
    &&& entry_word(s,90) == seq![b';']
}

pub(super) open spec fn count_slots(p: Plain) -> bool {
    let t = p.l[5] as int;
    &&& p.h[p.l[10] as int] == entry_names(p.l[5],66,2,1)
    &&& p.h[p.l[12] as int] == seq![(t+2) as u64,(t+11) as u64,(t+28) as u64,(t+52) as u64]
    &&& p.h[p.l[13] as int] == seq![1u64,3,3,1]
}

spec fn count_locals(p: Plain) -> bool {
    let v = p.h[p.l[10] as int];
    &&& v.len() == 2 && p.h[v[0] as int] == cells(swap_slot(0))
    &&& p.h[v[1] as int] == cells(count_name())
}

#[verifier::spinoff_prover]
proof fn count_identity()
    ensures cross_identifier(cells(count_name())),
{
    let w = count_name();
    assert forall |j:int| 0 <= j < w.len() implies 97 <= (#[trigger] w[j]) <= 122 by {
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4);
    }
    assert forall |k:int| 0 <= k < 15 implies cells(w) != cells(#[trigger] rule_name(k)) by {
        if k < 12 { rule_width(k); }
        assert(rule_name(k)[0] != b'c');
        super::number_progress::cells_same(w,rule_name(k));
    }
    assert forall |k:int| 0 <= k < syntax_words().len()
        implies cells(w) != cells(#[trigger] syntax_words()[k]) by {
        assert(syntax_words()[k][0] != b'c');
        super::number_progress::cells_same(w,syntax_words()[k]);
    }
}

#[verifier::spinoff_prover]
proof fn count_bind(p: Plain, s: Seq<u8>)
    requires count_source(s), walk_frame(p,s), count_slots(p),
    ensures count_locals(p), walk_valid(p,s,73,0,WalkStep::Read(0)),
        walk_valid(p,s,74,1,WalkStep::Call(0,1)),
{
    hide(entries);
    hide(named_at);
    hide(native_spans);
    let t = p.l[5] as int;
    assert(lex_pair(p.h,t,s,2,t+2,native_spans(s,0)[1]));
    assert(lex_pair(p.h,t,s,136,t+69,native_spans(s,0)[68]));
    assert(lex_pair(p.h,t,s,140,t+71,native_spans(s,0)[70]));
    swap_identifier(0);
    between_identifier(entry_word(s,1));
    let v = p.h[p.l[10] as int];
    assert forall |j:int| 0 <= j < v.len() implies p.h[#[trigger] v[j] as int] != cells(entry_word(s,1)) by {
        assert(j == 0 || j == 1);
        assert(p.h[v[j] as int].len() != 3);
    }
}

#[verifier::spinoff_prover]
proof fn count_write(p: Plain, s: Seq<u8>, i: int, j: u64)
    requires count_locals(p), count_source(s), walk_frame(p,s), (i == 83 && j == 0) || (i == 87 && j == 1),
    ensures mixed_valid(p,s,i,1,BodyStep::Store(j)),
        placed_key(s,i) == cells(if j == 0 { swap_slot(0) } else { count_name() }),
{
    hide(named_at);
    hide(entries);
    hide(native_spans);
    let t = p.l[5] as int;
    let span = native_spans(s,0)[i];
    let word = if j == 0 { swap_slot(0) } else { count_name() };
    assert(lex_pair(p.h,t,s,2*i,t+1+i,span));
    assert(entry_word(s,i) == seq![b'>']+word);
    assert(entry_word(s,i)[0] == b'>');
    assert(s[span.0] == b'>');
    assert(ext_equal(s.subrange(span.0+1,span.1),word)) by {
        assert(ext_equal(s.subrange(span.0+1,span.1),entry_word(s,i).drop_first()));
    }
    let v = p.h[p.l[10] as int];
    assert forall |k:int| 0 <= k < j implies p.h[#[trigger] v[k] as int] != placed_key(s,i) by {
        assert(k == 0 && j == 1);
        assert(p.h[v[k] as int].len() == 4 && cells(word).len() == 5);
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn count_binary(p: Plain, s: Seq<u8>, i: int, d: u64, k: u64)
    requires count_locals(p), count_source(s), (i == 81 && d == 3 && k == 1)
        || (i == 82 && d == 2 && k == 7) || (i == 86 && d == 2 && k == 0),
    ensures walk_valid(p,s,i,d,WalkStep::Binary(k)), binary_cells((d-2) as u64,k) <= 57,
        binary_text((d-2) as u64,k).len() == (if k == 7 {30int} else {44int}),
{
    hide(native_spans);
    let v = p.h[p.l[10] as int];
    let w = entry_word(s,i);
    rule_width(k as int);
    assert(rule_name(k as int) == w);
    assert forall |u:int| 0 <= u < k implies #[trigger] rule_name(u) != w by {
        rule_width(u);
        if k == 7 { assert(rule_name(u)[0] != b'm' || rule_name(u)[1] != b'e'); }
    }
    assert forall |u:int| 0 <= u < syntax_words().len()
        implies #[trigger] syntax_words()[u] != w by {
        assert(syntax_words()[u].len() != w.len() || syntax_words()[u][0] != w[0]);
    }
    assert forall |u:int| 0 <= u < v.len() implies p.h[#[trigger] v[u] as int] != cells(w) by {
        assert(u == 0 || u == 1);
        assert(p.h[v[u] as int][0] != cells(w)[0]);
    }
    assert(rule_expr(k as int).len() == if k == 7 {3int} else {17int});
}

pub(super) open spec fn count_test() -> Seq<WalkStep> {
    seq![WalkStep::Read(0),WalkStep::Call(0,1)]
}

pub(super) open spec fn count_ops() -> Seq<BodyStep> {
    seq![BodyStep::Word(WalkStep::Read(0)),BodyStep::Word(WalkStep::Read(0)),BodyStep::Decimal,
        BodyStep::Word(WalkStep::Binary(1)),BodyStep::Word(WalkStep::Binary(7)),BodyStep::Store(0),
        BodyStep::Word(WalkStep::Read(1)),BodyStep::Decimal,
        BodyStep::Word(WalkStep::Binary(0)),BodyStep::Store(1)]
}

#[verifier::spinoff_prover]
proof fn count_values(p: Plain, s: Seq<u8>)
    requires count_locals(p), count_source(s),
    ensures walk_valid(p,s,78,0,WalkStep::Read(0)), walk_valid(p,s,79,1,WalkStep::Read(0)),
        walk_valid(p,s,84,0,WalkStep::Read(1)), walk_valid(p,s,89,0,WalkStep::Read(1)),
        mixed_valid(p,s,80,2,BodyStep::Decimal), mixed_valid(p,s,85,1,BodyStep::Decimal),
{
    hide(native_spans);
    swap_identifier(0);
    count_identity();
    let v = p.h[p.l[10] as int];
    assert forall |u:int| 0 <= u < 1 implies p.h[#[trigger] v[u] as int] != cells(count_name()) by {
        assert(u == 0);
    }
    assert forall |u:int| 0 <= u < v.len() implies ({
        let name = p.h[#[trigger] v[u] as int];
        0 < name.len() && 97 <= name[0] <= 122
    }) by {
        assert(u == 0 || u == 1);
    }
    literal_roundtrip(1);
    assert(ext_equal(decimal(1),seq![b'1']));
}
}

verus! {
/// The two stores consume a value each and change different locals.
/// Both numerals are the original one-byte decimal, not an assumed parse.
#[verifier::spinoff_prover]
proof fn count_plan(p: Plain, s: Seq<u8>)
    requires count_source(s), walk_frame(p,s), count_slots(p),
    ensures walk_plan(p,s,73,0,count_test()), mixed_plan(p,s,78,0,2,count_ops()),
        walk_plan(p,s,89,0,seq![WalkStep::Read(1)]),
{
    hide(walk_valid);
    hide(binary_cells);
    hide(binary_text);
    hide(read_cells);
    hide(read_text);
    hide(assign_text);
    hide(decimal);
    hide(read_diag);
    hide(function_text);
    hide(native_spans);
    hide(entry_word);
    hide(cells);
    hide(entries);
    hide(placed_target);
    hide(placed_key);
    hide(decimal_text);
    hide(crate::numeral);
    count_bind(p,s);
    count_values(p,s);
    count_write(p,s,83,0);
    count_write(p,s,87,1);
    count_binary(p,s,81,3,1);
    count_binary(p,s,82,2,7);
    count_binary(p,s,86,2,0);
    reveal_with_fuel(walk_plan,3);
    reveal_with_fuel(mixed_plan,11);
}

#[verifier::spinoff_prover]
proof fn count_scalar(s: Seq<u8>, i: int, d: u64)
    requires count_source(s), (i == 80 && d == 2) || (i == 85 && d == 1),
    ensures body_change(s,i,d,2,BodyStep::Decimal).text == decimal_text(d,1),
        body_change(s,i,d,2,BodyStep::Decimal).used <= 64,
        body_change(s,i,d,2,BodyStep::Decimal).text.len() == 13,
        body_change(s,i,d,2,BodyStep::Decimal).ticks == 839,
{
    hide(native_spans);
    hide(entry_word);
    literal_roundtrip(1);
    assert(ext_equal(decimal(1),seq![b'1']));
    predicate_diag(native_spans(s,0)[i].0 as u64);
}

#[verifier::spinoff_prover]
proof fn count_stores(p: Plain, s: Seq<u8>)
    requires count_source(s), walk_frame(p,s), count_slots(p),
    ensures placed_cost(s,83,1,0).used <= 55, placed_cost(s,87,1,1).used <= 56,
        placed_cost(s,83,1,0).text.len() == 7, placed_cost(s,87,1,1).text.len() == 7,
{
    hide(native_spans);
    hide(entry_word);
    hide(placed_target);
    hide(walk_valid);
    hide(mixed_valid);
    hide(placed_key);
    hide(read_diag);
    count_bind(p,s);
    count_write(p,s,83,0);
    count_write(p,s,87,1);
    let v = native_spans(s,0);
    predicate_diag(v[83].0 as u64);
    predicate_diag(v[87].0 as u64);
}

#[verifier::spinoff_prover]
proof fn count_budget(p: Plain, s: Seq<u8>)
    requires count_source(s), walk_frame(p,s), count_slots(p),
    ensures mixed_sum(s,78,0,2,count_ops()).height == 0,
        mixed_sum(s,78,0,2,count_ops()).text.len() == 191,
        mixed_sum(s,78,0,2,count_ops()).ticks == 6712,
        mixed_sum(s,78,0,2,count_ops()).handles == 36,
        mixed_sum(s,78,0,2,count_ops()).used <= 725,
{
    hide(native_spans);
    hide(entry_word);
    hide(count_source);
    hide(count_slots);
    hide(walk_frame);
    hide(count_locals);
    hide(placed_cost);
    hide(walk_valid);
    hide(decimal_text);
    hide(crate::numeral);
    hide(binary_text);
    hide(binary_cells);
    hide(read_diag);
    hide(read_cells);
    hide(read_text);
    hide(decimal);
    hide(cells);
    count_bind(p,s);
    count_stores(p,s);
    count_binary(p,s,81,3,1);
    count_binary(p,s,82,2,7);
    count_binary(p,s,86,2,0);
    count_scalar(s,80,2);
    count_scalar(s,85,1);
    let v = native_spans(s,0);
    read_space(v[78].0 as u64,0,0);
    read_space(v[79].0 as u64,1,0);
    read_space(v[84].0 as u64,0,1);
    predicate_diag(v[81].0 as u64);
    predicate_diag(v[82].0 as u64);
    predicate_diag(v[86].0 as u64);
    assert(read_text(0,0).len() == 11 && read_text(1,0).len() == 11
        && read_text(0,1).len() == 11) by { reveal(cells); reveal(decimal); reveal(read_text); }
    assert(placed_cost(s,83,1,0).height == 0 && placed_cost(s,83,1,0).paid == 486
        && placed_cost(s,83,1,0).handles == 3 && placed_cost(s,87,1,1).height == 0
        && placed_cost(s,87,1,1).paid == 516 && placed_cost(s,87,1,1).handles == 3) by { reveal(placed_cost); }
    reveal_with_fuel(mixed_sum,11);
}
}

verus! {
/// The test reads slot zero, then calls the first published function,
/// whose argument count is one. The loop marker survives the guard.
pub(super) open spec fn count_open_text(s: Seq<u8>) -> Seq<u64> {
    control_text(1).push(10)+walk_sum(s,73,0,2,count_test()).text
        +(control_text(0).push(10)+cells(branch_literal(5)).push(10)+seq![125u64,10])
}

#[verifier::spinoff_prover]
proof fn count_limit(s: Seq<u8>)
    requires count_source(s),
    ensures count_open_text(s).len() == 53, walk_sum(s,73,0,2,count_test()).used <= 127,
        walk_sum(s,73,0,2,count_test()).height == 1, walk_sum(s,73,0,2,count_test()).handles == 6,
        walk_sum(s,73,0,2,count_test()).moves == 996, walk_sum(s,73,0,2,count_test()).paid == 1641,
{
    hide(entry_word);
    hide(native_spans);
    hide(read_cells);
    hide(read_diag);
    let v = native_spans(s,0);
    read_space(v[73].0 as u64,0,0);
    predicate_diag(v[74].0 as u64);
    assert(function_text(cells(entry_word(s,74)),0,1).len() == 17) by {
        reveal_with_fuel(function_native_args,2);
    }
    reveal_with_fuel(walk_sum,3);
}

#[verifier::spinoff_prover]
proof fn count_open(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>) -> (r: Plain)
    requires nest_code(fs,bytes), walk_code(fs,bytes,w), walk_frame(p,s),
        count_slots(p), count_source(s), p.l[6] == 144, p.l[18] == 0,
        p.h[p.l[27] as int] == seq![], p.h.len()+14 <= u64::MAX,
    ensures p.run(fs,bytes,1752) == Turn::Go(r), p.leads(fs,bytes,Turn::Go(r)),
        walk_frame(r,s), nest_saved(p,r), count_slots(r), r.l[6] == 156, r.l[18] == 0,
        r.h[r.l[27] as int] == seq![1u64], r.h[41] == p.h[41]+count_open_text(s),
        r.h.len() == p.h.len()+14, r.used <= p.used+347, r.paid == p.paid+2887,
{
    hide(nest_code);
    hide(walk_code);
    hide(Plain::run);
    hide(entries);
    hide(named_at);
    hide(cells);
    hide(control_literal);
    hide(branch_literal);
    hide(read_diag);
    hide(walk_sum);
    hide(mixed_plan);
    hide(walk_plan);
    hide(native_spans);
    hide(entry_word);
    let a = nest_one(fs,bytes,p,s,72,1,0);
    let f = p.l[12] as int;
    assert(a.h[f] == p.h[f] && a.h[f+1] == p.h[f+1]);
    assert(a.h[p.l[10] as int] == p.h[p.l[10] as int]);
    assert(ext_equal(a.h[a.l[27] as int],seq![1u64]));
    assert(count_slots(a));
    count_plan(a,s);
    count_limit(s);
    let b = walk_segment(fs,bytes,w,a,s,73,count_test());
    assert(b.h[b.l[27] as int] == a.h[a.l[27] as int]);
    let r = nest_guard(fs,bytes,b,s,75);
    p.chain(fs,bytes,162,a,996);
    p.chain(fs,bytes,1158,b,594);
    nest_chain(p,a,b);
    nest_chain(p,b,r);
    assert(r.h[f] == p.h[f] && r.h[f+1] == p.h[f+1]);
    assert(r.h[p.l[10] as int] == p.h[p.l[10] as int]);
    assert(ext_equal(r.h[41],p.h[41]+count_open_text(s)));
    let v = native_spans(s,0);
    predicate_diag(v[72].0 as u64);
    predicate_diag(v[75].0 as u64);
    predicate_diag(v[76].0 as u64);
    predicate_diag(v[77].0 as u64);
    r
}
}

verus! {
#[verifier::spinoff_prover]
proof fn count_update(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, a: Plain, s: Seq<u8>) -> (b: Plain)
    requires mixed_code(fs,bytes,w), walk_frame(a,s), count_source(s), count_slots(a),
        a.l[6] == 156, a.l[18] == 0, a.h.len()+50 <= u64::MAX,
        a.h[a.l[27] as int] == seq![1u64],
    ensures a.leads(fs,bytes,Turn::Go(b)), walk_frame(b,s), walk_saved(a,b), count_slots(b),
        b.l[6] == 176, b.l[18] == 0, b.h[b.l[27] as int] == seq![1u64],
        b.h[41] == a.h[41]+mixed_sum(s,78,0,2,count_ops()).text,
        b.h.len() == a.h.len()+36, b.used <= a.used+725, b.paid <= a.paid+6712,
{
    hide(mixed_code);
    hide(mixed_plan);
    hide(walk_plan);
    hide(Plain::leads);
    hide(mixed_sum);
    hide(count_source);
    hide(entries);
    hide(cells);
    hide(named_at);
    count_plan(a,s);
    count_budget(a,s);
    let b = mixed_segment(fs,bytes,w,a,s,78,count_ops());
    assert(b.h[a.l[27] as int] == a.h[a.l[27] as int]);
    assert(b.h[a.l[10] as int] == a.h[a.l[10] as int]);
    let f = a.l[12] as int;
    assert(b.h[f] == a.h[f] && b.h[f+1] == a.h[f+1]);
    b
}

#[verifier::spinoff_prover]
proof fn count_close(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, b: Plain, s: Seq<u8>) -> (r: Plain)
    requires nest_code(fs,bytes), walk_code(fs,bytes,w), walk_frame(b,s), count_source(s), count_slots(b),
        b.l[6] == 176, b.l[18] == 0, b.h.len()+7 <= u64::MAX,
        b.h[b.l[27] as int] == seq![1u64],
    ensures b.leads(fs,bytes,Turn::Go(r)), nest_saved(b,r), walk_frame(r,s),
        r.l[6] == 180, r.l[18] == 1, r.h[r.l[27] as int] == seq![],
        r.h[41] == b.h[41]+(seq![125u64,10]+read_text(0,1)),
        r.h.len() == b.h.len()+5, r.used <= b.used+108, r.paid == b.paid+846,
{
    hide(nest_code);
    hide(walk_code);
    hide(Plain::run);
    hide(Plain::leads);
    hide(named_at);
    hide(cells);
    hide(entries);
    hide(entry_word);
    hide(native_spans);
    hide(mixed_plan);
    hide(walk_plan);
    hide(read_diag);
    hide(read_cells);
    hide(read_text);
    let c = nest_one(fs,bytes,b,s,88,3,0);
    let f = b.l[12] as int;
    assert(c.h[f] == b.h[f] && c.h[f+1] == b.h[f+1]);
    assert(c.h[b.l[10] as int] == b.h[b.l[10] as int]);
    assert(ext_equal(c.h[c.l[27] as int],seq![]));
    count_plan(c,s);
    let r = walk_segment(fs,bytes,w,c,s,89,seq![WalkStep::Read(1)]);
    b.follow(fs,bytes,c,Turn::Go(r));
    nest_chain(b,c,r);
    read_space(native_spans(s,0)[89].0 as u64,0,1);
    predicate_diag(native_spans(s,0)[88].0 as u64);
    reveal_with_fuel(walk_sum,2);
    assert(ext_equal(r.h[41],b.h[41]+(seq![125u64,10]+read_text(0,1))));
    assert(r.h[c.l[27] as int] == c.h[c.l[27] as int]);
    r
}

pub(super) open spec fn count_body_text(s: Seq<u8>) -> Seq<u64> {
    count_open_text(s)+mixed_sum(s,78,0,2,count_ops()).text+(seq![125u64,10]+read_text(0,1))
}

/// One pass of the compiler over the source of the loop, stopping
/// before the semicolon. This does not execute the emitted Rust loop.
#[verifier::spinoff_prover]
pub(super) proof fn count_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser,
    p: Plain, s: Seq<u8>) -> (r: Plain)
    requires mixed_code(fs,bytes,w), nest_code(fs,bytes), walk_frame(p,s), count_source(s),
        count_slots(p), p.l[6] == 144, p.l[18] == 0, p.h[p.l[27] as int] == seq![],
        p.h.len()+64 <= u64::MAX,
    ensures p.leads(fs,bytes,Turn::Go(r)), walk_saved(p,r),
        cross_input(r,s,90), cross_ok(r), r.h[r.l[27] as int] == seq![],
        r.h[p.l[12] as int] == p.h[p.l[12] as int], r.h[p.l[13] as int] == p.h[p.l[13] as int],
        r.h[41] == p.h[41]+count_body_text(s), count_body_text(s).len() == 257,
        r.h.len() == p.h.len()+55, r.used <= p.used+1180, r.paid <= p.paid+10445,
{
    hide(Plain::run);
    hide(Plain::leads);
    hide(nest_code);
    hide(walk_code);
    hide(walk_sum);
    hide(mixed_sum);
    hide(count_open_text);
    hide(native_spans);
    hide(entry_word);
    hide(cross_input);
    hide(cross_ok);
    hide(cells);
    hide(named_at);
    hide(entries);
    hide(decimal_entry);
    hide(decimal_suffix_code);
    hide(placed_code);
    let a = count_open(fs,bytes,w,p,s);
    let b = count_update(fs,bytes,w,a,s);
    let r = count_close(fs,bytes,w,b,s);
    p.follow(fs,bytes,a,Turn::Go(b));
    p.follow(fs,bytes,b,Turn::Go(r));
    nest_chain(p,a,b);
    nest_chain(p,b,r);
    assert(walk_saved(p,r));
    pending_end(p,r,s,90);
    count_budget(p,s);
    count_limit(s);
    assert(read_text(0,1).len() == 11) by { reveal(cells); }
    assert(ext_equal(r.h[41],p.h[41]+count_body_text(s)));
    r
}
}

verus! {
/// Words sufficient to continue from the fourth semicolon. The argument
/// is before the pipe and the fresh local after it, with arity one.
pub(super) open spec fn fifth_source(s: Seq<u8>) -> bool {
    &&& fourth_source(s) && count_source(s)
    &&& entry_word(s,66) == seq![b'f',b'n']
    &&& entry_word(s,67) == seq![b'm',b'_',b'c',b'o',b'u',b'n',b't']
    &&& entry_word(s,69) == seq![b'|'] && entry_word(s,71) == seq![b':']
}

#[verifier::spinoff_prover]
proof fn fifth_name(s: Seq<u8>)
    requires fifth_source(s),
    ensures cross_identifier(cells(entry_word(s,67))), signature_name(cells(entry_word(s,67))),
{
    hide(fourth_source);
    hide(count_source);
    let w = entry_word(s,67);
    assert forall |j:int| 0 <= j < w.len() implies
        97 <= (#[trigger] w[j]) <= 122 || w[j] == 95 by {
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5 || j == 6);
    }
    assert forall |k:int| 0 <= k < 15 implies cells(w) != cells(#[trigger] rule_name(k)) by {
        if k < 12 { rule_width(k); }
        let t = rule_name(k);
        assert(t.len() != 7 || t[0] != b'm');
        super::number_progress::cells_same(w,t);
    }
    assert forall |k:int| 0 <= k < syntax_words().len()
        implies cells(w) != cells(#[trigger] syntax_words()[k]) by {
        let t = syntax_words()[k];
        assert(t.len() < 7);
        super::number_progress::cells_same(w,t);
    }
}

/// Compare all three registered names and the pending fourth name.
/// Length alone does not distinguish between and m_count.
#[verifier::spinoff_prover]
proof fn fifth_header(e: Plain, s: Seq<u8>)
    requires cross_input(e,s,65), fifth_source(s), e.l[8] == e.l[5]+52, fourth_prior(e),
    ensures cross_source(e,s,66,2,1),
{
    hide(native_spans);
    hide(cross_identifier);
    hide(signature_name);
    hide(entries);
    hide(named_at);
    fifth_name(s);
    swap_identifier(0);
    count_identity();
    let t = e.l[5] as int;
    let old = e.h[e.l[12] as int];
    assert(lex_pair(e.h,t,s,2,t+2,native_spans(s,0)[1]));
    assert(lex_pair(e.h,t,s,20,t+11,native_spans(s,0)[10]));
    assert(lex_pair(e.h,t,s,54,t+28,native_spans(s,0)[27]));
    assert(lex_pair(e.h,t,s,102,t+52,native_spans(s,0)[51]));
    let w = cells(entry_word(s,67));
    assert(w.len() == 7 && w[0] == 109 && e.h[t+11][0] == 98);
    assert(e.h[t+2].len() == 3 && e.h[t+28].len() == 6 && e.h[t+52].len() == 11);
    assert forall |k:int| 0 <= k < old.len() implies e.h[#[trigger] old[k] as int] != w by {
        assert(k == 0 || k == 1 || k == 2);
    }
    assert forall |j:int| 0 <= j < 2 implies cross_identifier(#[trigger] cross_var(s,66,j,1))
        && (forall |u:int| 0 <= u < j ==> #[trigger] cross_var(s,66,u,1) != cross_var(s,66,j,1)) by {
        assert(j == 0 || j == 1);
        assert(cross_var(s,66,0,1).len() == 4 && cross_var(s,66,1,1).len() == 5);
    }
}
}

verus! {
#[verifier::spinoff_prover]
proof fn fifth_cost(u: Plain, v: Plain, s: Seq<u8>)
    requires entry_source(u,s,66,2,1), fifth_source(s), u.h[u.l[12] as int].len() == 4,
        entry_allocated(u,v,66,native_spans(s,0)[66].0 as u64),
    ensures ({
        let name = (u.l[5]+68) as u64;
        let vars = entry_names(u.l[5],66,2,1);
        &&& entry_distance(u,name) == 1119 && entry_moves(v,vars,1) == 1978
        &&& v.paid == u.paid+1909 && signature_fee(cells(entry_word(s,67))) == 43
        &&& parameter_ticks(v,vars,2) == 3023
        &&& u.h[name as int] == cells(entry_word(s,67))
        &&& !signature_is_row(cells(entry_word(s,67)))
    }),
{
    hide(valid_identifier);
    hide(absent);
    hide(native_spans);
    let t = u.l[5] as int;
    let vars = entry_names(u.l[5],66,2,1);
    assert(lex_pair(u.h,t,s,134,t+68,native_spans(s,0)[67]));
    assert(lex_pair(u.h,t,s,136,t+69,native_spans(s,0)[68]));
    assert(lex_pair(u.h,t,s,140,t+71,native_spans(s,0)[70]));
    assert(v.h[t+71].len() == 5);
    assert(v.h[t+68].len() == 7 && v.h[t+69].len() == 4);
    assert(cells(signature_row()).len() == 5 && vars[0] == t+69 && vars[1] == t+71);
    reveal_with_fuel(parameter_bytes,3);
    reveal_with_fuel(parameter_pairs,3);
}

#[verifier::spinoff_prover]
proof fn fifth_units(u: Plain, v: Plain, s: Seq<u8>)
    requires fifth_source(s), entry_allocated(u,v,66,native_spans(s,0)[66].0 as u64),
    ensures v.used <= u.used+45, signature_used(cells(entry_word(s,67))) == 29,
        signature_text(cells(entry_word(s,67))).len() == 11,
        numbered_output(1,1).len() == 36,
{
    hide(entry_word);
    hide(native_spans);
    predicate_diag(native_spans(s,0)[66].0 as u64);
    assert(cells(entry_word(s,67)).len() == 7);
    assert(cells(signature_row()).len() == 5);
    reveal_with_fuel(numbered_text,2);
    reveal_with_fuel(local_values_text,2);
}
}

verus! {
/// The prior table already contains the registration at word 51.
pub(super) open spec fn fifth_prior(u: Plain) -> bool {
    let t = u.l[5] as int;
    &&& u.h[u.l[12] as int] == seq![(t+2) as u64,(t+11) as u64,(t+28) as u64,(t+52) as u64]
    &&& u.h[u.l[13] as int] == seq![1u64,3,3,1]
}

pub(super) open spec fn fifth_frame(u: Plain, d: Plain, s: Seq<u8>) -> bool {
    &&& walk_frame(d,s) && count_slots(d) && d.l[6] == 144 && d.l[18] == 0
    &&& d.h[u.l[12] as int] == u.h[u.l[12] as int] && d.h[u.l[13] as int] == u.h[u.l[13] as int]
    &&& d.l[8] == u.l[5]+68 && d.l[9] == 1 && d.rest == u.rest
    &&& d.h[d.l[27] as int].len() == 0 && cross_slots(u,d) && native_kept(u,d)
    &&& d.h[41] == u.h[41]+signature_text(cells(entry_word(s,67)))+numbered_output(1,1)
    &&& d.h[41].len() == u.h[41].len()+47 && d.h.len() == u.h.len()+20
    &&& d.paid == u.paid+5254 && d.used <= u.used+151
}

#[verifier::spinoff_prover]
proof fn fifth_declare(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, u: Plain, s: Seq<u8>) -> (d: Plain)
    requires entry_code(fs,bytes,w), entry_source(u,s,66,2,1), cross_tables(u,s),
        fifth_source(s), fifth_prior(u), u.h.len()+24 <= u64::MAX,
    ensures u.run(fs,bytes,3097) == Turn::Go(d), fifth_frame(u,d,s),
{
    hide(Plain::run);
    hide(entry_code);
    hide(entry_source);
    hide(entry_allocated);
    hide(entry_moves);
    hide(entry_distance);
    hide(parameter_ticks);
    hide(signature_fee);
    hide(signature_used);
    hide(signature_is_row);
    hide(signature_text);
    hide(numbered_output);
    hide(entries);
    hide(named_at);
    hide(lex_pair);
    hide(cells);
    hide(fifth_source);
    hide(entry_word);
    let (v,d) = entry_body(fs,bytes,w,u,s,66,2,1);
    fifth_cost(u,v,s);
    fifth_units(u,v,s);
    assert(d.h.len() == u.h.len()+20);
    start_frame_at(u,d,s,66,2,1);
    let f = u.l[12] as int;
    assert(d.h[f] == u.h[f] && d.h[f+1] == u.h[f+1]);
    assert(cross_saved(u,d));
    cross_retain(u,d,s);
    assert(d.l[14] < d.l[10]);
    assert(walk_frame(d,s));
    d
}
}

verus! {
/// Use the fourth function's real pre-registration table. The order
/// and arities in the fifth table follow from appending to this one.
#[verifier::spinoff_prover]
proof fn fifth_begin(e: Plain, c: Plain, u: Plain, s: Seq<u8>)
    requires fifth_source(s), cross_input(e,s,65), fourth_prior(e),
        e.l[8] == e.l[5]+52, e.l[9] == 1, cross_written(e,c,s,65),
        u == (Plain { pc:17, paid:e.paid+383, ..c }), u.h.len()+84 <= u64::MAX,
    ensures fifth_prior(u), cross_tables(u,s), entry_source(u,s,66,2,1),
{
    hide(cross_tables);
    hide(entry_source);
    hide(entry_word);
    hide(fifth_source);
    hide(cross_source);
    hide(read_diag);
    fifth_header(e,s);
    cross_entry(e,c,u,s,65,2,1);
    let f = e.l[12] as int;
    let t = e.l[5] as int;
    assert(e.l[13] == f+1) by { reveal(cross_tables); }
    assert(ext_equal(u.h[f],seq![(t+2) as u64,(t+11) as u64,(t+28) as u64,(t+52) as u64]));
    assert(ext_equal(u.h[f+1],seq![1u64,3,3,1]));
}

pub(super) open spec fn fifth_pending(u: Plain, b: Plain, s: Seq<u8>) -> bool {
    let f = u.l[12] as int;
    &&& cross_input(b,s,90) && cross_ok(b) && cross_slots(u,b) && b.rest == u.rest
    &&& b.l[8] == u.l[5]+68 && b.l[9] == 1 && b.h[f] == u.h[f] && b.h[f+1] == u.h[f+1]
    &&& b.h[41].len() == u.h[41].len()+304 && b.h.len() == u.h.len()+75
    &&& b.paid <= u.paid+15699 && b.used <= u.used+1331
}

#[verifier::spinoff_prover]
proof fn fifth_body(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, u: Plain, s: Seq<u8>)
    -> (out: (Plain,Plain,nat))
    requires entry_code(fs,bytes,w), mixed_code(fs,bytes,w), nest_code(fs,bytes),
        entry_source(u,s,66,2,1), cross_tables(u,s), fifth_source(s), fifth_prior(u),
        u.h.len()+84 <= u64::MAX,
    ensures u.run(fs,bytes,3097) == Turn::Go(out.0), fifth_frame(u,out.0,s),
        out.0.run(fs,bytes,out.2) == Turn::Go(out.1), walk_saved(out.0,out.1),
        out.1.h[41] == out.0.h[41]+count_body_text(s),
        u.run(fs,bytes,3097+out.2) == Turn::Go(out.1), fifth_pending(u,out.1,s),
{
    hide(Plain::run);
    hide(entry_code);
    hide(mixed_code);
    hide(nest_code);
    hide(count_body_text);
    hide(entry_source);
    hide(cross_input);
    hide(cross_tables);
    hide(cross_ok);
    hide(walk_frame);
    hide(fourth_source);
    hide(count_source);
    hide(count_slots);
    hide(native_kept);
    hide(signature_text);
    hide(numbered_output);
    let d = fifth_declare(fs,bytes,w,u,s);
    assert(ext_equal(d.h[d.l[27] as int],seq![]));
    let b = count_body(fs,bytes,w,d,s);
    let n = choose |n:nat| #[trigger] d.run(fs,bytes,n) == Turn::Go(b);
    u.chain(fs,bytes,3097,d,n);
    let f = u.l[12] as int;
    assert(u.l[13] == f+1) by { reveal(cross_tables); }
    assert(b.h[f] == d.h[f] && d.h[f] == u.h[f]);
    assert(b.h[f+1] == d.h[f+1] && d.h[f+1] == u.h[f+1]);
    (d,b,n)
}
}

verus! {
/// The end cursor is 182 in either case in the parser. The return
/// branch exposes the caller's own locals instead of the parser's.
pub(super) open spec fn fifth_published(fs: Seq<Function>, bytes: Seq<u8>, u: Plain, s: Seq<u8>,
    b: Plain, g: Plain, t: Plain, n: nat) -> bool {
    let f = u.l[12] as int;
    let more = 91 < native_spans(s,0).len();
    &&& cross_written(b,g,s,90) && g.l[6] == 182
    &&& u.run(fs,bytes,3319+n) == Turn::Go(g)
    &&& u.run(fs,bytes,n+if more {3325nat} else {3328nat}) == Turn::Go(t)
    &&& t.h[f] == u.h[f].push((u.l[5]+68) as u64) && t.h[f+1] == u.h[f+1].push(1)
    &&& t.h[41] == b.h[41]+seq![115u64,48,125,10] && t.h[41].len() == u.h[41].len()+308
    &&& t.h.len() == u.h.len()+77 && t.used <= u.used+1383
    &&& t.paid <= u.paid+if more {16082int} else {16083int}
    &&& if more {
        t == (Plain {pc:17,paid:b.paid+383,..g})
    } else {
        match u.rest {
            Frames::Above { l,rest,.. } => t == (Plain {id:28,pc:42,depth:3,paid:b.paid+384,
                x:Words::Put(0,Box::new(Words::Empty)),l,rest:*rest,..g}),
            Frames::Bottom => false,
        }
    }
}

#[verifier::spinoff_prover]
proof fn fifth_publish(fs: Seq<Function>, bytes: Seq<u8>, u: Plain, s: Seq<u8>,
    b: Plain, n: nat) -> (out: (Plain,Plain))
    requires cross_code(fs,bytes), fifth_pending(u,b,s), u.run(fs,bytes,3097+n) == Turn::Go(b),
        90 < native_spans(s,0).len(), match u.rest {
            Frames::Above { id, pc, x, .. } => id == 28 && pc == 41 && x == Words::Empty,
            Frames::Bottom => false,
        },
    ensures fifth_published(fs,bytes,u,s,b,out.0,out.1,n),
{
    hide(cross_code);
    hide(Plain::run);
    hide(cross_tables);
    hide(cross_input);
    hide(cross_ok);
    hide(native_spans);
    hide(read_diag);
    let (l,v) = match u.rest {
        Frames::Above { l, rest, .. } => (l,*rest),
        Frames::Bottom => { assert(false); (seq![],Frames::Bottom) },
    };
    let (g,t) = cross_boundary(fs,bytes,b,s,90,l,v);
    predicate_diag(native_spans(s,0)[90].0 as u64);
    u.chain(fs,bytes,3097+n,b,222);
    if 91 < native_spans(s,0).len() {
        u.chain(fs,bytes,3097+n,b,228);
    } else {
        u.chain(fs,bytes,3097+n,b,231);
    }
    (g,t)
}
}

verus! {
/// Both registrations belong to the same run. The two finite body
/// lengths are witnesses, not constants taken from a trace.
pub(super) open spec fn fifth_run(fs: Seq<Function>, bytes: Seq<u8>, m: Machine,
    a: Plain, p: Plain, s: Seq<u8>, k: nat, j: nat) -> bool {
    let fourth = k+j+20278;
    let more = 91 < native_spans(s,0).len();
    exists |z:Plain,v:Plain,e:Plain,c:Plain,u:Plain,d:Plain,b:Plain,g:Plain,t:Plain,r:nat,n:nat|
        #![trigger z.run(fs,bytes,k), fourth_published(fs,bytes,v,s,e,c,u,r),
            fifth_frame(u,d,s), fifth_published(fs,bytes,u,s,b,g,t,n)]
        {
            let prefix = fourth+r+2621;
            let len = n + if more {3325nat} else {3328nat};
            &&& poised(fs,500_000_000,m,z) && z.run(fs,bytes,k) == Turn::Go(a)
            &&& z.run(fs,bytes,k+j) == Turn::Go(p)
            &&& z.run(fs,bytes,fourth) == Turn::Go(v) && fourth_prior(v)
            &&& z.run(fs,bytes,fourth+r+2393) == Turn::Go(e) && fourth_pending(v,e,s)
            &&& fourth_published(fs,bytes,v,s,e,c,u,r)
            &&& z.run(fs,bytes,prefix) == Turn::Go(u) && fifth_prior(u) && u.rest == p.rest
            &&& u.run(fs,bytes,3097) == Turn::Go(d) && fifth_frame(u,d,s)
            &&& d.run(fs,bytes,n) == Turn::Go(b) && fifth_pending(u,b,s)
            &&& walk_saved(d,b) && b.h[41] == d.h[41]+count_body_text(s)
            &&& fifth_published(fs,bytes,u,s,b,g,t,n) && g.rest == p.rest
            &&& t.h.len() <= p.h.len()+274 && t.used <= p.used+5058
            &&& t.paid <= p.paid+if more {73004int} else {73005int}
            &&& within(500_000_000,t) && z.run(fs,bytes,prefix+len) == Turn::Go(t)
            &&& surely(fs,bytes,500_000_000,m,prefix+len,Turn::Go(t))
        }
}

#[verifier::spinoff_prover]
proof fn fifth_link(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, m: Machine,
    z: Plain, a: Plain, p: Plain, s: Seq<u8>, table: Seq<u8>, k: nat, j: nat,
    v: Plain, e: Plain, c: Plain, u: Plain, r: nat)
    requires poised(fs,500_000_000,m,z), z.run(fs,bytes,k) == Turn::Go(a),
        z.run(fs,bytes,k+j) == Turn::Go(p), comparison(a,p,s,table), table.len() == GENESIS_BYTES,
        carried_layout(p), fifth_source(s), cross_code(fs,bytes), entry_code(fs,bytes,w),
        mixed_code(fs,bytes,w), nest_code(fs,bytes),
        z.run(fs,bytes,k+j+20278) == Turn::Go(v), fourth_prior(v), v.rest == p.rest,
        v.run(fs,bytes,2393+r) == Turn::Go(e), fourth_pending(v,e,s),
        fourth_published(fs,bytes,v,s,e,c,u,r), z.run(fs,bytes,k+j+20278+r+2621) == Turn::Go(u),
        u.h.len() <= p.h.len()+197, u.used <= p.used+3675, u.paid <= p.paid+56922,
    ensures fifth_run(fs,bytes,m,a,p,s,k,j),
{
    hide(Plain::run);
    hide(poised);
    hide(surely);
    hide(cross_code);
    hide(entry_code);
    hide(mixed_code);
    hide(nest_code);
    hide(entry_source);
    hide(cross_input);
    hide(cross_tables);
    hide(cross_ok);
    hide(fifth_frame);
    hide(fifth_prior);
    hide(count_body_text);
    hide(walk_saved);
    hide(fourth_source);
    hide(native_spans);
    hide(entry_word);
    hide(native_kept);
    hide(body_tables);
    hide(read_diag);
    assert(90 < native_spans(s,0).len());
    // The original name is stored as u64. The token table occupies the
    // slots before the function table, so the handle cannot wrap.
    assert(e.l[5]+52 < e.l[12] && e.l[13] == e.l[12]+1) by {
        reveal(cross_input);
        reveal(cross_tables);
    }
    assert(e.l[8] == e.l[5]+52);
    assert(fourth_prior(e));
    assert(u.rest == p.rest);
    z.chain(fs,bytes,k+j+20278,v,2393+r);
    fifth_begin(e,c,u,s);
    let (d,b,n) = fifth_body(fs,bytes,w,u,s);
    let (g,t) = fifth_publish(fs,bytes,u,s,b,n);
    let len = n + if 91 < native_spans(s,0).len() {3325nat} else {3328nat};
    let prefix = k+j+20278+r+2621;
    crate::business_bounds::genesis_table_fits();
    assert(within(500_000_000,t));
    z.chain(fs,bytes,prefix,u,len);
    carry(fs,bytes,500_000_000,m,z,Turn::Go(t),prefix+len);
}
}

verus! {
/// The fifth declaration starts at the newline left after the preceding
/// declaration. Nothing after the semicolon and its LF is constrained here.
pub(super) open spec fn fifth_literal(s: Seq<u8>) -> bool {
    &&& s.len() >= 642
    &&& s.subrange(509,536) == "\nfn m_count word | count :\n".spec_bytes()
    &&& s.subrange(536,569) == "  loop\n    word not if break end\n".spec_bytes()
    &&& s.subrange(569,602) == "    word word 1 minus meet >word\n".spec_bytes()
    &&& s.subrange(602,626) == "    count 1 plus >count\n".spec_bytes()
    &&& s.subrange(626,642) == "  end\n  count\n;\n".spec_bytes()
}

pub(super) open spec fn fifth_spans(s: Seq<u8>) -> bool {
    let a = native_spans(s,0);
    &&& a.len() >= 91 && a.skip(91) == native_spans(s,642)
    &&& a[66] == (510int,512int)
    &&& a[67] == (513int,520int)
    &&& a[68] == (521int,525int)
    &&& a[69] == (526int,527int)
    &&& a[70] == (528int,533int)
    &&& a[71] == (534int,535int)
    &&& a[72] == (538int,542int)
    &&& a[73] == (547int,551int)
    &&& a[74] == (552int,555int)
    &&& a[75] == (556int,558int)
    &&& a[76] == (559int,564int)
    &&& a[77] == (565int,568int)
    &&& a[78] == (573int,577int)
    &&& a[79] == (578int,582int)
    &&& a[80] == (583int,584int)
    &&& a[81] == (585int,590int)
    &&& a[82] == (591int,595int)
    &&& a[83] == (596int,601int)
    &&& a[84] == (606int,611int)
    &&& a[85] == (612int,613int)
    &&& a[86] == (614int,618int)
    &&& a[87] == (619int,625int)
    &&& a[88] == (628int,631int)
    &&& a[89] == (634int,639int)
    &&& a[90] == (640int,641int)
}
}

verus! {
#[verifier::spinoff_prover]
proof fn column_header(s: Seq<u8>)
    requires row_alphabet(s), fifth_literal(s), predicate_cursor(s,66,509),
    ensures predicate_cursor(s,72,535), s[535] == 10,
        native_spans(s,0)[66] == (510int,512int),
        entry_word(s,66) == seq![b'f',b'n'],
        native_spans(s,0)[67] == (513int,520int),
        entry_word(s,67) == seq![b'm',b'_',b'c',b'o',b'u',b'n',b't'],
        native_spans(s,0)[68] == (521int,525int),
        entry_word(s,68) == swap_slot(0),
        native_spans(s,0)[69] == (526int,527int),
        entry_word(s,69) == seq![b'|'],
        native_spans(s,0)[70] == (528int,533int),
        entry_word(s,70) == count_name(),
        native_spans(s,0)[71] == (534int,535int),
        entry_word(s,71) == seq![b':'],
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("\nfn m_count word | count :\n");
    slice_ascii(s,509,536,"\nfn m_count word | count :\n");
    predicate_next(s,66,510,512);
    predicate_next(s,67,513,520);
    predicate_next(s,68,521,525);
    predicate_next(s,69,526,527);
    predicate_next(s,70,528,533);
    predicate_next(s,71,534,535);
    assert(ext_equal(s.subrange(510,512),seq![b'f',b'n']));
    assert(ext_equal(s.subrange(513,520),seq![b'm',b'_',b'c',b'o',b'u',b'n',b't']));
    assert(ext_equal(s.subrange(521,525),swap_slot(0)));
    assert(ext_equal(s.subrange(526,527),seq![b'|']));
    assert(ext_equal(s.subrange(528,533),count_name()));
    assert(ext_equal(s.subrange(534,535),seq![b':']));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn column_control(s: Seq<u8>)
    requires row_alphabet(s), fifth_literal(s), predicate_cursor(s,72,535), s[535] == 10,
    ensures predicate_cursor(s,78,568), s[568] == 10,
        native_spans(s,0)[72] == (538int,542int),
        entry_word(s,72) == syntax_words()[1],
        native_spans(s,0)[73] == (547int,551int),
        entry_word(s,73) == swap_slot(0),
        native_spans(s,0)[74] == (552int,555int),
        entry_word(s,74) == seq![b'n',b'o',b't'],
        native_spans(s,0)[75] == (556int,558int),
        entry_word(s,75) == syntax_words()[0],
        native_spans(s,0)[76] == (559int,564int),
        entry_word(s,76) == syntax_words()[5],
        native_spans(s,0)[77] == (565int,568int),
        entry_word(s,77) == syntax_words()[3],
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("  loop\n    word not if break end\n");
    slice_ascii(s,536,569,"  loop\n    word not if break end\n");
    note_space(s,72,535);
    note_space(s,72,536);
    predicate_next(s,72,538,542);
    note_space(s,73,542);
    note_space(s,73,543);
    note_space(s,73,544);
    note_space(s,73,545);
    predicate_next(s,73,547,551);
    predicate_next(s,74,552,555);
    predicate_next(s,75,556,558);
    predicate_next(s,76,559,564);
    predicate_next(s,77,565,568);
    assert(ext_equal(s.subrange(538,542),syntax_words()[1]));
    assert(ext_equal(s.subrange(547,551),swap_slot(0)));
    assert(ext_equal(s.subrange(552,555),seq![b'n',b'o',b't']));
    assert(ext_equal(s.subrange(556,558),syntax_words()[0]));
    assert(ext_equal(s.subrange(559,564),syntax_words()[5]));
    assert(ext_equal(s.subrange(565,568),syntax_words()[3]));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn column_update(s: Seq<u8>)
    requires row_alphabet(s), fifth_literal(s), predicate_cursor(s,78,568), s[568] == 10,
    ensures predicate_cursor(s,84,601), s[601] == 10,
        native_spans(s,0)[78] == (573int,577int),
        entry_word(s,78) == swap_slot(0),
        native_spans(s,0)[79] == (578int,582int),
        entry_word(s,79) == swap_slot(0),
        native_spans(s,0)[80] == (583int,584int),
        entry_word(s,80) == seq![b'1'],
        native_spans(s,0)[81] == (585int,590int),
        entry_word(s,81) == seq![b'm',b'i',b'n',b'u',b's'],
        native_spans(s,0)[82] == (591int,595int),
        entry_word(s,82) == seq![b'm',b'e',b'e',b't'],
        native_spans(s,0)[83] == (596int,601int),
        entry_word(s,83) == seq![b'>']+swap_slot(0),
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("    word word 1 minus meet >word\n");
    slice_ascii(s,569,602,"    word word 1 minus meet >word\n");
    note_space(s,78,568);
    note_space(s,78,569);
    note_space(s,78,570);
    note_space(s,78,571);
    predicate_next(s,78,573,577);
    predicate_next(s,79,578,582);
    predicate_next(s,80,583,584);
    predicate_next(s,81,585,590);
    predicate_next(s,82,591,595);
    predicate_next(s,83,596,601);
    assert(ext_equal(s.subrange(573,577),swap_slot(0)));
    assert(ext_equal(s.subrange(578,582),swap_slot(0)));
    assert(ext_equal(s.subrange(583,584),seq![b'1']));
    assert(ext_equal(s.subrange(585,590),seq![b'm',b'i',b'n',b'u',b's']));
    assert(ext_equal(s.subrange(591,595),seq![b'm',b'e',b'e',b't']));
    assert(ext_equal(s.subrange(596,601),seq![b'>']+swap_slot(0)));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn column_counter(s: Seq<u8>)
    requires row_alphabet(s), fifth_literal(s), predicate_cursor(s,84,601), s[601] == 10,
    ensures predicate_cursor(s,88,625), s[625] == 10,
        native_spans(s,0)[84] == (606int,611int),
        entry_word(s,84) == count_name(),
        native_spans(s,0)[85] == (612int,613int),
        entry_word(s,85) == seq![b'1'],
        native_spans(s,0)[86] == (614int,618int),
        entry_word(s,86) == seq![b'p',b'l',b'u',b's'],
        native_spans(s,0)[87] == (619int,625int),
        entry_word(s,87) == seq![b'>']+count_name(),
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("    count 1 plus >count\n");
    slice_ascii(s,602,626,"    count 1 plus >count\n");
    note_space(s,84,601);
    note_space(s,84,602);
    note_space(s,84,603);
    note_space(s,84,604);
    predicate_next(s,84,606,611);
    predicate_next(s,85,612,613);
    predicate_next(s,86,614,618);
    predicate_next(s,87,619,625);
    assert(ext_equal(s.subrange(606,611),count_name()));
    assert(ext_equal(s.subrange(612,613),seq![b'1']));
    assert(ext_equal(s.subrange(614,618),seq![b'p',b'l',b'u',b's']));
    assert(ext_equal(s.subrange(619,625),seq![b'>']+count_name()));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn column_end(s: Seq<u8>)
    requires row_alphabet(s), fifth_literal(s), predicate_cursor(s,88,625), s[625] == 10,
    ensures predicate_cursor(s,91,642),
        native_spans(s,0)[88] == (628int,631int),
        entry_word(s,88) == syntax_words()[3],
        native_spans(s,0)[89] == (634int,639int),
        entry_word(s,89) == count_name(),
        native_spans(s,0)[90] == (640int,641int),
        entry_word(s,90) == seq![b';'],
{
    hide(native_spans);
    hide(entry_word);
    hide(predicate_cursor);
    reveal_strlit("  end\n  count\n;\n");
    slice_ascii(s,626,642,"  end\n  count\n;\n");
    note_space(s,88,625);
    note_space(s,88,626);
    predicate_next(s,88,628,631);
    note_space(s,89,631);
    note_space(s,89,632);
    predicate_next(s,89,634,639);
    predicate_next(s,90,640,641);
    note_space(s,91,641);
    assert(ext_equal(s.subrange(628,631),syntax_words()[3]));
    assert(ext_equal(s.subrange(634,639),count_name()));
    assert(ext_equal(s.subrange(640,641),seq![b';']));
}
}

verus! {
#[verifier::spinoff_prover]
proof fn column_words(s: Seq<u8>)
    requires row_alphabet(s), fourth_source(s), fourth_spans(s), fifth_literal(s),
    ensures fifth_source(s), fifth_spans(s),
{
    hide(native_spans);
    hide(entry_word);
    hide(fifth_literal);
    assert(predicate_cursor(s,66,509));
    column_header(s);
    column_control(s);
    column_update(s);
    column_counter(s);
    column_end(s);
}

/// The earlier theorem accepts a spelling-based source premise and
/// remains usable for other separators. This path reads the Text bytes.
pub(super) open spec fn fifth_column(fs: Seq<Function>, bytes: Seq<u8>) -> bool {
    &&& fourth_column(fs,bytes)
    &&& match fs[18].code@[0].kind {
        Kind::Text { start,end } => fifth_literal(bytes.subrange(start as int,end as int)),
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn column_machine(fs: Seq<Function>, bytes: Seq<u8>, source: Seq<u8>,
    wrapper: Seq<u8>, header: Seq<u8>)
    requires machine_code(fs,bytes,source,wrapper,header), row_alphabet(source+wrapper),
        fifth_column(fs,bytes), fourth_source(source+wrapper), fourth_spans(source+wrapper),
    ensures fifth_source(source+wrapper), fifth_spans(source+wrapper),
{
    hide(native_spans);
    hide(row_alphabet);
    hide(fourth_column);
    hide(fourth_source);
    hide(fourth_spans);
    hide(fifth_source);
    hide(fifth_spans);
    hide(arithmetic_code);
    hide(native_tail_code);
    let s = source+wrapper;
    assert(fifth_literal(source)) by {
        match fs[18].code@[0].kind {
            Kind::Text { start,end } => {
                assert(source == bytes.subrange(start as int,end as int));
            },
            _ => {},
        }
    }
    assert(ext_equal(s.subrange(509,536),source.subrange(509,536)));
    assert(ext_equal(s.subrange(536,569),source.subrange(536,569)));
    assert(ext_equal(s.subrange(569,602),source.subrange(569,602)));
    assert(ext_equal(s.subrange(602,626),source.subrange(602,626)));
    assert(ext_equal(s.subrange(626,642),source.subrange(626,642)));
    column_words(s);
}
}
#[cfg(verus_keep_ghost)]
include!("names_progress/end_stream.rs");
