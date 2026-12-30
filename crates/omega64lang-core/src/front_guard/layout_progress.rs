//! layout on every operation and every triple of views. It ends with the
//! view of the row, or at the message for the first wrong operand.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::row_code::*;
use super::helper_progress::*;
use super::number_progress::*;
use crate::business_render::decimal;

verus! {
pub(super) proof fn bits(a: bool, b: bool)
    ensures numeric(7, bit(a), bit(b)) == Some(bit(a && b)), numeric(8, bit(a), bit(b)) == Some(bit(a || b)),
{
    assert((0u64 & 0u64) == 0u64 && (0u64 & 1u64) == 0u64 && (1u64 & 0u64) == 0u64
        && (1u64 & 1u64) == 1u64 && (0u64 | 0u64) == 0u64 && (0u64 | 1u64) == 1u64
        && (1u64 | 0u64) == 1u64 && (1u64 | 1u64) == 1u64) by (compute);
}

pub(super) open spec fn code_of(fs: Seq<Function>, p: Plain) -> Seq<Instruction> { fs[p.id as int].code@ }

pub(super) open spec fn went(p: Plain, pc: int, ticks: int) -> Plain {
    Plain { pc: pc as usize, paid: p.paid + ticks, ..p }
}

/// Get a slot, compare it with a constant, branch.
pub(super) proof fn test_slot(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, v: u64, to: usize) -> (q: Plain)
    requires ({
            let c = code_of(fs, p);
            &&& c[p.pc as int].kind == Kind::Local(Local::Get(i))
            &&& c[p.pc + 1].kind == Kind::Local(Local::Push(v)) && c[p.pc + 2].kind == Kind::Op(10)
            &&& c[p.pc + 3].kind == Kind::If(to)
        }), i < p.l.len(), p.pc + 4 <= usize::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == went(p, if p.l[i as int] == v { p.pc + 4 } else { to as int }, 7),
{
    let q = went(p, if p.l[i as int] == v { p.pc + 4 } else { to as int }, 7);
    assert(p.run(fs, bytes, 4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 5); }
    q
}

/// Compare a slot with two constants and branch when it is one of them.
proof fn test_two(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64, u: u64, to: usize) -> (q: Plain)
    requires ({
            let c = code_of(fs, p);
            &&& c[p.pc as int].kind == Kind::Local(Local::Get(0))
            &&& c[p.pc + 1].kind == Kind::Local(Local::Push(v)) && c[p.pc + 2].kind == Kind::Op(10)
            &&& c[p.pc + 3].kind == Kind::Local(Local::Get(0))
            &&& c[p.pc + 4].kind == Kind::Local(Local::Push(u)) && c[p.pc + 5].kind == Kind::Op(10)
            &&& c[p.pc + 6].kind == Kind::Op(8) && c[p.pc + 7].kind == Kind::If(to)
        }), 0 < p.l.len(), p.pc + 8 <= usize::MAX,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == went(p, if p.l[0] == v || p.l[0] == u { p.pc + 8 } else { to as int }, 17),
{
    hide(numeric);
    let a = bit(p.l[0] == v);
    let b = bit(p.l[0] == u);
    assert(numeric(10, p.l[0], v) == Some(a) && numeric(10, p.l[0], u) == Some(b)) by { reveal(numeric); }
    bits(p.l[0] == v, p.l[0] == u);
    let c = Plain { pc: (p.pc + 6) as usize, x: Words::Put(b, Box::new(Words::Put(a, Box::new(p.x)))),
        paid: p.paid + 12, ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 7); }
    let q = went(p, if p.l[0] == v || p.l[0] == u { p.pc + 8 } else { to as int }, 17);
    assert(c.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, c, Turn::Go(q));
    q
}

/// A constant and a return.
pub(super) proof fn say(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64) -> (q: Plain)
    requires code_of(fs, p)[p.pc as int].kind == Kind::Local(Local::Push(v)), p.pc < usize::MAX,
        code_of(fs, p)[p.pc + 1].kind == Kind::Return || code_of(fs, p)[p.pc + 1].kind == Kind::Finish,
        p.x == Words::Empty, p.rest is Above,
    ensures p.leads(fs, bytes, Turn::Go(q)), q == leaves(p, v, p.paid + 1),
{
    let q = leaves(p, v, p.paid + 1);
    assert(p.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    q
}

pub(super) open spec fn seeing(p: Plain, w: Parser, pc: int) -> bool {
    p.id == w.layout && p.pc == pc && p.l.len() == 7 && p.x == Words::Empty && p.rest is Above
        && 0 <= p.depth && p.depth + p.id < 128
}

/// Preserve the equality flag below the three arguments passed to between.
#[verifier::spinoff_prover]
proof fn join_arguments(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, b: u64) -> (a: Plain)
    requires 0 < p.l.len(), p.pc + 6 <= usize::MAX, ({
            let c = code_of(fs, p);
            &&& c[p.pc as int].kind == Kind::Local(Local::Get(0))
            &&& c[p.pc + 1].kind == Kind::Local(Local::Push(21)) && c[p.pc + 2].kind == Kind::Op(10)
            &&& c[p.pc + 3].kind == Kind::Local(Local::Get(0)) && c[p.pc + 4].kind == Kind::Local(Local::Push(25))
            &&& c[p.pc + 5].kind == Kind::Local(Local::Push(b))
        }),
    ensures p.leads(fs, bytes, Turn::Go(a)), ({
        let x = Words::Put(bit(p.l[0] == 21), Box::new(p.x));
        a == (Plain { pc: (p.pc + 6) as usize, x: Words::Put(b, Box::new(Words::Put(25,
            Box::new(Words::Put(p.l[0], Box::new(x)))))), paid: p.paid + 9, ..p })
    }),
{
    hide(numeric);
    let op = p.l[0];
    assert(numeric(10, op, 21) == Some(bit(op == 21))) by { reveal(numeric); }
    let x = Words::Put(bit(op == 21), Box::new(p.x));
    let m = Plain { pc: (p.pc + 3) as usize, x, paid: p.paid + 6, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(m)) by { reveal_with_fuel(Plain::run, 4); }
    let a = Plain { pc: (p.pc + 6) as usize, x: Words::Put(b, Box::new(Words::Put(25, Box::new(Words::Put(op,
        Box::new(x)))))), paid: p.paid + 9, ..p };
    assert(m.run(fs, bytes, 3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 4); }
    p.follow(fs, bytes, m, Turn::Go(a));
    a
}

/// Test of the form op == v or a <= op <= b, in this order.
proof fn test_join(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, b: u64, to: usize) -> (q: Plain)
    requires helper_code(fs, bytes, w), seeing(p, w, p.pc as int), p.pc + 9 <= usize::MAX, ({
            let c = code_of(fs, p);
            &&& c[p.pc as int].kind == Kind::Local(Local::Get(0))
            &&& c[p.pc + 1].kind == Kind::Local(Local::Push(21)) && c[p.pc + 2].kind == Kind::Op(10)
            &&& c[p.pc + 3].kind == Kind::Local(Local::Get(0)) && c[p.pc + 4].kind == Kind::Local(Local::Push(25))
            &&& c[p.pc + 5].kind == Kind::Local(Local::Push(b)) && c[p.pc + 6].kind == Kind::Call(w.between)
            &&& c[p.pc + 7].kind == Kind::Op(8) && c[p.pc + 8].kind == Kind::If(to)
        }),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == went(p, if p.l[0] == 21 || 25 <= p.l[0] <= b { p.pc + 9 } else { to as int }, 47),
{
    hide(numeric);
    let op = p.l[0];
    let x = Words::Put(bit(op == 21), Box::new(p.x));
    let a = join_arguments(fs, bytes, p, b);
    between_call(fs, bytes, w, a, x, op, 25, b);
    let c = gave(a, bit(25 <= op <= b), x, a.paid + 33);
    p.follow(fs, bytes, a, Turn::Go(c));
    bits(op == 21, 25 <= op <= b);
    let q = went(p, if op == 21 || 25 <= op <= b { p.pc + 9 } else { to as int }, 47);
    assert(c.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, c, Turn::Go(q));
    q
}

/// Views of the operands, as layout stores them.
pub(super) open spec fn viewed(h: Seq<Seq<u64>>, t: u64, a: u64, b: u64, c: u64) -> bool {
    held(h, t) && h[t as int] == seq![a, b, c] && a <= 8 && b <= 8 && c <= 8
}

pub(super) open spec fn wrong_view(k: u64, n: u64) -> Seq<u8> { located(BAD_VIEW@ + decimal(k), n) }

/// One operand. The loop goes on from the test of the last operand.
proof fn view_pass(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, k: u64, v: u64) -> (r: (u64, Plain))
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), seeing(p, w, 2), p.l[3] == k, k < 3,
        1 <= p.l[0] <= 33, held(p.h, p.l[1]), p.h[p.l[1] as int].len() == 3, p.h[p.l[1] as int][k as int] == v,
        v <= 8, p.h.len() + 2 < u64::MAX,
    ensures r.1.paid <= p.paid + 660, ({
        if view_fits(p.l[0], k, v) { p.leads(fs, bytes, Turn::Go(r.1)) && r.1 == (Plain {
            pc: if k == 1 { 36 } else { 2 }, l: if k == 1 { p.l } else { p.l.update(3, ((k + 1) % 3) as u64) },
            paid: r.1.paid, ..p }) }
        else { p.leads(fs, bytes, Turn::Fail(r.0, r.1)) && refused(p, r.0, r.1, wrong_view((k + 1) as u64, p.l[2]))
            && r.1.used <= p.used + 100 && r.1.h.len() == p.h.len() + 2 && r.1.id == w.layout && r.1.pc == 21 }
    }),
{
    hide(Plain::run);
    hide(Plain::turn);
    let op = p.l[0];
    let ok = view_fits(op, k, v);
    let a = view_load(fs, bytes, w, p, k, v);
    assert(fit_fact(fs, w.fits, op, k, v));
    let e = Words::Empty;
    pile_three(op, k, v, e);
    let t = computed(fs, bytes, a, e, w.fits, seq![op, k, v], bit(ok));
    let b = gave(a, bit(ok), e, t);
    p.follow(fs, bytes, a, Turn::Go(b));
    neg_call(fs, bytes, w, b, e, bit(ok));
    let c = gave(b, bit(!ok), e, b.paid + 7);
    p.follow(fs, bytes, b, Turn::Go(c));
    if ok {
        let q = view_next(fs, bytes, w, c, k);
        p.follow(fs, bytes, c, Turn::Go(q));
        (0, q)
    } else {
        let (u, q) = view_refused(fs, bytes, w, c, k);
        p.follow(fs, bytes, c, Turn::Fail(u, q));
        (u, q)
    }
}

pub(super) proof fn pile_three(a: u64, b: u64, c: u64, x: Words)
    ensures piled(seq![a, b, c], x) == Words::Put(c, Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(x)))))),
{
    reveal_with_fuel(piled, 4);
    assert(seq![a, b, c].drop_last() =~= seq![a, b]);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= seq![]);
}

proof fn view_load(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, k: u64, v: u64) -> (a: Plain)
    requires layout_code(fs, bytes, w), seeing(p, w, 2), p.l[3] == k, k < 3,
        held(p.h, p.l[1]), p.h[p.l[1] as int].len() == 3, p.h[p.l[1] as int][k as int] == v,
    ensures p.leads(fs, bytes, Turn::Go(a)), a == (Plain { pc: 8, paid: p.paid + 9,
        x: Words::Put(v, Box::new(Words::Put(k, Box::new(Words::Put(p.l[0], Box::new(Words::Empty)))))), ..p }),
{
    let a = Plain { pc: 8, paid: p.paid + 9,
        x: Words::Put(v, Box::new(Words::Put(k, Box::new(Words::Put(p.l[0], Box::new(Words::Empty)))))), ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 7); }
    a
}

proof fn view_next(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: Plain, k: u64) -> (q: Plain)
    requires layout_code(fs, bytes, w), c.id == w.layout, c.pc == 10, c.l.len() == 7,
        c.x == Words::Put(0, Box::new(Words::Empty)), c.l[3] == k, k < 3,
    ensures c.leads(fs, bytes, Turn::Go(q)), q.paid <= c.paid + 20, q == (Plain { x: Words::Empty,
        pc: if k == 1 { 36 } else { 2 }, l: if k == 1 { c.l } else { c.l.update(3, ((k + 1) % 3) as u64) },
        paid: q.paid, ..c }),
{
    hide(numeric);
    assert(numeric(10, k, 1) == Some(bit(k == 1)) && numeric(0, k, 1) == Some((k + 1) as u64)
        && numeric(4, (k + 1) as u64, 3) == Some(((k + 1) % 3) as u64)) by { reveal(numeric); }
    let a = Plain { pc: if k == 1 { 27 } else { 29 }, x: Words::Empty, paid: c.paid + 8, ..c };
    assert(c.run(fs, bytes, 5) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 6); }
    if k == 1 {
        let q = Plain { pc: 36, ..a };
        assert(a.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
        c.follow(fs, bytes, a, Turn::Go(q));
        q
    } else {
        let q = Plain { pc: 2, l: c.l.update(3, ((k + 1) % 3) as u64), paid: a.paid + 12, ..a };
        assert(a.run(fs, bytes, 7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 8); }
        c.follow(fs, bytes, a, Turn::Go(q));
        q
    }
}

#[verifier::spinoff_prover]
proof fn view_refused(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, c: Plain, k: u64) -> (r: (u64, Plain))
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), c.id == w.layout, c.pc == 10, c.l.len() == 7,
        c.x == Words::Put(1, Box::new(Words::Empty)), c.l[3] == k, k < 3,
        0 <= c.depth, c.depth + c.id < 128, 0 < c.h.len(), c.h.len() + 2 < u64::MAX,
    ensures c.leads(fs, bytes, Turn::Fail(r.0, r.1)), refused(c, r.0, r.1, wrong_view((k + 1) as u64, c.l[2])),
        r.1.paid <= c.paid + 30, r.1.used <= c.used + 100, r.1.h.len() == c.h.len() + 2,
        r.1.id == w.layout, r.1.pc == 21,
{
    hide(numeric);
    let e = Words::Empty;
    let v = c.h.len() as u64;
    let n = (k + 1) as u64;
    after_one(k as int);
    assert(BAD_VIEW@.len() == 31);
    let a = Plain { pc: 14, x: Words::Put(k, Box::new(Words::Put(v, Box::new(e)))), l: c.l.update(6, v),
        h: c.h.push(cells(BAD_VIEW@)), used: c.used + 31, paid: c.paid + 5, ..c };
    assert(cells(BAD_VIEW@).len() == 31);
    assert(c.run(fs, bytes, 5) == Turn::Go(Plain { pc: 15, ..a })) by { reveal_with_fuel(Plain::run, 6); }
    let a = Plain { pc: 15, ..a };
    let text = BAD_VIEW@ + decimal(n);
    cells_add(BAD_VIEW@, decimal(n));
    crate::business_bounds::decimal_word(n);
    let b = Plain { pc: 18, x: e, h: c.h.push(cells(text)), used: a.used + decimal(n).len(),
        paid: a.paid + 8, ..a };
    assert(a.h.update(v as int, cells(text)) =~= b.h);
    assert(cells(decimal(n)).len() == decimal(n).len());
    assert(a.run(fs, bytes, 3) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 4); }
    c.follow(fs, bytes, a, Turn::Go(b));
    let d = Plain { pc: 20, x: Words::Put(c.l[2], Box::new(Words::Put(v, Box::new(e)))), paid: b.paid + 2, ..b };
    assert(b.run(fs, bytes, 2) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 3); }
    c.follow(fs, bytes, b, Turn::Go(d));
    let g = message_call(fs, bytes, w, d, e, v, text, c.l[2]);
    c.follow(fs, bytes, d, Turn::Go(g));
    let q = Plain { x: e, paid: g.paid + 2, ..g };
    assert(g.run(fs, bytes, 1) == Turn::Fail(v, q)) by { reveal_with_fuel(Plain::run, 2); }
    c.follow(fs, bytes, g, Turn::Fail(v, q));
    (v, q)
}

proof fn view_ends(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, a: u64, b: u64) -> (q: Plain)
    requires layout_code(fs, bytes, w), seeing(p, w, 36), held(p.h, p.l[1]),
        p.h[p.l[1] as int].len() == 3, p.h[p.l[1] as int][0] == a, p.h[p.l[1] as int][1] == b,
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: 44, l: p.l.update(4, a).update(5, b), paid: p.paid + 14, ..p }),
{
    let c = Plain { pc: 40, l: p.l.update(4, a), paid: p.paid + 7, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 5); }
    let q = Plain { pc: 44, l: p.l.update(4, a).update(5, b), paid: p.paid + 14, ..p };
    assert(c.run(fs, bytes, 4) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 5); }
    p.follow(fs, bytes, c, Turn::Go(q));
    q
}

/// Compare a slot with a literal or with another slot.
proof fn compared(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, a: u64, b: u64) -> (q: Plain)
    requires layout_code(fs, bytes, w), p.id == w.layout, p.l.len() == 7,
        p.pc == 60 && a == p.l[5] && b == 8 || p.pc == 64 && a == p.l[4] && b == p.l[5],
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: (p.pc + 3) as usize,
        x: Words::Put(bit(a == b), Box::new(p.x)), paid: p.paid + 6, ..p }),
{
    let q = Plain { pc: (p.pc + 3) as usize, x: Words::Put(bit(a == b), Box::new(p.x)), paid: p.paid + 6, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
    q
}

/// The conjunction of both tests and its branch.
proof fn pair_joined(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, d: Plain, a: bool, b: bool) -> (q: Plain)
    requires layout_code(fs, bytes, w), d.id == w.layout, d.pc == 68, d.l.len() == 7,
        d.x == Words::Put(bit(b), Box::new(Words::Put(bit(a), Box::new(Words::Empty)))),
    ensures d.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: if a && b { 70 } else { 76 }, x: Words::Empty, paid: d.paid + 5, ..d }),
{
    bits(a, b);
    let g = Plain { pc: if a && b { 70 } else { 75 }, x: Words::Empty, paid: d.paid + 5, ..d };
    assert(d.run(fs, bytes, 2) == Turn::Go(g)) by { reveal_with_fuel(Plain::run, 3); }
    if a && b { return g; }
    let q = Plain { pc: 76, ..g };
    one_step(fs, bytes, g, q);
    d.follow(fs, bytes, g, Turn::Go(q));
    q
}

/// Both operands of a join have a view, and the views differ.
proof fn pair_test(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), seeing(p, w, 60),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == went(p, if p.l[5] != 8 && p.l[4] != p.l[5] { 70 } else { 76 }, 31),
{
    hide(Plain::turn);
    hide(Plain::run);
    hide(numeric);
    let e = Words::Empty;
    let x = p.l[4];
    let y = p.l[5];
    let a = compared(fs, bytes, w, p, y, 8);
    neg_call(fs, bytes, w, a, e, bit(y == 8));
    let b = gave(a, bit(y != 8), e, a.paid + 7);
    p.follow(fs, bytes, a, Turn::Go(b));
    let c = compared(fs, bytes, w, b, x, y);
    p.follow(fs, bytes, b, Turn::Go(c));
    neg_call(fs, bytes, w, c, b.x, bit(x == y));
    let d = gave(c, bit(x != y), b.x, c.paid + 7);
    p.follow(fs, bytes, c, Turn::Go(d));
    let q = pair_joined(fs, bytes, w, d, y != 8, x != y);
    p.follow(fs, bytes, d, Turn::Go(q));
    q
}

pub(super) open spec fn joins(op: u64) -> bool { op == 21 || 25 <= op <= 27 }

/// The operands of a join must agree. The left one takes over the view
/// of the right one when it has none.
proof fn pair_stage(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (r: (u64, Plain))
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), seeing(p, w, 44),
        0 < p.h.len(), p.h.len() + 2 < u64::MAX,
    ensures r.1.paid <= p.paid + 110, ({
        let a = p.l[4];
        let b = p.l[5];
        if joins(p.l[0]) && a != 8 && b != 8 && a != b {
            p.leads(fs, bytes, Turn::Fail(r.0, r.1)) && refused(p, r.0, r.1, wrong_view(2, p.l[2]))
                && r.1.used <= p.used + 100 && r.1.h.len() == p.h.len() + 2 && r.1.id == w.layout && r.1.pc == 73
        } else {
            p.leads(fs, bytes, Turn::Go(r.1)) && seeing(r.1, w, 76) && r.1 == (Plain { pc: 76,
                l: p.l.update(4, if joins(p.l[0]) && a == 8 { b } else { a }), paid: r.1.paid, ..p })
        }
    }),
{
    hide(Plain::run);
    hide(Plain::turn);
    let a = p.l[4];
    let b = p.l[5];
    let q = test_join(fs, bytes, w, p, 27, 76);
    if !joins(p.l[0]) {
        assert(p.l.update(4, a) =~= p.l);
        return (0, q);
    }
    let c = test_slot(fs, bytes, q, 4, 8, 60);
    p.follow(fs, bytes, q, Turn::Go(c));
    let mut d = c;
    if a == 8 {
        d = Plain { pc: 60, l: c.l.update(4, b), paid: c.paid + 2, ..c };
        assert(c.run(fs, bytes, 3) == Turn::Go(d)) by {
            reveal_with_fuel(Plain::run, 4);
            reveal(Plain::turn);
        }
        p.follow(fs, bytes, c, Turn::Go(d));
    } else { assert(p.l.update(4, a) =~= p.l); }
    let g = pair_test(fs, bytes, w, d);
    p.follow(fs, bytes, d, Turn::Go(g));
    if g.pc == 76 { return (0, g); }
    assert(BAD_PAIR@.len() == 32);
    let (v, z) = refuse(fs, bytes, w, g, 2, BAD_PAIR@);
    p.follow(fs, bytes, g, Turn::Fail(v, z));
    assert(decimal(2) =~= seq![50u8]);
    assert(BAD_PAIR@ =~= BAD_VIEW@ + decimal(2));
    (v, z)
}

/// The view word of a row, from the operation and the left view.
pub(super) open spec fn end_view(op: u64, x: u64) -> u64 {
    if op < 4 { 1 } else if op == 5 || op == 20 { 7 } else if op == 7 { 4 } else if op == 8 { 5 }
    else if 9 <= op <= 10 || op == 33 { 6 } else if op == 15 || op == 19 { 2 }
    else if op == 16 || op == 18 { 3 }
    else if (op == 21 || 25 <= op <= 29) && 1 <= x <= 2 { x } else if op == 21 { 2 } else { 0 }
}

proof fn view_first(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires layout_code(fs, bytes, w), seeing(p, w, 76),
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 60, ({
        let op = p.l[0];
        if op < 4 || op == 5 || op == 20 || op == 7 || op == 8 { q == leaves(p, end_view(op, p.l[4]), q.paid) }
        else { q == went(p, 108, q.paid - p.paid) }
    }),
{
    hide(Plain::run);
    hide(Plain::turn);
    let op = p.l[0];
    let a = went(p, if op < 4 { 80 } else { 83 }, 7);
    assert(p.run(fs, bytes, 4) == Turn::Go(a)) by {
        reveal_with_fuel(Plain::run, 5);
        reveal(Plain::turn);
    }
    if op < 4 { let q = say(fs, bytes, a, 1); p.follow(fs, bytes, a, Turn::Go(q)); return q; }
    let b = test_two(fs, bytes, a, 5, 20, 94);
    p.follow(fs, bytes, a, Turn::Go(b));
    if op == 5 || op == 20 { let q = say(fs, bytes, b, 7); p.follow(fs, bytes, b, Turn::Go(q)); return q; }
    let c = test_slot(fs, bytes, b, 0, 7, 101);
    p.follow(fs, bytes, b, Turn::Go(c));
    if op == 7 { let q = say(fs, bytes, c, 4); p.follow(fs, bytes, c, Turn::Go(q)); return q; }
    let d = test_slot(fs, bytes, c, 0, 8, 108);
    p.follow(fs, bytes, c, Turn::Go(d));
    if op == 8 { let q = say(fs, bytes, d, 5); p.follow(fs, bytes, d, Turn::Go(q)); return q; }
    d
}

proof fn view_signed(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), seeing(p, w, 108),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == went(p, if 9 <= p.l[0] <= 10 || p.l[0] == 33 { 117 } else { 120 }, 47),
{
    hide(numeric);
    let e = Words::Empty;
    let op = p.l[0];
    assert(numeric(10, op, 33) == Some(bit(op == 33))) by { reveal(numeric); }
    let a = Plain { pc: 111, x: Words::Put(10, Box::new(Words::Put(9, Box::new(Words::Put(op, Box::new(e)))))),
        paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 4); }
    between_call(fs, bytes, w, a, e, op, 9, 10);
    let c = gave(a, bit(9 <= op <= 10), e, a.paid + 33);
    p.follow(fs, bytes, a, Turn::Go(c));
    bits(9 <= op <= 10, op == 33);
    let q = went(p, if 9 <= op <= 10 || op == 33 { 117 } else { 120 }, 47);
    assert(c.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    p.follow(fs, bytes, c, Turn::Go(q));
    q
}

proof fn view_kept(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), seeing(p, w, 151),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == if 1 <= p.l[4] <= 2 { leaves(p, p.l[4], p.paid + 38) } else { went(p, 159, 37) },
{
    let e = Words::Empty;
    let x = p.l[4];
    let a = Plain { pc: 154, x: Words::Put(2, Box::new(Words::Put(1, Box::new(Words::Put(x, Box::new(e)))))),
        paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 4); }
    between_call(fs, bytes, w, a, e, x, 1, 2);
    let c = gave(a, bit(1 <= x <= 2), e, a.paid + 33);
    p.follow(fs, bytes, a, Turn::Go(c));
    if 1 <= x <= 2 {
        let q = leaves(p, x, p.paid + 38);
        assert(c.run(fs, bytes, 3) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 4); }
        p.follow(fs, bytes, c, Turn::Go(q));
        q
    } else {
        let q = went(p, 159, 37);
        assert(c.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
        p.follow(fs, bytes, c, Turn::Go(q));
        q
    }
}

proof fn view_end(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain) -> (q: Plain)
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), seeing(p, w, 76),
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 260,
        q == leaves(p, end_view(p.l[0], p.l[4]), q.paid),
{
    hide(Plain::run);
    hide(Plain::turn);
    let op = p.l[0];
    let x = p.l[4];
    let a = view_first(fs, bytes, w, p);
    if op < 4 || op == 5 || op == 20 || op == 7 || op == 8 { return a; }
    let b = view_signed(fs, bytes, w, a);
    p.follow(fs, bytes, a, Turn::Go(b));
    if b.pc == 117 { let q = say(fs, bytes, b, 6); p.follow(fs, bytes, b, Turn::Go(q)); return q; }
    let c = test_two(fs, bytes, b, 15, 19, 131);
    p.follow(fs, bytes, b, Turn::Go(c));
    if c.pc == 128 { let q = say(fs, bytes, c, 2); p.follow(fs, bytes, c, Turn::Go(q)); return q; }
    let d = test_two(fs, bytes, c, 16, 18, 142);
    p.follow(fs, bytes, c, Turn::Go(d));
    if d.pc == 139 { let q = say(fs, bytes, d, 3); p.follow(fs, bytes, d, Turn::Go(q)); return q; }
    let mut z = test_join(fs, bytes, w, d, 29, 167);
    p.follow(fs, bytes, d, Turn::Go(z));
    if z.pc == 151 {
        let k = view_kept(fs, bytes, w, z);
        p.follow(fs, bytes, z, Turn::Go(k));
        if 1 <= x <= 2 { return k; }
        let m = test_slot(fs, bytes, k, 0, 21, 166);
        p.follow(fs, bytes, k, Turn::Go(m));
        if op == 21 { let q = say(fs, bytes, m, 2); p.follow(fs, bytes, m, Turn::Go(q)); return q; }
        z = went(m, 167, 0);
        assert(m.run(fs, bytes, 1) == Turn::Go(z)) by {
            reveal_with_fuel(Plain::run, 2);
            reveal(Plain::turn);
        }
        p.follow(fs, bytes, m, Turn::Go(z));
    }
    let q = say(fs, bytes, z, 0);
    p.follow(fs, bytes, z, Turn::Go(q));
    q
}

/// The production rule for the views of one row.
pub(super) open spec fn row_view(op: u64, a: u64, b: u64, c: u64) -> Result<Layout, usize> {
    crate::layout_spec(op, view_of(a), view_of(b), view_of(c))
}

/// Where layout stops: at the first operand whose view does not fit its
/// slot, or at a join of two different views.
pub(super) open spec fn view_site(op: u64, a: u64, b: u64, c: u64) -> int {
    if !view_fits(op, 2, c) || !view_fits(op, 0, a) || !view_fits(op, 1, b) { 21 } else { 73 }
}

/// The order of the checks in layout is the order of the rule.
proof fn view_rule(op: u64, a: u64, b: u64, c: u64)
    requires 1 <= op <= 33, a <= 8, b <= 8, c <= 8,
    ensures match row_view(op, a, b, c) {
        Err(i) => if !view_fits(op, 2, c) { i == 3 } else if !view_fits(op, 0, a) { i == 1 } else {
            i == 2 && (!view_fits(op, 1, b) || (joins(op) && a != 8 && b != 8 && a != b)) },
        Ok(v) => view_fits(op, 2, c) && view_fits(op, 0, a) && view_fits(op, 1, b)
            && !(joins(op) && a != 8 && b != 8 && a != b)
            && view_word(Some(v)) == end_view(op, if joins(op) && a == 8 { b } else { a }),
    },
{
    reveal(crate::layout_spec);
}

/// layout returns the view of the row for views that fit. Otherwise it
/// stops at the message with the number of the first wrong operand.
pub(super) proof fn layout_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words,
    op: u64, t: u64, line: u64, a: u64, b: u64, c: u64) -> (r: (u64, Plain))
    requires helper_code(fs, bytes, w), layout_code(fs, bytes, w), calls(fs, p, w.layout), 1 <= op <= 33,
        p.x == Words::Put(line, Box::new(Words::Put(t, Box::new(Words::Put(op, Box::new(x)))))),
        viewed(p.h, t, a, b, c), p.h.len() + 2 < u64::MAX,
    ensures r.1.paid <= p.paid + 2400, match row_view(op, a, b, c) {
        Ok(v) => p.leads(fs, bytes, Turn::Go(r.1)) && r.1 == gave(p, view_word(Some(v)), x, r.1.paid),
        Err(i) => p.leads(fs, bytes, Turn::Fail(r.0, r.1)) && refused(p, r.0, r.1, wrong_view(i as u64, line))
            && r.1.used <= p.used + 100 && r.1.h.len() == p.h.len() + 2 && r.1.id == w.layout
            && r.1.pc == view_site(op, a, b, c),
    },
{
    hide(Plain::run);
    hide(Plain::turn);
    view_rule(op, a, b, c);
    let o = layout_enter(fs, bytes, w, p, x, op, t, line);
    let (v, q) = view_pass(fs, bytes, w, o, 2, c);
    if !view_fits(op, 2, c) { p.follow(fs, bytes, o, Turn::Fail(v, q)); return (v, q); }
    p.follow(fs, bytes, o, Turn::Go(q));
    let (v, k) = view_pass(fs, bytes, w, q, 0, a);
    if !view_fits(op, 0, a) { p.follow(fs, bytes, q, Turn::Fail(v, k)); return (v, k); }
    p.follow(fs, bytes, q, Turn::Go(k));
    let (v, m) = view_pass(fs, bytes, w, k, 1, b);
    if !view_fits(op, 1, b) { p.follow(fs, bytes, k, Turn::Fail(v, m)); return (v, m); }
    p.follow(fs, bytes, k, Turn::Go(m));
    let n = view_ends(fs, bytes, w, m, a, b);
    p.follow(fs, bytes, m, Turn::Go(n));
    let (v, z) = pair_stage(fs, bytes, w, n);
    if joins(op) && a != 8 && b != 8 && a != b { p.follow(fs, bytes, n, Turn::Fail(v, z)); return (v, z); }
    p.follow(fs, bytes, n, Turn::Go(z));
    let g = view_end(fs, bytes, w, z);
    p.follow(fs, bytes, z, Turn::Go(g));
    (0, g)
}

proof fn layout_enter(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words, op: u64, t: u64,
    line: u64) -> (o: Plain)
    requires layout_code(fs, bytes, w), calls(fs, p, w.layout),
        p.x == Words::Put(line, Box::new(Words::Put(t, Box::new(Words::Put(op, Box::new(x)))))),
    ensures p.leads(fs, bytes, Turn::Go(o)), seeing(o, w, 2), o.l == seq![op, t, line, 2, 0u64, 0u64, 0u64],
        o.h == p.h && o.used == p.used && o.paid == p.paid + 5 && o.depth == p.depth + 1,
        o.rest == (Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }),
{
    let rest = Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) };
    let a = Plain { id: w.layout, pc: 0, x: Words::Empty, l: seq![op, t, line, 0u64, 0u64, 0u64, 0u64], rest,
        depth: p.depth + 1, paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by {
        reveal_with_fuel(top, 4);
        reveal_with_fuel(Plain::run, 2);
        assert(a.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    let o = Plain { pc: 2, l: seq![op, t, line, 2, 0u64, 0u64, 0u64], paid: a.paid + 2, ..a };
    assert(a.l.update(3, 2) =~= o.l);
    assert(a.run(fs, bytes, 2) == Turn::Go(o)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, a, Turn::Go(o));
    o
}
}
