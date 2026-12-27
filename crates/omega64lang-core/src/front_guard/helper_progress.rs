//! The small functions under parse_row on the plain machine. Those that
//! only compute need one theorem. The others get one each.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::row_code::*;
use crate::business_render::decimal;

verus! {
pub(super) open spec fn piled(s: Seq<u64>, x: Words) -> Words
    decreases s.len(),
{
    if s.len() == 0 { x } else { Words::Put(s.last(), Box::new(piled(s.drop_last(), x))) }
}

proof fn piled_push(s: Seq<u64>, v: u64, x: Words)
    ensures piled(s.push(v), x) == Words::Put(v, Box::new(piled(s, x))),
{
    assert(s.push(v).drop_last() =~= s);
}

proof fn piled_top(s: Seq<u64>, k: nat, x: Words)
    requires k <= s.len(),
    ensures top(piled(s, x), k) == Some((s.skip(s.len() - k), piled(s.take(s.len() - k), x))),
    decreases k,
{
    let n = s.len() as int;
    if k == 0 {
        assert(s.skip(n) =~= seq![] && s.take(n) =~= s);
    } else {
        let r = s.drop_last();
        piled_top(r, (k-1) as nat, x);
        assert(r.skip(n - k).push(s.last()) =~= s.skip(n - k));
        assert(r.take(n - k) =~= s.take(n - k));
    }
}

proof fn price_falls(fs: Seq<Function>, id: usize, i: int, j: int)
    requires 0 <= i <= j,
    ensures 0 <= price(fs, id, j) <= price(fs, id, i),
    decreases id, fs[id as int].code@.len() - i,
{
    let c = fs[id as int].code@;
    if i < c.len() {
        if let Kind::Call(k) = c[i].kind { if k < id { price_falls(fs, k, 0, 0); } }
        price_falls(fs, id, i + 1, if j > i { j } else { i + 1 });
    }
}

/// The state after the active function returns v.
pub(super) open spec fn leaves(p: Plain, v: u64, paid: int) -> Plain {
    match p.rest {
        Frames::Above { id, pc, x, l, rest } => Plain { id, pc: (pc + 1) as usize,
            x: Words::Put(v, Box::new(x)), l, rest: *rest, depth: p.depth - 1, paid, ..p },
        _ => p,
    }
}

proof fn numeric_agrees(op: usize, a: u64, b: u64, v: u64)
    requires crate::audit_rules::word_result(op, a, b, v),
    ensures numeric(op, a, b) == Some(v),
{
    if op == 0 && a + b > u64::MAX {
        assert((a + b) % 0x10000000000000000 == a + b - 0x10000000000000000) by (nonlinear_arith)
            requires 0x10000000000000000 <= a + b < 2 * 0x10000000000000000;
    }
    if op == 1 && a < b {
        assert((a - b) % 0x10000000000000000 == a - b + 0x10000000000000000) by (nonlinear_arith)
            requires -0x10000000000000000 < a - b < 0;
    }
}

/// A computed value is reached on the plain machine. Branches only go
/// forward, so the price of the code bounds the ticks.
pub(super) proof fn scalar(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, args: Seq<u64>, stack: Seq<u64>,
    out: u64, steps: nat) -> (paid: int)
    requires frame_result(fs, p.id, p.pc, args, stack, out, steps), p.l == args,
        p.x == piled(stack, Words::Empty), p.rest is Above, p.depth + p.id < 128,
    ensures p.leads(fs, bytes, Turn::Go(leaves(p, out, paid))),
        p.paid <= paid <= p.paid + price(fs, p.id, p.pc as int),
    decreases steps,
{
    let c = fs[p.id as int].code@;
    let kind = c[p.pc as int].kind;
    let n = stack.len() as int;
    let rest = (steps - 1) as nat;
    let next = (p.pc + 1) as usize;
    price_falls(fs, p.id, p.pc + 1, p.pc + 1);
    if kind == Kind::Return || kind == Kind::Finish {
        let q = leaves(p, out, p.paid);
        assert(p.turn(fs, bytes) == Turn::Go(q));
        one_step(fs, bytes, p, q);
        return p.paid;
    }
    if let Kind::Call(child) = kind {
        let f = fs[child as int];
        let keep = n - f.args;
        let v = choose |v: u64| frame_result(fs, child, 0, stack.skip(keep), seq![], v, rest)
            && frame_result(fs, p.id, next, args, #[trigger] stack.take(keep).push(v), out, rest);
        piled_top(stack, f.args as nat, Words::Empty);
        let a = p.turn(fs, bytes)->Go_0;
        one_step(fs, bytes, p, a);
        assert(a.l =~= stack.skip(keep));
        let t = scalar(fs, bytes, a, stack.skip(keep), seq![], v, rest);
        let b = leaves(a, v, t);
        p.follow(fs, bytes, a, Turn::Go(b));
        piled_push(stack.take(keep), v, Words::Empty);
        let u = scalar(fs, bytes, b, args, stack.take(keep).push(v), out, rest);
        p.follow(fs, bytes, b, Turn::Go(leaves(b, out, u)));
        assert(leaves(b, out, u) == leaves(p, out, u));
        return u;
    }
    let a = p.turn(fs, bytes)->Go_0;
    let s = match kind {
        Kind::Local(Local::Push(v)) => { piled_push(stack, v, Words::Empty); stack.push(v) },
        Kind::Local(Local::Get(i)) => {
            piled_push(stack, args[i as int], Words::Empty);
            stack.push(args[i as int])
        },
        Kind::Op(op) => {
            let v = choose |v: u64| #[trigger] crate::audit_rules::word_result(op, stack[n-2], stack[n-1], v)
                && frame_result(fs, p.id, next, args, stack.take(n-2).push(v), out, rest);
            numeric_agrees(op, stack[n-2], stack[n-1], v);
            reveal_with_fuel(piled, 3);
            assert(stack.drop_last().drop_last() =~= stack.take(n-2));
            piled_push(stack.take(n-2), v, Words::Empty);
            stack.take(n-2).push(v)
        },
        _ => {
            reveal_with_fuel(piled, 2);
            if let Kind::If(to) = kind { price_falls(fs, p.id, p.pc + 1, to as int); }
            seq![]
        },
    };
    assert(p.turn(fs, bytes) == Turn::Go(a));
    assert(a.x == piled(s, Words::Empty));
    one_step(fs, bytes, p, a);
    let u = scalar(fs, bytes, a, args, s, out, rest);
    p.follow(fs, bytes, a, Turn::Go(leaves(a, out, u)));
    assert(leaves(a, out, u) == leaves(p, out, u));
    u
}

pub(super) proof fn one_step(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain)
    requires p.turn(fs, bytes) == Turn::Go(q),
    ensures p.leads(fs, bytes, Turn::Go(q)),
{
    assert(p.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
}

/// A call leaves its value in place of its arguments.
pub(super) open spec fn gave(p: Plain, v: u64, x: Words, paid: int) -> Plain {
    Plain { pc: (p.pc + 1) as usize, x: Words::Put(v, Box::new(x)), paid, ..p }
}

/// Room for nested calls. A callee has a smaller number than its caller,
/// so the sum never grows.
pub(super) open spec fn calls(fs: Seq<Function>, p: Plain, callee: usize) -> bool {
    callee < p.id && 0 <= p.depth && p.depth + p.id < 128
        && fs[p.id as int].code@[p.pc as int].kind == Kind::Call(callee)
}

pub(super) proof fn computed(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, callee: usize,
    args: Seq<u64>, out: u64) -> (paid: int)
    requires calls(fs, p, callee), p.x == piled(args, x),
        frame_result(fs, callee, 0, args, seq![], out, PATH_LIMIT as nat),
    ensures p.leads(fs, bytes, Turn::Go(gave(p, out, x, paid))),
        p.paid <= paid <= p.paid + args.len() + price(fs, callee, 0),
{
    piled_top(args, args.len(), x);
    assert(args.skip(0) =~= args && args.take(0) =~= seq![]);
    let a = p.turn(fs, bytes)->Go_0;
    one_step(fs, bytes, p, a);
    assert(a.l =~= args);
    let t = scalar(fs, bytes, a, args, seq![], out, PATH_LIMIT as nat);
    p.follow(fs, bytes, a, Turn::Go(leaves(a, out, t)));
    assert(leaves(a, out, t) == gave(p, out, x, t));
    t
}

pub(super) open spec fn bit(b: bool) -> u64 { if b { 1 } else { 0 } }

pub(super) proof fn neg_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words, v: u64)
    requires helper_code(fs, bytes, w), calls(fs, p, w.neg), p.x == Words::Put(v, Box::new(x)),
    ensures p.leads(fs, bytes, Turn::Go(gave(p, bit(v == 0), x, p.paid + 7))),
        p.run(fs, bytes, 5) == Turn::Go(gave(p, bit(v == 0), x, p.paid + 7)),
{
    let q = gave(p, bit(v == 0), x, p.paid + 7);
    reveal_with_fuel(top, 2);
    assert(p.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
}

/// Both bounds read two slots, compare in the given order, and retain the previous stack.
#[verifier::spinoff_prover]
proof fn between_compare(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize) -> (q: Plain)
    requires p.id < fs.len(), p.pc + 3 <= usize::MAX, i < p.l.len(), j < p.l.len(), ({
        let code = fs[p.id as int].code@;
        &&& p.pc + 2 < code.len()
        &&& code[p.pc as int].kind == Kind::Local(Local::Get(i))
        &&& code[p.pc + 1].kind == Kind::Local(Local::Get(j))
        &&& code[p.pc + 2].kind == Kind::Op(11)
    }),
    ensures p.run(fs, bytes, 3) == Turn::Go(q),
        q == (Plain { pc: (p.pc + 3) as usize, paid: p.paid + 6,
            x: Words::Put(bit(p.l[i as int] < p.l[j as int]), Box::new(p.x)), ..p }),
{
    let q = Plain { pc: (p.pc + 3) as usize, paid: p.paid + 6,
        x: Words::Put(bit(p.l[i as int] < p.l[j as int]), Box::new(p.x)), ..p };
    reveal_with_fuel(Plain::run, 4);
    assert(p.run(fs, bytes, 3) == Turn::Go(q));
    q
}

#[verifier::spinoff_prover]
proof fn between_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, lo: bool, hi: bool)
    requires p.id < fs.len(), p.pc < usize::MAX, p.rest is Above,
        p.x == Words::Put(bit(hi), Box::new(Words::Put(bit(lo), Box::new(Words::Empty)))),
        ({
            let code = fs[p.id as int].code@;
            &&& p.pc + 1 < code.len()
            &&& code[p.pc as int].kind == Kind::Op(7)
            &&& code[p.pc + 1].kind == Kind::Finish
        }),
    ensures p.run(fs, bytes, 2) == Turn::Go(leaves(p, bit(lo && hi), p.paid + 4)),
{
    assert((0u64 & 0u64) == 0u64 && (0u64 & 1u64) == 0u64
        && (1u64 & 0u64) == 0u64 && (1u64 & 1u64) == 1u64) by (compute);
    reveal_with_fuel(Plain::run, 3);
}

pub(super) proof fn between_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words,
    v: u64, a: u64, b: u64)
    requires helper_code(fs, bytes, w), calls(fs, p, w.between),
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(v, Box::new(x)))))),
    ensures p.leads(fs, bytes, Turn::Go(gave(p, bit(a <= v <= b), x, p.paid + 33))),
        p.run(fs, bytes, 19) == Turn::Go(gave(p, bit(a <= v <= b), x, p.paid + 33)),
{
    let start = Plain { id: w.between, pc: 0, x: Words::Empty, l: seq![v, a, b],
        rest: Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) },
        depth: p.depth + 1, paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(start)) by {
        reveal_with_fuel(top, 4);
        reveal_with_fuel(Plain::run, 2);
        assert(ext_equal(start.l, p.turn(fs, bytes)->Go_0.l));
    }
    let c = between_compare(fs, bytes, start, 0, 1);
    neg_call(fs, bytes, w, c, Words::Empty, bit(v < a));
    let d = gave(c, bit(a <= v), Words::Empty, c.paid + 7);
    let g = between_compare(fs, bytes, d, 2, 0);
    neg_call(fs, bytes, w, g, d.x, bit(b < v));
    let h = gave(g, bit(v <= b), d.x, g.paid + 7);
    between_return(fs, bytes, h, a <= v, v <= b);
    g.chain(fs, bytes, 5, h, 2);
    d.chain(fs, bytes, 3, g, 7);
    c.chain(fs, bytes, 5, d, 10);
    start.chain(fs, bytes, 3, c, 15);
    p.chain(fs, bytes, 1, start, 18);
    assert(p.run(fs, bytes, 19) == Turn::Go(gave(p, bit(a <= v <= b), x, p.paid + 33)));
}

/// Bytes that end in " on line n".
pub(super) open spec fn located(text: Seq<u8>, n: u64) -> Seq<u8> { text + ON_LINE@ + decimal(n) }

/// Heap after on_line: its literal is a new buffer, msg grew in place.
pub(super) open spec fn lined(h: Seq<Seq<u64>>, msg: u64, text: Seq<u8>, n: u64) -> Seq<Seq<u64>> {
    h.push(cells(ON_LINE@)).update(msg as int, cells(located(text, n)))
}

pub(super) proof fn cells_add(a: Seq<u8>, b: Seq<u8>)
    ensures cells(a) + cells(b) == cells(a + b),
{
    assert(cells(a) + cells(b) =~= cells(a + b));
}

pub(super) proof fn message_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words,
    msg: u64, text: Seq<u8>, n: u64) -> (q: Plain)
    requires helper_code(fs, bytes, w), calls(fs, p, w.message), p.h.len() < u64::MAX,
        p.x == Words::Put(n, Box::new(Words::Put(msg, Box::new(x)))),
        held(p.h, msg), p.h[msg as int] == cells(text),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { h: lined(p.h, msg, text, n), used: q.used, ..gave(p, msg, x, p.paid + 13) }),
        p.used <= q.used <= p.used + 38,
{
    let l = seq![msg, n];
    let rest = Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) };
    let e = Words::Empty;
    let g = cells(ON_LINE@);
    let t = p.h.len() as u64;
    assert(ON_LINE@.len() == 9);
    let a = Plain { id: w.message, pc: 2, x: Words::Put(t, Box::new(Words::Put(msg, Box::new(e)))), l, rest,
        depth: p.depth + 1, paid: p.paid + 4, h: p.h.push(g), used: p.used + 9, ..p };
    assert(p.run(fs, bytes, 3) == Turn::Go(a)) by {
        reveal_with_fuel(top, 3);
        reveal_with_fuel(Plain::run, 4);
        assert(a.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    let one = text + ON_LINE@;
    cells_add(text, ON_LINE@);
    let b = Plain { pc: 3, x: e, h: a.h.update(msg as int, cells(one)), used: a.used + 9, paid: a.paid + 3, ..a };
    assert(a.run(fs, bytes, 1) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 2); }
    p.follow(fs, bytes, a, Turn::Go(b));
    cells_add(one, decimal(n));
    crate::business_bounds::decimal_word(n);
    let q = Plain { h: lined(p.h, msg, text, n), used: b.used + decimal(n).len(), ..gave(p, msg, x, p.paid + 13) };
    assert(b.h.update(msg as int, cells(one + decimal(n))) =~= q.h);
    assert(b.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    p.follow(fs, bytes, b, Turn::Go(q));
    q
}

/// A refusal carries exactly these bytes, and the buffers in use by the
/// caller are intact.
pub(super) open spec fn refused(p: Plain, v: u64, q: Plain, text: Seq<u8>) -> bool {
    v < q.h.len() && q.h[v as int] == cells(text)
}

/// The four instructions that name the line and stop.
pub(super) proof fn refuse(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, slot: usize,
    text: Seq<u8>) -> (r: (u64, Plain))
    requires helper_code(fs, bytes, w), w.message < p.id, 0 <= p.depth, p.depth + p.id < 128,
        p.h.len() + 1 < u64::MAX, p.h.len() > 0, slot < p.l.len(), text.len() <= 32, ({
            let c = fs[p.id as int].code@;
            &&& column_text(c[p.pc as int].kind, bytes, text) && p.pc + 3 < usize::MAX
            &&& c[p.pc + 1].kind == Kind::Local(Local::Get(slot))
            &&& c[p.pc + 2].kind == Kind::Call(w.message) && c[p.pc + 3].kind == Kind::Op(23)
        }),
    ensures p.leads(fs, bytes, Turn::Fail(r.0, r.1)), refused(p, r.0, r.1, located(text, p.l[slot as int])),
        r.1.paid <= p.paid + 18, r.1.used <= p.used + 70, r.1.h.len() == p.h.len() + 2,
        r.1.id == p.id, r.1.pc == p.pc + 3,
{
    let n = p.l[slot as int];
    let v = p.h.len() as u64;
    let a = Plain { pc: (p.pc + 2) as usize, x: Words::Put(n, Box::new(Words::Put(v, Box::new(p.x)))),
        h: p.h.push(cells(text)), used: p.used + text.len(), paid: p.paid + 2, ..p };
    assert(cells(text).len() == text.len());
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    let b = message_call(fs, bytes, w, a, p.x, v, text, n);
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = Plain { x: p.x, paid: b.paid + 2, ..b };
    assert(b.run(fs, bytes, 1) == Turn::Fail(v, q)) by { reveal_with_fuel(Plain::run, 2); }
    p.follow(fs, bytes, b, Turn::Fail(v, q));
    (v, q)
}
}
