//! Nine selector functions return for every argument. Each theorem starts
//! at a call in any state with room for the nested calls and gives the
//! value, the exact number of steps and the exact price. No theorem asks
//! for a finished run. Blocks of instructions that these functions share
//! have one lemma each, so a longer function costs one line per block.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::helper_progress::{bit, calls, gave, leaves};
use super::leaf_tables::FACTOR_SLOTS;
use super::leaf_code::{factor_code, kind_code, ones_code, swap_code, tail_shape};

verus! {
/// n instructions lead from p to q, and none of them is a buffer
/// instruction. A failure or a missing operand on the way makes it false.
#[verifier::opaque]
pub(super) open spec fn goes(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain) -> bool
    decreases n,
{
    if n == 0 { q == p } else {
        &&& !crate::procedure::buffer_kind(fs[p.id as int].code@[p.pc as int].kind)
        &&& match p.turn(fs, bytes) {
            Turn::Go(r) => goes(fs, bytes, r, (n - 1) as nat, q),
            _ => false,
        }
    }
}

pub(super) proof fn goes_on(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, m: nat, r: Plain)
    requires goes(fs, bytes, p, n, q), goes(fs, bytes, q, m, r),
    ensures goes(fs, bytes, p, n + m, r),
    decreases n,
{
    reveal_with_fuel(goes, 2);
    if n > 0 {
        if let Turn::Go(s) = p.turn(fs, bytes) { goes_on(fs, bytes, s, (n - 1) as nat, q, m, r); }
    }
}

/// Every state on the way holds the contents and the total of p.
pub(super) open spec fn untouched(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat) -> bool {
    forall |k: nat| k <= n ==> match #[trigger] p.run(fs, bytes, k) {
        Turn::Go(q) => q.h == p.h && q.used == p.used,
        _ => false,
    }
}

/// The call at p returns v in place of its arguments after n steps and
/// ticks more. It touches no buffer, so it fits whenever its start fits,
/// and it breaks no rule of a stream.
pub(super) open spec fn yields(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat,
    ticks: int) -> bool {
    let q = gave(p, v, x, p.paid + ticks);
    &&& p.run(fs, bytes, n) == Turn::Go(q) && p.leads(fs, bytes, Turn::Go(q))
    &&& q.h == p.h && q.used == p.used && untouched(fs, bytes, p, n)
    &&& p.safe(fs, bytes, n) && (p.fits(fs, bytes, 0) ==> p.fits(fs, bytes, n))
}

/// Only buffer instructions change contents or the total.
proof fn quiet(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain)
    requires p.turn(fs, bytes) == Turn::Go(q),
        !crate::procedure::buffer_kind(fs[p.id as int].code@[p.pc as int].kind),
    ensures q.h == p.h, q.used == p.used, p.safe(fs, bytes, 1),
{
    reveal_with_fuel(Plain::safe, 2);
}

proof fn goes_quiet(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain)
    requires goes(fs, bytes, p, n, q),
    ensures p.run(fs, bytes, n) == Turn::Go(q), q.h == p.h, q.used == p.used, p.safe(fs, bytes, n),
        p.fits(fs, bytes, 0) ==> p.fits(fs, bytes, n),
    decreases n,
{
    reveal_with_fuel(goes, 2);
    if n > 0 {
        let r = p.turn(fs, bytes)->Go_0;
        quiet(fs, bytes, p, r);
        goes_quiet(fs, bytes, r, (n - 1) as nat, q);
    }
}

proof fn goes_part(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, q: Plain, k: nat) -> (r: Plain)
    requires goes(fs, bytes, p, n, q), k <= n,
    ensures goes(fs, bytes, p, k, r),
    decreases k,
{
    reveal_with_fuel(goes, 2);
    if k == 0 { p } else { goes_part(fs, bytes, p.turn(fs, bytes)->Go_0, (n - 1) as nat, q, (k - 1) as nat) }
}

proof fn goes_back(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, v: u64, n: nat, ticks: int)
    requires goes(fs, bytes, p, n, gave(p, v, x, p.paid + ticks)),
    ensures yields(fs, bytes, p, x, v, n, ticks),
{
    let q = gave(p, v, x, p.paid + ticks);
    goes_quiet(fs, bytes, p, n, q);
    assert forall |k: nat| k <= n implies match #[trigger] p.run(fs, bytes, k) {
        Turn::Go(q) => q.h == p.h && q.used == p.used,
        _ => false,
    } by {
        let r = goes_part(fs, bytes, p, n, q, k);
        goes_quiet(fs, bytes, p, k, r);
    }
}

pub(super) open spec fn one(a: u64) -> Words { Words::Put(a, Box::new(Words::Empty)) }

/// A state inside the function id that p calls. x stays below the call.
pub(super) open spec fn inner(p: Plain, id: usize, x: Words, pc: usize, s: Words, l: Seq<u64>, ticks: int)
    -> Plain {
    Plain { id, pc, x: s, l, rest: Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) },
        depth: p.depth + 1, paid: p.paid + ticks, ..p }
}

/// The instruction i places after p.
pub(super) open spec fn at(fs: Seq<Function>, p: Plain, i: int) -> Kind { fs[p.id as int].code@[p.pc + i].kind }

pub(super) open spec fn moved(p: Plain, k: int, x: Words, l: Seq<u64>, ticks: int) -> Plain {
    Plain { pc: (p.pc + k) as usize, x, l, paid: p.paid + ticks, ..p }
}

pub(super) open spec fn with(s: u64, c: bool, m: u64) -> u64 { if c { s | m } else { s } }

/// A shift by 64 or more gives zero.
pub(super) open spec fn left(a: u64, b: u64) -> u64 { if b < 64 { a << b } else { 0 } }
pub(super) open spec fn right(a: u64, b: u64) -> u64 { if b < 64 { a >> b } else { 0 } }

pub(super) open spec fn when(c: bool, n: int) -> int { if c { n } else { 0 } }

// Shared blocks.

/// if s m or >s end
pub(super) proof fn mark(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, m: u64, w: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), p.x == Words::Put(w, Box::new(e)),
        at(fs, p, 0) == Kind::If((p.pc + 6) as usize), at(fs, p, 1) == Kind::Local(Local::Get(i)),
        at(fs, p, 2) == Kind::Local(Local::Push(m)), at(fs, p, 3) == Kind::Op(8),
        at(fs, p, 4) == Kind::Local(Local::Set(i)), at(fs, p, 5) == Kind::End(None),
    ensures goes(fs, bytes, p, (1 + when(w != 0, 5)) as nat, q),
        q == moved(p, 6, e, p.l.update(i as int, with(p.l[i as int], w != 0, m)), 1 + when(w != 0, 7)),
{
    reveal_with_fuel(goes, 7);
    assert(p.l.update(i as int, p.l[i as int]) =~= p.l);
    moved(p, 6, e, p.l.update(i as int, with(p.l[i as int], w != 0, m)), 1 + when(w != 0, 7))
}

/// s m or >s
pub(super) proof fn joined(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, m: u64) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Push(m)),
        at(fs, p, 2) == Kind::Op(8), at(fs, p, 3) == Kind::Local(Local::Set(i)),
    ensures goes(fs, bytes, p, 4, q), q == moved(p, 4, p.x, p.l.update(i as int, p.l[i as int] | m), 7),
{
    reveal_with_fuel(goes, 5);
    moved(p, 4, p.x, p.l.update(i as int, p.l[i as int] | m), 7)
}

/// a b op, where the operation is one that always has a value.
pub(super) proof fn binary_of(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, k: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), j < p.l.len(), k <= 11, k != 3, k != 4,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Op(k),
    ensures goes(fs, bytes, p, 3, q),
        q == moved(p, 3, Words::Put(numeric(k, p.l[i as int], p.l[j as int]).unwrap(), Box::new(p.x)), p.l, 6),
{
    reveal_with_fuel(goes, 4);
    moved(p, 3, Words::Put(numeric(k, p.l[i as int], p.l[j as int]).unwrap(), Box::new(p.x)), p.l, 6)
}

/// a c op with a constant c.
pub(super) proof fn binary_by(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64, k: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), k <= 11, k != 3, k != 4,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Push(c)),
        at(fs, p, 2) == Kind::Op(k),
    ensures goes(fs, bytes, p, 3, q),
        q == moved(p, 3, Words::Put(numeric(k, p.l[i as int], c).unwrap(), Box::new(p.x)), p.l, 6),
{
    reveal_with_fuel(goes, 4);
    moved(p, 3, Words::Put(numeric(k, p.l[i as int], c).unwrap(), Box::new(p.x)), p.l, 6)
}

/// a b or b xor
pub(super) proof fn missing(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), j < p.l.len(),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Op(8), at(fs, p, 3) == Kind::Local(Local::Get(j)), at(fs, p, 4) == Kind::Op(9),
    ensures goes(fs, bytes, p, 5, q), q == moved(p, 5,
        Words::Put((p.l[i as int] | p.l[j as int]) ^ p.l[j as int], Box::new(p.x)), p.l, 11),
{
    reveal_with_fuel(goes, 6);
    moved(p, 5, Words::Put((p.l[i as int] | p.l[j as int]) ^ p.l[j as int], Box::new(p.x)), p.l, 11)
}

/// The condition alone.
pub(super) proof fn branch(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, to: usize, w: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, p.x == Words::Put(w, Box::new(e)), at(fs, p, 0) == Kind::If(to),
    ensures goes(fs, bytes, p, 1, q),
        q == (Plain { pc: if w != 0 { (p.pc + 1) as usize } else { to }, x: e, paid: p.paid + 1, ..p }),
{
    reveal_with_fuel(goes, 2);
    Plain { pc: if w != 0 { (p.pc + 1) as usize } else { to }, x: e, paid: p.paid + 1, ..p }
}

pub(super) proof fn close(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (q: Plain)
    requires p.pc < 1000, at(fs, p, 0) == Kind::End(None),
    ensures goes(fs, bytes, p, 1, q), q == moved(p, 1, p.x, p.l, 0),
{
    reveal_with_fuel(goes, 2);
    moved(p, 1, p.x, p.l, 0)
}

pub(super) proof fn load(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), at(fs, p, 0) == Kind::Local(Local::Get(i)),
    ensures goes(fs, bytes, p, 1, q), q == moved(p, 1, Words::Put(p.l[i as int], Box::new(p.x)), p.l, 1),
{
    reveal_with_fuel(goes, 2);
    moved(p, 1, Words::Put(p.l[i as int], Box::new(p.x)), p.l, 1)
}

pub(super) proof fn store(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, w: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), at(fs, p, 0) == Kind::Local(Local::Set(i)),
        p.x == Words::Put(w, Box::new(e)),
    ensures goes(fs, bytes, p, 1, q), q == moved(p, 1, e, p.l.update(i as int, w), 1),
{
    reveal_with_fuel(goes, 2);
    moved(p, 1, e, p.l.update(i as int, w), 1)
}

/// One operation on the two top words.
pub(super) proof fn combine(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: usize, a: u64, b: u64, e: Words) -> (q: Plain)
    requires p.pc < 1000, k <= 11, k != 3, k != 4, at(fs, p, 0) == Kind::Op(k),
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(e)))),
    ensures goes(fs, bytes, p, 1, q), q == moved(p, 1, Words::Put(numeric(k, a, b).unwrap(), Box::new(e)), p.l, 4),
{
    reveal_with_fuel(goes, 2);
    moved(p, 1, Words::Put(numeric(k, a, b).unwrap(), Box::new(e)), p.l, 4)
}

/// v v 1 op meet
pub(super) proof fn beside(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, k: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), k <= 1,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(i)),
        at(fs, p, 2) == Kind::Local(Local::Push(1)), at(fs, p, 3) == Kind::Op(k), at(fs, p, 4) == Kind::Op(7),
    ensures goes(fs, bytes, p, 5, q), q == moved(p, 5,
        Words::Put(p.l[i as int] & numeric(k, p.l[i as int], 1).unwrap(), Box::new(p.x)), p.l, 11),
{
    reveal_with_fuel(goes, 6);
    moved(p, 5, Words::Put(p.l[i as int] & numeric(k, p.l[i as int], 1).unwrap(), Box::new(p.x)), p.l, 11)
}

/// v v 1 shr or c eq
pub(super) proof fn halves(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, c: u64) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(i)),
        at(fs, p, 2) == Kind::Local(Local::Push(1)), at(fs, p, 3) == Kind::Op(6), at(fs, p, 4) == Kind::Op(8),
        at(fs, p, 5) == Kind::Local(Local::Push(c)), at(fs, p, 6) == Kind::Op(10),
    ensures goes(fs, bytes, p, 7, q), q == moved(p, 7,
        Words::Put(bit((p.l[i as int] | (p.l[i as int] >> 1)) == c), Box::new(p.x)), p.l, 16),
{
    let v = p.l[i as int];
    let a = moved(p, 5, Words::Put(v | (v >> 1), Box::new(p.x)), p.l, 11);
    assert(goes(fs, bytes, p, 5, a)) by { reveal_with_fuel(goes, 6); }
    let q = moved(p, 7, Words::Put(bit((v | (v >> 1)) == c), Box::new(p.x)), p.l, 16);
    assert(goes(fs, bytes, a, 2, q)) by { reveal_with_fuel(goes, 3); }
    goes_on(fs, bytes, p, 5, a, 2, q);
    q
}

/// a b or c xor >s
pub(super) proof fn outside(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, c: u64, s: usize) -> (q: Plain)
    requires p.pc < 900, i < p.l.len(), j < p.l.len(), s < p.l.len(),
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Op(8), at(fs, p, 3) == Kind::Local(Local::Push(c)), at(fs, p, 4) == Kind::Op(9),
        at(fs, p, 5) == Kind::Local(Local::Set(s)),
    ensures goes(fs, bytes, p, 6, q),
        q == moved(p, 6, p.x, p.l.update(s as int, (p.l[i as int] | p.l[j as int]) ^ c), 12),
{
    let w = p.l[i as int] | p.l[j as int];
    let a = binary_of(fs, bytes, p, i, j, 8);
    let q = moved(p, 6, p.x, p.l.update(s as int, w ^ c), 12);
    assert(goes(fs, bytes, a, 3, q)) by { reveal_with_fuel(goes, 4); }
    goes_on(fs, bytes, p, 3, a, 3, q);
    q
}

/// s m o shl or, then the end of the body.
pub(super) proof fn placed(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, k: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), j < p.l.len(), k < p.l.len(), p.rest is Above,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Local(Local::Get(k)), at(fs, p, 3) == Kind::Op(5), at(fs, p, 4) == Kind::Op(8),
        at(fs, p, 5) == Kind::Finish,
    ensures goes(fs, bytes, p, 6, q),
        q == leaves(p, p.l[i as int] | left(p.l[j as int], p.l[k as int]), p.paid + 11),
{
    reveal_with_fuel(goes, 7);
    leaves(p, p.l[i as int] | left(p.l[j as int], p.l[k as int]), p.paid + 11)
}

/// The one word on the stack is the result.
pub(super) proof fn result(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64) -> (q: Plain)
    requires p.pc < 1000, p.x == one(v), p.rest is Above, at(fs, p, 0) == Kind::Finish,
    ensures goes(fs, bytes, p, 1, q), q == leaves(p, v, p.paid),
{
    reveal_with_fuel(goes, 2);
    leaves(p, v, p.paid)
}

/// The local at the end of the body is the result.
pub(super) proof fn last(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), p.rest is Above,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Finish,
    ensures goes(fs, bytes, p, 2, q), q == leaves(p, p.l[i as int], p.paid + 1),
{
    reveal_with_fuel(goes, 3);
    leaves(p, p.l[i as int], p.paid + 1)
}

/// The call instruction. Locals after the arguments start at zero.
pub(super) proof fn enter(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, x: Words, id: usize, a: Seq<u64>, l: Seq<u64>)
    -> (q: Plain)
    requires calls(fs, p, id), top(p.x, fs[id as int].args as nat) == Some((a, x)),
        a.len() == fs[id as int].args <= l.len() == fs[id as int].slots,
        forall |i: int| 0 <= i < l.len() ==> #[trigger] l[i] == if i < a.len() { a[i] } else { 0 },
    ensures goes(fs, bytes, p, 1, q), q == inner(p, id, x, 0, Words::Empty, l, a.len() as int),
{
    reveal_with_fuel(goes, 2);
    let q = inner(p, id, x, 0, Words::Empty, l, a.len() as int);
    assert(p.turn(fs, bytes)->Go_0.l =~= l);
    q
}

pub(super) proof fn neg_goes(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, v: u64)
    requires super::neg_code(fs, id), calls(fs, p, id), p.x == Words::Put(v, Box::new(x)),
    ensures goes(fs, bytes, p, 5, gave(p, bit(v == 0), x, p.paid + 7)),
{
    reveal_with_fuel(top, 2);
    let a = enter(fs, bytes, p, x, id, seq![v], seq![v]);
    let q = gave(p, bit(v == 0), x, p.paid + 7);
    assert(goes(fs, bytes, a, 4, q)) by { reveal_with_fuel(goes, 5); }
    goes_on(fs, bytes, p, 1, a, 4, q);
}

pub(super) proof fn both_bits(a: bool, b: bool)
    ensures bit(a) | bit(b) == bit(a || b), bit(a) & bit(b) == bit(a && b),
{
    assert((0u64 | 0u64) == 0 && (0u64 | 1u64) == 1 && (1u64 | 0u64) == 1 && (1u64 | 1u64) == 1
        && (0u64 & 0u64) == 0 && (0u64 & 1u64) == 0 && (1u64 & 0u64) == 0 && (1u64 & 1u64) == 1) by (bit_vector);
}

pub(super) proof fn between_goes(fs: Seq<Function>, bytes: Seq<u8>, id: usize, neg: usize, p: Plain, x: Words,
    v: u64, a: u64, b: u64)
    requires super::between_code(fs, id, neg), calls(fs, p, id),
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(v, Box::new(x)))))),
    ensures goes(fs, bytes, p, 19, gave(p, bit(a <= v <= b), x, p.paid + 33)),
{
    let l = seq![v, a, b];
    assert(top(p.x, 3) == Some((l, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= l);
    }
    let c = enter(fs, bytes, p, x, id, l, l);
    let d = binary_of(fs, bytes, c, 0, 1, 11);
    neg_goes(fs, bytes, neg, d, Words::Empty, bit(v < a));
    let e = gave(d, bit(a <= v), Words::Empty, d.paid + 7);
    let f = binary_of(fs, bytes, e, 2, 0, 11);
    neg_goes(fs, bytes, neg, f, e.x, bit(b < v));
    let g = gave(f, bit(v <= b), e.x, f.paid + 7);
    let q = gave(p, bit(a <= v <= b), x, p.paid + 33);
    both_bits(a <= v, v <= b);
    assert(goes(fs, bytes, g, 2, q)) by { reveal_with_fuel(goes, 3); }
    goes_on(fs, bytes, p, 1, c, 3, d);
    goes_on(fs, bytes, p, 4, d, 5, e);
    goes_on(fs, bytes, p, 9, e, 3, f);
    goes_on(fs, bytes, p, 12, f, 5, g);
    goes_on(fs, bytes, p, 17, g, 2, q);
}

// 53 sel_bit

pub(super) open spec fn bit_value(word: u64, pos: u64) -> u64 { right(word, pos) & 1 }

/// Bit pos of word, and zero for a position of 64 or more.
pub(super) proof fn bit_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, word: u64, pos: u64)
    requires sel_bit_code(fs, id), calls(fs, p, id), p.x == Words::Put(pos, Box::new(Words::Put(word, Box::new(x)))),
    ensures yields(fs, bytes, p, x, bit_value(word, pos), 7, 13),
{
    let l = seq![word, pos];
    assert(top(p.x, 2) == Some((l, x))) by {
        reveal_with_fuel(top, 3);
        assert(top(p.x, 2)->Some_0.0 =~= l);
    }
    let a = enter(fs, bytes, p, x, id, l, l);
    let q = gave(p, bit_value(word, pos), x, p.paid + 13);
    let b = binary_of(fs, bytes, a, 0, 1, 6);
    assert(goes(fs, bytes, b, 3, q)) by { reveal_with_fuel(goes, 4); }
    goes_on(fs, bytes, a, 3, b, 3, q);
    goes_on(fs, bytes, p, 1, a, 6, q);
    goes_back(fs, bytes, p, x, bit_value(word, pos), 7, 13);
}

// 67 sel_transpose_swap

pub(super) open spec fn swap_value(word: u64, distance: u64, mask: u64) -> u64 {
    let differing = (word ^ right(word, distance)) & mask;
    (word ^ differing) ^ left(differing, distance)
}

pub(super) proof fn swap_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, word: u64,
    distance: u64, mask: u64)
    requires swap_code(fs, id), calls(fs, p, id),
        p.x == Words::Put(mask, Box::new(Words::Put(distance, Box::new(Words::Put(word, Box::new(x)))))),
    ensures yields(fs, bytes, p, x, swap_value(word, distance, mask), 17, 36),
{
    let l = seq![word, distance, mask];
    assert(top(p.x, 3) == Some((l, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= l);
    }
    let a = enter(fs, bytes, p, x, id, l, seq![word, distance, mask, 0]);
    let e = Words::Empty;
    let s = right(word, distance);
    let d = (word ^ s) & mask;
    let b1 = load(fs, bytes, a, 0);
    let b2 = binary_of(fs, bytes, b1, 0, 1, 6);
    let b3 = combine(fs, bytes, b2, 9, word, s, e);
    let b4 = load(fs, bytes, b3, 2);
    let b5 = combine(fs, bytes, b4, 7, word ^ s, mask, e);
    let b6 = store(fs, bytes, b5, 3, d, e);
    let c1 = binary_of(fs, bytes, b6, 0, 3, 9);
    let c2 = binary_of(fs, bytes, c1, 3, 1, 5);
    let c3 = combine(fs, bytes, c2, 9, word ^ d, left(d, distance), e);
    let v = swap_value(word, distance, mask);
    let q = result(fs, bytes, c3, v);
    goes_on(fs, bytes, p, 1, a, 1, b1);
    goes_on(fs, bytes, p, 2, b1, 3, b2);
    goes_on(fs, bytes, p, 5, b2, 1, b3);
    goes_on(fs, bytes, p, 6, b3, 1, b4);
    goes_on(fs, bytes, p, 7, b4, 1, b5);
    goes_on(fs, bytes, p, 8, b5, 1, b6);
    goes_on(fs, bytes, p, 9, b6, 3, c1);
    goes_on(fs, bytes, p, 12, c1, 3, c2);
    goes_on(fs, bytes, p, 15, c2, 1, c3);
    goes_on(fs, bytes, p, 16, c3, 1, q);
    assert(q == gave(p, v, x, p.paid + 36));
    goes_back(fs, bytes, p, x, v, 17, 36);
}

// 70 factor_slots and 78 trial_slots. Only the distance of the two slots
// differs.

pub(super) open spec fn pair_value(sel: u64, mask: u64, y: u64, slot: u64, k: u64) -> u64 {
    with(with(sel, mask & y != 0, left(1, slot.wrapping_add(k))), (mask | y) ^ y != 0, left(1, slot))
}

pub(super) open spec fn pair_steps(mask: u64, y: u64) -> nat {
    (13 + when(mask & y != 0, 9) + when((mask | y) ^ y != 0, 7)) as nat
}

pub(super) open spec fn pair_ticks(mask: u64, y: u64) -> int {
    24 + when(mask & y != 0, 17) + when((mask | y) ^ y != 0, 12)
}

spec fn pair_code(fs: Seq<Function>, id: usize, k: u64) -> bool {
    let c = fs[id as int].code@;
    &&& fs[id as int].args == 4 && fs[id as int].slots == 4
    &&& forall |i: int| 0 <= i < 28 && i != 7 ==> (#[trigger] c[i]).kind == FACTOR_SLOTS@[i]
    &&& c[7].kind == Kind::Local(Local::Push(k))
}

proof fn pair_high(fs: Seq<Function>, bytes: Seq<u8>, k: u64, p: Plain, w: u64) -> (q: Plain)
    requires pair_code(fs, p.id, k), p.pc == 3, p.x == one(w), p.l.len() == 4,
    ensures goes(fs, bytes, p, (1 + when(w != 0, 9)) as nat, q), q == moved(p, 10, Words::Empty,
        p.l.update(0, with(p.l[0], w != 0, left(1, p.l[3].wrapping_add(k)))), 1 + when(w != 0, 17)),
{
    reveal_with_fuel(goes, 11);
    assert(p.l.update(0, p.l[0]) =~= p.l);
    moved(p, 10, Words::Empty, p.l.update(0, with(p.l[0], w != 0, left(1, p.l[3].wrapping_add(k)))),
        1 + when(w != 0, 17))
}

proof fn pair_low(fs: Seq<Function>, bytes: Seq<u8>, k: u64, p: Plain, w: u64) -> (q: Plain)
    requires pair_code(fs, p.id, k), p.pc == 18, p.x == one(w), p.l.len() == 4,
    ensures goes(fs, bytes, p, (1 + when(w != 0, 7)) as nat, q), q == moved(p, 8, Words::Empty,
        p.l.update(0, with(p.l[0], w != 0, left(1, p.l[3]))), 1 + when(w != 0, 12)),
{
    reveal_with_fuel(goes, 9);
    assert(p.l.update(0, p.l[0]) =~= p.l);
    moved(p, 8, Words::Empty, p.l.update(0, with(p.l[0], w != 0, left(1, p.l[3]))), 1 + when(w != 0, 12))
}

proof fn pair_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, k: u64, p: Plain, x: Words, sel: u64, mask: u64,
    y: u64, slot: u64)
    requires pair_code(fs, id, k), calls(fs, p, id), p.x == Words::Put(slot, Box::new(Words::Put(y,
        Box::new(Words::Put(mask, Box::new(Words::Put(sel, Box::new(x)))))))),
    ensures yields(fs, bytes, p, x, pair_value(sel, mask, y, slot, k), pair_steps(mask, y), pair_ticks(mask, y)),
{
    let l = seq![sel, mask, y, slot];
    assert(top(p.x, 4) == Some((l, x))) by {
        reveal_with_fuel(top, 5);
        assert(top(p.x, 4)->Some_0.0 =~= l);
    }
    let a = enter(fs, bytes, p, x, id, l, l);
    let b = binary_of(fs, bytes, a, 1, 2, 7);
    let c = pair_high(fs, bytes, k, b, mask & y);
    let d = missing(fs, bytes, c, 1, 2);
    let e = pair_low(fs, bytes, k, d, (mask | y) ^ y);
    let q = last(fs, bytes, e, 0);
    let n = (1 + when(mask & y != 0, 9)) as nat;
    let m = (1 + when((mask | y) ^ y != 0, 7)) as nat;
    goes_on(fs, bytes, p, 1, a, 3, b);
    goes_on(fs, bytes, p, 4, b, n, c);
    goes_on(fs, bytes, p, 4 + n, c, 5, d);
    goes_on(fs, bytes, p, 9 + n, d, m, e);
    goes_on(fs, bytes, p, 9 + n + m, e, 2, q);
    let v = pair_value(sel, mask, y, slot, k);
    assert(q == gave(p, v, x, p.paid + pair_ticks(mask, y)));
    goes_back(fs, bytes, p, x, v, pair_steps(mask, y), pair_ticks(mask, y));
}

/// The factor table keeps its two slots 8 apart.
pub(super) proof fn factor_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, sel: u64,
    mask: u64, y: u64, slot: u64)
    requires factor_code(fs, id), calls(fs, p, id), p.x == Words::Put(slot, Box::new(Words::Put(y,
        Box::new(Words::Put(mask, Box::new(Words::Put(sel, Box::new(x)))))))),
    ensures yields(fs, bytes, p, x, pair_value(sel, mask, y, slot, 8), pair_steps(mask, y), pair_ticks(mask, y)),
        pair_ticks(mask, y) <= 53, pair_steps(mask, y) <= 29,
{
    pair_call(fs, bytes, id, 8, p, x, sel, mask, y, slot);
}

/// The trial table keeps them 2 apart. Its value is trial_slots of the
/// division proof for every slot that the callers use.
pub(super) proof fn trial_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, sel: u64,
    mask: u64, y: u64, slot: u64)
    requires trial_code(fs, id), calls(fs, p, id), p.x == Words::Put(slot, Box::new(Words::Put(y,
        Box::new(Words::Put(mask, Box::new(Words::Put(sel, Box::new(x)))))))),
    ensures yields(fs, bytes, p, x, pair_value(sel, mask, y, slot, 2), pair_steps(mask, y), pair_ticks(mask, y)),
        pair_ticks(mask, y) <= 53, pair_steps(mask, y) <= 29,
        slot < 62 ==> pair_value(sel, mask, y, slot, 2) == crate::division_proof::trial_slots(sel, mask, y, slot),
{
    let c = fs[id as int].code@;
    assert forall |i: int| 0 <= i < 28 && i != 7 implies (#[trigger] c[i]).kind == FACTOR_SLOTS@[i] by {}
    pair_call(fs, bytes, id, 2, p, x, sel, mask, y, slot);
}

// 80 increments

pub(super) open spec fn rise_steps(n: u64) -> nat {
    (21 + when(n > 0, 5) + when(n > 1, 5) + when(n > 2, 5) + when(n > 3, 5)) as nat
}

/// k n lt if s m or >s end
proof fn above(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64, m: u64) -> (q: Plain)
    requires p.pc < 900, p.l.len() == 2, p.x == Words::Empty,
        at(fs, p, 0) == Kind::Local(Local::Push(k)), at(fs, p, 1) == Kind::Local(Local::Get(1)),
        at(fs, p, 2) == Kind::Op(11), at(fs, p, 3) == Kind::If((p.pc + 9) as usize),
        at(fs, p, 4) == Kind::Local(Local::Get(0)), at(fs, p, 5) == Kind::Local(Local::Push(m)),
        at(fs, p, 6) == Kind::Op(8), at(fs, p, 7) == Kind::Local(Local::Set(0)), at(fs, p, 8) == Kind::End(None),
    ensures goes(fs, bytes, p, (4 + when(p.l[1] > k, 5)) as nat, q),
        q == moved(p, 9, Words::Empty, seq![with(p.l[0], p.l[1] > k, m), p.l[1]], 7 + when(p.l[1] > k, 7)),
{
    let w = bit(k < p.l[1]);
    let a = moved(p, 3, one(w), p.l, 6);
    assert(goes(fs, bytes, p, 3, a)) by { reveal_with_fuel(goes, 4); }
    let q = mark(fs, bytes, a, 0, m, w, Words::Empty);
    goes_on(fs, bytes, p, 3, a, (1 + when(w != 0, 5)) as nat, q);
    assert(q.l =~= seq![with(p.l[0], p.l[1] > k, m), p.l[1]]);
    q
}

pub(super) proof fn rise_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, sel: u64, count: u64)
    requires increments_code(fs, id), calls(fs, p, id),
        p.x == Words::Put(count, Box::new(Words::Put(sel, Box::new(x)))),
    ensures yields(fs, bytes, p, x, increment_bits(sel, count), rise_steps(count), increment_ticks(count)),
        increment_ticks(count) <= 61, rise_steps(count) <= 41,
{
    let l = seq![sel, count];
    assert(top(p.x, 2) == Some((l, x))) by {
        reveal_with_fuel(top, 3);
        assert(top(p.x, 2)->Some_0.0 =~= l);
    }
    let a = enter(fs, bytes, p, x, id, l, l);
    let b = joined(fs, bytes, a, 0, 1);
    let c = moved(b, 1, one(count), b.l, 1);
    assert(goes(fs, bytes, b, 1, c)) by { reveal_with_fuel(goes, 2); }
    let d = mark(fs, bytes, c, 0, 4, count, Words::Empty);
    let e = above(fs, bytes, d, 1, 66);
    let f = above(fs, bytes, e, 2, 16);
    let g = above(fs, bytes, f, 3, 32);
    let q = last(fs, bytes, g, 0);
    let n1 = (1 + when(count != 0, 5)) as nat;
    let n2 = (4 + when(count > 1, 5)) as nat;
    let n3 = (4 + when(count > 2, 5)) as nat;
    let n4 = (4 + when(count > 3, 5)) as nat;
    goes_on(fs, bytes, p, 1, a, 4, b);
    goes_on(fs, bytes, p, 5, b, 1, c);
    goes_on(fs, bytes, p, 6, c, n1, d);
    goes_on(fs, bytes, p, 6 + n1, d, n2, e);
    goes_on(fs, bytes, p, 6 + n1 + n2, e, n3, f);
    goes_on(fs, bytes, p, 6 + n1 + n2 + n3, f, n4, g);
    goes_on(fs, bytes, p, 6 + n1 + n2 + n3 + n4, g, 2, q);
    let v = increment_bits(sel, count);
    assert(q == gave(p, v, x, p.paid + increment_ticks(count)));
    goes_back(fs, bytes, p, x, v, rise_steps(count), increment_ticks(count));
}

// 81 clock_ones

pub(super) open spec fn ones_hits(b: u64, kept: u64, changed: u64) -> int {
    when(kept ^ (kept & b) != 0, 1) + when(kept & b != 0, 1) + when((changed | b) ^ b != 0, 1)
}

pub(super) proof fn ones_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, sel: u64, b: u64,
    kept: u64, changed: u64)
    requires ones_code(fs, id), calls(fs, p, id), p.x == Words::Put(changed, Box::new(Words::Put(kept,
        Box::new(Words::Put(b, Box::new(Words::Put(sel, Box::new(x)))))))),
    ensures yields(fs, bytes, p, x, accum_bits(sel, b, kept, changed),
            (19 + 5 * ones_hits(b, kept, changed)) as nat, 33 + 7 * ones_hits(b, kept, changed)),
        0 <= ones_hits(b, kept, changed) <= 3,
{
    let l = seq![sel, b, kept, changed];
    assert(top(p.x, 4) == Some((l, x))) by {
        reveal_with_fuel(top, 5);
        assert(top(p.x, 4)->Some_0.0 =~= l);
    }
    let k = kept & b;
    let w = kept ^ k;
    let z = (changed | b) ^ b;
    let a = enter(fs, bytes, p, x, id, l, seq![sel, b, kept, changed, 0]);
    let c = binary_of(fs, bytes, a, 2, 1, 7);
    let d = moved(c, 1, Words::Empty, seq![sel, b, kept, changed, k], 1);
    assert(goes(fs, bytes, c, 1, d)) by {
        reveal_with_fuel(goes, 2);
        assert(c.l.update(4, k) =~= d.l);
    }
    let e = binary_of(fs, bytes, d, 2, 4, 9);
    let f = mark(fs, bytes, e, 0, 4096, w, Words::Empty);
    let g = moved(f, 1, one(k), f.l, 1);
    assert(goes(fs, bytes, f, 1, g)) by { reveal_with_fuel(goes, 2); }
    let h = mark(fs, bytes, g, 0, 32768, k, Words::Empty);
    let i = missing(fs, bytes, h, 3, 1);
    let j = mark(fs, bytes, i, 0, 8192, z, Words::Empty);
    let q = last(fs, bytes, j, 0);
    let n1 = (1 + when(w != 0, 5)) as nat;
    let n2 = (1 + when(k != 0, 5)) as nat;
    let n3 = (1 + when(z != 0, 5)) as nat;
    goes_on(fs, bytes, p, 1, a, 3, c);
    goes_on(fs, bytes, p, 4, c, 1, d);
    goes_on(fs, bytes, p, 5, d, 3, e);
    goes_on(fs, bytes, p, 8, e, n1, f);
    goes_on(fs, bytes, p, 8 + n1, f, 1, g);
    goes_on(fs, bytes, p, 9 + n1, g, n2, h);
    goes_on(fs, bytes, p, 9 + n1 + n2, h, 5, i);
    goes_on(fs, bytes, p, 14 + n1 + n2, i, n3, j);
    goes_on(fs, bytes, p, 14 + n1 + n2 + n3, j, 2, q);
    let v = accum_bits(sel, b, kept, changed);
    let t = 33 + 7 * ones_hits(b, kept, changed);
    assert(q == gave(p, v, x, p.paid + t));
    goes_back(fs, bytes, p, x, v, (19 + 5 * ones_hits(b, kept, changed)) as nat, t);
}

// 82 clock_tail

pub(super) open spec fn tail_apart(top: u64, prefix: u64) -> bool {
    top >> 63 == 0 || (prefix | (prefix >> 1)) != 9223372036854775807
}

pub(super) open spec fn tail_hits(a: u64, prefix: u64) -> int {
    when(a >> 63 == 0, 1) + when(prefix != 0 && prefix & prefix.wrapping_sub(1) != 0, 1)
        + when(prefix != 0 && prefix & prefix.wrapping_add(1) != 0, 1)
}

pub(super) open spec fn tail_steps(a: u64, top: u64, prefix: u64) -> nat {
    (40 + when(prefix != 0, 17) + 5 * tail_hits(a, prefix) + when(tail_apart(top, prefix), 5)) as nat
}

pub(super) open spec fn tail_ticks(a: u64, top: u64, prefix: u64) -> int {
    69 + when(prefix != 0, 31) + 7 * tail_hits(a, prefix) + when(tail_apart(top, prefix), 7)
}

/// The three marks of a nonzero prefix, PC 14 to 43.
proof fn tail_middle_goes(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain, sel: u64, a: u64, h: u64, f: u64)
    -> (r: (nat, Plain))
    requires tail_shape(fs, p.id, neg), p.pc == 14, p.x == Words::Empty, p.l == seq![sel, a, h, f],
    ensures goes(fs, bytes, p, r.0, r.1), r.0 == 2 + when(f != 0, 17)
            + 5 * (when(f != 0 && f & f.wrapping_sub(1) != 0, 1) + when(f != 0 && f & f.wrapping_add(1) != 0, 1)),
        r.1 == moved(p, 29, Words::Empty, seq![tail_middle(sel, f), a, h, f], 2 + when(f != 0, 31)
            + 7 * (when(f != 0 && f & f.wrapping_sub(1) != 0, 1) + when(f != 0 && f & f.wrapping_add(1) != 0, 1))),
{
    let e = Words::Empty;
    let c = moved(p, if f != 0 { 2 } else { 29 }, e, p.l, 2);
    assert(goes(fs, bytes, p, 2, c)) by { reveal_with_fuel(goes, 3); }
    if f == 0 { return (2, c); }
    let d = joined(fs, bytes, c, 0, 16640);
    let u = f & f.wrapping_sub(1);
    let w = f & f.wrapping_add(1);
    let i = moved(d, 5, one(u), d.l, 11);
    let i2 = beside(fs, bytes, d, 3, 1);
    let j = mark(fs, bytes, i, 0, 4096, u, e);
    let k = moved(j, 5, one(w), j.l, 11);
    let k2 = beside(fs, bytes, j, 3, 0);
    let m = mark(fs, bytes, k, 0, 8192, w, e);
    let q = moved(m, 1, e, m.l, 0);
    let q2 = close(fs, bytes, m);
    let n1 = (1 + when(u != 0, 5)) as nat;
    let n2 = (1 + when(w != 0, 5)) as nat;
    goes_on(fs, bytes, p, 2, c, 4, d);
    goes_on(fs, bytes, p, 6, d, 5, i);
    goes_on(fs, bytes, p, 11, i, n1, j);
    goes_on(fs, bytes, p, 11 + n1, j, 5, k);
    goes_on(fs, bytes, p, 16 + n1, k, n2, m);
    goes_on(fs, bytes, p, 16 + n1 + n2, m, 1, q);
    assert(q.l =~= seq![tail_middle(sel, f), a, h, f]);
    (17 + n1 + n2, q)
}

/// The mark for slot 001, PC 43 to 62.
proof fn tail_end_goes(fs: Seq<Function>, bytes: Seq<u8>, neg: usize, p: Plain, sel: u64, a: u64, h: u64, f: u64)
    -> (q: Plain)
    requires tail_shape(fs, p.id, neg), p.pc == 43, p.x == Words::Empty, p.l == seq![sel, a, h, f],
        0 <= p.depth, p.depth + p.id < 128,
    ensures goes(fs, bytes, p, (22 + when(tail_apart(h, f), 5)) as nat, q),
        q == moved(p, 19, Words::Empty, seq![with(sel, tail_apart(h, f), 512), a, h, f],
            41 + when(tail_apart(h, f), 7)),
{
    let e = Words::Empty;
    let c = binary_by(fs, bytes, p, 2, 63, 6);
    neg_goes(fs, bytes, neg, c, e, h >> 63);
    let y = h >> 63 == 0;
    let d = gave(c, bit(y), e, c.paid + 7);
    let z = (f | (f >> 1)) == 9223372036854775807;
    let i = moved(d, 7, Words::Put(bit(z), Box::new(d.x)), d.l, 16);
    let i2 = halves(fs, bytes, d, 3, 9223372036854775807);
    neg_goes(fs, bytes, neg, i, d.x, bit(z));
    let j = gave(i, bit(!z), d.x, i.paid + 7);
    let w = bit(y || !z);
    let k = moved(j, 1, one(w), j.l, 4);
    both_bits(y, !z);
    let k2 = combine(fs, bytes, j, 8, bit(y), bit(!z), e);
    let q = mark(fs, bytes, k, 0, 512, w, e);
    goes_on(fs, bytes, p, 3, c, 5, d);
    goes_on(fs, bytes, p, 8, d, 7, i);
    goes_on(fs, bytes, p, 15, i, 5, j);
    goes_on(fs, bytes, p, 20, j, 1, k);
    goes_on(fs, bytes, p, 21, k, (1 + when(w != 0, 5)) as nat, q);
    assert(q.l =~= seq![with(sel, tail_apart(h, f), 512), a, h, f]);
    q
}

pub(super) proof fn tail_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, neg: usize, p: Plain, x: Words, sel: u64,
    a: u64, h: u64, prefix: u64)
    requires tail_shape(fs, id, neg), calls(fs, p, id), p.x == Words::Put(prefix, Box::new(Words::Put(h,
        Box::new(Words::Put(a, Box::new(Words::Put(sel, Box::new(x)))))))),
    ensures yields(fs, bytes, p, x, tail_word(sel, a, h, prefix), tail_steps(a, h, prefix), tail_ticks(a, h, prefix)),
        0 < tail_ticks(a, h, prefix) <= 128, tail_steps(a, h, prefix) <= 77,
{
    let e = Words::Empty;
    let l = seq![sel, a, h, prefix];
    assert(top(p.x, 4) == Some((l, x))) by {
        reveal_with_fuel(top, 5);
        assert(top(p.x, 4)->Some_0.0 =~= l);
    }
    let b = enter(fs, bytes, p, x, id, l, l);
    let c = joined(fs, bytes, b, 0, 1024);
    let d = binary_by(fs, bytes, c, 1, 63, 6);
    neg_goes(fs, bytes, neg, d, e, a >> 63);
    let w = bit(a >> 63 == 0);
    let f = gave(d, w, e, d.paid + 7);
    let g = mark(fs, bytes, f, 0, 2048, w, e);
    let s = tail_first(sel, a);
    assert(g.l =~= seq![s, a, h, prefix]);
    let (n, i) = tail_middle_goes(fs, bytes, neg, g, s, a, h, prefix);
    let t = tail_middle(s, prefix);
    let j = tail_end_goes(fs, bytes, neg, i, t, a, h, prefix);
    let q = last(fs, bytes, j, 0);
    let n1 = (1 + when(w != 0, 5)) as nat;
    let n2 = (22 + when(tail_apart(h, prefix), 5)) as nat;
    goes_on(fs, bytes, p, 1, b, 4, c);
    goes_on(fs, bytes, p, 5, c, 3, d);
    goes_on(fs, bytes, p, 8, d, 5, f);
    goes_on(fs, bytes, p, 13, f, n1, g);
    goes_on(fs, bytes, p, 13 + n1, g, n, i);
    goes_on(fs, bytes, p, 13 + n1 + n, i, n2, j);
    goes_on(fs, bytes, p, 13 + n1 + n + n2, j, 2, q);
    let v = tail_word(sel, a, h, prefix);
    assert(q == gave(p, v, x, p.paid + tail_ticks(a, h, prefix)));
    goes_back(fs, bytes, p, x, v, tail_steps(a, h, prefix), tail_ticks(a, h, prefix));
}

// 72 div_used

/// Both digits of one class of columns: PC 36, 60 and 84.
spec fn class_code(fs: Seq<Function>, p: Plain, i: usize, hi: u64, lo: u64) -> bool {
    &&& at(fs, p, 0) == Kind::Local(Local::Get(i)) && at(fs, p, 1) == Kind::Local(Local::Get(8))
    &&& at(fs, p, 2) == Kind::Op(7) && at(fs, p, 3) == Kind::If((p.pc + 9) as usize)
    &&& at(fs, p, 4) == Kind::Local(Local::Get(9)) && at(fs, p, 5) == Kind::Local(Local::Push(hi))
    &&& at(fs, p, 6) == Kind::Op(8) && at(fs, p, 7) == Kind::Local(Local::Set(9)) && at(fs, p, 8) == Kind::End(None)
    &&& at(fs, p, 9) == Kind::Local(Local::Get(i)) && at(fs, p, 10) == Kind::Local(Local::Get(8))
    &&& at(fs, p, 11) == Kind::Op(8) && at(fs, p, 12) == Kind::Local(Local::Get(8)) && at(fs, p, 13) == Kind::Op(9)
    &&& at(fs, p, 14) == Kind::If((p.pc + 20) as usize)
    &&& at(fs, p, 15) == Kind::Local(Local::Get(9)) && at(fs, p, 16) == Kind::Local(Local::Push(lo))
    &&& at(fs, p, 17) == Kind::Op(8) && at(fs, p, 18) == Kind::Local(Local::Set(9))
    &&& at(fs, p, 19) == Kind::End(None)
}

pub(super) open spec fn met(v: u64, c: u64) -> bool { v & c != 0 }
pub(super) open spec fn unmet(v: u64, c: u64) -> bool { (v | c) ^ c != 0 }
pub(super) open spec fn found(v: u64, c: u64) -> int { when(met(v, c), 1) + when(unmet(v, c), 1) }

proof fn class_goes(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, hi: u64, lo: u64) -> (q: Plain)
    requires class_code(fs, p, i, hi, lo), p.pc < 900, p.x == Words::Empty, p.l.len() == 10, i < 8,
    ensures ({
            let (v, c) = (p.l[i as int], p.l[8]);
            &&& goes(fs, bytes, p, (10 + 5 * found(v, c)) as nat, q)
            &&& q == moved(p, 20, Words::Empty, p.l.update(9, with(with(p.l[9], met(v, c), hi), unmet(v, c), lo)),
                19 + 7 * found(v, c))
        }),
{
    let (v, c) = (p.l[i as int], p.l[8]);
    let a = binary_of(fs, bytes, p, i, 8, 7);
    let b = mark(fs, bytes, a, 9, hi, v & c, Words::Empty);
    let d = missing(fs, bytes, b, i, 8);
    let q = mark(fs, bytes, d, 9, lo, (v | c) ^ c, Words::Empty);
    let n = (1 + when(met(v, c), 5)) as nat;
    goes_on(fs, bytes, p, 3, a, n, b);
    goes_on(fs, bytes, p, 3 + n, b, 5, d);
    goes_on(fs, bytes, p, 8 + n, d, (1 + when(unmet(v, c), 5)) as nat, q);
    assert(q.l =~= p.l.update(9, with(with(p.l[9], met(v, c), hi), unmet(v, c), lo)));
    q
}

/// a b op >s
proof fn stored(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, i: usize, j: usize, k: usize, s: usize) -> (q: Plain)
    requires p.pc < 1000, i < p.l.len(), j < p.l.len(), s < p.l.len(), k == 7 || k == 9,
        at(fs, p, 0) == Kind::Local(Local::Get(i)), at(fs, p, 1) == Kind::Local(Local::Get(j)),
        at(fs, p, 2) == Kind::Op(k), at(fs, p, 3) == Kind::Local(Local::Set(s)),
    ensures goes(fs, bytes, p, 4, q), q == moved(p, 4, p.x,
        p.l.update(s as int, if k == 7 { p.l[i as int] & p.l[j as int] } else { p.l[i as int] ^ p.l[j as int] }), 7),
{
    reveal_with_fuel(goes, 5);
    moved(p, 4, p.x,
        p.l.update(s as int, if k == 7 { p.l[i as int] & p.l[j as int] } else { p.l[i as int] ^ p.l[j as int] }), 7)
}

/// The words of the four classes and the borrow or carry word, PC 0 to 18.
proof fn used_words(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, sel: u64, a: u64, b: u64, r: u64, o: u64)
    -> (q: Plain)
    requires used_code(fs, p.id), p.pc == 0, p.x == Words::Empty, p.l == seq![sel, a, b, r, o, 0, 0, 0, 0, 0],
    ensures goes(fs, bytes, p, 18, q), q == moved(p, 18, Words::Empty,
        seq![sel, a, b, r, o, a & b, (a | b) ^ u64::MAX, a ^ b, (a ^ b) ^ r, 0], 33),
{
    let c = stored(fs, bytes, p, 1, 2, 9, 7);
    let d = stored(fs, bytes, c, 7, 3, 9, 8);
    let e = stored(fs, bytes, d, 1, 2, 7, 5);
    let q = outside(fs, bytes, e, 1, 2, u64::MAX, 6);
    goes_on(fs, bytes, p, 4, c, 4, d);
    goes_on(fs, bytes, p, 8, d, 4, e);
    goes_on(fs, bytes, p, 12, e, 6, q);
    assert(q.l =~= seq![sel, a, b, r, o, a & b, (a | b) ^ u64::MAX, a ^ b, (a ^ b) ^ r, 0]);
    q
}

/// The first class sets the mask instead of extending it, PC 18 to 36.
proof fn used_first(fs: Seq<Function>, bytes: Seq<u8>, p: Plain) -> (r: (nat, Plain))
    requires used_code(fs, p.id), p.pc == 18, p.x == Words::Empty, p.l.len() == 10, p.l[9] == 0,
    ensures ({
            let (v, c) = (p.l[6], p.l[8]);
            &&& goes(fs, bytes, p, r.0, r.1)
            &&& r.0 == 10 + when(met(v, c), 3) + when(unmet(v, c), 5)
            &&& r.1 == moved(p, 18, Words::Empty,
                p.l.update(9, with(if met(v, c) { 2 } else { 0 }, unmet(v, c), 1)),
                19 + when(met(v, c), 2) + when(unmet(v, c), 7))
        }),
{
    let (v, c) = (p.l[6], p.l[8]);
    let a = binary_of(fs, bytes, p, 6, 8, 7);
    let b = moved(a, 4, Words::Empty, p.l.update(9, if met(v, c) { 2 } else { 0 }), 1 + when(met(v, c), 2));
    let n = (1 + when(met(v, c), 3)) as nat;
    assert(goes(fs, bytes, a, n, b)) by {
        reveal_with_fuel(goes, 5);
        assert(p.l.update(9, 0) =~= p.l);
    }
    let d = missing(fs, bytes, b, 6, 8);
    let q = mark(fs, bytes, d, 9, 1, (v | c) ^ c, Words::Empty);
    let m = (1 + when(unmet(v, c), 5)) as nat;
    goes_on(fs, bytes, p, 3, a, n, b);
    goes_on(fs, bytes, p, 3 + n, b, 5, d);
    goes_on(fs, bytes, p, 8 + n, d, m, q);
    assert(q.l =~= p.l.update(9, with(if met(v, c) { 2 } else { 0 }, unmet(v, c), 1)));
    (8 + n + m, q)
}

pub(super) open spec fn used_found(a: u64, b: u64, r: u64) -> int {
    let c = (a ^ b) ^ r;
    when(unmet((a | b) ^ u64::MAX, c), 1) + found(a & b, c) + found((a ^ b) & a, c) + found((a ^ b) & b, c)
}

pub(super) open spec fn used_steps(a: u64, b: u64, r: u64) -> nat {
    (73 + when(met((a | b) ^ u64::MAX, (a ^ b) ^ r), 3) + 5 * used_found(a, b, r)) as nat
}

pub(super) open spec fn used_ticks(a: u64, b: u64, r: u64) -> int {
    139 + when(met((a | b) ^ u64::MAX, (a ^ b) ^ r), 2) + 7 * used_found(a, b, r)
}

/// Setting a bit under a condition is the same as adding a conditional mask.
proof fn with_mask(s: u64, c: bool, m: u64)
    ensures with(s, c, m) == s | (if c { m } else { 0 }),
{
    assert(s | 0u64 == s) by (bit_vector);
}

/// The mask after the first k marks, in the order of the instructions.
spec fn used_mask(a: u64, b: u64, r: u64, k: int) -> u64 {
    let one = a ^ b;
    let c = one ^ r;
    let neither = (a | b) ^ u64::MAX;
    let m2 = with(if met(neither, c) { 2 } else { 0 }, unmet(neither, c), 1);
    let m4 = with(with(m2, met(a & b, c), 128), unmet(a & b, c), 64);
    let m6 = with(with(m4, met(one & a, c), 32), unmet(one & a, c), 16);
    if k == 2 { m2 } else if k == 4 { m4 } else if k == 6 { m6 }
    else { with(with(m6, met(one & b, c), 8), unmet(one & b, c), 4) }
}

proof fn used_value(sel: u64, a: u64, b: u64, r: u64, o: u64)
    ensures sel | left(used_mask(a, b, r, 8), o) == used_bits(sel, a, b, r, o),
{
    let one = a ^ b;
    let c = one ^ r;
    let neither = (a | b) ^ u64::MAX;
    let (m2, m4, m6) = (used_mask(a, b, r, 2), used_mask(a, b, r, 4), used_mask(a, b, r, 6));
    with_mask(if met(neither, c) { 2 } else { 0 }, unmet(neither, c), 1);
    with_mask(m2, met(a & b, c), 128);
    with_mask(with(m2, met(a & b, c), 128), unmet(a & b, c), 64);
    with_mask(m4, met(one & a, c), 32);
    with_mask(with(m4, met(one & a, c), 32), unmet(one & a, c), 16);
    with_mask(m6, met(one & b, c), 8);
    with_mask(with(m6, met(one & b, c), 8), unmet(one & b, c), 4);
}

pub(super) proof fn used_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words, sel: u64, a: u64,
    b: u64, r: u64, o: u64)
    requires used_code(fs, id), calls(fs, p, id), p.x == Words::Put(o, Box::new(Words::Put(r,
        Box::new(Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(sel, Box::new(x)))))))))),
    ensures yields(fs, bytes, p, x, used_bits(sel, a, b, r, o), used_steps(a, b, r), used_ticks(a, b, r)),
        0 < used_ticks(a, b, r) <= 190, used_steps(a, b, r) <= 111,
{
    let l = seq![sel, a, b, r, o];
    assert(top(p.x, 5) == Some((l, x))) by {
        reveal_with_fuel(top, 6);
        assert(top(p.x, 5)->Some_0.0 =~= l);
    }
    let one = a ^ b;
    let c = one ^ r;
    let neither = (a | b) ^ u64::MAX;
    let both = a & b;
    let s0 = enter(fs, bytes, p, x, id, l, seq![sel, a, b, r, o, 0, 0, 0, 0, 0]);
    let s1 = used_words(fs, bytes, s0, sel, a, b, r, o);
    let (n1, s2) = used_first(fs, bytes, s1);
    let s3 = class_goes(fs, bytes, s2, 5, 128, 64);
    let s4 = stored(fs, bytes, s3, 7, 1, 7, 5);
    let s5 = class_goes(fs, bytes, s4, 5, 32, 16);
    let s6 = stored(fs, bytes, s5, 7, 2, 7, 5);
    let s7 = class_goes(fs, bytes, s6, 5, 8, 4);
    let n2 = (10 + 5 * found(both, c)) as nat;
    let n3 = (10 + 5 * found(one & a, c)) as nat;
    let n4 = (10 + 5 * found(one & b, c)) as nat;
    let v = used_bits(sel, a, b, r, o);
    let q = gave(p, v, x, p.paid + used_ticks(a, b, r));
    assert(s2.l =~= seq![sel, a, b, r, o, both, neither, one, c, used_mask(a, b, r, 2)]);
    assert(s3.l =~= seq![sel, a, b, r, o, both, neither, one, c, used_mask(a, b, r, 4)]);
    assert(s5.l =~= seq![sel, a, b, r, o, one & a, neither, one, c, used_mask(a, b, r, 6)]);
    assert(s7.l =~= seq![sel, a, b, r, o, one & b, neither, one, c, used_mask(a, b, r, 8)]);
    used_value(sel, a, b, r, o);
    let q2 = placed(fs, bytes, s7, 0, 9, 4);
    assert(q2 == q);
    goes_on(fs, bytes, p, 1, s0, 18, s1);
    goes_on(fs, bytes, p, 19, s1, n1, s2);
    goes_on(fs, bytes, p, 19 + n1, s2, n2, s3);
    goes_on(fs, bytes, p, 19 + n1 + n2, s3, 4, s4);
    goes_on(fs, bytes, p, 23 + n1 + n2, s4, n3, s5);
    goes_on(fs, bytes, p, 23 + n1 + n2 + n3, s5, 4, s6);
    goes_on(fs, bytes, p, 27 + n1 + n2 + n3, s6, n4, s7);
    goes_on(fs, bytes, p, 27 + n1 + n2 + n3 + n4, s7, 6, q);
    goes_back(fs, bytes, p, x, v, used_steps(a, b, r), used_ticks(a, b, r));
}

// 63 sel_column_kind

pub(super) open spec fn kind_value(op: u64) -> u64 {
    if op == 7 || op == 9 || op == 10 || op == 33 { 0 }
    else if op == 4 || op == 11 || op == 14 || op == 17 || op == 22 || op == 23 || op == 30 { 0 }
    else if op == 6 || op == 12 || op == 13 || op == 24 || op == 31 || op == 32 { 8 }
    else if op == 26 { 24 }
    else if op == 5 || op == 16 || op == 18 || op == 27 { 32 }
    else { 16 }
}

/// Steps and ticks by the test that decides.
pub(super) open spec fn kind_price(op: u64) -> (nat, int) {
    if op == 7 { (7, 9) }
    else if op == 9 || op == 10 || op == 33 { (34, 56) }
    else if op == 4 || op == 11 || op == 14 || op == 17 || op == 22 || op == 23 || op == 30 { (77, 143) }
    else if kind_value(op) == 8 { (116, 220) }
    else if op == 26 { (120, 227) }
    else { (136, 264) }
}

/// op c eq or
proof fn or_equal(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, c: u64, b: bool) -> (q: Plain)
    requires p.pc < 1000, p.l.len() == 1, p.x == one(bit(b)),
        at(fs, p, 0) == Kind::Local(Local::Get(0)), at(fs, p, 1) == Kind::Local(Local::Push(c)),
        at(fs, p, 2) == Kind::Op(10), at(fs, p, 3) == Kind::Op(8),
    ensures goes(fs, bytes, p, 4, q), q == moved(p, 4, one(bit(b || p.l[0] == c)), p.l, 10),
{
    both_bits(b, p.l[0] == c);
    reveal_with_fuel(goes, 5);
    moved(p, 4, one(bit(b || p.l[0] == c)), p.l, 10)
}

/// op a z between or
proof fn or_between(fs: Seq<Function>, bytes: Seq<u8>, between: usize, neg: usize, p: Plain, a: u64, z: u64, b: bool)
    -> (q: Plain)
    requires p.pc < 1000, p.l.len() == 1, p.x == one(bit(b)), super::between_code(fs, between, neg),
        between < p.id, 0 <= p.depth, p.depth + p.id < 128,
        at(fs, p, 0) == Kind::Local(Local::Get(0)), at(fs, p, 1) == Kind::Local(Local::Push(a)),
        at(fs, p, 2) == Kind::Local(Local::Push(z)), at(fs, p, 3) == Kind::Call(between), at(fs, p, 4) == Kind::Op(8),
    ensures goes(fs, bytes, p, 23, q), q == moved(p, 5, one(bit(b || a <= p.l[0] <= z)), p.l, 40),
{
    let v = p.l[0];
    let c = moved(p, 3, Words::Put(z, Box::new(Words::Put(a, Box::new(Words::Put(v, Box::new(p.x)))))), p.l, 3);
    assert(goes(fs, bytes, p, 3, c)) by { reveal_with_fuel(goes, 4); }
    between_goes(fs, bytes, between, neg, c, p.x, v, a, z);
    let d = gave(c, bit(a <= v <= z), p.x, c.paid + 33);
    let q = moved(p, 5, one(bit(b || a <= v <= z)), p.l, 40);
    both_bits(b, a <= v <= z);
    assert(goes(fs, bytes, d, 1, q)) by { reveal_with_fuel(goes, 2); }
    goes_on(fs, bytes, p, 3, c, 19, d);
    goes_on(fs, bytes, p, 22, d, 1, q);
    q
}

/// if v return end
proof fn or_leave(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64, b: bool) -> (q: Plain)
    requires p.pc < 1000, p.x == one(bit(b)), p.rest is Above,
        at(fs, p, 0) == Kind::If((p.pc + 4) as usize), at(fs, p, 1) == Kind::Local(Local::Push(v)),
        at(fs, p, 2) == Kind::Return,
    ensures b ==> goes(fs, bytes, p, 3, q) && q == leaves(p, v, p.paid + 2),
        !b ==> goes(fs, bytes, p, 1, q) && q == moved(p, 4, Words::Empty, p.l, 1),
{
    reveal_with_fuel(goes, 4);
    if b { leaves(p, v, p.paid + 2) } else { moved(p, 4, Words::Empty, p.l, 1) }
}

spec fn kind_stop(op: u64) -> bool {
    op == 4 || op == 11 || op == 14 || op == 17 || op == 22 || op == 23 || op == 30
}

spec fn kind_eight(op: u64) -> bool {
    op == 6 || op == 12 || op == 13 || op == 24 || op == 31 || op == 32
}

/// Operations with fixed kind zero, PC 19 to 43.
proof fn kind_zero(fs: Seq<Function>, bytes: Seq<u8>, between: usize, neg: usize, p: Plain, op: u64) -> (q: Plain)
    requires kind_code(fs, p.id, between, neg), p.pc == 19, p.x == Words::Empty, p.l == seq![op],
        0 <= p.depth, p.depth + p.id < 128,
    ensures goes(fs, bytes, p, 42, q), q == moved(p, 24, one(bit(kind_stop(op))), p.l, 86),
{
    let a = binary_by(fs, bytes, p, 0, 4, 10);
    let b = or_equal(fs, bytes, a, 11, op == 4);
    let c = or_equal(fs, bytes, b, 14, op == 4 || op == 11);
    let d = or_equal(fs, bytes, c, 17, op == 4 || op == 11 || op == 14);
    let e = or_between(fs, bytes, between, neg, d, 22, 23, op == 4 || op == 11 || op == 14 || op == 17);
    let q = or_equal(fs, bytes, e, 30, op == 4 || op == 11 || op == 14 || op == 17 || 22 <= op <= 23);
    goes_on(fs, bytes, p, 3, a, 4, b);
    goes_on(fs, bytes, p, 7, b, 4, c);
    goes_on(fs, bytes, p, 11, c, 4, d);
    goes_on(fs, bytes, p, 15, d, 23, e);
    goes_on(fs, bytes, p, 38, e, 4, q);
    q
}

/// PC 47 to 67.
proof fn kind_shift(fs: Seq<Function>, bytes: Seq<u8>, between: usize, neg: usize, p: Plain, op: u64) -> (q: Plain)
    requires kind_code(fs, p.id, between, neg), p.pc == 47, p.x == Words::Empty, p.l == seq![op],
        0 <= p.depth, p.depth + p.id < 128,
    ensures goes(fs, bytes, p, 38, q), q == moved(p, 20, one(bit(kind_eight(op))), p.l, 76),
{
    let a = binary_by(fs, bytes, p, 0, 6, 10);
    let b = or_between(fs, bytes, between, neg, a, 12, 13, op == 6);
    let c = or_equal(fs, bytes, b, 24, op == 6 || 12 <= op <= 13);
    let d = or_equal(fs, bytes, c, 31, op == 6 || 12 <= op <= 13 || op == 24);
    let q = or_equal(fs, bytes, d, 32, op == 6 || 12 <= op <= 13 || op == 24 || op == 31);
    goes_on(fs, bytes, p, 3, a, 23, b);
    goes_on(fs, bytes, p, 26, b, 4, c);
    goes_on(fs, bytes, p, 30, c, 4, d);
    goes_on(fs, bytes, p, 34, d, 4, q);
    q
}

/// PC 71 to the end.
proof fn kind_rest(fs: Seq<Function>, bytes: Seq<u8>, between: usize, neg: usize, p: Plain, op: u64) -> (q: Plain)
    requires kind_code(fs, p.id, between, neg), p.pc == 71, p.x == Words::Empty, p.l == seq![op], p.rest is Above,
        kind_value(op) == 24 || kind_value(op) == 32 || kind_value(op) == 16,
    ensures goes(fs, bytes, p, if op == 26 { 6 } else { 22 }, q),
        q == leaves(p, kind_value(op), p.paid + (if op == 26 { 8int } else { 45 })),
{
    let a = binary_by(fs, bytes, p, 0, 26, 10);
    let b = or_leave(fs, bytes, a, 24, op == 26);
    if op == 26 { goes_on(fs, bytes, p, 3, a, 3, b); return b; }
    goes_on(fs, bytes, p, 3, a, 1, b);
    let c = binary_by(fs, bytes, b, 0, 5, 10);
    let d = or_equal(fs, bytes, c, 16, op == 5);
    let e = or_equal(fs, bytes, d, 18, op == 5 || op == 16);
    let f = or_equal(fs, bytes, e, 27, op == 5 || op == 16 || op == 18);
    let wide = op == 5 || op == 16 || op == 18 || op == 27;
    let g = or_leave(fs, bytes, f, 32, wide);
    goes_on(fs, bytes, p, 4, b, 3, c);
    goes_on(fs, bytes, p, 7, c, 4, d);
    goes_on(fs, bytes, p, 11, d, 4, e);
    goes_on(fs, bytes, p, 15, e, 4, f);
    if wide { goes_on(fs, bytes, p, 19, f, 3, g); return g; }
    goes_on(fs, bytes, p, 19, f, 1, g);
    let q = leaves(g, 16, g.paid + 1);
    assert(goes(fs, bytes, g, 2, q)) by { reveal_with_fuel(goes, 3); }
    goes_on(fs, bytes, p, 20, g, 2, q);
    q
}

pub(super) proof fn kind_call(fs: Seq<Function>, bytes: Seq<u8>, id: usize, between: usize, neg: usize, p: Plain,
    x: Words, op: u64)
    requires kind_code(fs, id, between, neg), calls(fs, p, id), p.x == Words::Put(op, Box::new(x)),
    ensures yields(fs, bytes, p, x, kind_value(op), kind_price(op).0, kind_price(op).1),
        0 < kind_price(op).1 <= 264, kind_price(op).0 <= 136,
{
    let l = seq![op];
    let v = kind_value(op);
    let (n, t) = kind_price(op);
    assert(top(p.x, 1) == Some((l, x))) by {
        reveal_with_fuel(top, 2);
        assert(top(p.x, 1)->Some_0.0 =~= l);
    }
    let a = enter(fs, bytes, p, x, id, l, l);
    let b = binary_by(fs, bytes, a, 0, 7, 10);
    let c = or_leave(fs, bytes, b, 0, op == 7);
    goes_on(fs, bytes, p, 1, a, 3, b);
    if op == 7 {
        goes_on(fs, bytes, p, 4, b, 3, c);
    } else {
        goes_on(fs, bytes, p, 4, b, 1, c);
        let d = moved(c, 3, Words::Put(10, Box::new(Words::Put(9, Box::new(one(op))))), l, 3);
        assert(goes(fs, bytes, c, 3, d)) by { reveal_with_fuel(goes, 4); }
        between_goes(fs, bytes, between, neg, d, Words::Empty, op, 9, 10);
        let e = gave(d, bit(9 <= op <= 10), Words::Empty, d.paid + 33);
        let f = or_equal(fs, bytes, e, 33, 9 <= op <= 10);
        let raw = 9 <= op <= 10 || op == 33;
        let g = or_leave(fs, bytes, f, 0, raw);
        goes_on(fs, bytes, p, 5, c, 3, d);
        goes_on(fs, bytes, p, 8, d, 19, e);
        goes_on(fs, bytes, p, 27, e, 4, f);
        if raw {
            goes_on(fs, bytes, p, 31, f, 3, g);
        } else {
            goes_on(fs, bytes, p, 31, f, 1, g);
            let h = kind_zero(fs, bytes, between, neg, g, op);
            let i = or_leave(fs, bytes, h, 0, kind_stop(op));
            goes_on(fs, bytes, p, 32, g, 42, h);
            if kind_stop(op) {
                goes_on(fs, bytes, p, 74, h, 3, i);
            } else {
                goes_on(fs, bytes, p, 74, h, 1, i);
                let j = kind_shift(fs, bytes, between, neg, i, op);
                let k = or_leave(fs, bytes, j, 8, kind_eight(op));
                goes_on(fs, bytes, p, 75, i, 38, j);
                if kind_eight(op) {
                    goes_on(fs, bytes, p, 113, j, 3, k);
                } else {
                    goes_on(fs, bytes, p, 113, j, 1, k);
                    let q = kind_rest(fs, bytes, between, neg, k, op);
                    goes_on(fs, bytes, p, 114, k, if op == 26 { 6 } else { 22 }, q);
                }
            }
        }
    }
    assert(goes(fs, bytes, p, n, gave(p, v, x, p.paid + t)));
    goes_back(fs, bytes, p, x, v, n, t);
}
}
