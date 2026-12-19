//! Check the decoded width and accepts procedures before trusting their
//! finite test vectors. Only the read-only, forward scalar fragment is needed.
use crate::audit_rules::word_binary;
use crate::control::Local;
use crate::procedure::{Function, Kind, VALUE_LIMIT};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use crate::business_graph::{accepts_slot, machine_arity};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A symbolic word denotes x | bits for every x >= 64. This includes
// the padding test (x | edge) == 0. Unknown comparisons fail closed.
#[derive(Clone, Copy)]
struct Word {
    bits: u64,
    symbolic: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
impl Word {
    spec fn at(self, x: u64) -> u64 {
        if self.symbolic { x | self.bits } else { self.bits }
    }
}

spec fn values(s: Seq<Word>, x: u64) -> Seq<u64> {
    Seq::new(s.len(), |i: int| s[i].at(x))
}

proof fn large(x: u64, bits: u64)
    requires x >= 64,
    ensures x | bits >= 64,
{
    assert(x | bits >= 64u64) by(bit_vector) requires x >= 64u64;
}

proof fn combine(a: Word, b: Word, x: u64)
    ensures (Word { bits: a.bits | b.bits, symbolic: a.symbolic || b.symbolic }).at(x)
        == a.at(x) | b.at(x),
{
    let u = a.bits;
    let v = b.bits;
    assert(x | (u | v) == (x | u) | v && x | (u | v) == u | (x | v)
        && x | (u | v) == (x | u) | (x | v)) by(bit_vector);
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (Word { bits, symbolic: false }),
))]
fn known(bits: u64) -> Word {
    Word { bits, symbolic: false }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> forall |x: u64| x >= 64 ==>
        #[trigger] crate::audit_rules::word_result(op, a.at(x), b.at(x), r.unwrap().at(x)),
))]
fn binary(op: usize, a: Word, b: Word) -> Option<Word> {
    if !a.symbolic && !b.symbolic {
        return Some(known(word_binary(op, a.bits, b.bits)?));
    }
    if op == 8 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |x: u64| #![auto] (Word { bits: a.bits | b.bits,
                symbolic: a.symbolic || b.symbolic }).at(x) == a.at(x) | b.at(x)
                by { combine(a, b, x); }
        }
        return Some(Word { bits: a.bits | b.bits, symbolic: true });
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |x: u64| x >= 64 implies
            (a.symbolic ==> a.at(x) >= 64) && (b.symbolic ==> b.at(x) >= 64)
            by { large(x, a.bits); large(x, b.bits); }
    }
    if !b.symbolic && (b.bits < 64 || (b.bits == 64 && op == 11)) && (op == 10 || op == 11) {
        return Some(known(0));
    }
    if !a.symbolic && a.bits < 64 && (op == 10 || op == 11) {
        return Some(known((op == 11) as u64));
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {
/// Successful scalar execution of a decoded read-only frame. The bound
/// limits proof search along either recursive path, not the VM tick cost.
pub open spec fn frame_result(
    fs: Seq<Function>, id: usize, pc: usize, args: Seq<u64>, stack: Seq<u64>,
    out: u64, steps: nat,
) -> bool
    decreases steps,
{
    let f = fs[id as int];
    let ins = f.code@[pc as int];
    let n = stack.len();
    let next = (pc + 1) as usize;
    let rest = (steps - 1) as nat;
    &&& steps > 0 && id < fs.len()
    &&& f.args == args.len() && f.slots == args.len() && args.len() <= 64
    &&& pc < f.code@.len() && pc < usize::MAX
    &&& ins.depth == n && n <= VALUE_LIMIT
    &&& match ins.kind {
        Kind::Return | Kind::Finish => n == 1 && stack[0] == out,
        Kind::If(dst) => {
            let edge = crate::procedure::chosen(ins.kind, stack[0] != 0);
            n == 1 && pc < dst < f.code@.len() && frame_result(fs, id,
                crate::control::selected_pc(pc, edge) as usize, args, seq![], out, rest)
        },
        Kind::Local(Local::Push(v)) =>
            frame_result(fs, id, next, args, stack.push(v), out, rest),
        Kind::Local(Local::Get(i)) => i < args.len()
            && frame_result(fs, id, next, args, stack.push(args[i as int]), out, rest),
        Kind::Op(op) => n >= 2 && exists |v: u64|
            #[trigger] crate::audit_rules::word_result(op, stack[n-2], stack[n-1], v)
            && frame_result(fs, id, next, args, stack.take(n-2).push(v), out, rest),
        Kind::Call(child) => child < id && fs[child as int].args <= n && {
            let keep = n - fs[child as int].args;
            exists |v: u64|
                frame_result(fs, child, 0, stack.skip(keep), seq![], v, rest)
                && frame_result(fs, id, next, args, #[trigger] stack.take(keep).push(v), out, rest)
        },
        _ => false,
    }
}
}

// Only calls to earlier procedures and forward branches are admitted.
// Success has a concrete execution for every value of the symbolic argument.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> forall |x: u64| x >= 64 ==> #[trigger] frame_result(
        fs@, id, pc, values(args@, x), values(stack@, x), r.unwrap().at(x), steps as nat),
    decreases steps,
))]
fn run(fs: &[Function], id: usize, pc: usize, args: &[Word], stack: Vec<Word>, steps: usize)
    -> Option<Word>
{
    if steps == 0 || id >= fs.len() { return None; }
    let f = &fs[id];
    if f.args != args.len() || f.slots != args.len() || args.len() > 64 || pc >= f.code.len() {
        return None;
    }
    let ins = f.code[pc];
    let n = stack.len();
    if ins.depth != n || n > VALUE_LIMIT { return None; }
    let mut work = stack;
    let mut next = pc + 1;
    let rest = steps - 1;
    match ins.kind {
        Kind::Return | Kind::Finish => {
            if n != 1 { return None; }
            return Some(work[0]);
        }
        Kind::If(dst) => {
            if n != 1 || dst <= pc || dst >= f.code.len() { return None; }
            let cond = work.pop()?;
            if cond.symbolic { return None; }
            if cond.bits == 0 { next = dst; }
        }
        Kind::Local(Local::Push(v)) => work.push(known(v)),
        Kind::Local(Local::Get(i)) => {
            if i >= args.len() { return None; }
            work.push(args[i]);
        }
        Kind::Op(op) => {
            let b = work.pop()?;
            let a = work.pop()?;
            work.push(binary(op, a, b)?);
        }
        Kind::Call(child) => {
            if child >= id || fs[child].args > n { return None; }
            let keep = n - fs[child].args;
            let child_args = work.as_slice().split_at(keep).1;
            let v = run(fs, child, 0, child_args, Vec::new(), rest)?;
            work.truncate(keep);
            work.push(v);
        }
        _ => return None,
    }
    let result = run(fs, id, next, args, work, rest)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |x: u64| x >= 64 implies #[trigger] frame_result(
            fs@, id, pc, values(args@, x), values(stack@, x), result.at(x), steps as nat)
        by {
            let s = values(stack@, x);
            let t = values(work@, x);
            assert(frame_result(fs@, id, next, values(args@, x), t, result.at(x), rest as nat));
            match ins.kind {
                Kind::If(_) => {
                    assert(ext_equal(t, seq![]));
                    assert(next == crate::control::selected_pc(pc, crate::procedure::chosen(ins.kind, s[0] != 0)));
                    assert(frame_result(fs@, id, pc, values(args@, x), s, result.at(x), steps as nat));
                },
                Kind::Local(Local::Push(v)) => assert(ext_equal(t, s.push(v))),
                Kind::Local(Local::Get(i)) => assert(ext_equal(t, s.push(values(args@, x)[i as int]))),
                Kind::Op(op) => {
                    let v = work@.last().at(x);
                    assert(ext_equal(t, s.take(n-2).push(v)));
                    assert(crate::audit_rules::word_result(op, s[n-2], s[n-1], v));
                    assert(frame_result(fs@, id, pc, values(args@, x), s, result.at(x), steps as nat));
                },
                Kind::Call(child) => {
                    let keep = n - fs@[child as int].args;
                    let v = work@.last().at(x);
                    assert(ext_equal(t, s.take(keep).push(v)));
                    assert(ext_equal(values(stack@.skip(keep), x), s.skip(keep)));
                    assert(ext_equal(values(Seq::empty(), x), seq![]));
                    assert(frame_result(fs@, child, 0, s.skip(keep), seq![], v, rest as nat));
                    assert(frame_result(fs@, id, pc, values(args@, x), s, result.at(x), steps as nat));
                },
                _ => {},
            }
        }
    }
    Some(result)
}

/// Structural recursion bound for this audit only, independent of VM fuel.
pub const PATH_LIMIT: usize = 128;

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn slot_matches(
    fs: Seq<Function>, accepts: usize, op: u64, slot: u64, edge: bool, x: u64,
) -> bool {
    frame_result(fs, accepts, 0, seq![op, machine_arity(op), slot, x, edge as u64], seq![],
        accepts_slot(op, slot, x, edge) as u64, PATH_LIMIT as nat)
}
}

/// Check 64 concrete values and one symbolic interval. No sampling of
/// values above the largest threshold in the slot specification.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> 1 <= op <= 33 && slot < 3
        && frame_result(fs@, width, 0, seq![op], seq![], machine_arity(op), PATH_LIMIT as nat)
        && forall |x: u64| #[trigger] slot_matches(fs@, accepts, op, slot, edge, x),
))]
pub fn check_slot(fs: &[Function], width: usize, accepts: usize, op: u64, slot: u64, edge: bool)
    -> bool
{
    if op == 0 || op > 33 || slot >= 3 { return false; }
    let used = crate::slot_arity(op);
    let w = [known(op)];
    let Some(size) = run(fs, width, 0, &w, Vec::new(), PATH_LIMIT) else { return false; };
    if size.symbolic || size.bits != used { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(frame_result(fs@, width, 0, values(w@, 64), values(seq![], 64), size.at(64), PATH_LIMIT as nat));
        assert(ext_equal(values(w@, 64), seq![op]));
        assert(ext_equal(values(seq![], 64), seq![]));
    }
    let mut n = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= 64, 1 <= op <= 33, slot < 3, used == machine_arity(op),
            frame_result(fs@, width, 0, seq![op], seq![], used, PATH_LIMIT as nat),
            forall |x: u64| x < n ==> #[trigger] slot_matches(fs@, accepts, op, slot, edge, x),
        decreases 65 - n,
    ))]
    loop {
        let value = if n == 64 { Word { bits: 0, symbolic: true } } else { known(n) };
        let input = [known(op), known(used), known(slot), value, known(edge as u64)];
        let Some(v) = run(fs, accepts, 0, &input, Vec::new(), PATH_LIMIT) else { return false; };
        if v.symbolic || v.bits != crate::admissible(op, slot, n, edge) as u64 { return false; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |x: u64| n == 64 || x <= n implies
                #[trigger] slot_matches(fs@, accepts, op, slot, edge, x)
            by {
                if x >= n {
                    let y = if n == 64 { x } else { 64u64 };
                    assert(frame_result(fs@, accepts, 0, values(input@, y), values(seq![], y),
                        v.at(y), PATH_LIMIT as nat));
                    assert(x | 0u64 == x) by(bit_vector);
                    assert(ext_equal(values(input@, y), seq![op, used, slot, x, edge as u64]));
                    assert(ext_equal(values(seq![], y), seq![]));
                    assert(accepts_slot(op, slot, n, edge) == accepts_slot(op, slot, x, edge));
                }
            }
        }
        if n == 64 { return true; }
        n += 1;
    }
}
