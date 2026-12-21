//! Bind the decoded operand-resolution path in parse_row to the graph
//! specification and check its read-only scalar helpers symbolically.
use crate::audit_rules::word_binary;
use crate::control::{Local, ReplayWord};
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

#[cfg(verus_keep_ghost)]
verus! {
/// Start at the five local reads in parse_row, after resolving a reference.
/// Only the value and the flag at entry are assumed, not the callee result.
pub open spec fn load_args(code: Seq<crate::procedure::Instruction>, start: int, locals: Seq<u64>, n: nat)
    -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] }
    else {
        let stack = load_args(code, start, locals, (n-1) as nat);
        match code[start+n-1].kind {
            Kind::Local(op) => crate::control::physical_local(op, stack, locals, 1).0,
            _ => stack,
        }
    }
}

pub open spec fn width_site(fs: Seq<Function>, caller: usize, w: usize, width: usize) -> bool {
    let code = fs[caller as int].code@;
    &&& caller < fs.len() && width < caller && w + 2 < code.len()
    &&& code[w as int].kind == Kind::Local(Local::Get(6))
    &&& code[w+1].kind == Kind::Call(width)
    &&& code[w+2].kind == Kind::Local(Local::Set(7))
}

pub open spec fn width_transfer(
    fs: Seq<Function>, caller: usize, w: usize, locals: Seq<u64>,
) -> bool {
    let code = fs[caller as int].code@;
    let args = load_args(code, w as int, locals, 1);
    let arity = machine_arity(locals[6]);
    &&& args == seq![locals[6]]
    &&& match code[w+1].kind {
        Kind::Call(id) => frame_result(fs, id, 0, args, seq![], arity, PATH_LIMIT as nat),
        _ => false,
    }
    &&& match code[w+2].kind {
        Kind::Local(op) => crate::control::physical_local(op, seq![arity], locals, 1)
            == (seq![], locals.update(7, arity), Ok(())),
        _ => false,
    }
}

pub open spec fn guard_site(
    fs: Seq<Function>, caller: usize, start: usize, accepts: usize, neg: usize,
) -> bool {
    let code = fs[caller as int].code@;
    &&& caller < fs.len() && accepts < caller && neg < caller
    &&& start + 11 < code.len() <= usize::MAX
    &&& code[start as int].kind == Kind::Local(Local::Get(6))
    &&& code[start+1].kind == Kind::Local(Local::Get(7))
    &&& code[start+2].kind == Kind::Local(Local::Get(9))
    &&& code[start+3].kind == Kind::Local(Local::Get(18))
    &&& code[start+4].kind == Kind::Local(Local::Get(13))
    &&& code[start+5].kind == Kind::Call(accepts)
    &&& code[start+6].kind == Kind::Call(neg)
    &&& code[start+7].kind == Kind::If((start+11) as usize)
    &&& code[start+8].kind == Kind::Local(Local::Get(12))
    &&& code[start+9].kind == Kind::Op(23)
    &&& code[start+10].kind == Kind::End(None)
}

pub open spec fn guard_decision(
    fs: Seq<Function>, caller: usize, start: usize, locals: Seq<u64>, edge: bool,
) -> bool {
    let code = fs[caller as int].code@;
    let args = load_args(code, start as int, locals, 5);
    let ok = accepts_slot(locals[6], locals[9], locals[18], edge);
    let branch = crate::procedure::chosen(code[start+7].kind, !ok);
    &&& args == seq![locals[6], machine_arity(locals[6]), locals[9], locals[18], edge as u64]
    &&& match code[start+5].kind {
        Kind::Call(id) => frame_result(fs, id, 0, args, seq![], ok as u64, PATH_LIMIT as nat),
        _ => false,
    }
    &&& match code[start+6].kind {
        Kind::Call(id) => frame_result(fs, id, 0, seq![ok as u64], seq![], (!ok) as u64, PATH_LIMIT as nat),
        _ => false,
    }
    &&& crate::control::selected_pc((start+7) as usize, branch)
        == if ok { start+11 } else { start+8 }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> frame_result(fs@, neg, 0, seq![b as u64], seq![], (!b) as u64, PATH_LIMIT as nat),
))]
fn check_negation(fs: &[Function], neg: usize, b: bool) -> bool {
    let input = [known(b as u64)];
    let Some(v) = run(fs, neg, 0, &input, Vec::new(), PATH_LIMIT) else { return false; };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(frame_result(fs@, neg, 0, values(input@, 64), values(seq![], 64),
            v.at(64), PATH_LIMIT as nat));
        assert(ext_equal(values(input@, 64), seq![b as u64]));
        assert(ext_equal(values(seq![], 64), seq![]));
    }
    !v.symbolic && v.bits == (!b) as u64
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn bind_call(
    fs: Seq<Function>, caller: usize, start: usize, accepts: usize, neg: usize,
    locals: Seq<u64>, edge: bool,
)
    requires
        guard_site(fs, caller, start, accepts, neg),
        locals.len() == 24, locals[7] == machine_arity(locals[6]), locals[13] == edge as u64,
        slot_matches(fs, accepts, locals[6], locals[9], edge, locals[18]),
        frame_result(fs, neg, 0, seq![0u64], seq![], 1, PATH_LIMIT as nat),
        frame_result(fs, neg, 0, seq![1u64], seq![], 0, PATH_LIMIT as nat),
    ensures guard_decision(fs, caller, start, locals, edge),
{
    let code = fs[caller as int].code@;
    reveal_with_fuel(load_args, 6);
    assert(load_args(code, start as int, locals, 5)
        == seq![locals[6], locals[7], locals[9], locals[18], locals[13]]);
    let ok = accepts_slot(locals[6], locals[9], locals[18], edge);
    let args = load_args(code, start as int, locals, 5);
    assert(args == seq![locals[6], machine_arity(locals[6]), locals[9], locals[18], edge as u64]);
    assert(frame_result(fs, accepts, 0, args, seq![], ok as u64, PATH_LIMIT as nat));
    assert(frame_result(fs, neg, 0, seq![ok as u64], seq![], (!ok) as u64, PATH_LIMIT as nat))
        by { if ok {} }
    let branch = crate::procedure::chosen(code[start+7].kind, !ok);
    assert(crate::control::selected_pc((start+7) as usize, branch)
        == if ok { start+11 } else { start+8 });
}
}

/// Bind the scalar certificates to parse_row's decoded call sites. Slot
/// numbers follow its header. Entry to the five reads is a premise.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> width_site(fs@, caller, w, width)
        && guard_site(fs@, caller, start, accepts, neg)
        && frame_result(fs@, neg, 0, seq![0u64], seq![], 1, PATH_LIMIT as nat)
        && frame_result(fs@, neg, 0, seq![1u64], seq![], 0, PATH_LIMIT as nat)
        && (forall |locals: Seq<u64>| locals.len() == 24 && locals[6] == op
            ==> #[trigger] width_transfer(fs@, caller, w, locals))
        && frame_result(fs@, width, 0, seq![op], seq![], machine_arity(op), PATH_LIMIT as nat)
        && (forall |i: int| 0 <= i < fs@[caller as int].code@.len()
            && #[trigger] fs@[caller as int].code@[i].kind == Kind::Local(Local::Set(7))
            ==> i == w + 2)
        && forall |locals: Seq<u64>| locals.len() == 24 && locals[6] == op
            && locals[7] == machine_arity(op) && locals[9] == slot && locals[13] == edge as u64
            ==> #[trigger] guard_decision(fs@, caller, start, locals, edge),
))]
pub fn check_call(
    fs: &[Function], caller: usize, width: usize, accepts: usize, neg: usize,
    w: usize, start: usize, op: u64, slot: u64, edge: bool,
) -> bool {
    use Local::{Get, Set};
    if caller >= fs.len() || width >= caller || accepts >= caller || neg >= caller
        || fs[caller].slots != 24 || fs[caller].args != 5 { return false; }
    let code = &fs[caller].code;
    if start >= code.len() || code.len() - start <= 11 || w >= start || start - w <= 2 {
        return false;
    }
    if !matches!(code[w].kind, Kind::Local(Get(6)))
        || !matches!(code[w+1].kind, Kind::Call(i) if i == width)
        || !matches!(code[w+2].kind, Kind::Local(Set(7)))
        || !matches!(code[start].kind, Kind::Local(Get(6)))
        || !matches!(code[start+1].kind, Kind::Local(Get(7)))
        || !matches!(code[start+2].kind, Kind::Local(Get(9)))
        || !matches!(code[start+3].kind, Kind::Local(Get(18)))
        || !matches!(code[start+4].kind, Kind::Local(Get(13)))
        || !matches!(code[start+5].kind, Kind::Call(i) if i == accepts)
        || !matches!(code[start+6].kind, Kind::Call(i) if i == neg)
        || !matches!(code[start+7].kind, Kind::If(dst) if dst == start+11)
        || !matches!(code[start+8].kind, Kind::Local(Get(12)))
        || !matches!(code[start+9].kind, Kind::Op(23))
        || !matches!(code[start+10].kind, Kind::End(None))
    { return false; }
    let mut pc = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pc <= code.len(), w < start < code.len(), code.len() - start > 11,
            forall |i: int| 0 <= i < pc && #[trigger] code@[i].kind == Kind::Local(Local::Set(7))
                ==> i == w + 2,
        decreases code.len() - pc,
    ))]
    while pc < code.len() {
        if pc != w+2 && matches!(code[pc].kind, Kind::Local(Set(7))) { return false; }
        pc += 1;
    }
    if !check_slot(fs, width, accepts, op, slot, edge)
        || !check_negation(fs, neg, false) || !check_negation(fs, neg, true) { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |locals: Seq<u64>| locals.len() == 24 && locals[6] == op
            implies #[trigger] width_transfer(fs@, caller, w, locals)
        by {
            reveal_with_fuel(load_args, 2);
            assert(ext_equal(seq![machine_arity(op)].drop_last(), seq![]));
        }
        assert forall |locals: Seq<u64>| locals.len() == 24 && locals[6] == op
            && locals[7] == machine_arity(op) && locals[9] == slot && locals[13] == edge as u64
            implies #[trigger] guard_decision(fs@, caller, start, locals, edge)
            by { bind_call(fs@, caller, start, accepts, neg, locals, edge); }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::business_graph::{operand, operand_view, reference_at, resolves, ViewProblem};
use crate::buffer_rules::ReplayHeap;
use crate::procedure::Instruction;
use crate::Layout;

/// Slots 8 and 9 are the result and its view in each completed row.
/// The current row already contains op, the reserved flag word and k raw words.
pub open spec fn row_storage(
    h: &ReplayHeap, l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>,
) -> bool {
    &&& l.len() == 24 && l[9] < 3
    &&& l[8] < (1u64 << l[9])
    &&& h.valid() && l[1] <= usize::MAX && h.handle(l[1] as usize)
    &&& outputs.len() == views.len() < 4096 && l[5] == 11 * outputs.len()
    &&& h.words()[l[1] as int]@.len() == l[5] + 2 + l[9]
    &&& forall |i: int| 0 <= i < outputs.len() ==> {
        let cells = h.words()[l[1] as int]@;
        &&& cells[11*i + 8] == #[trigger] outputs[i]
        &&& cells[11*i + 9] == view_word(Some(views[i]))
    }
}

pub open spec fn row_prefix(
    h: &ReplayHeap, l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>, edge: bool,
) -> bool {
    row_storage(h, l, outputs, views) && l[13] == edge as u64
}

pub open spec fn view_word(view: Option<Layout>) -> u64 {
    match view {
        Some(Layout::Word) => 0,
        Some(Layout::Matrix) => 1,
        Some(Layout::Board) => 2,
        Some(Layout::Cell) => 3,
        Some(Layout::Prime) => 4,
        Some(Layout::Bool) => 5,
        Some(Layout::Signed) => 6,
        Some(Layout::Slots) => 7,
        None => 8,
    }
}

pub open spec fn read(code: Seq<Instruction>, pc: int, l: Seq<u64>, v: u64) -> bool {
    match code[pc].kind {
        Kind::Local(op) => !(op is Set) && crate::control::local_slot_ok(op, l.len())
            && crate::control::physical_local(op, seq![], l, 1) == (seq![v], l, Ok(())),
        _ => false,
    }
}

pub open spec fn write(code: Seq<Instruction>, pc: int, l: Seq<u64>, v: u64, after: Seq<u64>) -> bool {
    match code[pc].kind {
        Kind::Local(op) => op is Set && crate::control::local_slot_ok(op, l.len())
            && crate::control::physical_local(op, seq![v], l, 1) == (seq![], after, Ok(())),
        _ => false,
    }
}

pub open spec fn binary_at(code: Seq<Instruction>, pc: int, a: u64, b: u64, out: u64) -> bool {
    match code[pc].kind {
        Kind::Op(i) => crate::audit_rules::word_result(i, a, b, out),
        _ => false,
    }
}

pub open spec fn branch(code: Seq<Instruction>, pc: int, take: bool, resume: int) -> bool {
    code[pc].kind is If && crate::control::selected_pc(pc as usize,
        crate::procedure::chosen(code[pc].kind, take)) == resume
}

pub open spec fn fetch(
    code: Seq<Instruction>, pc: int, h: &ReplayHeap, l: Seq<u64>, col: u64,
    value: u64, after: Seq<u64>,
) -> bool {
    let off = (l[17] + col) as u64;
    &&& read(code, pc, l, l[1]) && read(code, pc+1, l, l[17]) && read(code, pc+2, l, col)
    &&& binary_at(code, pc+3, l[17], col, off)
    &&& get_word(code, pc+4, h, l[1], off, value)
    &&& write(code, pc+5, l, value, after)
}
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn earlier(
    fs: Seq<Function>, code: Seq<Instruction>, p: int, l: Seq<u64>, raw: u64, n: u64,
) -> bool {
    let ok = raw < n;
    &&& read(code, p, l, raw) && read(code, p+1, l, l[5]) && read(code, p+2, l, 11)
    &&& binary_at(code, p+3, l[5], 11, n)
    &&& binary_at(code, p+4, raw, n, ok as u64)
    &&& match code[p+5].kind {
        Kind::Call(id) => frame_result(fs, id, 0, seq![ok as u64], seq![], (!ok) as u64, PATH_LIMIT as nat),
        _ => false,
    }
    &&& branch(code, p+6, !ok, if ok { p+10 } else { p+7 })
    &&& !ok ==> read(code, p+7, l, l[12]) && code[p+8].kind == Kind::Op(23)
}

pub open spec fn load_prior(
    code: Seq<Instruction>, p: int, h: &ReplayHeap, l: Seq<u64>, raw: u64,
    result: u64, view: u64, flags: u64, after: Seq<u64>,
) -> bool {
    let offset = (raw * 11) as u64;
    let src = l.update(17, offset);
    let value = src.update(18, result);
    let typed = value.update(19, view);
    let bit = 1u64 << l[9];
    &&& read(code, p, l, raw) && read(code, p+1, l, 11)
    &&& binary_at(code, p+2, raw, 11, offset)
    &&& write(code, p+3, l, offset, src)
    &&& fetch(code, p+4, h, src, 8, result, value)
    &&& fetch(code, p+10, h, value, 9, view, typed)
    &&& read(code, p+16, typed, l[8]) && read(code, p+17, typed, 1)
    &&& read(code, p+18, typed, l[9])
    &&& binary_at(code, p+19, 1, l[9], bit)
    &&& binary_at(code, p+20, l[8], bit, flags)
    &&& write(code, p+21, typed, flags, after)
    &&& code[p+22].kind == Kind::End(None)
}

/// From the returned number to the guard, or directly to the reference
/// error. The stack, fuel, and ownership premises for reaching this code
/// belong to the enclosing parser. No success of the guard is assumed.
pub open spec fn resolution(
    fs: Seq<Function>, caller: usize, start: usize, h: &ReplayHeap,
    l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>, raw: u64, edge: bool,
) -> bool {
    let code = fs[caller as int].code@;
    let base = start - 40;
    let n = outputs.len() as u64;
    let k = l[9];
    let parsed = l.update(16, raw);
    let initial = parsed.update(18, raw);
    let literal = initial.update(19, 8u64);
    let flags = if edge { l[8] | (1u64 << k) } else { l[8] };
    let view = operand_view(flags, k as int, raw, views, n as int);
    &&& write(code, base, l, raw, parsed)
    &&& read(code, base+1, parsed, raw) && write(code, base+2, parsed, raw, initial)
    &&& read(code, base+3, initial, 8) && write(code, base+4, initial, 8, literal)
    &&& read(code, base+5, literal, edge as u64)
    &&& branch(code, base+6, edge, if edge { base+7 } else { start as int })
    &&& edge ==> earlier(fs, code, base+7, literal, raw, n)
    &&& if edge && raw >= n {
        view == Err(ViewProblem::Reference((k+1) as usize))
        && forall |v: u64| !#[trigger] resolves(operand(flags, k as int, raw), outputs, n as int, v)
    } else {
        let value = if edge { outputs[raw as int] } else { raw };
        let tag = if edge { view_word(Some(views[raw as int])) } else { 8u64 };
        let after = if edge {
            literal.update(17, (raw * 11) as u64).update(18, value).update(19, tag).update(8, flags)
        } else { literal };
        &&& edge ==> load_prior(code, base+17, h, literal, raw, value, tag, flags, after)
        &&& after[8] == flags && flags < (1u64 << ((k+1) as u64))
        &&& reference_at(flags, k as int) == edge
        &&& forall |j: int| 0 <= j < k ==> #[trigger] reference_at(flags, j) == reference_at(l[8], j)
        &&& resolves(operand(flags, k as int, raw), outputs, n as int, after[18])
        &&& view is Ok && after[19] == view_word(view.unwrap())
        &&& after[6] == l[6] && after[9] == k && after[13] == edge as u64
        &&& guard_decision(fs, caller, start, after, edge)
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn single_pop()
    ensures forall |v: u64| #[trigger] seq![v].drop_last() == seq![],
{
    assert forall |v: u64| #[trigger] seq![v].drop_last() == seq![]
        by { assert(ext_equal(seq![v].drop_last(), seq![])); }
}

proof fn flags_at(previous: u64, k: u64, edge: bool)
    requires k < 3, previous < (1u64 << k),
    ensures ({
        let next = if edge { previous | (1u64 << k) } else { previous };
        &&& next < (1u64 << ((k+1) as u64))
        &&& reference_at(next, k as int) == edge
        &&& k >= 1 ==> reference_at(next, 0) == reference_at(previous, 0)
        &&& k >= 2 ==> reference_at(next, 1) == reference_at(previous, 1)
    }),
{
    let next = if edge { previous | (1u64 << k) } else { previous };
    assert(next < (1u64 << ((k+1) as u64))
        && (k == 0 ==> (next & 1 != 0) == edge)
        && (k == 1 ==> (next & 2 != 0) == edge)
        && (k == 2 ==> (next & 4 != 0) == edge)
        && (k >= 1 ==> next & 1 == previous & 1)
        && (k >= 2 ==> next & 2 == previous & 2))
        by(bit_vector) requires k < 3, previous < (1u64 << k),
            next == if edge { previous | (1u64 << k) } else { previous };
}
}

/// Bind the fragment to the number call and the same accepts site. Any
/// unaccounted instruction between the sites invalidates the certificate.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> caller < fs@.len() && 82 < start < fs@[caller as int].code@.len()
        && width_site(fs@, caller, w, width) && guard_site(fs@, caller, start, accepts, neg)
        && (forall |locals: Seq<u64>| locals.len() == 24 && locals[6] == op
            ==> #[trigger] width_transfer(fs@, caller, w, locals))
        && (forall |i: int| 0 <= i < fs@[caller as int].code@.len()
            && #[trigger] fs@[caller as int].code@[i].kind == Kind::Local(Local::Set(7))
            ==> i == w + 2)
        && fs@[caller as int].code@[start-41].kind == Kind::Call(number)
        && (forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>|
            selected_field(h, l, token, s)
            ==> #[trigger] prefix_path(fs@, caller, (start-41) as usize, number, h, l, token, s))
        && (forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>,
                    outputs: Seq<u64>, views: Seq<Layout>, raw: u64|
            selected_field(h, l, token, s) && row_storage(h, l, outputs, views)
            && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
            && crate::operand_prefix(s).0 == edge
            && crate::number_outcome(s, crate::operand_prefix(s).1, crate::operand_prefix(s).2, Ok(raw))
            ==> #[trigger] resolution(fs@, caller, start, h, classified(l, token, s),
                outputs, views, raw, edge))
        && forall |h: &ReplayHeap, l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>, raw: u64|
            row_prefix(h, l, outputs, views, edge)
            && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
            ==> #[trigger] resolution(fs@, caller, start, h, l, outputs, views, raw, edge),
))]
fn check_slot_path(
    fs: &[Function], caller: usize, width: usize, accepts: usize, neg: usize, number: usize,
    w: usize, start: usize, op: u64, slot: u64, edge: bool,
) -> bool {
    use Local::{Get, Push, Set};
    if !check_call(fs, caller, width, accepts, neg, w, start, op, slot, edge)
        || number >= caller || start <= 82 || start - 83 <= w+2
        || !check_prefix(fs, caller, neg, number, start-41) { return false; }
    let code = &fs[caller].code;
    let base = start - 40;
    if !matches!(code[base-1].kind, Kind::Call(i) if i == number)
        || !matches!(code[base].kind, Kind::Local(Set(16)))
        || !matches!(code[base+1].kind, Kind::Local(Get(16)))
        || !matches!(code[base+2].kind, Kind::Local(Set(18)))
        || !matches!(code[base+3].kind, Kind::Local(Push(8)))
        || !matches!(code[base+4].kind, Kind::Local(Set(19)))
        || !matches!(code[base+5].kind, Kind::Local(Get(13)))
        || !matches!(code[base+6].kind, Kind::If(dst) if dst == start)
        || !matches!(code[base+7].kind, Kind::Local(Get(16)))
        || !matches!(code[base+8].kind, Kind::Local(Get(5)))
        || !matches!(code[base+9].kind, Kind::Local(Push(11)))
        || !matches!(code[base+10].kind, Kind::Op(3))
        || !matches!(code[base+11].kind, Kind::Op(11))
        || !matches!(code[base+12].kind, Kind::Call(i) if i == neg)
        || !matches!(code[base+13].kind, Kind::If(dst) if dst == base+17)
        || !matches!(code[base+14].kind, Kind::Local(Get(12)))
        || !matches!(code[base+15].kind, Kind::Op(23))
        || !matches!(code[base+16].kind, Kind::End(None))
        || !matches!(code[base+17].kind, Kind::Local(Get(16)))
        || !matches!(code[base+18].kind, Kind::Local(Push(11)))
        || !matches!(code[base+19].kind, Kind::Op(2))
        || !matches!(code[base+20].kind, Kind::Local(Set(17)))
        || !matches!(code[base+21].kind, Kind::Local(Get(1)))
        || !matches!(code[base+22].kind, Kind::Local(Get(17)))
        || !matches!(code[base+23].kind, Kind::Local(Push(8)))
        || !matches!(code[base+24].kind, Kind::Op(0))
        || !matches!(code[base+25].kind, Kind::Op(14))
        || !matches!(code[base+26].kind, Kind::Local(Set(18)))
        || !matches!(code[base+27].kind, Kind::Local(Get(1)))
        || !matches!(code[base+28].kind, Kind::Local(Get(17)))
        || !matches!(code[base+29].kind, Kind::Local(Push(9)))
        || !matches!(code[base+30].kind, Kind::Op(0))
        || !matches!(code[base+31].kind, Kind::Op(14))
        || !matches!(code[base+32].kind, Kind::Local(Set(19)))
        || !matches!(code[base+33].kind, Kind::Local(Get(8)))
        || !matches!(code[base+34].kind, Kind::Local(Push(1)))
        || !matches!(code[base+35].kind, Kind::Local(Get(9)))
        || !matches!(code[base+36].kind, Kind::Op(5))
        || !matches!(code[base+37].kind, Kind::Op(8))
        || !matches!(code[base+38].kind, Kind::Local(Set(8)))
        || !matches!(code[base+39].kind, Kind::End(None))
    { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |h: &ReplayHeap, l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>, raw: u64|
            row_prefix(h, l, outputs, views, edge)
            && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
            implies #[trigger] resolution(fs@, caller, start, h, l, outputs, views, raw, edge)
        by {
            flags_at(l[8], slot, edge);
            let n = outputs.len() as u64;
            assert(l[5] / 11 == n);
            single_pop();
            let literal = l.update(16, raw).update(18, raw).update(19, 8u64);
            let flags = if edge { l[8] | (1u64 << slot) } else { l[8] };
            assert(reference_at(flags, slot as int) == edge);
            assert(write(code@, base as int, l, raw, l.update(16, raw)));
            assert(branch(code@, base+6, edge, if edge { base+7 } else { start as int }));
            if edge {
                assert(earlier(fs@, code@, base+7, literal, raw, n));
                assert forall |j: int| 0 <= j < slot implies
                    #[trigger] reference_at(flags, j) == reference_at(l[8], j) by { if j == 0 {} }
                if raw < n {
                    assert(h.words()[l[1] as int]@[11*raw+8] == outputs[raw as int]);
                    assert(h.words()[l[1] as int]@[11*raw+9] == view_word(Some(views[raw as int])));
                    let src = literal.update(17, (raw * 11) as u64);
                    let value = outputs[raw as int];
                    let result = src.update(18, value);
                    let tag = view_word(Some(views[raw as int]));
                    let typed = result.update(19, tag);
                    let after = typed.update(8, flags);
                    assert(fetch(code@, base+21, h, src, 8, value, result));
                    assert(fetch(code@, base+27, h, result, 9, tag, typed));
                    assert(load_prior(code@, base+17, h, literal, raw, value, tag, flags, after));
                    assert(guard_decision(fs@, caller, start, after, edge));
                    assert(resolves(operand(flags, slot as int, raw), outputs, n as int, after[18]));
                    assert(operand_view(flags, slot as int, raw, views, n as int) == Ok(Some(views[raw as int])));
                    assert(resolution(fs@, caller, start, h, l, outputs, views, raw, edge));
                } else {
                    assert forall |v: u64| !#[trigger] resolves(operand(flags, slot as int, raw), outputs, n as int, v) by {}
                    assert(operand_view(flags, slot as int, raw, views, n as int) == Err(ViewProblem::Reference((slot+1) as usize)));
                    assert(resolution(fs@, caller, start, h, l, outputs, views, raw, edge));
                }
            } else {
                assert(guard_decision(fs@, caller, start, literal, edge));
                assert(resolution(fs@, caller, start, h, l, outputs, views, raw, edge));
            }
        }
        assert forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>,
                outputs: Seq<u64>, views: Seq<Layout>, raw: u64|
            selected_field(h, l, token, s) && row_storage(h, l, outputs, views)
            && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
            && crate::operand_prefix(s).0 == edge
            && crate::number_outcome(s, crate::operand_prefix(s).1, crate::operand_prefix(s).2, Ok(raw))
            implies #[trigger] resolution(fs@, caller, start, h, classified(l, token, s),
                outputs, views, raw, edge)
        by {
            let ready = classified(l, token, s);
            classification_preserves_row(h, l, token, s, outputs, views);
            assert(ready[6] == op && ready[7] == machine_arity(op) && ready[9] == slot);
            assert(resolution(fs@, caller, start, h, ready, outputs, views, raw, edge));
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
/// The selected field exists and its buffer holds the given nonempty
/// token. source_operand derives this from a successful source scan.
pub open spec fn selected_field(h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>) -> bool {
    &&& h.valid() && l.len() == 24 && l[9] < 3 && l[10] == l[9] + 1
    &&& l[0] <= usize::MAX && h.handle(l[0] as usize)
    &&& l[10] < h.words()[l[0] as int]@.len()
    &&& h.words()[l[0] as int]@[l[10] as int] == token
    &&& 0 < s.len() && token_bytes(h, token, s)
}

pub open spec fn classified(l: Seq<u64>, token: u64, s: Seq<u8>) -> Seq<u64> {
    let (edge, start, base) = crate::operand_prefix(s);
    l.update(11, token).update(13, edge as u64).update(14, start as u64).update(15, base)
}

proof fn classification_preserves_row(
    h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>, outputs: Seq<u64>, views: Seq<Layout>,
)
    requires row_storage(h, l, outputs, views), 0 < s.len(),
    ensures ({
        let r = classified(l, token, s);
        &&& row_prefix(h, r, outputs, views, crate::operand_prefix(s).0)
        &&& r[6] == l[6] && r[7] == l[7] && r[9] == l[9]
    }),
{
    let r = classified(l, token, s);
    assert(r.len() == 24 && r[1] == l[1] && r[5] == l[5]);
    assert(r[8] == l[8] && r[9] == l[9]);
    assert(r[13] == crate::operand_prefix(s).0 as u64);
    let cells = h.words()[r[1] as int]@;
    assert forall |i: int| 0 <= i < outputs.len() implies
        cells[11*i + 8] == #[trigger] outputs[i]
        && cells[11*i + 9] == view_word(Some(views[i])) by {
        assert(h.words()[l[1] as int]@[11*i + 8] == outputs[i]);
        assert(h.words()[l[1] as int]@[11*i + 9] == view_word(Some(views[i])));
    }
    assert(row_storage(h, r, outputs, views));
}

pub open spec fn get_word(
    code: Seq<Instruction>, pc: int, h: &ReplayHeap, handle: u64, offset: u64, value: u64,
) -> bool {
    let a = ReplayWord { value: handle, origin: None };
    let b = ReplayWord { value: offset, origin: None };
    &&& code[pc].kind == Kind::Op(14)
    &&& crate::procedure::buffer_effect(code[pc].kind, seq![], h, h, seq![a, b],
        crate::procedure::returned(value))
}

pub open spec fn compare_byte(
    code: Seq<Instruction>, p: int, h: &ReplayHeap, l: Seq<u64>, offset: u64, byte: u8, test: u64,
) -> bool {
    &&& read(code, p, l, l[11]) && read(code, p+1, l, offset)
    &&& get_word(code, p+2, h, l[11], offset, byte as u64)
    &&& read(code, p+3, l, test)
    &&& binary_at(code, p+4, byte as u64, test, (byte == test) as u64)
}

pub open spec fn prefix_path(
    fs: Seq<Function>, caller: usize, pc: usize, number: usize,
    h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>,
) -> bool {
    let code = fs[caller as int].code@;
    let p = pc - 42;
    let (edge, start, base) = crate::operand_prefix(s);
    let with_token = l.update(11, token);
    let flagged = with_token.update(13, edge as u64);
    let offset = flagged.update(14, edge as u64);
    let decimal = offset.update(15, 10u64);
    let ready = classified(l, token, s);
    let short = s.len() < 2;
    let src = ReplayWord { value: token, origin: None };
    &&& read(code, p, l, l[0]) && read(code, p+1, l, l[10])
    &&& get_word(code, p+2, h, l[0], l[10], token)
    &&& write(code, p+3, l, token, with_token)
    &&& compare_byte(code, p+4, h, with_token, 0, s[0], 36)
    &&& (s[0] == 36) == edge && write(code, p+9, with_token, edge as u64, flagged)
    &&& read(code, p+10, flagged, edge as u64) && write(code, p+11, flagged, edge as u64, offset)
    &&& read(code, p+12, offset, 10) && write(code, p+13, offset, 10, decimal)
    &&& read(code, p+14, decimal, token) && code[p+15].kind == Kind::Op(13)
    &&& crate::procedure::buffer_effect(code[p+15].kind, seq![], h, h, seq![src],
        crate::procedure::returned(s.len() as u64))
    &&& read(code, p+16, decimal, 2)
    &&& binary_at(code, p+17, s.len() as u64, 2, short as u64)
    &&& match code[p+18].kind {
        Kind::Call(id) => frame_result(fs, id, 0, seq![short as u64], seq![],
            (!short) as u64, PATH_LIMIT as nat),
        _ => false,
    }
    &&& branch(code, p+19, !short, if short { p+38 } else { p+20 })
    &&& if short { ready == decimal } else {
        let hex = s[0] == 48 && s[1] == 120;
        let skip = decimal.update(14, 2u64);
        &&& compare_byte(code, p+20, h, decimal, 0, s[0], 48)
        &&& compare_byte(code, p+25, h, decimal, 1, s[1], 120)
        &&& binary_at(code, p+30, (s[0] == 48) as u64, (s[1] == 120) as u64, hex as u64)
        &&& branch(code, p+31, hex, if hex { p+32 } else { p+37 })
        &&& if hex {
            &&& read(code, p+32, decimal, 2) && write(code, p+33, decimal, 2, skip)
            &&& read(code, p+34, skip, 16) && write(code, p+35, skip, 16, ready)
            &&& code[p+36].kind == Kind::End(None)
        } else { ready == decimal }
        &&& code[p+37].kind == Kind::End(None)
    }
    &&& load_args(code, p+38, ready, 4) == seq![token, start as u64, base, l[12]]
    &&& code[pc as int].kind == Kind::Call(number) && fs[number as int].args == 4
    &&& ready[13] == edge as u64
}
}

/// Check the caller before number. Slot and token indices use the same
/// parse_row header as check_resolution.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> caller < fs@.len() && number < caller && 42 <= pc < fs@[caller as int].code@.len()
        && forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>|
            selected_field(h, l, token, s)
            ==> #[trigger] prefix_path(fs@, caller, pc, number, h, l, token, s),
))]
pub fn check_prefix(fs: &[Function], caller: usize, neg: usize, number: usize, pc: usize) -> bool {
    use Local::{Get, Push, Set};
    if caller >= fs.len() || number >= caller || neg >= caller || fs[number].args != 4
        || fs[caller].slots != 24 || fs[caller].args != 5 { return false; }
    let code = &fs[caller].code;
    if pc < 42 || pc >= code.len() { return false; }
    let p = pc - 42;
    if !matches!(code[p].kind, Kind::Local(Get(0)))
        || !matches!(code[p+1].kind, Kind::Local(Get(10)))
        || !matches!(code[p+2].kind, Kind::Op(14))
        || !matches!(code[p+3].kind, Kind::Local(Set(11)))
        || !matches!(code[p+4].kind, Kind::Local(Get(11)))
        || !matches!(code[p+5].kind, Kind::Local(Push(0)))
        || !matches!(code[p+6].kind, Kind::Op(14))
        || !matches!(code[p+7].kind, Kind::Local(Push(36)))
        || !matches!(code[p+8].kind, Kind::Op(10))
        || !matches!(code[p+9].kind, Kind::Local(Set(13)))
        || !matches!(code[p+10].kind, Kind::Local(Get(13)))
        || !matches!(code[p+11].kind, Kind::Local(Set(14)))
        || !matches!(code[p+12].kind, Kind::Local(Push(10)))
        || !matches!(code[p+13].kind, Kind::Local(Set(15)))
        || !matches!(code[p+14].kind, Kind::Local(Get(11)))
        || !matches!(code[p+15].kind, Kind::Op(13))
        || !matches!(code[p+16].kind, Kind::Local(Push(2)))
        || !matches!(code[p+17].kind, Kind::Op(11))
        || !matches!(code[p+18].kind, Kind::Call(i) if i == neg)
        || !matches!(code[p+19].kind, Kind::If(dst) if dst == p+38)
        || !matches!(code[p+20].kind, Kind::Local(Get(11)))
        || !matches!(code[p+21].kind, Kind::Local(Push(0)))
        || !matches!(code[p+22].kind, Kind::Op(14))
        || !matches!(code[p+23].kind, Kind::Local(Push(48)))
        || !matches!(code[p+24].kind, Kind::Op(10))
        || !matches!(code[p+25].kind, Kind::Local(Get(11)))
        || !matches!(code[p+26].kind, Kind::Local(Push(1)))
        || !matches!(code[p+27].kind, Kind::Op(14))
        || !matches!(code[p+28].kind, Kind::Local(Push(120)))
        || !matches!(code[p+29].kind, Kind::Op(10))
        || !matches!(code[p+30].kind, Kind::Op(7))
        || !matches!(code[p+31].kind, Kind::If(dst) if dst == p+37)
        || !matches!(code[p+32].kind, Kind::Local(Push(2)))
        || !matches!(code[p+33].kind, Kind::Local(Set(14)))
        || !matches!(code[p+34].kind, Kind::Local(Push(16)))
        || !matches!(code[p+35].kind, Kind::Local(Set(15)))
        || !matches!(code[p+36].kind, Kind::End(None))
        || !matches!(code[p+37].kind, Kind::End(None))
        || !matches!(code[p+38].kind, Kind::Local(Get(11)))
        || !matches!(code[p+39].kind, Kind::Local(Get(14)))
        || !matches!(code[p+40].kind, Kind::Local(Get(15)))
        || !matches!(code[p+41].kind, Kind::Local(Get(12)))
        || !matches!(code[p+42].kind, Kind::Call(i) if i == number)
    { return false; }
    if !check_negation(fs, neg, false) || !check_negation(fs, neg, true) { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        single_pop();
        assert forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>|
            selected_field(h, l, token, s)
            implies #[trigger] prefix_path(fs@, caller, pc, number, h, l, token, s)
        by {
            reveal_with_fuel(load_args, 5);
            let (edge, start, base) = crate::operand_prefix(s);
            let ready = classified(l, token, s);
            assert(load_args(code@, p+38, ready, 4) == seq![token, start as u64, base, l[12]]);
            assert(get_word(code@, p+2, h, l[0], l[10], token));
            assert(get_word(code@, p+6, h, token, 0, s[0] as u64));
            if s.len() >= 2 {
                assert(get_word(code@, p+27, h, token, 1, s[1] as u64));
                let x = (s[0] == 48) as u64;
                let y = (s[1] == 120) as u64;
                assert((x & y) == (x == 1 && y == 1) as u64)
                    by(bit_vector) requires x <= 1, y <= 1;
                assert(binary_at(code@, p+30, x, y, (s[0] == 48 && s[1] == 120) as u64));
                if s[0] == 48 && s[1] == 120 {
                    let decimal = l.update(11, token).update(13, 0u64).update(14, 0u64).update(15, 10u64);
                    assert(ext_equal(decimal.update(14, 2u64).update(15, 16u64), ready));
                }
                assert(prefix_path(fs@, caller, pc, number, h, l, token, s));
            } else {
                assert(prefix_path(fs@, caller, pc, number, h, l, token, s));
            }
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn digit_result(fs: Seq<Function>, id: usize, byte: u64) -> bool {
    frame_result(fs, id, 0, seq![byte], seq![], crate::ascii_digit(byte), PATH_LIMIT as nat)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> forall |byte: u64| byte < 256 ==> #[trigger] digit_result(fs@, id, byte),
))]
fn check_digits(fs: &[Function], id: usize) -> bool {
    let mut b = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant b <= 256,
            forall |byte: u64| byte < b ==> #[trigger] digit_result(fs@, id, byte),
        decreases 256 - b,
    ))]
    while b < 256 {
        let input = [known(b)];
        let Some(d) = run(fs, id, 0, &input, Vec::new(), PATH_LIMIT) else { return false; };
        if d.symbolic || d.bits != crate::word_digit(b) { return false; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(frame_result(fs@, id, 0, values(input@, 64), values(seq![], 64),
                d.at(64), PATH_LIMIT as nat));
            assert(ext_equal(values(input@, 64), seq![b]));
            assert(ext_equal(values(seq![], 64), seq![]));
            assert(digit_result(fs@, id, b));
        }
        b += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn token_bytes(h: &ReplayHeap, t: u64, s: Seq<u8>) -> bool {
    &&& h.valid() && t <= usize::MAX && h.handle(t as usize)
    &&& s.len() <= usize::MAX && h.words()[t as int]@.len() == s.len()
    &&& forall |i: int| 0 <= i < s.len() ==> h.words()[t as int]@[i] == (#[trigger] s[i]) as u64
}

pub open spec fn number_frame(h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>) -> bool {
    &&& l.len() == 6 && token_bytes(h, l[0], s)
    &&& l[1] <= s.len() && crate::supported_radix(l[2])
}

pub open spec fn length_test(
    c: Seq<Instruction>, p: int, h: &ReplayHeap, l: Seq<u64>, n: u64, test: bool,
) -> bool {
    let t = ReplayWord { value: l[0], origin: None };
    &&& read(c, p, l, l[1]) && read(c, p+1, l, l[0])
    &&& c[p+2].kind == Kind::Op(13)
    &&& crate::procedure::buffer_effect(c[p+2].kind, seq![], h, h, seq![t],
        crate::procedure::returned(n))
    &&& binary_at(c, p+3, l[1], n, test as u64)
}

pub open spec fn fail_if(
    fs: Seq<Function>, c: Seq<Instruction>, p: int, l: Seq<u64>, valid: bool,
) -> bool {
    &&& match c[p].kind {
        Kind::Call(id) => frame_result(fs, id, 0, seq![valid as u64], seq![],
            (!valid) as u64, PATH_LIMIT as nat),
        _ => false,
    }
    &&& branch(c, p+1, !valid, if valid { p+5 } else { p+2 })
    &&& !valid ==> read(c, p+2, l, l[3]) && c[p+3].kind == Kind::Op(23)
}

/// An empty suffix fails on entry. At a loop head the same cursor
/// instead returns the accumulator, without dereferencing the token.
pub open spec fn number_read(
    fs: Seq<Function>, id: usize, h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>,
) -> bool {
    let c = fs[id as int].code@;
    let i = l[1];
    let n = s.len() as u64;
    &&& length_test(c, 0, h, l, n, i < n)
    &&& fail_if(fs, c, 4, l, i < n)
    &&& c[9].kind == Kind::Loop && length_test(c, 10, h, l, n, i == n)
    &&& branch(c, 14, i == n, if i == n { 15int } else { 17int })
    &&& if i == n {
        &&& c[15].kind == Kind::Break(52)
        &&& read(c, 52, l, l[4]) && c[53].kind == Kind::Finish
    } else {
        let b = s[i as int] as u64;
        let d = crate::ascii_digit(b);
        let next = l.update(5, d);
        &&& read(c, 17, l, l[0]) && read(c, 18, l, i)
        &&& get_word(c, 19, h, l[0], i, b)
        &&& match c[20].kind {
            Kind::Call(child) => digit_result(fs, child, b),
            _ => false,
        }
        &&& write(c, 21, l, d, next)
        &&& read(c, 22, next, d) && read(c, 23, next, l[2])
        &&& binary_at(c, 24, d, l[2], (d < l[2]) as u64)
        &&& fail_if(fs, c, 25, next, d < l[2])
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// From the first overflow check through the back edge. The value and
/// cursor change only on success, after the pre-multiply bound is checked.
pub open spec fn accumulate(c: Seq<Instruction>, l: Seq<u64>) -> bool {
    let i = l[1];
    let b = l[2];
    let v = l[4];
    let d = l[5];
    let room = (u64::MAX - d) as u64;
    let bound = room / b;
    let full = v as int * b + d;
    let overflow = full > u64::MAX;
    &&& read(c, 30, l, u64::MAX) && read(c, 31, l, d)
    &&& binary_at(c, 32, u64::MAX, d, room) && read(c, 33, l, b)
    &&& binary_at(c, 34, room, b, bound) && read(c, 35, l, v)
    &&& binary_at(c, 36, bound, v, overflow as u64)
    &&& branch(c, 37, overflow, if overflow { 38int } else { 41int })
    &&& if overflow {
        read(c, 38, l, l[3]) && c[39].kind == Kind::Op(23)
    } else {
        let product = (v as int * b) as u64;
        let next = l.update(4, full as u64);
        let cursor = (i + 1) as u64;
        &&& read(c, 41, l, v) && read(c, 42, l, b)
        &&& binary_at(c, 43, v, b, product)
        &&& read(c, 44, l, d) && binary_at(c, 45, product, d, full as u64)
        &&& write(c, 46, l, full as u64, next)
        &&& read(c, 47, next, i) && read(c, 48, next, 1)
        &&& binary_at(c, 49, i, 1, cursor) && cursor == i+1
        &&& write(c, 50, next, cursor, next.update(1, cursor))
        &&& c[51].kind == Kind::End(Some(9))
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> forall |l: Seq<u64>| l.len() == 6 && l[1] < u64::MAX
        && crate::supported_radix(l[2]) && l[5] < l[2] ==> #[trigger] accumulate(c@, l),
))]
fn check_accumulate(c: &[crate::procedure::Instruction]) -> bool {
    use Local::{Get, Push, Set};
    if c.len() != 54
        || !matches!(c[30].kind, Kind::Local(Push(u64::MAX)))
        || !matches!(c[31].kind, Kind::Local(Get(5)))
        || !matches!(c[32].kind, Kind::Op(1))
        || !matches!(c[33].kind, Kind::Local(Get(2)))
        || !matches!(c[34].kind, Kind::Op(3))
        || !matches!(c[35].kind, Kind::Local(Get(4)))
        || !matches!(c[36].kind, Kind::Op(11))
        || !matches!(c[37].kind, Kind::If(41))
        || !matches!(c[38].kind, Kind::Local(Get(3)))
        || !matches!(c[39].kind, Kind::Op(23))
        || !matches!(c[40].kind, Kind::End(None))
        || !matches!(c[41].kind, Kind::Local(Get(4)))
        || !matches!(c[42].kind, Kind::Local(Get(2)))
        || !matches!(c[43].kind, Kind::Op(2))
        || !matches!(c[44].kind, Kind::Local(Get(5)))
        || !matches!(c[45].kind, Kind::Op(0))
        || !matches!(c[46].kind, Kind::Local(Set(4)))
        || !matches!(c[47].kind, Kind::Local(Get(1)))
        || !matches!(c[48].kind, Kind::Local(Push(1)))
        || !matches!(c[49].kind, Kind::Op(0))
        || !matches!(c[50].kind, Kind::Local(Set(1)))
        || !matches!(c[51].kind, Kind::End(Some(9)))
    { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        single_pop();
        assert forall |l: Seq<u64>| l.len() == 6 && l[1] < u64::MAX
            && crate::supported_radix(l[2]) && l[5] < l[2] implies #[trigger] accumulate(c@, l)
        by {
            let i = l[1];
            let b = l[2];
            let v = l[4];
            let d = l[5];
            let room = (u64::MAX - d) as u64;
            let full = v as int * b + d;
            crate::threshold(v, b, d);
            vstd::arithmetic::div_mod::lemma_small_mod(room as nat, 0x10000000000000000nat);
            assert(binary_at(c@, 36, room / b, v, (full > u64::MAX) as u64));
            if full <= u64::MAX {
                vstd::arithmetic::div_mod::lemma_small_mod((v as int * b) as nat, 0x10000000000000000nat);
                vstd::arithmetic::div_mod::lemma_small_mod(full as nat, 0x10000000000000000nat);
                vstd::arithmetic::div_mod::lemma_small_mod((i+1) as nat, 0x10000000000000000nat);
                assert(binary_at(c@, 43, v, b, (v as int * b) as u64));
                assert(binary_at(c@, 45, (v as int * b) as u64, d, full as u64));
            }
        }
    }
    true
}

/// Bind the number loop to the byte decoder and checked accumulation.
/// Check the actual callee once for all byte inputs.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> id < fs@.len() && fs@[id as int].args == 4 && fs@[id as int].slots == 6
        && fs@[id as int].code@.len() == 54
        && number_steps(fs@, id),
))]
pub fn check_number_read(fs: &[Function], id: usize, neg: usize) -> bool {
    use Local::{Get, Set};
    if id >= fs.len() || neg >= id || fs[id].args != 4 || fs[id].slots != 6 { return false; }
    let c = &fs[id].code;
    if c.len() != 54
        || !matches!(c[0].kind, Kind::Local(Get(1)))
        || !matches!(c[1].kind, Kind::Local(Get(0)))
        || !matches!(c[2].kind, Kind::Op(13))
        || !matches!(c[3].kind, Kind::Op(11))
        || !matches!(c[4].kind, Kind::Call(i) if i == neg)
        || !matches!(c[5].kind, Kind::If(9))
        || !matches!(c[6].kind, Kind::Local(Get(3)))
        || !matches!(c[7].kind, Kind::Op(23))
        || !matches!(c[8].kind, Kind::End(None))
        || !matches!(c[9].kind, Kind::Loop)
        || !matches!(c[10].kind, Kind::Local(Get(1)))
        || !matches!(c[11].kind, Kind::Local(Get(0)))
        || !matches!(c[12].kind, Kind::Op(13))
        || !matches!(c[13].kind, Kind::Op(10))
        || !matches!(c[14].kind, Kind::If(17))
        || !matches!(c[15].kind, Kind::Break(52))
        || !matches!(c[16].kind, Kind::End(None))
        || !matches!(c[17].kind, Kind::Local(Get(0)))
        || !matches!(c[18].kind, Kind::Local(Get(1)))
        || !matches!(c[19].kind, Kind::Op(14))
        || !matches!(c[21].kind, Kind::Local(Set(5)))
        || !matches!(c[22].kind, Kind::Local(Get(5)))
        || !matches!(c[23].kind, Kind::Local(Get(2)))
        || !matches!(c[24].kind, Kind::Op(11))
        || !matches!(c[25].kind, Kind::Call(i) if i == neg)
        || !matches!(c[26].kind, Kind::If(30))
        || !matches!(c[27].kind, Kind::Local(Get(3)))
        || !matches!(c[28].kind, Kind::Op(23))
        || !matches!(c[29].kind, Kind::End(None))
        || !matches!(c[52].kind, Kind::Local(Get(4)))
        || !matches!(c[53].kind, Kind::Finish)
    { return false; }
    let Kind::Call(digit) = c[20].kind else { return false; };
    if digit >= id || !check_digits(fs, digit) || !check_accumulate(c)
        || !check_negation(fs, neg, false) || !check_negation(fs, neg, true) { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        single_pop();
        assert forall |h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>|
            number_frame(h, l, s) implies #[trigger] number_read(fs@, id, h, l, s)
        by {
            let i = l[1];
            let n = s.len() as u64;
            assert(length_test(c@, 0, h, l, n, i < n));
            assert(length_test(c@, 10, h, l, n, i == n));
            if i < n {
                let b = s[i as int] as u64;
                let d = crate::ascii_digit(b);
                assert(get_word(c@, 19, h, l[0], i, b));
                assert(digit_result(fs@, digit, b));
                let next = l.update(5, d);
                assert(write(c@, 21, l, d, next));
                assert(fail_if(fs@, c@, 25, next, d < l[2]));
            }
            assert(fail_if(fs@, c@, 4, l, i < n));
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::{NumberError, number_outcome, numeral, digits_in_base, ascii_digit, supported_radix};

/// A certificate for one call of number on a read-only token. Each
/// successful digit advances the cursor, so the suffix bounds recursion.
pub open spec fn number_loop(
    fs: Seq<Function>, id: usize, h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>,
    left: nat, out: Result<u64, NumberError>,
) -> bool
    decreases left,
{
    let i = l[1];
    &&& number_frame(h, l, s) && i + left == s.len()
    &&& number_read(fs, id, h, l, s)
    &&& if left == 0 {
        out == Ok(l[4])
    } else {
        let d = ascii_digit(s[i as int] as u64);
        let next = l.update(5, d);
        let v = l[4] as int * l[2] + d;
        if d >= l[2] {
            out == Err(NumberError::Digit(i as usize))
        } else {
            &&& accumulate(fs[id as int].code@, next)
            &&& if v > u64::MAX {
                out == Err(NumberError::Overflow(i as usize))
            } else {
                number_loop(fs, id, h, next.update(4, v as u64).update(1, (i+1) as u64),
                    s, (left-1) as nat, out)
            }
        }
    }
}

pub open spec fn number_path(
    fs: Seq<Function>, id: usize, h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>,
    out: Result<u64, NumberError>,
) -> bool {
    &&& number_frame(h, l, s) && l[4] == 0
    &&& number_read(fs, id, h, l, s)
    &&& if l[1] == s.len() { out == Err(NumberError::Empty) }
        else { number_loop(fs, id, h, l, s, (s.len()-l[1]) as nat, out) }
}

pub open spec fn number_steps(fs: Seq<Function>, id: usize) -> bool {
    &&& forall |l: Seq<u64>| l.len() == 6 && l[1] < u64::MAX
        && supported_radix(l[2]) && l[5] < l[2]
        ==> #[trigger] accumulate(fs[id as int].code@, l)
    &&& forall |h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>|
        number_frame(h, l, s) ==> #[trigger] number_read(fs, id, h, l, s)
}

proof fn scan_digits(
    fs: Seq<Function>, id: usize, h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>, start: usize,
)
    requires
        number_steps(fs, id), number_frame(h, l, s),
        start < s.len(), start <= l[1],
        digits_in_base(s, start as int, l[1] as int, l[2]),
        numeral(s, start as int, l[1] as int, l[2]) == l[4],
    ensures exists |out: Result<u64, NumberError>|
        #[trigger] number_loop(fs, id, h, l, s, (s.len()-l[1]) as nat, out)
        && number_outcome(s, start, l[2], out),
    decreases s.len() - l[1],
{
    let i = l[1];
    let b = l[2];
    let left = (s.len()-i) as nat;
    assert(number_read(fs, id, h, l, s));
    if i == s.len() {
        assert(number_loop(fs, id, h, l, s, left, Ok(l[4])));
        assert(number_outcome(s, start, b, Ok(l[4])));
    } else {
        let d = ascii_digit(s[i as int] as u64);
        let next = l.update(5, d);
        let v = l[4] as int * b + d;
        if d >= b {
            let bad = Err(NumberError::Digit(i as usize));
            assert(!digits_in_base(s, start as int, s.len() as int, b));
            assert(number_loop(fs, id, h, l, s, left, bad));
            assert(number_outcome(s, start, b, bad));
        } else {
            assert(accumulate(fs[id as int].code@, next));
            assert(digits_in_base(s, start as int, i+1, b));
            assert(numeral(s, start as int, i+1, b) == v);
            if v > u64::MAX {
                let bad = Err(NumberError::Overflow(i as usize));
                crate::numeral_monotone(s, start as int, i+1, s.len() as int, b);
                assert(number_loop(fs, id, h, l, s, left, bad));
                assert(number_outcome(s, start, b, bad));
            } else {
                let after = next.update(4, v as u64).update(1, (i+1) as u64);
                assert(number_frame(h, after, s));
                scan_digits(fs, id, h, after, s, start);
                let out = choose |r: Result<u64, NumberError>|
                    #[trigger] number_loop(fs, id, h, after, s, (s.len()-after[1]) as nat, r)
                    && number_outcome(s, start, after[2], r);
                assert(number_loop(fs, id, h, l, s, left, out));
            }
        }
    }
}

pub proof fn number_execution(
    fs: Seq<Function>, id: usize, h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>,
)
    requires number_steps(fs, id), number_frame(h, l, s), l[4] == 0,
    ensures exists |out: Result<u64, NumberError>|
        #[trigger] number_path(fs, id, h, l, s, out)
        && number_outcome(s, l[1] as usize, l[2], out),
{
    assert(number_read(fs, id, h, l, s));
    if l[1] == s.len() {
        assert(number_path(fs, id, h, l, s, Err(NumberError::Empty)));
        assert(number_outcome(s, l[1] as usize, l[2], Err(NumberError::Empty)));
    } else {
        let start = l[1] as usize;
        scan_digits(fs, id, h, l, s, start);
        let out = choose |r: Result<u64, NumberError>|
            #[trigger] number_loop(fs, id, h, l, s, (s.len()-l[1]) as nat, r)
            && number_outcome(s, start, l[2], r);
        assert(number_path(fs, id, h, l, s, out));
    }
}

/// Use the four arguments read by parse_row and zeroed scratch locals.
/// Arrival at this caller and the VM's call-frame discipline are premises.
pub proof fn selected_number(
    fs: Seq<Function>, caller: usize, pc: usize, id: usize, h: &ReplayHeap, l: Seq<u64>,
    token: u64, s: Seq<u8>,
)
    requires
        selected_field(h, l, token, s), prefix_path(fs, caller, pc, id, h, l, token, s),
        caller < fs.len(), 42 <= pc < fs[caller as int].code@.len(),
        id < caller, fs[id as int].slots == 6, number_steps(fs, id),
    ensures ({
        let args = load_args(fs[caller as int].code@, pc-4, classified(l, token, s), 4);
        let (_, start, base) = crate::operand_prefix(s);
        let local = args + seq![0u64, 0u64];
        exists |out: Result<u64, NumberError>|
            #[trigger] number_path(fs, id, h, local, s, out)
            && number_outcome(s, start, base, out)
    }),
{
    let args = load_args(fs[caller as int].code@, pc-4, classified(l, token, s), 4);
    let (_, start, base) = crate::operand_prefix(s);
    assert(args == seq![token, start as u64, base, l[12]]);
    let local = args + seq![0u64, 0u64];
    assert(start <= s.len() && supported_radix(base));
    assert(number_frame(h, local, s));
    number_execution(fs, id, h, local, s);
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// One witness covers the call and its continuation. Number errors stop
/// here. A returned word is the sole raw operand given to resolution.
pub open spec fn operand_path(
    fs: Seq<Function>, caller: usize, number: usize, start: usize, h: &ReplayHeap,
    l: Seq<u64>, token: u64, s: Seq<u8>, outputs: Seq<u64>, views: Seq<Layout>,
) -> bool {
    let ready = classified(l, token, s);
    let args = load_args(fs[caller as int].code@, start-45, ready, 4);
    let local = args + seq![0u64, 0u64];
    let (edge, pos, base) = crate::operand_prefix(s);
    &&& prefix_path(fs, caller, (start-41) as usize, number, h, l, token, s)
    &&& exists |out: Result<u64, NumberError>| {
        &&& #[trigger] number_path(fs, number, h, local, s, out)
        &&& number_outcome(s, pos, base, out)
        &&& out is Ok ==> resolution(fs, caller, start, h, ready, outputs, views, out.unwrap(), edge)
    }
}

pub open spec fn covered(
    fs: Seq<Function>, caller: usize, number: usize, start: usize, op: u64, slot: u64, edge: bool,
) -> bool {
    &&& forall |h: &ReplayHeap, l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>, raw: u64|
        row_prefix(h, l, outputs, views, edge)
        && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
        ==> #[trigger] resolution(fs, caller, start, h, l, outputs, views, raw, edge)
    &&& forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>, outputs: Seq<u64>, views: Seq<Layout>|
        selected_field(h, l, token, s) && row_storage(h, l, outputs, views)
        && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
        && crate::operand_prefix(s).0 == edge
        ==> #[trigger] operand_path(fs, caller, number, start, h, l, token, s, outputs, views)
}
}

/// Validate the number procedure once, then check all opcode, slot and
/// reference cases on the same decoded program.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> caller < fs@.len() && number < caller
        && 82 < start < fs@[caller as int].code@.len()
        && width_site(fs@, caller, w, width) && guard_site(fs@, caller, start, accepts, neg)
        && (forall |l: Seq<u64>| l.len() == 24 && 1 <= l[6] <= 33
            ==> #[trigger] width_transfer(fs@, caller, w, l))
        && (forall |i: int| 0 <= i < fs@[caller as int].code@.len()
            && #[trigger] fs@[caller as int].code@[i].kind == Kind::Local(Local::Set(7))
            ==> i == w + 2)
        && fs@[caller as int].code@[start-41].kind == Kind::Call(number)
        && (forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>|
            selected_field(h, l, token, s)
            ==> #[trigger] prefix_path(fs@, caller, (start-41) as usize, number, h, l, token, s))
        && (forall |op: u64, slot: u64, edge: bool| 1 <= op <= 33 && slot < 3
            ==> #[trigger] covered(fs@, caller, number, start, op, slot, edge)),
))]
pub fn check_resolution(
    fs: &[Function], caller: usize, width: usize, accepts: usize, neg: usize,
    number: usize, w: usize, start: usize,
) -> bool {
    if number >= caller || !check_number_read(fs, number, neg) { return false; }
    let mut k = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= 198, number < caller, number < fs@.len(), number_steps(fs@, number),
            fs@[number as int].slots == 6,
            k > 0 ==> caller < fs@.len() && 82 < start < fs@[caller as int].code@.len()
                && width_site(fs@, caller, w, width) && guard_site(fs@, caller, start, accepts, neg)
                && (forall |i: int| 0 <= i < fs@[caller as int].code@.len()
                    && #[trigger] fs@[caller as int].code@[i].kind == Kind::Local(Local::Set(7))
                    ==> i == w + 2)
                && fs@[caller as int].code@[start-41].kind == Kind::Call(number)
                && (forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>|
                    selected_field(h, l, token, s)
                    ==> #[trigger] prefix_path(fs@, caller, (start-41) as usize, number, h, l, token, s)),
            forall |l: Seq<u64>| l.len() == 24 && 1 <= l[6] <= 33 && (l[6]-1)*6 < k
                ==> #[trigger] width_transfer(fs@, caller, w, l),
            forall |op: u64, slot: u64, edge: bool| 1 <= op <= 33 && slot < 3
                && (op-1)*6 + slot*2 + (edge as int) < k
                ==> #[trigger] covered(fs@, caller, number, start, op, slot, edge),
        decreases 198 - k,
    ))]
    while k < 198 {
        let op = 1 + k / 6;
        let slot = (k % 6) / 2;
        let edge = k % 2 != 0;
        if !check_slot_path(fs, caller, width, accepts, neg, number, w, start, op, slot, edge) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |h: &ReplayHeap, l: Seq<u64>, token: u64, s: Seq<u8>,
                    outputs: Seq<u64>, views: Seq<Layout>|
                selected_field(h, l, token, s) && row_storage(h, l, outputs, views)
                && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
                && crate::operand_prefix(s).0 == edge
                implies #[trigger] operand_path(fs@, caller, number, start, h, l, token, s, outputs, views)
            by {
                let pc = (start-41) as usize;
                assert(prefix_path(fs@, caller, pc, number, h, l, token, s));
                selected_number(fs@, caller, pc, number, h, l, token, s);
                let ready = classified(l, token, s);
                let args = load_args(fs@[caller as int].code@, start-45, ready, 4);
                let local = args + seq![0u64, 0u64];
                let (_, pos, base) = crate::operand_prefix(s);
                let out = choose |r: Result<u64, NumberError>|
                    #[trigger] number_path(fs@, number, h, local, s, r)
                    && number_outcome(s, pos, base, r);
                if out is Ok {
                    assert(resolution(fs@, caller, start, h, ready, outputs, views, out.unwrap(), edge));
                }
            }
            assert(covered(fs@, caller, number, start, op, slot, edge));
            assert forall |o: u64, t: u64, e: bool| 1 <= o <= 33 && t < 3
                && (o-1)*6 + t*2 + (e as int) < k+1
                implies #[trigger] covered(fs@, caller, number, start, o, t, e)
            by {
                if (o-1)*6 + t*2 + e as int == k {
                    assert(o == op && t == slot && e == edge);
                }
            }
        }
        k += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::business_input::{Scan, field, stop};

/// Receiver order up to the fifth field. The fifth lets parse_row reject
/// an extra argument even if the rest of the line is never tokenized.
pub(crate) open spec fn field_at(s: Seq<u8>, p: int, end: int, k: nat) -> (int, int)
    decreases k,
{
    if k == 0 { field(s, p, end) }
    else { field(s, field_at(s, p, end, (k-1) as nat).1, end) }
}

pub(crate) open spec fn table_item(
    h: &ReplayHeap, table: u64, s: Seq<u8>, p: int, end: int, j: int,
) -> bool {
    let token = h.words()[table as int]@[j];
    let (a, b) = field_at(s, p, end, j as nat);
    &&& table < token && p <= a < b <= end
    &&& token_bytes(h, token, s.subrange(a, b))
}

pub(crate) open spec fn field_table(
    h: &ReplayHeap, src: u64, table: u64, s: Seq<u8>, p: int, end: int, n: nat,
) -> bool {
    &&& token_bytes(h, src, s) && src < table <= usize::MAX && h.handle(table as usize)
    &&& 0 <= p <= end <= s.len() && n <= 5
    &&& h.words()[table as int]@.len() == n
    &&& forall |j: int| #![trigger h.words()[table as int]@[j]]
        0 <= j < n ==> table_item(h, table, s, p, end, j)
}

spec fn arg(x: u64) -> ReplayWord { ReplayWord { value: x, origin: None } }

/// Argument order and results at the actual slice and push sites.
#[verifier::opaque]
spec fn appended_field(
    c: Seq<Instruction>, l: Seq<u64>, h: &ReplayHeap, copy: &ReplayHeap,
    next: &ReplayHeap, token: u64,
) -> bool {
    let count = (l[1] - l[6]) as u64;
    &&& slice_args(c, l)
    &&& crate::procedure::buffer_effect(c[72].kind, seq![], h, copy,
        seq![arg(l[0]), arg(l[6]), arg(count)], crate::procedure::returned(token))
    &&& crate::procedure::buffer_effect(c[73].kind, seq![], copy, next,
        seq![arg(l[4]), arg(token)], Ok(None))
}

spec fn table_exit(c: Seq<Instruction>, l: Seq<u64>, h: &ReplayHeap, n: u64) -> bool {
    &&& read(c, 74, l, l[4]) && c[75].kind == Kind::Op(13)
    &&& crate::procedure::buffer_effect(c[75].kind, seq![], h, h, seq![arg(l[4])],
        crate::procedure::returned(n))
    &&& read(c, 76, l, 5) && binary_at(c, 77, n, 5, (n == 5) as u64)
    &&& branch(c, 78, n == 5, if n == 5 { 79int } else { 81int })
    &&& c[79].kind == Kind::Break(83) && c[81].kind == Kind::End(None)
    &&& c[82].kind == Kind::End(Some(2)) && read(c, 83, l, l[4]) && c[84].kind == Kind::Finish
}

proof fn kept_token(h: &ReplayHeap, copy: &ReplayHeap, next: &ReplayHeap, table: u64,
    t: u64, bytes: Seq<u8>)
    requires token_bytes(h, t, bytes), next.valid(), t != table, table <= usize::MAX,
        copy.words().len() == h.words().len() + 1,
        copy.words()[t as int] == h.words()[t as int],
        next.words().len() == copy.words().len(),
        next.words()[t as int] == copy.words()[t as int],
    ensures token_bytes(next, t, bytes),
{}

proof fn extend_table(
    h: &ReplayHeap, copy: &ReplayHeap, next: &ReplayHeap, l: Seq<u64>,
    s: Seq<u8>, p: int, end: int, n: nat, token: u64, c: Seq<Instruction>,
)
    requires l.len() == 7, field_table(h, l[0], l[4], s, p, end, n), n < 5,
        field_at(s, p, end, n) == (l[6] as int, l[1] as int),
        p <= l[6] < l[1] <= end, copy.valid(), next.valid(),
        appended_field(c, l, h, copy, next, token),
    ensures field_table(next, l[0], l[4], s, p, end, n+1),
{
    reveal(appended_field);
    let src = l[0];
    let table = l[4];
    let a = l[6] as int;
    let b = l[1] as int;
    let count = (b-a) as u64;
    let r = choose |r| #[trigger] crate::procedure::issued(r) == crate::procedure::returned(token)
        && h.slice_effect(copy, src as usize, l[6], count, r);
    assert(r is Ok);
    assert(token == h.words().len());
    assert(h.added(copy, h.words()[src as int]@.subrange(a, b)));
    assert(copy.words()[table as int] == h.words()[table as int]);
    assert(copy.edited(next, table as usize, h.words()[table as int]@.push(token)));
    assert(next.handle(table as usize));
    assert(next.words()[table as int]@.len() == n+1);
    kept_token(h, copy, next, table, src, s);
    assert(token_bytes(next, l[0], s));
    assert(next.words()[token as int] == copy.words()[token as int]);
    assert forall |i: int| 0 <= i < b-a implies
        next.words()[token as int]@[i] == (#[trigger] s.subrange(a, b)[i]) as u64
    by { assert(h.words()[src as int]@[a+i] == s[a+i] as u64); }
    assert(token_bytes(next, token, s.subrange(a, b)));
    assert forall |j: int| #![trigger next.words()[table as int]@[j]]
        0 <= j < n+1 implies table_item(next, table, s, p, end, j) by {
        if j < n {
            let t = h.words()[table as int]@[j];
            let (x, y) = field_at(s, p, end, j as nat);
            assert(table < t && token_bytes(h, t, s.subrange(x, y)));
            kept_token(h, copy, next, table, t, s.subrange(x, y));
            assert(next.words()[table as int]@[j] == t);
        } else {
            assert(next.words()[table as int]@[j] == token);
        }
    }
    assert(field_table(next, src, table, s, p, end, n+1));
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// A cursor can stop without reading a byte at EOF. Otherwise it reads
/// the actual buffer, returns on LF and advances by one on every other byte.
spec fn line_step(
    c: Seq<Instruction>, h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>,
) -> bool {
    let i = l[1];
    let eof = i == s.len();
    &&& length_test(c, 1, h, l, s.len() as u64, eof)
    &&& branch(c, 5, eof, if eof { 6int } else { 8int })
    &&& c[6].kind == Kind::Break(21) && read(c, 21, l, i) && c[22].kind == Kind::Finish
    &&& !eof ==> {
        let b = s[i as int];
        let lf = !crate::business_input::continues(b, Scan::Line);
        &&& read(c, 8, l, l[0]) && read(c, 9, l, i) && get_word(c, 10, h, l[0], i, b as u64)
        &&& read(c, 11, l, 10) && binary_at(c, 12, b as u64, 10, lf as u64)
        &&& branch(c, 13, lf, if lf { 14int } else { 16int }) && c[14].kind == Kind::Break(21)
        &&& !lf ==> advance(c, 16, l) && c[20].kind == Kind::End(Some(0))
    }
}

spec fn advance(c: Seq<Instruction>, pc: int, l: Seq<u64>) -> bool {
    let next = (l[1]+1) as u64;
    &&& read(c, pc, l, l[1]) && read(c, pc+1, l, 1)
    &&& binary_at(c, pc+2, l[1], 1, next) && write(c, pc+3, l, next, l.update(1, next))
}

spec fn line_steps(c: Seq<Instruction>) -> bool {
    &&& c.len() == 23 && c[0].kind == Kind::Loop
    &&& c[1].kind == Kind::Local(Local::Get(1))
    &&& c[2].kind == Kind::Local(Local::Get(0))
    &&& c[3].kind == Kind::Op(13)
    &&& c[4].kind == Kind::Op(10)
    &&& c[5].kind == Kind::If(8)
    &&& c[6].kind == Kind::Break(21)
    &&& c[8].kind == Kind::Local(Local::Get(0))
    &&& c[9].kind == Kind::Local(Local::Get(1))
    &&& c[10].kind == Kind::Op(14)
    &&& c[11].kind == Kind::Local(Local::Push(10))
    &&& c[12].kind == Kind::Op(10)
    &&& c[13].kind == Kind::If(16)
    &&& c[14].kind == Kind::Break(21)
    &&& c[16].kind == Kind::Local(Local::Get(1))
    &&& c[17].kind == Kind::Local(Local::Push(1))
    &&& c[18].kind == Kind::Op(0)
    &&& c[19].kind == Kind::Local(Local::Set(1))
    &&& c[20].kind == Kind::End(Some(0))
    &&& forall |h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>|
        l.len() == 2 && token_bytes(h, l[0], s) && l[1] <= s.len()
        ==> #[trigger] line_step(c, h, l, s)
}

spec fn whitespace(b: u64) -> bool { b == 32 || b == 9 || b == 10 || b == 13 }

spec fn space_value(fs: Seq<Function>, id: usize, b: u64) -> bool {
    frame_result(fs, id, 0, seq![b], seq![], whitespace(b) as u64, PATH_LIMIT as nat)
}

spec fn space_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len() && fs[id as int].args == 1 && fs[id as int].slots == 1
    &&& c.len() == 16 && c[15].kind == Kind::Finish
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Push(32))
    &&& c[2].kind == Kind::Op(10)
    &&& c[3].kind == Kind::Local(Local::Get(0)) && c[4].kind == Kind::Local(Local::Push(9))
    &&& c[5].kind == Kind::Op(10) && c[6].kind == Kind::Op(8)
    &&& c[7].kind == Kind::Local(Local::Get(0)) && c[8].kind == Kind::Local(Local::Push(10))
    &&& c[9].kind == Kind::Op(10) && c[10].kind == Kind::Op(8)
    &&& c[11].kind == Kind::Local(Local::Get(0)) && c[12].kind == Kind::Local(Local::Push(13))
    &&& c[13].kind == Kind::Op(10) && c[14].kind == Kind::Op(8)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> id < fs@.len() && fs@[id as int].args == 2 && fs@[id as int].slots == 2
        && line_steps(fs@[id as int].code@)
        && fs@[id as int].code@[21].kind == Kind::Local(Local::Get(1))
        && fs@[id as int].code@[22].kind == Kind::Finish,
))]
fn check_line(fs: &[Function], id: usize) -> bool {
    use Local::{Get, Push, Set};
    if id >= fs.len() || fs[id].args != 2 || fs[id].slots != 2 { return false; }
    let c = &fs[id].code;
    if c.len() != 23 || !matches!(c[0].kind, Kind::Loop)
        || !matches!(c[1].kind, Kind::Local(Get(1)))
        || !matches!(c[2].kind, Kind::Local(Get(0)))
        || !matches!(c[3].kind, Kind::Op(13))
        || !matches!(c[4].kind, Kind::Op(10))
        || !matches!(c[5].kind, Kind::If(8))
        || !matches!(c[6].kind, Kind::Break(21))
        || !matches!(c[8].kind, Kind::Local(Get(0)))
        || !matches!(c[9].kind, Kind::Local(Get(1)))
        || !matches!(c[10].kind, Kind::Op(14))
        || !matches!(c[11].kind, Kind::Local(Push(10)))
        || !matches!(c[12].kind, Kind::Op(10))
        || !matches!(c[13].kind, Kind::If(16))
        || !matches!(c[14].kind, Kind::Break(21))
        || !matches!(c[16].kind, Kind::Local(Get(1)))
        || !matches!(c[17].kind, Kind::Local(Push(1)))
        || !matches!(c[18].kind, Kind::Op(0))
        || !matches!(c[19].kind, Kind::Local(Set(1)))
        || !matches!(c[20].kind, Kind::End(Some(0)))
        || !matches!(c[21].kind, Kind::Local(Get(1)))
        || !matches!(c[22].kind, Kind::Finish)
    { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        single_pop();
        assert forall |h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>|
            l.len() == 2 && token_bytes(h, l[0], s) && l[1] <= s.len()
            implies #[trigger] line_step(c@, h, l, s)
        by {
            let i = l[1];
            if i < s.len() {
                assert(get_word(c@, 10, h, l[0], i, s[i as int] as u64));
                assert(advance(c@, 16, l));
            }
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> space_code(fs@, id),
        ok ==> forall |b: u64| b < 256 ==> #[trigger] space_value(fs@, id, b),
))]
fn check_space(fs: &[Function], id: usize) -> bool {
    use Local::{Get, Push};
    if id >= fs.len() || fs[id].args != 1 || fs[id].slots != 1 { return false; }
    let c = &fs[id].code;
    if c.len() != 16 || !matches!(c[15].kind, Kind::Finish)
        || !matches!(c[0].kind, Kind::Local(Get(0)))
        || !matches!(c[1].kind, Kind::Local(Push(32)))
        || !matches!(c[2].kind, Kind::Op(10))
        || !matches!(c[3].kind, Kind::Local(Get(0)))
        || !matches!(c[4].kind, Kind::Local(Push(9)))
        || !matches!(c[5].kind, Kind::Op(10)) || !matches!(c[6].kind, Kind::Op(8))
        || !matches!(c[7].kind, Kind::Local(Get(0)))
        || !matches!(c[8].kind, Kind::Local(Push(10)))
        || !matches!(c[9].kind, Kind::Op(10)) || !matches!(c[10].kind, Kind::Op(8))
        || !matches!(c[11].kind, Kind::Local(Get(0)))
        || !matches!(c[12].kind, Kind::Local(Push(13)))
        || !matches!(c[13].kind, Kind::Op(10)) || !matches!(c[14].kind, Kind::Op(8))
    { return false; }
    let mut b = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant b <= 256, forall |x: u64| x < b ==> #[trigger] space_value(fs@, id, x),
        decreases 256 - b,
    ))]
    while b < 256 {
        let input = [known(b)];
        let Some(d) = run(fs, id, 0, &input, Vec::new(), PATH_LIMIT) else { return false; };
        if d.symbolic || d.bits != matches!(b, 32 | 9 | 10 | 13) as u64 { return false; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(frame_result(fs@, id, 0, values(input@, 64), values(seq![], 64),
                d.at(64), PATH_LIMIT as nat));
            assert(ext_equal(values(input@, 64), seq![b]));
            assert(ext_equal(values(seq![], 64), seq![]));
            assert(space_value(fs@, id, b));
        }
        b += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn read_test(c: Seq<Instruction>, pc: int, h: &ReplayHeap, l: Seq<u64>,
    b: u64, done: bool, exit: usize) -> bool {
    &&& read(c, pc, l, l[1]) && read(c, pc+1, l, l[2])
    &&& binary_at(c, pc+2, l[1], l[2], done as u64)
    &&& branch(c, pc+3, done, if done { pc+4 } else { pc+6 })
    &&& c[pc+4].kind == Kind::Break(exit)
    &&& !done ==> {
        &&& read(c, pc+6, l, l[0]) && read(c, pc+7, l, l[1])
        &&& get_word(c, pc+8, h, l[0], l[1], b)
        &&& write(c, pc+9, l, b, l.update(5, b))
    }
}

spec fn comment(c: Seq<Instruction>, pc: int, l: Seq<u64>, b: u64) -> bool {
    let hash = (b == 35) as u64;
    &&& read(c, pc, l, b) && read(c, pc+1, l, 35)
    &&& binary_at(c, pc+2, b, 35, hash) && read(c, pc+3, l, 1)
    &&& binary_at(c, pc+4, hash, 1, hash)
}

spec fn blank_test(fs: Seq<Function>, c: Seq<Instruction>, pc: int, l: Seq<u64>, b: u64) -> bool {
    &&& read(c, pc, l, b)
    &&& match c[pc+1].kind {
        Kind::Call(child) => space_value(fs, child, b),
        _ => false,
    }
    &&& read(c, pc+2, l, b) && read(c, pc+3, l, 12)
    &&& binary_at(c, pc+4, b, 12, (b == 12) as u64)
    &&& binary_at(c, pc+5, whitespace(b) as u64, (b == 12) as u64,
        (whitespace(b) || b == 12) as u64)
}

spec fn scan_frame(h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>) -> bool {
    &&& l.len() == 7 && token_bytes(h, l[0], s) && l[1] <= l[2] <= s.len() && l[3] == 1
}

spec fn scan_test(fs: Seq<Function>, id: usize, h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>) -> bool {
    let c = fs[id as int].code@;
    let i = l[1];
    let done = i == l[2];
    let b = if done { 0u64 } else { s[i as int] as u64 };
    let hash = b == 35;
    let blank = whitespace(b) || b == 12;
    let after = l.update(5, b);
    &&& read_test(c, 3, h, l, b, done, 83) && read_test(c, 36, h, l, b, done, 66)
    &&& !done ==> {
        &&& comment(c, 13, after, b) && branch(c, 18, hash, if hash { 19int } else { 21int })
        &&& c[19].kind == Kind::Break(83)
        &&& blank_test(fs, c, 21, after, b)
        &&& branch(c, 27, blank, if blank { 28int } else { 33int })
        &&& advance(c, 28, after) && c[32].kind == Kind::Else(82)
        &&& read(c, 33, after, i) && write(c, 34, after, i, after.update(6, i))
        &&& c[35].kind == Kind::Loop && blank_test(fs, c, 46, after, b)
        &&& comment(c, 52, after, b)
        &&& binary_at(c, 57, blank as u64, hash as u64, (blank || hash) as u64)
        &&& branch(c, 58, blank || hash, if blank || hash { 59int } else { 61int })
        &&& c[59].kind == Kind::Break(66) && advance(c, 61, after)
        &&& c[65].kind == Kind::End(Some(35))
    }
}

spec fn scan_steps(fs: Seq<Function>, id: usize) -> bool {
    &&& id < fs.len() && fs[id as int].args == 4 && fs[id as int].slots == 7
    &&& fs[id as int].code@.len() == 85
    &&& fs[id as int].code@[3].kind == Kind::Local(Local::Get(1))
    &&& fs[id as int].code@[4].kind == Kind::Local(Local::Get(2))
    &&& fs[id as int].code@[5].kind == Kind::Op(10)
    &&& fs[id as int].code@[6].kind == Kind::If(9)
    &&& fs[id as int].code@[7].kind == Kind::Break(83)
    &&& fs[id as int].code@[9].kind == Kind::Local(Local::Get(0))
    &&& fs[id as int].code@[10].kind == Kind::Local(Local::Get(1))
    &&& fs[id as int].code@[11].kind == Kind::Op(14)
    &&& fs[id as int].code@[12].kind == Kind::Local(Local::Set(5))
    &&& fs[id as int].code@[13].kind == Kind::Local(Local::Get(5))
    &&& fs[id as int].code@[14].kind == Kind::Local(Local::Push(35))
    &&& fs[id as int].code@[15].kind == Kind::Op(10)
    &&& fs[id as int].code@[16].kind == Kind::Local(Local::Get(3))
    &&& fs[id as int].code@[17].kind == Kind::Op(7)
    &&& fs[id as int].code@[18].kind == Kind::If(21)
    &&& fs[id as int].code@[19].kind == Kind::Break(83)
    &&& fs[id as int].code@[21].kind == Kind::Local(Local::Get(5))
    &&& match fs[id as int].code@[22].kind {
        Kind::Call(child) => child < id && space_code(fs, child),
        _ => false,
    }
    &&& fs[id as int].code@[23].kind == Kind::Local(Local::Get(5))
    &&& fs[id as int].code@[24].kind == Kind::Local(Local::Push(12))
    &&& fs[id as int].code@[25].kind == Kind::Op(10)
    &&& fs[id as int].code@[26].kind == Kind::Op(8)
    &&& fs[id as int].code@[27].kind == Kind::If(33)
    &&& fs[id as int].code@[28].kind == Kind::Local(Local::Get(1))
    &&& fs[id as int].code@[29].kind == Kind::Local(Local::Push(1))
    &&& fs[id as int].code@[30].kind == Kind::Op(0)
    &&& fs[id as int].code@[31].kind == Kind::Local(Local::Set(1))
    &&& fs[id as int].code@[32].kind == Kind::Else(82)
    &&& fs[id as int].code@[33].kind == Kind::Local(Local::Get(1))
    &&& fs[id as int].code@[34].kind == Kind::Local(Local::Set(6))
    &&& fs[id as int].code@[35].kind == Kind::Loop
    &&& fs[id as int].code@[36].kind == Kind::Local(Local::Get(1))
    &&& fs[id as int].code@[37].kind == Kind::Local(Local::Get(2))
    &&& fs[id as int].code@[38].kind == Kind::Op(10)
    &&& fs[id as int].code@[39].kind == Kind::If(42)
    &&& fs[id as int].code@[40].kind == Kind::Break(66)
    &&& fs[id as int].code@[42].kind == Kind::Local(Local::Get(0))
    &&& fs[id as int].code@[43].kind == Kind::Local(Local::Get(1))
    &&& fs[id as int].code@[44].kind == Kind::Op(14)
    &&& fs[id as int].code@[45].kind == Kind::Local(Local::Set(5))
    &&& fs[id as int].code@[46].kind == Kind::Local(Local::Get(5))
    &&& fs[id as int].code@[47].kind == fs[id as int].code@[22].kind
    &&& fs[id as int].code@[48].kind == Kind::Local(Local::Get(5))
    &&& fs[id as int].code@[49].kind == Kind::Local(Local::Push(12))
    &&& fs[id as int].code@[50].kind == Kind::Op(10)
    &&& fs[id as int].code@[51].kind == Kind::Op(8)
    &&& fs[id as int].code@[52].kind == Kind::Local(Local::Get(5))
    &&& fs[id as int].code@[53].kind == Kind::Local(Local::Push(35))
    &&& fs[id as int].code@[54].kind == Kind::Op(10)
    &&& fs[id as int].code@[55].kind == Kind::Local(Local::Get(3))
    &&& fs[id as int].code@[56].kind == Kind::Op(7)
    &&& fs[id as int].code@[57].kind == Kind::Op(8)
    &&& fs[id as int].code@[58].kind == Kind::If(61)
    &&& fs[id as int].code@[59].kind == Kind::Break(66)
    &&& fs[id as int].code@[61].kind == Kind::Local(Local::Get(1))
    &&& fs[id as int].code@[62].kind == Kind::Local(Local::Push(1))
    &&& fs[id as int].code@[63].kind == Kind::Op(0)
    &&& fs[id as int].code@[64].kind == Kind::Local(Local::Set(1))
    &&& fs[id as int].code@[65].kind == Kind::End(Some(35))
    &&& forall |h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>|
        scan_frame(h, l, s) ==> #[trigger] scan_test(fs, id, h, l, s)
}

proof fn mask_facts(b: u64)
    ensures ((b == 35) as u64 & 1u64) == (b == 35) as u64,
        (whitespace(b) as u64 | (b == 12) as u64) == (whitespace(b) || b == 12) as u64,
        ((whitespace(b) || b == 12) as u64 | (b == 35) as u64)
            == (whitespace(b) || b == 12 || b == 35) as u64,
{
    assert((0u64 & 1u64) == 0u64 && (1u64 & 1u64) == 1u64
        && (0u64 | 0u64) == 0u64 && (0u64 | 1u64) == 1u64
        && (1u64 | 0u64) == 1u64 && (1u64 | 1u64) == 1u64) by (compute);
    if whitespace(b) {} else if b == 12 {} else if b == 35 {}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> scan_steps(fs@, id)))]
fn check_scans(fs: &[Function], id: usize) -> bool {
    use Local::{Get, Push, Set};
    if id >= fs.len() || fs[id].args != 4 || fs[id].slots != 7 { return false; }
    let c = &fs[id].code;
    if c.len() != 85 { return false; }
    let Kind::Call(space) = c[22].kind else { return false; };
    if space >= id || !check_space(fs, space)
        || !matches!(c[3].kind, Kind::Local(Get(1)))
        || !matches!(c[4].kind, Kind::Local(Get(2)))
        || !matches!(c[5].kind, Kind::Op(10))
        || !matches!(c[6].kind, Kind::If(9))
        || !matches!(c[7].kind, Kind::Break(83))
        || !matches!(c[8].kind, Kind::End(None))
        || !matches!(c[9].kind, Kind::Local(Get(0)))
        || !matches!(c[10].kind, Kind::Local(Get(1)))
        || !matches!(c[11].kind, Kind::Op(14))
        || !matches!(c[12].kind, Kind::Local(Set(5)))
        || !matches!(c[13].kind, Kind::Local(Get(5)))
        || !matches!(c[14].kind, Kind::Local(Push(35)))
        || !matches!(c[15].kind, Kind::Op(10))
        || !matches!(c[16].kind, Kind::Local(Get(3)))
        || !matches!(c[17].kind, Kind::Op(7))
        || !matches!(c[18].kind, Kind::If(21))
        || !matches!(c[19].kind, Kind::Break(83))
        || !matches!(c[20].kind, Kind::End(None))
        || !matches!(c[21].kind, Kind::Local(Get(5)))
        || !matches!(c[23].kind, Kind::Local(Get(5)))
        || !matches!(c[24].kind, Kind::Local(Push(12)))
        || !matches!(c[25].kind, Kind::Op(10))
        || !matches!(c[26].kind, Kind::Op(8))
        || !matches!(c[27].kind, Kind::If(33))
        || !matches!(c[28].kind, Kind::Local(Get(1)))
        || !matches!(c[29].kind, Kind::Local(Push(1)))
        || !matches!(c[30].kind, Kind::Op(0))
        || !matches!(c[31].kind, Kind::Local(Set(1)))
        || !matches!(c[32].kind, Kind::Else(82))
        || !matches!(c[33].kind, Kind::Local(Get(1)))
        || !matches!(c[34].kind, Kind::Local(Set(6)))
        || !matches!(c[35].kind, Kind::Loop)
        || !matches!(c[36].kind, Kind::Local(Get(1)))
        || !matches!(c[37].kind, Kind::Local(Get(2)))
        || !matches!(c[38].kind, Kind::Op(10))
        || !matches!(c[39].kind, Kind::If(42))
        || !matches!(c[40].kind, Kind::Break(66))
        || !matches!(c[41].kind, Kind::End(None))
        || !matches!(c[42].kind, Kind::Local(Get(0)))
        || !matches!(c[43].kind, Kind::Local(Get(1)))
        || !matches!(c[44].kind, Kind::Op(14))
        || !matches!(c[45].kind, Kind::Local(Set(5)))
        || !matches!(c[46].kind, Kind::Local(Get(5)))
        || !matches!(c[47].kind, Kind::Call(k) if k == space)
        || !matches!(c[48].kind, Kind::Local(Get(5)))
        || !matches!(c[49].kind, Kind::Local(Push(12)))
        || !matches!(c[50].kind, Kind::Op(10))
        || !matches!(c[51].kind, Kind::Op(8))
        || !matches!(c[52].kind, Kind::Local(Get(5)))
        || !matches!(c[53].kind, Kind::Local(Push(35)))
        || !matches!(c[54].kind, Kind::Op(10))
        || !matches!(c[55].kind, Kind::Local(Get(3)))
        || !matches!(c[56].kind, Kind::Op(7))
        || !matches!(c[57].kind, Kind::Op(8))
        || !matches!(c[58].kind, Kind::If(61))
        || !matches!(c[59].kind, Kind::Break(66))
        || !matches!(c[60].kind, Kind::End(None))
        || !matches!(c[61].kind, Kind::Local(Get(1)))
        || !matches!(c[62].kind, Kind::Local(Push(1)))
        || !matches!(c[63].kind, Kind::Op(0))
        || !matches!(c[64].kind, Kind::Local(Set(1)))
        || !matches!(c[65].kind, Kind::End(Some(35)))
    { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        single_pop();
        assert forall |h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>|
            scan_frame(h, l, s) implies #[trigger] scan_test(fs@, id, h, l, s)
        by {
            let i = l[1];
            let done = i == l[2];
            let b = if done { 0u64 } else { s[i as int] as u64 };
            let after = l.update(5, b);
            if !done {
                assert(get_word(c@, 11, h, l[0], i, b));
                assert(get_word(c@, 44, h, l[0], i, b));
                assert(write(c@, 12, l, b, after) && write(c@, 45, l, b, after));
                mask_facts(b);
                assert(space_value(fs@, space, b));
                assert(comment(c@, 13, after, b) && comment(c@, 52, after, b));
                assert(blank_test(fs@, c@, 21, after, b) && blank_test(fs@, c@, 46, after, b));
                assert(advance(c@, 28, after) && advance(c@, 61, after));
            }
            assert(read_test(c@, 3, h, l, b, done, 83));
            assert(read_test(c@, 36, h, l, b, done, 66));
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn extent(s: Seq<u8>, p: int, end: int, mode: Scan)
    requires 0 <= p <= end <= s.len(),
    ensures ({
        let q = stop(s, p, end, mode);
        &&& p <= q <= end
        &&& q < end ==> !crate::business_input::continues(s[q], mode)
        &&& forall |i: int| p <= i < q ==> crate::business_input::continues(#[trigger] s[i], mode)
    }),
    decreases end-p,
{
    if p < end && crate::business_input::continues(s[p], mode) {
        extent(s, p+1, end, mode);
    }
}

/// The decoded loop reads exactly the receiver's line, including its
/// terminating LF when present. The first EOF test entails no byte read.
spec fn line_run(c: Seq<Instruction>, h: &ReplayHeap, src: u64, s: Seq<u8>, p: int, lf: int) -> bool {
    &&& p <= lf <= s.len()
    &&& forall |i:int| p <= i <= lf ==> {
        &&& line_step(c, h, seq![src, i as u64], s)
        &&& (i == s.len() || (#[trigger] s[i]) == 10) == (i == lf)
    }
}

proof fn scan_line(c: Seq<Instruction>, h: &ReplayHeap, src: u64, s: Seq<u8>, p: int)
    requires token_bytes(h, src, s), 0 <= p <= s.len(), line_steps(c),
    ensures line_run(c, h, src, s, p, stop(s, p, s.len() as int, Scan::Line)),
{
    extent(s, p, s.len() as int, Scan::Line);
    let lf = stop(s, p, s.len() as int, Scan::Line);
    assert forall |i:int| p <= i <= lf implies {
        &&& line_step(c, h, seq![src, i as u64], s)
        &&& (i == s.len() || (#[trigger] s[i]) == 10) == (i == lf)
    } by {
        assert(seq![src, i as u64][1] == i);
        assert(line_step(c, h, seq![src, i as u64], s));
    }
}

spec fn separator(s: Seq<u8>, i: int) -> bool {
    whitespace(s[i] as u64) || s[i] == 12
}

/// Outer loop tests the comment before the space call. Inner loop
/// combines the two predicates. Both stop before dereferencing lf.
spec fn field_run(s: Seq<u8>, p: int, lf: int, cursor: int, end: int, a: int, b: int) -> bool {
    &&& p <= cursor <= a <= b <= end <= lf <= s.len()
    &&& forall |i:int| cursor <= i <= a ==> {
        &&& (i == lf || (#[trigger] s[i]) == 35) == (i == end)
        &&& i < end ==> separator(s, i) == (i < a)
    }
    &&& (a == b) == (a == end)
    &&& a < b ==> forall |i:int| a <= i <= b ==>
        (i == lf || (#[trigger] s[i]) == 35 || separator(s, i)) == (i == b)
}

proof fn scan_field(s: Seq<u8>, p: int, cursor: int, lf: int, end: int)
    requires 0 <= p <= cursor <= end, p <= s.len(),
        lf == stop(s, p, s.len() as int, Scan::Line), end == stop(s, p, lf, Scan::Content),
    ensures field_run(s, p, lf, cursor, end, field(s, cursor, end).0, field(s, cursor, end).1),
{
    extent(s, p, s.len() as int, Scan::Line);
    extent(s, p, lf, Scan::Content);
    let (a, b) = field(s, cursor, end);
    extent(s, cursor, end, Scan::Blank);
    extent(s, a, end, Scan::Word);
    assert forall |i:int| cursor <= i <= a implies {
        &&& (i == lf || (#[trigger] s[i]) == 35) == (i == end)
        &&& i < end ==> separator(s, i) == (i < a)
    } by { if i < end { assert(s[i] != 10); } }
    if a < end {
        assert(crate::business_input::continues(s[a], Scan::Word));
        assert(a < b);
    }
    assert forall |i:int| a <= i <= b implies
        (i == lf || (#[trigger] s[i]) == 35 || separator(s, i)) == (i == b)
    by { if i < end { assert(s[i] != 10); } }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Observations at the two scan loops. These are the VM stop conditions,
/// independent of the receiver's recursive field specification.
spec fn stops_at(s: Seq<u8>, i: int, lf: int) -> bool {
    i == lf || s[i] == 35
}

spec fn observed(s: Seq<u8>, i: int, lf: int, start: int, last: int) -> bool {
    &&& 0 <= i <= start <= last <= lf <= s.len()
    &&& forall |j: int| i <= j < start ==> j < lf && (#[trigger] s[j]) != 35 && separator(s, j)
    &&& if start == last { stops_at(s, start, lf) }
        else {
            &&& forall |j: int| start <= j < last ==> j < lf && (#[trigger] s[j]) != 35 && !separator(s, j)
            &&& stops_at(s, last, lf) || separator(s, last)
        }
}

proof fn same_range(s: Seq<u8>, p: int, cursor: int, lf: int, end: int, start: int, last: int)
    requires 0 <= p <= cursor <= end, p <= s.len(),
        lf == stop(s, p, s.len() as int, Scan::Line), end == stop(s, p, lf, Scan::Content),
        observed(s, cursor, lf, start, last),
    ensures (start, last) == field(s, cursor, end), last <= end,
{
    scan_field(s, p, cursor, lf, end);
    let (a, b) = field(s, cursor, end);
    if start < a {
        assert(s[start] != 35 && separator(s, start));
    }
    if a < start {
        assert(s[a] != 35);
        assert(separator(s, a));
    }
    assert(a == start);
    if b < last {
        assert(s[b] != 35);
        assert(!separator(s, b));
    }
    if last < b {
        assert(s[last] != 35 && !separator(s, last));
    }
}

spec fn table_sites(c: Seq<Instruction>) -> bool {
    &&& c[0].kind == Kind::Op(12) && c[2].kind == Kind::Loop
    &&& c[1].kind == Kind::Local(Local::Set(4))
    &&& c[66].kind == Kind::Local(Local::Get(4)) && c[67].kind == Kind::Local(Local::Get(0))
    &&& c[68].kind == Kind::Local(Local::Get(6)) && c[69].kind == Kind::Local(Local::Get(1))
    &&& c[70].kind == Kind::Local(Local::Get(6)) && c[71].kind == Kind::Op(1)
    &&& c[72].kind == Kind::Op(19) && c[73].kind == Kind::Op(16)
    &&& c[74].kind == Kind::Local(Local::Get(4))
    &&& c[75].kind == Kind::Op(13)
    &&& c[76].kind == Kind::Local(Local::Push(5))
    &&& c[77].kind == Kind::Op(10)
    &&& c[78].kind == Kind::If(81)
    &&& c[79].kind == Kind::Break(83)
    &&& c[80].kind == Kind::End(None) && c[81].kind == Kind::End(None)
    &&& c[82].kind == Kind::End(Some(2))
    &&& c[83].kind == Kind::Local(Local::Get(4)) && c[84].kind == Kind::Finish
    &&& forall |l: Seq<u64>, t: u64| l.len() == 7 ==> #[trigger] write(c, 1, l, t, l.update(4, t))
    &&& forall |l: Seq<u64>, h: &ReplayHeap, n: u64|
        l.len() == 7 && l[4] <= usize::MAX && h.handle(l[4] as usize)
        && h.words()[l[4] as int]@.len() == n ==> #[trigger] table_exit(c, l, h, n)
    &&& forall |l: Seq<u64>| l.len() == 7 && l[6] < l[1] ==> #[trigger] slice_args(c, l)
}

spec fn slice_args(c: Seq<Instruction>, l: Seq<u64>) -> bool {
    &&& read(c, 66, l, l[4]) && read(c, 67, l, l[0]) && read(c, 68, l, l[6])
    &&& read(c, 69, l, l[1]) && read(c, 70, l, l[6])
    &&& binary_at(c, 71, l[1], l[6], (l[1]-l[6]) as u64)
    &&& c[72].kind == Kind::Op(19) && c[73].kind == Kind::Op(16)
}

pub closed spec fn line_limit(s: Seq<u8>, p: int) -> int {
    stop(s, p, s.len() as int, Scan::Line)
}

pub closed spec fn leading_end(s: Seq<u8>, p: int) -> int {
    stop(s, p, line_limit(s, p), Scan::Blank)
}

spec fn content_limit(s: Seq<u8>, p: int) -> int {
    stop(s, p, line_limit(s, p), Scan::Content)
}

spec fn cursor_at(p: int, log: Seq<Seq<u64>>, n: nat) -> int {
    if n == 0 { p } else { log[n-1][1] as int }
}

}

#[cfg(verus_keep_ghost)]
verus! {
spec fn dispatch(c: Seq<Instruction>, l: Seq<u64>, lf: u64, t: u64, has_fields: bool,
    line: usize, fields: usize, row: usize) -> bool {
    let a = l.update(5, lf);
    let b = a.update(6, t);
    &&& read(c, 17, l, l[0]) && read(c, 18, l, l[3]) && c[19].kind == Kind::Call(line)
    &&& c[17].kind == Kind::Local(Local::Get(0)) && c[18].kind == Kind::Local(Local::Get(3))
    &&& write(c, 20, l, lf, a)
    &&& c[20].kind == Kind::Local(Local::Set(5))
    &&& c[21].kind == Kind::Local(Local::Get(0))
    &&& c[22].kind == Kind::Local(Local::Get(3))
    &&& c[23].kind == Kind::Local(Local::Get(5))
    &&& c[24].kind == Kind::Local(Local::Push(1))
    &&& read(c, 21, a, l[0]) && read(c, 22, a, l[3]) && read(c, 23, a, lf)
    &&& read(c, 24, a, 1) && c[25].kind == Kind::Call(fields) && write(c, 26, a, t, b)
    &&& read(c, 27, b, t) && c[28].kind == Kind::Op(13)
    &&& c[26].kind == Kind::Local(Local::Set(6)) && c[27].kind == Kind::Local(Local::Get(6))
    &&& branch(c, 29, has_fields, if has_fields { 30int } else { 38int })
    &&& has_fields ==> {
        &&& read(c, 30, b, t) && read(c, 31, b, l[2]) && read(c, 32, b, l[1])
        &&& read(c, 33, b, l[7]) && read(c, 34, b, l[4]) && c[35].kind == Kind::Call(row)
    }
}

pub closed spec fn field_sites(fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize)
    -> bool {
    &&& parse < fs.len() && line < parse && fields < parse && row < parse
    &&& fs[parse as int].args == 2 && fs[parse as int].slots == 8
    &&& fs[parse as int].code@.len() > 38 && fs[row as int].args == 5
    &&& line_steps(fs[line as int].code@) && scan_steps(fs, fields)
    &&& fs[line as int].args == 2 && fs[line as int].slots == 2
    &&& fs[line as int].code@[21].kind == Kind::Local(Local::Get(1))
    &&& fs[line as int].code@[22].kind == Kind::Finish
    &&& table_sites(fs[fields as int].code@)
    &&& forall |l: Seq<u64>, lf: u64, t: u64, more: bool| l.len() == 8
        ==> #[trigger] dispatch(fs[parse as int].code@, l, lf, t, more, line, fields, row)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> table_sites(c@)))]
fn check_table(c: &[crate::procedure::Instruction]) -> bool {
    use Local::{Get, Push, Set};
    if c.len() != 85
        || !matches!(c[0].kind, Kind::Op(12))
        || !matches!(c[1].kind, Kind::Local(Set(4)))
        || !matches!(c[2].kind, Kind::Loop)
        || !matches!(c[66].kind, Kind::Local(Get(4)))
        || !matches!(c[67].kind, Kind::Local(Get(0)))
        || !matches!(c[68].kind, Kind::Local(Get(6)))
        || !matches!(c[69].kind, Kind::Local(Get(1)))
        || !matches!(c[70].kind, Kind::Local(Get(6)))
        || !matches!(c[71].kind, Kind::Op(1))
        || !matches!(c[72].kind, Kind::Op(19))
        || !matches!(c[73].kind, Kind::Op(16))
        || !matches!(c[74].kind, Kind::Local(Get(4)))
        || !matches!(c[75].kind, Kind::Op(13))
        || !matches!(c[76].kind, Kind::Local(Push(5)))
        || !matches!(c[77].kind, Kind::Op(10))
        || !matches!(c[78].kind, Kind::If(81))
        || !matches!(c[79].kind, Kind::Break(83))
        || !matches!(c[80].kind, Kind::End(None))
        || !matches!(c[81].kind, Kind::End(None))
        || !matches!(c[82].kind, Kind::End(Some(2)))
        || !matches!(c[83].kind, Kind::Local(Get(4)))
        || !matches!(c[84].kind, Kind::Finish)
    { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        single_pop();
        assert forall |l: Seq<u64>, h: &ReplayHeap, n: u64|
            l.len() == 7 && l[4] <= usize::MAX && h.handle(l[4] as usize)
            && h.words()[l[4] as int]@.len() == n implies #[trigger] table_exit(c@, l, h, n)
        by {
            assert(crate::procedure::buffer_effect(c@[75].kind, seq![], h, h, seq![arg(l[4])],
                crate::procedure::returned(n)));
        }
        assert forall |l: Seq<u64>| l.len() == 7 && l[6] < l[1] implies #[trigger] slice_args(c@, l)
        by { assert(binary_at(c@, 71, l[1], l[6], (l[1]-l[6]) as u64)); }
    }
    true
}

/// Bind ordinary source parsing (comments enabled) to the two scanners
/// and the same row function that consumes their output.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> field_sites(fs@, parse, line, fields, row),
))]
pub fn check_fields(fs: &[Function], parse: usize, line: usize, fields: usize, row: usize) -> bool {
    use Local::{Get, Push, Set};
    if parse >= fs.len() || line >= parse || fields >= parse || row >= parse
        || fs[parse].args != 2 || fs[parse].slots != 8 || fs[row].args != 5
        || !check_line(fs, line) || !check_scans(fs, fields) || !check_table(&fs[fields].code)
    { return false; }
    let c = &fs[parse].code;
    if c.len() <= 38
        || !matches!(c[17].kind, Kind::Local(Get(0)))
        || !matches!(c[18].kind, Kind::Local(Get(3)))
        || !matches!(c[19].kind, Kind::Call(k) if k == line)
        || !matches!(c[20].kind, Kind::Local(Set(5)))
        || !matches!(c[21].kind, Kind::Local(Get(0)))
        || !matches!(c[22].kind, Kind::Local(Get(3)))
        || !matches!(c[23].kind, Kind::Local(Get(5)))
        || !matches!(c[24].kind, Kind::Local(Push(1)))
        || !matches!(c[25].kind, Kind::Call(k) if k == fields)
        || !matches!(c[26].kind, Kind::Local(Set(6)))
        || !matches!(c[27].kind, Kind::Local(Get(6)))
        || !matches!(c[28].kind, Kind::Op(13))
        || !matches!(c[29].kind, Kind::If(38))
        || !matches!(c[30].kind, Kind::Local(Get(6)))
        || !matches!(c[31].kind, Kind::Local(Get(2)))
        || !matches!(c[32].kind, Kind::Local(Get(1)))
        || !matches!(c[33].kind, Kind::Local(Get(7)))
        || !matches!(c[34].kind, Kind::Local(Get(4)))
        || !matches!(c[35].kind, Kind::Call(k) if k == row)
    { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        single_pop();
        assert forall |l: Seq<u64>, lf: u64, t: u64, more: bool| l.len() == 8
            implies #[trigger] dispatch(c@, l, lf, t, more, line, fields, row)
        by {
            let a = l.update(5, lf);
            assert(write(c@, 20, l, lf, a));
            assert(write(c@, 26, a, t, a.update(6, t)));
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn source_field(s: Seq<u8>, p: int, index: nat) -> Seq<u8> {
    let (a, b) = field_at(s, p, content_limit(s, p), index);
    s.subrange(a, b)
}

pub proof fn source_fields(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize, frame: Seq<u64>,
    s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap, run: FieldTrace,
)
    requires field_sites(fs, parse, line, fields, row),
        front_execution(fs, line, fields, s, p, src, t, before, run),
        frame.len() == 8, frame[0] == src, frame[3] == p,
    ensures t == before.words().len(), scan_cost(s, p, before, run),
        run.exit_slots().len() == 7, run.exit_slots()[4] == t, ({
        let h = run.heap.last();
        &&& run.log.len() <= 5 && h.valid() && t <= usize::MAX && h.handle(t as usize)
        &&& h.words()[t as int]@.len() == run.log.len()
        &&& forall |j: nat| j < run.log.len() ==> {
            let word = #[trigger] source_field(s, p, j);
            &&& word.len() > 0 && t < h.words()[t as int]@[j as int]
            &&& token_bytes(&h, h.words()[t as int]@[j as int], word)
        }
        &&& run.log.len() < 5 ==> source_field(s, p, run.log.len()).len() == 0
    }),
{
    let c = fs[fields as int].code@;
    let lf = line_limit(s, p);
    let end = content_limit(s, p);
    let n = run.log.len();
    scan_line(fs[line as int].code@, before, src, s, p);
    run.line.finish(fs, parse, line, fields, row, before, s, src, p, run.line_visits, run.stop);
    assert(run.stop == lf);
    walk_prefix(fs, fields, s, p, src, t, before, run, n);
    close_scan(fs, fields, s, p, src, t, before, run);
    let finish = run.finish();
    let h = run.heap.last();
    assert(field_table(&h, src, t, s, p, end, n));
    assert(dispatch(fs[parse as int].code@, frame, lf as u64, t, n != 0, line, fields, row));
    assert(crate::procedure::buffer_effect(fs[parse as int].code@[28].kind, seq![], &h, &h,
        seq![arg(t)], crate::procedure::returned(n as u64)));
    if n < 5 {
        let cursor = cursor_at(p, run.log, n);
        same_range(s, p, cursor, lf, end, finish, finish);
        assert(field_at(s, p, end, n) == (finish, finish));
    }
    assert forall |j: nat| j < n implies {
        let word = #[trigger] source_field(s, p, j);
        &&& word.len() > 0 && t < h.words()[t as int]@[j as int]
        &&& token_bytes(&h, h.words()[t as int]@[j as int], word)
    } by {
        let (a, b) = field_at(s, p, end, j);
        assert(token_bytes(&h, h.words()[t as int]@[j as int], s.subrange(a, b)));
        assert(a < b);
    }
}

/// Earlier operands may append to the rows or to fresh diagnostic buffers.
/// Derive the original table and selected bytes from their write targets.
pub proof fn source_operand(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize, frame: Seq<u64>,
    s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap, run: FieldTrace,
    returned_table: FieldReturn, gate: TableBranch, entry: RowEntry, trace: RowTrace, w: Writers,
    bytes: Seq<u8>, h: &ReplayHeap, l: Seq<u64>, token: u64,
    number: usize, start: usize, outputs: Seq<u64>, views: Seq<Layout>,
)
    requires field_sites(fs, parse, line, fields, row),
        token_bytes(before, src, s), 0 <= p <= s.len(),
        run.line.steps(fs, line, before, src, p, run.line_visits, run.stop),
        run.heap.len() > 0, run.heap[0].valid(), run.entry.steps(fs, fields, before, &run.heap[0], t),
        frame.len() == 8, frame[0] == src, frame[3] == p,
        l.len() == 24, l[0] == t, l[9] < 3, l[10] == l[9]+1, l[10] < run.log.len(),
        w.row == row, frame[2] <= usize::MAX, before.handle(frame[2] as usize),
        returned_table.observed(fs, parse, line, fields, frame, run, gate.store, gate.old, before),
        gate.steps(fs, parse, bytes, run), gate.slots == entry.slots,
        entry.loads(fs, parse, row, trace.points[0].active),
        step_result::<()>(fs, parse as int, gate.test, entry.states[0], Ok(ReplayProgress::Moved)),
        trace.replay(fs, w, gate.heap, bytes),
        ({
            let end = trace.points.last();
            &&& end.heaps.last() == *h && end.active.id == row && end.callers.len() == 0
            &&& end.active.vm.frame.pc + 83 == start
            &&& end.active.slots.len() == l.len()
            &&& forall |i:int| 0 <= i < l.len() ==> #[trigger] l[i] == end.active.slots[i].value
        }),
        token == h.words()[t as int]@[l[10] as int],
        row_storage(h, l, outputs, views), 1 <= l[6] <= 33, l[7] == machine_arity(l[6]),
        forall |op: u64, slot: u64, edge: bool| 1 <= op <= 33 && slot < 3
            ==> #[trigger] covered(fs, row, number, start, op, slot, edge),
    ensures operand_path(fs, row, number, start, h, l, token,
        source_field(s, p, l[10] as nat), outputs, views),
        trace.points[0].active.vm.fuel + 16 == gate.store.fuel,
        trace.points[0].active.vm.fuel + 17 == returned_table.load.vm.fuel,
        trace.points[0].active.vm.stack == returned_table.entered.active.vm.stack,
        trace.points[0].active.vm.stack == returned_table.setup.states[0].stack.drop_last(),
        trace.points[0].active.vm.fuel + 105 + 83*(leading_end(s, p)-p)
            + first_scan_cost(s, p) <= returned_table.setup.states[0].fuel,
        trace.points[0].active.vm.stack == run.entry.first.stack,
        returned_table.lead().heads.last().active.vm.frame.pc == 33,
        returned_table.body() is Some && returned_table.body().unwrap().heads.last().active.vm.frame.pc == 66,
        trace.points[0].active.vm.fuel + 17 + run.field_ticks(p) == run.entry.first.fuel,
        trace.points[0].active.vm.fuel + 30 + run.field_ticks(p) == returned_table.setup.states[0].fuel,
        trace.points[0].active.vm.fuel + 35 + run.field_ticks(p) + 30*(run.stop-p)
            + (if run.stop == s.len() { 11int } else { 23int }) == returned_table.line_call.start.fuel,
        trace.points[0].active.vm.fuel + 92 + 83*(leading_end(s, p)-p)
            + first_scan_cost(s, p) <= run.entry.first.fuel,
        trace.points[0].active.vm.stack == returned_table.line_call.start.stack,
        trace.points[0].active.vm.fuel + 110 + 83*(leading_end(s, p)-p)
            + first_scan_cost(s, p) + 30*(run.stop-p)
            + (if run.stop == s.len() { 11int } else { 23int }) <= returned_table.line_call.start.fuel,
        gate.old == returned_table.setup.old.update(5, returned_table.setup.states[0].stack.last()),
        trace.points[0].active.vm.stack == gate.store.stack.drop_last(),
{
    assert(fs[parse as int].code@.len() <= usize::MAX);
    returned_table.resume_table(fs, parse, line, fields, row, frame, run, t, gate.store, gate.old,
        before, s, src, p);
    source_fields(fs, parse, line, fields, row, frame, s, p, src, t, before, run);
    assert(run.heap.len() > 1);
    let q = leading_end(s, p);
    assert(q < run.stop && s[q] != 35);
    gate.decide::<()>(fs, parse, line, fields, row, frame, s, p, src, t, before, run,
        bytes, entry.states[0], Ok(ReplayProgress::Moved));
    assert(entry.states[0].frame.pc == 30);
    entry.arguments(fs, parse, line, fields, row, frame, run.stop, t, trace.points[0].active);
    assert(trace.observed(fs, w, t, run.heap.last(), bytes));
    trace.prefix(fs, w, t, run.heap.last(), bytes, trace.ready.len());
    let path = trace.points.last().heaps;
    preserve_fields(path, t, (path.len()-1) as nat);
    assert(path[path.len()-1] == *h);
    assert(run.heap.last().words()[t as int] == h.words()[t as int]);
    let word = source_field(s, p, l[10] as nat);
    assert(token_bytes(&run.heap.last(), token, word));
    assert(run.heap.last().words()[token as int] == h.words()[token as int]);
    assert(selected_field(h, l, token, word));
    assert(covered(fs, row, number, start, l[6], l[9], crate::operand_prefix(word).0));
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// At pc 2 a blank advances. At pc 35 a nonblank advances. Both loops
/// test the line bound first and stop on a comment. The counter includes
/// the last test, even at the end of an unterminated line.
spec fn field_walk(
    fs: Seq<Function>, id: usize, h: &ReplayHeap, s: Seq<u8>, l: Seq<u64>,
    inner: bool, visits: nat, exit: Seq<u64>,
) -> bool
    decreases visits,
{
    let i = l[1];
    let b = if i == l[2] { 0u64 } else { h.words()[l[0] as int]@[i as int] };
    let got = l.update(5, b);
    &&& visits > 0 && scan_test(fs, id, h, l, s)
    &&& if i == l[2] {
        visits == 1 && exit == l
    } else if b == 35 || (whitespace(b) || b == 12) == inner {
        visits == 1 && exit == got
    } else {
        field_walk(fs, id, h, s, got.update(1, (i+1) as u64), inner, (visits-1) as nat, exit)
    }
}

spec fn walk_stop(s: Seq<u8>, i: int, lf: int, inner: bool) -> bool {
    stops_at(s, i, lf) || separator(s, i) == inner
}

proof fn walk_extent(
    fs: Seq<Function>, id: usize, h: &ReplayHeap, s: Seq<u8>, l: Seq<u64>,
    inner: bool, visits: nat, exit: Seq<u64>,
)
    requires scan_frame(h, l, s), field_walk(fs, id, h, s, l, inner, visits, exit),
    ensures
        exit.len() == 7, exit[0] == l[0], exit[2] == l[2], exit[3] == 1,
        exit[4] == l[4], exit[6] == l[6], l[1] <= exit[1] <= l[2],
        visits == exit[1] - l[1] + 1,
        exit[1] < l[2] ==> exit[5] == s[exit[1] as int] as u64,
        walk_stop(s, exit[1] as int, l[2] as int, inner),
        forall |j:int| l[1] <= j < exit[1] ==> !#[trigger] walk_stop(s, j, l[2] as int, inner),
    decreases visits,
{
    let i = l[1];
    if i != l[2] {
        let b = h.words()[l[0] as int]@[i as int];
        assert(b == s[i as int] as u64);
        if b != 35 && (whitespace(b) || b == 12) != inner {
            let next = l.update(5, b).update(1, (i+1) as u64);
            walk_extent(fs, id, h, s, next, inner, (visits-1) as nat, exit);
            assert forall |j:int| i <= j < exit[1] implies
                !#[trigger] walk_stop(s, j, l[2] as int, inner) by {
                if j > i { assert(!walk_stop(s, j, next[2] as int, inner)); }
            }
        }
    }
}

spec fn entry_locals(src: u64, pos: int, lf: int, t: u64) -> Seq<u64> {
    seq![src, pos as u64, lf as u64, 1u64, t, 0u64, 0u64]
}

/// At a word, the outer exit saves i as start and enters the inner
/// loop at the same byte. No positions or range lengths are assumed.
spec fn word_walk(fs: Seq<Function>, id: usize, h: &ReplayHeap, s: Seq<u8>,
    l: Seq<u64>, blank_end: Seq<u64>, last: Seq<u64>, outer: nat, inner: nat) -> bool {
    &&& field_walk(fs, id, h, s, l, false, outer, blank_end)
    &&& blank_end[1] != blank_end[2] && blank_end[5] != 35
    &&& field_walk(fs, id, h, s, blank_end.update(6, blank_end[1]), true, inner, last)
}

proof fn word_extent(fs: Seq<Function>, id: usize, h: &ReplayHeap, s: Seq<u8>,
    l: Seq<u64>, blank_end: Seq<u64>, last: Seq<u64>, outer: nat, inner: nat)
    requires scan_frame(h, l, s), word_walk(fs, id, h, s, l, blank_end, last, outer, inner),
    ensures
        last.len() == 7, last[0] == l[0], last[2] == l[2], last[3] == 1, last[4] == l[4],
        l[1] <= last[6] < last[1] <= l[2],
        observed(s, l[1] as int, l[2] as int, last[6] as int, last[1] as int),
        outer == last[6] - l[1] + 1, inner == last[1] - last[6] + 1,
{
    walk_extent(fs, id, h, s, l, false, outer, blank_end);
    let a = blank_end[1] as int;
    let lf = l[2] as int;
    let next = blank_end.update(6, blank_end[1]);
    walk_extent(fs, id, h, s, next, true, inner, last);
    let b = last[1] as int;
    assert(s[a] != 35 && !separator(s, a));
    assert(a < b);
    assert forall |j: int| l[1] <= j < a implies j < lf && (#[trigger] s[j]) != 35 && separator(s, j)
        by { assert(!walk_stop(s, j, lf, false)); }
    assert forall |j: int| a <= j < b implies j < lf && (#[trigger] s[j]) != 35 && !separator(s, j)
        by { assert(!walk_stop(s, j, lf, true)); }
}
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::procedure::{buffer_transition, buffer_completion, buffer_effect, buffer_arity, returned};

/// Projection of a successful buffer_step. The caller prefix and the
/// arithmetic origins on the arguments may vary between calls.
#[verifier::opaque]
spec fn buffer_run(kind: Kind, h: &ReplayHeap, next: &ReplayHeap,
    args: Seq<u64>, result: Option<u64>) -> bool {
    exists |bytes: Seq<u8>, base: usize, stack: Seq<ReplayWord>,
        post: Seq<ReplayWord>, fuel: usize, left: usize| {
        let pre = stack.take(stack.len()-args.len());
        &&& base + args.len() <= stack.len()
        &&& forall |i: int| 0 <= i < args.len() ==>
            stack[pre.len()+i].value == (#[trigger] args[i])
        &&& #[trigger] buffer_transition(kind, bytes, h, next, base, stack, post, fuel, left, Ok(()))
        &&& post.len() == pre.len() + (if result is Some { 1int } else { 0int })
        &&& result is Some ==> post.last().value == result.unwrap()
    }
}

proof fn buffer_projection(kind: Kind, h: &ReplayHeap, next: &ReplayHeap,
    args: Seq<u64>, result: Option<u64>)
    requires buffer_run(kind, h, next, args, result),
        (kind == Kind::Op(12) && args.len() == 0 && result is Some)
        || (kind == Kind::Op(19) && args.len() == 3 && result is Some)
        || (kind == Kind::Op(16) && args.len() == 2 && result is None),
    ensures buffer_effect(kind, seq![], h, next, Seq::new(args.len(), |i:int| arg(args[i])),
        if result is Some { returned(result.unwrap()) } else { Ok(None) }),
{
    reveal(buffer_run);
    let (bytes, base, stack, post, fuel, left) = choose |bytes: Seq<u8>, base: usize,
        stack: Seq<ReplayWord>, post: Seq<ReplayWord>, fuel: usize, left: usize| {
        let pre = stack.take(stack.len()-args.len());
        &&& base + args.len() <= stack.len()
        &&& forall |i: int| 0 <= i < args.len() ==>
            stack[pre.len()+i].value == (#[trigger] args[i])
        &&& #[trigger] buffer_transition(kind, bytes, h, next, base, stack, post, fuel, left, Ok(()))
        &&& post.len() == pre.len() + (if result is Some { 1int } else { 0int })
        &&& result is Some ==> post.last().value == result.unwrap()
    };
    let pre = stack.take(stack.len()-args.len());
    buffer_arity(kind);
    let r = choose |r| #[trigger] buffer_completion(kind, bytes, h, next, stack, post, fuel, left, r, Ok(()));
    let actual = stack.subrange(pre.len() as int, stack.len() as int);
    assert(buffer_effect(kind, bytes, h, next, actual, r));
    assert(ext_equal(post.take(pre.len() as int), pre));
    assert(r is Ok);
    if result is Some {
        assert(r.unwrap() is Some && post.last() == r.unwrap().unwrap());
        assert(r == returned(result.unwrap()));
    } else { assert(r == Ok(None)); }
    if args.len() > 0 {
        assert(actual[0].value == args[0] && actual[1].value == args[1]);
        if args.len() == 3 { assert(actual[2].value == args[2]); }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Loop observations only. The last outer test exists exactly when
/// the table length check did not jump to the return instruction.
pub struct FieldTrace {
    pub line: LineScan,
    pub entry: FieldEntry,
    pub line_visits: nat,
    pub stop: u64,
    pub heap: Seq<ReplayHeap>,
    pub log: Seq<Seq<u64>>,
    pub ids: Seq<u64>,
    pub starts: Seq<Seq<u64>>,
    pub outer: Seq<nat>,
    pub inner: Seq<nat>,
    pub tail: Option<(nat, Seq<u64>)>,
}

impl FieldTrace {
    pub open spec fn exit_slots(self) -> Seq<u64> {
        if self.tail is Some { self.tail.unwrap().1 } else { self.log.last() }
    }

    spec fn frame(self, p: int, src: u64, lf: int, t: u64, j: int) -> Seq<u64> {
        if j == 0 { entry_locals(src, p, lf, t) } else { self.log[j-1] }
    }

    pub open spec fn visits(self, n: nat, inner: bool) -> nat
        decreases n,
    {
        if n == 0 { 0 } else {
            self.visits((n-1) as nat, inner) + if inner { self.inner[n-1] } else { self.outer[n-1] }
        }
    }

    pub open spec fn outer_visits(self) -> nat {
        self.visits(self.log.len(), false) + if self.tail is Some { self.tail.unwrap().0 } else { 0nat }
    }

    pub open spec fn bytes(self, n: nat) -> int
        decreases n,
    {
        if n == 0 { 0 } else {
            self.bytes((n-1) as nat) + self.log[n-1][1] - self.log[n-1][6]
        }
    }

    pub open spec fn finish(self) -> int {
        if self.tail is Some { self.tail.unwrap().1[1] as int } else { self.log.last()[1] as int }
    }
}

spec fn one_word(fs: Seq<Function>, id: usize, s: Seq<u8>, p: int, src: u64, t: u64,
    run: FieldTrace, j: int) -> bool {
    let c = fs[id as int].code@;
    let h = &run.heap[2*j];
    let copy = &run.heap[2*j+1];
    let next = &run.heap[2*j+2];
    let l = run.log[j];
    let first = run.frame(p, src, run.stop as int, t, j);
    let table = next.words()[t as int]@;
    &&& word_walk(fs, id, h, s, first, run.starts[j], l, run.outer[j], run.inner[j])
    &&& buffer_run(c[72].kind, h, copy, seq![l[0], l[6], (l[1]-l[6]) as u64], Some(run.ids[j]))
    &&& buffer_run(c[73].kind, copy, next, seq![l[4], run.ids[j]], None)
    &&& (table.len() == 5) == (j+1 == run.log.len() && run.tail is None)
}

spec fn field_execution(fs: Seq<Function>, id: usize, s: Seq<u8>, p: int, src: u64,
    t: u64, before: &ReplayHeap, run: FieldTrace) -> bool {
    let n = run.log.len();
    &&& token_bytes(before, src, s) && 0 <= p <= s.len()
    &&& run.heap.len() == 2*n+1 && run.ids.len() == n
    &&& run.starts.len() == n && run.outer.len() == n && run.inner.len() == n
    &&& forall |j:int| 0 <= j < run.heap.len() ==> #[trigger] run.heap[j].valid()
    &&& run.entry.steps(fs, id, before, &run.heap[0], t)
    &&& forall |j:int| 0 <= j < n ==> #[trigger] one_word(fs, id, s, p, src, t, run, j)
    &&& match run.tail {
        None => n > 0,
        Some((count, last)) => {
            let l = run.frame(p, src, run.stop as int, t, n as int);
            &&& field_walk(fs, id, &run.heap.last(), s, l, false, count, last)
            &&& last[1] == last[2] || last[5] == 35
        },
    }
}

pub closed spec fn front_execution(fs: Seq<Function>, line: usize, fields: usize,
    s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap, run: FieldTrace) -> bool {
    &&& run.line.steps(fs, line, before, src, p, run.line_visits, run.stop)
    &&& field_execution(fs, fields, s, p, src, t, before, run)
}

spec fn recorded(c: Seq<Instruction>, s: Seq<u8>, p: int, src: u64, t: u64,
    run: FieldTrace, j: int) -> bool {
    let l = run.log[j];
    let lf = line_limit(s, p);
    &&& l.len() == 7 && l[0] == src && l[2] == lf && l[3] == 1 && l[4] == t && l[6] < l[1]
    &&& observed(s, cursor_at(p, run.log, j as nat), lf, l[6] as int, l[1] as int)
    &&& appended_field(c, l, &run.heap[2*j], &run.heap[2*j+1], &run.heap[2*j+2], run.ids[j])
}
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn word_buffers(c: Seq<Instruction>, l: Seq<u64>, h: &ReplayHeap, copy: &ReplayHeap,
    next: &ReplayHeap, id: u64)
    requires table_sites(c), l.len() == 7, l[6] < l[1],
        buffer_run(c[72].kind, h, copy, seq![l[0], l[6], (l[1]-l[6]) as u64], Some(id)),
        buffer_run(c[73].kind, copy, next, seq![l[4], id], None),
    ensures appended_field(c, l, h, copy, next, id),
{
    reveal(appended_field);
    assert(slice_args(c, l));
    let args = seq![l[0], l[6], (l[1]-l[6]) as u64];
    buffer_projection(c[72].kind, h, copy, args, Some(id));
    assert(ext_equal(Seq::new(args.len(), |i:int| arg(args[i])),
        seq![arg(l[0]), arg(l[6]), arg((l[1]-l[6]) as u64)]));
    let push = seq![l[4], id];
    buffer_projection(c[73].kind, copy, next, push, None);
    assert(ext_equal(Seq::new(push.len(), |i:int| arg(push[i])), seq![arg(l[4]), arg(id)]));
}

proof fn added_cells(c: Seq<Instruction>, l: Seq<u64>, h: &ReplayHeap, copy: &ReplayHeap,
    next: &ReplayHeap, id: u64, s: Seq<u8>)
    requires appended_field(c, l, h, copy, next, id), token_bytes(h, l[0], s),
        l[6] < l[1] <= s.len(), h.handle(l[4] as usize), l[4] <= usize::MAX,
    ensures next.words().len() == h.words().len()+1,
        next.used() == h.used() + (l[1]-l[6]) + 1,
        next.active() == h.active() + (l[1]-l[6]) + 1,
        next.high() == if next.active() > h.high() { next.active() } else { h.high() },
{
    reveal(appended_field);
    let r = choose |r| #[trigger] crate::procedure::issued(r) == returned(id)
        && h.slice_effect(copy, l[0] as usize, l[6], (l[1]-l[6]) as u64, r);
    assert(r is Ok);
    assert(h.grew(copy, l[1]-l[6]));
    assert(copy.grew(next, 1));
}

spec fn prefix_ok(c: Seq<Instruction>, s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap,
    run: FieldTrace, n: nat) -> bool {
    let h = &run.heap[2*(n as int)];
    let cursor = cursor_at(p, run.log, n);
    let end = content_limit(s, p);
    let bytes = run.bytes(n);
    &&& t == before.words().len()
    &&& field_table(h, src, t, s, p, end, n)
    &&& p <= cursor <= end && n <= bytes <= cursor-p
    &&& n > 0 ==> cursor == field_at(s, p, end, (n-1) as nat).1
    &&& (n == 5) == (n == run.log.len() && run.tail is None)
    &&& run.visits(n, true) == bytes+n
    &&& run.visits(n, false) == cursor-p-bytes+n
    &&& h.words().len() == before.words().len()+1+n
    &&& h.used() == before.used()+bytes+n && h.active() == before.active()+bytes+n
    &&& h.high() == if h.active() > before.high() { h.active() } else { before.high() }
    &&& forall |j:int| 0 <= j < n ==> #[trigger] recorded(c, s, p, src, t, run, j)
}

proof fn first_table(c: Seq<Instruction>, s: Seq<u8>, p: int, src: u64, t: u64,
    before: &ReplayHeap, run: FieldTrace)
    requires table_sites(c), token_bytes(before, src, s), 0 <= p <= s.len(),
        run.heap.len() > 0, run.heap[0].valid(), run.tail is None ==> run.log.len() > 0,
        buffer_effect(c[0].kind, seq![], before, &run.heap[0], seq![], returned(t)),
    ensures prefix_ok(c, s, p, src, t, before, run, 0),
        buffer_effect(c[0].kind, seq![], before, &run.heap[0], seq![], returned(t)),
{
    let h = &run.heap[0];
    let r = choose |r| #[trigger] crate::procedure::issued(r) == returned(t)
        && before.allocate_effect(h, seq![], r);
    assert(r is Ok && t == before.words().len());
    assert(h.words()[src as int] == before.words()[src as int]);
    assert(h.words()[t as int]@.len() == 0);
    assert(token_bytes(h, src, s));
    extent(s, p, s.len() as int, Scan::Line);
    extent(s, p, line_limit(s, p), Scan::Content);
    assert(field_table(h, src, t, s, p, content_limit(s, p), 0));
}
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn next_word(fs: Seq<Function>, id: usize, s: Seq<u8>, p: int, src: u64,
    t: u64, before: &ReplayHeap, run: FieldTrace, j: int)
    requires field_execution(fs, id, s, p, src, t, before, run),
        run.stop == line_limit(s, p), table_sites(fs[id as int].code@), 0 <= j < run.log.len(),
        prefix_ok(fs[id as int].code@, s, p, src, t, before, run, j as nat),
    ensures recorded(fs[id as int].code@, s, p, src, t, run, j),
        p <= run.log[j][6] < run.log[j][1] <= content_limit(s, p),
        (run.heap[2*j+2].words()[t as int]@.len() == 5) == (j+1 == run.log.len() && run.tail is None),
        field_at(s, p, content_limit(s, p), j as nat) == (run.log[j][6] as int, run.log[j][1] as int),
        run.inner[j] == run.log[j][1] - run.log[j][6] + 1,
        run.outer[j] == run.log[j][6] - cursor_at(p, run.log, j as nat) + 1,
{
    let c = fs[id as int].code@;
    let h = &run.heap[2*j];
    let copy = &run.heap[2*j+1];
    let next = &run.heap[2*j+2];
    let l = run.log[j];
    let end = content_limit(s, p);
    let lf = line_limit(s, p);
    let cursor = cursor_at(p, run.log, j as nat);
    let first = run.frame(p, src, lf, t, j);
    assert(one_word(fs, id, s, p, src, t, run, j));
    assert(j < 5);
    if j > 0 {
        assert(recorded(c, s, p, src, t, run, j-1));
    } else {
        extent(s, p, s.len() as int, Scan::Line);
    }
    assert(first.len() == 7 && first[0] == src && first[1] == cursor
        && first[2] == lf && first[3] == 1 && first[4] == t);
    assert(scan_frame(h, first, s));
    word_extent(fs, id, h, s, first, run.starts[j], l, run.outer[j], run.inner[j]);
    same_range(s, p, cursor, lf, end, l[6] as int, l[1] as int);
    assert(field_at(s, p, end, j as nat) == (l[6] as int, l[1] as int));
    word_buffers(c, l, h, copy, next, run.ids[j]);
    assert(recorded(c, s, p, src, t, run, j));
}

proof fn walk_prefix(fs: Seq<Function>, id: usize, s: Seq<u8>, p: int, src: u64,
    t: u64, before: &ReplayHeap, run: FieldTrace, n: nat)
    requires field_execution(fs, id, s, p, src, t, before, run),
        run.stop == line_limit(s, p),
        table_sites(fs[id as int].code@), n <= run.log.len(),
    ensures prefix_ok(fs[id as int].code@, s, p, src, t, before, run, n),
    decreases n,
{
    let c = fs[id as int].code@;
    if n == 0 {
        run.entry.replay(fs, id, before, &run.heap[0], t);
        first_table(c, s, p, src, t, before, run);
    } else {
        let j = n-1;
        walk_prefix(fs, id, s, p, src, t, before, run, j as nat);
        let h = &run.heap[2*j];
        let copy = &run.heap[2*j+1];
        let next = &run.heap[2*j+2];
        let l = run.log[j];
        let end = content_limit(s, p);
        next_word(fs, id, s, p, src, t, before, run, j);
        assert(j < 5);
        extend_table(h, copy, next, l, s, p, end, j as nat, run.ids[j], c);
        added_cells(c, l, h, copy, next, run.ids[j], s);
        assert(table_exit(c, l, next, n as u64));
        assert((n == 5) == (n == run.log.len() && run.tail is None));
        assert(run.bytes(n) == run.bytes(j as nat) + l[1] - l[6]);
        assert(run.visits(n, true) == run.bytes(n) + n);
        assert(run.visits(n, false) == l[1]-p-run.bytes(n)+n);
        assert forall |k:int| 0 <= k < n implies #[trigger] recorded(c, s, p, src, t, run, k)
        by { if k < j { assert(recorded(c, s, p, src, t, run, k)); } }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn close_scan(fs: Seq<Function>, id: usize, s: Seq<u8>, p: int, src: u64,
    t: u64, before: &ReplayHeap, run: FieldTrace)
    requires field_execution(fs, id, s, p, src, t, before, run), table_sites(fs[id as int].code@),
        run.stop == line_limit(s, p),
        prefix_ok(fs[id as int].code@, s, p, src, t, before, run, run.log.len()),
    ensures run.finish() <= line_limit(s, p),
        run.exit_slots().len() == 7, run.exit_slots()[4] == t,
        run.finish() >= cursor_at(p, run.log, run.log.len()),
        run.outer_visits() == run.finish()-p-run.bytes(run.log.len())+run.log.len()
            + if run.log.len() < 5 { 1int } else { 0int },
        run.log.len() < 5 ==> observed(s, cursor_at(p, run.log, run.log.len()),
            line_limit(s, p), run.finish(), run.finish()),
{
    let lf = line_limit(s, p);
    let n = run.log.len();
    let c = fs[id as int].code@;
    let cursor = cursor_at(p, run.log, n);
    extent(s, p, s.len() as int, Scan::Line);
    extent(s, p, lf, Scan::Content);
    if run.tail is Some {
        let (count, last) = run.tail.unwrap();
        let l = run.frame(p, src, lf, t, n as int);
        if n > 0 { assert(recorded(c, s, p, src, t, run, n-1)); }
        assert(l.len() == 7 && l[0] == src && l[1] == cursor && l[2] == lf && l[3] == 1);
        assert(scan_frame(&run.heap.last(), l, s));
        walk_extent(fs, id, &run.heap.last(), s, l, false, count, last);
        assert(stops_at(s, run.finish(), lf));
        assert forall |j:int| cursor <= j < run.finish() implies
            j < lf && (#[trigger] s[j]) != 35 && separator(s, j)
        by { assert(!walk_stop(s, j, lf, false)); }
    } else {
        assert(recorded(c, s, p, src, t, run, n-1));
    }
}

/// Count loop visits, not elapsed cycles. The local condition callback,
/// host dispatch and sufficient fuel for the successful run remain external.
pub open spec fn scan_cost(s: Seq<u8>, p: int, before: &ReplayHeap, run: FieldTrace) -> bool {
    let h = run.heap.last();
    let n = run.log.len();
    let bytes = run.bytes(n);
    let lf = run.stop as int;
    &&& run.line_visits == lf-p+1
    &&& p <= run.finish() <= lf <= s.len() && n <= bytes <= run.finish()-p
    &&& run.visits(n, true) == bytes+n
    &&& run.outer_visits() == run.finish()-p-bytes+n + if n < 5 { 1int } else { 0int }
    &&& run.visits(n, true) <= lf-p+n && run.outer_visits() <= lf-p+1
    &&& h.words().len() == before.words().len()+1+n
    &&& h.active() == before.active()+bytes+n && h.used() == before.used()+bytes+n
    &&& h.high() == if h.active() > before.high() { h.active() } else { before.high() }
}

}

#[cfg(verus_keep_ghost)]
verus! {
/// Fields occupy handles from the new table through the last slice.
/// Later allocations are unrestricted. Edits must target another buffer,
/// including when a failing append retains only part of its input.
pub open spec fn outside_fields(kind: Kind, stack: Seq<ReplayWord>, base: usize, table: u64, limit: nat) -> bool {
    let n = stack.len();
    match kind {
        Kind::Op(15) => n < base+3 || stack[n-3].value < table || limit <= stack[n-3].value,
        Kind::Op(16 | 17 | 18 | 21) => n < base+2 || stack[n-2].value < table || limit <= stack[n-2].value,
        _ => true,
    }
}

pub open spec fn retains(h: &ReplayHeap, next: &ReplayHeap, table: u64, limit: nat) -> bool {
    &&& h.words().len() <= next.words().len()
    &&& forall |j:int| table <= j < limit ==> #[trigger] next.words()[j] == h.words()[j]
}

proof fn keep_allocation(h: &ReplayHeap, next: &ReplayHeap, bytes: Seq<u8>,
    table: u64, limit: nat, r: crate::procedure::BufferResult)
    requires limit <= h.words().len(),
        exists |a| #[trigger] crate::procedure::issued(a) == r && h.allocate_effect(next, bytes, a),
    ensures retains(h, next, table, limit),
{
    let a = choose |a| #[trigger] crate::procedure::issued(a) == r && h.allocate_effect(next, bytes, a);
    if a is Err { assert(next.words() == h.words()); }
}

proof fn keep_effect(kind: Kind, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
    args: Seq<ReplayWord>, r: crate::procedure::BufferResult, table: u64, limit: nat)
    requires limit <= h.words().len(), buffer_effect(kind, bytes, h, next, args, r),
        matches!(kind, Kind::Op(15 | 16 | 17 | 18 | 21)) ==>
            (args[0].value < table || limit <= args[0].value),
    ensures retains(h, next, table, limit),
{
    match kind {
        Kind::Text { start, end } => if start <= end <= bytes.len() {
            keep_allocation(h, next, bytes.subrange(start as int, end as int), table, limit, r);
        },
        Kind::Op(12) => keep_allocation(h, next, seq![], table, limit, r),
        Kind::Op(19) => {
            let x = args[0].value;
            let y = if args.len() > 1 { args[1].value } else { 0u64 };
            let n = if args.len() > 2 { args[2].value } else { 0u64 };
            if x <= usize::MAX && h.handle(x as usize) {
                let a = choose |a| #[trigger] crate::procedure::issued(a) == r
                    && h.slice_effect(next, x as usize, y, n, a);
            }
        },
        Kind::Op(i) => {
            if *next != *h {
                let x = args[0].value;
                assert(matches!(i, 15 | 16 | 17 | 18 | 21));
                assert(h.edited(next, x as usize, next.words()[x as int]@));
            }
        },
        _ => {},
    }
}

proof fn keep_transition(kind: Kind, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
    base: usize, stack: Seq<ReplayWord>, post: Seq<ReplayWord>, fuel: usize, left: usize,
    out: Result<(), crate::procedure::DataFault<crate::procedure::BufferFault>>,
    table: u64, limit: nat)
    requires limit <= h.words().len(), crate::procedure::buffer_kind(kind),
        outside_fields(kind, stack, base, table, limit),
        buffer_transition(kind, bytes, h, next, base, stack, post, fuel, left, out),
    ensures retains(h, next, table, limit),
{
    let ops = crate::procedure::PRIMITIVES@;
    if crate::procedure::can_invoke(kind, ops, h.words().len() as usize, base, stack, fuel) {
        let r = choose |r| #[trigger] buffer_completion(kind, bytes, h, next, stack, post, fuel, left, r, out);
        let n = stack.len() - crate::procedure::data_cost(kind, ops).unwrap().0;
        let args = stack.subrange(n, stack.len() as int);
        buffer_arity(kind);
        if matches!(kind, Kind::Op(15 | 16 | 17 | 18 | 21)) {
            assert(args[0] == stack[n]);
        }
        keep_effect(kind, bytes, h, next, args, r, table, limit);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Project buffer instructions in execution order. Non-buffer instructions
/// must leave the heap alone. The final step may have failed after a write.
pub open spec fn field_history(path: Seq<ReplayHeap>, table: u64) -> bool {
    &&& path.len() > 0
    &&& forall |i:int| 0 <= i < path.len() ==> #[trigger] path[i].valid()
    &&& forall |i:int| 0 <= i < path.len()-1 ==> #[trigger] field_action(
        &path[i], &path[i+1], table, path[0].words().len())
}

pub open spec fn field_action(h: &ReplayHeap, next: &ReplayHeap, table: u64, limit: nat) -> bool {
    exists |kind: Kind, bytes: Seq<u8>, base: usize, stack: Seq<ReplayWord>,
        post: Seq<ReplayWord>, fuel: usize, left: usize, out| {
        &&& crate::procedure::buffer_kind(kind)
        &&& outside_fields(kind, stack, base, table, limit)
        &&& #[trigger] buffer_transition(kind, bytes, h, next, base, stack, post, fuel, left, out)
    }
}

pub proof fn preserve_fields(path: Seq<ReplayHeap>, table: u64, n: nat)
    requires field_history(path, table), n < path.len(),
    ensures path[0].words().len() <= path[n as int].words().len(),
        forall |j:int| table <= j < path[0].words().len() ==>
            #[trigger] path[n as int].words()[j] == path[0].words()[j],
    decreases n,
{
    if n > 0 {
        preserve_fields(path, table, (n-1) as nat);
        let h = &path[n-1];
        let next = &path[n as int];
        let limit = path[0].words().len();
        assert(field_action(&path[n-1], &path[(n-1)+1], table, path[0].words().len()));
        assert(field_action(h, next, table, limit));
        let (kind, bytes, base, stack, post, fuel, left, out) =
            choose |kind: Kind, bytes: Seq<u8>, base: usize, stack: Seq<ReplayWord>,
                post: Seq<ReplayWord>, fuel: usize, left: usize, out| {
                &&& crate::procedure::buffer_kind(kind)
                &&& outside_fields(kind, stack, base, table, limit)
                &&& #[trigger] buffer_transition(kind, bytes, h, next, base, stack, post, fuel, left, out)
            };
        keep_transition(kind, bytes, h, next, base, stack, post, fuel, left, out, table, limit);
        assert forall |j:int| table <= j < limit implies
            #[trigger] next.words()[j] == path[0].words()[j]
        by { assert(h.words()[j] == path[0].words()[j]); }
    }
}
}

/// Inspect the destination before the VM consumes its arguments. A store of
/// the previous value is still a store. A short stack cannot perform a write.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == outside_fields(kind, stack@, base, table, limit as nat),
))]
pub fn check_destination(kind: Kind, stack: &[ReplayWord], base: usize, table: u64, limit: usize) -> bool {
    let take = match kind {
        Kind::Op(15) => 3usize,
        Kind::Op(16 | 17 | 18 | 21) => 2usize,
        _ => return true,
    };
    if stack.len() < take || stack.len() - take < base { return true; }
    let dst = stack[stack.len() - take].value;
    dst < table || dst >= limit as u64
}

#[cfg(verus_keep_ghost)]
verus! {
/// Extend the history from the pre-dispatch destination check and the
/// actual buffer_step postcondition. Delegation leaves the history alone.
pub proof fn record_buffer_step(
    path: Seq<ReplayHeap>, table: u64, kind: Kind, bytes: Seq<u8>, next: &ReplayHeap,
    base: usize, stack: Seq<ReplayWord>, post: Seq<ReplayWord>, fuel: usize, left: usize,
    result: Option<Result<(), crate::procedure::DataFault<crate::procedure::BufferFault>>>,
)
    requires field_history(path, table), next.valid(),
        outside_fields(kind, stack, base, table, path[0].words().len()),
        result.is_some() == crate::procedure::buffer_kind(kind),
        result.is_none() ==> *next == path.last(),
        result.is_some() ==> buffer_transition(kind, bytes, &path.last(), next,
            base, stack, post, fuel, left, result.unwrap()),
    ensures field_history(if result.is_some() { path.push(*next) } else { path }, table),
        retains(&path[0], next, table, path[0].words().len()),
{
    let last = (path.len() - 1) as int;
    if let Some(out) = result {
        let limit = path[0].words().len();
        assert(field_action(&path[last], next, table, limit));
        let p = path.push(*next);
        assert forall |i:int| 0 <= i < p.len()-1 implies #[trigger] field_action(
            &p[i], &p[i+1], table, p[0].words().len()) by {
            if i < last {
                assert(field_action(&path[i], &path[i+1], table, limit));
            }
        }
        assert(field_history(p, table));
        preserve_fields(p, table, path.len());
    } else {
        preserve_fields(path, table, last as nat);
    }
}
}

/// Only these local slots may supply a write destination. In parse_row
/// these are rows, err and views. In layout only err is writable. The
/// on_line helper receives its destination as its first argument.
#[derive(Clone, Copy)]
pub struct Writers {
    pub row: usize,
    pub layout: usize,
    pub message: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
impl Writers {
    pub open spec fn slot(self, id: usize, slot: usize) -> bool {
        (id == self.row && (slot == 1 || slot == 12 || slot == 20))
        || (id == self.layout && slot == 6) || (id == self.message && slot == 0)
    }

    pub open spec fn start(self, id: usize, k: Kind) -> bool {
        match k {
            Kind::Text { .. } | Kind::Op(12) => true,
            Kind::Local(Local::Get(i)) => self.slot(id, i),
            _ => false,
        }
    }

    /// A jump arrives with an empty frame. A nonempty frame has a
    /// straight-line predecessor, which may leave its bottom untouched.
    pub open spec fn bottom(self, fs: Seq<Function>, id: usize, pc: int) -> bool
        recommends id < fs.len(), 0 <= pc <= fs[id as int].code@.len(),
        decreases pc,
    {
        if pc <= 0 { false } else {
            let f = fs[id as int];
            let prev = f.code@[pc-1];
            match crate::procedure::effect(prev.kind, id as int, f.slots, fs, crate::procedure::PRIMITIVES@) {
                Some((take, _)) => if take < prev.depth { self.bottom(fs, id, pc-1) }
                    else { self.start(id, prev.kind) },
                None => false,
            }
        }
    }

    pub open spec fn guarded(self, fs: Seq<Function>, id: usize, pc: int) -> bool {
        let ins = fs[id as int].code@[pc];
        match ins.kind {
            Kind::Op(15) => ins.depth == 3 && self.bottom(fs, id, pc),
            Kind::Op(16 | 17 | 18 | 21) => ins.depth == 2 && self.bottom(fs, id, pc),
            Kind::Local(Local::Set(i)) => self.slot(id, i) ==>
                ins.depth == 1 && self.bottom(fs, id, pc),
            Kind::Call(child) => child < id && child != self.row
                && (child == self.message ==> ins.depth == 2 && self.bottom(fs, id, pc)),
            _ => true,
        }
    }

    pub open spec fn checked(self, fs: Seq<Function>, id: usize, end: int) -> bool
        decreases id, end,
    {
        &&& id < fs.len() && 0 <= end <= fs[id as int].code@.len()
        &&& (id == self.row ==> fs[id as int].args == 5)
        &&& (id == self.message ==> fs[id as int].args == 2)
        &&& (id == self.layout ==> fs[id as int].args == 3)
        &&& end > 0 ==> {
            &&& self.checked(fs, id, end-1)
            &&& self.guarded(fs, id, end-1)
            &&& match fs[id as int].code@[end-1].kind {
                Kind::Call(child) => child < id && self.checked(fs, child, fs[child as int].code@.len() as int),
                _ => true,
            }
        }
    }
}
}

impl Writers {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        ensures ok == self.slot(id, slot),
    ))]
    fn writable(&self, id: usize, slot: usize) -> bool {
        (id == self.row && matches!(slot, 1 | 12 | 20))
            || (id == self.layout && slot == 6) || (id == self.message && slot == 0)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        ensures ok ==> self.checked(fs@, id, fs@[id as int].code@.len() as int),
        decreases id,
    ))]
    fn check_calls(&self, fs: &[Function], id: usize) -> bool {
        if id >= fs.len() { return false; }
        let f = &fs[id];
        if (id == self.row && f.args != 5) || (id == self.message && f.args != 2)
            || (id == self.layout && f.args != 3) { return false; }
        let mut pc = 0;
        let mut bottom = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant id < fs.len(), f == &fs@[id as int], pc <= f.code.len(),
                id == self.row ==> f.args == 5, id == self.message ==> f.args == 2,
                id == self.layout ==> f.args == 3,
                bottom == self.bottom(fs@, id, pc as int),
                self.checked(fs@, id, pc as int),
            decreases f.code.len() - pc,
        ))]
        while pc < f.code.len() {
            let ins = f.code[pc];
            let Some((take, _)) = crate::procedure::stack_effect(
                ins.kind, id, f.slots, fs, &crate::procedure::PRIMITIVES,
            ) else { return false; };
            match ins.kind {
                Kind::Op(15) => if ins.depth != 3 || !bottom { return false; },
                Kind::Op(16 | 17 | 18 | 21) => if ins.depth != 2 || !bottom { return false; },
                Kind::Local(Local::Set(i)) => {
                    if self.writable(id, i) && (ins.depth != 1 || !bottom) { return false; }
                }
                Kind::Call(child) => {
                    if child >= id || child == self.row
                        || (child == self.message && (ins.depth != 2 || !bottom))
                        || !self.check_calls(fs, child) { return false; }
                }
                _ => {}
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.guarded(fs@, id, pc as int));
                assert(self.checked(fs@, id, pc+1));
            }
            if take >= ins.depth {
                bottom = match ins.kind {
                    Kind::Text { .. } | Kind::Op(12) => true,
                    Kind::Local(Local::Get(i)) => self.writable(id, i),
                    _ => false,
                };
            }
            pc += 1;
        }
        true
    }

    /// Check all branches of the decoded row and every function it calls.
    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        ensures ok ==> self.checked(fs@, self.row, fs@[self.row as int].code@.len() as int)
            && crate::procedure::valid_program(fs@, crate::procedure::PRIMITIVES@)
            && self.message < self.layout < self.row,
    ))]
    pub fn check(&self, fs: &[Function]) -> bool {
        self.message < self.layout && self.layout < self.row
            && crate::procedure::check_program(fs, &crate::procedure::PRIMITIVES).is_ok()
            && self.check_calls(fs, self.row)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::procedure::{effect, valid_program, PRIMITIVES, Point, transition};

pub open spec fn other(word: ReplayWord, table: u64, limit: nat) -> bool {
    word.value < table || limit <= word.value
}

impl Writers {
    pub proof fn at(self, fs: Seq<Function>, id: usize, end: int, pc: int)
        requires self.checked(fs, id, end), 0 <= pc < end,
        ensures self.guarded(fs, id, pc),
            match fs[id as int].code@[pc].kind {
                Kind::Call(child) => child < id && self.checked(fs, child, fs[child as int].code@.len() as int),
                _ => true,
            },
        decreases end,
    {
        if pc < end-1 { self.at(fs, id, end-1, pc); }
    }

    pub open spec fn frame(self, fs: Seq<Function>, id: usize, pc: int, base: usize,
        stack: Seq<ReplayWord>, slots: Seq<ReplayWord>, table: u64, limit: nat) -> bool {
        let f = fs[id as int];
        &&& self.checked(fs, id, f.code@.len() as int)
        &&& 0 <= pc < f.code@.len() && slots.len() == f.slots
        &&& stack.len() == base + f.code@[pc].depth
        &&& forall |i:usize| i < slots.len() && #[trigger] self.slot(id, i)
            ==> other(slots[i as int], table, limit)
        &&& stack.len() > base && self.bottom(fs, id, pc) ==> other(stack[base as int], table, limit)
    }

    /// Holds before dispatch, without assuming any remaining fuel or
    /// success of the write. Includes the final failed instruction.
    pub proof fn destination(self, fs: Seq<Function>, id: usize, pc: int, base: usize,
        stack: Seq<ReplayWord>, slots: Seq<ReplayWord>, table: u64, limit: nat)
        requires self.frame(fs, id, pc, base, stack, slots, table, limit),
        ensures outside_fields(fs[id as int].code@[pc].kind, stack, base, table, limit),
    {
        self.at(fs, id, fs[id as int].code@.len() as int, pc);
        match fs[id as int].code@[pc].kind {
            Kind::Op(15) => { assert(stack.len()-3 == base); }
            Kind::Op(16 | 17 | 18 | 21) => { assert(stack.len()-2 == base); }
            _ => {}
        }
    }

    /// For successful moves, use the stack prefix below the consumed
    /// operands. Only local loads and fresh allocations can originate a
    /// writable bottom. Control jumps arrive at depth zero.
    pub proof fn advance(self, fs: Seq<Function>, id: usize, a: Point, b: Point, base: usize,
        stack: Seq<ReplayWord>, slots: Seq<ReplayWord>, post: Seq<ReplayWord>, locals: Seq<ReplayWord>,
        table: u64, limit: nat, take: usize, give: usize)
        requires valid_program(fs, PRIMITIVES@), id < fs.len(), fs[id as int].code@.len() <= usize::MAX,
            self.frame(fs, id, a.pc as int, base, stack, slots, table, limit),
            transition(fs, PRIMITIVES@, id as int, a, b),
            stack.len() == base + a.height, post.len() == base + b.height,
            crate::control::frame_prefix(stack, post, (stack.len()-take) as nat),
            ({
                let k = fs[id as int].code@[a.pc as int].kind;
                &&& effect(k, id as int, fs[id as int].slots, fs, PRIMITIVES@) == Some((take, give))
                &&& match k {
                    Kind::Local(op) => post == crate::control::local_stack(op, stack, slots)
                        && locals == crate::control::local_slots(op, stack, slots),
                    Kind::Text { .. } | Kind::Op(12) => locals == slots && post.len() > 0
                        && limit <= post.last().value,
                    _ => locals == slots,
                }
            }),
        ensures self.frame(fs, id, b.pc as int, base, post, locals, table, limit),
    {
        let f = fs[id as int];
        let k = f.code@[a.pc as int].kind;
        self.at(fs, id, f.code@.len() as int, a.pc as int);
        crate::procedure::next_depth(fs, PRIMITIVES@, id as int, a.pc, a.truth, take, give);
        assert(crate::procedure::destination(f.code@, b.pc as int, b.height as int));
        assert forall |i:usize| i < locals.len() && #[trigger] self.slot(id, i)
            implies other(locals[i as int], table, limit)
        by {
            if k == Kind::Local(Local::Set(i)) {
                assert(stack.len() == base + 1);
                assert(locals[i as int] == stack[base as int]);
            } else {
                assert(locals[i as int] == slots[i as int]);
            }
        }
        if post.len() > base && self.bottom(fs, id, b.pc as int) {
            match k {
                Kind::If(_) | Kind::Loop | Kind::Else(_) | Kind::Break(_) | Kind::End(_)
                    | Kind::Return | Kind::Finish => { assert(false); }
                _ => {}
            }
            assert(b.pc == a.pc + 1);
            if take < a.height {
                let n = stack.len()-take;
                assert(stack.take(n)[base as int] == stack[base as int]);
                assert(post.take(n)[base as int] == post[base as int]);
                assert(self.bottom(fs, id, a.pc as int));
            } else {
                assert(self.start(id, k));
                match k {
                    Kind::Local(Local::Get(i)) => {
                        assert(self.slot(id, i));
                        assert(post[base as int] == slots[i as int]);
                    }
                    _ => {
                        assert(matches!(k, Kind::Text { .. } | Kind::Op(12)));
                        buffer_arity(k);
                        assert(take == 0 && give == 1);
                        assert(post.len() == base + 1);
                    }
                }
            }
            assert(other(post[base as int], table, limit));
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
impl Writers {
    pub proof fn enter_row(self, fs: Seq<Function>, base: usize, stack: Seq<ReplayWord>,
        slots: Seq<ReplayWord>, table: u64, limit: nat)
        requires valid_program(fs, PRIMITIVES@), self.message < self.layout < self.row < fs.len(),
            self.checked(fs, self.row, fs[self.row as int].code@.len() as int),
            stack.len() == base, slots.len() == fs[self.row as int].slots,
            slots[0].value == table, slots[1].value < table,
            forall |i:int| 5 <= i < slots.len() ==> #[trigger] slots[i].value == 0,
        ensures self.frame(fs, self.row, 0, base, stack, slots, table, limit),
    {
        assert(crate::procedure::valid_function(fs, PRIMITIVES@, self.row as int));
        assert forall |i:usize| i < slots.len() && #[trigger] self.slot(self.row, i)
            implies other(slots[i as int], table, limit)
        by { if i != 1 { assert(slots[i as int].value == 0); } }
    }

    /// Arguments occupy the initial slots. A helper other than on_line
    /// has no writable arguments, and all non-arguments start at zero.
    pub proof fn enter_helper(self, fs: Seq<Function>, id: usize, pc: int, base: usize,
        stack: Seq<ReplayWord>, slots: Seq<ReplayWord>, table: u64, limit: nat,
        child: usize, child_base: usize, suspended: Seq<ReplayWord>, initial: Seq<ReplayWord>)
        requires valid_program(fs, PRIMITIVES@), self.message < self.layout < self.row,
            table > 0, id < fs.len(), child < fs.len(),
            self.frame(fs, id, pc, base, stack, slots, table, limit),
            fs[id as int].code@[pc].kind == Kind::Call(child),
            child_base == suspended.len(), child_base + fs[child as int].args == stack.len(),
            initial.len() == fs[child as int].slots,
            forall |i:int| 0 <= i < initial.len() ==> #[trigger] initial[i].value ==
                if i < fs[child as int].args { stack[child_base+i].value } else { 0u64 },
        ensures self.frame(fs, child, 0, child_base, suspended, initial, table, limit),
    {
        self.at(fs, id, fs[id as int].code@.len() as int, pc);
        assert(crate::procedure::valid_function(fs, PRIMITIVES@, child as int));
        assert forall |i:usize| i < initial.len() && #[trigger] self.slot(child, i)
            implies other(initial[i as int], table, limit)
        by {
            if child == self.message {
                assert(child_base == base);
                assert(initial[0].value == stack[base as int].value);
            } else { assert(initial[i as int].value == 0); }
        }
    }

    /// Use the heap allocator's returned handle, even when several
    /// successful allocations have occurred since the field scan.
    pub proof fn fresh(kind: Kind, bytes: Seq<u8>, h: &ReplayHeap, next: &ReplayHeap,
        base: usize, stack: Seq<ReplayWord>, post: Seq<ReplayWord>, fuel: usize, left: usize)
        requires matches!(kind, Kind::Text { .. } | Kind::Op(12)), h.valid(),
            buffer_transition(kind, bytes, h, next, base, stack, post, fuel, left, Ok(())),
        ensures post.len() > 0, post.last().value == h.words().len(),
    {
        buffer_arity(kind);
        let r = choose |r| #[trigger] buffer_completion(kind, bytes, h, next, stack, post,
            fuel, left, r, Ok(()));
        assert(r is Ok);
        match kind {
            Kind::Text { start, end } => {
                assert(start <= end <= bytes.len());
                let a = choose |a| #[trigger] crate::procedure::issued(a) == r
                    && h.allocate_effect(next, bytes.subrange(start as int, end as int), a);
                assert(a is Ok);
            }
            _ => {
                let a = choose |a| #[trigger] crate::procedure::issued(a) == r
                    && h.allocate_effect(next, seq![], a);
                assert(a is Ok);
            }
        }
        assert(r == returned(h.words().len() as u64));
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
impl Writers {
    /// Compose the static check and the actual VM postcondition. The
    /// caller supplies the frame invariant, not a write-address oracle.
    pub proof fn record(self, fs: Seq<Function>, id: usize, pc: int, base: usize,
        stack: Seq<ReplayWord>, slots: Seq<ReplayWord>, table: u64, path: Seq<ReplayHeap>,
        bytes: Seq<u8>, next: &ReplayHeap, post: Seq<ReplayWord>, fuel: usize, left: usize,
        result: Option<Result<(), crate::procedure::DataFault<crate::procedure::BufferFault>>>)
        requires field_history(path, table), next.valid(), id < fs.len(),
            self.frame(fs, id, pc, base, stack, slots, table, path[0].words().len()),
            ({
                let k = fs[id as int].code@[pc].kind;
                &&& result.is_some() == crate::procedure::buffer_kind(k)
                &&& result.is_none() ==> *next == path.last()
                &&& result.is_some() ==> buffer_transition(k, bytes, &path.last(), next,
                    base, stack, post, fuel, left, result.unwrap())
            }),
        ensures field_history(if result.is_some() { path.push(*next) } else { path }, table),
            retains(&path[0], next, table, path[0].words().len()),
            ({
                let k = fs[id as int].code@[pc].kind;
                matches!(k, Kind::Text { .. } | Kind::Op(12)) && result == Some(Ok(())) ==>
                    post.len() > 0 && path[0].words().len() <= post.last().value
            }),
    {
        let k = fs[id as int].code@[pc].kind;
        self.destination(fs, id, pc, base, stack, slots, table, path[0].words().len());
        record_buffer_step(path, table, k, bytes, next, base, stack, post, fuel, left, result);
        if matches!(k, Kind::Text { .. } | Kind::Op(12)) && result == Some(Ok(())) {
            preserve_fields(path, table, (path.len()-1) as nat);
            assert(path[path.len()-1] == path.last());
            Self::fresh(k, bytes, &path.last(), next, base, stack, post, fuel, left);
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::control::{frame_prefix, ReplayProgress};
use crate::procedure::{ReplayState, point, arrived, dispatch_step, step_result, buffer_kind};

/// The host saves the caller's locals and PC. Its stack here is a ghost
/// snapshot from before argument transfer, not a second physical stack.
pub struct RowFrame {
    pub id: usize,
    pub vm: ReplayState,
    pub slots: Seq<ReplayWord>,
}

pub struct RowPoint {
    pub active: RowFrame,
    pub callers: Seq<RowFrame>,
    pub heaps: Seq<ReplayHeap>,
}

impl RowFrame {
    pub open spec fn kind(self, fs: Seq<Function>) -> Kind {
        fs[self.id as int].code@[self.vm.frame.pc as int].kind
    }

    pub open spec fn live(self, fs: Seq<Function>, w: Writers, t: u64, limit: nat) -> bool {
        &&& self.id < fs.len()
        &&& w.frame(fs, self.id, self.vm.frame.pc as int, self.vm.frame.base,
            self.vm.stack, self.slots, t, limit)
    }

    /// Each link names the exact Call instruction to resume. Crossing a
    /// link uses only the words below the arguments, including K5 origins.
    pub open spec fn saved(self, fs: Seq<Function>, w: Writers, t: u64, limit: nat,
        parents: Seq<RowFrame>, outer: Seq<ReplayWord>) -> bool
        decreases parents.len(),
    {
        let base = self.vm.frame.base;
        if parents.len() == 0 {
            self.id == w.row && base == outer.len() && self.vm.stack.take(base as int) == outer
        } else {
            let p = parents.last();
            &&& p.live(fs, w, t, limit)
            &&& p.kind(fs) == Kind::Call(self.id)
            &&& base + fs[self.id as int].args == p.vm.stack.len()
            &&& p.vm.frame.base <= base && self.vm.frame.depth == p.vm.frame.depth + 1
            &&& self.vm.fuel <= p.vm.fuel
            &&& frame_prefix(p.vm.stack, self.vm.stack, base as nat)
            &&& p.saved(fs, w, t, limit, parents.drop_last(), outer)
        }
    }

    proof fn still_saved(self, fs: Seq<Function>, w: Writers, t: u64, limit: nat,
        parents: Seq<RowFrame>, outer: Seq<ReplayWord>, next: RowFrame)
        requires self.saved(fs, w, t, limit, parents, outer),
            self.id == next.id, self.vm.frame.base == next.vm.frame.base,
            self.vm.frame.depth == next.vm.frame.depth, next.vm.fuel <= self.vm.fuel,
            frame_prefix(self.vm.stack, next.vm.stack, self.vm.frame.base as nat),
        ensures next.saved(fs, w, t, limit, parents, outer),
    {}

    proof fn depth(self, fs: Seq<Function>, w: Writers, t: u64, limit: nat)
        requires self.live(fs, w, t, limit), valid_program(fs, PRIMITIVES@),
        ensures arrived(fs, PRIMITIVES@, self.id as int, point(self.vm)),
    {
        let id = self.id as int;
        let pc = self.vm.frame.pc as int;
        assert(crate::procedure::valid_function(fs, PRIMITIVES@, id));
        assert(crate::procedure::valid_row(fs, PRIMITIVES@, id, pc));
        match self.kind(fs) { Kind::Return | Kind::Finish => {}, _ => {} }
    }
}

impl RowPoint {
    pub open spec fn safe(self, fs: Seq<Function>, w: Writers, t: u64,
        first: ReplayHeap, outer: Seq<ReplayWord>) -> bool {
        &&& field_history(self.heaps, t) && self.heaps[0] == first
        &&& self.active.live(fs, w, t, first.words().len())
        &&& self.active.saved(fs, w, t, first.words().len(), self.callers, outer)
    }

    /// Use the same entry contract as the host, including argument origins.
    pub open spec fn call(self, fs: Seq<Function>, next: RowPoint) -> bool {
        let p = self.active;
        let c = next.active;
        &&& p.kind(fs) == Kind::Call(c.id)
        &&& crate::procedure::entered(fs, p.id, c.id, p.vm, c.vm, c.slots)
        &&& next.callers == self.callers.push(p) && next.heaps == self.heaps
    }

    /// The child's return dispatch is followed by the parent's dispatch
    /// on the same stack and residual fuel, with no data instruction.
    pub open spec fn resume(self, fs: Seq<Function>, next: RowPoint) -> bool {
        let c = self.active;
        let p = self.callers.last();
        let ready = ReplayState { frame: p.vm.frame, ..c.vm };
        &&& self.callers.len() > 0 && next.callers == self.callers.drop_last()
        &&& self.heaps == next.heaps
        &&& matches!(c.kind(fs), Kind::Return | Kind::Finish)
        &&& step_result::<()>(fs, c.id as int, c.vm, c.vm, Ok(ReplayProgress::Returned))
        &&& next.active.id == p.id && next.active.slots == p.slots
        &&& step_result::<()>(fs, p.id as int, ready, next.active.vm, Ok(ReplayProgress::Moved))
    }
}

proof fn shorter_prefix(a: Seq<ReplayWord>, b: Seq<ReplayWord>, n: nat, k: nat)
    requires frame_prefix(a, b, n), k <= n,
    ensures frame_prefix(a, b, k),
{
    assert(ext_equal(a.take(n as int).take(k as int), a.take(k as int)));
    assert(ext_equal(b.take(n as int).take(k as int), b.take(k as int)));
}
}

#[cfg(verus_keep_ghost)]
verus! {
impl RowPoint {
    proof fn push(self, fs: Seq<Function>, w: Writers, t: u64, first: ReplayHeap,
        outer: Seq<ReplayWord>, next: RowPoint)
        requires valid_program(fs, PRIMITIVES@), w.message < w.layout < w.row, t > 0,
            self.safe(fs, w, t, first, outer), self.call(fs, next),
        ensures next.safe(fs, w, t, first, outer),
    {
        let p = self.active;
        let c = next.active;
        let base = c.vm.frame.base;
        let limit = first.words().len();
        p.depth(fs, w, t, limit);
        assert(p.kind(fs) == Kind::Call(c.id));
        assert(p.vm.frame.base <= base);
        assert forall |i:int| 0 <= i < c.slots.len() implies #[trigger] c.slots[i].value ==
            if i < fs[c.id as int].args { p.vm.stack[base+i].value } else { 0u64 }
        by { assert(c.slots[i] == next.active.slots[i]); }
        w.enter_helper(fs, p.id, p.vm.frame.pc as int, p.vm.frame.base, p.vm.stack, p.slots,
            t, limit, c.id, base, c.vm.stack, c.slots);
        assert(ext_equal(c.vm.stack.take(base as int), c.vm.stack));
        assert(ext_equal(next.callers.drop_last(), self.callers));
        assert(next.callers.last() == p);
        assert(c.saved(fs, w, t, limit, next.callers, outer));
    }

    proof fn pop(self, fs: Seq<Function>, w: Writers, t: u64, first: ReplayHeap,
        outer: Seq<ReplayWord>, next: RowPoint)
        requires valid_program(fs, PRIMITIVES@),
            forall |i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].code@.len() <= usize::MAX,
            self.safe(fs, w, t, first, outer), self.resume(fs, next),
        ensures next.safe(fs, w, t, first, outer),
            next.active.vm.stack == self.active.vm.stack,
            next.active.vm.stack.len() == self.active.vm.frame.base + 1,
    {
        let p = self.callers.last();
        let c = self.active;
        let b = next.active;
        let limit = first.words().len();
        let base = c.vm.frame.base;
        let args = fs[c.id as int].args;
        c.depth(fs, w, t, limit);
        dispatch_step::<()>(fs, PRIMITIVES@, c.id as int, c.vm, c.vm, c.vm,
            Ok(ReplayProgress::Returned));
        assert(p.live(fs, w, t, limit));
        p.depth(fs, w, t, limit);
        let ready = ReplayState { frame: p.vm.frame, ..c.vm };
        assert(p.kind(fs) == Kind::Call(c.id));
        assert(crate::procedure::prepared(fs, PRIMITIVES@, p.id as int, p.vm, ready));
        dispatch_step::<()>(fs, PRIMITIVES@, p.id as int, p.vm, ready, b.vm, Ok(ReplayProgress::Moved));
        assert(b.vm.stack == c.vm.stack);
        shorter_prefix(p.vm.stack, b.vm.stack, base as nat, p.vm.frame.base as nat);
        w.advance(fs, p.id, point(p.vm), point(b.vm), p.vm.frame.base,
            p.vm.stack, p.slots, b.vm.stack, b.slots, t, limit, args, 1);
        p.still_saved(fs, w, t, limit, next.callers, outer, b);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
impl RowPoint {
    /// Snapshot between data execution and dispatch. For non-buffer host
    /// operations retain only the stack shape from delivered / numeric /
    /// raw completion. The returned word can have any value and origin.
    pub open spec fn moved(self, fs: Seq<Function>, bytes: Seq<u8>,
        next: RowPoint, ready: ReplayState) -> bool {
        let a = self.active;
        let b = next.active;
        let k = a.kind(fs);
        let base = a.vm.frame.base;
        let pre = a.vm.stack;
        let h = self.heaps.last();
        let post = next.heaps.last();
        &&& self.callers == next.callers && a.id == b.id
        &&& crate::procedure::committed::<()>(fs, PRIMITIVES@, a.id as int, a.vm, ready, b.vm)
        &&& if buffer_kind(k) {
            &&& next.heaps == self.heaps.push(post) && post.valid()
            &&& buffer_transition(k, bytes, &h, &post, base, pre, ready.stack,
                a.vm.fuel, ready.fuel, Ok(()))
        } else { next.heaps == self.heaps }
        &&& match k {
            Kind::Call(_) => false,
            Kind::Local(op) => ready.stack == crate::control::local_stack(op, pre, a.slots)
                && b.slots == crate::control::local_slots(op, pre, a.slots),
            Kind::Op(i) if !buffer_kind(k) => {
                let n = pre.len()-PRIMITIVES@[i as int].1;
                &&& b.slots == a.slots
                &&& ready.stack == if PRIMITIVES@[i as int].2 == 1 {
                    pre.take(n).push(ready.stack.last())
                } else { pre.take(n) }
            }
            _ => b.slots == a.slots,
        }
    }

    proof fn advance_row(self, fs: Seq<Function>, w: Writers, t: u64, first: ReplayHeap,
        outer: Seq<ReplayWord>, bytes: Seq<u8>, next: RowPoint, ready: ReplayState)
        requires valid_program(fs, PRIMITIVES@),
            forall |i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].code@.len() <= usize::MAX,
            self.safe(fs, w, t, first, outer), self.moved(fs, bytes, next, ready),
        ensures next.safe(fs, w, t, first, outer),
    {
        let a = self.active;
        let b = next.active;
        let k = a.kind(fs);
        let id = a.id as int;
        let limit = first.words().len();
        let base = a.vm.frame.base;
        let pre = a.vm.stack;
        let post = b.vm.stack;
        a.depth(fs, w, t, limit);
        dispatch_step::<()>(fs, PRIMITIVES@, id, a.vm, ready, b.vm, Ok(ReplayProgress::Moved));
        let (take, give) = effect(k, id, fs[id].slots, fs, PRIMITIVES@).unwrap();
        let n = pre.len()-take;
        let h = self.heaps.last();
        let after = next.heaps.last();
        if buffer_kind(k) {
            w.record(fs, a.id, a.vm.frame.pc as int, base, pre, a.slots, t, self.heaps,
                bytes, &after, ready.stack, a.vm.fuel, ready.fuel, Some(Ok(())));
            let r = choose |r| #[trigger] buffer_completion(k, bytes, &h, &after, pre,
                ready.stack, a.vm.fuel, ready.fuel, r, Ok(()));
            assert(crate::procedure::data_cost(k, PRIMITIVES@).unwrap().0 == take);
            assert(post == ready.stack);
            assert(ext_equal(post.take(n), pre.take(n)));
        } else {
            match k {
                Kind::Local(op) => {
                    assert(post == ready.stack);
                    match op { Local::Set(_) => {}, _ => {} }
                }
                Kind::Op(_) => { assert(post == ready.stack); }
                Kind::If(_) => { assert(post == pre.drop_last()); }
                _ => { assert(post == pre); }
            }
            assert(ext_equal(post.take(n), pre.take(n)));
        }
        shorter_prefix(pre, post, n as nat, base as nat);
        w.advance(fs, a.id, point(a.vm), point(b.vm), base, pre, a.slots, post, b.slots,
            t, limit, take, give);
        a.still_saved(fs, w, t, limit, self.callers, outer, b);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Finite prefix, stopped at any instruction boundary (including inside
/// a helper). Only ordinary moves use an intermediate data-step snapshot.
pub struct RowTrace {
    pub points: Seq<RowPoint>,
    pub ready: Seq<ReplayState>,
}

impl RowTrace {
    pub open spec fn edge(self, fs: Seq<Function>, bytes: Seq<u8>, i: int) -> bool {
        let a = self.points[i];
        let b = self.points[i+1];
        a.call(fs, b) || a.resume(fs, b) || a.moved(fs, bytes, b, self.ready[i])
    }

    pub open spec fn replay(self, fs: Seq<Function>, w: Writers,
        first: ReplayHeap, bytes: Seq<u8>) -> bool {
        let start = self.points[0];
        &&& valid_program(fs, PRIMITIVES@) && w.message < w.layout < w.row < fs.len()
        &&& w.checked(fs, w.row, fs[w.row as int].code@.len() as int)
        &&& forall |i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].code@.len() <= usize::MAX
        &&& self.points.len() == self.ready.len()+1 && start.heaps == seq![first]
        &&& start.callers.len() == 0
        &&& forall |i:int| 0 <= i < self.ready.len() ==> #[trigger] self.edge(fs, bytes, i)
    }

    pub open spec fn observed(self, fs: Seq<Function>, w: Writers, t: u64,
        first: ReplayHeap, bytes: Seq<u8>) -> bool {
        let a = self.points[0].active;
        &&& self.replay(fs, w, first, bytes) && first.valid() && t > 0
        &&& a.id == w.row && a.vm.frame.pc == 0
        &&& a.vm.stack.len() == a.vm.frame.base && a.slots.len() == fs[w.row as int].slots
        &&& a.slots[0].value == t && a.slots[1].value < t
        &&& forall |i:int| 5 <= i < a.slots.len() ==> #[trigger] a.slots[i].value == 0
    }

    pub proof fn prefix(self, fs: Seq<Function>, w: Writers, t: u64,
        first: ReplayHeap, bytes: Seq<u8>, n: nat)
        requires self.observed(fs, w, t, first, bytes), n < self.points.len(),
        ensures self.points[n as int].safe(fs, w, t, first, self.points[0].active.vm.stack),
        decreases n,
    {
        let b = self.points[n as int];
        let outer = self.points[0].active.vm.stack;
        if n == 0 {
            let a = b.active;
            w.enter_row(fs, a.vm.frame.base, outer, a.slots, t, first.words().len());
            assert(ext_equal(outer.take(a.vm.frame.base as int), outer));
            assert(a.saved(fs, w, t, first.words().len(), b.callers, outer));
            assert(field_history(b.heaps, t));
        } else {
            let i = n-1;
            self.prefix(fs, w, t, first, bytes, i as nat);
            assert(self.edge(fs, bytes, i));
            let p = self.points[i];
            if p.call(fs, b) {
                p.push(fs, w, t, first, outer, b);
            } else if p.resume(fs, b) {
                p.pop(fs, w, t, first, outer, b);
            } else {
                p.advance_row(fs, w, t, first, outer, bytes, b, self.ready[i]);
            }
        }
    }

    /// Errors terminate the prefix. A buffer operation may already have
    /// changed the heap before failing to deliver its result.
    pub proof fn stopped(self, fs: Seq<Function>, w: Writers, t: u64,
        first: ReplayHeap, bytes: Seq<u8>, after: &ReplayHeap, stack: Seq<ReplayWord>,
        left: usize, failure: Option<crate::procedure::DataFault<crate::procedure::BufferFault>>)
        requires self.observed(fs, w, t, first, bytes), after.valid(),
            ({
                let end = self.points.last();
                let a = end.active;
                match failure {
                    None => *after == end.heaps.last(),
                    Some(e) => buffer_kind(a.kind(fs)) && buffer_transition(a.kind(fs), bytes,
                        &end.heaps.last(), after, a.vm.frame.base, a.vm.stack, stack,
                        a.vm.fuel, left, Err(e)),
                }
            }),
        ensures retains(&first, after, t, first.words().len()),
    {
        self.prefix(fs, w, t, first, bytes, self.ready.len());
        let end = self.points.last();
        let a = end.active;
        match failure {
            Some(e) => w.record(fs, a.id, a.vm.frame.pc as int, a.vm.frame.base,
                a.vm.stack, a.slots, t, end.heaps, bytes, after, stack, a.vm.fuel, left, Some(Err(e))),
            None => {
                preserve_fields(end.heaps, t, (end.heaps.len()-1) as nat);
                assert(end.heaps[end.heaps.len()-1] == *after);
            }
        }
    }
}
}

const ROUND: [Kind;56] = {
    use Kind::{Local as L, Op};
    use Local::{Get,Push,Set};
    [
        L(Get(1)),L(Get(11)),Op(6),L(Set(12)),
        L(Get(12)),L(Push(1)),Op(6),L(Get(2)),Op(4),L(Push(1)),Op(5),
        L(Get(12)),L(Push(1)),Op(7),Op(8),L(Set(12)),
        L(Get(12)),L(Get(2)),Op(1),L(Set(14)),
        L(Get(12)),L(Get(2)),Op(9),L(Get(14)),Op(9),L(Set(16)),
        L(Get(21)),L(Get(12)),L(Get(16)),Op(8),L(Push(u64::MAX)),Op(9),Op(8),L(Set(21)),
        L(Get(22)),L(Get(12)),L(Get(16)),Op(8),L(Get(12)),Op(9),Op(8),L(Set(22)),
        L(Get(23)),L(Get(12)),L(Get(16)),Op(8),L(Get(16)),Op(9),Op(8),L(Set(23)),
        L(Get(24)),L(Get(12)),L(Get(16)),Op(7),Op(8),L(Set(24)),
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==>
    trial_round_code(fs@,id,p as int)))]
fn check_trial_round(fs: &[Function], id: usize, p: usize) -> bool {
    if id >= fs.len() || fs[id].args != 8 || fs[id].slots != 27 { return false; }
    let c = &fs[id].code;
    if p > c.len() || c.len()-p < 56 { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=56, p+56<=c.len(), c@ == fs@[id as int].code@,
            forall |j:int| 0<=j<i ==> #[trigger] c@[p+j].kind == ROUND@[j],
        decreases 56-i,
    ))]
    while i < 56 {
        let same = match (c[p+i].kind,ROUND[i]) {
            (Kind::Op(a),Kind::Op(b)) => a==b,
            (Kind::Local(Local::Get(a)),Kind::Local(Local::Get(b))) => a==b,
            (Kind::Local(Local::Set(a)),Kind::Local(Local::Set(b))) => a==b,
            (Kind::Local(Local::Push(a)),Kind::Local(Local::Push(b))) => a==b,
            _ => false,
        };
        if !same { return false; }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn trial_round_code(fs: Seq<Function>,id:usize,p:int)->bool {
    &&& id<fs.len() && fs[id as int].args==8 && fs[id as int].slots==27
    &&& 0<=p && p+56<=fs[id as int].code@.len()
    &&& forall |j:int| 0<=j<56 ==> #[trigger] fs[id as int].code@[p+j].kind == ROUND@[j]
}

pub closed spec fn trial_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len() && fs[id as int].args == 4 && fs[id as int].slots == 4 && c.len() == 28
    &&& c[0].kind == Kind::Local(Local::Get(1)) && c[1].kind == Kind::Local(Local::Get(2))
    &&& c[2].kind == Kind::Op(7) && c[3].kind == Kind::If(13)
    &&& c[4].kind == Kind::Local(Local::Get(0)) && c[5].kind == Kind::Local(Local::Push(1))
    &&& c[6].kind == Kind::Local(Local::Get(3)) && c[7].kind == Kind::Local(Local::Push(2))
    &&& c[8].kind == Kind::Op(0) && c[9].kind == Kind::Op(5) && c[10].kind == Kind::Op(8)
    &&& c[11].kind == Kind::Local(Local::Set(0)) && c[12].kind == Kind::End(None)
    &&& c[13].kind == Kind::Local(Local::Get(1)) && c[14].kind == Kind::Local(Local::Get(2))
    &&& c[15].kind == Kind::Op(8) && c[16].kind == Kind::Local(Local::Get(2))
    &&& c[17].kind == Kind::Op(9) && c[18].kind == Kind::If(26)
    &&& c[19].kind == Kind::Local(Local::Get(0)) && c[20].kind == Kind::Local(Local::Push(1))
    &&& c[21].kind == Kind::Local(Local::Get(3))
    &&& c[22].kind == Kind::Op(5) && c[23].kind == Kind::Op(8)
    &&& c[24].kind == Kind::Local(Local::Set(0)) && c[25].kind == Kind::End(None)
    &&& c[26].kind == Kind::Local(Local::Get(0)) && c[27].kind == Kind::Finish
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> trial_code(fs@, id)))]
pub fn check_trial_slots(fs: &[Function], id: usize) -> bool {
    use Local::{Get, Push, Set};
    if id >= fs.len() || fs[id].args != 4 || fs[id].slots != 4 { return false; }
    let c = &fs[id].code;
    c.len() == 28
        && matches!(c[0].kind, Kind::Local(Get(1))) && matches!(c[1].kind, Kind::Local(Get(2)))
        && matches!(c[2].kind, Kind::Op(7)) && matches!(c[3].kind, Kind::If(13))
        && matches!(c[4].kind, Kind::Local(Get(0))) && matches!(c[5].kind, Kind::Local(Push(1)))
        && matches!(c[6].kind, Kind::Local(Get(3))) && matches!(c[7].kind, Kind::Local(Push(2)))
        && matches!(c[8].kind, Kind::Op(0)) && matches!(c[9].kind, Kind::Op(5))
        && matches!(c[10].kind, Kind::Op(8)) && matches!(c[11].kind, Kind::Local(Set(0)))
        && matches!(c[12].kind, Kind::End(None)) && matches!(c[13].kind, Kind::Local(Get(1)))
        && matches!(c[14].kind, Kind::Local(Get(2))) && matches!(c[15].kind, Kind::Op(8))
        && matches!(c[16].kind, Kind::Local(Get(2))) && matches!(c[17].kind, Kind::Op(9))
        && matches!(c[18].kind, Kind::If(26)) && matches!(c[19].kind, Kind::Local(Get(0)))
        && matches!(c[20].kind, Kind::Local(Push(1))) && matches!(c[21].kind, Kind::Local(Get(3)))
        && matches!(c[22].kind, Kind::Op(5)) && matches!(c[23].kind, Kind::Op(8))
        && matches!(c[24].kind, Kind::Local(Set(0))) && matches!(c[25].kind, Kind::End(None))
        && matches!(c[26].kind, Kind::Local(Get(0))) && matches!(c[27].kind, Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn trial_pair_code(fs: Seq<Function>, id: usize, child: usize,
    p: int, mask: int, g: u64) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len() && child < id && fs[id as int].args == 8 && fs[id as int].slots == 27
    &&& 0 <= p && p+10 <= c.len() && mask+1 < 27 && 0 <= mask && g <= 12
    &&& c[p].kind == Kind::Local(Local::Get(10))
    &&& c[p+1].kind == Kind::Local(Local::Get(mask as usize))
    &&& c[p+2].kind == Kind::Local(Local::Get(2))
    &&& c[p+3].kind == Kind::Local(Local::Push(g))
    &&& c[p+4].kind == Kind::Call(child)
    &&& c[p+5].kind == Kind::Local(Local::Get((mask+1) as usize))
    &&& c[p+6].kind == Kind::Local(Local::Get(2))
    &&& c[p+7].kind == Kind::Local(Local::Push((g+1) as u64))
    &&& c[p+8].kind == Kind::Call(child) && c[p+9].kind == Kind::Local(Local::Set(10))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==>
    trial_pair_code(fs@,id,child,p as int,mask as int,g)))]
pub fn check_trial_pair(fs: &[Function], id: usize, child: usize, p: usize, mask: usize, g: u64) -> bool {
    use Local::{Get, Push, Set};
    if id >= fs.len() || child >= id || fs[id].args != 8 || fs[id].slots != 27 { return false; }
    let c = &fs[id].code;
    mask < 26 && g <= 12 && p <= c.len() && c.len()-p >= 10
        && matches!(c[p].kind, Kind::Local(Get(10)))
        && matches!(c[p+1].kind, Kind::Local(Get(i)) if i == mask)
        && matches!(c[p+2].kind, Kind::Local(Get(2)))
        && matches!(c[p+3].kind, Kind::Local(Push(x)) if x == g)
        && matches!(c[p+4].kind, Kind::Call(i) if i == child)
        && matches!(c[p+5].kind, Kind::Local(Get(i)) if i == mask+1)
        && matches!(c[p+6].kind, Kind::Local(Get(2)))
        && matches!(c[p+7].kind, Kind::Local(Push(x)) if x == g+1)
        && matches!(c[p+8].kind, Kind::Call(i) if i == child)
        && matches!(c[p+9].kind, Kind::Local(Set(10)))
}

#[cfg(verus_keep_ghost)]
verus! {
/// Both long_div and sel_column_tables count from the Loop to the final increment.
spec fn counted_loop(fs: Seq<Function>, id: usize, head: int, tail: int, slot: usize, limit: u64) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len()
    &&& 0 <= head && head+7 < tail && tail+5 < c.len() && c.len() <= usize::MAX
    &&& c[head].kind == Kind::Loop
    &&& c[head+1].kind == Kind::Local(Local::Get(slot))
    &&& c[head+2].kind == Kind::Local(Local::Push(limit))
    &&& c[head+3].kind == Kind::Op(10)
    &&& c[head+4].kind == Kind::If((head+7) as usize)
    &&& c[head+5].kind == Kind::Break((tail+5) as usize)
    &&& c[head+6].kind == Kind::End(None)
    &&& c[tail].kind == Kind::Local(Local::Get(slot))
    &&& c[tail+1].kind == Kind::Local(Local::Push(1))
    &&& c[tail+2].kind == Kind::Op(0)
    &&& c[tail+3].kind == Kind::Local(Local::Set(slot))
    &&& c[tail+4].kind == Kind::End(Some(head as usize))
}

pub closed spec fn div_loop_code(fs: Seq<Function>, id: usize, head: int, tail: int) -> bool {
    &&& counted_loop(fs,id,head,tail,11,64)
    &&& fs[id as int].args == 8 && fs[id as int].slots == 27
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == div_loop_code(fs@,id,head as int,tail as int)))]
fn check_div_loop(fs: &[Function], id: usize, head: usize, tail: usize) -> bool {
    check_counted_loop(fs,id,head,tail,11,64) && fs[id].args == 8 && fs[id].slots == 27
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == counted_loop(fs@,id,head as int,tail as int,slot,limit),
    ok ==> id < fs.len()))]
fn check_counted_loop(fs: &[Function], id: usize, head: usize, tail: usize, slot: usize, limit: u64) -> bool {
    use Local::{Get, Push, Set};
    if id >= fs.len() { return false; }
    let c = &fs[id].code;
    head < tail && tail-head > 7 && tail < c.len() && c.len()-tail > 5
        && matches!(c[head].kind, Kind::Loop)
        && matches!(c[head+1].kind, Kind::Local(Get(i)) if i == slot)
        && matches!(c[head+2].kind, Kind::Local(Push(x)) if x == limit)
        && matches!(c[head+3].kind, Kind::Op(10))
        && matches!(c[head+4].kind, Kind::If(i) if i == head+7)
        && matches!(c[head+5].kind, Kind::Break(i) if i == tail+5)
        && matches!(c[head+6].kind, Kind::End(None))
        && matches!(c[tail].kind, Kind::Local(Get(i)) if i == slot)
        && matches!(c[tail+1].kind, Kind::Local(Push(1)))
        && matches!(c[tail+2].kind, Kind::Op(0))
        && matches!(c[tail+3].kind, Kind::Local(Set(i)) if i == slot)
        && matches!(c[tail+4].kind, Kind::End(Some(i)) if i == head)
}

#[cfg(verus_keep_ghost)]
verus! {
/// One visit to the guard. Only the true branch executes Break.
pub struct DivHead {
    pub at: Seq<ReplayState>,
}

impl DivHead {
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint) -> bool {
        let v = self.at;
        let l = a.active.slots;
        &&& v.len() == 6 && v[0] == a.active.vm
        &&& b.callers == a.callers && b.heaps == a.heaps && b.active.id == id && b.active.slots == l
        &&& step_result::<()>(fs,id as int,v[0],v[1],Ok(ReplayProgress::Moved))
        &&& parse_local(fs,id,v[1],v[2],l,l) && parse_local(fs,id,v[2],v[3],l,l)
        &&& blank_op(fs,id,v[3],v[4])
        &&& if v[4].stack.last().value != 0 {
            &&& step_result::<()>(fs,id as int,v[4],v[5],Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs,id as int,v[5],b.active.vm,Ok(ReplayProgress::Moved))
        } else {
            step_result::<()>(fs,id as int,v[4],b.active.vm,Ok(ReplayProgress::Moved))
        }
    }

    proof fn test(self, fs: Seq<Function>, id: usize, head: int, tail: int,
        slot: usize, limit: u64, a: RowPoint, b: RowPoint)
        requires counted_loop(fs,id,head,tail,slot,limit), self.steps(fs,id,a,b),
            a.active.id == id, slot < a.active.slots.len(),
            a.active.vm.frame.pc == head, a.active.vm.stack.len() == a.active.vm.frame.base,
        ensures b.callers == a.callers, b.heaps == a.heaps, b.active.id == id,
            b.active.slots == a.active.slots, b.active.vm.stack == a.active.vm.stack,
            b.active.vm.frame.base == a.active.vm.frame.base,
            b.active.vm.frame.depth == a.active.vm.frame.depth,
            b.active.vm.fuel + 8 == a.active.vm.fuel,
            b.active.vm.frame.pc == if a.active.slots[slot as int].value == limit { tail+5 } else { head+7 },
    {
        let v = self.at;
        let k = a.active.slots[slot as int];
        let s = a.active.vm.stack;
        assert(v[1].frame.pc == head+1 && v[1].stack == s);
        assert(v[2].frame.pc == head+2 && v[2].stack == s.push(k));
        assert(v[3].frame.pc == head+3 && v[3].stack == s.push(k).push(arg(limit)));
        blank_binary(fs,id,v[3],v[4],s,k,arg(limit),10);
        if k.value == limit {
            assert(v[5].frame.pc == head+5 && v[5].stack == s);
        }
    }
}

/// The counter retains the origin of the word produced by the addition.
pub struct DivTail {
    pub at: Seq<ReplayState>,
}

impl DivTail {
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint) -> bool {
        let v = self.at;
        let l = a.active.slots;
        &&& v.len() == 5 && v[0] == a.active.vm
        &&& b.callers == a.callers && b.heaps == a.heaps && b.active.id == id
        &&& parse_local(fs,id,v[0],v[1],l,l) && parse_local(fs,id,v[1],v[2],l,l)
        &&& blank_op(fs,id,v[2],v[3])
        &&& parse_local(fs,id,v[3],v[4],l,b.active.slots)
        &&& step_result::<()>(fs,id as int,v[4],b.active.vm,Ok(ReplayProgress::Moved))
    }

    proof fn increment(self, fs: Seq<Function>, id: usize, head: int, tail: int,
        slot: usize, limit: u64, a: RowPoint, b: RowPoint)
        requires counted_loop(fs,id,head,tail,slot,limit), self.steps(fs,id,a,b),
            a.active.id == id, slot < a.active.slots.len(), a.active.slots[slot as int].value < limit,
            a.active.vm.frame.pc == tail, a.active.vm.stack.len() == a.active.vm.frame.base,
        ensures b.callers == a.callers, b.heaps == a.heaps, b.active.id == id,
            b.active.slots == a.active.slots.update(slot as int,self.at[3].stack.last()),
            b.active.slots[slot as int].value == a.active.slots[slot as int].value+1,
            b.active.slots[slot as int].origin.is_some(), b.active.vm.stack == a.active.vm.stack,
            b.active.vm.frame.base == a.active.vm.frame.base,
            b.active.vm.frame.depth == a.active.vm.frame.depth,
            b.active.vm.fuel + 7 == a.active.vm.fuel, b.active.vm.frame.pc == head,
    {
        let v = self.at;
        let k = a.active.slots[slot as int];
        let s = a.active.vm.stack;
        assert(v[1].frame.pc == tail+1 && v[1].stack == s.push(k));
        assert(v[2].frame.pc == tail+2 && v[2].stack == s.push(k).push(arg(1)));
        reveal(blank_op);
        crate::audit_rules::numeric_row(0);
        blank_prefix(0,v[2],v[3]);
        assert(ext_equal(v[2].stack.take(s.len() as int),s));
        assert(v[3].stack.last().value == k.value+1);
        assert(v[4].frame.pc == tail+4 && v[4].stack == s);
    }
}

/// At the nonempty branch, parse loads fields, rows, names, index and
/// line before calling parse_row. Each snapshot is before an instruction.
pub struct RowEntry {
    pub states: Seq<ReplayState>,
    pub slots: Seq<ReplayWord>,
}

pub open spec fn parse_local(fs: Seq<Function>, parse: usize, a: ReplayState, b: ReplayState,
    slots: Seq<ReplayWord>, after: Seq<ReplayWord>) -> bool {
    let k = fs[parse as int].code@[a.frame.pc as int].kind;
    match k {
        Kind::Local(op) => {
            let stack = crate::control::local_stack(op, a.stack, slots);
            let ready = ReplayState { stack, fuel: b.fuel, ..a };
            &&& after == crate::control::local_slots(op, a.stack, slots)
            &&& crate::procedure::data_effect(k, PRIMITIVES@, a.frame.base,
                a.stack, a.fuel, stack, b.fuel)
            &&& step_result::<()>(fs, parse as int, ready, b, Ok(ReplayProgress::Moved))
        }
        _ => false,
    }
}

impl RowEntry {
    pub open spec fn load(self, fs: Seq<Function>, parse: usize, i: int) -> bool {
        parse_local(fs, parse, self.states[i], self.states[i+1], self.slots, self.slots)
    }

    pub open spec fn loads(self, fs: Seq<Function>, parse: usize, row: usize, child: RowFrame) -> bool {
        &&& self.states.len() == 6
        &&& forall |i:int| 0 <= i < 5 ==> #[trigger] self.load(fs, parse, i)
        &&& child.id == row
        &&& crate::procedure::entered(fs, parse, row, self.states[5], child.vm, child.slots)
    }

    pub open spec fn transfer(self, fs: Seq<Function>, parse: usize, row: usize,
        locals: Seq<u64>, child: RowFrame) -> bool {
        &&& self.loads(fs, parse, row, child) && self.states[0].frame.pc == 30
        &&& crate::control::values(self.slots) == locals
    }

    proof fn one(self, fs: Seq<Function>, parse: usize, i: int, v: u64)
        requires parse < fs.len(), self.states.len() == 6, 0 <= i < 5,
            self.load(fs, parse, i), self.states[i].frame.pc == 30+i,
            fs[parse as int].code@.len() > 35,
            read(fs[parse as int].code@, 30+i, crate::control::values(self.slots), v),
        ensures ({
            let a = self.states[i];
            let b = self.states[i+1];
            &&& b.frame.pc == 31+i && b.fuel+1 == a.fuel
            &&& b.stack.len() == a.stack.len()+1 && b.stack.last().value == v
            &&& b.stack == a.stack.push(b.stack.last())
        }),
    {
        let a = self.states[i];
        let b = self.states[i+1];
        match fs[parse as int].code@[30+i].kind {
            Kind::Local(Local::Get(j)) => {
                assert(crate::control::values(self.slots)[j as int] == self.slots[j as int].value);
                assert(seq![self.slots[j as int].value] == seq![v]);
                assert(seq![self.slots[j as int].value][0] == seq![v][0]);
                assert(b.stack == a.stack.push(self.slots[j as int]));
            }
            Kind::Local(Local::Push(x)) => {
                assert(seq![x][0] == seq![v][0]);
                assert(b.stack == a.stack.push(arg(x)));
            }
            _ => { assert(false); }
        }
        assert(b.frame.pc == 31+i);
        assert(b.fuel+1 == a.fuel);
        assert(b.stack.len() == a.stack.len()+1);
        assert(b.stack.last().value == v);
        assert(b.stack == a.stack.push(b.stack.last()));
    }

    pub proof fn arguments(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, l: Seq<u64>, lf: u64, t: u64, child: RowFrame)
        requires field_sites(fs, parse, line, fields, row), l.len() == 8,
            valid_program(fs, PRIMITIVES@),
            self.transfer(fs, parse, row, l.update(5, lf).update(6, t), child),
        ensures fs[parse as int].code@[35].kind == Kind::Call(row),
            child.vm.stack == self.states[0].stack,
            child.vm.fuel + 10 == self.states[0].fuel,
            child.slots[0].value == t, child.slots[1].value == l[2],
            child.slots[2].value == l[1], child.slots[3].value == l[7],
            child.slots[4].value == l[4],
            forall |i:int| 5 <= i < child.slots.len() ==> #[trigger] child.slots[i].value == 0,
    {
        assert(dispatch(fs[parse as int].code@, l, lf, t, true, line, fields, row));
        self.one(fs, parse, 0, t);
        self.one(fs, parse, 1, l[2]);
        self.one(fs, parse, 2, l[1]);
        self.one(fs, parse, 3, l[7]);
        self.one(fs, parse, 4, l[4]);
        let stack = self.states[0].stack;
        let args = self.states[5].stack;
        assert(ext_equal(stack, args.take(stack.len() as int)));
        assert(crate::procedure::valid_function(fs, PRIMITIVES@, row as int));
        assert(child.slots.len() >= 5);
        assert forall |i:int| 5 <= i < child.slots.len() implies #[trigger] child.slots[i].value == 0
        by { assert(child.slots[i] == arg(0)); }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Snapshots from fields_of returning one table through the branch on its length.
/// The host completes len before control advances to the condition.
pub struct TableBranch {
    pub store: ReplayState,
    pub read: ReplayState,
    pub measure: ReplayState,
    pub ready: ReplayState,
    pub test: ReplayState,
    pub old: Seq<ReplayWord>,
    pub slots: Seq<ReplayWord>,
    pub heap: ReplayHeap,
}

impl TableBranch {
    pub open spec fn observed(self, fs: Seq<Function>, parse: usize, bytes: Seq<u8>,
        frame: Seq<u64>, t: u64, run: FieldTrace) -> bool {
        let a = self.store;
        &&& a.frame.pc == 26 && a.stack.len() == a.frame.base + 1 && a.stack.last().value == t
        &&& crate::control::values(self.old) == frame.update(5, run.stop)
        &&& self.steps(fs, parse, bytes, run)
    }

    pub open spec fn steps(self, fs: Seq<Function>, parse: usize, bytes: Seq<u8>, run: FieldTrace) -> bool {
        let a = self.store;
        let m = self.measure;
        let r = self.ready;
        &&& parse_local(fs, parse, a, self.read, self.old, self.slots)
        &&& parse_local(fs, parse, self.read, m, self.slots, self.slots)
        &&& buffer_transition(fs[parse as int].code@[m.frame.pc as int].kind,
            bytes, &run.heap.last(), &self.heap, m.frame.base, m.stack, r.stack, m.fuel, r.fuel, Ok(()))
        &&& r.frame == m.frame
        &&& step_result::<()>(fs, parse as int, r, self.test, Ok(ReplayProgress::Moved))
    }

    proof fn length(self, fs: Seq<Function>, parse: usize, bytes: Seq<u8>,
        frame: Seq<u64>, t: u64, run: FieldTrace)
        requires self.observed(fs, parse, bytes, frame, t, run),
            parse < fs.len(), fs[parse as int].code@.len() > 29, frame.len() == 8,
            fs[parse as int].code@[26].kind == Kind::Local(Local::Set(6)),
            fs[parse as int].code@[27].kind == Kind::Local(Local::Get(6)),
            fs[parse as int].code@[28].kind == Kind::Op(13),
            run.heap.len() > 0, run.log.len() <= 5,
            t <= usize::MAX, run.heap.last().handle(t as usize),
            run.heap.last().words()[t as int]@.len() == run.log.len(),
        ensures self.heap == run.heap.last(),
            crate::control::values(self.slots) == frame.update(5, run.stop).update(6, t),
            self.slots[6] == self.store.stack.last(),
            self.test.stack == self.store.stack.drop_last().push(arg(run.log.len() as u64)),
            self.test.frame.pc == 29, self.test.frame.base == self.store.frame.base,
            self.test.frame.depth == self.store.frame.depth, self.test.fuel + 5 == self.store.fuel,
    {
        let a = self.store;
        let m = self.measure;
        let r = self.ready;
        assert(crate::control::values(self.old).len() == self.old.len());
        assert(frame.update(5, run.stop).len() == 8);
        assert(self.old.len() == 8);
        assert(self.slots == self.old.update(6, a.stack.last()));
        assert(ext_equal(crate::control::values(self.slots), frame.update(5, run.stop).update(6, t)));
        assert(self.read.frame.pc == 27);
        assert(m.frame.pc == 28);
        assert(m.stack == a.stack.drop_last().push(a.stack.last()));
        let h = &run.heap.last();
        let k = Kind::Op(13);
        buffer_arity(k);
        let res = choose |res| #[trigger] buffer_completion(k, bytes, h, &self.heap,
            m.stack, r.stack, m.fuel, r.fuel, res, Ok(()));
        let args = m.stack.subrange(m.stack.len()-1, m.stack.len() as int);
        assert(args[0].value == t);
        assert(buffer_effect(k, bytes, h, &self.heap, args, res));
        assert(res == returned(run.log.len() as u64));
        assert(ext_equal(m.stack.take(m.stack.len()-1), a.stack.drop_last()));
        assert(r.stack == a.stack.drop_last().push(arg(run.log.len() as u64)));
        assert(self.test.stack == r.stack);
    }

    pub proof fn decide<E>(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, s: Seq<u8>, p: int, src: u64, t: u64,
        before: &ReplayHeap, run: FieldTrace, bytes: Seq<u8>, after: ReplayState,
        out: Result<ReplayProgress<ReplayWord>, E>)
        requires field_sites(fs, parse, line, fields, row),
            fs[parse as int].code@.len() <= usize::MAX,
            front_execution(fs, line, fields, s, p, src, t, before, run),
            frame.len() == 8, frame[0] == src, frame[3] == p,
            self.observed(fs, parse, bytes, frame, t, run),
            step_result(fs, parse as int, self.test, after, out),
        ensures self.heap == run.heap.last(),
            crate::control::values(self.slots) == frame.update(5, run.stop).update(6, t),
            self.slots[6] == self.store.stack.last(),
            (source_field(s, p, 0).len() > 0) == (run.log.len() > 0),
            after.frame.base == self.store.frame.base, after.frame.depth == self.store.frame.depth,
            self.store.fuel >= 5,
            if self.store.fuel == 5 {
                &&& out == Ok(ReplayProgress::Fuel) && after.fuel == 0 && after.frame.pc == 29
                &&& after.stack == self.store.stack.drop_last().push(
                    ReplayWord { value: run.log.len() as u64, origin: None })
            } else {
                &&& after.stack == self.store.stack.drop_last() && after.fuel + 6 == self.store.fuel
                &&& if out.is_err() { after.frame.pc == 29 } else {
                    out == Ok(ReplayProgress::Moved)
                        && after.frame.pc == if source_field(s, p, 0).len() == 0 { 38usize } else { 30 }
                }
            },
    {
        source_fields(fs, parse, line, fields, row, frame, s, p, src, t, before, run);
        let c = fs[parse as int].code@;
        assert(dispatch(c, frame, run.stop, t, false, line, fields, row));
        assert(c[29].kind == Kind::If(38));
        self.length(fs, parse, bytes, frame, t, run);
        assert(self.test.stack.last().value == run.log.len());
        assert(self.test.stack.drop_last() == self.store.stack.drop_last());
        assert((source_field(s, p, 0).len() > 0) == (run.log.len() > 0));
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Initial stack and locals at the return of line_end. The same prefix
/// of successful dispatches is used for a full call or an early fault.
pub struct FieldSetup {
    pub states: Seq<ReplayState>,
    pub old: Seq<ReplayWord>,
}

impl FieldSetup {
    pub open spec fn prefix(self, fs: Seq<Function>, parse: usize, frame: Seq<u64>,
        stop: u64, saved: Seq<ReplayWord>, n: int) -> bool {
        let a = self.states[0];
        &&& self.locals(fs, parse, saved, n)
        &&& a.frame.pc == 20 && a.stack.len() == a.frame.base + 1
        &&& a.stack.last().value == stop && crate::control::values(self.old) == frame
    }

    pub open spec fn locals(self, fs: Seq<Function>, parse: usize,
        saved: Seq<ReplayWord>, n: int) -> bool {
        let a = self.states[0];
        &&& 0 <= n <= 5 && self.states.len() == n+1
        &&& if n == 0 { saved == self.old } else {
            parse_local(fs, parse, a, self.states[1], self.old, saved)
        }
        &&& n > 1 ==> parse_local(fs, parse, self.states[1], self.states[2], saved, saved)
        &&& n > 2 ==> parse_local(fs, parse, self.states[2], self.states[3], saved, saved)
        &&& n > 3 ==> parse_local(fs, parse, self.states[3], self.states[4], saved, saved)
        &&& n > 4 ==> parse_local(fs, parse, self.states[4], self.states[5], saved, saved)
    }

    pub proof fn replay(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, stop: u64, saved: Seq<ReplayWord>, n: int)
        requires field_sites(fs, parse, line, fields, row), frame.len() == 8,
            self.prefix(fs, parse, frame, stop, saved, n),
        ensures ({
            let a = self.states[0];
            let b = self.states[n];
            let args = seq![self.old[0], self.old[3], a.stack.last(),
                ReplayWord { value: 1, origin: None }];
            &&& b.frame.pc == 20+n && b.frame.base == a.frame.base
            &&& b.frame.depth == a.frame.depth && b.fuel+n == a.fuel
            &&& if n == 0 { saved == self.old && b.stack == a.stack } else {
                &&& saved == self.old.update(5, a.stack.last())
                &&& crate::control::values(saved) == frame.update(5, stop)
                &&& b.stack == a.stack.drop_last() + args.take(n-1)
            }
        }),
    {
        let c = fs[parse as int].code@;
        assert(dispatch(c, frame, stop, 0, false, line, fields, row));
        let s = self.states;
        let a = s[0];
        if n == 0 { return; }
        assert(s[1].frame.pc == 21 && s[1].stack == a.stack.drop_last());
        assert(saved == self.old.update(5, a.stack.last()));
        assert(ext_equal(crate::control::values(saved), frame.update(5, stop)));
        if n > 1 {
            assert(s[2].frame.pc == 22 && s[2].stack == s[1].stack.push(self.old[0]));
        }
        if n > 2 {
            assert(s[3].frame.pc == 23 && s[3].stack == s[2].stack.push(self.old[3]));
        }
        if n > 3 {
            assert(s[4].frame.pc == 24 && s[4].stack == s[3].stack.push(a.stack.last()));
        }
        if n > 4 {
            assert(s[5].frame.pc == 25 && s[5].stack == s[4].stack.push(arg(1)));
        }
        let args = seq![self.old[0], self.old[3], a.stack.last(), arg(1)];
        assert(ext_equal(s[n].stack, a.stack.drop_last() + args.take(n-1)));
    }
}

/// A successful line_end visit, indexed by instruction PC. Only the taken
/// arm contributes snapshots. The last edge goes to PC 0 or the result load.
pub struct LineVisit {
    pub at: Seq<ReplayState>,
    pub slots: Seq<ReplayWord>,
}

impl LineVisit {
    spec fn local(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        parse_local(fs, id, self.at[i], self.at[i+1], self.slots, self.slots)
    }

    spec fn control(self, fs: Seq<Function>, id: usize, i: int, out: ReplayState) -> bool {
        step_result::<()>(fs, id as int, self.at[i], out, Ok(ReplayProgress::Moved))
    }

    // The postconditions of buffer_step and numeric_step, projected onto
    // stack, result and fuel. Neither len nor get consumes text literals.
    #[verifier::opaque]
    spec fn op(self, fs: Seq<Function>, id: usize, h: &ReplayHeap, i: int) -> bool {
        let a = self.at[i];
        let b = self.at[i+1];
        let ready = ReplayState { frame: a.frame, ..b };
        let k = fs[id as int].code@[a.frame.pc as int].kind;
        &&& step_result::<()>(fs, id as int, ready, b, Ok(ReplayProgress::Moved))
        &&& match k {
            Kind::Op(13 | 14) => buffer_transition(k, seq![], h, h, a.frame.base,
                a.stack, b.stack, a.fuel, b.fuel, Ok(())),
            Kind::Op(n) => {
                &&& n <= 11 && frame_prefix(a.stack, b.stack, a.frame.base as nat)
                &&& crate::procedure::data_effect(k, PRIMITIVES@, a.frame.base,
                    a.stack, a.fuel, b.stack, b.fuel)
                &&& crate::scalar_closure::expansion::answer(
                    crate::procedure::operands(n, a.stack), b.stack.last().value)
            }
            _ => false,
        }
    }

    #[verifier::opaque]
    spec fn observed(self, fs: Seq<Function>, id: usize, h: &ReplayHeap,
        a: RowFrame, b: RowFrame) -> bool {
        let s = self.at;
        &&& s.len() == 21 && a.vm == s[0] && a.slots == self.slots && a.id == id && b.id == id
        &&& self.control(fs, id, 0, s[1]) && self.local(fs, id, 1) && self.local(fs, id, 2)
        &&& self.op(fs, id, h, 3) && self.op(fs, id, h, 4)
        &&& if s[5].stack.last().value != 0 {
            self.control(fs, id, 5, s[6]) && self.control(fs, id, 6, b.vm) && b.slots == a.slots
        } else {
            &&& self.control(fs, id, 5, s[8])
            &&& self.local(fs, id, 8) && self.local(fs, id, 9)
            &&& self.op(fs, id, h, 10) && self.local(fs, id, 11) && self.op(fs, id, h, 12)
            &&& if s[13].stack.last().value != 0 {
                self.control(fs, id, 13, s[14]) && self.control(fs, id, 14, b.vm) && b.slots == a.slots
            } else {
                &&& self.control(fs, id, 13, s[16])
                &&& self.local(fs, id, 16) && self.local(fs, id, 17) && self.op(fs, id, h, 18)
                &&& parse_local(fs, id, s[19], s[20], a.slots, b.slots)
                &&& self.control(fs, id, 20, b.vm)
            }
        }
    }

    proof fn fetch(self, fs: Seq<Function>, id: usize, h: &ReplayHeap, i: int,
        s: Seq<u8>, src: u64, cursor: u64)
        requires id < fs.len(), line_steps(fs[id as int].code@), self.at.len() == 21,
            self.op(fs, id, h, i), token_bytes(h, src, s), i == 3 || i == 10,
            self.at[i].frame.pc == i,
            if i == 3 { self.at[i].stack.len() >= 1 && self.at[i].stack.last().value == src }
            else { self.at[i].stack.len() >= 2 && cursor < s.len()
                && self.at[i].stack[self.at[i].stack.len()-2].value == src
                && self.at[i].stack.last().value == cursor },
        ensures ({
            let a = self.at[i];
            let b = self.at[i+1];
            let n = if i == 3 { 1int } else { 2int };
            &&& b.frame.pc == i+1 && b.frame.base == a.frame.base && b.frame.depth == a.frame.depth
            &&& b.fuel + n+2 == a.fuel && b.stack == a.stack.take(a.stack.len()-n).push(
                arg(if i == 3 { s.len() as u64 } else { s[cursor as int] as u64 }))
        }),
    {
        reveal(LineVisit::op);
        let a = self.at[i];
        let b = self.at[i+1];
        let k = fs[id as int].code@[i].kind;
        let n = if i == 3 { 1int } else { 2int };
        buffer_arity(k);
        let r = choose |r| #[trigger] buffer_completion(k, seq![], h, h, a.stack, b.stack,
            a.fuel, b.fuel, r, Ok(()));
        let args = a.stack.subrange(a.stack.len()-n, a.stack.len() as int);
        assert(args[0].value == src);
        assert(buffer_effect(k, seq![], h, h, args, r));
        if i == 10 {
            assert(args[1].value == cursor);
            assert(h.words()[src as int]@[cursor as int] == s[cursor as int] as u64);
        }
    }

    proof fn numeric(self, fs: Seq<Function>, id: usize, h: &ReplayHeap, i: int)
        requires id < fs.len(), line_steps(fs[id as int].code@), self.at.len() == 21,
            self.op(fs, id, h, i), i == 4 || i == 12 || i == 18,
            self.at[i].frame.pc == i, self.at[i].stack.len() == self.at[i].frame.base+2,
        ensures ({
            let a = self.at[i];
            let b = self.at[i+1];
            &&& b.frame.pc == i+1 && b.frame.base == a.frame.base && b.frame.depth == a.frame.depth
            &&& b.fuel + 4 == a.fuel && b.stack.len() == a.frame.base+1
            &&& b.stack.drop_last() == a.stack.take(a.frame.base as int)
            &&& crate::audit_rules::word_result(if i == 18 { 0 } else { 10 },
                a.stack[a.stack.len()-2].value, a.stack.last().value, b.stack.last().value)
        }),
    {
        reveal(LineVisit::op);
        crate::audit_rules::numeric_row(0);
        crate::audit_rules::numeric_row(10);
        let b = self.at[i+1];
        assert(ext_equal(b.stack.drop_last(), b.stack.take(b.frame.base as int)));
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, h: &ReplayHeap, s: Seq<u8>,
        a: RowFrame, b: RowFrame)
        requires id < fs.len(), line_steps(fs[id as int].code@), self.observed(fs, id, h, a, b),
            a.vm.frame.pc == 0, a.vm.frame.base == a.vm.stack.len(), a.slots.len() == 2,
            token_bytes(h, a.slots[0].value, s), a.slots[1].value <= s.len(),
        ensures b.id == id, b.vm.frame.base == a.vm.frame.base, b.vm.frame.depth == a.vm.frame.depth,
            b.vm.stack == a.vm.stack, b.slots.len() == 2, b.slots[0] == a.slots[0],
            ({
                let p = a.slots[1].value;
                if p == s.len() || s[p as int] == 10 {
                    &&& b.vm.frame.pc == 21 && b.slots == a.slots
                    &&& b.vm.fuel + (if p == s.len() { 11int } else { 23int }) == a.vm.fuel
                } else {
                    &&& b.vm.frame.pc == 0 && b.slots[1].value == p+1
                    &&& b.vm.fuel + 30 == a.vm.fuel
                }
            }),
    {
        reveal(LineVisit::observed);
        let v = self.at;
        let p = a.slots[1].value;
        let src = a.slots[0].value;
        let stack = a.vm.stack;
        assert(v[1].frame.pc == 1 && v[1].stack == stack);
        assert(v[2].frame.pc == 2 && v[2].stack == stack.push(a.slots[1]));
        assert(v[3].frame.pc == 3 && v[3].stack == v[2].stack.push(a.slots[0]));
        self.fetch(fs, id, h, 3, s, src, p);
        assert(ext_equal(v[3].stack.take(v[3].stack.len()-1), v[2].stack));
        self.numeric(fs, id, h, 4);
        assert(ext_equal(v[4].stack.take(stack.len() as int), stack));
        assert((v[5].stack.last().value != 0) == (p == s.len()));
        if p == s.len() {
            assert(v[6].frame.pc == 6 && v[6].stack == stack);
            return;
        }
        assert(v[8].frame.pc == 8 && v[8].stack == stack && v[8].fuel+11 == a.vm.fuel);
        assert(v[9].frame.pc == 9 && v[9].stack == stack.push(a.slots[0]));
        assert(v[10].frame.pc == 10 && v[10].stack == v[9].stack.push(a.slots[1]));
        self.fetch(fs, id, h, 10, s, src, p);
        assert(ext_equal(v[10].stack.take(stack.len() as int), stack));
        assert(v[12].frame.pc == 12 && v[12].stack == v[11].stack.push(arg(10)));
        self.numeric(fs, id, h, 12);
        assert(ext_equal(v[12].stack.take(stack.len() as int), stack));
        assert((v[13].stack.last().value != 0) == (s[p as int] == 10));
        if s[p as int] == 10 {
            assert(v[14].frame.pc == 14 && v[14].stack == stack);
            return;
        }
        assert(v[16].frame.pc == 16 && v[16].stack == stack && v[16].fuel+23 == a.vm.fuel);
        assert(v[17].frame.pc == 17 && v[17].stack == stack.push(a.slots[1]));
        assert(v[18].frame.pc == 18 && v[18].stack == v[17].stack.push(arg(1)));
        self.numeric(fs, id, h, 18);
        assert(ext_equal(v[18].stack.take(stack.len() as int), stack));
        assert(v[19].stack.last().value == p+1);
        assert(v[20].frame.pc == 20 && v[20].stack == stack);
        assert(b.slots == a.slots.update(1, v[19].stack.last()));
    }
}

pub struct LineScan {
    pub start: RowFrame,
    pub end: RowFrame,
    pub heads: Seq<RowFrame>,
    pub passes: Seq<LineVisit>,
}

impl LineScan {
    spec fn visit(self, fs: Seq<Function>, id: usize, h: &ReplayHeap, i: int) -> bool {
        self.passes[i].observed(fs, id, h, self.heads[i], self.heads[i+1])
    }

    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, line: usize, h: &ReplayHeap,
        src: u64, p: int, visits: nat, stop: u64) -> bool {
        &&& self.start.id == line && self.start.vm.frame.base == self.start.vm.stack.len()
        &&& self.start.slots.len() == 2 && self.start.slots[0].value == src
        &&& self.start.slots[1].value == p
        &&& self.passes.len() == visits && self.heads.len() == visits+1 && visits > 0
        &&& self.start == self.heads[0] && self.end == self.heads.last()
        &&& self.end.slots[1].value == stop && self.end.vm.frame.pc != 0
        &&& forall |i:int| 0 <= i < visits ==> self.heads[i].vm.frame.pc == 0
            && #[trigger] self.visit(fs, line, h, i)
    }

    proof fn prefix(self, fs: Seq<Function>, line: usize, h: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int, visits: nat, stop: u64, n: nat)
        requires line < fs.len(), line_steps(fs[line as int].code@), token_bytes(h, src, s),
            0 <= p <= s.len(), self.steps(fs, line, h, src, p, visits, stop), n < visits,
        ensures ({
            let a = self.heads[n as int];
            &&& a.vm.frame.pc == 0 && a.vm.frame.base == self.start.vm.frame.base
            &&& a.vm.frame.depth == self.start.vm.frame.depth && a.vm.stack == self.start.vm.stack
            &&& a.slots.len() == 2 && a.slots[0] == self.start.slots[0]
            &&& a.slots[1].value == p+n && p+n <= s.len()
            &&& a.vm.fuel+30*n == self.start.vm.fuel
            &&& line_limit(s, p) == line_limit(s, p+n)
        }),
        decreases n,
    {
        reveal(LineScan::steps);
        assert(self.visit(fs, line, h, n as int));
        if n > 0 {
            self.prefix(fs, line, h, s, src, p, visits, stop, (n-1) as nat);
            let i = n-1;
            assert(self.visit(fs, line, h, i));
            self.passes[i].advance(fs, line, h, s, self.heads[i], self.heads[i+1]);
            assert(s[p+i] != 10 && p+i < s.len());
            assert(line_limit(s, p+i) == line_limit(s, p+n));
        }
    }

    pub proof fn finish(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, h: &ReplayHeap, s: Seq<u8>, src: u64, p: int, visits: nat, stop: u64)
        requires field_sites(fs, parse, line, fields, row), token_bytes(h, src, s),
            0 <= p <= s.len(), self.steps(fs, line, h, src, p, visits, stop),
        ensures self.end.id == line, self.end.vm.frame.pc == 21, self.end.slots.len() == 2,
            self.end.slots[0] == self.start.slots[0], self.end.slots[1].value == stop,
            self.end.vm.stack == self.start.vm.stack, self.end.vm.frame.base == self.start.vm.frame.base,
            self.end.vm.frame.depth == self.start.vm.frame.depth, visits == stop-p+1,
            stop == line_limit(s, p),
            self.end.vm.fuel + 30*(stop-p) + (if stop == s.len() { 11int } else { 23int })
                == self.start.vm.fuel,
    {
        reveal(LineScan::steps);
        let i = visits-1;
        self.prefix(fs, line, h, s, src, p, visits, stop, i as nat);
        assert(self.visit(fs, line, h, i));
        self.passes[i].advance(fs, line, h, s, self.heads[i], self.end);
        assert(p+i == s.len() || s[p+i] == 10);
        assert(line_limit(s, p+i) == p+i);
    }
}

/// The caller keeps its outer stack, locals and heap history while
/// line_end scans. The return word must be the scanner's actual Get(1).
pub struct LineCall {
    pub start: ReplayState,
    pub read: ReplayState,
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub scan: LineScan,
    pub exit: RowPoint,
    pub resumed: RowPoint,
}

impl LineCall {
    pub open spec fn observed(self, fs: Seq<Function>, parse: usize, line: usize, frame: Seq<u64>,
        before: &ReplayHeap, setup: FieldSetup, next: RowPoint) -> bool {
        let p = self.caller.active;
        let end = self.scan.end;
        let c = self.exit.active;
        &&& self.start.frame.pc == 17 && self.start.stack.len() == self.start.frame.base
        &&& p.id == parse && crate::control::values(p.slots) == frame
        &&& parse_local(fs, parse, self.start, self.read, p.slots, p.slots)
        &&& parse_local(fs, parse, self.read, p.vm, p.slots, p.slots)
        &&& self.caller.heaps.len() > 0 && self.caller.heaps.last() == *before
        &&& self.caller.call(fs, self.entered) && self.entered.active == self.scan.start
        &&& self.exit.callers == self.entered.callers && self.exit.heaps == self.entered.heaps
        &&& c.id == line && parse_local(fs, line, end.vm, c.vm, end.slots, c.slots)
        &&& self.exit.resume(fs, self.resumed)
        &&& self.resumed.active.vm == setup.states[0] && self.resumed.active.slots == setup.old
        &&& self.resumed.callers == next.callers && self.resumed.heaps == next.heaps
    }

    pub proof fn resume(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, before: &ReplayHeap, setup: FieldSetup, next: RowPoint,
        s: Seq<u8>, src: u64, p: int, run: FieldTrace)
        requires field_sites(fs, parse, line, fields, row),
            frame.len() == 8, frame[0] == src, frame[3] == p,
            token_bytes(before, src, s), 0 <= p <= s.len(),
            self.observed(fs, parse, line, frame, before, setup, next),
            self.scan == run.line, self.scan.steps(fs, line, before, src, p, run.line_visits, run.stop),
            setup.locals(fs, parse, next.active.slots, 5),
        ensures setup.prefix(fs, parse, frame, run.stop, next.active.slots, 5),
            self.caller.active.vm.frame.pc == 19,
            self.scan.start.slots[0] == self.caller.active.slots[0],
            self.scan.start.slots[1] == self.caller.active.slots[3],
            self.exit.active.vm.frame.pc == 22 && self.resumed.active.id == parse,
            setup.old == self.caller.active.slots,
            setup.states[0].stack == self.start.stack.push(self.scan.end.slots[1]),
            setup.states[0].fuel + 5 + 30*(run.stop-p)
                + (if run.stop == s.len() { 11int } else { 23int }) == self.start.fuel,
            next.callers == self.caller.callers, next.heaps == self.caller.heaps,
            next.heaps.last() == *before,
    {
        let a = self.caller.active;
        let b = self.scan.start;
        let base = self.start.frame.base as int;
        assert(dispatch(fs[parse as int].code@, frame, run.stop, 0, false, line, fields, row));
        assert(self.read.frame.pc == 18 && self.read.stack == self.start.stack.push(a.slots[0]));
        assert(a.vm.frame.pc == 19 && a.vm.stack == self.read.stack.push(a.slots[3]));
        assert(b.id == line && b.vm.frame.base == base);
        assert(b.vm.stack == a.vm.stack.take(base));
        assert(ext_equal(b.vm.stack, self.start.stack));
        assert(b.slots[0] == a.vm.stack[base] && b.slots[1] == a.vm.stack[base+1]);
        assert(crate::control::values(a.slots)[0] == a.slots[0].value);
        assert(crate::control::values(a.slots)[3] == a.slots[3].value);
        self.scan.finish(fs, parse, line, fields, row, before, s, src, p, run.line_visits, run.stop);
        let c = self.exit.active;
        assert(c.vm.frame.pc == 22);
        assert(c.vm.stack == self.start.stack.push(self.scan.end.slots[1]));
        assert(self.exit.callers.last() == a);
        assert(self.exit.callers.drop_last() == self.caller.callers);
        assert(setup.states[0].frame.pc == 20);
        assert(setup.states[0].stack == c.vm.stack);
    }
}

/// One allocation and its local store precede the first fields_of visit.
/// The first heap in FieldTrace is the output of this exact buffer step.
pub struct FieldEntry {
    pub start: RowFrame,
    pub store: ReplayState,
    pub head: RowFrame,
    pub first: ReplayState,
}

impl FieldEntry {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize,
        before: &ReplayHeap, next: &ReplayHeap, t: u64) -> bool {
        let a = self.start.vm;
        let b = self.store;
        let ready = ReplayState { frame: a.frame, ..b };
        &&& self.start.id == id && self.head.id == id && a.frame.pc == 0
        &&& self.start.slots.len() == 7 && a.frame.base == a.stack.len()
        &&& buffer_transition(self.start.kind(fs), seq![], before, next, a.frame.base,
            a.stack, b.stack, a.fuel, b.fuel, Ok(()))
        &&& step_result::<()>(fs, id as int, ready, b, Ok(ReplayProgress::Moved))
        &&& parse_local(fs, id, b, self.head.vm, self.start.slots, self.head.slots)
        &&& step_result::<()>(fs, id as int, self.head.vm, self.first, Ok(ReplayProgress::Moved))
        &&& self.head.slots[4].value == t
    }

    proof fn replay(self, fs: Seq<Function>, id: usize, before: &ReplayHeap,
        next: &ReplayHeap, t: u64)
        requires table_sites(fs[id as int].code@), before.valid(),
            self.steps(fs, id, before, next, t),
        ensures buffer_effect(Kind::Op(12), seq![], before, next, seq![], returned(t)),
            t == before.words().len(), next.words().len() == before.words().len()+1,
            next.words()[t as int]@.len() == 0,
            next.used() == before.used(), next.active() == before.active(), next.high() == before.high(),
            ({
                let a = self.start.vm;
                let b = self.store;
                let c = self.head.vm;
                let d = self.first;
                &&& b.frame.pc == 1 && c.frame.pc == 2 && d.frame.pc == 3
                &&& b.stack == a.stack.push(ReplayWord { value: t, origin: None })
                &&& self.head.slots == self.start.slots.update(4, b.stack.last())
                &&& c.stack == a.stack && d.stack == a.stack
                &&& self.head.id == id && d.frame.base == d.stack.len()
                &&& d.frame.depth == a.frame.depth && d.frame.base == a.frame.base
                &&& b.fuel+2 == a.fuel && c.fuel+3 == a.fuel && d.fuel+4 == a.fuel
            }),
    {
        reveal(FieldEntry::steps);
        let a = self.start.vm;
        let b = self.store;
        let k = Kind::Op(12);
        buffer_arity(k);
        let r = choose |r| #[trigger] buffer_completion(k, seq![], before, next,
            a.stack, b.stack, a.fuel, b.fuel, r, Ok(()));
        assert(r is Ok);
        let handle = choose |handle| #[trigger] crate::procedure::issued(handle) == r
            && before.allocate_effect(next, seq![], handle);
        assert(handle is Ok);
        assert(r == returned(before.words().len() as u64));
        assert(ext_equal(a.stack.take(a.stack.len() as int), a.stack));
        assert(b.stack == a.stack.push(arg(before.words().len() as u64)));
        assert(b.frame.pc == 1);
        assert(self.head.slots == self.start.slots.update(4, b.stack.last()));
        assert(self.head.vm.frame.pc == 2);
        assert(self.head.vm.stack == a.stack);
        assert(t == before.words().len());
    }
}

/// Successful numeric_step and its dispatch. The operands include the
/// saved origins, and the result is the actual word left on the stack.
#[verifier::opaque]
pub closed spec fn blank_op(fs: Seq<Function>, id: usize, a: ReplayState, b: ReplayState) -> bool {
    let k = fs[id as int].code@[a.frame.pc as int].kind;
    let ready = ReplayState { frame: a.frame, ..b };
    &&& frame_prefix(a.stack, b.stack, a.frame.base as nat)
    &&& crate::procedure::data_effect(k, PRIMITIVES@, a.frame.base,
        a.stack, a.fuel, b.stack, b.fuel)
    &&& match k {
        Kind::Op(n) => n <= 11 && crate::scalar_closure::expansion::answer(
            crate::procedure::operands(n, a.stack), b.stack.last().value)
            && blank_event(n, a, b),
        _ => false,
    }
    &&& step_result::<()>(fs, id as int, ready, b, Ok(ReplayProgress::Moved))
}

spec fn blank_event(n: usize, a: ReplayState, b: ReplayState) -> bool {
    exists |p: &crate::scalar_closure::ReplaySegment, q: &crate::scalar_closure::ReplaySegment,
        out: crate::procedure::NumericStatus| out.0.is_ok() &&
        #[trigger] crate::procedure::numeric_instruction(n, p, q, a.frame.base,
            a.stack, b.stack, a.fuel, b.fuel, out)
}

proof fn blank_prefix(n: usize, a: ReplayState, b: ReplayState)
    requires blank_event(n, a, b),
    ensures b.stack == a.stack.take(a.stack.len()-2).push(b.stack.last()),
        b.stack.last().origin.is_some(), b.stack.len() <= 16384,
{
    let (p,q,out) = choose |p: &crate::scalar_closure::ReplaySegment,
        q: &crate::scalar_closure::ReplaySegment, out: crate::procedure::NumericStatus|
        out.0.is_ok() && #[trigger] crate::procedure::numeric_instruction(n, p, q, a.frame.base,
            a.stack, b.stack, a.fuel, b.fuel, out);
    let r = choose |r| #[trigger] crate::procedure::numeric_completion(n, p, q,
        a.stack, b.stack, a.fuel, b.fuel, r, out);
    match r { Ok((_, Some((_, _)))) => {}, _ => { assert(false); } }
}

proof fn blank_binary(fs: Seq<Function>, id: usize, a: ReplayState, b: ReplayState,
    base: Seq<ReplayWord>, x: ReplayWord, y: ReplayWord, op: usize)
    requires id < fs.len(), a.frame.pc < fs[id as int].code@.len(),
        fs[id as int].code@[a.frame.pc as int].kind == Kind::Op(op), op == 7 || op == 8 || op == 10,
        blank_op(fs, id, a, b), a.stack == base.push(x).push(y),
        a.frame.base <= base.len(),
    ensures b.frame.pc == a.frame.pc + 1, b.frame.depth == a.frame.depth,
        b.frame.base == a.frame.base, b.fuel+4 == a.fuel,
        b.stack == base.push(b.stack.last()),
        b.stack.last().value == if op == 7 { x.value & y.value }
            else if op == 8 { x.value | y.value } else { (x.value == y.value) as u64 },
{
    reveal(blank_op);
    crate::audit_rules::numeric_row(op);
    blank_prefix(op, a, b);
    assert(b.stack.len() == base.len()+1);
    assert(ext_equal(a.stack.take(base.len() as int), base));
    assert(ext_equal(b.stack, base.push(b.stack.last())));
}

/// The straight-line body between the loop guard and the quotient flag.
pub struct TrialRound {
    pub start: RowPoint,
    pub at: Seq<ReplayState>,
    pub locals: Seq<Seq<ReplayWord>>,
    pub next: RowPoint,
}

impl TrialRound {
    #[verifier::opaque]
    pub open spec fn edge(self,fs:Seq<Function>,id:usize,i:int)->bool {
        let v=self.at;
        let l=self.locals;
        match fs[id as int].code@[v[i].frame.pc as int].kind {
            Kind::Local(_) => parse_local(fs,id,v[i],v[i+1],l[i],l[i+1]),
            Kind::Op(_) => l[i+1]==l[i] && blank_op(fs,id,v[i],v[i+1]),
            _ => false,
        }
    }

    pub open spec fn steps(self,fs:Seq<Function>,id:usize)->bool {
        let v=self.at;
        let l=self.locals;
        &&& v.len()==57 && l.len()==57
        &&& v[0]==self.start.active.vm && v[56]==self.next.active.vm
        &&& l[0]==self.start.active.slots && l[56]==self.next.active.slots
        &&& self.next.active.id==id && self.next.heaps==self.start.heaps
        &&& self.next.callers==self.start.callers
        &&& forall |i:int| 0<=i<56 ==> #[trigger] self.edge(fs,id,i)
    }

    proof fn run(self,fs:Seq<Function>,id:usize,p:int,i:int)
        requires trial_round_code(fs,id,p), self.steps(fs,id), 0<=i<56,
            self.at[i].frame.pc==p+i,
        ensures ({
            let a=self.at[i];
            let b=self.at[i+1];
            let l=self.locals[i];
            let m=self.locals[i+1];
            &&& b.frame.pc==p+i+1 && b.frame.base==a.frame.base && b.frame.depth==a.frame.depth
            &&& match ROUND@[i] {
                Kind::Local(op) => b.fuel+1==a.fuel && b.stack==crate::control::local_stack(op,a.stack,l)
                    && m==crate::control::local_slots(op,a.stack,l),
                Kind::Op(n) => {
                    let x=a.stack[a.stack.len()-2].value;
                    let y=a.stack.last().value;
                    let z=b.stack.last();
                    &&& b.fuel+4==a.fuel && m==l && z.origin.is_some()
                    &&& b.stack==a.stack.drop_last().drop_last().push(z)
                    &&& crate::audit_rules::word_result(n,x,y,z.value)
                },
                _ => false,
            }
        }),
    {
        assert(self.edge(fs,id,i));
        reveal(TrialRound::edge);
        let a=self.at[i];
        let b=self.at[i+1];
        assert(fs[id as int].code@[p+i].kind==ROUND@[i]);
        if let Kind::Op(n)=ROUND@[i] {
            reveal(blank_op);
            crate::audit_rules::numeric_row(n);
            blank_prefix(n,a,b);
            assert(ext_equal(a.stack.drop_last().drop_last(),a.stack.take(a.stack.len()-2)));
        }
    }

    proof fn trial(self,fs:Seq<Function>,id:usize,p:int)
        requires trial_round_code(fs,id,p),self.steps(fs,id),self.at[0].frame.pc==p,
            self.locals[0].len()==27,self.locals[0][2].value>0,self.locals[0][11].value<64,
        ensures ({
            let l=self.locals[0];
            let m=self.locals[16];
            let a=self.at[0];
            let b=self.at[16];
            &&& m==l.update(12,self.at[15].stack.last())
            &&& m[12].value==crate::division_proof::trial_word(l[1].value,l[2].value,l[11].value)
            &&& b.frame.pc==p+16 && b.frame.depth==a.frame.depth && b.frame.base==a.frame.base
            &&& b.stack==a.stack && b.fuel+34==a.fuel
        }),
    {
        let v=self.at;
        let l=self.locals[0];
        self.run(fs,id,p,0);
        self.run(fs,id,p,1);
        self.run(fs,id,p,2);
        self.run(fs,id,p,3);
        let z=l[1].value>>l[11].value;
        assert(v[4].stack==v[0].stack && self.locals[4][12].value==z);
        self.run(fs,id,p,4);
        self.run(fs,id,p,5);
        self.run(fs,id,p,6);
        self.run(fs,id,p,7);
        self.run(fs,id,p,8);
        let r=(z>>1u64)%l[2].value;
        assert(v[9].stack.last().value==r);
        self.run(fs,id,p,9);
        self.run(fs,id,p,10);
        self.run(fs,id,p,11);
        self.run(fs,id,p,12);
        self.run(fs,id,p,13);
        self.run(fs,id,p,14);
        self.run(fs,id,p,15);
        assert(v[15].stack.last().value==(r<<1u64)|(z&1u64));
        assert(ext_equal(self.locals[16],l.update(12,v[15].stack.last())));
    }

    proof fn difference(self,fs:Seq<Function>,id:usize,p:int)
        requires trial_round_code(fs,id,p),self.steps(fs,id),self.at[16].frame.pc==p+16,
            self.locals[16].len()==27,
        ensures ({
            let l=self.locals[16];
            let m=self.locals[26];
            let a=self.at[16];
            let b=self.at[26];
            &&& m==l.update(14,self.at[19].stack.last()).update(16,self.at[25].stack.last())
            &&& m[14].value==l[12].value.wrapping_sub(l[2].value)
            &&& m[16].value==l[12].value^l[2].value^m[14].value
            &&& b.frame.pc==p+26 && b.frame.depth==a.frame.depth && b.frame.base==a.frame.base
            &&& b.stack==a.stack && b.fuel+19==a.fuel
        }),
    {
        self.run(fs,id,p,16);
        self.run(fs,id,p,17);
        self.run(fs,id,p,18);
        self.run(fs,id,p,19);
        self.run(fs,id,p,20);
        self.run(fs,id,p,21);
        self.run(fs,id,p,22);
        self.run(fs,id,p,23);
        self.run(fs,id,p,24);
        self.run(fs,id,p,25);
    }

    proof fn group(self,fs:Seq<Function>,id:usize,p:int,i:int,j:int,g:u64)
        requires trial_round_code(fs,id,p),self.steps(fs,id),self.at[i].frame.pc==p+i,
            (i==26 && j==21 && g==8) || (i==34 && j==22 && g==9)
                || (i==42 && j==23 && g==12) || (i==50 && j==24 && g==13),
            self.locals[i].len()==27,
            ({
                let l=self.locals[i];
                l[16].value==l[12].value^l[2].value^l[12].value.wrapping_sub(l[2].value)
            }),
        ensures ({
            let t=if i==50 {56int} else {i+8};
            let l=self.locals[i];
            let m=self.locals[t];
            let a=self.at[i];
            let b=self.at[t];
            &&& m==l.update(j,self.at[t-1].stack.last())
            &&& m[j].value==l[j].value|crate::division_proof::trial_group(l[12].value,l[2].value,g)
            &&& b.frame.pc==p+t && b.frame.depth==a.frame.depth && b.frame.base==a.frame.base
            &&& b.stack==a.stack && b.fuel+(if i==50 {12int} else {17int})==a.fuel
        }),
    {
        let v=self.at;
        let l=self.locals[i];
        if i==26 {} else if i==34 {} else if i==42 {} else { assert(i==50); }
        self.run(fs,id,p,i);
        assert(v[i+1].stack==v[i].stack.push(l[j]));
        self.run(fs,id,p,i+1);
        self.run(fs,id,p,i+2);
        self.run(fs,id,p,i+3);
        self.run(fs,id,p,i+4);
        self.run(fs,id,p,i+5);
        if i!=50 {
            self.run(fs,id,p,i+6);
            self.run(fs,id,p,i+7);
        }
    }

    pub proof fn advance(self,fs:Seq<Function>,id:usize,p:int)
        requires trial_round_code(fs,id,p),self.steps(fs,id),self.start.active.id==id,
            self.start.active.vm.frame.pc==p,
            self.start.active.vm.frame.base==self.start.active.vm.stack.len(),
            ({
                let l=self.start.active.slots;
                let x=l[1].value;
                let y=l[2].value;
                let k=l[11].value as nat;
                &&& l.len()==27 && y>0 && k<64
                &&& l[21].value==crate::division_proof::trial_mask(x,y,8,k)
                &&& l[22].value==crate::division_proof::trial_mask(x,y,9,k)
                &&& l[23].value==crate::division_proof::trial_mask(x,y,12,k)
                &&& l[24].value==crate::division_proof::trial_mask(x,y,13,k)
            }),
        ensures ({
            let a=self.start.active;
            let b=self.next.active;
            let l=a.slots;
            let m=b.slots;
            let x=l[1].value;
            let y=l[2].value;
            let k=l[11].value;
            let n=crate::division_proof::trial_word(x,y,k);
            &&& b.id==id && b.vm.frame.pc==p+56 && b.vm.fuel+116==a.vm.fuel
            &&& b.vm.stack==a.vm.stack && b.vm.frame.base==a.vm.frame.base
            &&& b.vm.frame.depth==a.vm.frame.depth
            &&& self.next.heaps==self.start.heaps && self.next.callers==self.start.callers
            &&& m.len()==27 && m==l.update(12,self.at[15].stack.last())
                .update(14,self.at[19].stack.last()).update(16,self.at[25].stack.last())
                .update(21,self.at[33].stack.last()).update(22,self.at[41].stack.last())
                .update(23,self.at[49].stack.last()).update(24,self.at[55].stack.last())
            &&& m[12].value==n && m[14].value==n.wrapping_sub(y)
            &&& m[16].value==n^y^m[14].value
            &&& m[21].value==crate::division_proof::trial_mask(x,y,8,k as nat+1)
            &&& m[22].value==crate::division_proof::trial_mask(x,y,9,k as nat+1)
            &&& m[23].value==crate::division_proof::trial_mask(x,y,12,k as nat+1)
            &&& m[24].value==crate::division_proof::trial_mask(x,y,13,k as nat+1)
        }),
    {
        self.trial(fs,id,p);
        self.difference(fs,id,p);
        self.group(fs,id,p,26,21,8);
        self.group(fs,id,p,34,22,9);
        self.group(fs,id,p,42,23,12);
        self.group(fs,id,p,50,24,13);
    }
}

/// A trial_slots call. Indexed states are live only at visited PCs.
pub struct TrialCall {
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub at: Seq<ReplayState>,
    pub middle: Seq<ReplayWord>,
    pub exit: RowPoint,
    pub next: RowPoint,
}

impl TrialCall {
    #[verifier::opaque]
    pub open spec fn write(self, fs: Seq<Function>, id: usize, high: bool) -> bool {
        let i = if high { 4int } else { 19int };
        let j = if high { 9int } else { 22int };
        let l = if high { self.entered.active.slots } else { self.middle };
        let m = if high { self.middle } else { self.exit.active.slots };
        let v = self.at;
        &&& parse_local(fs,id,v[i],v[i+1],l,l)
        &&& parse_local(fs,id,v[i+1],v[i+2],l,l)
        &&& parse_local(fs,id,v[i+2],v[i+3],l,l)
        &&& high ==> parse_local(fs,id,v[7],v[8],l,l) && blank_op(fs,id,v[8],v[9])
        &&& blank_op(fs,id,v[j],v[j+1]) && blank_op(fs,id,v[j+1],v[j+2])
        &&& parse_local(fs,id,v[j+2],v[j+3],l,m)
        &&& step_result::<()>(fs,id as int,v[j+3],v[j+4],Ok(ReplayProgress::Moved))
    }

    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let v = self.at;
        let a = self.entered.active;
        let l = a.slots;
        let m = self.middle;
        let b = self.exit.active;
        &&& self.caller.call(fs,self.entered) && a.id == id
        &&& v.len() == 28 && v[0] == a.vm
        &&& parse_local(fs,id,v[0],v[1],l,l) && parse_local(fs,id,v[1],v[2],l,l)
        &&& blank_op(fs,id,v[2],v[3])
        &&& if v[3].stack.last().value != 0 {
            step_result::<()>(fs,id as int,v[3],v[4],Ok(ReplayProgress::Moved))
                && self.write(fs,id,true)
        } else {
            step_result::<()>(fs,id as int,v[3],v[13],Ok(ReplayProgress::Moved)) && m == l
        }
        &&& parse_local(fs,id,v[13],v[14],m,m) && parse_local(fs,id,v[14],v[15],m,m)
        &&& blank_op(fs,id,v[15],v[16]) && parse_local(fs,id,v[16],v[17],m,m)
        &&& blank_op(fs,id,v[17],v[18])
        &&& if v[18].stack.last().value != 0 {
            step_result::<()>(fs,id as int,v[18],v[19],Ok(ReplayProgress::Moved))
                && self.write(fs,id,false)
        } else {
            step_result::<()>(fs,id as int,v[18],v[26],Ok(ReplayProgress::Moved)) && b.slots == m
        }
        &&& parse_local(fs,id,v[26],v[27],b.slots,b.slots) && b.vm == v[27] && b.id == id
        &&& self.exit.heaps == self.entered.heaps && self.exit.callers == self.entered.callers
        &&& self.exit.resume(fs,self.next)
    }

    proof fn written(self, fs: Seq<Function>, id: usize, high: bool)
        requires trial_code(fs,id), self.write(fs,id,high), self.at.len() == 28,
            ({
                let a = self.at[if high {4int} else {19int}];
                let l = if high { self.entered.active.slots } else { self.middle };
                a.frame.pc == (if high {4int} else {19int}) && a.stack.len() == a.frame.base
                    && l.len() == 4 && l[3].value <= 13
            }),
        ensures ({
            let a = self.at[if high {4int} else {19int}];
            let b = self.at[if high {13int} else {26int}];
            let l = if high { self.entered.active.slots } else { self.middle };
            let m = if high { self.middle } else { self.exit.active.slots };
            let pos = (l[3].value + if high {2int} else {0int}) as u64;
            &&& b.frame.pc == (if high {13int} else {26int}) && b.stack == a.stack
            &&& b.frame.base == a.frame.base && b.frame.depth == a.frame.depth
            &&& b.fuel + (if high {17int} else {12int}) == a.fuel
            &&& m == l.update(0,self.at[if high {11int} else {24int}].stack.last())
            &&& m[0].value == l[0].value | (1u64 << pos)
        }),
    {
        reveal(TrialCall::write);
        let i = if high {4int} else {19int};
        let j = if high {9int} else {22int};
        let l = if high { self.entered.active.slots } else { self.middle };
        let v = self.at;
        let stack = v[i].stack;
        let base = stack.push(l[0]);
        assert(v[i+1].frame.pc == i+1 && v[i+1].stack == base);
        assert(v[i+2].frame.pc == i+2 && v[i+2].stack == base.push(arg(1)));
        assert(v[i+3].frame.pc == i+3 && v[i+3].stack == v[i+2].stack.push(l[3]));
        reveal(blank_op);
        if high {
            assert(v[8].frame.pc == 8 && v[8].stack == v[7].stack.push(arg(2)));
            crate::audit_rules::numeric_row(0);
            blank_prefix(0,v[8],v[9]);
            assert(ext_equal(v[8].stack.take(stack.len() as int+2),base.push(arg(1))));
            assert(v[9].stack.last().value == l[3].value+2);
        }
        assert(v[j].frame.pc == j && v[j].stack == base.push(arg(1)).push(v[j].stack.last()));
        crate::audit_rules::numeric_row(5);
        blank_prefix(5,v[j],v[j+1]);
        assert(ext_equal(v[j].stack.take(base.len() as int),base));
        assert(v[j+1].stack == base.push(v[j+1].stack.last()));
        blank_binary(fs,id,v[j+1],v[j+2],stack,l[0],v[j+1].stack.last(),8);
        assert(v[j+3].frame.pc == j+3 && v[j+3].stack == stack);
    }

    proof fn high(self, fs: Seq<Function>, id: usize)
        requires trial_code(fs,id), self.steps(fs,id), self.entered.active.slots[3].value <= 13,
        ensures ({
            let v = self.at;
            let a = self.entered.active;
            let l = a.slots;
            let m = self.middle;
            let hit = l[1].value & l[2].value != 0;
            &&& v.len() == 28 && l.len() == 4 && a.vm == v[0] && a.vm.stack.len() == a.vm.frame.base
            &&& v[13].frame.pc == 13 && v[13].stack == a.vm.stack
            &&& v[13].frame.depth == a.vm.frame.depth && v[13].frame.base == a.vm.frame.base
            &&& v[13].fuel + (if hit {24int} else {7int}) == a.vm.fuel
            &&& m == if hit { l.update(0,v[11].stack.last()) } else { l }
            &&& m[0].value == if hit { l[0].value | (1u64 << (l[3].value+2) as u64) } else { l[0].value }
        }),
    {
        reveal(TrialCall::steps);
        let v = self.at;
        let l = self.entered.active.slots;
        let stack = v[0].stack;
        assert(v[1].frame.pc == 1 && v[1].stack == stack.push(l[1]));
        assert(v[2].frame.pc == 2 && v[2].stack == v[1].stack.push(l[2]));
        blank_binary(fs,id,v[2],v[3],stack,l[1],l[2],7);
        assert(v[3].stack.drop_last() == stack);
        if v[3].stack.last().value != 0 {
            self.written(fs,id,true);
        }
    }

    pub proof fn result(self, fs: Seq<Function>, id: usize)
        requires trial_code(fs,id), self.steps(fs,id), self.entered.active.slots[3].value <= 13,
        ensures ({
            let a = self.caller.active;
            let l = self.entered.active.slots;
            let b = self.next.active;
            let base = a.vm.stack.len()-4;
            let mask = l[1].value;
            let y = l[2].value;
            let word = self.exit.active.slots[0];
            &&& l.len() == 4 && a.vm.stack.len() >= 4
            &&& l == a.vm.stack.subrange(base,a.vm.stack.len() as int)
            &&& b.vm.stack == a.vm.stack.take(base).push(word)
            &&& word.value == crate::division_proof::trial_slots(l[0].value,mask,y,l[3].value)
            &&& b.id == a.id && b.slots == a.slots && b.vm.frame.pc == a.vm.frame.pc+1
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.caller.heaps && self.next.callers == self.caller.callers
            &&& b.vm.fuel+24+(if mask & y != 0 {17int} else {0int})
                +(if (mask|y)^y != 0 {12int} else {0int}) == a.vm.fuel
        }),
    {
        self.high(fs,id);
        reveal(TrialCall::steps);
        let v = self.at;
        let m = self.middle;
        let stack = v[13].stack;
        assert(v[14].frame.pc == 14 && v[14].stack == stack.push(m[1]));
        assert(v[15].frame.pc == 15 && v[15].stack == v[14].stack.push(m[2]));
        blank_binary(fs,id,v[15],v[16],stack,m[1],m[2],8);
        assert(v[17].frame.pc == 17 && v[17].stack == v[16].stack.push(m[2]));
        reveal(blank_op);
        crate::audit_rules::numeric_row(9);
        blank_prefix(9,v[17],v[18]);
        assert(ext_equal(v[17].stack.take(stack.len() as int),stack));
        assert(v[18].frame.pc == 18 && v[18].stack.drop_last() == stack);
        assert(v[18].stack.last().value == (m[1].value | m[2].value) ^ m[2].value);
        if v[18].stack.last().value != 0 {
            self.written(fs,id,false);
        }
        assert(v[26].frame.pc == 26 && v[26].stack == stack);
        assert(v[27].frame.pc == 27 && v[27].stack == stack.push(self.exit.active.slots[0]));
        let a = self.caller.active;
        assert(self.exit.callers.last() == a);
        assert(self.exit.callers.drop_last() == self.caller.callers);
        assert(ext_equal(self.entered.active.slots,
            a.vm.stack.subrange(a.vm.stack.len()-4,a.vm.stack.len() as int)));
    }
}

/// Two consecutive trial_slots calls with the first output kept on the
/// stack as the second seed. Only the second result is stored in sel.
pub struct TrialPair {
    pub start: RowPoint,
    pub loads: Seq<ReplayState>,
    pub first: TrialCall,
    pub second: TrialCall,
    pub next: RowPoint,
}

impl TrialPair {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, child: usize) -> bool {
        let a = self.start.active;
        let l = a.slots;
        let v = self.loads;
        let b = self.first.caller;
        let c = self.first.next;
        let d = self.second.caller;
        let e = self.second.next;
        &&& v.len() == 5 && b.active.id == id && b.active.slots == l
        &&& b.heaps == self.start.heaps && b.callers == self.start.callers
        &&& parse_local(fs,id,a.vm,v[0],l,l) && parse_local(fs,id,v[0],v[1],l,l)
        &&& parse_local(fs,id,v[1],v[2],l,l) && parse_local(fs,id,v[2],b.active.vm,l,l)
        &&& self.first.steps(fs,child)
        &&& d.active.id == id && d.active.slots == c.active.slots
        &&& d.heaps == c.heaps && d.callers == c.callers
        &&& parse_local(fs,id,c.active.vm,v[3],c.active.slots,c.active.slots)
        &&& parse_local(fs,id,v[3],v[4],c.active.slots,c.active.slots)
        &&& parse_local(fs,id,v[4],d.active.vm,c.active.slots,c.active.slots)
        &&& self.second.steps(fs,child)
        &&& parse_local(fs,id,e.active.vm,self.next.active.vm,e.active.slots,self.next.active.slots)
        &&& self.next.active.id == id && self.next.heaps == e.heaps && self.next.callers == e.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, child: usize, p: int, mask: int, g: u64)
        requires trial_code(fs,child), trial_pair_code(fs,id,child,p,mask,g),
            self.steps(fs,id,child), self.start.active.id == id, self.start.active.slots.len() == 27,
            self.start.active.vm.frame.pc == p,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let l = a.slots;
            let y = l[2].value;
            let t = crate::division_proof::trial_slots(l[10].value,l[mask].value,y,g);
            &&& b.slots == l.update(10,self.second.exit.active.slots[0])
            &&& b.slots[10].value == crate::division_proof::trial_slots(t,l[mask+1].value,y,(g+1) as u64)
            &&& b.vm.stack == a.vm.stack && b.id == id && b.vm.frame.pc == p+10
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.start.heaps && self.next.callers == self.start.callers
            &&& self.second.entered.active.slots[0] == self.first.exit.active.slots[0]
        }),
    {
        reveal(TrialPair::steps);
        reveal(TrialCall::steps);
        let a = self.start.active;
        let l = a.slots;
        let v = self.loads;
        let b = self.first.caller.active.vm;
        let c = self.first.next.active.vm;
        let d = self.second.caller.active.vm;
        let e = self.second.next.active.vm;
        let n = a.vm.stack.len() as int;
        assert(v[0].frame.pc == p+1 && v[0].stack == a.vm.stack.push(l[10]));
        assert(v[1].frame.pc == p+2 && v[1].stack == v[0].stack.push(l[mask]));
        assert(v[2].frame.pc == p+3 && v[2].stack == v[1].stack.push(l[2]));
        assert(b.frame.pc == p+4 && b.stack == v[2].stack.push(arg(g)));
        assert(self.first.entered.active.slots[3] == b.stack[n+3]);
        self.first.result(fs,child);
        assert(ext_equal(b.stack.take(n),a.vm.stack));
        assert(c.stack == a.vm.stack.push(self.first.exit.active.slots[0]));
        assert(v[3].frame.pc == p+6 && v[3].stack == c.stack.push(l[mask+1]));
        assert(v[4].frame.pc == p+7 && v[4].stack == v[3].stack.push(l[2]));
        assert(d.frame.pc == p+8 && d.stack == v[4].stack.push(arg((g+1) as u64)));
        assert(self.second.entered.active.slots[3] == d.stack[n+3]);
        self.second.result(fs,child);
        assert(ext_equal(d.stack.take(n),a.vm.stack));
        assert(e.stack == a.vm.stack.push(self.second.exit.active.slots[0]));
        assert(self.first.entered.active.slots[0] == l[10]);
        assert(self.first.entered.active.slots[1] == l[mask]);
        assert(self.first.entered.active.slots[2] == l[2]);
        assert(self.second.entered.active.slots[0] == self.first.exit.active.slots[0]);
        assert(self.second.entered.active.slots[1] == l[mask+1]);
        assert(self.second.entered.active.slots[2] == l[2]);
    }

    pub proof fn board(self, other: TrialPair, fs: Seq<Function>, id: usize, child: usize,
        p: int, op: u64, x: u64, y: u64, z: u64, slot: u64)
        requires trial_code(fs,child), trial_pair_code(fs,id,child,p,21,8),
            trial_pair_code(fs,id,child,p+10,23,12), self.steps(fs,id,child),
            other.steps(fs,id,child), self.next == other.start,
            self.start.active.id == id, self.start.active.vm.frame.pc == p,
            self.start.active.slots.len() == 27, slot < 64,
            crate::division_proof::division_domain(op,x,y,z),
            ({
                let l = self.start.active.slots;
                let t = (x as int-crate::division_proof::division_offset(op)) as u64;
                &&& l[0].value == op && l[1].value == t && l[2].value == y
                &&& l[21].value == crate::division_proof::trial_mask(t,y,8,64)
                &&& l[22].value == crate::division_proof::trial_mask(t,y,9,64)
                &&& l[23].value == crate::division_proof::trial_mask(t,y,12,64)
                &&& l[24].value == crate::division_proof::trial_mask(t,y,13,64)
            }),
        ensures ({
            let l = self.start.active.slots;
            let b = other.next.active;
            let t = l[1].value;
            &&& b.id == id && b.vm.frame.pc == p+20 && b.vm.stack == self.start.active.vm.stack
            &&& other.next.heaps == self.start.heaps && other.next.callers == self.start.callers
            &&& b.vm.frame.base == self.start.active.vm.frame.base
            &&& b.vm.frame.depth == self.start.active.vm.frame.depth
            &&& b.slots == l.update(10,other.second.exit.active.slots[0])
            &&& (b.slots[10].value & (1u64 << slot) != 0) ==
                (l[10].value & (1u64 << slot) != 0 || (8 <= slot < 16 &&
                    exists |k:u64,j:u64| k < 64 && j < 64 &&
                    #[trigger] crate::division_proof::trial_column(
                        crate::division_proof::trial_word(t,y,k),y,j) == slot))
        }),
    {
        self.advance(fs,id,child,p,21,8);
        other.advance(fs,id,child,p+10,23,12);
        let l = self.start.active.slots;
        let b = other.next.active;
        assert(ext_equal(b.slots,l.update(10,other.second.exit.active.slots[0])));
        assert(b.slots[10].value == crate::division_proof::trial_board(l[10].value,l[1].value,y,64));
        crate::division_proof::division_trial_slots(op,x,y,z,l[10].value,slot);
    }
}

/// Between the break and the first trial_slots, only quotient mode
/// checks q against out. The callee is the decoded three-instruction not.
pub closed spec fn quotient_code(fs: Seq<Function>, id: usize, neg: usize, p: int) -> bool {
    let c = fs[id as int].code@;
    let n = fs[neg as int].code@;
    &&& neg < id < fs.len() && 0 <= p && p+11 < c.len() <= usize::MAX
    &&& c[p].kind == Kind::Local(Local::Get(9))
    &&& c[p+1].kind == Kind::If((p+11) as usize)
    &&& c[p+2].kind == Kind::Local(Local::Get(15))
    &&& c[p+3].kind == Kind::Local(Local::Get(7))
    &&& c[p+4].kind == Kind::Op(10) && c[p+5].kind == Kind::Call(neg)
    &&& c[p+6].kind == Kind::If((p+10) as usize)
    &&& c[p+7].kind is Text && c[p+8].kind == Kind::Op(23)
    &&& c[p+9].kind == Kind::End(None) && c[p+10].kind == Kind::End(None)
    &&& fs[neg as int].args == 1 && fs[neg as int].slots == 1 && n.len() == 4
    &&& n[0].kind == Kind::Local(Local::Get(0)) && n[1].kind == Kind::Local(Local::Push(0))
    &&& n[2].kind == Kind::Op(10) && n[3].kind == Kind::Finish
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> quotient_code(fs@,id,neg,p as int)))]
fn check_quotient(fs: &[Function], id: usize, neg: usize, p: usize) -> bool {
    use Local::{Get, Push};
    if neg >= id || id >= fs.len() { return false; }
    let c = &fs[id].code;
    let n = &fs[neg].code;
    p < c.len() && c.len()-p > 11
        && matches!(c[p].kind, Kind::Local(Get(9)))
        && matches!(c[p+1].kind, Kind::If(k) if k == p+11)
        && matches!(c[p+2].kind, Kind::Local(Get(15)))
        && matches!(c[p+3].kind, Kind::Local(Get(7)))
        && matches!(c[p+4].kind, Kind::Op(10)) && matches!(c[p+5].kind, Kind::Call(i) if i == neg)
        && matches!(c[p+6].kind, Kind::If(k) if k == p+10)
        && matches!(c[p+7].kind, Kind::Text { .. }) && matches!(c[p+8].kind, Kind::Op(23))
        && matches!(c[p+9].kind, Kind::End(None)) && matches!(c[p+10].kind, Kind::End(None))
        && fs[neg].args == 1 && fs[neg].slots == 1 && n.len() == 4
        && matches!(n[0].kind, Kind::Local(Get(0))) && matches!(n[1].kind, Kind::Local(Push(0)))
        && matches!(n[2].kind, Kind::Op(10)) && matches!(n[3].kind, Kind::Finish)
}

const DIV_MIDDLE: [Kind;46] = {
    use Kind::{Local as L, Op, Call, If, Else, End};
    use Local::{Get, Set, Push};
    [
        L(Get(9)), If(207), L(Get(12)), L(Push(63)), Op(6),
        L(Push(2)), Op(5), L(Get(25)), Op(8), L(Get(16)),
        L(Push(63)), Op(6), Op(8), L(Push(40)), Op(0), L(Set(19)),
        L(Get(12)), L(Get(2)), Op(11), Call(0), If(206),
        L(Get(15)), L(Push(1)), L(Get(11)), Op(5), Op(8), L(Set(15)),
        End(None), Else(224), L(Get(17)), L(Get(11)), Call(53),
        L(Push(2)), Op(5), L(Get(18)), L(Get(11)), Call(53),
        L(Push(1)), Op(5), Op(8), L(Get(26)), L(Get(11)),
        Call(53), Op(8), L(Set(19)), End(None),
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> a == b))]
fn same_div_op(a: Kind, b: Kind) -> bool {
    match (a, b) {
        (Kind::Op(a),Kind::Op(b)) => a==b,
        (Kind::Call(a),Kind::Call(b)) => a==b,
        (Kind::If(a),Kind::If(b)) => a==b,
        (Kind::Else(a),Kind::Else(b)) => a==b,
        (Kind::End(None),Kind::End(None)) => true,
        (Kind::Local(Local::Get(a)),Kind::Local(Local::Get(b))) => a==b,
        (Kind::Local(Local::Set(a)),Kind::Local(Local::Set(b))) => a==b,
        (Kind::Local(Local::Push(a)),Kind::Local(Local::Push(b))) => a==b,
        _ => false,
    }
}

/// The caller has already checked PC targets and stack heights.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires valid_program(fs@, PRIMITIVES@),
    ensures ok ==> trial_loop_code(fs@,id,neg),
))]
pub fn check_trial_loop(fs: &[Function], id: usize, neg: usize) -> bool {
    if !check_div_loop(fs,id,115,229) || !check_trial_round(fs,id,122)
        || !check_quotient(fs,id,neg,234) || id >= fs.len()
        || neg != 0 || !check_neg_call(fs,0) || !check_sel_bit(fs,53)
        || !check_flag_write(fs,id) { return false; }
    let c = &fs[id].code;
    if c.len() <= 232 || c[178].depth != 0 || c[229].depth != 0 { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 46, id < fs.len(), c.len() > 232, c@ == fs@[id as int].code@,
            forall |p:int| 0 <= p < i ==> (#[trigger] c@[178+p]).kind == DIV_MIDDLE@[p],
        decreases 46-i,
    ))]
    while i < 46 {
        if !same_div_op(c[178+i].kind,DIV_MIDDLE[i]) { return false; }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub struct QuotientCheck {
    pub load: ReplayState,
    pub test: Seq<ReplayState>,
    pub call: RowPoint,
    pub entered: RowPoint,
    pub read: ReplayState,
    pub zero: ReplayState,
    pub exit: RowPoint,
    pub resumed: RowPoint,
}

impl QuotientCheck {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint) -> bool {
        let l = a.active.slots;
        let v = self.test;
        let n = self.entered.active;
        &&& b.active.id == id && b.active.slots == l && b.callers == a.callers && b.heaps == a.heaps
        &&& parse_local(fs,id,a.active.vm,self.load,l,l)
        &&& if self.load.stack.last().value == 0 {
            step_result::<()>(fs,id as int,self.load,b.active.vm,Ok(ReplayProgress::Moved))
        } else {
            &&& v.len() == 3 && step_result::<()>(fs,id as int,self.load,v[0],Ok(ReplayProgress::Moved))
            &&& parse_local(fs,id,v[0],v[1],l,l) && parse_local(fs,id,v[1],v[2],l,l)
            &&& blank_op(fs,id,v[2],self.call.active.vm)
            &&& self.call.active.id == id && self.call.active.slots == l
            &&& self.call.callers == a.callers && self.call.heaps == a.heaps
            &&& self.call.call(fs,self.entered)
            &&& parse_local(fs,n.id,n.vm,self.read,n.slots,n.slots)
            &&& parse_local(fs,n.id,self.read,self.zero,n.slots,n.slots)
            &&& blank_op(fs,n.id,self.zero,self.exit.active.vm)
            &&& self.exit.active.id == n.id && self.exit.active.slots == n.slots
            &&& self.exit.callers == self.entered.callers && self.exit.heaps == self.entered.heaps
            &&& self.exit.resume(fs,self.resumed)
            &&& step_result::<()>(fs,id as int,self.resumed.active.vm,b.active.vm,Ok(ReplayProgress::Moved))
        }
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize, neg: usize, p: int, a: RowPoint, b: RowPoint)
        requires quotient_code(fs,id,neg,p), self.steps(fs,id,a,b),
            a.active.id == id, a.active.slots.len() == 27, a.active.vm.frame.pc == p,
            a.active.vm.stack.len() == a.active.vm.frame.base,
        ensures b.active.id == id, b.active.slots == a.active.slots,
            b.active.vm.frame.pc == if a.active.slots[9].value == 0 { p+11 }
                else if a.active.slots[15].value == a.active.slots[7].value { p+10 } else { p+7 },
            b.active.vm.stack == a.active.vm.stack, b.active.vm.frame.base == a.active.vm.frame.base,
            b.callers == a.callers, b.heaps == a.heaps,
    {
        reveal(QuotientCheck::steps);
        let s = a.active.vm.stack;
        let l = a.active.slots;
        let v = self.test;
        assert(self.load.frame.pc == p+1 && self.load.stack == s.push(l[9]));
        if l[9].value != 0 {
            assert(v[0].frame.pc == p+2 && v[0].stack == s);
            assert(v[1].frame.pc == p+3 && v[1].stack == s.push(l[15]));
            assert(v[2].frame.pc == p+4 && v[2].stack == v[1].stack.push(l[7]));
            let c = self.call.active;
            blank_binary(fs,id,v[2],c.vm,s,l[15],l[7],10);
            let n = self.entered.active;
            assert(n.id == neg && n.slots[0] == c.vm.stack[s.len() as int]);
            assert(ext_equal(c.vm.stack.take(s.len() as int),s));
            assert(self.read.frame.pc == 1 && self.read.stack == s.push(n.slots[0]));
            assert(self.zero.frame.pc == 2 && self.zero.stack == self.read.stack.push(arg(0)));
            blank_binary(fs,neg,self.zero,self.exit.active.vm,s,n.slots[0],arg(0),10);
            assert(self.exit.callers.last() == c);
            assert(self.resumed.active.vm.frame.pc == p+6);
            assert(self.resumed.active.vm.stack == self.exit.active.vm.stack);
            assert(b.active.vm.frame.pc == if l[15].value == l[7].value { p+10 } else { p+7 });
        }
    }
}

/// A successful visit to long_div. The next iteration must use the
/// actual tail result, including the local holding the incremented k.
pub struct DivVisit {
    pub start: RowPoint,
    pub head: DivHead,
    pub round: TrialRound,
    pub middle: DivMiddle,
    pub increment: RowPoint,
    pub tail: DivTail,
}

pub open spec fn trial_column(l: Seq<ReplayWord>, k: u64) -> u64 {
    div_flag(l[9].value != 0,dv::trial_word(l[1].value,l[2].value,k),l[2].value,
        l[17].value,l[18].value,l[26].value,k)
}

spec fn trial_invariant(a: RowPoint, id: usize, initial: Seq<ReplayWord>, k: nat) -> bool {
    let l = a.active.slots;
    let x = initial[1].value;
    let y = initial[2].value;
    &&& a.active.id == id && a.active.vm.frame.pc == 115
    &&& a.active.vm.stack.len() == a.active.vm.frame.base && l.len() == 27
    &&& l[0] == initial[0] && l[1] == initial[1] && l[2] == initial[2]
    &&& l[7] == initial[7] && l[9] == initial[9] && l[10] == initial[10]
    &&& l[3] == initial[3] && l[5] == initial[5]
    &&& l[4] == initial[4] && l[6] == initial[6]
    &&& l[17] == initial[17] && l[18] == initial[18] && l[26] == initial[26]
    &&& l[25].value == (y >> 63u64) << 1u64
    &&& l[9].value != 0 ==> l[15].value == dv::quotient_bits(x,y,k)
    &&& l[11].value == k && k <= 64
    &&& l[21].value == crate::division_proof::trial_mask(x,y,8,k)
    &&& l[22].value == crate::division_proof::trial_mask(x,y,9,k)
    &&& l[23].value == crate::division_proof::trial_mask(x,y,12,k)
    &&& l[24].value == crate::division_proof::trial_mask(x,y,13,k)
}

pub closed spec fn trial_loop_code(fs: Seq<Function>, id: usize, neg: usize) -> bool {
    &&& div_loop_code(fs,id,115,229) && trial_round_code(fs,id,122)
    &&& div_middle_code(fs,id) && quotient_code(fs,id,neg,234)
}

impl DivVisit {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, next: RowPoint) -> bool {
        &&& self.head.steps(fs,id,self.start,self.round.start)
        &&& self.round.start.active.vm.frame.pc == 122 && self.round.steps(fs,id)
        &&& self.middle.steps(fs,id,self.round.next,self.increment)
        &&& self.tail.steps(fs,id,self.increment,next)
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, neg: usize, next: RowPoint,
        initial: Seq<ReplayWord>, k: nat)
        requires trial_loop_code(fs,id,neg), initial.len() == 27, initial[2].value > 0,
            trial_invariant(self.start,id,initial,k), self.steps(fs,id,next),
        ensures trial_invariant(next,id,initial,k+1), k < 64,
            flag_appended(self.start,next,trial_column(initial,k as u64)),
    {
        reveal(DivVisit::steps);
        self.head.test(fs,id,115,229,11,64,self.start,self.round.start);
        assert(k < 64);
        self.round.advance(fs,id,122);
        self.middle.advance(fs,id,self.round.next,self.increment);
        let l = self.increment.active.slots;
        let m = self.round.next.active.slots;
        assert(l[11] == m[11]);
        dv::quotient_bit_step(initial[1].value,initial[2].value,k as u64);
        self.tail.increment(fs,id,115,229,11,64,self.increment,next);
        assert(l[21] == m[21] && l[22] == m[22] && l[23] == m[23] && l[24] == m[24]);
    }
}

pub struct TrialLoop {
    pub start: RowPoint,
    pub visits: Seq<DivVisit>,
    pub stop: RowPoint,
    pub last: DivHead,
    pub check: RowPoint,
    pub compare: QuotientCheck,
    pub branch: RowPoint,
}

impl TrialLoop {
    pub open spec fn at(self, i: int) -> RowPoint {
        if i == self.visits.len() { self.stop } else { self.visits[i].start }
    }

    pub open spec fn entry(self, id: usize) -> bool {
        let a = self.start.active;
        let l = a.slots;
        &&& a.id == id && a.vm.frame.pc == 115 && a.vm.frame.base == a.vm.stack.len()
        &&& l.len() == 27 && l[2].value > 0 && l[11].value == 0
        &&& l[15].value == 0 && l[25].value == (l[2].value >> 63u64) << 1u64
        &&& l[21].value == 0 && l[22].value == 0 && l[23].value == 0 && l[24].value == 0
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, end: RowPoint) -> bool {
        let b = self.branch;
        &&& self.start == self.at(0)
        &&& forall |i:int| 0 <= i < self.visits.len() ==>
            (#[trigger] self.visits[i]).steps(fs,id,self.at(i+1))
        &&& self.last.steps(fs,id,self.stop,self.check) && self.check.active.vm.frame.pc == 234
        &&& self.compare.steps(fs,id,self.check,b)
        &&& if b.active.vm.frame.pc == 244 {
            &&& step_result::<()>(fs,id as int,b.active.vm,end.active.vm,Ok(ReplayProgress::Moved))
            &&& end.active.slots == b.active.slots && end.active.id == id
            &&& end.callers == b.callers && end.heaps == b.heaps
        } else { end == b }
    }

    proof fn prefix(self, fs: Seq<Function>, id: usize, neg: usize, end: RowPoint, k: nat)
        requires trial_loop_code(fs,id,neg), self.entry(id), self.steps(fs,id,end), k <= self.visits.len(),
        ensures trial_invariant(self.at(k as int),id,self.start.active.slots,k),
        decreases k,
    {
        if k == 0 {
            dv::quotient_bit_step(self.start.active.slots[1].value,self.start.active.slots[2].value,0);
        } else {
            self.prefix(fs,id,neg,end,(k-1) as nat);
            let v = self.visits[k-1];
            assert(v.steps(fs,id,self.at(k-1+1)));
            v.advance(fs,id,neg,self.at(k as int),self.start.active.slots,(k-1) as nat);
        }
    }

    pub proof fn column(self, fs: Seq<Function>, id: usize, neg: usize, end: RowPoint, k: u64)
        requires trial_loop_code(fs,id,neg), self.entry(id), self.steps(fs,id,end),
            k < self.visits.len(), k < 64,
        ensures flag_appended(self.visits[k as int].start,self.at(k as int+1),
            trial_column(self.start.active.slots,k)),
    {
        self.prefix(fs,id,neg,end,k as nat);
        let v = self.visits[k as int];
        assert(v.steps(fs,id,self.at(k as int+1)));
        v.advance(fs,id,neg,self.at(k as int+1),self.start.active.slots,k as nat);
    }

    /// A wrong quotient reaches the error text at 241. A successful
    /// trace reaches the first selector at 245 without changing the seed.
    pub proof fn finish(self, fs: Seq<Function>, id: usize, neg: usize, end: RowPoint)
        requires trial_loop_code(fs,id,neg), self.entry(id), self.steps(fs,id,end),
        ensures self.visits.len() == 64, end.active.id == id, ({
            let a = self.start.active.slots;
            let l = end.active.slots;
            let x = a[1].value;
            let y = a[2].value;
            &&& l.len() == 27 && l[0] == a[0] && l[1] == a[1] && l[2] == a[2]
            &&& l[7] == a[7] && l[9] == a[9] && l[10] == a[10] && l[11].value == 64
            &&& l[3] == a[3] && l[4] == a[4] && l[5] == a[5] && l[6] == a[6]
            &&& end.active.vm.stack.len() == end.active.vm.frame.base
            &&& a[9].value != 0 ==> l[15].value == x / y
            &&& end.active.vm.frame.pc == if a[9].value != 0 && l[15].value != a[7].value {
                241int
            } else { 245int }
            &&& l[21].value == crate::division_proof::trial_mask(x,y,8,64)
            &&& l[22].value == crate::division_proof::trial_mask(x,y,9,64)
            &&& l[23].value == crate::division_proof::trial_mask(x,y,12,64)
            &&& l[24].value == crate::division_proof::trial_mask(x,y,13,64)
        }),
    {
        self.prefix(fs,id,neg,end,self.visits.len());
        self.last.test(fs,id,115,229,11,64,self.stop,self.check);
        assert(self.visits.len() == 64);
        self.compare.advance(fs,id,neg,234,self.check,self.branch);
        if self.branch.active.vm.frame.pc == 244 {
            assert(fs[id as int].code@[244].kind == Kind::End(None));
        }
    }
}

/// A successful iteration appends exactly the table entry selected by the
/// three column bits. Table contents belong to the caller.
pub open spec fn flag_appended(start: RowPoint, next: RowPoint, flag: u64) -> bool {
    let l = start.active.slots;
    let h = start.heaps.last();
    let z = next.heaps.last();
    let dst = l[3].value as int;
    let tab = l[5].value as int;
    let src = h.words()[tab]@[flag as int] as int;
    &&& start.heaps.len() > 0 && h.valid() && z.valid()
    &&& 0 < dst < h.words().len() && 0 < tab < h.words().len()
    &&& flag < h.words()[tab]@.len() && 0 < src < h.words().len()
    &&& next.heaps == start.heaps.push(h).push(z)
    &&& h.edited(&z,dst as usize,h.words()[dst]@ + h.words()[src]@)
    &&& h.grew(&z,h.words()[src]@.len() as int)
}

pub open spec fn div_flag(q: bool, n: u64, y: u64, a: u64, b: u64, c: u64, k: u64) -> u64 {
    if q {
        (((n >> 63u64) << 2u64) | ((y >> 63u64) << 1u64)
            | ((n ^ y ^ n.wrapping_sub(y)) >> 63u64)).wrapping_add(40)
    } else {
        (((a >> k) & 1u64) << 2u64) | (((b >> k) & 1u64) << 1u64) | ((c >> k) & 1u64)
    }
}

pub closed spec fn div_middle_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& valid_program(fs, PRIMITIVES@) && id < fs.len()
    &&& fs[id as int].slots == 27 && 232 < c.len() <= usize::MAX
    &&& c[178].depth == 0 && c[229].depth == 0
    &&& flag_write_code(fs,id) && neg_code(fs,0) && sel_bit_code(fs,53)
    &&& forall |p:int| 0 <= p < 46 ==> (#[trigger] c[178+p]).kind == DIV_MIDDLE@[p]
}

/// PC-indexed points. Only the executed arm needs evidence.
pub struct DivMiddle {
    pub at: Seq<RowPoint>,
    pub neg: NegCall,
    pub selectors: Seq<SelBitCall>,
    pub write: FlagWrite,
}

impl DivMiddle {
    spec fn taken(self, i: int) -> bool {
        self.at[i].active.vm.stack.last().value != 0
    }

    spec fn dest(self, i: int) -> int {
        match DIV_MIDDLE@[i-178] {
            Kind::If(j) => if self.taken(i) { i+1 } else { j as int },
            Kind::Else(j) => j as int,
            _ => i+1,
        }
    }

    spec fn sel(i: int) -> int {
        if i == 209 { 0int } else if i == 214 { 1int } else { 2int }
    }

    #[verifier::opaque]
    spec fn edge(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        let a = self.at[i];
        let b = self.at[self.dest(i)];
        let x = a.active;
        let y = b.active;
        &&& x.id == id && x.vm.frame.pc == i && y.id == id
        &&& a.heaps == b.heaps && a.callers == b.callers
        &&& match fs[id as int].code@[i].kind {
            Kind::Local(_) => parse_local(fs,id,x.vm,y.vm,x.slots,y.slots),
            Kind::Op(n) => n < 12 && x.slots == y.slots && blank_op(fs,id,x.vm,y.vm),
            Kind::Call(0) => self.neg.caller == a && self.neg.next == b && self.neg.steps(fs,0),
            Kind::Call(53) => {
                let call = self.selectors[Self::sel(i)];
                call.caller == a && call.next == b && call.steps(fs,53)
            },
            Kind::If(_) | Kind::Else(_) | Kind::End(None) => x.slots == y.slots
                && step_result::<()>(fs,id as int,x.vm,y.vm,Ok(ReplayProgress::Moved)),
            _ => false,
        }
    }

    spec fn live(self, i: int) -> bool {
        if i < 180 { true }
        else if self.taken(179) { i <= 198 || i == 206 || (i <= 205 && self.taken(198)) }
        else { i >= 207 }
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, start: RowPoint, next: RowPoint) -> bool {
        &&& self.at.len() == 225 && self.selectors.len() == 3
        &&& self.at[178] == start && self.at[224] == self.write.start
        &&& self.write.steps(fs,id) && self.write.next == next
        &&& forall |i:int| 178<=i<224 && self.live(i) ==> #[trigger] self.edge(fs,id,i)
    }

    spec fn state(self, i: int, id: usize) -> bool {
        let a = self.at[178];
        let b = self.at[i];
        &&& b.active.id == id && b.active.vm.frame.pc == i
        &&& b.callers == a.callers && b.heaps == a.heaps
        &&& b.active.vm.frame.base == a.active.vm.frame.base
        &&& b.active.vm.frame.depth == a.active.vm.frame.depth
        &&& b.active.vm.fuel <= a.active.vm.fuel
    }

    proof fn one(self, fs: Seq<Function>, id: usize, start: RowPoint, end: RowPoint, i: int)
        requires div_middle_code(fs,id), self.steps(fs,id,start,end), 178<=i<224, self.live(i),
            self.state(i,id),
        ensures self.state(self.dest(i),id), ({
            let a = self.at[i].active;
            let b = self.at[self.dest(i)].active;
            let s = a.vm.stack;
            let t = b.vm.stack;
            let n = s.len() as int;
            let z = t.last();
            let top = s.last().value;
            &&& !(DIV_MIDDLE@[i-178] is Local) ==> b.slots == a.slots
            &&& match DIV_MIDDLE@[i-178] {
                Kind::Local(op) => t == crate::control::local_stack(op,s,a.slots)
                    && b.slots == crate::control::local_slots(op,s,a.slots),
                Kind::If(_) => t == s.drop_last(),
                Kind::Else(_) | Kind::End(None) => t == s,
                Kind::Op(op) => t == s.drop_last().drop_last().push(z)
                    && crate::audit_rules::word_result(op,s[n-2].value,top,z.value),
                Kind::Call(0) => t == s.drop_last().push(z) && z.value == (top == 0) as u64,
                Kind::Call(53) => t == s.drop_last().drop_last().push(z)
                    && z.value == if top < 64 { (s[n-2].value >> top) & 1u64 } else { 0u64 },
                _ => false,
            }
        }),
    {
        assert(self.edge(fs,id,i));
        reveal(DivMiddle::edge);
        assert(fs[id as int].code@[178+(i-178)].kind == DIV_MIDDLE@[i-178]);
        let a = self.at[i].active;
        let b = self.at[self.dest(i)].active;
        let s = a.vm.stack;
        match DIV_MIDDLE@[i-178] {
            Kind::Call(0) => {
                self.neg.advance(fs,0);
                assert(ext_equal(s.take(s.len()-1),s.drop_last()));
            },
            Kind::Call(53) => {
                self.selectors[Self::sel(i)].advance(fs,53);
                assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last()));
            },
            Kind::Op(n) => {
                reveal(blank_op);
                crate::audit_rules::numeric_row(n);
                blank_prefix(n,a.vm,b.vm);
                assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last()));
            },
            _ => {},
        }
    }


    spec fn balanced(self, i: int, id: usize) -> bool {
        &&& self.state(i,id) && self.at[i].active.slots.len() == 27
        &&& self.at[i].active.vm.stack == self.at[178].active.vm.stack
    }

    proof fn quotient(self, fs: Seq<Function>, id: usize, start: RowPoint, next: RowPoint)
        requires div_middle_code(fs,id), self.steps(fs,id,start,next), self.balanced(180,id),
            self.taken(179), self.at[180].active.slots[11].value < 64,
        ensures self.balanced(224,id), ({
            let l = self.at[180].active.slots;
            let m = self.at[224].active.slots;
            &&& m == l.update(19,m[19]).update(15,m[15])
            &&& m[19].value == (((l[12].value >> 63u64) << 2u64)
                | l[25].value | (l[16].value >> 63u64)).wrapping_add(40)
            &&& m[15].value == if l[12].value < l[2].value { l[15].value }
                else { l[15].value | (1u64 << l[11].value) }
        }),
    {
        let l = self.at[180].active.slots;
        let m = self.at[224].active.slots;
        self.one(fs,id,start,next,180);
        self.one(fs,id,start,next,181);
        self.one(fs,id,start,next,182);
        self.one(fs,id,start,next,183);
        self.one(fs,id,start,next,184);
        self.one(fs,id,start,next,185);
        self.one(fs,id,start,next,186);
        self.one(fs,id,start,next,187);
        self.one(fs,id,start,next,188);
        self.one(fs,id,start,next,189);
        self.one(fs,id,start,next,190);
        self.one(fs,id,start,next,191);
        self.one(fs,id,start,next,192);
        self.one(fs,id,start,next,193);
        self.one(fs,id,start,next,194);
        self.one(fs,id,start,next,195);
        self.one(fs,id,start,next,196);
        self.one(fs,id,start,next,197);
        self.one(fs,id,start,next,198);
        assert(self.taken(198) == (l[12].value >= l[2].value));
        if self.taken(198) {
            self.one(fs,id,start,next,199);
            self.one(fs,id,start,next,200);
            self.one(fs,id,start,next,201);
            self.one(fs,id,start,next,202);
            self.one(fs,id,start,next,203);
            self.one(fs,id,start,next,204);
            self.one(fs,id,start,next,205);
        }
        assert(self.state(206,id));
        self.one(fs,id,start,next,206);
        assert(ext_equal(self.at[224].active.vm.stack,self.at[178].active.vm.stack));
        assert(ext_equal(m,l.update(19,m[19]).update(15,m[15])));
    }

    proof fn remainder(self, fs: Seq<Function>, id: usize, start: RowPoint, next: RowPoint)
        requires div_middle_code(fs,id), self.steps(fs,id,start,next), self.balanced(207,id),
            !self.taken(179), self.at[207].active.slots[11].value < 64,
        ensures self.balanced(224,id), ({
            let l = self.at[207].active.slots;
            let m = self.at[224].active.slots;
            &&& m == l.update(19,m[19])
            &&& m[19].value == div_flag(false,l[12].value,l[2].value,
                l[17].value,l[18].value,l[26].value,l[11].value)
        }),
    {
        self.one(fs,id,start,next,207);
        self.one(fs,id,start,next,208);
        self.one(fs,id,start,next,209);
        self.one(fs,id,start,next,210);
        self.one(fs,id,start,next,211);
        self.one(fs,id,start,next,212);
        self.one(fs,id,start,next,213);
        self.one(fs,id,start,next,214);
        self.one(fs,id,start,next,215);
        self.one(fs,id,start,next,216);
        self.one(fs,id,start,next,217);
        self.one(fs,id,start,next,218);
        self.one(fs,id,start,next,219);
        self.one(fs,id,start,next,220);
        self.one(fs,id,start,next,221);
        self.one(fs,id,start,next,222);
        self.one(fs,id,start,next,223);
        assert(ext_equal(self.at[224].active.vm.stack,self.at[178].active.vm.stack));
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize, start: RowPoint, next: RowPoint)
        requires div_middle_code(fs,id), self.steps(fs,id,start,next),
            start.active.id == id, start.active.slots.len() == 27, start.active.vm.frame.pc == 178,
            start.active.vm.stack.len() == start.active.vm.frame.base,
            ({
                let l = start.active.slots;
                let n = l[12].value;
                let y = l[2].value;
                &&& l[11].value < 64 && l[25].value == (y >> 63u64) << 1u64
                &&& l[16].value == n ^ y ^ n.wrapping_sub(y)
            }),
        ensures ({
            let a = start.active;
            let b = next.active;
            let l = a.slots;
            let m = b.slots;
            let q = l[9].value != 0;
            &&& b.id == id && b.vm.frame.pc == 229 && next.callers == start.callers
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.stack == a.vm.stack && b.vm.fuel <= a.vm.fuel && m.len() == 27
            &&& m == l.update(19,m[19]).update(15,m[15])
            &&& m[15].value == if q && l[12].value >= l[2].value {
                l[15].value | (1u64 << l[11].value)
            } else { l[15].value }
            &&& m[19].value == div_flag(q,l[12].value,l[2].value,
                l[17].value,l[18].value,l[26].value,l[11].value)
            &&& flag_appended(start,next,m[19].value)
        }),
    {
        self.one(fs,id,start,next,178);
        self.one(fs,id,start,next,179);
        let l = start.active.slots;
        let m = self.at[224].active.slots;
        assert(ext_equal(self.at[self.dest(179)].active.vm.stack,start.active.vm.stack));
        if self.taken(179) {
            self.quotient(fs,id,start,next);
        } else {
            self.remainder(fs,id,start,next);
            assert(ext_equal(m,l.update(19,m[19]).update(15,m[15])));
        }
        self.write.advance(fs,id);
    }
}

}
// Prefix of selectors.o64 long_div. The error text's byte offsets are
// irrelevant to the branch destination, so only its kind is checked.
const DIV_PREFIX: [Kind;115] = {
    use Kind::{Local as L, Op, Call, If, Else, End, Text};
    use Local::{Get, Set, Push};
    [
        L(Get(0)), L(Push(11)), L(Push(12)), Call(1), L(Set(8)), L(Get(0)),
        L(Push(11)), Op(10), L(Get(0)), L(Push(30)), Op(10), Op(8),
        L(Set(9)), L(Push(0)), L(Get(2)), Call(73), L(Set(10)), L(Get(8)),
        If(37), L(Get(10)), L(Get(1)), Call(73), L(Set(10)), L(Get(10)),
        L(Get(1)), L(Push(1)), L(Get(1)), L(Push(1)), Op(1), L(Push(8)),
        Call(72), L(Set(10)), L(Get(1)), L(Push(1)), Op(1), L(Set(1)),
        End(None), L(Get(2)), L(Push(63)), Op(6), L(Push(1)), Op(5),
        L(Set(25)), L(Get(9)), Call(0), If(115), L(Get(1)), L(Push(1)),
        Op(6), L(Get(2)), Op(4), L(Push(1)), Op(5), L(Get(1)),
        L(Push(1)), Op(7), Op(8), L(Set(17)), L(Get(17)), L(Get(2)),
        Op(11), If(65), L(Push(0)), L(Set(18)), Else(68), L(Get(2)),
        L(Set(18)), End(None), L(Get(17)), L(Get(18)), Op(1), L(Set(13)),
        L(Get(8)), If(90), L(Get(13)), L(Set(17)), L(Push(1)), L(Set(18)),
        L(Get(13)), L(Push(1)), Op(0), L(Set(20)), L(Get(10)), L(Get(17)),
        L(Get(18)), L(Get(20)), L(Push(0)), Call(72), L(Set(10)), Else(100),
        L(Get(13)), L(Set(20)), L(Get(10)), L(Get(17)), L(Get(18)), L(Get(20)),
        L(Push(8)), Call(72), L(Set(10)), End(None), L(Get(20)), L(Get(7)),
        Op(10), Call(0), If(108), Text { start: 0, end: 0 }, Op(23), End(None),
        L(Get(17)), L(Get(18)), Op(9), L(Get(20)), Op(9), L(Set(26)),
        End(None),
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> div_prefix_code(fs@,id)))]
pub fn check_div_prefix(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() || fs[id].args != 8 || fs[id].slots != 27 || fs[id].code.len() <= 115
        || !check_between_call(fs,1,0) || !check_neg_call(fs,0)
        || !check_guard_set(fs,73,0) || !check_div_used(fs,72) { return false; }
    let c = &fs[id].code;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=115, id<fs.len(), c.len()>115, c@ == fs@[id as int].code@,
            forall |j:int| 0<=j<i ==> prefix_kind((#[trigger] c@[j]).kind,j),
        decreases 115-i,
    ))]
    while i < 115 {
        if i == 105 {
            if !matches!(c[i].kind,Kind::Text { .. }) { return false; }
        } else {
            if !same_div_op(c[i].kind,DIV_PREFIX[i]) { return false; }
        }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn prefix_kind(k: Kind, i: int) -> bool {
    if i == 105 { k is Text } else { k == DIV_PREFIX@[i] }
}

pub closed spec fn div_prefix_code(fs: Seq<Function>, id: usize) -> bool {
    &&& id < fs.len() && fs[id as int].args == 8 && fs[id as int].slots == 27
    &&& fs[id as int].code@.len() > 115
    &&& between_code(fs,1,0) && neg_code(fs,0) && guard_code(fs,73,0) && used_code(fs,72)
    &&& forall |j:int| 0<=j<115 ==> prefix_kind((#[trigger] fs[id as int].code@[j]).kind,j)
}

use crate::division_proof as dv;

pub open spec fn div_seed(op: u64, x: u64, y: u64) -> u64 {
    let p = op == 11 || op == 12;
    let a = guard_bits(0,y);
    let n = if p { x.wrapping_sub(1) } else { x };
    let b = if p { used_bits(guard_bits(a,x),x,1,n,8) } else { a };
    let t = dv::trial_word(n,y,0);
    let sub = if t < y { 0u64 } else { y };
    let r = t.wrapping_sub(sub);
    if op == 11 || op == 30 { b } else if p {
        used_bits(b,r,1,r.wrapping_add(1),0)
    } else { used_bits(b,t,sub,r,8) }
}

/// States indexed by PC. Only the arm selected by each real If has to
/// supply steps. The trace stops at either the error text or the loop.
pub struct DivPrefix {
    pub caller: RowPoint,
    pub at: Seq<RowPoint>,
    pub between: BetweenCall,
    pub guard: Seq<GuardCall>,
    pub used: Seq<UsedCall>,
    pub neg: Seq<NegCall>,
}

impl DivPrefix {
    spec fn taken(self, i: int) -> bool {
        self.at[i].active.vm.stack.last().value != 0
    }

    spec fn dest(self, i: int) -> int {
        match DIV_PREFIX@[i] {
            Kind::If(j) => if self.taken(i) { i+1 } else { j as int },
            Kind::Else(j) => j as int,
            _ => i+1,
        }
    }

    #[verifier::opaque]
    spec fn edge(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        let a = self.at[i];
        let b = self.at[self.dest(i)];
        let x = a.active;
        let y = b.active;
        &&& x.id == id && x.vm.frame.pc == i && y.id == id
        &&& a.heaps == b.heaps && a.callers == b.callers
        &&& match fs[id as int].code@[i].kind {
            Kind::Local(_) => parse_local(fs,id,x.vm,y.vm,x.slots,y.slots),
            Kind::Op(n) => n < 12 && x.slots == y.slots && blank_op(fs,id,x.vm,y.vm),
            Kind::Call(1) => self.between.caller == a && self.between.next == b
                && self.between.steps(fs,1,0),
            Kind::Call(0) => {
                let call = self.neg[if i == 44 {0int} else {1int}];
                call.caller == a && call.next == b && call.steps(fs,0)
            },
            Kind::Call(73) => {
                let call = self.guard[if i == 15 {0int} else {1int}];
                call.caller == a && call.next == b && call.steps(fs,73,0)
            },
            Kind::Call(72) => {
                let call = self.used[if i == 30 {0int} else {1int}];
                call.caller == a && call.next == b && call.steps(fs,72)
            },
            Kind::If(_) | Kind::Else(_) | Kind::End(None) => x.slots == y.slots
                && step_result::<()>(fs,id as int,x.vm,y.vm,Ok(ReplayProgress::Moved)),
            _ => false,
        }
    }

    spec fn live(self, i: int) -> bool {
        if i < 19 { true }
        else if i < 37 { self.taken(18) }
        else if i < 46 { true }
        else if !self.taken(45) { false }
        else if i < 62 { true }
        else if i < 65 { self.taken(61) }
        else if i < 68 { !self.taken(61) }
        else if i < 74 { true }
        else if i < 90 { self.taken(73) }
        else if i < 100 { !self.taken(73) }
        else if i < 105 { true }
        else { i >= 108 && !self.taken(104) }
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, end: RowPoint) -> bool {
        &&& self.at.len() == 116 && self.guard.len() == 2 && self.neg.len() == 2 && self.used.len() == 2
        &&& self.caller.call(fs,self.at[0]) && self.at[0].active.id == id
        &&& forall |i:int| 0<=i<115 && self.live(i) ==> #[trigger] self.edge(fs,id,i)
        &&& end == self.at[if self.taken(45) && self.taken(104) {105int} else {115int}]
    }

    spec fn state(self, i: int, id: usize) -> bool {
        let a = self.at[0];
        let b = self.at[i];
        &&& b.active.id == id && b.active.vm.frame.pc == i
        &&& b.callers == a.callers && b.heaps == a.heaps
        &&& b.active.vm.frame.base == a.active.vm.frame.base
        &&& b.active.vm.frame.depth == a.active.vm.frame.depth
    }

    proof fn one(self, fs: Seq<Function>, id: usize, end: RowPoint, i: int)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), 0<=i<115, self.live(i),
            self.state(i,id),
            DIV_PREFIX@[i] == Kind::Call(73) ==> self.at[i].active.vm.stack.len() >= 2
                && self.taken(i),
        ensures self.state(self.dest(i),id), ({
            let a = self.at[i].active;
            let b = self.at[self.dest(i)].active;
            let s = a.vm.stack;
            let t = b.vm.stack;
            let n = s.len() as int;
            let z = t.last();
            let top = s.last().value;
            &&& !(DIV_PREFIX@[i] is Local) ==> b.slots == a.slots
            &&& match DIV_PREFIX@[i] {
                Kind::Local(op) => t == crate::control::local_stack(op,s,a.slots)
                    && b.slots == crate::control::local_slots(op,s,a.slots),
                Kind::If(_) => t == s.drop_last(),
                Kind::Else(_) | Kind::End(None) => t == s,
                Kind::Op(op) => t == s.drop_last().drop_last().push(z)
                    && crate::audit_rules::word_result(op,s[n-2].value,top,z.value),
                Kind::Call(0) => t == s.drop_last().push(z) && z.value == (top == 0) as u64,
                Kind::Call(1) => t == s.take(n-3).push(z)
                    && z.value == (s[n-2].value <= s[n-3].value <= top) as u64,
                Kind::Call(73) => t == s.take(n-2).push(z) && z.value == guard_bits(s[n-2].value,top),
                Kind::Call(72) => t == s.take(n-5).push(z)
                    && z.value == used_bits(s[n-5].value,s[n-4].value,s[n-3].value,s[n-2].value,top),
                _ => false,
            }
        }),
    {
        assert(self.edge(fs,id,i));
        reveal(DivPrefix::edge);
        assert(fs[id as int].code@[i].kind == DIV_PREFIX@[i]);
        let a = self.at[i].active;
        let b = self.at[self.dest(i)].active;
        let s = a.vm.stack;
        match DIV_PREFIX@[i] {
            Kind::Call(0) => {
                self.neg[if i == 44 {0int} else {1int}].advance(fs,0);
                assert(ext_equal(s.take(s.len()-1),s.drop_last()));
            },
            Kind::Call(1) => self.between.advance(fs,1,0),
            Kind::Call(73) => self.guard[if i == 15 {0int} else {1int}].advance(fs,73,0),
            Kind::Call(72) => self.used[if i == 30 {0int} else {1int}].advance(fs,72),
            Kind::Op(n) => {
                reveal(blank_op);
                crate::audit_rules::numeric_row(n);
                blank_prefix(n,a.vm,b.vm);
                assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last()));
            },
            _ => {},
        }
    }

    spec fn balanced(self, i: int, id:usize) -> bool {
        self.state(i,id) && self.at[i].active.vm.stack == self.at[0].active.vm.stack
            && self.at[i].active.slots.len() == 27
    }

    proof fn modes(self, fs:Seq<Function>, id:usize, end:RowPoint)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), self.balanced(0,id),
            self.at[0].active.slots[2].value > 0,
        ensures ({
            let l = self.at[0].active.slots;
            let op = l[0].value;
            let b = self.at[if self.taken(18) {19int} else {37int}].active.slots;
            &&& self.balanced(if self.taken(18) {19int} else {37int},id)
            &&& b == l.update(8,b[8]).update(9,b[9]).update(10,b[10])
            &&& b[8].value == (11 <= op <= 12) as u64 && self.taken(18) == (11 <= op <= 12)
            &&& b[9].value == (op == 11 || op == 30) as u64
            &&& b[10].value == guard_bits(0,l[2].value)
        }),
    {
        let v = self.at;
        let l = v[0].active.slots;
        let s = v[0].active.vm.stack;
        self.one(fs,id,end,0);
        self.one(fs,id,end,1);
        self.one(fs,id,end,2);
        self.one(fs,id,end,3);
        assert(ext_equal(v[3].active.vm.stack.take(s.len() as int),s));
        self.one(fs,id,end,4);
        self.one(fs,id,end,5);
        self.one(fs,id,end,6);
        self.one(fs,id,end,7);
        self.one(fs,id,end,8);
        self.one(fs,id,end,9);
        self.one(fs,id,end,10);
        self.one(fs,id,end,11);
        assert((0u64|0u64)==0u64 && (0u64|1u64)==1u64 && (1u64|0u64)==1u64) by(bit_vector);
        self.one(fs,id,end,12);
        self.one(fs,id,end,13);
        self.one(fs,id,end,14);
        self.one(fs,id,end,15);
        assert(ext_equal(v[15].active.vm.stack.take(s.len() as int),s));
        self.one(fs,id,end,16);
        self.one(fs,id,end,17);
        self.one(fs,id,end,18);
        assert(self.state(self.dest(18),id));
        assert(self.at[self.dest(18)].active.slots.len() == 27);
        assert(ext_equal(self.at[self.dest(18)].active.vm.stack,self.at[0].active.vm.stack));
    }

    proof fn adjust(self, fs:Seq<Function>, id:usize, end:RowPoint)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), self.balanced(19,id),
            self.taken(18), self.at[19].active.slots[1].value > 0,
        ensures self.balanced(37,id), ({
            let l = self.at[19].active.slots;
            let m = self.at[37].active.slots;
            let x = l[1].value;
            &&& m == l.update(10,m[10]).update(1,m[1]) && m[1].value == x-1
            &&& m[10].value == used_bits(guard_bits(l[10].value,x),x,1,(x-1) as u64,8)
        }),
    {
        let v = self.at;
        let s = v[19].active.vm.stack;
        self.one(fs,id,end,19);
        self.one(fs,id,end,20);
        self.one(fs,id,end,21);
        assert(ext_equal(v[21].active.vm.stack.take(s.len() as int),s));
        self.one(fs,id,end,22);
        self.one(fs,id,end,23);
        self.one(fs,id,end,24);
        self.one(fs,id,end,25);
        self.one(fs,id,end,26);
        self.one(fs,id,end,27);
        self.one(fs,id,end,28);
        self.one(fs,id,end,29);
        self.one(fs,id,end,30);
        assert(ext_equal(v[30].active.vm.stack.take(s.len() as int),s));
        self.one(fs,id,end,31);
        self.one(fs,id,end,32);
        self.one(fs,id,end,33);
        self.one(fs,id,end,34);
        self.one(fs,id,end,35);
        self.one(fs,id,end,36);
        assert(self.state(37,id));
        assert(self.at[37].active.slots.len() == 27);
        assert(ext_equal(self.at[37].active.vm.stack,self.at[0].active.vm.stack));
        let l = v[19].active.slots;
        let m = v[37].active.slots;
        assert(ext_equal(m,l.update(10,m[10]).update(1,m[1])));
    }

    proof fn route(self, fs:Seq<Function>, id:usize, end:RowPoint)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), self.balanced(37,id),
        ensures self.balanced(if self.taken(45) {46int} else {115int},id), ({
            let l = self.at[37].active.slots;
            let b = self.at[if self.taken(45) {46int} else {115int}].active.slots;
            &&& self.taken(45) == (l[9].value == 0)
            &&& b == l.update(25,b[25]) && b[25].value == (l[2].value >> 63u64) << 1u64
        }),
    {
        self.one(fs,id,end,37);
        self.one(fs,id,end,38);
        self.one(fs,id,end,39);
        self.one(fs,id,end,40);
        self.one(fs,id,end,41);
        self.one(fs,id,end,42);
        self.one(fs,id,end,43);
        self.one(fs,id,end,44);
        self.one(fs,id,end,45);
        assert(self.state(self.dest(45),id));
        assert(self.at[self.dest(45)].active.slots.len() == 27);
        assert(ext_equal(self.at[self.dest(45)].active.vm.stack,self.at[0].active.vm.stack));
    }

    proof fn restore(self, fs:Seq<Function>, id:usize, end:RowPoint)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), self.balanced(46,id),
            self.taken(45), self.at[46].active.slots[2].value > 0,
        ensures self.balanced(68,id), ({
            let l = self.at[46].active.slots;
            let m = self.at[68].active.slots;
            let n = dv::trial_word(l[1].value,l[2].value,0);
            &&& m == l.update(17,m[17]).update(18,m[18]) && m[17].value == n
            &&& m[18].value == if n < l[2].value {0u64} else {l[2].value}
        }),
    {
        let x = self.at[46].active.slots[1].value;
        assert(x >> 0u64 == x) by(bit_vector);
        self.one(fs,id,end,46);
        self.one(fs,id,end,47);
        self.one(fs,id,end,48);
        self.one(fs,id,end,49);
        self.one(fs,id,end,50);
        self.one(fs,id,end,51);
        self.one(fs,id,end,52);
        self.one(fs,id,end,53);
        self.one(fs,id,end,54);
        self.one(fs,id,end,55);
        self.one(fs,id,end,56);
        self.one(fs,id,end,57);
        self.one(fs,id,end,58);
        self.one(fs,id,end,59);
        self.one(fs,id,end,60);
        self.one(fs,id,end,61);
        if self.taken(61) {
            self.one(fs,id,end,62);
            self.one(fs,id,end,63);
            self.one(fs,id,end,64);
            assert(self.state(68,id));
            assert(self.at[68].active.slots.len() == 27);
            assert(ext_equal(self.at[68].active.vm.stack,self.at[0].active.vm.stack));
        } else {
            self.one(fs,id,end,65);
            self.one(fs,id,end,66);
            self.one(fs,id,end,67);
            assert(self.state(68,id));
            assert(self.at[68].active.slots.len() == 27);
            assert(ext_equal(self.at[68].active.vm.stack,self.at[0].active.vm.stack));
        }
    }

    proof fn remainder(self, fs:Seq<Function>, id:usize, end:RowPoint)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), self.balanced(68,id), self.taken(45),
        ensures self.balanced(100,id), ({
            let l = self.at[68].active.slots;
            let m = self.at[100].active.slots;
            let r = l[17].value.wrapping_sub(l[18].value);
            let p = l[8].value != 0;
            &&& m == l.update(13,m[13]).update(17,m[17]).update(18,m[18])
                .update(20,m[20]).update(10,m[10])
            &&& m[13].value == r
            &&& m[17].value == if p {r} else {l[17].value}
            &&& m[18].value == if p {1u64} else {l[18].value}
            &&& m[20].value == if p {r.wrapping_add(1)} else {r}
            &&& m[10].value == used_bits(l[10].value,m[17].value,m[18].value,m[20].value,
                if p {0u64} else {8u64})
        }),
    {
        let v = self.at;
        let l = v[68].active.slots;
        let s = v[68].active.vm.stack;
        let m = v[100].active.slots;
        self.one(fs,id,end,68);
        self.one(fs,id,end,69);
        self.one(fs,id,end,70);
        self.one(fs,id,end,71);
        self.one(fs,id,end,72);
        self.one(fs,id,end,73);
        if self.taken(73) {
            self.one(fs,id,end,74);
            self.one(fs,id,end,75);
            self.one(fs,id,end,76);
            self.one(fs,id,end,77);
            self.one(fs,id,end,78);
            self.one(fs,id,end,79);
            self.one(fs,id,end,80);
            self.one(fs,id,end,81);
            self.one(fs,id,end,82);
            self.one(fs,id,end,83);
            self.one(fs,id,end,84);
            self.one(fs,id,end,85);
            self.one(fs,id,end,86);
            self.one(fs,id,end,87);
            assert(ext_equal(v[87].active.vm.stack.take(s.len() as int),s));
            self.one(fs,id,end,88);
            self.one(fs,id,end,89);
            assert(self.state(100,id));
            assert(self.at[100].active.slots.len() == 27);
            assert(ext_equal(self.at[100].active.vm.stack,self.at[0].active.vm.stack));
        } else {
            self.one(fs,id,end,90);
            self.one(fs,id,end,91);
            self.one(fs,id,end,92);
            self.one(fs,id,end,93);
            self.one(fs,id,end,94);
            self.one(fs,id,end,95);
            self.one(fs,id,end,96);
            self.one(fs,id,end,97);
            assert(ext_equal(v[97].active.vm.stack.take(s.len() as int),s));
            self.one(fs,id,end,98);
            self.one(fs,id,end,99);
            assert(self.state(100,id));
            assert(self.at[100].active.slots.len() == 27);
            assert(ext_equal(self.at[100].active.vm.stack,self.at[0].active.vm.stack));
            assert(ext_equal(m,l.update(13,m[13]).update(17,m[17]).update(18,m[18])
                .update(20,m[20]).update(10,m[10])));
        }
    }

    proof fn check(self, fs:Seq<Function>, id:usize, end:RowPoint)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), self.balanced(100,id), self.taken(45),
        ensures self.balanced(end.active.vm.frame.pc as int,id), ({
            let l = self.at[100].active.slots;
            let m = end.active.slots;
            &&& end.active.vm.frame.pc == if l[20].value == l[7].value {115int} else {105int}
            &&& end == self.at[end.active.vm.frame.pc as int]
            &&& if l[20].value == l[7].value {
                m == l.update(26,m[26]) && m[26].value == l[17].value ^ l[18].value ^ l[20].value
            } else { m == l }
        }),
    {
        self.one(fs,id,end,100);
        self.one(fs,id,end,101);
        self.one(fs,id,end,102);
        self.one(fs,id,end,103);
        self.one(fs,id,end,104);
        assert(self.state(self.dest(104),id));
        assert(self.at[self.dest(104)].active.slots.len() == 27);
        assert(ext_equal(self.at[self.dest(104)].active.vm.stack,self.at[0].active.vm.stack));
        if !self.taken(104) {
            self.one(fs,id,end,108);
            self.one(fs,id,end,109);
            self.one(fs,id,end,110);
            self.one(fs,id,end,111);
            self.one(fs,id,end,112);
            self.one(fs,id,end,113);
            self.one(fs,id,end,114);
            assert(self.state(115,id));
            assert(self.at[115].active.slots.len() == 27);
            assert(ext_equal(self.at[115].active.vm.stack,self.at[0].active.vm.stack));
        }
    }

    /// The eight arguments, from the caller's stack before entering long_div.
    pub open spec fn args(self, op:u64, x:u64, y:u64, out:u64) -> bool {
        let s = self.caller.active.vm.stack;
        let n = s.len() as int;
        &&& n >= 8 && s[n-8].value == op && s[n-7].value == x && s[n-6].value == y
        &&& s[n-1].value == out
    }

    pub proof fn prepare(self, fs:Seq<Function>, id:usize, end:RowPoint, op:u64,x:u64,y:u64,out:u64)
        requires div_prefix_code(fs,id), self.steps(fs,id,end), self.args(op,x,y,out),
            dv::division_domain(op,x,y,0),
        ensures ({
            let b = end.active;
            let l = b.slots;
            let q = op == 11 || op == 30;
            &&& b.id == id && b.vm.stack.len() == b.vm.frame.base && l.len() == 27
            &&& l[0].value == op && l[1].value == x as int - dv::division_offset(op)
            &&& l[2].value == y && l[7].value == out && l[8].value == dv::division_offset(op)
            &&& ({
                let args = self.caller.active.vm.stack;
                let n = args.len() as int;
                &&& l[3] == args[n-5] && l[4] == args[n-4]
                &&& l[5] == args[n-3] && l[6] == args[n-2]
            })
            &&& l[9].value == q as u64 && l[10].value == div_seed(op,x,y)
            &&& l[11].value == 0 && l[15].value == 0 && l[21].value == 0 && l[22].value == 0
            &&& l[23].value == 0 && l[24].value == 0
            &&& l[25].value == (y >> 63u64) << 1u64
            &&& !q ==> l[20].value == dv::division_remainder(op,x,y)
            &&& !q && b.vm.frame.pc == 115 ==> {
                let w = dv::trial_word(l[1].value,y,0);
                let p = op == 12;
                &&& l[17].value == if p { l[20].value.wrapping_sub(1) } else { w }
                &&& l[18].value == if p { 1u64 } else if w < y { 0u64 } else { y }
                &&& l[26].value == l[17].value ^ l[18].value ^ l[20].value
            }
            &&& b.vm.frame.pc == if q || out == dv::division_remainder(op,x,y) {115int} else {105int}
        }),
    {
        let a = self.at[0].active;
        let l = a.slots;
        let s = self.caller.active.vm.stack;
        let n = s.len() as int;
        assert(l[0] == s[n-8] && l[1] == s[n-7] && l[2] == s[n-6] && l[7] == s[n-1]);
        assert(l[3] == s[n-5] && l[4] == s[n-4] && l[5] == s[n-3] && l[6] == s[n-2]);
        assert(l[11].value == 0 && l[15].value == 0 && l[21].value == 0 && l[22].value == 0
            && l[23].value == 0 && l[24].value == 0);
        self.modes(fs,id,end);
        if self.taken(18) { self.adjust(fs,id,end); }
        self.route(fs,id,end);
        if self.taken(45) {
            self.restore(fs,id,end);
            self.remainder(fs,id,end);
            let t = (x as int-dv::division_offset(op)) as u64;
            let w = dv::trial_word(t,y,0);
            dv::division_trial_slots(op,x,y,0,0,0);
            dv::canonical_division_pair(op,x,y,0);
            let r = if w < y {w} else {w.wrapping_sub(y)};
            assert(r as int + dv::division_offset(op) == dv::division_remainder(op,x,y));
            assert(self.at[100].active.slots[20].value == dv::division_remainder(op,x,y));
            self.check(fs,id,end);
        }
    }
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> neg_code(fs@,id),
))]
pub fn check_neg_call(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() { return false; }
    let f = &fs[id];
    let c = &f.code;
    f.args == 1 && f.slots == 1 && c.len() == 4
        && matches!(c[0].kind, Kind::Local(Local::Get(0)))
        && matches!(c[1].kind, Kind::Local(Local::Push(0)))
        && matches!(c[2].kind, Kind::Op(10)) && matches!(c[3].kind, Kind::Finish)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> between_code(fs@,id,neg),
))]
pub fn check_between_call(fs: &[Function], id: usize, neg: usize) -> bool {
    if id >= fs.len() || neg >= id || !check_neg_call(fs,neg) { return false; }
    let f = &fs[id];
    let c = &f.code;
    f.args == 3 && f.slots == 3 && c.len() == 10
        && matches!(c[0].kind, Kind::Local(Local::Get(0)))
        && matches!(c[1].kind, Kind::Local(Local::Get(1)))
        && matches!(c[2].kind, Kind::Op(11)) && matches!(c[3].kind, Kind::Call(i) if i == neg)
        && matches!(c[4].kind, Kind::Local(Local::Get(2)))
        && matches!(c[5].kind, Kind::Local(Local::Get(0)))
        && matches!(c[6].kind, Kind::Op(11)) && matches!(c[7].kind, Kind::Call(i) if i == neg)
        && matches!(c[8].kind, Kind::Op(7)) && matches!(c[9].kind, Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn neg_code(fs: Seq<Function>, id: usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& id < fs.len() && f.args == 1 && f.slots == 1 && c.len() == 4
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Push(0))
    &&& c[2].kind == Kind::Op(10) && c[3].kind == Kind::Finish
}

pub open spec fn between_code(fs: Seq<Function>, id: usize, neg: usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& neg < id < fs.len() && neg_code(fs,neg)
    &&& f.args == 3 && f.slots == 3 && c.len() == 10
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Get(1))
    &&& c[2].kind == Kind::Op(11) && c[3].kind == Kind::Call(neg)
    &&& c[4].kind == Kind::Local(Local::Get(2)) && c[5].kind == Kind::Local(Local::Get(0))
    &&& c[6].kind == Kind::Op(11) && c[7].kind == Kind::Call(neg)
    &&& c[8].kind == Kind::Op(7) && c[9].kind == Kind::Finish
}

pub struct NegCall {
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub read: ReplayState,
    pub zero: ReplayState,
    pub exit: RowPoint,
    pub next: RowPoint,
}

impl NegCall {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.entered.active;
        let l = a.slots;
        &&& self.caller.call(fs,self.entered) && a.id == id
        &&& parse_local(fs,id,a.vm,self.read,l,l) && parse_local(fs,id,self.read,self.zero,l,l)
        &&& blank_op(fs,id,self.zero,self.exit.active.vm)
        &&& self.exit.active.id == id && self.exit.active.slots == l
        &&& self.exit.heaps == self.entered.heaps && self.exit.callers == self.entered.callers
        &&& self.exit.resume(fs,self.next)
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires neg_code(fs,id), self.steps(fs,id),
        ensures ({
            let a = self.caller.active;
            let b = self.next.active;
            let n = a.vm.stack.len()-1;
            &&& a.vm.frame.base <= n && b.vm.stack == a.vm.stack.take(n).push(b.vm.stack.last())
            &&& b.vm.stack.last().value == (a.vm.stack.last().value == 0) as u64
            &&& b.id == a.id && b.slots == a.slots && b.vm.frame.pc == a.vm.frame.pc+1
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.caller.heaps && self.next.callers == self.caller.callers
            &&& b.vm.fuel+7 == a.vm.fuel
        }),
    {
        reveal(NegCall::steps);
        let a = self.caller.active;
        let e = self.entered.active;
        let l = e.slots;
        let v = e.vm.stack;
        assert(l[0] == a.vm.stack[a.vm.stack.len()-1]);
        assert(self.read.frame.pc == 1 && self.read.stack == v.push(l[0]));
        assert(self.zero.frame.pc == 2 && self.zero.stack == self.read.stack.push(arg(0)));
        blank_binary(fs,id,self.zero,self.exit.active.vm,v,l[0],arg(0),10);
        assert(self.exit.callers.last() == a);
        assert(self.exit.callers.drop_last() == self.caller.callers);
        assert(self.next.active.vm.stack == self.exit.active.vm.stack);
    }
}

pub struct BetweenCall {
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub loads: Seq<ReplayState>,
    pub lower: NegCall,
    pub upper: NegCall,
    pub exit: RowPoint,
    pub next: RowPoint,
}

impl BetweenCall {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, neg: usize) -> bool {
        let a = self.entered.active;
        let l = a.slots;
        let v = self.loads;
        let b = self.lower.caller;
        let c = self.lower.next;
        let d = self.upper.caller;
        let e = self.upper.next;
        &&& self.caller.call(fs,self.entered) && a.id == id && v.len() == 4
        &&& parse_local(fs,id,a.vm,v[0],l,l) && parse_local(fs,id,v[0],v[1],l,l)
        &&& blank_op(fs,id,v[1],b.active.vm)
        &&& b.active.id == id && b.active.slots == l
        &&& b.heaps == self.entered.heaps && b.callers == self.entered.callers
        &&& self.lower.steps(fs,neg)
        &&& parse_local(fs,id,c.active.vm,v[2],c.active.slots,c.active.slots)
        &&& parse_local(fs,id,v[2],v[3],c.active.slots,c.active.slots)
        &&& blank_op(fs,id,v[3],d.active.vm)
        &&& d.active.id == id && d.active.slots == c.active.slots
        &&& d.heaps == c.heaps && d.callers == c.callers
        &&& self.upper.steps(fs,neg)
        &&& blank_op(fs,id,e.active.vm,self.exit.active.vm)
        &&& self.exit.active.id == id && self.exit.active.slots == e.active.slots
        &&& self.exit.heaps == e.heaps && self.exit.callers == e.callers
        &&& self.exit.resume(fs,self.next)
    }

    proof fn lt(fs: Seq<Function>, id: usize, a: ReplayState, b: ReplayState,
        base: Seq<ReplayWord>, x: ReplayWord, y: ReplayWord)
        requires id < fs.len(), a.frame.pc < fs[id as int].code@.len(),
            fs[id as int].code@[a.frame.pc as int].kind == Kind::Op(11),
            blank_op(fs,id,a,b), a.stack == base.push(x).push(y), a.frame.base <= base.len(),
        ensures b.frame.pc == a.frame.pc+1, b.frame.base == a.frame.base,
            b.frame.depth == a.frame.depth, b.fuel+4 == a.fuel,
            b.stack == base.push(b.stack.last()), b.stack.last().value == (x.value < y.value) as u64,
    {
        reveal(blank_op);
        crate::audit_rules::numeric_row(11);
        blank_prefix(11,a,b);
        assert(ext_equal(a.stack.take(base.len() as int),base));
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize, neg: usize)
        requires between_code(fs,id,neg), self.steps(fs,id,neg),
        ensures ({
            let a = self.caller.active;
            let b = self.next.active;
            let s = a.vm.stack;
            let n = s.len()-3;
            &&& a.vm.frame.base <= n && b.vm.stack == s.take(n).push(b.vm.stack.last())
            &&& b.vm.stack.last().value == (s[n+1].value <= s[n].value <= s[n+2].value) as u64
            &&& b.id == a.id && b.slots == a.slots && b.vm.frame.pc == a.vm.frame.pc+1
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.caller.heaps && self.next.callers == self.caller.callers
            &&& b.vm.fuel+33 == a.vm.fuel
        }),
    {
        reveal(BetweenCall::steps);
        let a = self.entered.active;
        let l = a.slots;
        let base = a.vm.stack;
        let v = self.loads;
        let b = self.lower.caller.active.vm;
        let c = self.lower.next.active.vm;
        let d = self.upper.caller.active.vm;
        let e = self.upper.next.active.vm;
        let s = self.caller.active.vm.stack;
        let n = s.len()-3;
        assert(l[0] == s[n] && l[1] == s[n+1] && l[2] == s[n+2]);
        assert(v[0].frame.pc == 1 && v[0].stack == base.push(l[0]));
        assert(v[1].frame.pc == 2 && v[1].stack == v[0].stack.push(l[1]));
        Self::lt(fs,id,v[1],b,base,l[0],l[1]);
        self.lower.advance(fs,neg);
        assert(ext_equal(b.stack.take(n),base));
        assert(c.frame.pc == 4 && c.stack == base.push(c.stack.last()));
        assert(v[2].frame.pc == 5 && v[2].stack == c.stack.push(l[2]));
        assert(v[3].frame.pc == 6 && v[3].stack == v[2].stack.push(l[0]));
        Self::lt(fs,id,v[3],d,c.stack,l[2],l[0]);
        self.upper.advance(fs,neg);
        assert(ext_equal(d.stack.take(n+1),c.stack));
        assert(e.frame.pc == 8 && e.stack == c.stack.push(e.stack.last()));
        blank_binary(fs,id,e,self.exit.active.vm,base,c.stack.last(),e.stack.last(),7);
        let x = l[0].value;
        let lo = l[1].value;
        let hi = l[2].value;
        let left = c.stack.last().value;
        let right = e.stack.last().value;
        assert(left == (lo <= x) as u64 && right == (x <= hi) as u64);
        assert((left & right) == (lo <= x <= hi) as u64) by {
            if lo <= x {
                if x <= hi { assert((1u64 & 1u64) == 1) by(bit_vector); }
                else { assert((1u64 & 0u64) == 0) by(bit_vector); }
            } else { assert((0u64 & right) == 0) by(bit_vector); }
        }
        assert(self.exit.callers.last() == self.caller.active);
        assert(self.exit.callers.drop_last() == self.caller.callers);
        assert(self.next.active.vm.stack == self.exit.active.vm.stack);
        assert(self.next.active.vm.fuel+33 == self.caller.active.vm.fuel);
        assert(self.next.active.vm.stack.last().value == (lo <= x <= hi) as u64);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

const USED: [Kind; 110] = {
    use Kind::{End, Finish, If, Local as L, Op};
    use Local::{Get, Push, Set};
    [
        L(Get(1)), L(Get(2)), Op(9), L(Set(7)),
        L(Get(7)), L(Get(3)), Op(9), L(Set(8)),
        L(Get(1)), L(Get(2)), Op(7), L(Set(5)),
        L(Get(1)), L(Get(2)), Op(8), L(Push(u64::MAX)), Op(9), L(Set(6)),
        L(Get(6)), L(Get(8)), Op(7), If(25), L(Push(2)), L(Set(9)), End(None),
        L(Get(6)), L(Get(8)), Op(8), L(Get(8)), Op(9), If(36),
        L(Get(9)), L(Push(1)), Op(8), L(Set(9)), End(None),
        L(Get(5)), L(Get(8)), Op(7), If(45), L(Get(9)), L(Push(128)), Op(8), L(Set(9)), End(None),
        L(Get(5)), L(Get(8)), Op(8), L(Get(8)), Op(9), If(56),
        L(Get(9)), L(Push(64)), Op(8), L(Set(9)), End(None),
        L(Get(7)), L(Get(1)), Op(7), L(Set(5)),
        L(Get(5)), L(Get(8)), Op(7), If(69), L(Get(9)), L(Push(32)), Op(8), L(Set(9)), End(None),
        L(Get(5)), L(Get(8)), Op(8), L(Get(8)), Op(9), If(80),
        L(Get(9)), L(Push(16)), Op(8), L(Set(9)), End(None),
        L(Get(7)), L(Get(2)), Op(7), L(Set(5)),
        L(Get(5)), L(Get(8)), Op(7), If(93), L(Get(9)), L(Push(8)), Op(8), L(Set(9)), End(None),
        L(Get(5)), L(Get(8)), Op(8), L(Get(8)), Op(9), If(104),
        L(Get(9)), L(Push(4)), Op(8), L(Set(9)), End(None),
        L(Get(0)), L(Get(9)), L(Get(4)), Op(5), Op(8), Finish,
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> used_code(fs@,id)))]
pub fn check_div_used(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() || fs[id].args != 5 || fs[id].slots != 10 { return false; }
    let c = &fs[id].code;
    if c.len() != 110 { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 110, c.len() == 110, c@ == fs@[id as int].code@,
            forall |j:int| 0 <= j < i ==> #[trigger] c@[j].kind == USED@[j],
        decreases 110-i,
    ))]
    while i < 110 {
        let same = match (c[i].kind, USED[i]) {
            (Kind::Op(a), Kind::Op(b)) | (Kind::If(a), Kind::If(b)) => a == b,
            (Kind::Local(Local::Get(a)), Kind::Local(Local::Get(b))) => a == b,
            (Kind::Local(Local::Set(a)), Kind::Local(Local::Set(b))) => a == b,
            (Kind::Local(Local::Push(a)), Kind::Local(Local::Push(b))) => a == b,
            (Kind::End(None), Kind::End(None)) | (Kind::Finish, Kind::Finish) => true,
            _ => false,
        };
        if !same { return false; }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn used_code(fs: Seq<Function>, id: usize) -> bool {
    &&& id < fs.len() && fs[id as int].args == 5 && fs[id as int].slots == 10
    &&& fs[id as int].code@.len() == 110
    &&& forall |j:int| 0 <= j < 110 ==> #[trigger] fs[id as int].code@[j].kind == USED@[j]
}

pub open spec fn used_bits(sel: u64, a: u64, b: u64, result: u64, offset: u64) -> u64 {
    let one = a ^ b;
    let c = one ^ result;
    let neither = (a | b) ^ u64::MAX;
    let both = a & b;
    let mask = (if neither & c != 0 { 2u64 } else { 0u64 })
        | (if (neither | c) ^ c != 0 { 1u64 } else { 0u64 })
        | (if both & c != 0 { 128u64 } else { 0u64 })
        | (if (both | c) ^ c != 0 { 64u64 } else { 0u64 })
        | (if (one & a) & c != 0 { 32u64 } else { 0u64 })
        | (if ((one & a) | c) ^ c != 0 { 16u64 } else { 0u64 })
        | (if (one & b) & c != 0 { 8u64 } else { 0u64 })
        | (if ((one & b) | c) ^ c != 0 { 4u64 } else { 0u64 });
    sel | (if offset < 64 { mask << offset } else { 0u64 })
}

/// The last subtraction records every column for short chains. Longer
/// chains use this step only for slots 100, 101 and 111.
pub open spec fn clock_final_bits(sel:u64,a:u64,b:u64,short:bool)->u64 {
    let n=crate::division_proof::trial_word(a,b,0);
    let d=n.wrapping_sub(b);
    if short {
        used_bits(sel,n,b,d,8)
    } else {
        let common=n&b;
        let only=n^common;
        let kept=only&d;
        let r=if kept!=0 {sel|4096u64} else {sel};
        let r=if only^kept!=0 {r|8192u64} else {r};
        if common&d!=0 {r|32768u64} else {r}
    }
}

pub proof fn clock_final_exact(sel:u64,a:u64,b:u64,short:bool,slot:u64)
    requires b>0,slot<64,
    ensures ({
        let n=crate::division_proof::trial_word(a,b,0);
        &&& n==((((a>>1u64)%b)<<1u64)|(a&1u64))
        &&& (if n<b {n} else {n.wrapping_sub(b)})==a%b
        &&& (clock_final_bits(sel,a,b,short)&(1u64<<slot)!=0)==
            (sel&(1u64<<slot)!=0 || ((if short {8<=slot<16}
                else {slot==12 || slot==13 || slot==15})
                && exists |j:u64| j<64 && #[trigger] crate::division_proof::trial_column(n,b,j)==slot))
    }),
{
    use crate::division_proof::{trial_word,division_trial_slots,trial_hit_exact,trial_hits,trial_mask,trial_group,trial_column};
    let n=trial_word(a,b,0);
    assert(a>>0u64==a) by(bit_vector);
    division_trial_slots(30,a,b,0,sel,slot);
    if n>=b {assert(n.wrapping_sub(b)==n-b) by(bit_vector) requires n>=b;}
    let g=if slot==8 || slot==10 {8u64} else if slot==9 || slot==11 {9u64}
        else if slot==12 || slot==14 {12u64} else {13u64};
    let mask=trial_group(n,b,g);
    if 8<=slot<16 {
        trial_hit_exact(a,b,1,g,slot);
        reveal_with_fuel(trial_mask,2);
        assert(0u64|mask==mask) by(bit_vector);
        assert(trial_mask(a,b,g,1)==mask);
        assert(trial_hits(mask,b,g,slot)==(exists |j:u64| j<64 && #[trigger] trial_column(n,b,j)==slot)) by {
            if trial_hits(mask,b,g,slot) {
                let (k,j)=choose |k:u64,j:u64| k<1 && j<64 && #[trigger] trial_column(trial_word(a,b,k),b,j)==slot;
                assert(k==0);
            } else if exists |j:u64| j<64 && #[trigger] trial_column(n,b,j)==slot {
                let j=choose |j:u64| j<64 && #[trigger] trial_column(n,b,j)==slot;
                assert(trial_column(trial_word(a,b,0),b,j)==slot);
            }
        }
    }
    clock_final_partition(sel,a,b,short,slot,g);
}

proof fn clock_final_partition(sel:u64,a:u64,b:u64,short:bool,slot:u64,g:u64)
    requires b>0,slot<64,
        g==if slot==8 || slot==10 {8u64} else if slot==9 || slot==11 {9u64}
            else if slot==12 || slot==14 {12u64} else {13u64},
    ensures ({
        let n=crate::division_proof::trial_word(a,b,0);
        let mask=crate::division_proof::trial_group(n,b,g);
        &&& (clock_final_bits(sel,a,b,short)&(1u64<<slot)!=0)==
            (sel&(1u64<<slot)!=0 || ((if short {8<=slot<16}
                else {slot==12 || slot==13 || slot==15})
                && crate::division_proof::trial_hits(mask,b,g,slot)))
    }),
{
    let n=crate::division_proof::trial_word(a,b,0);
    let d=n.wrapping_sub(b);
    let c=n^b^d;
    let mask=crate::division_proof::trial_group(n,b,g);
    let out=clock_final_bits(sel,a,b,short);
    let w=(n|b)^u64::MAX;
    let u=(n^b)&n;
    let v=(n^b)&b;
    let t=n&b;
    let only=n^t;
    let kept=only&d;
    let r=if kept!=0 {sel|4096u64} else {sel};
    let r=if only^kept!=0 {r|8192u64} else {r};
    assert forall |x:u64| #[trigger] (x|0u64)==x by {assert(x|0u64==x) by(bit_vector);}
    assert((out&(1u64<<slot)!=0)==(sel&(1u64<<slot)!=0 ||
        ((if short {8<=slot && slot<16} else {slot==12 || slot==13 || slot==15})
        && ((slot==g && (mask|b)^b!=0) || (slot==g.wrapping_add(2) && mask&b!=0)))))
        by(bit_vector)
        requires slot<64, g==if slot==8 || slot==10 {8u64} else if slot==9 || slot==11 {9u64}
                else if slot==12 || slot==14 {12u64} else {13u64},
            mask==if g==8 {(n|c)^u64::MAX} else if g==9 {(n|c)^n}
                else if g==12 {(n|c)^c} else {n&c},
            c==n^b^d,w==(n|b)^u64::MAX,u==(n^b)&n,v==(n^b)&b,t==n&b,
            only==n^t,kept==only&d,
            r==sel|(if kept!=0 {4096u64}else{0u64})|(if only^kept!=0 {8192u64}else{0u64}),
            out==if short {sel|(((if w&c!=0 {2u64} else {0u64})
                |(if (w|c)^c!=0 {1u64} else {0u64})
                |(if t&c!=0 {128u64} else {0u64})
                |(if (t|c)^c!=0 {64u64} else {0u64})
                |(if u&c!=0 {32u64} else {0u64})
                |(if (u|c)^c!=0 {16u64} else {0u64})
                |(if v&c!=0 {8u64} else {0u64})
                |(if (v|c)^c!=0 {4u64} else {0u64}))<<8u64)}
                else if t&d!=0 {r|32768u64} else {r};
}

/// Five arguments, 33 setup ticks, four pairs of 7 and 12, two
/// 7-tick group changes, and 11 for the return expression, plus hits.
pub open spec fn used_ticks(a: u64, b: u64, result: u64) -> int {
    let one = a ^ b;
    let c = one ^ result;
    let neither = (a | b) ^ u64::MAX;
    let both = a & b;
    139 + (if neither & c != 0 { 2int } else { 0int })
        + (if (neither | c) ^ c != 0 { 7int } else { 0int })
        + (if both & c != 0 { 7int } else { 0int })
        + (if (both | c) ^ c != 0 { 7int } else { 0int })
        + (if (one & a) & c != 0 { 7int } else { 0int })
        + (if ((one & a) | c) ^ c != 0 { 7int } else { 0int })
        + (if (one & b) & c != 0 { 7int } else { 0int })
        + (if ((one & b) | c) ^ c != 0 { 7int } else { 0int })
}

/// Only visited instruction indices carry snapshots. A false If targets
/// the instruction after End, leaving its skipped slots unconstrained.
pub struct UsedCall {
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub at: Seq<ReplayState>,
    pub locals: Seq<Seq<ReplayWord>>,
    pub exit: RowPoint,
    pub next: RowPoint,
}

impl UsedCall {
    #[verifier::opaque]
    spec fn edge(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        let v = self.at;
        let l = self.locals;
        match fs[id as int].code@[v[i].frame.pc as int].kind {
            Kind::Local(_) => parse_local(fs,id,v[i],v[i+1],l[i],l[i+1]),
            Kind::Op(_) => l[i+1] == l[i] && blank_op(fs,id,v[i],v[i+1]),
            Kind::If(dst) => {
                let j = if v[i].stack.last().value != 0 { i+1 } else { dst as int };
                l[j] == l[i] && step_result::<()>(fs,id as int,v[i],v[j],Ok(ReplayProgress::Moved))
            },
            Kind::End(None) => l[i+1] == l[i]
                && step_result::<()>(fs,id as int,v[i],v[i+1],Ok(ReplayProgress::Moved)),
            _ => false,
        }
    }

    spec fn line(self, fs: Seq<Function>, id: usize, p: int, q: int) -> bool {
        forall |i:int| p <= i < q ==> #[trigger] self.edge(fs,id,i)
    }

    spec fn block(self, fs: Seq<Function>, id: usize, p: int, cond: int, q: int) -> bool {
        &&& self.line(fs,id,p,cond+1)
        &&& self.at[cond].stack.last().value != 0 ==> self.line(fs,id,cond+1,q)
    }

    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.entered.active;
        let b = self.exit.active;
        &&& self.caller.active.id < fs.len()
        &&& self.caller.active.vm.frame.pc < fs[self.caller.active.id as int].code@.len()
        &&& self.caller.call(fs,self.entered) && a.id == id
        &&& self.at.len() == 110 && self.locals.len() == 110
        &&& self.at[0] == a.vm && self.locals[0] == a.slots
        &&& self.line(fs,id,0,18)
        &&& self.block(fs,id,18,21,25) && self.block(fs,id,25,30,36)
        &&& self.block(fs,id,36,39,45) && self.block(fs,id,45,50,56)
        &&& self.line(fs,id,56,60)
        &&& self.block(fs,id,60,63,69) && self.block(fs,id,69,74,80)
        &&& self.line(fs,id,80,84)
        &&& self.block(fs,id,84,87,93) && self.block(fs,id,93,98,104)
        &&& self.line(fs,id,104,109)
        &&& b.id == id && self.at[109] == b.vm && self.locals[109] == b.slots
        &&& self.exit.heaps == self.entered.heaps && self.exit.callers == self.entered.callers
        &&& self.exit.resume(fs,self.next)
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires used_code(fs,id), self.steps(fs,id),
        ensures ({
            let a = self.caller.active;
            let b = self.next.active;
            let s = a.vm.stack;
            let i = s.len()-5;
            let t = b.vm.stack;
            let w = t.last();
            &&& s.len() >= 5 && t == s.take(i).push(w) && w.origin.is_some()
            &&& w.value == used_bits(s[i].value,s[i+1].value,s[i+2].value,s[i+3].value,s[i+4].value)
            &&& b.id == a.id && b.slots == a.slots && b.vm.frame.pc == a.vm.frame.pc+1
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.caller.heaps && self.next.callers == self.caller.callers
            &&& b.vm.fuel + used_ticks(s[i+1].value,s[i+2].value,s[i+3].value) == a.vm.fuel
        }),
    {
        reveal(UsedCall::steps);
        self.prepare(fs,id);
        let l = self.locals[0];
        let v = self.at;
        self.select(fs,id,18,21,25,6,true,2,true);
        let first = if self.locals[18][6].value & self.locals[18][8].value != 0 {2u64} else {0u64};
        assert(0u64 | first == first) by(bit_vector);
        assert(self.locals[25][9].value == first);
        self.select(fs,id,25,30,36,6,false,1,false);
        self.select(fs,id,36,39,45,5,true,128,false);
        self.select(fs,id,45,50,56,5,false,64,false);
        self.run(fs,id,56);
        self.run(fs,id,57);
        self.run(fs,id,58);
        self.run(fs,id,59);
        let one = l[1].value ^ l[2].value;
        assert(self.locals[60][5].value == one & l[1].value);
        self.select(fs,id,60,63,69,5,true,32,false);
        self.select(fs,id,69,74,80,5,false,16,false);
        self.run(fs,id,80);
        self.run(fs,id,81);
        self.run(fs,id,82);
        self.run(fs,id,83);
        assert(self.locals[84][5].value == one & l[2].value);
        self.select(fs,id,84,87,93,5,true,8,false);
        self.select(fs,id,93,98,104,5,false,4,false);
        assert(v[104].stack == v[0].stack);
        self.run(fs,id,104);
        self.run(fs,id,105);
        self.run(fs,id,106);
        self.run(fs,id,107);
        self.run(fs,id,108);
        let mask = self.locals[104][9].value;
        assert(v[108].stack.last().value == if l[4].value < 64 {mask << l[4].value} else {0u64});
        assert(v[109].stack.last().value == l[0].value | v[108].stack.last().value);
        assert(v[109].stack == v[0].stack.push(v[109].stack.last()));
        assert(v[109].stack.last().value == used_bits(l[0].value,l[1].value,l[2].value,
            l[3].value,l[4].value));
        let a = self.caller.active;
        assert(self.exit.callers.last() == a);
        assert(self.exit.callers.drop_last() == self.caller.callers);
    }

    proof fn prepare(self, fs: Seq<Function>, id: usize)
        requires used_code(fs,id), self.steps(fs,id),
        ensures self.span(0,18,33), ({
            let l = self.locals[0];
            let m = self.locals[18];
            &&& l.len() == 10 && m.len() == 10
            &&& m[0] == l[0] && m[1] == l[1] && m[2] == l[2] && m[4] == l[4]
            &&& m[5].value == l[1].value & l[2].value
            &&& m[6].value == (l[1].value | l[2].value) ^ u64::MAX
            &&& m[7].value == l[1].value ^ l[2].value
            &&& m[8].value == m[7].value ^ l[3].value
            &&& m[9].value == 0
        }),
    {
        reveal(UsedCall::steps);
        self.run(fs,id,0);
        self.run(fs,id,1);
        self.run(fs,id,2);
        self.run(fs,id,3);
        self.run(fs,id,4);
        self.run(fs,id,5);
        self.run(fs,id,6);
        self.run(fs,id,7);
        assert(self.at[8].stack == self.at[0].stack);
        self.run(fs,id,8);
        self.run(fs,id,9);
        self.run(fs,id,10);
        self.run(fs,id,11);
        self.run(fs,id,12);
        self.run(fs,id,13);
        self.run(fs,id,14);
        self.run(fs,id,15);
        self.run(fs,id,16);
        self.run(fs,id,17);
        let v = self.at;
        assert(v[18].frame.pc == 18 && v[18].frame.base == v[0].frame.base);
        assert(v[18].frame.depth == v[0].frame.depth);
        assert(v[18].stack == v[0].stack);
        assert(v[18].fuel + 33 == v[0].fuel);
        assert(self.span(0,18,33));
    }

    proof fn run(self, fs: Seq<Function>, id: usize, i: int)
        requires used_code(fs,id), self.edge(fs,id,i), 0 <= i < 109,
            self.at.len() == 110, self.locals.len() == 110, self.at[i].frame.pc == i,
            match USED@[i] { Kind::If(_) => false, _ => true },
        ensures ({
            let a = self.at[i];
            let b = self.at[i+1];
            let l = self.locals[i];
            let m = self.locals[i+1];
            &&& b.frame.pc == i+1 && b.frame.base == a.frame.base && b.frame.depth == a.frame.depth
            &&& match USED@[i] {
                Kind::Local(op) => b.fuel + 1 == a.fuel
                    && b.stack == crate::control::local_stack(op,a.stack,l)
                    && m == crate::control::local_slots(op,a.stack,l),
                Kind::Op(n) => {
                    let z = b.stack.last();
                    &&& b.fuel + 4 == a.fuel && m == l && z.origin.is_some()
                    &&& b.stack == a.stack.drop_last().drop_last().push(z)
                    &&& crate::audit_rules::word_result(n,a.stack[a.stack.len()-2].value,
                        a.stack.last().value,z.value)
                },
                Kind::End(None) => b.fuel == a.fuel && m == l && b.stack == a.stack,
                _ => false,
            }
        }),
    {
        reveal(UsedCall::edge);
        let a = self.at[i];
        let b = self.at[i+1];
        assert(fs[id as int].code@[i].kind == USED@[i]);
        if let Kind::Op(n) = USED@[i] {
            reveal(blank_op);
            crate::audit_rules::numeric_row(n);
            blank_prefix(n,a,b);
            assert(ext_equal(a.stack.drop_last().drop_last(),a.stack.take(a.stack.len()-2)));
        }
    }

    spec fn span(self, p: int, q: int, cost: int) -> bool {
        let a = self.at[p];
        let b = self.at[q];
        &&& b.frame.pc == q && b.frame.base == a.frame.base && b.frame.depth == a.frame.depth
        &&& b.stack == a.stack && b.fuel + cost == a.fuel
    }

    #[verifier::spinoff_prover]
    proof fn select(self, fs: Seq<Function>, id: usize, p: int, cond: int, q: int,
        g: usize, odd: bool, bit: u64, first: bool)
        requires used_code(fs,id), self.block(fs,id,p,cond,q),
            self.at.len() == 110, self.locals.len() == 110, 0 <= p < q <= 109,
            self.at[p].frame.pc == p, self.locals[p].len() == 10, g < 10,
            cond == p + if odd { 3int } else { 5int },
            q == cond + if first { 4int } else { 6int },
            USED@[p] == Kind::Local(Local::Get(g)), USED@[p+1] == Kind::Local(Local::Get(8)),
            USED@[p+2] == Kind::Op(if odd { 7 } else { 8 }),
            !odd ==> USED@[p+3] == Kind::Local(Local::Get(8)) && USED@[p+4] == Kind::Op(9),
            USED@[cond] == Kind::If(q as usize), USED@[q-1] == Kind::End(None),
            USED@[q-2] == Kind::Local(Local::Set(9)),
            first ==> USED@[cond+1] == Kind::Local(Local::Push(bit)) && self.locals[p][9].value == 0,
            !first ==> USED@[cond+1] == Kind::Local(Local::Get(9))
                && USED@[cond+2] == Kind::Local(Local::Push(bit)) && USED@[cond+3] == Kind::Op(8),
        ensures ({
            let l = self.locals[p];
            let m = self.locals[q];
            let x = l[g as int].value;
            let c = l[8].value;
            let hit = if odd { x & c != 0 } else { (x | c) ^ c != 0 };
            &&& self.span(p,q,(if odd {7int} else {12int}) +
                (if !hit {0int} else if first {2int} else {7int}))
            &&& m == l.update(9,m[9])
            &&& m[9].value == l[9].value | (if hit {bit} else {0u64})
        }),
    {
        self.run(fs,id,p);
        self.run(fs,id,p+1);
        self.run(fs,id,p+2);
        if !odd {
            self.run(fs,id,p+3);
            self.run(fs,id,p+4);
        }
        let v = self.at;
        let l = self.locals[p];
        let x = l[g as int].value;
        let c = l[8].value;
        assert(v[cond].stack.last().value == if odd {x & c} else {(x | c) ^ c});
        assert(v[cond].stack.drop_last() == v[p].stack);
        assert(v[cond].frame.pc == cond);
        assert(self.edge(fs,id,cond));
        assert(fs[id as int].code@[cond].kind == Kind::If(q as usize));
        reveal(UsedCall::edge);
        if v[cond].stack.last().value != 0 {
            assert(v[cond+1].stack == v[p].stack && v[cond+1].frame.pc == cond+1);
            self.run(fs,id,cond+1);
            if !first {
                self.run(fs,id,cond+2);
                self.run(fs,id,cond+3);
            }
            self.run(fs,id,q-2);
            self.run(fs,id,q-1);
            assert(self.locals[q] == l.update(9,v[q-2].stack.last()));
            if first { assert(0u64 | bit == bit) by(bit_vector); }
            assert(self.locals[q][9].value == l[9].value | bit);
            assert(ext_equal(self.locals[q],l.update(9,self.locals[q][9])));
        } else {
            assert(self.locals[q] == l);
            assert(ext_equal(l,l.update(9,l[9])));
            let prior = l[9].value;
            assert(prior | 0u64 == prior) by(bit_vector);
        }
        let hit = if odd { x & c != 0 } else { (x | c) ^ c != 0 };
        assert(self.locals[q] == l.update(9,self.locals[q][9]));
        assert(self.locals[q][9].value == l[9].value | (if hit {bit} else {0u64}));
        assert(v[q].frame.pc == q && v[q].frame.base == v[p].frame.base);
        assert(v[q].frame.depth == v[p].frame.depth);
        assert(v[q].stack == v[p].stack);
        assert(v[q].fuel + (if odd {7int} else {12int}) +
            (if !hit {0int} else if first {2int} else {7int}) == v[p].fuel);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

// The callee is resolved by id. The Text bytes are unreachable for a
// nonzero input. Both positions are checked separately from this layout.
const GUARD: [Kind;55] = {
    use Kind::{Local as L,Op,If,Call,End};
    use Local::{Get,Push,Set};
    [
        L(Get(1)),Call(0),If(6),Kind::Text {start:0,end:0},Op(23),End(None),
        L(Get(1)),L(Push(0)),L(Get(1)),Op(1),Op(7),L(Set(2)),
        L(Get(1)),L(Get(2)),Op(9),L(Set(3)),
        L(Push(0)),L(Get(2)),L(Push(1)),Op(5),Op(1),L(Set(4)),
        L(Get(0)),L(Push(131072)),Op(8),L(Set(0)),
        L(Get(2)),L(Push(1)),Op(10),Call(0),If(36),
        L(Get(0)),L(Push(65536)),Op(8),L(Set(0)),End(None),
        L(Get(3)),L(Get(4)),Op(10),Call(0),If(46),
        L(Get(0)),L(Push(262144)),Op(8),L(Set(0)),End(None),
        L(Get(3)),If(53),
        L(Get(0)),L(Push(524288)),Op(8),L(Set(0)),End(None),
        L(Get(0)),Kind::Finish,
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn guard_code(fs:Seq<Function>,id:usize,neg:usize)->bool {
    let c=fs[id as int].code@;
    &&& neg<id<fs.len() && fs[id as int].args==2 && fs[id as int].slots==5 && c.len()==55
    &&& neg_code(fs,neg)
    &&& forall |i:int| 0<=i<55 ==> match GUARD@[i] {
        Kind::Call(_) => #[trigger] c[i].kind==Kind::Call(neg),
        Kind::Text {..} => c[i].kind is Text,
        _ => c[i].kind==GUARD@[i],
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> guard_code(fs@,id,neg)))]
pub fn check_guard_set(fs:&[Function],id:usize,neg:usize)->bool {
    use Local::{Get,Push,Set};
    if neg>=id || id>=fs.len() || fs[id].args!=2 || fs[id].slots!=5
        || !check_neg_call(fs,neg) { return false; }
    let c=&fs[id].code;
    if c.len()!=55 { return false; }
    let mut i=0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=55,c.len()==55,c@==fs@[id as int].code@,
            forall |j:int| 0<=j<i ==> match GUARD@[j] {
                Kind::Call(_) => #[trigger] c@[j].kind==Kind::Call(neg),
                Kind::Text {..} => c@[j].kind is Text,
                _ => c@[j].kind==GUARD@[j],
            },
        decreases 55-i,
    ))]
    while i<55 {
        let same=match (c[i].kind,GUARD[i]) {
            (Kind::Op(a),Kind::Op(b)) => a==b,
            (Kind::If(a),Kind::If(b)) => a==b,
            (Kind::Call(a),Kind::Call(_)) => a==neg,
            (Kind::Text {..},Kind::Text {..}) | (Kind::End(None),Kind::End(None))
                | (Kind::Finish,Kind::Finish) => true,
            (Kind::Local(Get(a)),Kind::Local(Get(b))) => a==b,
            (Kind::Local(Set(a)),Kind::Local(Set(b))) => a==b,
            (Kind::Local(Push(a)),Kind::Local(Push(b))) => a==b,
            _ => false,
        };
        if !same { return false; }
        i+=1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn guard_bits(sel:u64,a:u64)->u64 {
    let first=a & 0u64.wrapping_sub(a);
    let rest=a ^ first;
    let upper=0u64.wrapping_sub(first << 1u64);
    let s=sel | 131072u64;
    let s=if first!=1 {s | 65536u64} else {s};
    let s=if rest!=upper {s | 262144u64} else {s};
    if rest!=0 {s | 524288u64} else {s}
}

pub open spec fn guard_ticks(a:u64)->int {
    let first=a & 0u64.wrapping_sub(a);
    let rest=a ^ first;
    let upper=0u64.wrapping_sub(first << 1u64);
    80+(if first!=1 {7int} else {0int})+(if rest!=upper {7int} else {0int})
        +(if rest!=0 {7int} else {0int})
}

/// PCs index the snapshots. Skipped instructions impose no trace obligations.
pub struct GuardCall {
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub at: Seq<ReplayState>,
    pub locals: Seq<Seq<ReplayWord>>,
    pub nots: Seq<NegCall>,
    pub exit: RowPoint,
    pub next: RowPoint,
}

impl GuardCall {
    pub open spec fn point(self,i:int)->RowPoint {
        RowPoint { active:RowFrame { id:self.entered.active.id,vm:self.at[i],slots:self.locals[i] },
            ..self.entered }
    }

    #[verifier::opaque]
    pub open spec fn edge(self,fs:Seq<Function>,id:usize,i:int)->bool {
        let v=self.at;
        let l=self.locals;
        match fs[id as int].code@[v[i].frame.pc as int].kind {
            Kind::Local(_) => parse_local(fs,id,v[i],v[i+1],l[i],l[i+1]),
            Kind::Op(_) => l[i+1]==l[i] && blank_op(fs,id,v[i],v[i+1]),
            Kind::End(None) => l[i+1]==l[i] &&
                step_result::<()>(fs,id as int,v[i],v[i+1],Ok(ReplayProgress::Moved)),
            _ => false,
        }
    }

    pub open spec fn via(self,fs:Seq<Function>,neg:usize,i:int,k:int)->bool {
        let n=self.nots[k];
        &&& n.caller==self.point(i) && n.next==self.point(i+1)
        &&& n.steps(fs,neg)
    }

    #[verifier::opaque]
    pub open spec fn branch(self,fs:Seq<Function>,id:usize,i:int)->bool {
        let v=self.at;
        let j=if v[i].stack.last().value!=0 {i+1} else {i+6};
        &&& step_result::<()>(fs,id as int,v[i],v[j],Ok(ReplayProgress::Moved))
        &&& self.locals[j]==self.locals[i]
        &&& v[i].stack.last().value!=0 ==> forall |k:int| i<k<i+6 ==> #[trigger] self.edge(fs,id,k)
    }

    #[verifier::opaque]
    pub open spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize)->bool {
        &&& self.at.len()==55 && self.locals.len()==55 && self.nots.len()==3
        &&& self.caller.call(fs,self.entered) && self.entered.active.id==id
        &&& self.entered==self.point(0)
        &&& self.edge(fs,id,0) && self.via(fs,neg,1,0)
        &&& step_result::<()>(fs,id as int,self.at[2],self.at[6],Ok(ReplayProgress::Moved))
        &&& self.locals[2]==self.locals[6]
        &&& forall |i:int| 6<=i<=28 || 36<=i<=38 || i==46 || i==53 ==> #[trigger] self.edge(fs,id,i)
        &&& self.via(fs,neg,29,1) && self.via(fs,neg,39,2)
        &&& self.branch(fs,id,30) && self.branch(fs,id,40) && self.branch(fs,id,47)
        &&& self.exit==self.point(54) && self.exit.resume(fs,self.next)
    }

    proof fn run(self,fs:Seq<Function>,id:usize,neg:usize,i:int)
        requires guard_code(fs,id,neg), self.edge(fs,id,i), 0<=i<54,
            self.at[i].frame.pc==i,
            match GUARD@[i] { Kind::Local(_)|Kind::Op(_)|Kind::End(None)=>true,_=>false },
        ensures ({
            let a=self.at[i];
            let b=self.at[i+1];
            let l=self.locals[i];
            let m=self.locals[i+1];
            &&& b.frame.pc==i+1 && b.frame.base==a.frame.base && b.frame.depth==a.frame.depth
            &&& match GUARD@[i] {
                Kind::Local(op) => b.fuel+1==a.fuel && b.stack==crate::control::local_stack(op,a.stack,l)
                    && m==crate::control::local_slots(op,a.stack,l),
                Kind::Op(n) => {
                    let x=a.stack[a.stack.len()-2].value;
                    let y=a.stack.last().value;
                    let z=b.stack.last();
                    &&& b.fuel+4==a.fuel && m==l && z.origin.is_some()
                    &&& b.stack==a.stack.drop_last().drop_last().push(z)
                    &&& crate::audit_rules::word_result(n,x,y,z.value)
                },
                Kind::End(None) => m==l && b.stack==a.stack && b.fuel==a.fuel,
                _ => false,
            }
        }),
    {
        reveal(GuardCall::edge);
        let a=self.at[i];
        let b=self.at[i+1];
        assert(fs[id as int].code@[i].kind==GUARD@[i]);
        if let Kind::Op(n)=GUARD@[i] {
            reveal(blank_op);
            crate::audit_rules::numeric_row(n);
            blank_prefix(n,a,b);
            assert(ext_equal(a.stack.drop_last().drop_last(),a.stack.take(a.stack.len()-2)));
        }
    }

    proof fn write(self,fs:Seq<Function>,id:usize,neg:usize,i:int,mask:u64)
        requires guard_code(fs,id,neg), self.branch(fs,id,i),
            (i==30 && mask==65536) || (i==40 && mask==262144) || (i==47 && mask==524288),
            self.at.len()==55, self.locals.len()==55, self.at[i].frame.pc==i,
            self.at[i].stack.len()==self.at[i].frame.base+1, self.locals[i].len()==5,
        ensures ({
            let a=self.at[i];
            let b=self.at[i+6];
            let l=self.locals[i];
            let m=self.locals[i+6];
            let set=a.stack.last().value!=0;
            &&& b.frame.pc==i+6 && b.frame.base==a.frame.base && b.frame.depth==a.frame.depth
            &&& b.stack==a.stack.drop_last() && b.fuel+(if set {8int} else {1int})==a.fuel
            &&& m==if set {l.update(0,self.at[i+4].stack.last())} else {l}
            &&& m[0].value==if set {l[0].value | mask} else {l[0].value}
            &&& l[0].origin.is_some() ==> m[0].origin.is_some()
        }),
    {
        reveal(GuardCall::branch);
        let v=self.at;
        let l=self.locals[i];
        let pc=(i+6) as usize;
        assert(fs[id as int].code@[i].kind==Kind::If(pc));
        if v[i].stack.last().value!=0 {
            assert(GUARD@[i+1]==Kind::Local(Local::Get(0)));
            assert(GUARD@[i+2]==Kind::Local(Local::Push(mask)));
            assert(GUARD@[i+3]==Kind::Op(8));
            assert(GUARD@[i+4]==Kind::Local(Local::Set(0)));
            assert(GUARD@[i+5]==Kind::End(None));
            self.run(fs,id,neg,i+1);
            self.run(fs,id,neg,i+2);
            self.run(fs,id,neg,i+3);
            self.run(fs,id,neg,i+4);
            self.run(fs,id,neg,i+5);
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
impl GuardCall {
    proof fn start(self,fs:Seq<Function>,id:usize,neg:usize)
        requires guard_code(fs,id,neg), self.steps(fs,id,neg),
            self.caller.active.vm.stack.len()>=2, self.caller.active.vm.stack.last().value!=0,
        ensures ({
            let a=self.caller.active.vm;
            let b=self.at[26];
            let l=self.locals[26];
            let n=a.stack.len()-2;
            let x=a.stack.last().value;
            let first=x & 0u64.wrapping_sub(x);
            &&& b.frame.pc==26 && b.stack==a.stack.take(n) && b.frame.base==n
            &&& b.frame.depth==a.frame.depth+1 && b.fuel+49==a.fuel
            &&& l.len()==5 && l[0].value==a.stack[n].value | 131072u64
            &&& l[0].origin.is_some()
            &&& l[1]==a.stack.last() && l[2].value==first && l[3].value==x ^ first
            &&& l[4].value==0u64.wrapping_sub(first << 1u64)
        }),
    {
        reveal(GuardCall::steps);
        let a=self.caller.active.vm;
        let s=a.stack;
        let n=s.len()-2;
        let v=self.at;
        let l=self.locals;
        let x=s.last().value;
        let first=x & 0u64.wrapping_sub(x);
        assert(l[0][0]==s[n] && l[0][1]==s.last());
        self.run(fs,id,neg,0);
        self.nots[0].advance(fs,neg);
        assert(ext_equal(v[1].stack.take(n),v[0].stack));
        assert(v[2].stack.last().value==0);
        assert(fs[id as int].code@[2].kind==Kind::If(6));
        assert(v[6].frame.pc==6 && v[6].stack==v[0].stack);
        self.run(fs,id,neg,6);
        self.run(fs,id,neg,7);
        self.run(fs,id,neg,8);
        self.run(fs,id,neg,9);
        self.run(fs,id,neg,10);
        self.run(fs,id,neg,11);
        assert(l[12][2].value==first);
        self.run(fs,id,neg,12);
        self.run(fs,id,neg,13);
        self.run(fs,id,neg,14);
        self.run(fs,id,neg,15);
        assert(l[16][3].value==x ^ first);
        self.run(fs,id,neg,16);
        self.run(fs,id,neg,17);
        self.run(fs,id,neg,18);
        self.run(fs,id,neg,19);
        self.run(fs,id,neg,20);
        self.run(fs,id,neg,21);
        assert(l[22][4].value==0u64.wrapping_sub(first << 1u64));
        self.run(fs,id,neg,22);
        self.run(fs,id,neg,23);
        self.run(fs,id,neg,24);
        self.run(fs,id,neg,25);
    }

    pub proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize)
        requires guard_code(fs,id,neg), self.steps(fs,id,neg),
            self.caller.active.vm.stack.len()>=2, self.caller.active.vm.stack.last().value!=0,
        ensures ({
            let a=self.caller.active;
            let b=self.next.active;
            let s=a.vm.stack;
            let n=s.len()-2;
            let word=self.exit.active.slots[0];
            &&& a.vm.frame.base<=n && b.vm.stack==s.take(n).push(word)
            &&& b.vm.stack==s.take(n).push(b.vm.stack.last())
            &&& b.vm.stack.last().value==guard_bits(s[n].value,s.last().value)
            &&& word.value==guard_bits(s[n].value,s.last().value) && word.origin.is_some()
            &&& b.id==a.id && b.slots==a.slots && b.vm.frame.pc==a.vm.frame.pc+1
            &&& b.vm.frame.base==a.vm.frame.base && b.vm.frame.depth==a.vm.frame.depth
            &&& self.next.heaps==self.caller.heaps && self.next.callers==self.caller.callers
            &&& b.vm.fuel+guard_ticks(s.last().value)==a.vm.fuel
        }),
    {
        self.start(fs,id,neg);
        reveal(GuardCall::steps);
        let v=self.at;
        let l=self.locals;
        let a=self.caller.active;
        let s=a.vm.stack;
        let n=s.len()-2;
        let x=s.last().value;
        let first=x & 0u64.wrapping_sub(x);
        let rest=x ^ first;
        let upper=0u64.wrapping_sub(first << 1u64);
        let base=s.take(n);
        self.run(fs,id,neg,26);
        self.run(fs,id,neg,27);
        self.run(fs,id,neg,28);
        self.nots[1].advance(fs,neg);
        assert(ext_equal(v[29].stack.take(n),base));
        assert(v[30].stack.last().value!=0 <==> first!=1);
        self.write(fs,id,neg,30,65536);
        assert(v[36].stack==base);
        assert(l[36][3].value==rest && l[36][4].value==upper);
        self.run(fs,id,neg,36);
        self.run(fs,id,neg,37);
        self.run(fs,id,neg,38);
        self.nots[2].advance(fs,neg);
        assert(ext_equal(v[39].stack.take(n),base));
        assert(v[40].stack.last().value!=0 <==> rest!=upper);
        self.write(fs,id,neg,40,262144);
        assert(v[46].stack==base && l[46][3].value==rest);
        self.run(fs,id,neg,46);
        self.write(fs,id,neg,47,524288);
        assert(v[53].stack==base && l[53][0].value==guard_bits(s[n].value,x));
        self.run(fs,id,neg,53);
        assert(v[54].stack==base.push(self.exit.active.slots[0]));
        assert(self.exit.callers.last()==a);
        assert(self.exit.callers.drop_last()==self.caller.callers);
        assert(self.next.active.vm.stack==v[54].stack);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> flag_write_code(fs@,id),
))]
pub fn check_flag_write(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() { return false; }
    let c = &fs[id].code;
    c.len() > 229 && fs[id].slots == 27
        && matches!(c[224].kind, Kind::Local(Local::Get(3)))
        && matches!(c[225].kind, Kind::Local(Local::Get(5)))
        && matches!(c[226].kind, Kind::Local(Local::Get(19)))
        && matches!(c[227].kind, Kind::Op(14))
        && matches!(c[228].kind, Kind::Op(17))
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn flag_write_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len() && c.len() > 229 && fs[id as int].slots == 27
    &&& c[224].kind == Kind::Local(Local::Get(3))
    &&& c[225].kind == Kind::Local(Local::Get(5))
    &&& c[226].kind == Kind::Local(Local::Get(19))
    &&& c[227].kind == Kind::Op(14) && c[228].kind == Kind::Op(17)
}

/// The three loads have no heap event. Each successful buffer instruction
/// records a heap, including the unchanged one after get.
pub struct FlagWrite {
    pub start: RowPoint,
    pub goal: ReplayState,
    pub sums: ReplayState,
    pub get: RowPoint,
    pub read: ReplayState,
    pub cat: RowPoint,
    pub write: ReplayState,
    pub next: RowPoint,
}

impl FlagWrite {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.start.active;
        let l = a.slots;
        &&& a.id == id && a.vm.frame.pc == 224
        &&& self.start.heaps.len() > 0 && self.start.heaps.last().valid()
        &&& parse_local(fs,id,a.vm,self.goal,l,l)
        &&& parse_local(fs,id,self.goal,self.sums,l,l)
        &&& parse_local(fs,id,self.sums,self.get.active.vm,l,self.get.active.slots)
        &&& self.get.active.id == id && self.get.callers == self.start.callers
        &&& self.get.heaps == self.start.heaps
        &&& self.get.moved(fs,seq![],self.cat,self.read)
        &&& self.cat.moved(fs,seq![],self.next,self.write)
    }

    proof fn lookup(self, fs: Seq<Function>, id: usize)
        requires flag_write_code(fs,id), self.steps(fs,id),
            self.start.active.slots.len() == 27,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start.active;
            let b = self.cat.active;
            let h = self.start.heaps.last();
            let l = a.slots;
            let tab = l[5].value as int;
            let k = l[19].value as int;
            &&& 0 < tab < h.words().len() && k < h.words()[tab]@.len()
            &&& self.cat.heaps == self.start.heaps.push(h)
            &&& self.cat.callers == self.start.callers && b.id == id && b.slots == l
            &&& b.vm.frame.pc == 228 && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.fuel+7 == a.vm.fuel
            &&& b.vm.stack == a.vm.stack.push(l[3]).push(arg(h.words()[tab]@[k]))
        }),
    {
        reveal(FlagWrite::steps);
        let a = self.start.active;
        let l = a.slots;
        let stack = a.vm.stack.push(l[3]);
        let v = self.get.active.vm;
        let w = self.read;
        let h = &self.start.heaps.last();
        let u = &self.cat.heaps.last();
        let op = Kind::Op(14);
        assert(self.goal.frame.pc == 225 && self.goal.stack == stack);
        assert(self.sums.frame.pc == 226 && self.sums.stack == stack.push(l[5]));
        assert(v.frame.pc == 227 && v.stack == self.sums.stack.push(l[19]));
        buffer_arity(op);
        let r = choose |r| #[trigger] buffer_completion(op,seq![],h,u,v.stack,w.stack,
            v.fuel,w.fuel,r,Ok(()));
        let args = v.stack.subrange(stack.len() as int,v.stack.len() as int);
        assert(buffer_effect(op,seq![],h,u,args,r));
        assert(args[0] == l[5] && args[1] == l[19]);
        assert(r.is_ok());
        assert(*u == *h);
        assert(ext_equal(v.stack.take(stack.len() as int),stack));
        assert(self.cat.active.vm.stack == w.stack);
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires flag_write_code(fs,id), self.steps(fs,id),
            self.start.active.slots.len() == 27,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let h = self.start.heaps.last();
            let z = self.next.heaps.last();
            let l = a.slots;
            let dst = l[3].value as int;
            let tab = l[5].value as int;
            let k = l[19].value as int;
            let src = h.words()[tab]@[k] as int;
            &&& a.id == id && a.vm.frame.pc == 224 && self.start.heaps.len() > 0 && h.valid()
            &&& 0 < dst < h.words().len() && 0 < tab < h.words().len()
            &&& k < h.words()[tab]@.len() && 0 < src < h.words().len()
            &&& z.valid() && self.next.heaps == self.start.heaps.push(h).push(z)
            &&& h.edited(&z,dst as usize,h.words()[dst]@ + h.words()[src]@)
            &&& h.grew(&z,h.words()[src]@.len() as int)
            &&& self.next.callers == self.start.callers && b.id == id && b.slots == l
            &&& b.vm.frame.pc == 229 && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.stack == a.vm.stack
            &&& b.vm.fuel+10 == a.vm.fuel
        }),
    {
        self.lookup(fs,id);
        reveal(FlagWrite::steps);
        let a = self.start.active;
        let l = a.slots;
        let v = self.cat.active.vm;
        let w = self.write;
        let h = &self.start.heaps.last();
        let z = &self.next.heaps.last();
        let op = Kind::Op(17);
        let dst = l[3].value as int;
        let src = h.words()[l[5].value as int]@[l[19].value as int] as int;
        buffer_arity(op);
        assert(self.cat.heaps.last() == *h);
        let r = choose |r| #[trigger] buffer_completion(op,seq![],h,z,v.stack,w.stack,
            v.fuel,w.fuel,r,Ok(()));
        let args = v.stack.subrange(a.vm.stack.len() as int,v.stack.len() as int);
        assert(buffer_effect(op,seq![],h,z,args,r));
        assert(args[0].value == dst && args[1].value == src);
        assert(r.is_ok());
        assert(0 < src < h.words().len());
        assert(h.cat_effect(z,dst as usize,src as usize,true));
        let word = h.words()[src]@;
        assert(ext_equal(word.take(word.len() as int),word));
        assert(ext_equal(v.stack.take(a.vm.stack.len() as int),a.vm.stack));
        assert(self.next.active.vm.stack == w.stack);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> sel_bit_code(fs@,id),
))]
pub fn check_sel_bit(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() { return false; }
    let f = &fs[id];
    let c = &f.code;
    f.args == 2 && f.slots == 2 && c.len() == 6
        && matches!(c[0].kind, Kind::Local(Local::Get(0)))
        && matches!(c[1].kind, Kind::Local(Local::Get(1)))
        && matches!(c[2].kind, Kind::Op(6))
        && matches!(c[3].kind, Kind::Local(Local::Push(1)))
        && matches!(c[4].kind, Kind::Op(7)) && matches!(c[5].kind, Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn sel_bit_code(fs: Seq<Function>, id: usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& id < fs.len() && f.args == 2 && f.slots == 2 && c.len() == 6
    &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Get(1))
    &&& c[2].kind == Kind::Op(6) && c[3].kind == Kind::Local(Local::Push(1))
    &&& c[4].kind == Kind::Op(7) && c[5].kind == Kind::Finish
}

pub struct SelBitCall {
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub word: ReplayState,
    pub position: ReplayState,
    pub shifted: ReplayState,
    pub mask: ReplayState,
    pub exit: RowPoint,
    pub next: RowPoint,
}

impl SelBitCall {
    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.entered.active;
        let l = a.slots;
        &&& self.caller.active.id < fs.len()
        &&& self.caller.active.vm.frame.pc < fs[self.caller.active.id as int].code@.len()
        &&& self.caller.call(fs,self.entered) && a.id == id
        &&& parse_local(fs,id,a.vm,self.word,l,l)
        &&& parse_local(fs,id,self.word,self.position,l,l)
        &&& blank_op(fs,id,self.position,self.shifted)
        &&& parse_local(fs,id,self.shifted,self.mask,l,l)
        &&& blank_op(fs,id,self.mask,self.exit.active.vm)
        &&& self.exit.active.id == id && self.exit.active.slots == l
        &&& self.exit.heaps == self.entered.heaps && self.exit.callers == self.entered.callers
        &&& self.exit.resume(fs,self.next)
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires sel_bit_code(fs,id), self.steps(fs,id),
        ensures ({
            let a = self.caller.active;
            let b = self.next.active;
            let s = a.vm.stack;
            let i = s.len()-2;
            let t = b.vm.stack;
            let word = s[i].value;
            let pos = s[i+1].value;
            &&& s.len() >= 2 && a.vm.frame.base <= i
            &&& t == s.take(i).push(t.last()) && t.last().origin.is_some()
            &&& t.last().value == if pos < 64 { (word >> pos) & 1u64 } else { 0u64 }
            &&& b.id == a.id && b.slots == a.slots && b.vm.frame.pc == a.vm.frame.pc+1
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.caller.heaps && self.next.callers == self.caller.callers
            &&& b.vm.fuel+13 == a.vm.fuel
        }),
    {
        reveal(SelBitCall::steps);
        let a = self.caller.active;
        let s = a.vm.stack;
        let i = s.len()-2;
        let l = self.entered.active.slots;
        let base = self.entered.active.vm.stack;
        assert(l[0] == s[i] && l[1] == s[i+1]);
        assert(self.word.frame.pc == 1 && self.word.stack == base.push(l[0]));
        assert(self.position.frame.pc == 2 && self.position.stack == self.word.stack.push(l[1]));
        reveal(blank_op);
        crate::audit_rules::numeric_row(6);
        blank_prefix(6,self.position,self.shifted);
        assert(ext_equal(self.position.stack.take(i),base));
        let shifted = self.shifted.stack.last();
        assert(self.shifted.frame.pc == 3 && self.shifted.stack == base.push(shifted));
        assert(shifted.value == if l[1].value < 64 { l[0].value >> l[1].value } else { 0u64 });
        assert(self.mask.frame.pc == 4 && self.mask.stack == self.shifted.stack.push(arg(1)));
        blank_binary(fs,id,self.mask,self.exit.active.vm,base,shifted,arg(1),7);
        blank_prefix(7,self.mask,self.exit.active.vm);
        assert((0u64 & 1u64) == 0) by(bit_vector);
        assert(self.exit.callers.last() == a);
        assert(self.exit.callers.drop_last() == self.caller.callers);
        assert(self.next.active.vm.stack == self.exit.active.vm.stack);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg(verus_keep_ghost)]
verus! {
/// Heap effect of a successful table lookup followed by cat.
pub open spec fn cat_step(h: &ReplayHeap, z: &ReplayHeap, dst: u64, tab: u64, flag: u64) -> bool {
    let src = h.words()[tab as int]@[flag as int] as int;
    &&& h.valid() && z.valid()
    &&& 0 < dst < h.words().len() && 0 < tab < h.words().len()
    &&& flag < h.words()[tab as int]@.len() && 0 < src < h.words().len()
    &&& h.edited(z,dst as usize,h.words()[dst as int]@ + h.words()[src]@)
    &&& h.grew(z,h.words()[src]@.len() as int)
}

/// Sources may repeat. Only the selected entries must resolve to handles
/// distinct from dst, so every lookup can use the initial table and data.
pub open spec fn cat_ready(h: &ReplayHeap, dst: u64, tab: u64, flags: Seq<u64>) -> bool {
    &&& h.valid() && 0 < dst < h.words().len() && 0 < tab < h.words().len() && dst != tab
    &&& forall |i:int| 0 <= i < flags.len() ==> {
        let flag = #[trigger] flags[i];
        let src = h.words()[tab as int]@[flag as int];
        &&& flag < h.words()[tab as int]@.len()
        &&& 0 < src < h.words().len() && src != dst
    }
}

pub open spec fn cat_words(h: &ReplayHeap, tab: u64, flags: Seq<u64>, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] } else {
        let src = h.words()[tab as int]@[flags[n-1] as int];
        cat_words(h,tab,flags,(n-1) as nat) + h.words()[src as int]@
    }
}

pub open spec fn cat_prefix(h: &ReplayHeap, z: &ReplayHeap, dst: u64, tab: u64,
    flags: Seq<u64>, n: nat) -> bool {
    let out = cat_words(h,tab,flags,n);
    &&& n <= flags.len() && cat_ready(h,dst,tab,flags) && cat_ready(z,dst,tab,flags)
    &&& h.edited(z,dst as usize,h.words()[dst as int]@ + out)
    &&& h.grew(z,out.len() as int)
}

pub proof fn cat_start(h: &ReplayHeap, dst: u64, tab: u64, flags: Seq<u64>)
    requires cat_ready(h,dst,tab,flags),
    ensures cat_prefix(h,h,dst,tab,flags,0),
{
    assert(ext_equal(h.words()[dst as int]@ + seq![],h.words()[dst as int]@));
}

pub proof fn cat_extend(h: &ReplayHeap, b: &ReplayHeap, z: &ReplayHeap, dst: u64, tab: u64,
    flags: Seq<u64>, n: nat)
    requires cat_prefix(h,b,dst,tab,flags,n), n < flags.len(),
        cat_step(b,z,dst,tab,flags[n as int]),
    ensures cat_prefix(h,z,dst,tab,flags,n+1),
{
    let t = tab as int;
    let d = dst as int;
    let src = h.words()[t]@[flags[n as int] as int] as int;
    assert(0 < src < h.words().len() && src != d);
    assert(b.words()[t] == h.words()[t] && b.words()[src] == h.words()[src]);
    let prior = cat_words(h,tab,flags,n);
    let out = cat_words(h,tab,flags,n+1);
    assert(out == prior + h.words()[src]@);
    assert(ext_equal((h.words()[d]@ + prior) + h.words()[src]@,h.words()[d]@ + out));
    assert forall |j:int| 0 <= j < h.words().len() && j != d implies
        #[trigger] z.words()[j] == h.words()[j] by {
        assert(b.words()[j] == h.words()[j]);
    }
    assert(z.words()[t] == h.words()[t]);
    assert(cat_ready(z,dst,tab,flags));
}

pub open spec fn trial_flags(l: Seq<ReplayWord>) -> Seq<u64> {
    Seq::new(64,|i:int| trial_column(l,i as u64))
}

impl TrialLoop {
    proof fn columns(self, fs: Seq<Function>, id: usize, neg: usize, end: RowPoint, n: nat)
        requires trial_loop_code(fs,id,neg), self.entry(id), self.steps(fs,id,end),
            self.visits.len() == 64, n <= 64, self.start.heaps.len() > 0,
            ({
                let l = self.start.active.slots;
                cat_ready(&self.start.heaps.last(),l[3].value,l[5].value,trial_flags(l))
            }),
        ensures ({
            let l = self.start.active.slots;
            let z = self.at(n as int).heaps;
            &&& z.len() == self.start.heaps.len() + 2*n
            &&& cat_prefix(&self.start.heaps.last(),&z.last(),l[3].value,l[5].value,trial_flags(l),n)
        }),
        decreases n,
    {
        let l = self.start.active.slots;
        let h = self.start.heaps.last();
        let flags = trial_flags(l);
        if n == 0 {
            cat_start(&h,l[3].value,l[5].value,flags);
        } else {
            let i = (n-1) as nat;
            self.columns(fs,id,neg,end,i);
            self.prefix(fs,id,neg,end,i);
            self.column(fs,id,neg,end,i as u64);
            let b = self.at(i as int);
            let z = self.at(n as int);
            assert(b == self.visits[i as int].start);
            assert(flags[i as int] == trial_column(l,i as u64));
            cat_extend(&h,&b.heaps.last(),&z.heaps.last(),l[3].value,l[5].value,flags,i);
        }
    }

    pub proof fn target(self, fs: Seq<Function>, id: usize, neg: usize, end: RowPoint)
        requires trial_loop_code(fs,id,neg), self.entry(id), self.steps(fs,id,end),
            self.start.heaps.len() > 0, ({
                let l = self.start.active.slots;
                cat_ready(&self.start.heaps.last(),l[3].value,l[5].value,trial_flags(l))
            }),
        ensures self.visits.len() == 64, end.heaps.len() == self.start.heaps.len() + 128, ({
            let l = self.start.active.slots;
            cat_prefix(&self.start.heaps.last(),&end.heaps.last(),l[3].value,l[5].value,trial_flags(l),64)
        }),
    {
        self.finish(fs,id,neg,end);
        self.columns(fs,id,neg,end,64);
        assert(self.at(64) == self.stop);
        self.prefix(fs,id,neg,end,64);
        self.last.test(fs,id,115,229,11,64,self.stop,self.check);
        self.compare.advance(fs,id,neg,234,self.check,self.branch);
        assert(end.heaps == self.stop.heaps);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg(verus_keep_ghost)]
verus! {
/// All four paths in div_board finish with a table lookup and append.
pub struct BoardCat {
    pub start: RowPoint,
    pub read: ReplayState,
    pub cat: RowPoint,
    pub write: ReplayState,
    pub next: RowPoint,
}

impl BoardCat {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        &&& self.start.active.id == id
        &&& self.start.heaps.len() > 0 && self.start.heaps.last().valid()
        &&& self.start.moved(fs,seq![],self.cat,self.read)
        &&& self.cat.moved(fs,seq![],self.next,self.write)
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires self.steps(fs,id), id < fs.len(),
            ({
                let a = self.start.active.vm;
                let p = a.frame.pc as int;
                let c = fs[id as int].code@;
                &&& p+2 < c.len() && c[p].kind == Kind::Op(14) && c[p+1].kind == Kind::Op(17)
                &&& a.stack.len() == a.frame.base+3
            }),
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let h = self.start.heaps.last();
            let z = self.next.heaps.last();
            let n = a.vm.frame.base as int;
            let dst = a.vm.stack[n].value as int;
            let tab = a.vm.stack[n+1].value as int;
            let k = a.vm.stack[n+2].value as int;
            let src = h.words()[tab]@[k] as int;
            &&& a.id == id && self.start.heaps.len() > 0 && h.valid()
            &&& 0 < dst < h.words().len() && 0 < tab < h.words().len()
            &&& k < h.words()[tab]@.len() && 0 < src < h.words().len()
            &&& z.valid() && self.next.heaps == self.start.heaps.push(h).push(z)
            &&& h.edited(&z,dst as usize,h.words()[dst]@ + h.words()[src]@)
            &&& h.grew(&z,h.words()[src]@.len() as int)
            &&& self.next.callers == self.start.callers && b.id == id && b.slots == a.slots
            &&& b.vm.frame.pc == a.vm.frame.pc+2 && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.stack == a.vm.stack.take(n)
            &&& b.vm.fuel+7 == a.vm.fuel
        }),
    {
        reveal(BoardCat::steps);
        let v = self.start.active.vm;
        let n = v.frame.base as int;
        let h = &self.start.heaps.last();
        let mid = &self.cat.heaps.last();
        let z = &self.next.heaps.last();
        let get = Kind::Op(14);
        let cat = Kind::Op(17);
        let t = self.read;
        let u = self.cat.active.vm;
        let w = self.write;
        let dst = v.stack[n].value as int;
        let tab = v.stack[n+1].value as int;
        let k = v.stack[n+2].value as int;
        let src = h.words()[tab]@[k] as int;
        buffer_arity(get);
        let r = choose |r| #[trigger] buffer_completion(get,seq![],h,mid,v.stack,t.stack,
            v.fuel,t.fuel,r,Ok(()));
        let input = v.stack.subrange(n+1,n+3);
        assert(buffer_effect(get,seq![],h,mid,input,r));
        assert(input[0].value == tab && input[1].value == k);
        assert(r.is_ok() && *mid == *h);
        assert(u.stack == v.stack.take(n+1).push(arg(src as u64)));
        assert(u.frame.pc == v.frame.pc+1);
        buffer_arity(cat);
        let out = choose |out| #[trigger] buffer_completion(cat,seq![],h,z,u.stack,w.stack,
            u.fuel,w.fuel,out,Ok(()));
        let args = u.stack.subrange(n,n+2);
        assert(buffer_effect(cat,seq![],h,z,args,out));
        assert(args[0].value == dst && args[1].value == src);
        assert(out.is_ok());
        assert(0 < src < h.words().len());
        assert(h.cat_effect(z,dst as usize,src as usize,true));
        let word = h.words()[src]@;
        assert(ext_equal(word.take(word.len() as int),word));
        assert(ext_equal(u.stack.take(n),v.stack.take(n)));
        assert(self.next.active.vm.stack == w.stack);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> board_edges_code(fs@,id),
))]
pub fn check_board_edges(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() { return false; }
    let c = &fs[id].code;
    c.len() == 52 && fs[id].args == 3 && fs[id].slots == 4
        && matches!(c[0].kind, Kind::Loop)
        && matches!(c[1].kind, Kind::Local(Local::Get(3)))
        && matches!(c[2].kind, Kind::Local(Local::Push(20)))
        && matches!(c[3].kind, Kind::Op(10))
        && matches!(c[4].kind, Kind::If(7))
        && matches!(c[5].kind, Kind::Break(45))
        && matches!(c[6].kind, Kind::End(None))
        && matches!(c[45].kind, Kind::Local(Local::Get(0)))
        && matches!(c[46].kind, Kind::Local(Local::Get(2)))
        && matches!(c[47].kind, Kind::Local(Local::Push(41)))
        && matches!(c[48].kind, Kind::Op(14))
        && matches!(c[49].kind, Kind::Op(17))
        && matches!(c[50].kind, Kind::Local(Local::Push(0)))
        && matches!(c[51].kind, Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn board_edges_code(fs: Seq<Function>, id: usize) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len() && fs[id as int].args == 3 && fs[id as int].slots == 4
    &&& c.len() == 52 && c[0].kind == Kind::Loop
    &&& c[1].kind == Kind::Local(Local::Get(3)) && c[2].kind == Kind::Local(Local::Push(20))
    &&& c[3].kind == Kind::Op(10) && c[4].kind == Kind::If(7)
    &&& c[5].kind == Kind::Break(45) && c[6].kind == Kind::End(None)
    &&& c[45].kind == Kind::Local(Local::Get(0)) && c[46].kind == Kind::Local(Local::Get(2))
    &&& c[47].kind == Kind::Local(Local::Push(41)) && c[48].kind == Kind::Op(14)
    &&& c[49].kind == Kind::Op(17) && c[50].kind == Kind::Local(Local::Push(0))
    &&& c[51].kind == Kind::Finish
}

pub struct BoardHead {
    pub start: RowPoint,
    pub at: Seq<ReplayState>,
    pub next: RowPoint,
}

impl BoardHead {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.start.active;
        let b = self.next.active;
        let v = self.at;
        let l = a.slots;
        &&& a.id == id && a.vm.frame.pc == 0 && v.len() == 6 && v[0] == a.vm
        &&& self.next.callers == self.start.callers && self.next.heaps == self.start.heaps
        &&& b.id == id && b.slots == l
        &&& step_result::<()>(fs,id as int,v[0],v[1],Ok(ReplayProgress::Moved))
        &&& parse_local(fs,id,v[1],v[2],l,l) && parse_local(fs,id,v[2],v[3],l,l)
        &&& blank_op(fs,id,v[3],v[4])
        &&& if v[4].stack.last().value != 0 {
            &&& step_result::<()>(fs,id as int,v[4],v[5],Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs,id as int,v[5],b.vm,Ok(ReplayProgress::Moved))
        } else {
            step_result::<()>(fs,id as int,v[4],b.vm,Ok(ReplayProgress::Moved))
        }
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires board_edges_code(fs,id), self.steps(fs,id),
            self.start.active.slots.len() == 4,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            &&& a.id == id && a.vm.frame.pc == 0 && b.id == id && b.slots == a.slots
            &&& self.next.callers == self.start.callers && self.next.heaps == self.start.heaps
            &&& b.vm.stack == a.vm.stack && b.vm.frame.base == a.vm.frame.base
            &&& b.vm.frame.depth == a.vm.frame.depth && b.vm.fuel+8 == a.vm.fuel
            &&& b.vm.frame.pc == if a.slots[3].value == 20 { 45usize } else { 7usize }
        }),
    {
        reveal(BoardHead::steps);
        let v = self.at;
        let j = self.start.active.slots[3];
        let stack = self.start.active.vm.stack;
        assert(v[1].frame.pc == 1 && v[1].stack == stack);
        assert(v[2].frame.pc == 2 && v[2].stack == stack.push(j));
        assert(v[3].frame.pc == 3 && v[3].stack == v[2].stack.push(arg(20)));
        blank_binary(fs,id,v[3],v[4],stack,j,arg(20),10);
        if j.value == 20 { assert(v[5].frame.pc == 5 && v[5].stack == stack); }
    }
}

/// The final table entry is independent of the 20 selector bits.
pub struct BoardEnd {
    pub start: RowPoint,
    pub dst: ReplayState,
    pub pairs: ReplayState,
    pub append: BoardCat,
    pub next: RowPoint,
}

impl BoardEnd {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.start.active;
        let l = a.slots;
        let b = self.append.start;
        let c = self.append.next;
        let d = self.next.active;
        &&& a.id == id && a.vm.frame.pc == 45
        &&& parse_local(fs,id,a.vm,self.dst,l,l) && parse_local(fs,id,self.dst,self.pairs,l,l)
        &&& parse_local(fs,id,self.pairs,b.active.vm,l,b.active.slots)
        &&& b.heaps == self.start.heaps && b.callers == self.start.callers
        &&& self.append.steps(fs,id)
        &&& parse_local(fs,id,c.active.vm,d.vm,c.active.slots,d.slots)
        &&& self.next.heaps == c.heaps && self.next.callers == c.callers && d.id == id
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires board_edges_code(fs,id), self.steps(fs,id),
            self.start.active.slots.len() == 4,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let h = self.start.heaps.last();
            let z = self.next.heaps.last();
            let dst = a.slots[0].value as int;
            let tab = a.slots[2].value as int;
            let src = h.words()[tab]@[41] as int;
            &&& a.id == id && a.vm.frame.pc == 45 && self.start.heaps.len() > 0 && h.valid()
            &&& 0 < dst < h.words().len() && 0 < tab < h.words().len()
            &&& 41 < h.words()[tab]@.len() && 0 < src < h.words().len()
            &&& z.valid() && self.next.heaps == self.start.heaps.push(h).push(z)
            &&& h.edited(&z,dst as usize,h.words()[dst]@ + h.words()[src]@)
            &&& h.grew(&z,h.words()[src]@.len() as int)
            &&& b.id == id && b.slots == a.slots && self.next.callers == self.start.callers
            &&& b.vm.frame.pc == 51 && b.kind(fs) == Kind::Finish
            &&& b.vm.frame.depth == a.vm.frame.depth && b.vm.frame.base == a.vm.frame.base
            &&& b.vm.stack == a.vm.stack.push(ReplayWord { value: 0, origin: None })
            &&& b.vm.fuel+11 == a.vm.fuel
        }),
    {
        reveal(BoardEnd::steps);
        let a = self.start.active;
        let stack = a.vm.stack;
        let v = self.append.start.active.vm;
        let n = stack.len() as int;
        assert(self.dst.frame.pc == 46 && self.dst.stack == stack.push(a.slots[0]));
        assert(self.pairs.frame.pc == 47 && self.pairs.stack == self.dst.stack.push(a.slots[2]));
        assert(v.frame.pc == 48 && v.stack == self.pairs.stack.push(arg(41)));
        self.append.advance(fs,id);
        assert(v.stack[n] == a.slots[0] && v.stack[n+1] == a.slots[2] && v.stack[n+2].value == 41);
        assert(ext_equal(v.stack.take(n),stack));
        assert(self.append.next.active.vm.frame.pc == 50);
        assert(self.append.next.active.vm.stack == stack);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

const BOARD_BODY: [Kind;37] = {
    use Kind::{Local as L, Op, Call, If, Else, End};
    use Local::{Get, Set, Push};
    [
        L(Get(1)), L(Get(3)), Call(53), If(34),
        L(Get(3)), L(Push(16)), Op(11), If(21),
        L(Get(0)), L(Get(2)), L(Get(3)), Op(14), Op(17), Else(33),
        L(Get(0)), L(Get(2)), L(Get(3)), L(Push(16)), Op(1),
        L(Push(1)), Op(5), L(Push(24)), Op(0), Op(14), Op(17), End(None), Else(40),
        L(Get(0)), L(Get(2)), L(Push(40)), Op(14), Op(17), End(None),
        L(Get(3)), L(Push(1)), Op(0), L(Set(3)),
    ]
};

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> board_body_code(fs@,id),
))]
pub fn check_board_body(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() || id <= 53 || !check_sel_bit(fs,53) { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 3 || f.slots != 4 || c.len() != 52
        || !matches!(c[44].kind, Kind::End(Some(0))) { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 37, c.len() == 52, c@ == fs@[id as int].code@,
            forall |p:int| 0 <= p < i ==> (#[trigger] c@[7+p]).kind == BOARD_BODY@[p],
        decreases 37-i,
    ))]
    while i < 37 {
        if !same_div_op(c[7+i].kind,BOARD_BODY[i]) { return false; }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn board_body_code(fs: Seq<Function>, id: usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& 53 < id < fs.len() && f.args == 3 && f.slots == 4 && c.len() == 52
    &&& sel_bit_code(fs,53) && c[44].kind == Kind::End(Some(0))
    &&& forall |p:int| 0 <= p < 37 ==> (#[trigger] c[7+p]).kind == BOARD_BODY@[p]
}

pub open spec fn board_index(sel: u64, j: u64) -> u64 {
    if ((sel >> j) & 1u64) == 0 { 40u64 }
    else if j < 16 { j }
    else { (24 + 2*(j-16)) as u64 }
}

pub struct BoardBody {
    pub start: RowPoint,
    pub at: Seq<RowPoint>,
    pub bit: SelBitCall,
    pub append: BoardCat,
    pub next: RowPoint,
}

impl BoardBody {
    spec fn taken(self, i: int) -> bool {
        self.at[i].active.vm.stack.last().value != 0
    }

    spec fn dest(self, i: int) -> int {
        match BOARD_BODY@[i-7] {
            Kind::If(j) => if self.taken(i) { i+1 } else { j as int },
            Kind::Else(j) => j as int,
            _ => i+1,
        }
    }

    spec fn get_pc(self) -> int {
        if !self.taken(10) { 37int } else if self.taken(14) { 18int } else { 30int }
    }

    #[verifier::opaque]
    spec fn edge(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        let a = self.at[i];
        let b = self.at[self.dest(i)];
        let x = a.active;
        let y = b.active;
        &&& x.id == id && y.id == id && a.heaps == b.heaps && a.callers == b.callers
        &&& match fs[id as int].code@[x.vm.frame.pc as int].kind {
            Kind::Local(_) => parse_local(fs,id,x.vm,y.vm,x.slots,y.slots),
            Kind::Op(n) => n < 12 && x.slots == y.slots && blank_op(fs,id,x.vm,y.vm),
            Kind::Call(53) => self.bit.caller == a && self.bit.next == b && self.bit.steps(fs,53),
            Kind::If(_) | Kind::Else(_) | Kind::End(None) => x.slots == y.slots
                && step_result::<()>(fs,id as int,x.vm,y.vm,Ok(ReplayProgress::Moved)),
            _ => false,
        }
    }

    spec fn live(self, i: int) -> bool {
        if i <= 10 || i >= 40 { true }
        else if !self.taken(10) { 34 <= i <= 36 || i == 39 }
        else if i <= 14 || i == 33 { true }
        else if self.taken(14) { 15 <= i <= 17 || i == 20 }
        else { 21 <= i <= 29 || i == 32 }
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let i = self.get_pc();
        let end = self.at[44];
        &&& self.at.len() == 45 && self.at[7] == self.start
        &&& forall |p:int| 7 <= p < 44 && self.live(p) ==> #[trigger] self.edge(fs,id,p)
        &&& self.append.start == self.at[i] && self.append.next == self.at[i+2]
        &&& self.append.steps(fs,id)
        &&& end.active.id == id && self.next.active.id == id
        &&& end.heaps == self.next.heaps && end.callers == self.next.callers
        &&& end.active.slots == self.next.active.slots
        &&& step_result::<()>(fs,id as int,end.active.vm,self.next.active.vm,Ok(ReplayProgress::Moved))
    }

    proof fn one(self, fs: Seq<Function>, id: usize, i: int)
        requires board_body_code(fs,id), self.steps(fs,id), 7 <= i < 44, self.live(i),
            self.at[i].active.vm.frame.pc == i,
        ensures ({
            let a = self.at[i];
            let b = self.at[self.dest(i)];
            let x = a.active;
            let y = b.active;
            let s = x.vm.stack;
            let t = y.vm.stack;
            let z = t.last();
            &&& b.heaps == a.heaps && b.callers == a.callers && y.id == id
            &&& y.vm.frame.pc == self.dest(i) && y.vm.frame.base == x.vm.frame.base
            &&& y.vm.frame.depth == x.vm.frame.depth
            &&& !(BOARD_BODY@[i-7] is Local) ==> x.slots == y.slots
            &&& match BOARD_BODY@[i-7] {
                Kind::Local(op) => y.vm.fuel+1 == x.vm.fuel
                    && t == crate::control::local_stack(op,s,x.slots)
                    && y.slots == crate::control::local_slots(op,s,x.slots),
                Kind::If(_) => t == s.drop_last() && y.vm.fuel+1 == x.vm.fuel,
                Kind::Else(_) | Kind::End(None) => t == s && y.vm.fuel == x.vm.fuel,
                Kind::Op(op) => t == s.drop_last().drop_last().push(z) && z.origin.is_some()
                    && y.vm.fuel+4 == x.vm.fuel
                    && crate::audit_rules::word_result(op,s[s.len()-2].value,s.last().value,z.value),
                Kind::Call(53) => t == s.drop_last().drop_last().push(z) && y.vm.fuel+13 == x.vm.fuel
                    && z.value == if s.last().value < 64 {
                        (s[s.len()-2].value >> s.last().value) & 1u64
                    } else { 0u64 },
                _ => false,
            }
        }),
    {
        assert(self.edge(fs,id,i));
        reveal(BoardBody::edge);
        assert(fs[id as int].code@[7+(i-7)].kind == BOARD_BODY@[i-7]);
        let a = self.at[i].active;
        let b = self.at[self.dest(i)].active;
        let s = a.vm.stack;
        match BOARD_BODY@[i-7] {
            Kind::Call(53) => {
                self.bit.advance(fs,53);
                assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last()));
            },
            Kind::Op(n) => {
                reveal(blank_op);
                crate::audit_rules::numeric_row(n);
                blank_prefix(n,a.vm,b.vm);
                assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last()));
            },
            _ => {},
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
impl BoardBody {
    proof fn select(self, fs: Seq<Function>, id: usize)
        requires board_body_code(fs,id), self.steps(fs,id),
            self.start.active.id == id, self.start.active.vm.frame.pc == 7,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            self.start.active.slots.len() == 4, self.start.active.slots[3].value < 20,
        ensures ({
            let a = self.start.active;
            let b = self.append.start.active;
            let l = a.slots;
            let j = l[3].value;
            let k = board_index(l[1].value,j);
            &&& k <= 40 && b.vm.frame.pc == self.get_pc()
            &&& self.append.start.callers == self.start.callers
            &&& self.append.start.heaps == self.start.heaps
            &&& b.id == id && b.slots == l && b.vm.frame.base == a.vm.frame.base
            &&& b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.stack == a.vm.stack.push(l[0]).push(l[2]).push(b.vm.stack.last())
            &&& b.vm.stack.last().value == k
            &&& b.vm.fuel + (if k == 40 {19int} else if j < 16 {26int} else {41int}) == a.vm.fuel
        }),
    {
        let l = self.start.active.slots;
        let j = l[3].value;
        self.one(fs,id,7);
        self.one(fs,id,8);
        self.one(fs,id,9);
        self.one(fs,id,10);
        assert(self.taken(10) == (((l[1].value >> j) & 1u64) != 0));
        if self.taken(10) {
            self.one(fs,id,11);
            self.one(fs,id,12);
            self.one(fs,id,13);
            self.one(fs,id,14);
            assert(self.taken(14) == (j < 16));
            if self.taken(14) {
                self.one(fs,id,15);
                self.one(fs,id,16);
                self.one(fs,id,17);
            } else {
                self.one(fs,id,21);
                self.one(fs,id,22);
                self.one(fs,id,23);
                self.one(fs,id,24);
                self.one(fs,id,25);
                self.one(fs,id,26);
                self.one(fs,id,27);
                self.one(fs,id,28);
                self.one(fs,id,29);
                let n = self.at[26].active.vm.stack.last().value;
                assert(n == j-16);
                assert((n << 1u64) == n.wrapping_mul(2)) by(bit_vector);
                assert(self.at[30].active.vm.stack.last().value == 24 + 2*(j-16));
            }
        } else {
            self.one(fs,id,34);
            self.one(fs,id,35);
            self.one(fs,id,36);
        }
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires board_body_code(fs,id), self.steps(fs,id),
            self.start.active.id == id, self.start.active.vm.frame.pc == 7,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            self.start.active.slots.len() == 4, self.start.active.slots[3].value < 20,
            self.start.heaps.len() > 0, self.start.heaps.last().valid(),
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let l = a.slots;
            let m = b.slots;
            let h = self.start.heaps.last();
            let z = self.next.heaps.last();
            let dst = l[0].value as int;
            let tab = l[2].value as int;
            let j = l[3].value;
            let k = board_index(l[1].value,j) as int;
            let src = h.words()[tab]@[k] as int;
            &&& 0 < dst < h.words().len() && 0 < tab < h.words().len()
            &&& 0 <= k <= 40 && k < h.words()[tab]@.len() && 0 < src < h.words().len()
            &&& z.valid() && self.next.heaps == self.start.heaps.push(h).push(z)
            &&& h.edited(&z,dst as usize,h.words()[dst]@ + h.words()[src]@)
            &&& h.grew(&z,h.words()[src]@.len() as int)
            &&& self.next.callers == self.start.callers && b.id == id && b.vm.frame.pc == 0
            &&& b.vm.stack == a.vm.stack && b.vm.frame.base == a.vm.frame.base
            &&& b.vm.frame.depth == a.vm.frame.depth
            &&& m.len() == 4 && m == l.update(3,m[3]) && m[3].value == j+1 && m[3].origin.is_some()
            &&& m[0] == l[0] && m[1] == l[1] && m[2] == l[2]
            &&& b.vm.fuel + (if k == 40 {33int} else if j < 16 {40int} else {55int}) == a.vm.fuel
        }),
    {
        self.select(fs,id);
        let a = self.start.active;
        let l = a.slots;
        let v = self.append.start.active.vm;
        let i = self.get_pc();
        let n = v.frame.base as int;
        let k = board_index(l[1].value,l[3].value);
        let c = fs[id as int].code@;
        assert(i == 18 || i == 30 || i == 37);
        assert(c[7+(i-7)].kind == Kind::Op(14) && c[7+(i-6)].kind == Kind::Op(17));
        assert(v.stack[n] == l[0] && v.stack[n+1] == l[2] && v.stack[n+2].value == k);
        self.append.advance(fs,id);
        assert(ext_equal(v.stack.take(n),a.vm.stack));
        if self.taken(10) {
            if self.taken(14) {
                self.one(fs,id,20);
            } else {
                self.one(fs,id,32);
            }
            self.one(fs,id,33);
        } else {
            self.one(fs,id,39);
        }
        assert(self.at[40].active.vm.frame.pc == 40);
        self.one(fs,id,40);
        self.one(fs,id,41);
        self.one(fs,id,42);
        self.one(fs,id,43);
        assert(self.at[44].active.vm.frame.pc == 44);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> board_call_code(fs@,id,child),
))]
pub fn check_board_call(fs: &[Function], id: usize, child: usize) -> bool {
    if id >= fs.len() || !check_board_edges(fs,child) || !check_board_body(fs,child) {
        return false;
    }
    let c = &fs[id].code;
    c.len() == 270 && fs[id].args == 8 && fs[id].slots == 27
        && matches!(c[265].kind, Kind::Local(Local::Get(4)))
        && matches!(c[266].kind, Kind::Local(Local::Get(10)))
        && matches!(c[267].kind, Kind::Local(Local::Get(6)))
        && matches!(c[268].kind, Kind::Call(n) if n == child)
        && matches!(c[269].kind, Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn board_call_code(fs: Seq<Function>, id: usize, child: usize) -> bool {
    let c = fs[id as int].code@;
    &&& board_edges_code(fs,child) && board_body_code(fs,child)
    &&& id < fs.len() && fs[id as int].args == 8 && fs[id as int].slots == 27
    &&& c.len() == 270 && c[265].kind == Kind::Local(Local::Get(4))
    &&& c[266].kind == Kind::Local(Local::Get(10)) && c[267].kind == Kind::Local(Local::Get(6))
    &&& c[268].kind == Kind::Call(child) && c[269].kind == Kind::Finish
}

pub open spec fn board_flags(sel: u64) -> Seq<u64> {
    Seq::new(21, |j:int| if j == 20 { 41u64 } else { board_index(sel,j as u64) })
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg(verus_keep_ghost)]
verus! {
/// Through n bodies, including their successful loop tests. The final
/// test, suffix and argument transfer are charged at their own sites.
pub open spec fn board_ticks(sel:u64,n:nat) -> int
    decreases n,
{
    if n == 0 { 0 }
    else {
        let j = (n-1) as u64;
        board_ticks(sel,(n-1) as nat) +
            (if board_index(sel,j) == 40 {41int} else if j < 16 {48int} else {63int})
    }
}

/// Include the closing visit. The number of body visits follows from
/// the actual branch and the increment, independently of the trace size.
pub struct BoardLoop {
    pub start: RowPoint,
    pub heads: Seq<BoardHead>,
    pub bodies: Seq<BoardBody>,
    pub end: BoardEnd,
}

impl BoardLoop {
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let n = self.bodies.len() as int;
        &&& self.heads.len() == n+1 && self.start == self.heads[0].start
        &&& forall |i:int| 0 <= i < n ==> {
            let body = #[trigger] self.bodies[i];
            &&& self.heads[i].steps(fs,id) && self.heads[i].next == body.start
            &&& body.start.active.vm.frame.pc == 7 && body.steps(fs,id)
            &&& body.next == self.heads[i+1].start
        }
        &&& self.heads[n].steps(fs,id) && self.heads[n].next == self.end.start
        &&& self.end.steps(fs,id)
    }

    pub open spec fn entry(self, id: usize) -> bool {
        let a = self.start.active;
        let l = a.slots;
        &&& a.id == id && a.vm.frame.pc == 0 && l.len() == 4 && l[3].value == 0
        &&& a.vm.stack.len() == a.vm.frame.base && self.start.heaps.len() > 0
        &&& cat_ready(&self.start.heaps.last(),l[0].value,l[2].value,board_flags(l[1].value))
    }

    proof fn prefix(self, fs: Seq<Function>, id: usize, n: nat)
        requires board_edges_code(fs,id), board_body_code(fs,id),
            self.steps(fs,id), self.entry(id), n <= self.bodies.len(),
        ensures n <= 20, ({
            let a = self.start.active;
            let row = self.heads[n as int].start;
            let b = row.active;
            let l = a.slots;
            &&& b.id == id && b.vm.frame.pc == 0 && b.vm.stack == a.vm.stack
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.slots.len() == 4 && b.slots[3].value == n
            &&& b.slots[0] == l[0] && b.slots[1] == l[1] && b.slots[2] == l[2]
            &&& row.callers == self.start.callers && row.heaps.len() == self.start.heaps.len()+2*n
            &&& b.vm.fuel + board_ticks(l[1].value,n) == a.vm.fuel
            &&& 41*n <= board_ticks(l[1].value,n) <= 48*n + (if n > 16 {15*(n-16)} else {0int})
            &&& cat_prefix(&self.start.heaps.last(),&row.heaps.last(),l[0].value,l[2].value,
                board_flags(l[1].value),n)
        }),
        decreases n,
    {
        let l = self.start.active.slots;
        let flags = board_flags(l[1].value);
        let h = self.start.heaps.last();
        if n == 0 {
            cat_start(&h,l[0].value,l[2].value,flags);
        } else {
            let i = n-1;
            self.prefix(fs,id,i as nat);
            let head = self.heads[i];
            let body = self.bodies[i];
            assert(head.steps(fs,id) && head.next == body.start);
            head.advance(fs,id);
            assert(body.start.active.vm.frame.pc == 7);
            assert(i < 20);
            body.advance(fs,id);
            let b = body.start.heaps.last();
            let z = body.next.heaps.last();
            let k = board_index(l[1].value,i as u64);
            assert(flags[i] == k);
            assert(body.start.active.slots[3].value == i as u64);
            assert(board_ticks(l[1].value,n) == board_ticks(l[1].value,i as nat)
                + (if k == 40 {41int} else if i < 16 {48int} else {63int}));
            cat_extend(&h,&b,&z,l[0].value,l[2].value,flags,i as nat);
        }
    }

    pub proof fn finish(self, fs: Seq<Function>, id: usize)
        requires board_edges_code(fs,id), board_body_code(fs,id), self.steps(fs,id), self.entry(id),
        ensures self.bodies.len() == 20, ({
            let a = self.start.active;
            let l = a.slots;
            let row = self.end.next;
            let b = row.active;
            &&& b.id == id && b.vm.frame.pc == 51 && b.kind(fs) == Kind::Finish
            &&& b.vm.stack == a.vm.stack.push(ReplayWord { value: 0, origin: None }) && b.vm.frame.base == a.vm.frame.base
            &&& b.vm.frame.depth == a.vm.frame.depth && row.callers == self.start.callers
            &&& row.heaps.len() == self.start.heaps.len()+42
            &&& b.vm.fuel + board_ticks(l[1].value,20) + 19 == a.vm.fuel
            &&& 820 <= board_ticks(l[1].value,20) <= 1020
            &&& cat_prefix(&self.start.heaps.last(),&row.heaps.last(),l[0].value,l[2].value,
                board_flags(l[1].value),21)
        }),
    {
        let n = self.bodies.len();
        self.prefix(fs,id,n);
        self.heads[n as int].advance(fs,id);
        self.end.advance(fs,id);
        assert(n == 20);
        let l = self.start.active.slots;
        let flags = board_flags(l[1].value);
        assert(flags[20] == 41);
        cat_extend(&self.start.heaps.last(),&self.end.start.heaps.last(),&self.end.next.heaps.last(),
            l[0].value,l[2].value,flags,20);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg(verus_keep_ghost)]
verus! {
pub struct BoardCall {
    pub start: RowPoint,
    pub loads: Seq<ReplayState>,
    pub call: RowPoint,
    pub board: BoardLoop,
    pub next: RowPoint,
}

impl BoardCall {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, child: usize) -> bool {
        let a = self.start.active;
        let b = self.call.active;
        let l = a.slots;
        let v = self.loads;
        &&& v.len() == 2 && b.id == id && b.slots == l
        &&& self.call.callers == self.start.callers && self.call.heaps == self.start.heaps
        &&& parse_local(fs,id,a.vm,v[0],l,l) && parse_local(fs,id,v[0],v[1],l,l)
        &&& parse_local(fs,id,v[1],b.vm,l,l)
        &&& self.call.call(fs,self.board.start) && self.board.steps(fs,child)
        &&& self.board.end.next.resume(fs,self.next)
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize, child: usize)
        requires board_call_code(fs,id,child), self.steps(fs,id,child),
            self.start.active.id == id, self.start.active.vm.frame.pc == 265,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            self.start.active.slots.len() == 27, self.start.heaps.len() > 0, ({
                let l = self.start.active.slots;
                cat_ready(&self.start.heaps.last(),l[4].value,l[6].value,board_flags(l[10].value))
            }),
        ensures self.board.bodies.len() == 20, ({
            let a = self.start.active;
            let l = a.slots;
            let b = self.next.active;
            &&& b.id == id && b.vm.frame.pc == 269 && b.kind(fs) == Kind::Finish
            &&& b.slots == l && self.next.callers == self.start.callers
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.stack == a.vm.stack.push(ReplayWord { value: 0, origin: None })
            &&& self.next.heaps.len() == self.start.heaps.len()+42
            &&& cat_prefix(&self.start.heaps.last(),&self.next.heaps.last(),l[4].value,l[6].value,
                board_flags(l[10].value),21)
        }),
    {
        reveal(BoardCall::steps);
        let l = self.start.active.slots;
        let s = self.start.active.vm.stack;
        let v = self.loads;
        let call = self.call.active;
        assert(v[0].frame.pc == 266 && v[0].stack == s.push(l[4]));
        assert(v[1].frame.pc == 267 && v[1].stack == v[0].stack.push(l[10]));
        assert(call.vm.frame.pc == 268 && call.vm.stack == v[1].stack.push(l[6]));
        let a = self.board.start.active;
        assert(a.id == child && a.vm.frame.base == s.len());
        assert(a.slots[0] == l[4] && a.slots[1] == l[10] && a.slots[2] == l[6]);
        assert(a.slots[3].value == 0);
        assert(ext_equal(call.vm.stack.take(s.len() as int),s));
        self.board.finish(fs,child);
        assert(self.board.end.next.callers.last() == call);
        assert(ext_equal(self.board.end.next.callers.drop_last(),self.start.callers));
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn div_key(k:u64, board:bool) -> bool {
    if board { k < 16 || (24 <= k <= 30 && k % 2 == 0) || k == 40 || k == 41 }
    else { k < 8 || 40 <= k < 48 }
}

pub open spec fn div_table(h:&ReplayHeap, tab:u64, goal:u64, sound:u64, board:bool) -> bool {
    &&& 0 < tab < h.words().len() && tab != goal && tab != sound
    &&& forall |k:u64| #[trigger] div_key(k,board) ==> {
        let src = h.words()[tab as int]@[k as int];
        &&& k < h.words()[tab as int]@.len()
        &&& 0 < src < h.words().len() && src != goal && src != sound
    }
}

pub open spec fn division_tables(h:&ReplayHeap, goal:u64, sound:u64, sums:u64, pairs:u64) -> bool {
    &&& h.valid() && 0 < goal < h.words().len() && 0 < sound < h.words().len()
    &&& goal != sound && sums != pairs
    &&& div_table(h,sums,goal,sound,false) && div_table(h,pairs,goal,sound,true)
}

pub proof fn division_ready(h:&ReplayHeap, goal:u64, sound:u64, tab:u64, flags:Seq<u64>, board:bool)
    requires h.valid(), 0 < goal < h.words().len(), 0 < sound < h.words().len(),
        div_table(h,tab,goal,sound,board),
        forall |i:int| 0 <= i < flags.len() ==> div_key(#[trigger] flags[i],board),
    ensures cat_ready(h,if board {sound} else {goal},tab,flags),
{
    assert forall |i:int| 0 <= i < flags.len() implies {
        let k = #[trigger] flags[i];
        let src = h.words()[tab as int]@[k as int];
        &&& k < h.words()[tab as int]@.len() && 0 < src < h.words().len()
        &&& src != goal && src != sound
    } by { assert(div_key(flags[i],board)); }
}

// The target append must preserve every board lookup, including its suffix.
pub proof fn division_keep(h:&ReplayHeap, z:&ReplayHeap, goal:u64, sound:u64, pairs:u64,
    flags:Seq<u64>, n:nat)
    requires div_table(h,pairs,goal,sound,true), 0 < goal < h.words().len(),
        z.valid(), h.edited(z,goal as usize,z.words()[goal as int]@),
        n <= flags.len(), forall |i:int| 0 <= i < flags.len() ==> div_key(#[trigger] flags[i],true),
    ensures div_table(z,pairs,goal,sound,true),
        cat_words(z,pairs,flags,n) == cat_words(h,pairs,flags,n),
    decreases n,
{
    assert(z.words()[pairs as int] == h.words()[pairs as int]);
    if n > 0 {
        division_keep(h,z,goal,sound,pairs,flags,(n-1) as nat);
        let k = flags[n-1];
        assert(div_key(k,true));
        let src = h.words()[pairs as int]@[k as int] as int;
        assert(src != goal && z.words()[src] == h.words()[src]);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> div_table(h,tab,goal,sound,board),
))]
fn check_div_table(h:&crate::buffer_rules::ReplayHeap, tab:u64, goal:u64, sound:u64, board:bool) -> bool {
    let rows = h.buffers();
    if tab == 0 || tab >= rows.len() as u64 || tab == goal || tab == sound { return false; }
    let cells = &rows[tab as usize];
    let mut k = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= 48, rows@ == h.words(), 0 < tab < rows.len(), tab != goal, tab != sound,
            cells@ == rows@[tab as int]@,
            forall |j:u64| j < k && #[trigger] div_key(j,board) ==> {
                let src = cells@[j as int];
                &&& j < cells.len() && 0 < src < rows.len() && src != goal && src != sound
            },
        decreases 48-k,
    ))]
    while k < 48 {
        let used = if board { k < 16 || (24 <= k && k <= 30 && k % 2 == 0) || k == 40 || k == 41 }
                   else { k < 8 || (40 <= k && k < 48) };
        if used {
            if k >= cells.len() as u64 { return false; }
            let src = cells[k as usize];
            if src == 0 || src >= rows.len() as u64 || src == goal || src == sound { return false; }
        }
        k += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires h.valid(),
    ensures ok ==> division_tables(h,goal,sound,sums,pairs),
))]
pub fn check_division_tables(h:&crate::buffer_rules::ReplayHeap, goal:u64, sound:u64,
    sums:u64, pairs:u64) -> bool {
    let len = h.buffers().len() as u64;
    goal > 0 && goal < len && sound > 0 && sound < len && goal != sound && sums != pairs
        && check_div_table(h,sums,goal,sound,false) && check_div_table(h,pairs,goal,sound,true)
}

#[cfg(verus_keep_ghost)]
verus! {

}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> sel_digits_code(fs@,id,bit)))]
pub fn check_sel_digits(fs: &[Function], id: usize, bit: usize) -> bool {
    use Local::{Get, Push, Set};
    if id >= fs.len() || bit >= id || !check_sel_bit(fs,bit) { return false; }
    let c = &fs[id].code;
    fs[id].args == 3 && fs[id].slots == 3 && c.len() == 21
        && matches!(c[0].kind, Kind::Loop) && matches!(c[1].kind, Kind::Local(Get(2)))
        && matches!(c[2].kind, Kind::Local(Push(0))) && matches!(c[3].kind, Kind::Op(10))
        && matches!(c[4].kind, Kind::If(7)) && matches!(c[5].kind, Kind::Break(19))
        && matches!(c[6].kind, Kind::End(None)) && matches!(c[7].kind, Kind::Local(Get(2)))
        && matches!(c[8].kind, Kind::Local(Push(1))) && matches!(c[9].kind, Kind::Op(1))
        && matches!(c[10].kind, Kind::Local(Set(2))) && matches!(c[11].kind, Kind::Local(Get(0)))
        && matches!(c[12].kind, Kind::Local(Get(1))) && matches!(c[13].kind, Kind::Local(Get(2)))
        && matches!(c[14].kind, Kind::Call(child) if child == bit)
        && matches!(c[15].kind, Kind::Local(Push(48))) && matches!(c[16].kind, Kind::Op(0))
        && matches!(c[17].kind, Kind::Op(16)) && matches!(c[18].kind, Kind::End(Some(0)))
        && matches!(c[19].kind, Kind::Local(Push(0))) && matches!(c[20].kind, Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn sel_digits_code(fs: Seq<Function>, id: usize, bit: usize) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len() && bit < id && sel_bit_code(fs,bit)
    &&& fs[id as int].args == 3 && fs[id as int].slots == 3 && c.len() == 21
    &&& c[0].kind == Kind::Loop && c[1].kind == Kind::Local(Local::Get(2))
    &&& c[2].kind == Kind::Local(Local::Push(0)) && c[3].kind == Kind::Op(10)
    &&& c[4].kind == Kind::If(7) && c[5].kind == Kind::Break(19)
    &&& c[6].kind == Kind::End(None) && c[7].kind == Kind::Local(Local::Get(2))
    &&& c[8].kind == Kind::Local(Local::Push(1)) && c[9].kind == Kind::Op(1)
    &&& c[10].kind == Kind::Local(Local::Set(2)) && c[11].kind == Kind::Local(Local::Get(0))
    &&& c[12].kind == Kind::Local(Local::Get(1)) && c[13].kind == Kind::Local(Local::Get(2))
    &&& c[14].kind == Kind::Call(bit)
    &&& c[15].kind == Kind::Local(Local::Push(48)) && c[16].kind == Kind::Op(0)
    &&& c[17].kind == Kind::Op(16) && c[18].kind == Kind::End(Some(0))
    &&& c[19].kind == Kind::Local(Local::Push(0)) && c[20].kind == Kind::Finish
}

/// High positions are zero-filled, as in sel_bit for shifts beyond a word.
pub open spec fn sel_digits(value: u64, width: u64) -> Seq<u64> {
    Seq::new(width as nat,|i:int| {
        let p = (width-1-i) as u64;
        if p < 64 && (value >> p) & 1u64 != 0 {49u64} else {48u64}
    })
}

pub struct SelDigitsHead {
    pub at: Seq<ReplayState>,
}

impl SelDigitsHead {
    #[verifier::opaque]
    spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint, b: ReplayState) -> bool {
        let v = self.at;
        let l = a.active.slots;
        &&& v.len() == 6 && v[0] == a.active.vm
        &&& step_result::<()>(fs,id as int,v[0],v[1],Ok(ReplayProgress::Moved))
        &&& parse_local(fs,id,v[1],v[2],l,l) && parse_local(fs,id,v[2],v[3],l,l)
        &&& blank_op(fs,id,v[3],v[4])
        &&& if v[4].stack.last().value != 0 {
            &&& step_result::<()>(fs,id as int,v[4],v[5],Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs,id as int,v[5],b,Ok(ReplayProgress::Moved))
        } else {
            step_result::<()>(fs,id as int,v[4],b,Ok(ReplayProgress::Moved))
        }
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, bit: usize, a: RowPoint, b: ReplayState)
        requires sel_digits_code(fs,id,bit), self.steps(fs,id,a,b), a.active.slots.len() == 3,
            a.active.vm.frame.pc == 0, a.active.vm.stack.len() == a.active.vm.frame.base,
        ensures b.frame.pc == if a.active.slots[2].value == 0 {19int} else {7int},
            b.stack == a.active.vm.stack, b.fuel+8 == a.active.vm.fuel,
            b.frame.base == a.active.vm.frame.base, b.frame.depth == a.active.vm.frame.depth,
    {
        reveal(SelDigitsHead::steps);
        let v = self.at;
        let width = a.active.slots[2];
        let s = a.active.vm.stack;
        assert(v[1].frame.pc == 1 && v[1].stack == s);
        assert(v[2].frame.pc == 2 && v[2].stack == s.push(width));
        assert(v[3].frame.pc == 3 && v[3].stack == s.push(width).push(arg(0)));
        blank_binary(fs,id,v[3],v[4],s,width,arg(0),10);
        if width.value == 0 {
            assert(v[5].frame.pc == 5 && v[5].stack == s);
        }
    }
}

pub struct SelDigitsVisit {
    pub start: RowPoint,
    pub head: SelDigitsHead,
    pub body: Seq<ReplayState>,
    pub bit: SelBitCall,
    pub add: ReplayState,
    pub push: RowPoint,
    pub write: ReplayState,
    pub back: RowPoint,
}

impl SelDigitsVisit {
    #[verifier::opaque]
    spec fn steps(self, fs: Seq<Function>, id: usize, bit: usize, next: RowPoint) -> bool {
        let v = self.body;
        let l = self.start.active.slots;
        let a = self.bit.caller;
        let m = a.active.slots;
        let b = self.bit.next;
        &&& v.len() == 7 && self.head.steps(fs,id,self.start,v[0]) && v[0].frame.pc == 7
        &&& parse_local(fs,id,v[0],v[1],l,l) && parse_local(fs,id,v[1],v[2],l,l)
        &&& blank_op(fs,id,v[2],v[3]) && parse_local(fs,id,v[3],v[4],l,m)
        &&& parse_local(fs,id,v[4],v[5],m,m) && parse_local(fs,id,v[5],v[6],m,m)
        &&& parse_local(fs,id,v[6],a.active.vm,m,m)
        &&& a.active.id == id && a.callers == self.start.callers && a.heaps == self.start.heaps
        &&& self.bit.steps(fs,bit)
        &&& parse_local(fs,id,b.active.vm,self.add,b.active.slots,self.push.active.slots)
        &&& blank_op(fs,id,self.add,self.push.active.vm)
        &&& self.push.active.id == id && self.push.callers == b.callers && self.push.heaps == b.heaps
        &&& self.push.moved(fs,seq![],self.back,self.write)
        &&& step_result::<()>(fs,id as int,self.back.active.vm,next.active.vm,Ok(ReplayProgress::Moved))
        &&& next.active.id == id && next.active.slots == self.back.active.slots
        &&& next.heaps == self.back.heaps && next.callers == self.back.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, bit: usize, next: RowPoint)
        requires sel_digits_code(fs,id,bit), self.steps(fs,id,bit,next),
            self.start.active.id == id, self.start.active.slots.len() == 3,
            self.start.active.vm.frame.pc == 0,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            self.start.heaps.len() > 0, self.start.heaps.last().valid(),
        ensures ({
            let a = self.start.active;
            let b = next.active;
            let l = a.slots;
            let m = b.slots;
            let h = self.start.heaps.last();
            let z = next.heaps.last();
            let dst = l[0].value as int;
            let p = (l[2].value-1) as u64;
            let digit = if p < 64 && (l[1].value >> p) & 1u64 != 0 {49u64} else {48u64};
            &&& b.id == id && b.vm.frame.pc == 0 && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.stack == a.vm.stack
            &&& b.vm.fuel + 39 == a.vm.fuel && next.callers == self.start.callers
            &&& m.len() == 3 && m[0] == l[0] && m[1] == l[1] && m[2].value+1 == l[2].value
            &&& next.heaps == self.start.heaps.push(z) && z.valid() && h.grew(&z,1)
            &&& 0 < dst < h.words().len() && h.edited(&z,dst as usize,h.words()[dst]@.push(digit))
        }),
    {
        reveal(SelDigitsVisit::steps);
        let v = self.body;
        let s = self.start.active.vm.stack;
        let l = self.start.active.slots;
        self.head.advance(fs,id,bit,self.start,v[0]);
        assert(l[2].value > 0);
        assert(v[1].frame.pc == 8 && v[1].stack == s.push(l[2]));
        assert(v[2].frame.pc == 9 && v[2].stack == v[1].stack.push(arg(1)));
        reveal(blank_op);
        crate::audit_rules::numeric_row(1);
        blank_prefix(1,v[2],v[3]);
        assert(ext_equal(v[2].stack.take(s.len() as int),s));
        let w = v[3].stack.last();
        assert(w.value+1 == l[2].value);
        assert(v[4].frame.pc == 11 && v[4].stack == s);
        assert(self.bit.caller.active.slots == l.update(2,w));
        assert(v[5].frame.pc == 12 && v[5].stack == s.push(l[0]));
        assert(v[6].frame.pc == 13 && v[6].stack == v[5].stack.push(l[1]));
        let call = self.bit.caller.active.vm;
        assert(call.frame.pc == 14 && call.stack == v[6].stack.push(w));
        self.bit.advance(fs,bit);
        assert(ext_equal(call.stack.take(s.len() as int+1),s.push(l[0])));
        let answer = self.bit.next.active.vm.stack.last();
        let p = w.value;
        let x = l[1].value;
        assert(answer.value == if p < 64 { (x >> p) & 1u64 } else { 0u64 });
        assert((x >> p) & 1u64 <= 1) by(bit_vector);
        assert(answer.value <= 1);
        assert(self.add.frame.pc == 16 && self.add.stack == s.push(l[0]).push(answer).push(arg(48)));
        let u = self.push.active.vm;
        crate::audit_rules::numeric_row(0);
        blank_prefix(0,self.add,u);
        assert(ext_equal(self.add.stack.take(s.len() as int+1),s.push(l[0])));
        assert(u.stack.last().value == 48 + answer.value);
        assert(u.frame.pc == 17 && u.stack == s.push(l[0]).push(u.stack.last()));
        let h = &self.start.heaps.last();
        let z = &self.back.heaps.last();
        let k = Kind::Op(16);
        buffer_arity(k);
        let out = choose |r| #[trigger] buffer_completion(k,seq![],h,z,u.stack,self.write.stack,
            u.fuel,self.write.fuel,r,Ok(()));
        let args = u.stack.subrange(s.len() as int,s.len() as int+2);
        assert(buffer_effect(k,seq![],h,z,args,out));
        assert(args[0] == l[0] && args[1] == u.stack.last());
        assert(out == Ok(None));
        assert(ext_equal(u.stack.take(s.len() as int),s));
        assert(self.back.active.vm.frame.pc == 18 && self.back.active.vm.stack == s);
    }
}

pub struct SelDigitsCall {
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub visits: Seq<SelDigitsVisit>,
    pub stop: RowPoint,
    pub last: SelDigitsHead,
    pub zero: ReplayState,
    pub exit: RowPoint,
    pub next: RowPoint,
}

impl SelDigitsCall {
    spec fn at(self, i: int) -> RowPoint {
        if i == self.visits.len() { self.stop } else { self.visits[i].start }
    }

    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, bit: usize) -> bool {
        let a = self.caller.active;
        let l = self.stop.active.slots;
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& self.caller.call(fs,self.entered) && self.entered.active.id == id
        &&& self.entered == self.at(0)
        &&& forall |i:int| 0 <= i < self.visits.len() ==>
            (#[trigger] self.visits[i]).steps(fs,id,bit,self.at(i+1))
        &&& self.last.steps(fs,id,self.stop,self.zero) && self.zero.frame.pc == 19
        &&& parse_local(fs,id,self.zero,self.exit.active.vm,l,self.exit.active.slots)
        &&& self.exit.active.id == id && self.exit.heaps == self.stop.heaps
        &&& self.exit.callers == self.stop.callers && self.exit.resume(fs,self.next)
    }

    proof fn extend_digits(h: ReplayHeap, b: ReplayHeap, z: ReplayHeap, d: int, digits: Seq<u64>, i: int)
        requires 0 < d < h.words().len(), d <= usize::MAX, 0 <= i < digits.len(),
            h.edited(&b,d as usize,h.words()[d]@ + digits.take(i)), h.grew(&b,i),
            b.edited(&z,d as usize,b.words()[d]@.push(digits[i])), b.grew(&z,1),
        ensures h.edited(&z,d as usize,h.words()[d]@ + digits.take(i+1)), h.grew(&z,i+1),
    {
        assert(ext_equal(h.words()[d]@ + digits.take(i+1),
            (h.words()[d]@ + digits.take(i)).push(digits[i])));
        assert forall |j:int| 0 <= j < h.words().len() && j != d implies
            #[trigger] z.words()[j] == h.words()[j] by {
            assert(b.words()[j] == h.words()[j]);
        }
    }

    #[verifier::spinoff_prover]
    proof fn prefix(self, fs: Seq<Function>, id: usize, bit: usize, n: nat)
        requires sel_digits_code(fs,id,bit), self.steps(fs,id,bit), n <= self.visits.len(),
            self.caller.heaps.len() > 0, self.caller.heaps.last().valid(),
            0 < self.entered.active.slots[0].value < self.caller.heaps.last().words().len(),
        ensures ({
            let a = self.entered.active;
            let l = a.slots;
            let p = self.at(n as int);
            let b = p.active;
            let m = b.slots;
            let h = self.caller.heaps.last();
            let z = p.heaps.last();
            let dst = l[0].value as int;
            let digits = sel_digits(l[1].value,l[2].value);
            &&& b.id == id && b.vm.frame.pc == 0 && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.stack == a.vm.stack
            &&& b.vm.fuel + 39*n == a.vm.fuel && p.callers == self.entered.callers
            &&& m.len() == 3 && m[0] == l[0] && m[1] == l[1] && m[2].value+n == l[2].value
            &&& p.heaps.len() == self.caller.heaps.len()+n && z.valid() && h.grew(&z,n as int)
            &&& h.edited(&z,dst as usize,h.words()[dst]@ + digits.take(n as int))
        }),
        decreases n,
    {
        reveal(SelDigitsCall::steps);
        let l = self.entered.active.slots;
        let d = l[0].value as int;
        let h = self.caller.heaps.last();
        let digits = sel_digits(l[1].value,l[2].value);
        if n == 0 {
            assert(ext_equal(h.words()[d]@ + digits.take(0),h.words()[d]@));
        } else {
            let i = (n-1) as nat;
            self.prefix(fs,id,bit,i);
            let v = self.visits[i as int];
            let p = self.at(n as int);
            assert(v.steps(fs,id,bit,p));
            assert(v.start == self.at(i as int));
            v.advance(fs,id,bit,p);
            let b = v.start.heaps.last();
            let z = p.heaps.last();
            assert(n <= digits.len());
            assert(z.words()[d]@ == b.words()[d]@.push(digits[i as int]));
            crate::buffer_rules::replay_limits();
            assert(d <= usize::MAX);
            Self::extend_digits(h,b,z,d,digits,i as int);
        }
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize, bit: usize)
        requires sel_digits_code(fs,id,bit), self.steps(fs,id,bit),
            self.caller.heaps.len() > 0, self.caller.heaps.last().valid(), ({
                let s = self.caller.active.vm.stack;
                0 < s[s.len()-3].value < self.caller.heaps.last().words().len()
            }),
        ensures ({
            let a = self.caller.active;
            let b = self.next.active;
            let s = a.vm.stack;
            let i = s.len()-3;
            let dst = s[i].value as int;
            let value = s[i+1].value;
            let width = s[i+2].value;
            let h = self.caller.heaps.last();
            let z = self.next.heaps.last();
            &&& s.len() >= 3 && a.vm.frame.base <= i && self.visits.len() == width
            &&& b.vm.stack == s.take(i).push(ReplayWord { value: 0, origin: None })
            &&& b.id == a.id && b.slots == a.slots && b.vm.frame.pc == a.vm.frame.pc+1
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.fuel + 12 + 39*width == a.vm.fuel && self.next.callers == self.caller.callers
            &&& self.next.heaps.len() == self.caller.heaps.len()+width && z.valid()
            &&& h.edited(&z,dst as usize,h.words()[dst]@ + sel_digits(value,width))
            &&& h.grew(&z,width as int)
        }),
    {
        reveal(SelDigitsCall::steps);
        let a = self.caller.active;
        let s = a.vm.stack;
        let i = s.len()-3;
        let l = self.entered.active.slots;
        assert(l[0] == s[i] && l[1] == s[i+1] && l[2] == s[i+2]);
        self.prefix(fs,id,bit,self.visits.len());
        assert(self.at(self.visits.len() as int) == self.stop);
        self.last.advance(fs,id,bit,self.stop,self.zero);
        assert(self.visits.len() == s[i+2].value);
        let digits = sel_digits(s[i+1].value,s[i+2].value);
        assert(ext_equal(digits.take(self.visits.len() as int),digits));
        assert(self.exit.active.vm.frame.pc == 20);
        assert(self.exit.active.vm.stack == s.take(i).push(arg(0)));
        assert(self.exit.callers.last() == a);
        assert(self.exit.callers.drop_last() == self.caller.callers);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> column_buffers_code(fs@,id),
))]
pub fn check_column_buffers(fs: &[Function], id: usize) -> bool {
    if id >= fs.len() { return false; }
    let c = &fs[id].code;
    if fs[id].args != 5 || fs[id].slots != 36 || c.len() <= 18 { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 6, id < fs.len(), c@ == fs@[id as int].code@, c.len() > 18,
            fs@[id as int].args == 5, fs@[id as int].slots == 36,
            forall |j:int| 0 <= j < i ==> #[trigger] column_alloc(c@,j),
        decreases 6-i,
    ))]
    while i < 6 {
        let slot = if i == 0 { 20 } else { 22+i };
        if !matches!(c[6+2*i].kind, Kind::Op(12))
            || !matches!(c[7+2*i].kind, Kind::Local(Local::Set(k)) if k == slot) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(column_alloc(c@,i as int)); }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn column_alloc(c: Seq<Instruction>, i: int) -> bool {
    let j = if i == 0 { 20int } else { 22+i };
    &&& c[6+2*i].kind == Kind::Op(12)
    &&& c[7+2*i].kind == Kind::Local(Local::Set(j as usize))
}

pub open spec fn column_buffers_code(fs: Seq<Function>, id: usize) -> bool {
    let f = fs[id as int];
    &&& id < fs.len() && f.args == 5 && f.slots == 36 && f.code@.len() > 18
    &&& forall |i:int| 0 <= i < 6 ==> #[trigger] column_alloc(f.code@,i)
}

/// A successful buf pushes the old handle count. The following Set
/// consumes that word, leaving the original caller prefix intact.
pub struct ColumnBuffers {
    pub start: RowPoint,
    pub points: Seq<RowPoint>,
    pub ready: Seq<ReplayState>,
    pub store: Seq<RowPoint>,
    pub next: RowPoint,
}

impl ColumnBuffers {
    #[verifier::opaque]
    pub open spec fn pair(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        let a = self.points[i];
        let b = self.store[i];
        let c = self.points[i+1];
        &&& a.moved(fs,seq![],b,self.ready[i])
        &&& parse_local(fs,id,b.active.vm,c.active.vm,b.active.slots,c.active.slots)
        &&& c.active.id == id && c.callers == b.callers && c.heaps == b.heaps
    }

    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        &&& self.points.len() == 7 && self.ready.len() == 6 && self.store.len() == 6
        &&& self.points[0] == self.start && self.points[6] == self.next
        &&& self.start.active.id == id && self.start.active.vm.frame.pc == 6
        &&& self.start.heaps.len() > 0 && self.start.heaps.last().valid()
        &&& forall |i:int| 0 <= i < 6 ==> #[trigger] self.pair(fs,id,i)
    }

    proof fn allocated(self, fs: Seq<Function>, id: usize, i: int)
        requires column_buffers_code(fs,id), self.steps(fs,id), 0 <= i < 6,
            ({
                let a = self.points[i];
                &&& a.active.id == id && a.active.vm.frame.pc == 6+2*i
                &&& a.active.slots.len() == 36 && a.active.vm.stack.len() == a.active.vm.frame.base
                &&& a.heaps.len() > 0 && a.heaps.last().valid()
            }),
        ensures ({
            let a = self.points[i];
            let b = self.points[i+1];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let j = if i == 0 { 20int } else { 22+i };
            &&& b.heaps == a.heaps.push(z) && z.valid() && h.added(&z,seq![])
            &&& b.active.slots == a.active.slots.update(j,arg(h.words().len() as u64))
            &&& b.active.id == id && b.callers == a.callers
            &&& b.active.vm.frame.pc == 8+2*i && b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel+3 == a.active.vm.fuel
        }),
    {
        reveal(ColumnBuffers::pair);
        assert(self.pair(fs,id,i));
        assert(column_alloc(fs[id as int].code@,i));
        let a = self.points[i];
        let v = a.active.vm;
        let w = self.ready[i];
        let m = self.store[i];
        let h = &a.heaps.last();
        assert(a.active.kind(fs) == Kind::Op(12));
        a.allocate_word(fs,seq![],m,w);
        assert(m.active.vm.stack == v.stack.push(arg(h.words().len() as u64)));
        assert(m.active.vm.frame.pc == 7+2*i);
        assert(self.points[i+1].active.vm.stack == v.stack);
    }

    proof fn prefix(self, fs: Seq<Function>, id: usize, i: nat)
        requires column_buffers_code(fs,id), self.steps(fs,id), i <= 6,
            self.start.active.slots.len() == 36,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start;
            let b = self.points[i as int];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let n = h.words().len() as int;
            &&& b.active.id == id && b.callers == a.callers && b.active.slots.len() == 36
            &&& b.active.vm.frame.pc == 6+2*i && b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel+3*i == a.active.vm.fuel
            &&& b.heaps.len() == a.heaps.len()+i && b.heaps.take(a.heaps.len() as int) == a.heaps
            &&& z.valid() && z.words().len() == n+i
            &&& z.active() == h.active() && z.high() == h.high() && z.used() == h.used()
            &&& forall |j:int| 0 <= j < n ==> #[trigger] z.words()[j] == h.words()[j]
            &&& forall |j:int| n <= j < n+i ==> (#[trigger] z.words()[j])@.len() == 0
            &&& forall |j:int| 0 <= j < 36 ==> #[trigger] b.active.slots[j] ==
                if j == 20 && i > 0 { arg(n as u64) }
                else if 23 <= j < 22+i { arg((n+j-22) as u64) } else { a.active.slots[j] }
        }),
        decreases i,
    {
        if i == 0 {
            assert(ext_equal(self.start.heaps.take(self.start.heaps.len() as int),self.start.heaps));
        } else {
            self.prefix(fs,id,(i-1) as nat);
            self.allocated(fs,id,i-1);
            let a = self.start;
            let prev = self.points[i-1];
            let b = self.points[i as int];
            let n = a.heaps.last().words().len() as int;
            let z = b.heaps.last();
            let h = prev.heaps.last();
            assert(ext_equal(b.heaps.take(a.heaps.len() as int),a.heaps));
            assert forall |j:int| 0 <= j < 36 implies #[trigger] b.active.slots[j] ==
                if j == 20 && i > 0 { arg(n as u64) }
                else if 23 <= j < 22+i { arg((n+j-22) as u64) } else { a.active.slots[j] } by {
                if i == 1 {} else { assert(23 <= 21+i < 28); }
            }
            assert forall |j:int| n <= j < n+i implies (#[trigger] z.words()[j])@.len() == 0 by {
                if j < h.words().len() { assert(z.words()[j] == h.words()[j]); }
            }
        }
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires column_buffers_code(fs,id), self.steps(fs,id),
            self.start.active.slots.len() == 36,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start;
            let b = self.next;
            let h = a.heaps.last();
            let z = b.heaps.last();
            let n = h.words().len() as int;
            let l = b.active.slots;
            &&& a.active.id == id && a.active.vm.frame.pc == 6 && a.heaps.len() > 0 && h.valid()
            &&& b.active.id == id && b.callers == a.callers && l.len() == 36
            &&& b.active.vm.frame.pc == 18 && b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel+18 == a.active.vm.fuel
            &&& b.heaps.len() == a.heaps.len()+6 && b.heaps.take(a.heaps.len() as int) == a.heaps
            &&& z.valid() && z.words().len() == n+6
            &&& z.active() == h.active() && z.high() == h.high() && z.used() == h.used()
            &&& forall |j:int| 0 <= j < n ==> #[trigger] z.words()[j] == h.words()[j]
            &&& forall |j:int| n <= j < n+6 ==> (#[trigger] z.words()[j])@.len() == 0
            &&& 0 < l[20].value < l[23].value < l[24].value < l[25].value < l[26].value
                < l[27].value < z.words().len()
            &&& l[20].value == n && l[20].origin.is_none()
            &&& forall |j:int| 23 <= j < 28 ==> (#[trigger] l[j]).value == n+j-22
                && l[j].origin.is_none()
            &&& forall |j:int| 0 <= j < 36 && j != 20 && !(23 <= j < 28) ==>
                #[trigger] l[j] == a.active.slots[j]
        }),
    {
        self.prefix(fs,id,6);
        let n = self.start.heaps.last().words().len() as int;
        crate::buffer_rules::replay_limits();
        assert(n+6 <= u64::MAX);
    }
}
}

// Arithmetic runs and their immediate consumers in sel_column_tables.
const COLUMN_OPS: [Kind;70] = {
    use Kind::{Local as L, Op, Call, If};
    use Local::{Get, Set, Push};
    [
        L(Get(3)), L(Push(3)), Op(6), L(Set(4)),
        L(Get(3)), L(Push(2)), Call(53), L(Set(5)),
        L(Get(3)), L(Push(1)), Call(53), L(Set(6)),
        L(Get(3)), L(Push(1)), Op(7), L(Set(7)),
        L(Get(5)), L(Get(6)), Op(9), L(Set(8)),
        L(Get(8)), L(Get(7)), Op(9), L(Set(9)), L(Get(4)), If(64),
        L(Get(5)), L(Push(1)), Op(9), L(Get(6)), Op(7),
        L(Get(8)), L(Push(1)), Op(9), L(Get(7)), Op(7), Op(8), L(Set(10)),
        L(Get(5)), L(Get(6)), Op(7), L(Get(8)), L(Get(7)), Op(7), Op(8), L(Set(10)),
        L(Get(12)), L(Get(9)),
        L(Get(13)), L(Get(14)), L(Get(9)), L(Push(2)), Op(2), L(Get(10)), Op(0), Op(14), Op(17),
        L(Get(0)), L(Get(12)), Op(16), L(Get(1)), L(Get(13)), Op(16),
        L(Get(2)), L(Get(9)), L(Push(1)), Op(5), L(Get(10)), Op(8), Op(16),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
spec fn column_pc(i: int) -> int {
    if i < 38 { i+23 } else if i < 46 { i+26 } else if i < 48 { i+42 }
    else { i+49 }
}

pub closed spec fn column_math_code(fs: Seq<Function>, id: usize) -> bool {
    let f = fs[id as int];
    &&& 53 < id < fs.len() && f.args == 3 && f.slots == 15 && f.code@.len() == 126
    &&& sel_bit_code(fs,53)
    &&& counted_loop(fs,id,16,119,3,16)
    &&& f.code@[124].kind == Kind::Local(Local::Push(0)) && f.code@[125].kind == Kind::Finish
    &&& forall |i:int| 0 <= i < 70 ==>
        (#[trigger] f.code@[column_pc(i)]).kind == COLUMN_OPS@[i]
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> column_math_code(fs@,id),
))]
pub fn check_column_math(fs: &[Function], id: usize) -> bool {
    if id <= 53 || id >= fs.len() || !check_sel_bit(fs,53) { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 3 || f.slots != 15 || c.len() != 126 { return false; }
    if !check_counted_loop(fs,id,16,119,3,16) || !matches!(c[124].kind, Kind::Local(Local::Push(0)))
        || !matches!(c[125].kind, Kind::Finish) { return false; }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 70, c.len() == 126, c@ == fs@[id as int].code@,
            forall |j:int| 0 <= j < i ==>
                (#[trigger] c@[column_pc(j)]).kind == COLUMN_OPS@[j],
        decreases 70-i,
    ))]
    while i < 70 {
        let p = if i < 38 { i+23 } else if i < 46 { i+26 } else if i < 48 { i+42 }
            else { i+49 };
        if !same_div_op(c[p].kind,COLUMN_OPS[i]) { return false; }
        i += 1;
    }
    true
}

const COLUMN_ARGS: [&[u8;17];4] = [
    b" ok bad bad bad )", b" bad ok bad bad )", b" bad bad ok bad )", b" bad bad bad ok )",
];

const SUB_TEXT: &[u8;6] = b" ( sub";
const ADD_TEXT: &[u8;6] = b" ( add";
const SUM_TEXT: &[u8;6] = b" ( sum";
const ZERO_PAIR: &[u8;9] = b" ok bad )";
const ONE_PAIR: &[u8;9] = b" bad ok )";

const COLUMN_STRINGS: [Kind;21] = {
    use Kind::{Local as L, Call, Op, Else, End};
    use Local::{Get, Set, Push};
    [
        L(Set(13)), Else(75), L(Set(13)), End(None),
        L(Get(11)), L(Push(0)), Op(18), L(Get(11)), L(Get(3)), L(Push(3)), Call(56), Op(22),
        L(Set(12)), L(Get(12)), L(Get(11)), Op(17),
        Call(55), Op(22), L(Get(13)), L(Get(11)), Op(17),
    ]
};

const SEL_PAIR: [Kind;11] = {
    use Kind::{Local as L, Op, If, Else, End};
    use Local::{Get, Push};
    [L(Get(1)), If(6), L(Get(0)), L(Get(3)), Op(17), Else(10),
     L(Get(0)), L(Get(2)), Op(17), End(None), L(Push(0))]
};

#[cfg(verus_keep_ghost)]
verus! {
spec fn column_text(k: Kind, bytes: Seq<u8>, want: Seq<u8>) -> bool {
    match k {
        Kind::Text { start, end } => start <= end <= bytes.len()
            && bytes.subrange(start as int,end as int) == want,
        _ => false,
    }
}

spec fn column_arg(c: Seq<Instruction>, bytes: Seq<u8>, i: int) -> bool {
    let p = 2+3*i;
    &&& c[p].kind == Kind::Local(Local::Get(14))
    &&& c[p+2].kind == Kind::Op(16)
    &&& column_text(c[p+1].kind,bytes,COLUMN_ARGS@[i]@)
}

spec fn string_pc(i: int) -> int {
    if i < 2 { i+62 } else if i < 12 { i+71 } else if i < 16 { i+72 } else { i+76 }
}

#[verifier::opaque]
spec fn column_strings(fs: Seq<Function>, id: usize, bytes: Seq<u8>) -> bool {
    let c = fs[id as int].code@;
    let pair = fs[55];
    &&& 56 < id < fs.len() && c.len() == 126 && sel_digits_code(fs,56,53)
    &&& pair.slots == 4 && pair.args == 4 && pair.code@.len() == 12
    &&& pair.code@[11].kind == Kind::Finish
    &&& forall |j:int| 0 <= j < 11 ==> (#[trigger] pair.code@[j]).kind == SEL_PAIR@[j]
    &&& forall |i:int| 0 <= i < 21 ==> (#[trigger] c[string_pc(i)]).kind == COLUMN_STRINGS@[i]
    &&& column_text(c[61].kind,bytes,SUB_TEXT@) && column_text(c[72].kind,bytes,ADD_TEXT@)
    &&& column_text(c[83].kind,bytes,SUM_TEXT@) && column_text(c[90].kind,bytes,ZERO_PAIR@)
    &&& column_text(c[91].kind,bytes,ONE_PAIR@)
}

pub closed spec fn column_call_code(fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>) -> bool {
    let c = fs[parent as int].code@;
    let d = fs[id as int].code@;
    &&& column_buffers_code(fs,parent) && column_math_code(fs,id) && id < parent && c.len() > 23
    &&& column_strings(fs,id,bytes)
    &&& c[18].kind == Kind::Local(Local::Get(25)) && c[19].kind == Kind::Local(Local::Get(26))
    &&& c[20].kind == Kind::Local(Local::Get(27)) && c[21].kind == Kind::Call(id)
    &&& c[22].kind == Kind::Op(22)
    &&& d[0].kind == Kind::Op(12) && d[1].kind == Kind::Local(Local::Set(14))
    &&& d[14].kind == Kind::Op(12) && d[15].kind == Kind::Local(Local::Set(11))
    &&& forall |i:int| 0 <= i < 4 ==> #[trigger] column_arg(d,bytes,i)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> column_text(k,bytes@,want@),
))]
fn check_column_text<const N: usize>(k: Kind, bytes: &[u8], want: &[u8;N]) -> bool {
    let Kind::Text { start, end } = k else { return false; };
    if end > bytes.len() || start > end || end-start != N { return false; }
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= N, start+N == end, end <= bytes.len(),
            forall |t:int| 0 <= t < j ==> #[trigger] bytes@[start+t] == want@[t],
        decreases N-j,
    ))]
    while j < N {
        if bytes[start+j] != want[j] { return false; }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = bytes@.subrange(start as int,end as int);
        assert forall |t:int| 0 <= t < N implies #[trigger] s[t] == want@[t] by {
            assert(bytes@[start+t] == want@[t]);
        }
        assert(ext_equal(s,want@));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> column_strings(fs@,id,bytes@),
))]
fn check_column_strings(fs: &[Function], id: usize, bytes: &[u8]) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(column_strings); }
    if id <= 56 || id >= fs.len() || !check_sel_digits(fs,56,53) { return false; }
    let c = &fs[id].code;
    let pair = &fs[55];
    if c.len() != 126 || pair.slots != 4 || pair.args != 4 || pair.code.len() != 12
        || !matches!(pair.code[11].kind,Kind::Finish) { return false; }
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= 11, pair.code.len() == 12,
            forall |t:int| 0 <= t < j ==> (#[trigger] pair.code@[t]).kind == SEL_PAIR@[t],
        decreases 11-j,
    ))]
    while j < 11 {
        if !same_div_op(pair.code[j].kind,SEL_PAIR[j]) { return false; }
        j += 1;
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 21, c.len() == 126,
            forall |t:int| 0 <= t < i ==> (#[trigger] c@[string_pc(t)]).kind == COLUMN_STRINGS@[t],
        decreases 21-i,
    ))]
    while i < 21 {
        let p = if i < 2 { i+62 } else if i < 12 { i+71 } else if i < 16 { i+72 } else { i+76 };
        if !same_div_op(c[p].kind,COLUMN_STRINGS[i]) { return false; }
        i += 1;
    }
    check_column_text(c[61].kind,bytes,SUB_TEXT) && check_column_text(c[72].kind,bytes,ADD_TEXT)
        && check_column_text(c[83].kind,bytes,SUM_TEXT) && check_column_text(c[90].kind,bytes,ZERO_PAIR)
        && check_column_text(c[91].kind,bytes,ONE_PAIR)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> column_call_code(fs@,parent,id,bytes@),
))]
pub fn check_column_call(fs: &[Function], parent: usize, id: usize, bytes: &[u8]) -> bool {
    use Local::{Get, Set};
    if id >= parent || parent >= fs.len() || !check_column_buffers(fs,parent)
        || !check_column_math(fs,id) || !check_column_strings(fs,id,bytes) { return false; }
    let c = &fs[parent].code;
    let d = &fs[id].code;
    if c.len() <= 23 || !matches!(c[18].kind,Kind::Local(Get(25)))
        || !matches!(c[19].kind,Kind::Local(Get(26))) || !matches!(c[20].kind,Kind::Local(Get(27)))
        || !matches!(c[21].kind,Kind::Call(k) if k == id) || !matches!(c[22].kind,Kind::Op(22))
        || !matches!(d[0].kind,Kind::Op(12)) || !matches!(d[1].kind,Kind::Local(Set(14)))
        || !matches!(d[14].kind,Kind::Op(12)) || !matches!(d[15].kind,Kind::Local(Set(11))) {
        return false;
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 4, id < fs.len(), d.len() == 126, d@ == fs@[id as int].code@,
            forall |j:int| 0 <= j < i ==> #[trigger] column_arg(d@,bytes@,j),
        decreases 4-i,
    ))]
    while i < 4 {
        let p = 2+3*i;
        if !matches!(d[p].kind,Kind::Local(Get(14))) || !matches!(d[p+2].kind,Kind::Op(16)) {
            return false;
        }
        if !check_column_text(d[p+1].kind,bytes,COLUMN_ARGS[i]) { return false; }
        #[cfg(verus_keep_ghost)]
        proof! { assert(column_arg(d@,bytes@,i as int)); }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn column_total(i: u64) -> int {
    let a = ((i/4)%2) as int;
    let b = ((i/2)%2) as int;
    let c = (i%2) as int;
    if i < 8 { a+b+c } else { a-b-c }
}

pub open spec fn column_bit(i: u64) -> u64 {
    (column_total(i)%2) as u64
}

pub open spec fn column_next(i: u64) -> u64 {
    (column_total(i) < 0 || column_total(i) >= 2) as u64
}

pub open spec fn column_index(i: u64) -> u64 {
    (2*column_bit(i)+column_next(i)) as u64
}

proof fn column_truth(i: u64)
    requires i < 16,
    ensures ({
        let a = (i >> 2u64) & 1u64;
        let b = (i >> 1u64) & 1u64;
        let c = i & 1u64;
        let parity = a ^ b;
        let carry = (a & b) | (parity & c);
        let borrow = ((a ^ 1u64) & b) | ((parity ^ 1u64) & c);
        let bit = column_bit(i);
        let next = column_next(i);
        &&& i >> 3u64 == (i >= 8) as u64 && a == (i/4)%2 && b == (i/2)%2 && c == i%2
        &&& bit == parity ^ c && next == if i < 8 {carry} else {borrow}
        &&& bit < 2 && next < 2 && column_index(i) < 4
        &&& column_index(i) == (bit << 1u64) | next
    }),
{
    let a = (i >> 2u64) & 1u64;
    let b = (i >> 1u64) & 1u64;
    let c = i & 1u64;
    let p = a ^ b;
    let bit = p ^ c;
    let carry = (a & b) | (p & c);
    let borrow = ((a ^ 1u64) & b) | ((p ^ 1u64) & c);
    assert(i >> 3u64 == (i >= 8) as u64 && a == (i/4)%2 && b == (i/2)%2 && c == i%2
        && a < 2 && b < 2 && c < 2) by(bit_vector)
        requires i < 16, a == (i >> 2u64) & 1u64, b == (i >> 1u64) & 1u64, c == i & 1u64;
    assert(bit < 2 && carry < 2 && borrow < 2
        && a.wrapping_add(b).wrapping_add(c) == bit.wrapping_add(carry.wrapping_mul(2))
        && a.wrapping_add(borrow.wrapping_mul(2)) == b.wrapping_add(c).wrapping_add(bit))
        by(bit_vector)
        requires a < 2, b < 2, c < 2, bit == a ^ b ^ c,
            carry == (a & b) | ((a ^ b) & c),
            borrow == ((a ^ 1u64) & b) | ((a ^ b ^ 1u64) & c);
    assert(a+b+c == bit+2*carry && a+2*borrow == b+c+bit);
    let next = if i < 8 {carry} else {borrow};
    assert(bit == column_bit(i) && next == column_next(i));
    assert(((bit << 1u64) | next) == bit.wrapping_mul(2).wrapping_add(next))
        by(bit_vector) requires bit < 2, next < 2;
}

impl RowPoint {
    proof fn table_push(self, fs: Seq<Function>, b: RowPoint, ready: ReplayState)
        requires self.moved(fs,seq![],b,ready),
            self.active.id < fs.len(),
            self.active.vm.frame.pc+1 < fs[self.active.id as int].code@.len(),
            self.active.kind(fs) == Kind::Op(16),
            self.active.vm.stack.len() == self.active.vm.frame.base+2,
            self.heaps.len() > 0 && self.heaps.last().valid(),
        ensures ({
            let a = self.active;
            let u = a.vm;
            let v = b.active.vm;
            let h = self.heaps.last();
            let z = b.heaps.last();
            let n = u.frame.base as int;
            let dst = u.stack[n].value as int;
            &&& b.heaps == self.heaps.push(z) && z.valid() && 0 < dst < h.words().len()
            &&& h.edited(&z,dst as usize,h.words()[dst]@.push(u.stack.last().value))
            &&& h.grew(&z,1)
            &&& b.callers == self.callers && b.active.id == a.id && b.active.slots == a.slots
            &&& v.frame.pc == u.frame.pc+1 && v.frame.depth == u.frame.depth
            &&& v.frame.base == n && v.stack == u.stack.take(n) && v.fuel+3 == u.fuel
        }),
    {
        let h = &self.heaps.last();
        let z = &b.heaps.last();
        let u = self.active.vm;
        let n = u.frame.base as int;
        let k = Kind::Op(16);
        buffer_arity(k);
        let out = choose |r| #[trigger] buffer_completion(k,seq![],h,z,u.stack,ready.stack,
            u.fuel,ready.fuel,r,Ok(()));
        let args = u.stack.subrange(n,n+2);
        assert(buffer_effect(k,seq![],h,z,args,out));
        assert(args[0] == u.stack[n] && args[1] == u.stack.last());
        assert(out == Ok(None));
    }
}

impl RowPoint {
    /// Both buf and a source string allocate one fresh handle. Compute
    /// the contents from the instruction's byte range before using it.
    proof fn allocate_word(self, fs: Seq<Function>, bytes: Seq<u8>, b: RowPoint, ready: ReplayState)
        requires self.moved(fs,bytes,b,ready), self.active.id < fs.len(),
            self.active.vm.frame.pc+1 < fs[self.active.id as int].code@.len(),
            matches!(self.active.kind(fs),Kind::Op(12) | Kind::Text { .. }),
            self.heaps.len() > 0, self.heaps.last().valid(),
        ensures ({
            let h = self.heaps.last();
            let z = b.heaps.last();
            let v = self.active.vm;
            let w = b.active.vm;
            &&& b.active.id == self.active.id && b.callers == self.callers
            &&& b.active.slots == self.active.slots && w.frame.base == v.frame.base
            &&& w.frame.depth == v.frame.depth && w.frame.pc == v.frame.pc+1
            &&& w.stack == v.stack.push(arg(h.words().len() as u64))
            &&& b.heaps == self.heaps.push(z) && z.valid()
            &&& match self.active.kind(fs) {
                Kind::Text { start, end } => start <= end <= bytes.len() && w.fuel+1 == v.fuel
                    && h.added(&z,Seq::new((end-start) as nat,|i:int| bytes[start+i] as u64)),
                _ => h.added(&z,seq![]) && w.fuel+2 == v.fuel,
            }
        }),
    {
        let h = &self.heaps.last();
        let z = &b.heaps.last();
        let v = self.active.vm;
        let k = self.active.kind(fs);
        buffer_arity(k);
        let r = choose |r| #[trigger] buffer_completion(k,bytes,h,z,v.stack,ready.stack,
            v.fuel,ready.fuel,r,Ok(()));
        assert(r.is_ok());
        match k {
            Kind::Text { start, end } => {
                assert(start <= end <= bytes.len());
                let s = bytes.subrange(start as int,end as int);
                let issued = choose |a| #[trigger] crate::procedure::issued(a) == r
                    && h.allocate_effect(z,s,a);
                assert(issued.is_ok());
                assert(ext_equal(Seq::new(s.len(),|i:int| s[i] as u64),
                    Seq::new((end-start) as nat,|i:int| bytes[start+i] as u64)));
            }
            _ => {
                let issued = choose |a| #[trigger] crate::procedure::issued(a) == r
                    && h.allocate_effect(z,seq![],a);
                assert(issued.is_ok());
                assert(ext_equal(z.words()[h.words().len() as int]@,Seq::<u64>::empty()));
            }
        }
        assert(r == returned(h.words().len() as u64));
        assert(ext_equal(v.stack.take(v.stack.len() as int),v.stack));
    }
}

pub struct ColumnMath {
    pub start: RowPoint,
    pub at: Seq<RowPoint>,
    pub bits: Seq<SelBitCall>,
    pub append: BoardCat,
    pub next: RowPoint,
}

impl ColumnMath {
    spec fn sub(self) -> bool { self.at[48].active.vm.stack.last().value != 0 }

    spec fn dest(self, p: int) -> int {
        if p == 48 && !self.sub() { 64int } else { p+1 }
    }

    #[verifier::opaque]
    spec fn edge(self, fs: Seq<Function>, id: usize, p: int) -> bool {
        let a = self.at[p];
        let b = self.at[self.dest(p)];
        let x = a.active;
        let y = b.active;
        &&& x.id == id && y.id == id && a.heaps == b.heaps && a.callers == b.callers
        &&& match fs[id as int].code@[x.vm.frame.pc as int].kind {
            Kind::Local(_) => parse_local(fs,id,x.vm,y.vm,x.slots,y.slots),
            Kind::Op(n) => n < 12 && x.slots == y.slots && blank_op(fs,id,x.vm,y.vm),
            Kind::Call(53) => {
                let call = self.bits[if p == 29 {0int} else {1int}];
                call.caller == a && call.next == b && call.steps(fs,53)
            },
            Kind::If(_) => x.slots == y.slots
                && step_result::<()>(fs,id as int,x.vm,y.vm,Ok(ReplayProgress::Moved)),
            _ => false,
        }
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        &&& self.at.len() >= 73 && self.bits.len() == 2 && self.at[23] == self.start
        &&& self.next == self.at[if self.sub() {61int} else {72int}]
        &&& forall |p:int| 23 <= p <= 48 || (self.sub() && 49 <= p <= 60)
            || (!self.sub() && 64 <= p <= 71) ==> #[trigger] self.edge(fs,id,p)
    }

    proof fn one(self, fs: Seq<Function>, id: usize, i: int)
        requires column_math_code(fs,id), 0 <= i < 70, self.edge(fs,id,column_pc(i)),
            self.at[column_pc(i)].active.vm.frame.pc == column_pc(i),
        ensures ({
            let p = column_pc(i);
            let a = self.at[p];
            let b = self.at[self.dest(p)];
            let x = a.active;
            let y = b.active;
            let s = x.vm.stack;
            let t = y.vm.stack;
            let z = t.last();
            &&& b.heaps == a.heaps && b.callers == a.callers && y.id == id
            &&& y.vm.frame.pc == self.dest(p) && y.vm.frame.base == x.vm.frame.base
            &&& y.vm.frame.depth == x.vm.frame.depth
            &&& !(COLUMN_OPS@[i] is Local) ==> x.slots == y.slots
            &&& match COLUMN_OPS@[i] {
                Kind::Local(op) => y.vm.fuel+1 == x.vm.fuel
                    && t == crate::control::local_stack(op,s,x.slots)
                    && y.slots == crate::control::local_slots(op,s,x.slots),
                Kind::If(_) => t == s.drop_last() && y.vm.fuel+1 == x.vm.fuel,
                Kind::Op(op) => t == s.drop_last().drop_last().push(z) && z.origin.is_some()
                    && y.vm.fuel+4 == x.vm.fuel
                    && crate::audit_rules::word_result(op,s[s.len()-2].value,s.last().value,z.value),
                Kind::Call(53) => t == s.drop_last().drop_last().push(z) && y.vm.fuel+13 == x.vm.fuel
                    && z.value == if s.last().value < 64 {
                        (s[s.len()-2].value >> s.last().value) & 1u64
                    } else { 0u64 },
                _ => false,
            }
        }),
    {
        reveal(ColumnMath::edge);
        let p = column_pc(i);
        assert(fs[id as int].code@[column_pc(i)].kind == COLUMN_OPS@[i]);
        let a = self.at[p].active;
        let b = self.at[self.dest(p)].active;
        let s = a.vm.stack;
        if p != 48 {
            assert(!(COLUMN_OPS@[i] is If)) by {
                assert(i != 25);
            }
        }
        match COLUMN_OPS@[i] {
            Kind::Call(53) => {
                self.bits[if p == 29 {0int} else {1int}].advance(fs,53);
                assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last()));
            },
            Kind::Op(n) => {
                reveal(blank_op);
                crate::audit_rules::numeric_row(n);
                blank_prefix(n,a.vm,b.vm);
                assert(ext_equal(s.take(s.len()-2),s.drop_last().drop_last()));
            },
            _ => {},
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
impl ColumnMath {
    proof fn inputs(self, fs: Seq<Function>, id: usize)
        requires column_math_code(fs,id), self.steps(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 23, self.start.active.slots.len() == 15,
            self.start.active.slots[3].value < 16,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start.active;
            let b = self.at[39].active;
            let l = a.slots;
            let m = b.slots;
            let i = l[3].value;
            &&& b.id == id && b.vm.frame.pc == 39
            &&& b.vm.stack == a.vm.stack && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && self.start.callers == self.at[39].callers
            &&& self.at[39].heaps == self.start.heaps && m.len() == 15
            &&& m == l.update(4,m[4]).update(5,m[5]).update(6,m[6]).update(7,m[7])
            &&& m[3] == l[3] && m[4].value == (i >= 8) as u64
            &&& m[5].value == (i/4)%2 && m[6].value == (i/2)%2 && m[7].value == i%2
            &&& b.vm.fuel + 46 == a.vm.fuel
        }),
    {
        let i = self.start.active.slots[3].value;
        column_truth(i);
        self.one(fs,id,0);
        self.one(fs,id,1);
        self.one(fs,id,2);
        self.one(fs,id,3);
        self.one(fs,id,4);
        self.one(fs,id,5);
        self.one(fs,id,6);
        self.one(fs,id,7);
        self.one(fs,id,8);
        self.one(fs,id,9);
        self.one(fs,id,10);
        self.one(fs,id,11);
        self.one(fs,id,12);
        self.one(fs,id,13);
        self.one(fs,id,14);
        self.one(fs,id,15);
    }

    proof fn parity(self, fs: Seq<Function>, id: usize)
        requires column_math_code(fs,id), self.steps(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 23, self.start.active.slots.len() == 15,
            self.start.active.slots[3].value < 16,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start.active;
            let b = self.at[48].active;
            let l = a.slots;
            let m = b.slots;
            let i = l[3].value;
            &&& b.id == id && b.vm.frame.pc == 48 && self.sub() == (i >= 8)
            &&& b.vm.stack == a.vm.stack.push(m[4]) && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && self.start.callers == self.at[48].callers
            &&& self.at[48].heaps == self.start.heaps && m.len() == 15
            &&& m == l.update(4,m[4]).update(5,m[5]).update(6,m[6]).update(7,m[7])
                .update(8,m[8]).update(9,m[9])
            &&& m[3] == l[3] && m[4].value == (i >= 8) as u64
            &&& m[5].value == (i/4)%2 && m[6].value == (i/2)%2 && m[7].value == i%2
            &&& m[8].value == m[5].value ^ m[6].value && m[9].value == column_bit(i)
            &&& m[9].origin.is_some() && b.vm.fuel + 61 == a.vm.fuel
        }),
    {
        let i = self.start.active.slots[3].value;
        column_truth(i);
        self.inputs(fs,id);
        self.one(fs,id,16);
        self.one(fs,id,17);
        self.one(fs,id,18);
        self.one(fs,id,19);
        self.one(fs,id,20);
        self.one(fs,id,21);
        self.one(fs,id,22);
        self.one(fs,id,23);
        self.one(fs,id,24);
    }

    pub proof fn advance(self, fs: Seq<Function>, id: usize)
        requires column_math_code(fs,id), self.steps(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 23, self.start.active.slots.len() == 15,
            self.start.active.slots[3].value < 16,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let l = a.slots;
            let m = b.slots;
            let i = l[3].value;
            &&& b.id == id && b.vm.frame.pc == if i < 8 {72int} else {61int}
            &&& (self.at[48].active.vm.stack.last().value != 0) == (i >= 8)
            &&& b.vm.stack == a.vm.stack && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.frame.base == a.vm.frame.base && self.start.callers == self.next.callers
            &&& self.next.heaps == self.start.heaps && m.len() == 15
            &&& m == l.update(4,m[4]).update(5,m[5]).update(6,m[6]).update(7,m[7])
                .update(8,m[8]).update(9,m[9]).update(10,m[10])
            &&& m[3] == l[3] && m[4].value == (i >= 8) as u64
            &&& m[5].value == (i/4)%2 && m[6].value == (i/2)%2 && m[7].value == i%2
            &&& m[8].value == m[5].value ^ m[6].value && m[9].value == column_bit(i)
            &&& m[10].value == column_next(i) && m[9].origin.is_some() && m[10].origin.is_some()
            &&& column_bit(i) < 2 && column_next(i) < 2 && column_index(i) < 4
            &&& b.vm.fuel + (if i < 8 {79int} else {89int}) == a.vm.fuel
        }),
    {
        let i = self.start.active.slots[3].value;
        column_truth(i);
        self.parity(fs,id);
        self.one(fs,id,25);
        assert(self.sub() == (i >= 8));
        assert(self.at[48].active.slots[9].value == column_bit(i));
        if self.sub() {
            self.one(fs,id,26);
            self.one(fs,id,27);
            self.one(fs,id,28);
            self.one(fs,id,29);
            self.one(fs,id,30);
            self.one(fs,id,31);
            self.one(fs,id,32);
            self.one(fs,id,33);
            self.one(fs,id,34);
            self.one(fs,id,35);
            self.one(fs,id,36);
            self.one(fs,id,37);
        } else {
            self.one(fs,id,38);
            self.one(fs,id,39);
            self.one(fs,id,40);
            self.one(fs,id,41);
            self.one(fs,id,42);
            self.one(fs,id,43);
            self.one(fs,id,44);
            self.one(fs,id,45);
        }
        assert(self.next.active.slots[10].value == column_next(i));
    }

    // Record only VM edges here. The read states are derived in execution order.
    pub closed spec fn writes(self, fs: Seq<Function>, id: usize) -> bool {
        &&& self.at.len() >= 119
        &&& self.append.start == self.at[104] && self.append.cat == self.at[105]
        &&& self.append.next == self.at[106] && self.append.steps(fs,id)
        &&& self.edge(fs,id,106) && self.edge(fs,id,107)
        &&& self.edge(fs,id,109) && self.edge(fs,id,110)
        &&& forall |p:int| 88 <= p <= 89 || 97 <= p <= 103 || 112 <= p <= 117
            ==> #[trigger] self.edge(fs,id,p)
    }

    spec fn ready(self, id: usize, p: int) -> bool {
        let a = self.at[p].active;
        let l = a.slots;
        let m = self.next.active.slots;
        &&& a.id == id && a.vm.frame.pc == p && a.vm.stack.len() == a.vm.frame.base
        &&& l.len() == 15 && l[2] == m[2] && l[9] == m[9] && l[10] == m[10] && l[14] == m[14]
    }

    pub closed spec fn uses(self, fs: Seq<Function>, id: usize) -> bool {
        self.writes(fs,id) && self.ready(id,88) && self.ready(id,97)
    }

    pub proof fn consume(self, fs: Seq<Function>, id: usize)
        requires column_math_code(fs,id), self.steps(fs,id), self.uses(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 23, self.start.active.slots.len() == 15,
            self.start.active.slots[3].value < 16,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let i = self.start.active.slots[3].value;
            let m = self.next.active.slots;
            let w = self.at[90].active;
            let r = self.at[104].active;
            let a = self.at[88].active;
            let b = self.at[97].active;
            &&& w.id == id && w.vm.frame.pc == 90 && w.slots == a.slots
            &&& w.vm.stack == a.vm.stack.push(a.slots[12]).push(m[9])
            &&& w.vm.stack.last().value == column_bit(i)
            &&& r.id == id && r.vm.frame.pc == 104 && r.kind(fs) == Kind::Op(14)
            &&& r.vm.stack == b.vm.stack.push(b.slots[13]).push(m[14]).push(r.vm.stack.last())
            &&& r.vm.stack.last().value == column_index(i) && r.vm.stack.last().origin.is_some()
            &&& r.slots == b.slots && r.vm.frame.base == b.vm.frame.base
            &&& r.vm.frame.depth == b.vm.frame.depth && r.vm.fuel+13 == b.vm.fuel
            &&& self.at[104].heaps == self.at[97].heaps
            &&& self.at[104].callers == self.at[97].callers
            &&& column_index(i) < 4
        }),
    {
        self.advance(fs,id);
        let i = self.start.active.slots[3].value;
        column_truth(i);
        assert(self.at[88].active.vm.frame.pc == 88);
        self.one(fs,id,46);
        self.one(fs,id,47);
        assert(self.at[97].active.vm.frame.pc == 97);
        self.one(fs,id,48);
        self.one(fs,id,49);
        self.one(fs,id,50);
        assert(self.at[100].active.vm.stack.last().value == column_bit(i));
        self.one(fs,id,51);
        self.one(fs,id,52);
        assert(self.at[102].active.vm.stack.last().value == column_bit(i)*2);
        self.one(fs,id,53);
        assert(self.at[103].active.vm.stack.last().value == column_next(i));
        self.one(fs,id,54);
        assert(self.at[104].active.vm.stack.last().value == column_index(i));
        assert(fs[id as int].code@[column_pc(55)].kind == Kind::Op(14));
    }

    proof fn flag(self, fs: Seq<Function>, id: usize)
        requires column_math_code(fs,id), self.steps(fs,id), self.uses(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 23, self.start.active.slots.len() == 15,
            self.start.active.slots[3].value < 16,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            self.ready(id,112),
        ensures ({
            let i = self.start.active.slots[3].value;
            let m = self.next.active.slots;
            let f = self.at[118].active;
            let c = self.at[112].active;
            &&& f.id == id && f.vm.frame.pc == 118 && f.kind(fs) == Kind::Op(16)
            &&& f.slots == c.slots && f.vm.frame.base == c.vm.frame.base
            &&& f.vm.frame.depth == c.vm.frame.depth && f.vm.fuel+12 == c.vm.fuel
            &&& self.at[118].heaps == self.at[112].heaps
            &&& self.at[118].callers == self.at[112].callers
            &&& f.vm.stack == c.vm.stack.push(m[2]).push(f.vm.stack.last())
            &&& f.vm.stack.last().value == column_index(i) && f.vm.stack.last().origin.is_some()
            &&& column_index(i) < 4
        }),
    {
        self.advance(fs,id);
        let i = self.start.active.slots[3].value;
        column_truth(i);
        assert(self.at[112].active.vm.frame.pc == 112);
        self.one(fs,id,63);
        self.one(fs,id,64);
        self.one(fs,id,65);
        self.one(fs,id,66);
        self.one(fs,id,67);
        self.one(fs,id,68);
        assert(fs[id as int].code@[column_pc(69)].kind == Kind::Op(16));
    }

    // The arithmetic index selects one string. The following get and cat
    // must read that string and extend the sound buffer, in that order.
    pub proof fn append_sound(self, fs: Seq<Function>, id: usize)
        requires column_math_code(fs,id), self.steps(fs,id), self.uses(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 23, self.start.active.slots.len() == 15,
            self.start.active.slots[3].value < 16,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
        ensures ({
            let a = self.at[97];
            let b = self.at[106];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let dst = a.active.slots[13].value as int;
            let tab = self.next.active.slots[14].value as int;
            let k = column_index(self.start.active.slots[3].value) as int;
            let src = h.words()[tab]@[k] as int;
            &&& a.heaps.len() > 0 && h.valid() && z.valid()
            &&& 0 < dst < h.words().len() && 0 < tab < h.words().len()
            &&& k < 4 && k < h.words()[tab]@.len() && 0 < src < h.words().len()
            &&& b.heaps == a.heaps.push(h).push(z)
            &&& h.edited(&z,dst as usize,h.words()[dst]@ + h.words()[src]@)
            &&& h.grew(&z,h.words()[src]@.len() as int)
            &&& b.active.id == id && b.active.vm.frame.pc == 106
            &&& b.active.slots == a.active.slots && b.callers == a.callers
            &&& b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel+20 == a.active.vm.fuel
        }),
    {
        self.consume(fs,id);
        let a = self.at[97].active;
        let v = self.at[104].active.vm;
        let n = a.vm.frame.base as int;
        assert(a.vm.stack.len() == n);
        assert(fs[id as int].code@[column_pc(55)].kind == Kind::Op(14));
        assert(fs[id as int].code@[column_pc(56)].kind == Kind::Op(17));
        self.append.advance(fs,id);
        assert(v.stack[n] == a.slots[13] && v.stack[n+1] == self.next.active.slots[14]);
        assert(v.stack[n+2] == v.stack.last());
        assert(ext_equal(v.stack.take(n),a.vm.stack));
    }

    proof fn publish_addresses(self, fs: Seq<Function>, id: usize, sums: ReplayState, pairs: ReplayState)
        requires column_math_code(fs,id), self.uses(fs,id),
            self.at[106].active.id == id, self.at[106].active.vm.frame.pc == 106,
            self.at[106].active.slots.len() == 15, self.at[106].heaps.len() > 0,
            self.at[106].heaps.last().valid(),
            self.at[106].active.vm.stack.len() == self.at[106].active.vm.frame.base,
            self.at[108].moved(fs,seq![],self.at[109],sums),
            self.at[111].moved(fs,seq![],self.at[112],pairs),
        ensures ({
            let a = self.at[106];
            let b = self.at[112];
            let l = a.active.slots;
            let h = a.heaps.last();
            let x = self.at[109].heaps.last();
            let y = b.heaps.last();
            let t = l[0].value as int;
            let u = l[1].value as int;
            &&& init_frame(a,b,112,10) && b.active.slots == l && b.heaps == a.heaps.push(x).push(y)
            &&& x.valid() && 0 < t < h.words().len() && 0 < u < x.words().len()
            &&& h.edited(&x,t as usize,h.words()[t]@.push(l[12].value)) && h.grew(&x,1)
            &&& x.edited(&y,u as usize,x.words()[u]@.push(l[13].value)) && x.grew(&y,1)
        }),
    {
        let a = self.at[106].active;
        let n = a.vm.frame.base as int;
        let s = a.vm.stack;
        let l = a.slots;
        self.one(fs,id,57);
        self.one(fs,id,58);
        assert(fs[id as int].code@[column_pc(59)].kind == Kind::Op(16));
        let first = self.at[108].active.vm.stack;
        assert(first[n] == l[0] && first.last() == l[12]);
        assert(ext_equal(first.take(n),s));
        self.at[108].table_push(fs,self.at[109],sums);
        self.one(fs,id,60);
        self.one(fs,id,61);
        assert(fs[id as int].code@[column_pc(62)].kind == Kind::Op(16));
        let second = self.at[111].active.vm.stack;
        assert(second[n] == l[1] && second.last() == l[13]);
        assert(ext_equal(second.take(n),s));
        self.at[111].table_push(fs,self.at[112],pairs);
    }

    // The three pushes are ordered. Each edit refers to the heap produced
    // by the preceding one, without assuming the table handles are distinct.
    pub proof fn publish(self, fs: Seq<Function>, id: usize,
        sums: ReplayState, pairs: ReplayState, flags: ReplayState)
        requires column_math_code(fs,id), self.steps(fs,id), self.uses(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 23, self.start.active.slots.len() == 15,
            self.start.active.slots[3].value < 16,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            self.at.len() >= 120,
            self.at[108].moved(fs,seq![],self.at[109],sums),
            self.at[111].moved(fs,seq![],self.at[112],pairs),
            self.at[118].moved(fs,seq![],self.at[119],flags),
        ensures ({
            let a = self.at[106];
            let b = self.at[119];
            let l = self.at[97].active.slots;
            let h = a.heaps.last();
            let x = self.at[109].heaps.last();
            let y = self.at[112].heaps.last();
            let z = b.heaps.last();
            let t = l[0].value as int;
            let u = l[1].value as int;
            let v = l[2].value as int;
            let flag = column_index(self.start.active.slots[3].value);
            &&& a.active.slots == l && a.heaps.len() > 0 && h.valid()
            &&& 0 < t < h.words().len() && 0 < u < x.words().len() && 0 < v < y.words().len()
            &&& h.edited(&x,t as usize,h.words()[t]@.push(l[12].value)) && h.grew(&x,1)
            &&& x.edited(&y,u as usize,x.words()[u]@.push(l[13].value)) && x.grew(&y,1)
            &&& y.edited(&z,v as usize,y.words()[v]@.push(flag)) && y.grew(&z,1)
            &&& b.heaps == a.heaps.push(x).push(y).push(z) && x.valid() && y.valid() && z.valid()
            &&& b.active.id == id && b.active.vm.frame.pc == 119 && b.active.slots == l
            &&& b.callers == a.callers && b.active.vm.stack == a.active.vm.stack
            &&& b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.fuel+25 == a.active.vm.fuel
        }),
    {
        self.append_sound(fs,id);
        let a = self.at[106].active;
        let n = a.vm.frame.base as int;
        let s = a.vm.stack;
        let l = a.slots;
        assert(self.at[97].active.vm.frame.pc == 97);
        assert(s.len() == n);
        self.publish_addresses(fs,id,sums,pairs);
        assert(self.ready(id,112));
        self.flag(fs,id);
        let third = self.at[118].active.vm.stack;
        assert(third[n] == l[2]);
        assert(ext_equal(third.take(n),s));
        self.at[118].table_push(fs,self.at[119],flags);
    }
}

/// Successful initialization of the four argument strings and digit
/// buffer, indexed by the program counter before each instruction.
pub struct ColumnInit {
    pub at: Seq<RowPoint>,
    pub ready: Seq<ReplayState>,
}

pub open spec fn init_frame(a: RowPoint, b: RowPoint, pc: int, cost: int) -> bool {
    &&& b.callers == a.callers && b.active.id == a.active.id
    &&& b.active.vm.frame.pc == pc && b.active.vm.frame.base == a.active.vm.frame.base
    &&& b.active.vm.frame.depth == a.active.vm.frame.depth
    &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel + cost == a.active.vm.fuel
    &&& b.heaps.len() > 0 && b.heaps.last().valid()
}

spec fn arg_bytes(i: int) -> Seq<u64> {
    Seq::new(17,|j:int| COLUMN_ARGS@[i]@[j] as u64)
}

impl ColumnInit {
    #[verifier::opaque]
    spec fn edge(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, p: int) -> bool {
        let a = self.at[p];
        let b = self.at[p+1];
        &&& a.active.id == id && b.active.id == id
        &&& if p == 1 || p == 15 || p == 2 || p == 5 || p == 8 || p == 11 {
            &&& parse_local(fs,id,a.active.vm,b.active.vm,a.active.slots,b.active.slots)
            &&& b.heaps == a.heaps && b.callers == a.callers
        } else if p == 0 || p == 14 || p == 4 || p == 7 || p == 10 || p == 13 {
            a.moved(fs,seq![],b,self.ready[p])
        } else {
            a.moved(fs,bytes,b,self.ready[p])
        }
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>) -> bool {
        &&& self.at.len() == 17 && self.ready.len() == 16
        &&& forall |p:int| 0 <= p < 16 ==> #[trigger] self.edge(fs,id,bytes,p)
    }

    proof fn buffer(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, p: int)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes), p == 0 || p == 14,
            self.at[p].active.vm.frame.pc == p, self.at[p].active.slots.len() == 15,
            self.at[p].heaps.len() > 0, self.at[p].heaps.last().valid(),
        ensures ({
            let a = self.at[p];
            let b = self.at[p+2];
            let h = a.heaps.last();
            let j = if p == 0 {14int} else {11int};
            &&& init_frame(a,b,p+2,3) && h.added(&b.heaps.last(),seq![])
            &&& b.active.slots == a.active.slots.update(j,arg(h.words().len() as u64))
        }),
    {
        reveal(ColumnInit::edge);
        let a = self.at[p];
        let b = self.at[p+1];
        assert(self.edge(fs,id,bytes,p));
        assert(self.edge(fs,id,bytes,p+1));
        assert(a.active.kind(fs) == Kind::Op(12));
        a.allocate_word(fs,seq![],b,self.ready[p]);
        assert(b.active.vm.frame.pc == p+1);
        let c = self.at[p+2];
        let j = if p == 0 {14int} else {11int};
        assert(b.active.kind(fs) == Kind::Local(Local::Set(j as usize)));
        assert(b.active.vm.stack.last() == arg(a.heaps.last().words().len() as u64));
        assert(ext_equal(b.active.vm.stack.drop_last(),a.active.vm.stack));
        assert(c.active.slots == a.active.slots.update(j,b.active.vm.stack.last()));
        assert(init_frame(a,c,p+2,3));
    }

    proof fn string(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, i: int)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes), 0 <= i < 4,
            ({
                let p = 2+3*i;
                let a = self.at[p];
                &&& a.active.vm.frame.pc == p && a.active.slots.len() == 15
                &&& a.active.vm.stack.len() == a.active.vm.frame.base
                &&& a.heaps.len() > 0 && a.heaps.last().valid()
                &&& 0 < a.active.slots[14].value < a.heaps.last().words().len()
            }),
        ensures ({
            let p = 2+3*i;
            let a = self.at[p];
            let b = self.at[p+3];
            let h = a.heaps.last();
            let x = self.at[p+2].heaps.last();
            let z = b.heaps.last();
            let n = h.words().len();
            let t = a.active.slots[14].value as int;
            &&& init_frame(a,b,p+3,5) && b.active.slots == a.active.slots && self.at[p+2].heaps.len() > 0
            &&& h.added(&x,arg_bytes(i)) && x.edited(&z,t as usize,h.words()[t]@.push(n as u64))
            &&& x.grew(&z,1) && z.words()[n as int]@ == arg_bytes(i)
        }),
    {
        reveal(ColumnInit::edge);
        let p = 2+3*i;
        let a = self.at[p];
        let read = self.at[p+1];
        let write = self.at[p+2];
        let b = self.at[p+3];
        let h = a.heaps.last();
        let n = h.words().len();
        let s = a.active.vm.stack;
        let t = a.active.slots[14];
        assert(column_arg(fs[id as int].code@,bytes,i));
        assert(self.edge(fs,id,bytes,p));
        assert(self.edge(fs,id,bytes,p+1));
        assert(self.edge(fs,id,bytes,p+2));
        assert(i == 0 || i == 1 || i == 2 || i == 3);
        assert(read.active.vm.frame.pc == p+1 && read.active.vm.stack == s.push(t));
        assert(read.active.kind(fs) is Text);
        read.allocate_word(fs,bytes,write,self.ready[p+1]);
        match read.active.kind(fs) {
            Kind::Text { start, end } => {
                assert(bytes.subrange(start as int,end as int) == COLUMN_ARGS@[i]@);
                assert(end-start == 17);
                assert(ext_equal(Seq::new(17,|j:int| bytes[start+j] as u64),arg_bytes(i))) by {
                    assert forall |j:int| 0 <= j < 17 implies
                        #[trigger] bytes[start+j] == COLUMN_ARGS@[i]@[j] by {
                        assert(bytes.subrange(start as int,end as int)[j] == bytes[start+j]);
                    }
                }
            }
            _ => {},
        }
        let x = write.heaps.last();
        assert(h.added(&x,arg_bytes(i)));
        assert(write.active.vm.stack == s.push(t).push(arg(n as u64)));
        assert(write.active.kind(fs) == Kind::Op(16));
        write.table_push(fs,b,self.ready[p+2]);
        let m = s.len() as int;
        assert(write.active.vm.stack[m] == t && write.active.vm.stack.last() == arg(n as u64));
        assert(ext_equal(write.active.vm.stack.take(m),s));
        assert(x.words()[t.value as int] == h.words()[t.value as int]);
        assert(b.heaps.last().words()[n as int] == x.words()[n as int]);
    }

    spec fn kept(self, z: ReplayHeap, j: int) -> bool {
        z.words()[j] == self.at[0].heaps.last().words()[j]
    }

    spec fn argument(z: ReplayHeap, n: int, j: int) -> bool {
        &&& z.words()[n+1+j]@ == arg_bytes(j)
        &&& z.words()[n]@[j] == n+1+j
    }

    spec fn initialized(self, i: nat) -> bool {
        let a = self.at[0];
        let b = self.at[2+3*(i as int)];
        let h = a.heaps.last();
        let z = b.heaps.last();
        let n = h.words().len() as int;
        &&& init_frame(a,b,2+3*(i as int),3+5*(i as int))
        &&& b.active.slots == a.active.slots.update(14,arg(n as u64))
        &&& z.words().len() == n+1+i && z.words()[n]@.len() == i
        &&& z.used() == h.used()+18*i && z.active() == h.active()+18*i
        &&& forall |j:int| 0 <= j < n ==> #[trigger] self.kept(z,j)
        &&& forall |j:int| 0 <= j < i ==> #[trigger] Self::argument(z,n,j)
    }

    proof fn prefix(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, i: nat)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes), i <= 4,
            self.at[0].active.id == id, self.at[0].active.vm.frame.pc == 0,
            self.at[0].active.vm.stack.len() == self.at[0].active.vm.frame.base,
            self.at[0].active.slots.len() == 15,
            self.at[0].heaps.len() > 0, self.at[0].heaps.last().valid(),
        ensures self.initialized(i),
        decreases i,
    {
        if i == 0 {
            self.buffer(fs,parent,id,bytes,0);
            let h = self.at[0].heaps.last();
            let z = self.at[2].heaps.last();
            assert(z.words()[h.words().len() as int]@.len() == 0);
            assert(self.initialized(0));
        } else {
            self.prefix(fs,parent,id,bytes,(i-1) as nat);
            let n = self.at[0].heaps.last().words().len() as int;
            let p = 2+3*(i-1);
            let h = self.at[p].heaps.last();
            crate::buffer_rules::replay_limits();
            assert(n+i <= u64::MAX);
            self.string(fs,parent,id,bytes,i-1);
            let x = self.at[p+2].heaps.last();
            let end = self.at[2+3*(i as int)];
            assert(end == self.at[p+3]);
            let z = end.heaps.last();
            assert(self.at[p].active.slots[14].value == n);
            assert(init_frame(self.at[0],self.at[p+3],p+3,3+5*(i as int)));
            assert(self.at[p+3].active.slots == self.at[0].active.slots.update(14,arg(n as u64)));
            assert(z.words().len() == n+1+i && z.words()[n]@.len() == i);
            assert(z.used() == self.at[0].heaps.last().used()+18*i);
            assert(z.active() == self.at[0].heaps.last().active()+18*i);
            assert forall |j:int| 0 <= j < n implies #[trigger] self.kept(z,j) by {
                assert(self.kept(h,j));
                assert(z.words()[j] == x.words()[j] && x.words()[j] == h.words()[j]);
            }
            assert forall |j:int| 0 <= j < i implies #[trigger] Self::argument(z,n,j) by {
                if j < i-1 {
                    assert(Self::argument(h,n,j));
                    let t = n+1+j;
                    assert(z.words()[t] == x.words()[t] && x.words()[t] == h.words()[t]);
                } else {
                    assert(j == i-1 && n+1+j == h.words().len());
                }
            }
            assert(init_frame(self.at[0],end,2+3*(i as int),3+5*(i as int)));
            assert(end.active.slots == self.at[0].active.slots.update(14,arg(n as u64)));
            assert(self.initialized(i));
        }
    }

    #[verifier::spinoff_prover]
    proof fn finish(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes),
            self.at[0].active.id == id, self.at[0].active.vm.frame.pc == 0,
            self.at[0].active.vm.stack.len() == self.at[0].active.vm.frame.base,
            self.at[0].active.slots.len() == 15, self.at[0].heaps.len() > 0, self.at[0].heaps.last().valid(),
        ensures ({
            let a = self.at[0];
            let b = self.at[16];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let n = h.words().len() as int;
            &&& init_frame(a,b,16,26)
            &&& b.active.slots == a.active.slots.update(14,arg(n as u64)).update(11,arg((n+5) as u64))
            &&& z.words().len() == n+6 && z.words()[n+5]@.len() == 0
            &&& z.used() == h.used()+72 && z.active() == h.active()+72
            &&& forall |j:int| 0 <= j < n ==> #[trigger] z.words()[j] == h.words()[j]
            &&& z.words()[n]@.len() == 4
            &&& forall |j:int| 0 <= j < 4 ==> (#[trigger] z.words()[n+1+j])@ == arg_bytes(j)
                && z.words()[n]@[j] == n+1+j
        }),
    {
        self.prefix(fs,parent,id,bytes,4);
        assert(self.initialized(4));
        self.buffer(fs,parent,id,bytes,14);
        assert(init_frame(self.at[0],self.at[16],16,26));
        let size = self.at[0].heaps.last().words().len() as int;
        assert(self.at[16].active.slots == self.at[0].active.slots.update(14,arg(size as u64))
            .update(11,arg((size+5) as u64)));
        let n = self.at[0].heaps.last().words().len() as int;
        let x = self.at[14].heaps.last();
        let z = self.at[16].heaps.last();
        assert(z.words()[n] == x.words()[n]);
        assert(z.words()[n]@.len() == 4);
        assert(z.words().len() == n+6 && z.words()[n+5]@.len() == 0);
        assert(z.used() == self.at[0].heaps.last().used()+72);
        assert(z.active() == self.at[0].heaps.last().active()+72);
        assert forall |j:int| 0 <= j < n implies #[trigger] z.words()[j] == self.at[0].heaps.last().words()[j] by {
            assert(self.kept(x,j));
            assert(z.words()[j] == x.words()[j]);
        }
        assert forall |j:int| 0 <= j < 4 implies (#[trigger] z.words()[n+1+j])@ == arg_bytes(j)
            && z.words()[n]@[j] == n+1+j by {
            assert(Self::argument(x,n,j));
            assert(z.words()[n+1+j] == x.words()[n+1+j]);
        }
    }
}

/// The three digits are rebuilt in the same buffer each time. Clearing
/// releases live words but does not refund the cumulative allocation.
impl RowPoint {
    proof fn clear_digits(self, fs: Seq<Function>, b: RowPoint, ready: ReplayState)
        requires self.moved(fs,seq![],b,ready), self.active.id < fs.len(),
            self.active.vm.frame.pc+1 < fs[self.active.id as int].code@.len(),
            self.active.kind(fs) == Kind::Op(18),
            self.active.vm.stack.len() == self.active.vm.frame.base+2,
            self.active.vm.stack.last().value == 0,
            self.heaps.len() > 0 && self.heaps.last().valid(),
        ensures ({
            let a = self.active;
            let u = a.vm;
            let v = b.active.vm;
            let h = self.heaps.last();
            let z = b.heaps.last();
            let n = u.frame.base as int;
            let d = u.stack[n].value as int;
            &&& b.heaps == self.heaps.push(z) && z.valid() && 0 < d < h.words().len()
            &&& h.edited(&z,d as usize,seq![])
            &&& z.active()+h.words()[d]@.len() == h.active()
            &&& z.used() == h.used() && z.high() == h.high()
            &&& b.callers == self.callers && b.active.id == a.id && b.active.slots == a.slots
            &&& v.frame.pc == u.frame.pc+1 && v.frame.depth == u.frame.depth
            &&& v.frame.base == n && v.stack == u.stack.take(n) && v.fuel+3 == u.fuel
        }),
    {
        let h = &self.heaps.last();
        let z = &b.heaps.last();
        let u = self.active.vm;
        let n = u.frame.base as int;
        let k = Kind::Op(18);
        buffer_arity(k);
        let out = choose |r| #[trigger] buffer_completion(k,seq![],h,z,u.stack,ready.stack,
            u.fuel,ready.fuel,r,Ok(()));
        let args = u.stack.subrange(n,n+2);
        assert(buffer_effect(k,seq![],h,z,args,out));
        assert(args[0] == u.stack[n] && args[1] == u.stack.last());
        assert(out == Ok(None));
        assert(ext_equal(h.words()[u.stack[n].value as int]@.take(0),Seq::<u64>::empty()));
    }
}

spec fn string_local(fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint) -> bool {
    &&& a.active.id == id && b.active.id == id && a.heaps == b.heaps && a.callers == b.callers
    &&& parse_local(fs,id,a.active.vm,b.active.vm,a.active.slots,b.active.slots)
}

pub struct ColumnDigits {
    pub literal: ReplayState,
    pub clear: ReplayState,
    pub call: SelDigitsCall,
    pub dropped: ReplayState,
}

/// The literal byte slice is shared by the decoded-code check and the VM result.
pub closed spec fn column_operator(i: u64) -> Seq<u64> {
    let word = if i < 8 {ADD_TEXT@} else {SUB_TEXT@};
    Seq::new(6,|j:int| word[j] as u64)
}

impl ColumnDigits {
    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, m: ColumnMath) -> bool {
        let t = m.at;
        let p = if m.sub() {61int} else {72int};
        let j = t[p+2];
        let r = t[82];
        &&& t.len() > 83
        &&& t[p].moved(fs,bytes,t[p+1],self.literal)
        &&& string_local(fs,id,t[p+1],j)
        &&& t[75].active.id == id && t[75].active.slots == j.active.slots
        &&& t[75].callers == j.callers && t[75].heaps == j.heaps
        &&& step_result::<()>(fs,id as int,j.active.vm,t[75].active.vm,Ok(ReplayProgress::Moved))
        &&& string_local(fs,id,t[75],t[76]) && string_local(fs,id,t[76],t[77])
        &&& t[77].moved(fs,seq![],t[78],self.clear)
        &&& string_local(fs,id,t[78],t[79]) && string_local(fs,id,t[79],t[80])
        &&& string_local(fs,id,t[80],t[81])
        &&& self.call.caller == t[81] && self.call.next == r && self.call.steps(fs,56,53)
        &&& r.moved(fs,seq![],t[83],self.dropped)
        &&& crate::procedure::data_effect(r.active.kind(fs),PRIMITIVES@,r.active.vm.frame.base,
            r.active.vm.stack,r.active.vm.fuel,self.dropped.stack,self.dropped.fuel)
    }

    proof fn prefix(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, m: ColumnMath)
        requires column_strings(fs,id,bytes), self.steps(fs,id,bytes,m), m.steps(fs,id),
            m.next.active.id == id, m.next.active.vm.frame.pc == (if m.sub() {61int} else {72int}),
            m.next.active.slots.len() == 15, m.next.active.vm.stack.len() == m.next.active.vm.frame.base,
            m.next.heaps.len() > 0, m.next.heaps.last().valid(),
        ensures ({
            let a = m.next;
            let b = m.at[75];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let word = if m.sub() {SUB_TEXT@} else {ADD_TEXT@};
            &&& init_frame(a,b,75,2)
            &&& b.active.slots == a.active.slots.update(13,arg(h.words().len() as u64))
            &&& h.added(&z,Seq::new(6,|i:int| word[i] as u64))
        }),
    {
        reveal(ColumnDigits::steps);
        reveal(column_strings);
        let a = m.next;
        let p = if m.sub() {61int} else {72int};
        let y = m.at[p+1];
        let j = m.at[p+2];
        let b = m.at[75];
        let word = if m.sub() {SUB_TEXT@} else {ADD_TEXT@};
        let c = fs[id as int].code@;
        if m.sub() {
            assert(c[string_pc(0)].kind == Kind::Local(Local::Set(13)));
            assert(c[string_pc(1)].kind == Kind::Else(75));
        } else {
            assert(c[string_pc(2)].kind == Kind::Local(Local::Set(13)));
            assert(c[string_pc(3)].kind == Kind::End(None));
        }
        assert(column_text(a.active.kind(fs),bytes,word));
        a.allocate_word(fs,bytes,y,self.literal);
        assert(ext_equal(y.active.vm.stack.drop_last(),a.active.vm.stack));
        assert(j.active.vm.frame.pc == p+2);
        assert(j.active.slots == a.active.slots.update(13,y.active.vm.stack.last()));
        assert(init_frame(a,b,75,2));
        match a.active.kind(fs) {
            Kind::Text { start, end } => {
                assert(end-start == 6);
                assert(ext_equal(Seq::new(6,|i:int| bytes[start+i] as u64),
                    Seq::new(6,|i:int| word[i] as u64))) by {
                    assert forall |i:int| 0 <= i < 6 implies #[trigger] bytes[start+i] == word[i] by {
                        assert(bytes.subrange(start as int,end as int)[i] == bytes[start+i]);
                    }
                }
            },
            _ => {},
        }
    }

    proof fn digits(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, m: ColumnMath)
        requires column_strings(fs,id,bytes), self.steps(fs,id,bytes,m),
            m.at[75].active.id == id, m.at[75].active.vm.frame.pc == 75,
            m.at[75].active.slots.len() == 15,
            m.at[75].active.vm.stack.len() == m.at[75].active.vm.frame.base,
            m.at[75].heaps.len() > 0, m.at[75].heaps.last().valid(),
        ensures ({
            let a = m.at[75];
            let b = m.at[83];
            let l = a.active.slots;
            let d = l[11].value as int;
            let h = a.heaps.last();
            let z = b.heaps.last();
            &&& init_frame(a,b,83,139) && l == b.active.slots && self.call.visits.len() == 3
            &&& 0 < d < h.words().len() && h.edited(&z,d as usize,sel_digits(l[3].value,3))
            &&& z.used() == h.used()+3 && z.active()+h.words()[d]@.len() == h.active()+3
        }),
    {
        reveal(ColumnDigits::steps);
        reveal(column_strings);
        let t = m.at;
        let c = fs[id as int].code@;
        let a = t[75];
        let l = a.active.slots;
        let s = a.active.vm.stack;
        let n = s.len() as int;
        let d = l[11].value as int;
        let h = a.heaps.last();
        let x = t[78].heaps.last();
        let z = t[83].heaps.last();
        assert(c[string_pc(4)].kind == Kind::Local(Local::Get(11)));
        assert(c[string_pc(5)].kind == Kind::Local(Local::Push(0)));
        assert(c[string_pc(6)].kind == Kind::Op(18));
        assert(t[76].active.vm.stack == s.push(l[11]));
        assert(t[77].active.kind(fs) == Kind::Op(18));
        assert(t[77].active.vm.stack == s.push(l[11]).push(arg(0)));
        assert(ext_equal(t[77].active.vm.stack.take(n),s));
        t[77].clear_digits(fs,t[78],self.clear);
        assert(init_frame(a,t[78],78,5));
        assert(c[string_pc(7)].kind == Kind::Local(Local::Get(11)));
        assert(c[string_pc(8)].kind == Kind::Local(Local::Get(3)));
        assert(c[string_pc(9)].kind == Kind::Local(Local::Push(3)));
        let u = t[81].active.vm;
        assert(u.frame.pc == 81 && u.stack == s.push(l[11]).push(l[3]).push(arg(3)));
        assert(ext_equal(u.stack.take(n),s));
        self.call.advance(fs,56,53);
        assert(c[string_pc(11)].kind == Kind::Op(22));
        assert(t[82].active.kind(fs) == Kind::Op(22));
        assert(t[82].active.vm.stack == s.push(arg(0)));
        assert(ext_equal(t[82].active.vm.stack.take(n),s));
        crate::audit_rules::drop_row();
        assert(init_frame(a,t[83],83,139));
        assert(x.words()[d]@.len() == 0);
        assert(ext_equal(x.words()[d]@ + sel_digits(l[3].value,3),sel_digits(l[3].value,3)));
        assert forall |j:int| 0 <= j < h.words().len() && j != d implies
            #[trigger] z.words()[j] == h.words()[j] by {
            assert(z.words()[j] == x.words()[j]);
        }
    }

    /// Connect the arithmetic result to the sign string and the rebuilt
    /// three-bit suffix at the entry of the witness constructor.
    pub proof fn advance(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, m: ColumnMath)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes,m), m.steps(fs,id),
            m.start.active.id == id, m.start.active.vm.frame.pc == 23,
            m.start.active.slots.len() == 15, m.start.active.slots[3].value < 16,
            m.start.active.vm.stack.len() == m.start.active.vm.frame.base,
            m.start.heaps.len() > 0, m.start.heaps.last().valid(),
            0 < m.start.active.slots[11].value < m.start.heaps.last().words().len(),
        ensures ({
            let i = m.start.active.slots[3].value;
            let b = m.at[83];
            let l = b.active.slots;
            let h = m.start.heaps.last();
            let z = b.heaps.last();
            let n = h.words().len() as int;
            let d = l[11].value as int;
            &&& init_frame(m.next,b,83,141) && self.call.visits.len() == 3
            &&& l == m.next.active.slots.update(13,ReplayWord { value: n as u64, origin: None })
            &&& l[3].value == i && l[9].value == column_bit(i) && l[10].value == column_next(i)
            &&& d == m.start.active.slots[11].value && d < n && l[13].value == n
            &&& z.words().len() == n+1 && z.words()[n]@ == column_operator(i)
            &&& z.words()[d]@ == sel_digits(i,3) && z.used() == h.used()+9
            &&& z.active()+h.words()[d]@.len() == h.active()+9
            &&& forall |j:int| 0 <= j < n && j != d ==> #[trigger] z.words()[j] == h.words()[j]
        }),
    {
        m.advance(fs,id);
        self.prefix(fs,id,bytes,m);
        self.digits(fs,id,bytes,m);
        assert(m.at.len() > 83) by { reveal(ColumnDigits::steps); }
        let h = m.start.heaps.last();
        let y = m.at[75].heaps.last();
        let z = m.at[83].heaps.last();
        let n = h.words().len() as int;
        let d = m.start.active.slots[11].value as int;
        crate::buffer_rules::replay_limits();
        assert(n+1 <= u64::MAX);
        assert(y.words()[d] == h.words()[d]);
        assert(z.words()[n] == y.words()[n]);
        assert forall |j:int| 0 <= j < n && j != d implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(z.words()[j] == y.words()[j]);
        }
    }
}

impl RowPoint {
    proof fn append_buffer(self, fs: Seq<Function>, b: RowPoint, ready: ReplayState)
        requires self.moved(fs,seq![],b,ready), self.active.id < fs.len(),
            self.active.vm.frame.pc+1 < fs[self.active.id as int].code@.len(),
            self.active.kind(fs) == Kind::Op(17),
            self.active.vm.stack.len() == self.active.vm.frame.base+2,
            self.heaps.len() > 0, self.heaps.last().valid(),
        ensures ({
            let v = self.active.vm;
            let h = self.heaps.last();
            let z = b.heaps.last();
            let n = v.frame.base as int;
            let d = v.stack[n].value as int;
            let r = v.stack[n+1].value as int;
            &&& b.callers == self.callers && b.active.id == self.active.id && b.active.slots == self.active.slots
            &&& b.active.vm.frame.base == n && b.active.vm.frame.depth == v.frame.depth
            &&& b.active.vm.frame.pc == v.frame.pc+1 && b.active.vm.fuel+3 == v.fuel
            &&& b.active.vm.stack == v.stack.take(n) && b.heaps == self.heaps.push(z) && z.valid()
            &&& 0 < d < h.words().len() && 0 < r < h.words().len()
            &&& h.edited(&z,d as usize,h.words()[d]@ + h.words()[r]@)
            &&& h.grew(&z,h.words()[r]@.len() as int)
        }),
    {
        let v = self.active.vm;
        let n = v.frame.base as int;
        let h = &self.heaps.last();
        let z = &b.heaps.last();
        let k = Kind::Op(17);
        buffer_arity(k);
        let out = choose |r| #[trigger] buffer_completion(k,seq![],h,z,v.stack,ready.stack,
            v.fuel,ready.fuel,r,Ok(()));
        let args = v.stack.subrange(n,n+2);
        assert(buffer_effect(k,seq![],h,z,args,out));
        assert(args[0] == v.stack[n] && args[1] == v.stack[n+1]);
        assert(out.is_ok());
        let word = h.words()[v.stack[n+1].value as int]@;
        assert(ext_equal(word.take(word.len() as int),word));
    }

    proof fn literal_bytes(self, fs: Seq<Function>, bytes: Seq<u8>, b: RowPoint,
        ready: ReplayState, word: Seq<u8>)
        requires self.moved(fs,bytes,b,ready), self.active.id < fs.len(),
            self.active.vm.frame.pc+1 < fs[self.active.id as int].code@.len(),
            column_text(self.active.kind(fs),bytes,word),
            self.heaps.len() > 0, self.heaps.last().valid(),
        ensures ({
            let v = self.active.vm;
            let h = self.heaps.last();
            let z = b.heaps.last();
            &&& b.callers == self.callers && b.active.id == self.active.id && b.active.slots == self.active.slots
            &&& b.active.vm.frame.base == v.frame.base && b.active.vm.frame.depth == v.frame.depth
            &&& b.active.vm.frame.pc == v.frame.pc+1 && b.active.vm.fuel+1 == v.fuel
            &&& b.active.vm.stack == v.stack.push(arg(h.words().len() as u64))
            &&& b.heaps == self.heaps.push(z) && z.valid()
            &&& h.added(&z,ascii_column(word))
        }),
    {
        self.allocate_word(fs,bytes,b,ready);
        match self.active.kind(fs) {
            Kind::Text { start, end } => {
                assert(ext_equal(Seq::new((end-start) as nat,|i:int| bytes[start+i] as u64),
                    ascii_column(word))) by {
                    assert forall |j:int| 0 <= j < word.len() implies #[trigger] bytes[start+j] == word[j] by {
                        assert(bytes.subrange(start as int,end as int)[j] == bytes[start+j]);
                    }
                }
            },
            _ => {},
        }
    }
}

spec fn ascii_column(s: Seq<u8>) -> Seq<u64> {
    Seq::new(s.len(),|i:int| s[i] as u64)
}

spec fn string_dispatch(fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint) -> bool {
    &&& a.active.id == id && b.active.id == id && a.active.slots == b.active.slots
    &&& b.callers == a.callers && b.heaps == a.heaps
    &&& step_result::<()>(fs,id as int,a.active.vm,b.active.vm,Ok(ReplayProgress::Moved))
}

/// Both sel_pair paths visit the same number of instructions. The VM's
/// If dispatch determines which argument supplies the bytes for cat.
pub struct SelPairCall {
    pub entry: RowPoint,
    pub test: RowPoint,
    pub branch: RowPoint,
    pub dest: RowPoint,
    pub cat: RowPoint,
    pub ready: ReplayState,
    pub end: RowPoint,
    pub zero: RowPoint,
    pub exit: RowPoint,
}

impl SelPairCall {
    #[verifier::opaque]
    spec fn steps(self, fs: Seq<Function>, a: RowPoint, b: RowPoint) -> bool {
        &&& a.call(fs,self.entry)
        &&& string_local(fs,55,self.entry,self.test)
        &&& string_dispatch(fs,55,self.test,self.branch)
        &&& string_local(fs,55,self.branch,self.dest)
        &&& string_local(fs,55,self.dest,self.cat)
        &&& self.cat.moved(fs,seq![],self.end,self.ready)
        &&& string_dispatch(fs,55,self.end,self.zero)
        &&& string_local(fs,55,self.zero,self.exit)
        &&& self.exit.resume(fs,b)
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, a: RowPoint, b: RowPoint)
        requires column_strings(fs,id,bytes), self.steps(fs,a,b),
            a.active.id == id, a.active.vm.frame.pc == 92,
            a.active.vm.stack.len() == a.active.vm.frame.base+4,
            a.heaps.len() > 0, a.heaps.last().valid(),
        ensures ({
            let v = a.active.vm;
            let n = v.frame.base as int;
            let h = a.heaps.last();
            let z = b.heaps.last();
            let d = v.stack[n].value as int;
            let j = if v.stack[n+1].value == 0 {n+2} else {n+3};
            let r = v.stack[j].value as int;
            &&& b.active.id == id && b.active.slots == a.active.slots && b.callers == a.callers
            &&& b.active.vm.frame.pc == 93 && b.active.vm.frame.depth == v.frame.depth
            &&& b.active.vm.frame.base == n && b.active.vm.fuel+12 == v.fuel
            &&& b.active.vm.stack == v.stack.take(n).push(arg(0))
            &&& b.heaps == a.heaps.push(z) && z.valid()
            &&& 0 < d < h.words().len() && 0 < r < h.words().len()
            &&& h.edited(&z,d as usize,h.words()[d]@ + h.words()[r]@)
            &&& h.grew(&z,h.words()[r]@.len() as int)
        }),
    {
        reveal(SelPairCall::steps);
        reveal(column_strings);
        let v = a.active.vm;
        let n = v.frame.base as int;
        let s = v.stack.take(n);
        let l = self.entry.active.slots;
        let c = fs[55].code@;
        let zero = v.stack[n+1].value == 0;
        let p = if zero {6int} else {2int};
        let j = if zero {2int} else {3int};
        assert(self.entry.active.vm.frame.base == n && self.entry.active.vm.stack == s);
        assert(l[1] == v.stack[n+1] && l[0] == v.stack[n] && l[j] == v.stack[n+j]);
        assert(c[0].kind == SEL_PAIR@[0] && c[1].kind == SEL_PAIR@[1]);
        assert(self.test.active.vm.stack == s.push(l[1]));
        assert(ext_equal(self.test.active.vm.stack.drop_last(),s));
        assert(self.branch.active.vm.frame.pc == p && self.branch.active.vm.stack == s);
        assert(c[p].kind == Kind::Local(Local::Get(0)));
        assert(c[p+1].kind == Kind::Local(Local::Get(j as usize)));
        assert(c[p+2].kind == Kind::Op(17));
        assert(self.cat.active.vm.frame.pc == p+2 && self.cat.active.vm.stack == s.push(l[0]).push(l[j]));
        assert(ext_equal(self.cat.active.vm.stack.take(n),s));
        self.cat.append_buffer(fs,self.end,self.ready);
        assert(self.end.active.vm.frame.pc == p+3);
        assert(c[p+3].kind == if zero {Kind::End(None)} else {Kind::Else(10)});
        assert(self.zero.active.vm.frame.pc == 10);
        assert(c[10].kind == SEL_PAIR@[10]);
        assert(self.exit.active.vm.stack == s.push(arg(0)));
        assert(self.exit.callers.last() == a.active && self.exit.callers.drop_last() == a.callers);
    }
}

/// Successful execution from PC 83 to PC 97, sharing all snapshots with
/// the arithmetic and table writers. The two literals are allocated even
/// though only one suffix is appended.
pub struct ColumnStrings {
    pub digits: ColumnDigits,
    pub sum: ReplayState,
    pub first: ReplayState,
    pub zero: ReplayState,
    pub one: ReplayState,
    pub pair: SelPairCall,
    pub dropped: ReplayState,
    pub last: ReplayState,
}

spec fn pair_suffix(bit: u64) -> Seq<u64> {
    ascii_column(if bit == 0 {ZERO_PAIR@} else {ONE_PAIR@})
}

pub closed spec fn column_witness(i: u64) -> Seq<u64> {
    (ascii_column(SUM_TEXT@) + sel_digits(i,3)) + pair_suffix(column_bit(i))
}

pub closed spec fn column_proof(i: u64) -> Seq<u64> {
    (column_operator(i) + sel_digits(i,3)) + arg_bytes(column_index(i) as int)
}

impl ColumnStrings {
    #[verifier::opaque]
    spec fn steps(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, m: ColumnMath) -> bool {
        let t = m.at;
        let r = t[93];
        &&& t.len() > 97 && self.digits.steps(fs,id,bytes,m)
        &&& t[83].moved(fs,bytes,t[84],self.sum)
        &&& string_local(fs,id,t[84],t[85]) && string_local(fs,id,t[85],t[86])
        &&& string_local(fs,id,t[86],t[87]) && t[87].moved(fs,seq![],t[88],self.first)
        &&& m.edge(fs,id,88) && m.edge(fs,id,89)
        &&& t[90].moved(fs,bytes,t[91],self.zero) && t[91].moved(fs,bytes,t[92],self.one)
        &&& self.pair.steps(fs,t[92],r)
        &&& r.moved(fs,seq![],t[94],self.dropped)
        &&& crate::procedure::data_effect(r.active.kind(fs),PRIMITIVES@,r.active.vm.frame.base,
            r.active.vm.stack,r.active.vm.fuel,self.dropped.stack,self.dropped.fuel)
        &&& string_local(fs,id,t[94],t[95]) && string_local(fs,id,t[95],t[96])
        &&& t[96].moved(fs,seq![],t[97],self.last)
    }

    proof fn witness(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, m: ColumnMath)
        requires column_strings(fs,id,bytes), self.steps(fs,id,bytes,m),
            m.at[83].active.id == id, m.at[83].active.vm.frame.pc == 83,
            m.at[83].active.vm.stack.len() == m.at[83].active.vm.frame.base,
            m.at[83].active.slots.len() == 15, m.at[83].heaps.len() > 0, m.at[83].heaps.last().valid(),
            0 < m.at[83].active.slots[11].value < m.at[83].heaps.last().words().len(),
        ensures ({
            let a = m.at[83];
            let b = m.at[88];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let n = h.words().len() as int;
            let digits = h.words()[a.active.slots[11].value as int]@;
            &&& init_frame(a,b,88,7) && b.active.slots == a.active.slots.update(12,arg(n as u64))
            &&& n <= u64::MAX && z.words().len() == n+1
            &&& z.words()[n]@ == ascii_column(SUM_TEXT@) + digits
            &&& z.used() == h.used()+6+digits.len() && z.active() == h.active()+6+digits.len()
            &&& forall |j:int| 0 <= j < n ==> #[trigger] z.words()[j] == h.words()[j]
        }),
    {
        reveal(ColumnStrings::steps);
        reveal(column_strings);
        let t = m.at;
        let a = t[83];
        let c = fs[id as int].code@;
        let h = a.heaps.last();
        let x = t[84].heaps.last();
        let n = h.words().len() as int;
        let s = a.active.vm.stack;
        let d = a.active.slots[11];
        crate::buffer_rules::replay_limits();
        a.literal_bytes(fs,bytes,t[84],self.sum,SUM_TEXT@);
        assert(n <= u64::MAX);
        assert(c[string_pc(12)].kind == Kind::Local(Local::Set(12)));
        assert(c[string_pc(13)].kind == Kind::Local(Local::Get(12)));
        assert(c[string_pc(14)].kind == Kind::Local(Local::Get(11)));
        assert(c[string_pc(15)].kind == Kind::Op(17));
        assert(ext_equal(t[84].active.vm.stack.drop_last(),s));
        assert(t[85].active.slots == a.active.slots.update(12,arg(n as u64)));
        assert(t[87].active.vm.stack == s.push(arg(n as u64)).push(d));
        assert(ext_equal(t[87].active.vm.stack.take(s.len() as int),s));
        t[87].append_buffer(fs,t[88],self.first);
        assert(x.words()[d.value as int] == h.words()[d.value as int]);
        let z = t[88].heaps.last();
        assert forall |j:int| 0 <= j < n implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(z.words()[j] == x.words()[j]);
        }
    }

    proof fn select(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, m: ColumnMath)
        requires column_math_code(fs,id), column_strings(fs,id,bytes), self.steps(fs,id,bytes,m),
            m.at[88].active.id == id, m.at[88].active.vm.frame.pc == 88,
            m.at[88].active.vm.stack.len() == m.at[88].active.vm.frame.base,
            m.at[88].active.slots.len() == 15, m.at[88].heaps.len() > 0, m.at[88].heaps.last().valid(),
            0 < m.at[88].active.slots[12].value < m.at[88].heaps.last().words().len(),
        ensures ({
            let a = m.at[88];
            let b = m.at[94];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let n = h.words().len() as int;
            let d = a.active.slots[12].value as int;
            &&& init_frame(a,b,94,18) && b.active.slots == a.active.slots
            &&& z.words().len() == n+2 && z.words()[d]@ == h.words()[d]@ + pair_suffix(a.active.slots[9].value)
            &&& z.used() == h.used()+27 && z.active() == h.active()+27
            &&& forall |j:int| 0 <= j < n && j != d ==> #[trigger] z.words()[j] == h.words()[j]
        }),
    {
        reveal(ColumnStrings::steps);
        reveal(column_strings);
        let t = m.at;
        let a = t[88];
        let h = a.heaps.last();
        let x = t[91].heaps.last();
        let y = t[92].heaps.last();
        let z = t[94].heaps.last();
        let n = h.words().len() as int;
        let s = a.active.vm.stack;
        let l = a.active.slots;
        let d = l[12].value as int;
        m.one(fs,id,46);
        m.one(fs,id,47);
        assert(t[90].active.vm.stack == s.push(l[12]).push(l[9]));
        t[90].literal_bytes(fs,bytes,t[91],self.zero,ZERO_PAIR@);
        t[91].literal_bytes(fs,bytes,t[92],self.one,ONE_PAIR@);
        crate::buffer_rules::replay_limits();
        assert(n+2 <= u64::MAX);
        let u = t[92].active.vm.stack;
        let k = s.len() as int;
        assert(u[k] == l[12] && u[k+1] == l[9] && u[k+2].value == n && u[k+3].value == n+1);
        assert(ext_equal(u.take(k),s));
        assert(y.words()[n] == x.words()[n]);
        assert(x.words()[d] == h.words()[d] && y.words()[d] == x.words()[d]);
        self.pair.advance(fs,id,bytes,t[92],t[93]);
        assert(fs[id as int].code@[string_pc(17)].kind == Kind::Op(22));
        crate::audit_rules::drop_row();
        assert(ext_equal(t[93].active.vm.stack.take(k),s));
        assert(init_frame(a,t[94],94,18));
        if l[9].value == 0 {
            assert(y.words()[n]@ == pair_suffix(l[9].value));
        } else {
            assert(y.words()[n+1]@ == pair_suffix(l[9].value));
        }
        assert forall |j:int| 0 <= j < n && j != d implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(x.words()[j] == h.words()[j]);
            assert(y.words()[j] == x.words()[j]);
            assert(z.words()[j] == y.words()[j]);
        }
    }

    proof fn sound(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, m: ColumnMath)
        requires column_strings(fs,id,bytes), self.steps(fs,id,bytes,m),
            m.at[94].active.id == id, m.at[94].active.vm.frame.pc == 94,
            m.at[94].active.vm.stack.len() == m.at[94].active.vm.frame.base,
            m.at[94].active.slots.len() == 15, m.at[94].heaps.len() > 0, m.at[94].heaps.last().valid(),
        ensures ({
            let a = m.at[94];
            let b = m.at[97];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let l = a.active.slots;
            let d = l[13].value as int;
            let r = l[11].value as int;
            &&& init_frame(a,b,97,5) && b.active.slots == l
            &&& h.edited(&z,d as usize,h.words()[d]@ + h.words()[r]@)
            &&& h.grew(&z,h.words()[r]@.len() as int)
        }),
    {
        reveal(ColumnStrings::steps);
        reveal(column_strings);
        let t = m.at;
        let c = fs[id as int].code@;
        let l = t[94].active.slots;
        let s = t[94].active.vm.stack;
        assert(c[string_pc(18)].kind == Kind::Local(Local::Get(13)));
        assert(c[string_pc(19)].kind == Kind::Local(Local::Get(11)));
        assert(c[string_pc(20)].kind == Kind::Op(17));
        assert(t[96].active.vm.stack == s.push(l[13]).push(l[11]));
        assert(ext_equal(t[96].active.vm.stack.take(s.len() as int),s));
        t[96].append_buffer(fs,t[97],self.last);
    }

    proof fn advance(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, m: ColumnMath)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes,m), m.steps(fs,id),
            m.start.active.id == id, m.start.active.vm.frame.pc == 23,
            m.start.active.slots.len() == 15, m.start.active.slots[3].value < 16,
            m.start.active.vm.stack.len() == m.start.active.vm.frame.base,
            m.start.heaps.len() > 0, m.start.heaps.last().valid(),
            0 < m.start.active.slots[11].value < m.start.heaps.last().words().len(),
        ensures ({
            let i = m.start.active.slots[3].value;
            let b = m.at[97];
            let l = b.active.slots;
            let h = m.start.heaps.last();
            let z = b.heaps.last();
            let n = h.words().len() as int;
            let d = l[11].value as int;
            &&& init_frame(m.next,b,97,171)
            &&& m.at[88].active.slots == l && m.at[88].active.vm.frame.pc == 88
            &&& m.at[88].active.vm.stack == m.next.active.vm.stack
            &&& m.at[88].active.vm.frame.base == m.next.active.vm.frame.base && m.at[88].active.id == id
            &&& l == m.next.active.slots.update(13,arg(n as u64)).update(12,arg((n+1) as u64))
            &&& l[12].value == n+1 && l[13].value == n && d == m.start.active.slots[11].value
            &&& z.words().len() == n+4 && z.words()[n]@ == column_operator(i) + sel_digits(i,3)
            &&& z.words()[n+1]@ == column_witness(i) && z.words()[d]@ == sel_digits(i,3)
            &&& z.used() == h.used()+48 && z.active()+h.words()[d]@.len() == h.active()+48
            &&& forall |j:int| 0 <= j < n && j != d ==> #[trigger] z.words()[j] == h.words()[j]
        }),
    {
        assert(m.at.len() > 97 && self.digits.steps(fs,id,bytes,m)) by { reveal(ColumnStrings::steps); }
        m.advance(fs,id);
        self.digits.advance(fs,parent,id,bytes,m);
        self.witness(fs,id,bytes,m);
        self.select(fs,id,bytes,m);
        self.sound(fs,id,bytes,m);
        let h = m.start.heaps.last();
        let n = h.words().len() as int;
        let d = m.start.active.slots[11].value as int;
        let x = m.at[83].heaps.last();
        let y = m.at[88].heaps.last();
        let w = m.at[94].heaps.last();
        let z = m.at[97].heaps.last();
        assert(y.words()[d] == x.words()[d] && w.words()[d] == y.words()[d] && z.words()[d] == w.words()[d]);
        assert(y.words()[n] == x.words()[n] && w.words()[n] == y.words()[n]);
        assert(z.words()[n+1] == w.words()[n+1]);
        assert forall |j:int| 0 <= j < n && j != d implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(y.words()[j] == x.words()[j]);
            assert(w.words()[j] == y.words()[j]);
            assert(z.words()[j] == w.words()[j]);
        }
    }
}

/// A successful visit includes the digit and suffix calls between the
/// arithmetic and the three writes. Each call uses the same byte stream.
pub struct ColumnVisit {
    pub start: RowPoint,
    pub head: DivHead,
    pub math: ColumnMath,
    pub strings: ColumnStrings,
    pub sums: ReplayState,
    pub pairs: ReplayState,
    pub flags: ReplayState,
    pub tail: DivTail,
}

spec fn column_frame(a: RowPoint, b: RowPoint) -> bool {
    let x = a.active;
    let y = b.active;
    &&& b.callers == a.callers && y.id == x.id && y.slots.len() == 15
    &&& y.vm.stack == x.vm.stack && y.vm.frame.base == x.vm.frame.base
    &&& y.vm.frame.depth == x.vm.frame.depth
    &&& y.slots[0] == x.slots[0] && y.slots[1] == x.slots[1] && y.slots[2] == x.slots[2]
    &&& y.slots[11] == x.slots[11] && y.slots[14] == x.slots[14]
}

spec fn column_tables(a: RowPoint) -> bool {
    let l = a.active.slots;
    let h = a.heaps.last();
    let t = l[0].value;
    let u = l[1].value;
    let v = l[2].value;
    let j = l[14].value as int;
    let d = l[11].value;
    &&& a.heaps.len() > 0 && h.valid()
    &&& 0 < t < u < v < j && j+5 == d && d < h.words().len()
    &&& h.words()[j]@.len() == 4
    &&& forall |i:int| 0 <= i < 4 ==> #[trigger] ColumnInit::argument(h,j,i)
}

spec fn column_words(a: RowPoint, table: int) -> Seq<u64> {
    a.heaps.last().words()[a.active.slots[table].value as int]@
}

// The argument table and its strings lie strictly between the output
// tables and the scratch word. All previously published strings follow it.
spec fn column_kept(a: RowPoint, b: RowPoint, j: int) -> bool {
    b.heaps.last().words()[j] == a.heaps.last().words()[j]
}

spec fn column_preserved(a: RowPoint, b: RowPoint) -> bool {
    let l = a.active.slots;
    let n = a.heaps.last().words().len();
    &&& column_frame(a,b) && b.heaps.len() > 0 && b.heaps.last().valid()
    &&& b.heaps.last().words().len() == n+4
    &&& forall |j:int| 0 <= j < n && (j < l[0].value || j > l[2].value) && j != l[11].value ==>
        #[trigger] column_kept(a,b,j)
}

proof fn keep_arguments(a: RowPoint, b: RowPoint)
    requires column_tables(a), column_preserved(a,b),
    ensures column_tables(b),
{
    let j = a.active.slots[14].value as int;
    let h = a.heaps.last();
    let z = b.heaps.last();
    assert(column_kept(a,b,j));
    assert forall |i:int| 0 <= i < 4 implies #[trigger] ColumnInit::argument(z,j,i) by {
        assert(ColumnInit::argument(h,j,i));
        assert(column_kept(a,b,j+1+i));
    }
}

pub open spec fn column_value(h: ReplayHeap, i: int, sum: u64, sound: u64) -> bool {
    &&& 0 < sound < sum < h.words().len()
    &&& h.words()[sum as int]@ == column_witness(i as u64)
    &&& h.words()[sound as int]@ == column_proof(i as u64)
}

spec fn column_growth(a: RowPoint, b: RowPoint, k: nat) -> bool {
    let h = a.heaps.last();
    let z = b.heaps.last();
    let d = a.active.slots[11].value as int;
    &&& z.used() == h.used()+68 && z.active()+h.words()[d]@.len() == h.active()+68
    &&& z.words()[d]@.len() == 3
    &&& b.active.vm.fuel + (if k < 8 {310int} else {320int}) == a.active.vm.fuel
}

impl ColumnVisit {
    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>, next: RowPoint) -> bool {
        let m = self.math;
        &&& self.head.steps(fs,id,self.start,m.start) && m.start.active.vm.frame.pc == 23
        &&& m.at.len() >= 120 && m.steps(fs,id) && m.writes(fs,id)
        &&& self.strings.steps(fs,id,bytes,m)
        &&& m.at[108].moved(fs,seq![],m.at[109],self.sums)
        &&& m.at[111].moved(fs,seq![],m.at[112],self.pairs)
        &&& m.at[118].moved(fs,seq![],m.at[119],self.flags)
        &&& self.tail.steps(fs,id,m.at[119],next)
    }

    proof fn build_text(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, b: RowPoint, k: nat)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes,b), k <= 16,
            self.start.active.id == id, self.start.active.vm.frame.pc == 16,
            self.start.active.slots.len() == 15, self.start.active.slots[3].value == k,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            column_tables(self.start),
        ensures k < 16, self.math.uses(fs,id), ({
            let m = self.math;
            let a = self.start;
            let p = m.at[97];
            let l = p.active.slots;
            let h = a.heaps.last();
            let z = p.heaps.last();
            let n = h.words().len() as int;
            let d = l[11].value as int;
            &&& m.start.active.id == id && m.start.active.slots.len() == 15
            &&& m.start.active.slots[3].value == k
            &&& m.start.active.vm.stack.len() == m.start.active.vm.frame.base
            &&& column_frame(a,p) && p.active.vm.fuel + (if k < 8 {258int} else {268int}) == a.active.vm.fuel
            &&& p.heaps.len() > 0 && z.valid() && l[3].value == k
            &&& l[12].value == n+1 && l[13].value == n && z.words().len() == n+4
            &&& z.words()[n]@ == column_operator(k as u64) + sel_digits(k as u64,3)
            &&& z.words()[n+1]@ == column_witness(k as u64) && z.words()[d]@.len() == 3
            &&& z.used() == h.used()+48 && z.active()+h.words()[d]@.len() == h.active()+48
            &&& forall |j:int| 0 <= j < n && j != d ==> #[trigger] column_kept(a,p,j)
        }),
    {
        reveal(ColumnVisit::steps);
        let a = self.start;
        let m = self.math;
        self.head.test(fs,id,16,119,3,16,a,m.start);
        assert(k < 16);
        m.advance(fs,id);
        self.strings.advance(fs,parent,id,bytes,m);
        let p = m.at[97];
        let d = a.active.slots[11].value as int;
        assert(column_frame(a,p));
        assert(m.ready(id,88) && m.ready(id,97));
        assert forall |j:int| 0 <= j < a.heaps.last().words().len() && j != d implies
            #[trigger] column_kept(a,p,j) by {
            assert(p.heaps.last().words()[j] == m.start.heaps.last().words()[j]);
        }
    }

    proof fn complete_text(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, b: RowPoint, k: nat)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes,b), k <= 16,
            self.start.active.id == id, self.start.active.vm.frame.pc == 16,
            self.start.active.slots.len() == 15, self.start.active.slots[3].value == k,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            column_tables(self.start),
        ensures k < 16, self.math.uses(fs,id), ({
            let m = self.math;
            let a = self.start;
            let p = m.at[106];
            let l = p.active.slots;
            let h = a.heaps.last();
            let z = p.heaps.last();
            let d = l[11].value as int;
            &&& m.start.active.id == id && m.start.active.slots.len() == 15
            &&& m.start.active.slots[3].value == k
            &&& m.start.active.vm.stack.len() == m.start.active.vm.frame.base
            &&& column_frame(a,p) && p.active.vm.fuel + (if k < 8 {278int} else {288int}) == a.active.vm.fuel
            &&& p.heaps.len() > 0 && z.valid() && l[3].value == k && l == m.at[97].active.slots
            &&& l[12].value == h.words().len()+1 && l[13].value == h.words().len()
            &&& column_value(z,k as int,l[12].value,l[13].value)
            &&& z.words().len() == h.words().len()+4 && z.words()[d]@.len() == 3
            &&& z.used() == h.used()+65 && z.active()+h.words()[d]@.len() == h.active()+65
            &&& forall |j:int| 0 <= j < h.words().len() && j != d ==> #[trigger] column_kept(a,p,j)
        }),
    {
        reveal(ColumnVisit::steps);
        self.build_text(fs,parent,id,bytes,b,k);
        let m = self.math;
        let a = self.start;
        let h = a.heaps.last();
        let n = h.words().len() as int;
        let t = a.active.slots[14].value as int;
        let d = a.active.slots[11].value as int;
        let ix = column_index(k as u64) as int;
        let p = m.at[97];
        let w = p.heaps.last();
        let z = m.at[106].heaps.last();
        m.append_sound(fs,id);
        assert(ColumnInit::argument(h,t,ix));
        assert(column_kept(a,p,t) && column_kept(a,p,t+1+ix));
        assert(w.words()[t]@[ix] == t+1+ix && w.words()[t+1+ix]@ == arg_bytes(ix));
        assert(z.words()[n]@ == column_proof(k as u64));
        assert(z.words()[n+1] == w.words()[n+1] && z.words()[d] == w.words()[d]);
        assert forall |j:int| 0 <= j < n && j != d implies #[trigger] column_kept(a,m.at[106],j) by {
            assert(column_kept(a,p,j));
            assert(z.words()[j] == w.words()[j]);
        }
    }

    proof fn advance(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, b: RowPoint, k: nat)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,id,bytes,b), k <= 16,
            self.start.active.id == id, self.start.active.vm.frame.pc == 16,
            self.start.active.slots.len() == 15, self.start.active.slots[3].value == k,
            self.start.active.vm.stack.len() == self.start.active.vm.frame.base,
            column_tables(self.start),
        ensures k < 16, column_preserved(self.start,b), column_tables(b), column_growth(self.start,b,k),
            b.active.vm.frame.pc == 16, b.active.slots[3].value == k+1,
            column_words(b,0) == column_words(self.start,0).push(self.math.at[97].active.slots[12].value),
            column_words(b,1) == column_words(self.start,1).push(self.math.at[97].active.slots[13].value),
            column_words(b,2) == column_words(self.start,2).push(column_index(k as u64)),
            self.math.at[97].active.slots[13].value == self.start.heaps.last().words().len(),
            self.math.at[97].active.slots[12].value == self.start.heaps.last().words().len()+1,
            column_value(b.heaps.last(),k as int,self.math.at[97].active.slots[12].value,
                self.math.at[97].active.slots[13].value),
    {
        reveal(ColumnVisit::steps);
        self.complete_text(fs,parent,id,bytes,b,k);
        let a = self.start;
        let m = self.math;
        let p = m.at[106];
        let l = m.at[97].active.slots;
        let n = a.heaps.last().words().len() as int;
        let t = l[0].value as int;
        let u = l[1].value as int;
        let v = l[2].value as int;
        let d = l[11].value as int;
        let h = p.heaps.last();
        assert(column_kept(a,p,t) && column_kept(a,p,u) && column_kept(a,p,v));
        m.publish(fs,id,self.sums,self.pairs,self.flags);
        let x = m.at[109].heaps.last();
        let y = m.at[112].heaps.last();
        let z = m.at[119].heaps.last();
        assert(x.words()[u] == h.words()[u] && x.words()[v] == h.words()[v]);
        assert(y.words()[t] == x.words()[t] && y.words()[v] == x.words()[v]);
        assert(z.words()[t] == y.words()[t] && z.words()[u] == y.words()[u]);
        self.tail.increment(fs,id,16,119,3,16,m.at[119],b);
        assert forall |j:int| 0 <= j < n+4 && (j < t || j > v) implies #[trigger] column_kept(p,b,j) by {
            assert(x.words()[j] == h.words()[j]);
            assert(y.words()[j] == x.words()[j]);
            assert(z.words()[j] == y.words()[j]);
        }
        assert(column_kept(p,b,n) && column_kept(p,b,n+1) && column_kept(p,b,d));
        assert forall |j:int| 0 <= j < n && (j < t || j > v) && j != d implies #[trigger] column_kept(a,b,j) by {
            assert(column_kept(a,p,j) && column_kept(p,b,j));
        }
        assert(column_preserved(a,b));
        keep_arguments(a,b);
    }
}

pub struct ColumnLoop {
    pub start: RowPoint,
    pub visits: Seq<ColumnVisit>,
    pub stop: RowPoint,
    pub last: DivHead,
    pub zero: RowPoint,
    pub exit: RowPoint,
}

impl ColumnLoop {
    spec fn at(self, i: int) -> RowPoint {
        if i == self.visits.len() { self.stop } else { self.visits[i].start }
    }

    pub closed spec fn entry(self, id: usize) -> bool {
        let a = self.start;
        &&& a.active.id == id && a.active.vm.frame.pc == 16
        &&& a.active.vm.stack.len() == a.active.vm.frame.base
        &&& a.active.slots.len() == 15 && a.active.slots[3].value == 0 && column_tables(a)
        &&& column_words(a,0).len() == 0 && column_words(a,1).len() == 0 && column_words(a,2).len() == 0
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, bytes: Seq<u8>) -> bool {
        let x = self.zero;
        let y = self.exit;
        &&& self.start == self.at(0)
        &&& forall |i:int| 0 <= i < self.visits.len() ==>
            (#[trigger] self.visits[i]).steps(fs,id,bytes,self.at(i+1))
        &&& self.last.steps(fs,id,self.stop,x) && x.active.vm.frame.pc == 124
        &&& y.active.id == id && y.callers == x.callers && y.heaps == x.heaps
        &&& parse_local(fs,id,x.active.vm,y.active.vm,x.active.slots,y.active.slots)
    }

    spec fn matches_column(self, a: RowPoint, j: int) -> bool {
        let l = self.visits[j].math.at[97].active.slots;
        let p = self.start.heaps.last().words().len()+4*j;
        &&& l[13].value == p && l[12].value == p+1
        &&& column_words(a,0)[j] == l[12].value && column_words(a,1)[j] == l[13].value
        &&& column_words(a,2)[j] == column_index(j as u64)
        &&& a.active.slots[11].value < l[13].value
        &&& column_value(a.heaps.last(),j,l[12].value,l[13].value)
    }

    spec fn costs(self, a: RowPoint, k: nat) -> bool {
        let h = self.start.heaps.last();
        let z = a.heaps.last();
        let d = self.start.active.slots[11].value as int;
        &&& a.active.vm.fuel + 310*k + (if k > 8 {10*(k-8)} else {0int}) == self.start.active.vm.fuel
        &&& z.words().len() == h.words().len()+4*k && z.used() == h.used()+68*k
        &&& z.active()+h.words()[d]@.len() == h.active()+65*k+z.words()[d]@.len()
        &&& k > 0 ==> z.words()[d]@.len() == 3
    }

    pub closed spec fn contents(self, a: RowPoint, k: nat) -> bool {
        &&& self.costs(a,k)
        &&& column_frame(self.start,a) && column_tables(a) && a.active.slots[3].value == k
        &&& column_words(a,0).len() == k && column_words(a,1).len() == k && column_words(a,2).len() == k
        &&& forall |j:int| 0 <= j < k ==> #[trigger] self.matches_column(a,j)
        &&& forall |j:int| 0 <= j < self.start.active.slots[0].value ==> #[trigger] column_kept(self.start,a,j)
    }

    proof fn extend(self, a: RowPoint, b: RowPoint, k: nat)
        requires self.contents(a,k), k < self.visits.len(),
            column_preserved(a,b), column_tables(b), b.active.slots[3].value == k+1, column_growth(a,b,k),
            self.visits[k as int].math.at[97].active.slots[13].value == a.heaps.last().words().len(),
            self.visits[k as int].math.at[97].active.slots[12].value == a.heaps.last().words().len()+1,
            column_value(b.heaps.last(),k as int,self.visits[k as int].math.at[97].active.slots[12].value,
                self.visits[k as int].math.at[97].active.slots[13].value),
            column_words(b,0) == column_words(a,0).push(self.visits[k as int].math.at[97].active.slots[12].value),
            column_words(b,1) == column_words(a,1).push(self.visits[k as int].math.at[97].active.slots[13].value),
            column_words(b,2) == column_words(a,2).push(column_index(k as u64)),
        ensures self.contents(b,k+1),
    {
        assert forall |j:int| 0 <= j < self.start.active.slots[0].value implies
            #[trigger] column_kept(self.start,b,j) by {
            assert(column_kept(self.start,a,j) && column_kept(a,b,j));
        }
        assert forall |j:int| 0 <= j < k+1 implies #[trigger] self.matches_column(b,j) by {
            if j < k {
                assert(self.matches_column(a,j));
                let l = self.visits[j].math.at[97].active.slots;
                assert(column_kept(a,b,l[12].value as int));
                assert(column_kept(a,b,l[13].value as int));
            } else {
                assert(j == k);
            }
        }
    }

    proof fn prefix(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>, k: nat)
        requires column_call_code(fs,parent,id,bytes), self.entry(id), self.steps(fs,id,bytes), k <= self.visits.len(),
        ensures k <= 16, self.at(k as int).active.vm.frame.pc == 16, self.contents(self.at(k as int),k),
        decreases k,
    {
        if k > 0 {
            self.prefix(fs,parent,id,bytes,(k-1) as nat);
            let v = self.visits[k-1];
            let b = self.at(k as int);
            assert(v.steps(fs,id,bytes,b));
            v.advance(fs,parent,id,bytes,b,(k-1) as nat);
            self.extend(v.start,b,(k-1) as nat);
        }
    }

    /// Count visits from the real guard and back edge, including the final
    /// break. The trace length is not supplied by the caller.
    pub proof fn finish(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>)
        requires column_call_code(fs,parent,id,bytes), self.entry(id), self.steps(fs,id,bytes),
        ensures self.visits.len() == 16, self.contents(self.stop,16),
            self.exit.heaps == self.stop.heaps, self.exit.callers == self.start.callers,
            self.exit.active.id == id, self.exit.active.slots == self.stop.active.slots,
            self.exit.active.vm.frame.pc == 125, self.exit.active.kind(fs) == Kind::Finish,
            self.exit.active.vm.stack == self.start.active.vm.stack.push(ReplayWord { value: 0, origin: None }),
            self.exit.active.vm.fuel + 9 == self.stop.active.vm.fuel,
    {
        self.prefix(fs,parent,id,bytes,self.visits.len());
        self.last.test(fs,id,16,119,3,16,self.stop,self.zero);
    }
}

/// Parent PC 6 through PC 23. The child loop proves its own visit count.
pub struct ColumnCall {
    pub buffers: ColumnBuffers,
    pub read: Seq<ReplayState>,
    pub caller: RowPoint,
    pub init: ColumnInit,
    pub body: ColumnLoop,
    pub resumed: RowPoint,
    pub dropped: ReplayState,
    pub next: RowPoint,
}

impl ColumnCall {
    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>) -> bool {
        let a = self.buffers.next;
        let l = a.active.slots;
        let b = self.caller;
        let r = self.resumed;
        &&& self.buffers.steps(fs,parent) && self.read.len() == 2
        &&& parse_local(fs,parent,a.active.vm,self.read[0],l,l)
        &&& parse_local(fs,parent,self.read[0],self.read[1],l,l)
        &&& parse_local(fs,parent,self.read[1],b.active.vm,l,b.active.slots)
        &&& b.active.id == parent && b.callers == a.callers && b.heaps == a.heaps
        &&& b.call(fs,self.init.at[0]) && self.init.steps(fs,id,bytes)
        &&& self.init.at[16] == self.body.start && self.body.steps(fs,id,bytes)
        &&& self.body.exit.resume(fs,r)
        &&& r.moved(fs,seq![],self.next,self.dropped)
        &&& crate::procedure::data_effect(r.active.kind(fs),PRIMITIVES@,r.active.vm.frame.base,
            r.active.vm.stack,r.active.vm.fuel,self.dropped.stack,self.dropped.fuel)
    }

    proof fn transfer(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,parent,id,bytes),
            self.buffers.start.active.slots.len() == 36,
            self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base,
        ensures ({
            let a = self.buffers.next;
            let c = self.caller;
            let l = a.active.slots;
            let b = self.init.at[0];
            &&& self.buffers.steps(fs,parent)
            &&& c.active.id == parent && c.active.slots == l && c.active.vm.frame.pc == 21
            &&& c.active.vm.frame.base == a.active.vm.frame.base
            &&& c.active.vm.frame.depth == a.active.vm.frame.depth
            &&& c.callers == a.callers && b.callers == c.callers.push(c.active)
            &&& b.active.id == id && b.active.vm.frame.pc == 0 && b.active.vm.stack == a.active.vm.stack
            &&& b.active.vm.frame.base == a.active.vm.stack.len() && b.active.slots.len() == 15
            &&& b.active.slots[0] == l[25] && b.active.slots[1] == l[26] && b.active.slots[2] == l[27]
            &&& b.active.slots[3].value == 0 && b.heaps == a.heaps && b.active.vm.fuel+6 == a.active.vm.fuel
        }),
    {
        reveal(ColumnCall::steps);
        self.buffers.advance(fs,parent);
        let a = self.buffers.next;
        let c = self.caller;
        let s = a.active.vm.stack;
        let l = a.active.slots;
        let first = self.init.at[0];
        assert(self.read[0].frame.pc == 19 && self.read[0].stack == s.push(l[25]));
        assert(self.read[1].frame.pc == 20 && self.read[1].stack == self.read[0].stack.push(l[26]));
        assert(c.active.vm.frame.pc == 21 && c.active.vm.stack == self.read[1].stack.push(l[27]));
        assert(first.active.id == id && first.active.vm.frame.base == s.len());
        assert(ext_equal(c.active.vm.stack.take(s.len() as int),s));
        assert(first.active.slots[0] == l[25] && first.active.slots[1] == l[26]
            && first.active.slots[2] == l[27] && first.active.slots[3].value == 0);
    }

    proof fn prepare(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,parent,id,bytes),
            self.buffers.start.active.slots.len() == 36,
            self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base,
        ensures ({
            let a = self.buffers.start;
            let c = self.caller;
            let l = c.active.slots;
            let b = self.body.start;
            let n = a.heaps.last().words().len() as int;
            let h = b.heaps.last();
            &&& 0 < n
            &&& c.active.id == parent && c.callers == a.callers && l == self.buffers.next.active.slots
            &&& c.active.vm.frame.pc == 21 && c.active.vm.frame.base == a.active.vm.frame.base
            &&& c.active.vm.frame.depth == a.active.vm.frame.depth
            &&& l.len() == 36 && l[25].value == n+3 && l[26].value == n+4 && l[27].value == n+5
            &&& self.body.entry(id) && b.callers == c.callers.push(c.active)
            &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.fuel+50 == a.active.vm.fuel
            &&& b.active.slots[0] == l[25] && b.active.slots[1] == l[26] && b.active.slots[2] == l[27]
            &&& b.active.slots[14].value == n+6 && b.active.slots[11].value == n+11
            &&& h.words().len() == n+12 && h.words()[n+11]@.len() == 0
            &&& h.words()[n+6]@.len() == 4 && h.used() == a.heaps.last().used()+72
            &&& h.active() == a.heaps.last().active()+72
            &&& forall |j:int| 0 <= j < n+3 ==> #[trigger] column_kept(self.buffers.next,b,j)
            &&& forall |j:int| 0 <= j < 4 ==> (#[trigger] h.words()[n+7+j])@ == arg_bytes(j)
                && h.words()[n+6]@[j] == n+7+j
        }),
    {
        self.transfer(fs,parent,id,bytes);
        self.buffers.advance(fs,parent);
        assert(self.init.steps(fs,id,bytes) && self.init.at[16] == self.body.start) by {
            reveal(ColumnCall::steps);
        }
        let a = self.buffers.next;
        let c = self.caller;
        let first = self.init.at[0];
        self.init.finish(fs,parent,id,bytes);
        let n = self.buffers.start.heaps.last().words().len() as int;
        let h = self.body.start.heaps.last();
        crate::buffer_rules::replay_limits();
        assert(n+12 <= u64::MAX);
        assert(h.words()[n+3] == a.heaps.last().words()[n+3]);
        assert(h.words()[n+4] == a.heaps.last().words()[n+4]);
        assert(h.words()[n+5] == a.heaps.last().words()[n+5]);
        assert forall |j:int| 0 <= j < n+3 implies #[trigger] column_kept(a,self.body.start,j) by {
            assert(h.words()[j] == first.heaps.last().words()[j]);
        }
        assert forall |i:int| 0 <= i < 4 implies #[trigger] ColumnInit::argument(h,n+6,i) by {
            let q = first.heaps.last().words().len() as int;
            assert(q == n+6);
            assert(h.words()[q+1+i]@ == arg_bytes(i));
        }
        assert(column_tables(self.body.start));
        assert(self.body.entry(id));
        let b = self.body.start;
        assert(b.callers == c.callers.push(c.active));
        assert(b.active.vm.fuel+50 == self.buffers.start.active.vm.fuel);
        assert(b.active.slots[14].value == n+6 && b.active.slots[11].value == n+11);
        assert(h.words().len() == n+12 && h.words()[n+11]@.len() == 0);
        assert(h.words()[n+6]@.len() == 4 && h.used() == self.buffers.start.heaps.last().used()+72);
        assert forall |j:int| 0 <= j < 4 implies (#[trigger] h.words()[n+7+j])@ == arg_bytes(j)
            && h.words()[n+6]@[j] == n+7+j by {
            let q = first.heaps.last().words().len() as int;
            assert(q == n+6);
            assert(h.words()[q+1+j]@ == arg_bytes(j));
        }
    }

    proof fn restore(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,parent,id,bytes),
            self.buffers.start.active.slots.len() == 36,
            self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base,
            self.body.exit.callers == self.caller.callers.push(self.caller.active),
            self.body.exit.active.vm.stack == self.buffers.start.active.vm.stack.push(arg(0)),
            self.caller.callers == self.buffers.start.callers, self.caller.active.id == parent,
            self.caller.active.vm.frame.pc == 21,
            self.caller.active.vm.frame.base == self.buffers.start.active.vm.frame.base,
            self.caller.active.vm.frame.depth == self.buffers.start.active.vm.frame.depth,
        ensures ({
            let a = self.buffers.start;
            let b = self.next;
            &&& b.callers == a.callers && b.active.id == parent && b.active.vm.frame.pc == 23
            &&& b.active.vm.stack == a.active.vm.stack && b.active.slots == self.caller.active.slots
            &&& b.active.vm.frame.base == a.active.vm.frame.base && b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.fuel+2 == self.body.exit.active.vm.fuel
            &&& b.heaps == self.body.exit.heaps
        }),
    {
        reveal(ColumnCall::steps);
        let a = self.buffers.start;
        let b = self.next;
        let s = a.active.vm.stack;
        let c = self.caller;
        let r = self.resumed;
        let e = self.body.exit;
        assert(e.callers.last() == c.active && e.callers.drop_last() == a.callers);
        assert(r.active.vm.frame.pc == 22 && r.active.vm.stack == s.push(arg(0)));
        assert(r.active.kind(fs) == Kind::Op(22));
        crate::audit_rules::drop_row();
        assert(ext_equal(r.active.vm.stack.take(s.len() as int),s));
    }

    proof fn saved_buffers(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,parent,id,bytes),
            self.buffers.start.active.slots.len() == 36,
            self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base,
            self.body.contents(self.body.stop,16), self.next.heaps == self.body.stop.heaps,
            self.next.active.slots == self.buffers.next.active.slots,
        ensures ({
            let a = self.buffers.start.heaps.last();
            let z = self.next.heaps.last();
            let n = a.words().len() as int;
            let l = self.next.active.slots;
            &&& l[20].value == n && l[23].value == n+1 && l[24].value == n+2
            &&& l[25].value == n+3 && l[26].value == n+4 && l[27].value == n+5
            &&& forall |j:int| 0 <= j < n ==> #[trigger] z.words()[j] == a.words()[j]
            &&& forall |j:int| n <= j < n+3 ==> (#[trigger] z.words()[j])@.len() == 0
        }),
    {
        self.prepare(fs,parent,id,bytes);
        assert(self.buffers.steps(fs,parent)) by { reveal(ColumnCall::steps); }
        self.buffers.advance(fs,parent);
        let a = self.buffers.start.heaps.last();
        let z = self.next.heaps.last();
        let n = a.words().len() as int;
        let h = self.buffers.next.heaps.last();
        assert forall |j:int| 0 <= j < n+3 implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(column_kept(self.buffers.next,self.body.start,j));
            assert(column_kept(self.body.start,self.body.stop,j));
        }
    }

    /// On return, the parent has the original stack and saved locals.
    /// Read each published column through the parent's own handles.
    #[verifier::spinoff_prover]
    pub proof fn finish(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,parent,id,bytes),
            self.buffers.start.active.slots.len() == 36,
            self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base,
        ensures ({
            let a = self.buffers.start;
            let b = self.next;
            let h = b.heaps.last();
            let l = b.active.slots;
            let t = l[25].value as int;
            let u = l[26].value as int;
            let v = l[27].value as int;
            let n = a.heaps.last().words().len() as int;
            &&& 0 < n && l[20].value == n && l[23].value == n+1 && l[24].value == n+2
            &&& t == n+3 && u == n+4 && v == n+5
            &&& forall |j:int| 0 <= j < n ==> #[trigger] h.words()[j] == a.heaps.last().words()[j]
            &&& forall |j:int| n <= j < n+3 ==> (#[trigger] h.words()[j])@.len() == 0
            &&& b.callers == a.callers && b.active.id == parent && b.active.vm.frame.pc == 23
            &&& b.active.vm.stack == a.active.vm.stack && b.active.slots == self.buffers.next.active.slots
            &&& b.active.vm.frame.base == a.active.vm.frame.base && b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& self.body.start.active.vm.fuel+50 == a.active.vm.fuel
            &&& b.active.vm.fuel+11 == self.body.stop.active.vm.fuel
            &&& b.active.vm.fuel+5101 == a.active.vm.fuel
            &&& h.used() == a.heaps.last().used()+1160 && h.words().len() == a.heaps.last().words().len()+76
            &&& h.active() == self.body.start.heaps.last().active()+1043
            &&& h.active() == a.heaps.last().active()+1115
            &&& b.heaps == self.body.stop.heaps && b.heaps.len() > 0 && h.valid()
            &&& self.body.visits.len() == 16 && l.len() == 36 && 0 < t < u < v < h.words().len()
            &&& h.words()[t]@.len() == 16 && h.words()[u]@.len() == 16 && h.words()[v]@.len() == 16
            &&& forall |j:int| 0 <= j < 16 ==> ({
                let m = (#[trigger] self.body.visits[j]).math.at[97].active.slots;
                &&& h.words()[u]@[j] == n+12+4*j && h.words()[t]@[j] == n+13+4*j
                &&& h.words()[t]@[j] == m[12].value && h.words()[u]@[j] == m[13].value
                &&& h.words()[v]@[j] == column_index(j as u64)
                &&& column_value(h,j,h.words()[t]@[j],h.words()[u]@[j])
            })
        }),
    {
        self.prepare(fs,parent,id,bytes);
        assert(self.body.steps(fs,id,bytes)) by { reveal(ColumnCall::steps); }
        self.body.finish(fs,parent,id,bytes);
        self.restore(fs,parent,id,bytes);
        self.saved_buffers(fs,parent,id,bytes);
        let n = self.buffers.start.heaps.last().words().len() as int;
        let b = self.next;
        let l = b.active.slots;
        let t = l[25].value as int;
        let u = l[26].value as int;
        let v = l[27].value as int;
        let h = b.heaps.last();
        assert forall |j:int| 0 <= j < 16 implies ({
            let m = (#[trigger] self.body.visits[j]).math.at[97].active.slots;
            &&& h.words()[u]@[j] == n+12+4*j && h.words()[t]@[j] == n+13+4*j
            &&& h.words()[t]@[j] == m[12].value && h.words()[u]@[j] == m[13].value
            &&& h.words()[v]@[j] == column_index(j as u64)
            &&& column_value(h,j,h.words()[t]@[j],h.words()[u]@[j])
        }) by {
            assert(self.body.matches_column(self.body.stop,j));
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {

/// The two extensions can append new references to sums and pairs, and
/// two-bit flags to the third table. Other writes need a new destination.
pub open spec fn column_destination(kind: Kind, stack: Seq<ReplayWord>, base: usize,
    sums: u64, limit: nat, count: nat) -> bool {
    let n = stack.len();
    let dst = stack[n-2].value;
    let val = stack.last().value;
    outside_fields(kind,stack,base,0,limit) || (
        kind == Kind::Op(16) && base+2 <= n && sums <= dst <= sums+2
        && if dst == sums+2 { val < 4 } else { limit <= val < count }
    )
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == column_destination(kind,stack@,base,sums,limit as nat,count as nat),
))]
pub fn check_column_destination(kind: Kind, stack: &[ReplayWord], base: usize,
    sums: u64, limit: usize, count: usize) -> bool {
    if check_destination(kind,stack,base,0,limit) { return true; }
    if !matches!(kind,Kind::Op(16)) || stack.len() < 2 || stack.len()-2 < base { return false; }
    let dst = stack[stack.len()-2].value;
    let val = stack[stack.len()-1].value;
    if dst < sums || dst-sums > 2 { return false; }
    if dst-sums == 2 { val < 4 } else { limit as u64 <= val && val < count as u64 }
}

#[cfg(verus_keep_ghost)]
verus! {
/// Existing table cells retain their indices. Newly appended entries are
/// either two-bit flags or references allocated after the column builder.
pub open spec fn extended_table(a: ReplayHeap, z: ReplayHeap, t: int, flags: bool) -> bool {
    let old = a.words()[t]@;
    let now = z.words()[t]@;
    &&& old.len() <= now.len()
    &&& forall |i:int| 0 <= i < old.len() ==> #[trigger] now[i] == old[i]
    &&& forall |i:int| old.len() <= i < now.len() ==> {
        let v = #[trigger] now[i];
        if flags { v < 4 } else { a.words().len() <= v < z.words().len() }
    }
}

pub open spec fn extended_columns(a: ReplayHeap, z: ReplayHeap, sums: u64) -> bool {
    let t = sums as int;
    &&& a.valid() && z.valid() && 0 < t && t+2 < a.words().len() <= z.words().len()
    &&& forall |j:int| 0 <= j < a.words().len() && (j < t || t+2 < j)
        ==> #[trigger] z.words()[j] == a.words()[j]
    &&& extended_table(a,z,t,false)
    &&& extended_table(a,z,t+1,false)
    &&& extended_table(a,z,t+2,true)
}

proof fn extend_one_table(a: ReplayHeap, h: ReplayHeap, z: ReplayHeap, t: int, flags: bool)
    requires extended_table(a,h,t,flags), h.words().len() <= z.words().len(),
        h.words()[t] == z.words()[t] || ({
            let w = z.words()[t]@;
            &&& w.len() > 0 && w == h.words()[t]@.push(w.last())
            &&& if flags { w.last() < 4 } else { a.words().len() <= w.last() < h.words().len() }
        }),
    ensures extended_table(a,z,t,flags),
{
    let old = a.words()[t]@;
    let cur = h.words()[t]@;
    let now = z.words()[t]@;
    assert forall |i:int| old.len() <= i < now.len() implies {
        let v = #[trigger] now[i];
        if flags { v < 4 } else { a.words().len() <= v < z.words().len() }
    } by {
        if i < cur.len() { assert(now[i] == cur[i]); }
        else { assert(now[i] == now.last()); }
    }
    assert forall |i:int| 0 <= i < old.len() implies #[trigger] now[i] == old[i] by {
        assert(now[i] == cur[i]);
    }
}

/// A push can fail after popping operands. The heap is then unchanged.
proof fn extension_push(k: Kind, bytes: Seq<u8>, h: ReplayHeap, z: ReplayHeap, base: usize,
    stack: Seq<ReplayWord>, post: Seq<ReplayWord>, fuel: usize, left: usize,
    out: Result<(),crate::procedure::DataFault<crate::procedure::BufferFault>>)
    requires k == Kind::Op(16), h.valid(), stack.len() >= base+2,
        buffer_transition(k,bytes,&h,&z,base,stack,post,fuel,left,out),
    ensures h == z || ({
        let t = stack[stack.len()-2].value as int;
        &&& 0 < t < h.words().len()
        &&& h.edited(&z,t as usize,h.words()[t]@.push(stack.last().value))
    }),
{
    if h != z {
        buffer_arity(k);
        let r = choose |r| #[trigger] buffer_completion(k,bytes,&h,&z,stack,post,fuel,left,r,out);
        let n = stack.len() as int;
        let args = stack.subrange(n-2,n);
        assert(buffer_effect(k,bytes,&h,&z,args,r));
        assert(args[0] == stack[n-2] && args[1] == stack.last());
    }
}

/// Apply the buffer_step postcondition on either exit. Keep the initial
/// limit across both calls, including edits inside nested helpers.
pub proof fn extend_columns(a: ReplayHeap, h: ReplayHeap, z: ReplayHeap, sums: u64,
    k: Kind, bytes: Seq<u8>, base: usize, stack: Seq<ReplayWord>, post: Seq<ReplayWord>,
    fuel: usize, left: usize,
    result: Option<Result<(),crate::procedure::DataFault<crate::procedure::BufferFault>>>)
    requires extended_columns(a,h,sums), z.valid(),
        column_destination(k,stack,base,sums,a.words().len(),h.words().len()),
        result.is_some() == buffer_kind(k),
        result.is_none() ==> h == z,
        result.is_some() ==> buffer_transition(k,bytes,&h,&z,base,stack,post,fuel,left,result.unwrap()),
    ensures extended_columns(a,z,sums),
{
    if let Some(out) = result {
        let limit = a.words().len();
        let t = sums as int;
        if outside_fields(k,stack,base,0,limit) {
            keep_transition(k,bytes,&h,&z,base,stack,post,fuel,left,out,0,limit);
            assert(h.words()[t] == z.words()[t] && h.words()[t+1] == z.words()[t+1]
                && h.words()[t+2] == z.words()[t+2]);
        } else {
            extension_push(k,bytes,h,z,base,stack,post,fuel,left,out);
            let d = stack[stack.len()-2].value as int;
            if h != z {
                assert(z.words()[d]@.last() == stack.last().value);
            }
        }
        assert forall |j:int| 0 <= j < limit && (j < t || t+2 < j)
            implies #[trigger] z.words()[j] == a.words()[j] by {
            assert(z.words()[j] == h.words()[j]);
        }
        extend_one_table(a,h,z,t,false);
        extend_one_table(a,h,z,t+1,false);
        extend_one_table(a,h,z,t+2,true);
    }
}

impl ColumnCall {
    pub open spec fn published_column(self, z: ReplayHeap, j: int) -> bool {
        let n = self.buffers.start.heaps.last().words().len() as int;
        let l = self.next.active.slots;
        let sum = z.words()[l[25].value as int]@[j];
        let sound = z.words()[l[26].value as int]@[j];
        &&& sound == n+12+4*j && sum == n+13+4*j
        &&& z.words()[l[27].value as int]@[j] == column_index(j as u64)
        &&& column_value(z,j,sum,sound)
    }

    /// The first sixteen records survive expansion, including all the
    /// strings behind the handles, not just the three arrays of numbers.
    #[verifier::spinoff_prover]
    pub proof fn published(self, fs: Seq<Function>, parent: usize, id: usize,
        bytes: Seq<u8>, z: ReplayHeap)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,parent,id,bytes),
            self.buffers.start.active.slots.len() == 36,
            self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base,
            extended_columns(self.next.heaps.last(),z,self.next.active.slots[25].value),
        ensures ({
            let a = self.buffers.start;
            let n = a.heaps.last().words().len() as int;
            let l = self.next.active.slots;
            let t = l[25].value as int;
            let u = l[26].value as int;
            let v = l[27].value as int;
            &&& 0 < n && n+76 <= z.words().len() && z.valid()
            &&& l[23].value == n+1 && l[24].value == n+2
            &&& t == n+3 && u == n+4 && v == n+5
            &&& z.words()[n+1]@.len() == 0 && z.words()[n+2]@.len() == 0
            &&& 16 <= z.words()[t]@.len() && 16 <= z.words()[u]@.len() && 16 <= z.words()[v]@.len()
        }),
        forall |j:int| 0 <= j < 16 ==> #[trigger] self.published_column(z,j),
        forall |j:int| 16 <= j < z.words()[self.next.active.slots[27].value as int]@.len() ==>
            #[trigger] z.words()[self.next.active.slots[27].value as int]@[j] < 4,
    {
        self.finish(fs,parent,id,bytes);
        let a = self.next.heaps.last();
        let l = self.next.active.slots;
        let t = l[25].value as int;
        let u = l[26].value as int;
        let v = l[27].value as int;
        let n = self.buffers.start.heaps.last().words().len() as int;
        assert(0 < n && n+76 <= z.words().len() && z.valid());
        assert(l[23].value == n+1 && l[24].value == n+2);
        assert(t == n+3 && u == n+4 && v == n+5);
        assert(z.words()[n+1] == a.words()[n+1] && z.words()[n+2] == a.words()[n+2]);
        assert(z.words()[n+1]@.len() == 0 && z.words()[n+2]@.len() == 0);
        assert(extended_table(a,z,t,false) && extended_table(a,z,u,false)
            && extended_table(a,z,v,true));
        assert(16 <= z.words()[t]@.len() && 16 <= z.words()[u]@.len() && 16 <= z.words()[v]@.len());
        assert(a.words()[v]@.len() == 16);
        assert forall |j:int| 16 <= j < z.words()[v]@.len() implies
            #[trigger] z.words()[v]@[j] < 4 by {
            assert(a.words()[v]@.len() <= j);
        }
        assert forall |j:int| 0 <= j < 16 implies #[trigger] self.published_column(z,j) by {
            let m = self.body.visits[j].math.at[97].active.slots;
            assert(a.words()[t]@[j] == m[12].value);
            assert(z.words()[t]@[j] == a.words()[t]@[j]);
            assert(z.words()[u]@[j] == a.words()[u]@[j]);
            assert(z.words()[v]@[j] == a.words()[v]@[j]);
            assert(z.words()[n+12+4*j] == a.words()[n+12+4*j]);
            assert(z.words()[n+13+4*j] == a.words()[n+13+4*j]);
        }
    }
}

/// These are the heap effects of the VM in execution order. The destination
/// test uses the same initial boundary in both extensions. A failure can be
/// the last effect but cannot justify the execution of another instruction.
pub struct ColumnEffect {
    pub kind: Kind,
    pub base: usize,
    pub stack: Seq<ReplayWord>,
    pub post: Seq<ReplayWord>,
    pub fuel: usize,
    pub left: usize,
    pub out: Result<(),crate::procedure::DataFault<crate::procedure::BufferFault>>,
    pub next: ReplayHeap,
}

impl ColumnEffect {
    pub open spec fn checked(self, bytes: Seq<u8>, sums: u64, limit: nat, h: ReplayHeap) -> bool {
        &&& self.next.valid() && buffer_kind(self.kind)
        &&& column_destination(self.kind,self.stack,self.base,sums,limit,h.words().len())
        &&& buffer_transition(self.kind,bytes,&h,&self.next,self.base,self.stack,self.post,
            self.fuel,self.left,self.out)
    }
}

pub open spec fn extended_heap(a: ReplayHeap, log: Seq<ColumnEffect>, n: nat) -> ReplayHeap {
    if n == 0 { a } else { log[n-1].next }
}

pub open spec fn extensions(a: ReplayHeap, bytes: Seq<u8>, sums: u64, log: Seq<ColumnEffect>) -> bool {
    forall |i:int| 0 <= i < log.len() ==> {
        let e = #[trigger] log[i];
        &&& e.checked(bytes,sums,a.words().len(),extended_heap(a,log,i as nat))
        &&& i+1 < log.len() ==> e.out.is_ok()
    }
}

pub proof fn keep_columns(a: ReplayHeap, bytes: Seq<u8>, sums: u64, log: Seq<ColumnEffect>, n: nat)
    requires a.valid(), 0 < sums && sums+2 < a.words().len(), extensions(a,bytes,sums,log),
        n <= log.len(),
    ensures extended_columns(a,extended_heap(a,log,n),sums),
    decreases n,
{
    if n > 0 {
        let i = (n-1) as nat;
        keep_columns(a,bytes,sums,log,i);
        let e = log[i as int];
        let h = extended_heap(a,log,i);
        assert(e.checked(bytes,sums,a.words().len(),h));
        extend_columns(a,h,e.next,sums,e.kind,bytes,e.base,e.stack,e.post,e.fuel,e.left,Some(e.out));
    }
}

impl ColumnCall {
    /// Recover the division consumer's lookup preconditions from the actual
    /// first sixteen records and checked extension writes. Only the minimum
    /// lengths needed by each reader are required of the new suffixes.
    pub proof fn readers(self, fs: Seq<Function>, parent: usize, id: usize, bytes: Seq<u8>,
        z: ReplayHeap, keys: Seq<u64>)
        requires column_call_code(fs,parent,id,bytes), self.steps(fs,parent,id,bytes),
            self.buffers.start.active.slots.len() == 36,
            self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base,
            ({
                let a = self.next.heaps.last();
                let l = self.next.active.slots;
                &&& extended_columns(a,z,l[25].value)
                &&& 48 <= z.words()[l[25].value as int]@.len()
                &&& 42 <= z.words()[l[26].value as int]@.len()
                &&& forall |i:int| 0 <= i < keys.len() ==> #[trigger] keys[i] < z.words()[l[25].value as int]@.len()
            }),
        ensures ({
            let l = self.next.active.slots;
            let t = l[25].value;
            let u = l[26].value;
            &&& division_tables(&z,l[23].value,l[24].value,t,u)
            &&& cat_ready(&z,l[23].value,t,keys)
            &&& 0 < l[23].value < l[24].value < t < l[26].value < z.words().len()
            &&& forall |j:int| 0 <= j < z.words()[l[26].value as int]@.len() ==>
                l[26].value < (#[trigger] z.words()[l[26].value as int]@[j]) < z.words().len()
            &&& forall |i:int| 0 <= i < 16 ==> {
                let witness = #[trigger] z.words()[t as int]@[i];
                &&& column_value(z,i,witness,z.words()[u as int]@[i])
                &&& z.words()[l[27].value as int]@[i] == column_index(i as u64)
            }
        }),
    {
        self.finish(fs,parent,id,bytes);
        let l = self.next.active.slots;
        let a = self.next.heaps.last();
        let t = l[25].value;
        let u = l[26].value;
        self.published(fs,parent,id,bytes,z);
        let goal = l[23].value;
        let sound = l[24].value;
        let sums = z.words()[t as int]@;
        let pairs = z.words()[u as int]@;
        assert forall |j:int| 0 <= j < sums.len() implies
            sound < (#[trigger] sums[j]) < z.words().len() by {
            if j < 16 { assert(self.published_column(z,j)); }
            else { assert(a.words().len() <= sums[j] < z.words().len()); }
        }
        assert forall |j:int| 0 <= j < pairs.len() implies
            u < (#[trigger] pairs[j]) < z.words().len() by {
            if j < 16 { assert(self.published_column(z,j)); }
            else { assert(a.words().len() <= pairs[j] < z.words().len()); }
        }
        assert(div_table(&z,t,goal,sound,false));
        assert(div_table(&z,u,goal,sound,true));
        assert forall |i:int| 0 <= i < keys.len() implies {
            let j = #[trigger] keys[i];
            &&& j < sums.len() && 0 < sums[j as int] < z.words().len() && sums[j as int] != goal
        } by {
            assert(sound < sums[keys[i] as int] < z.words().len());
        }
        assert(cat_ready(&z,goal,t,keys));
        assert(division_tables(&z,goal,sound,t,u));
        assert forall |j:int| 0 <= j < 16 implies {
            let witness = #[trigger] sums[j];
            &&& column_value(z,j,witness,pairs[j])
            &&& z.words()[l[27].value as int]@[j] == column_index(j as u64)
        } by {
            assert(self.published_column(z,j));
        }
    }
}

/// In extra_tables the six-bit key has layout aa bb cc. The two
/// selectors used to build its string take alternating bits.
pub open spec fn pair_low(k: u64) -> u64 {
    ((k >> 2u64) & 4u64) | ((k >> 1u64) & 2u64) | (k & 1u64)
}

pub open spec fn pair_high(k: u64) -> u64 {
    ((k >> 3u64) & 4u64) | ((k >> 2u64) & 2u64) | ((k >> 1u64) & 1u64)
}

pub open spec fn pair_key(a: u64, b: u64, c: u64, i: u64) -> u64 {
    (((a >> i) & 3u64) << 4u64) | (((b >> i) & 3u64) << 2u64) | ((c >> i) & 3u64)
}

pub open spec fn sum_cell(a: u64, b: u64, c: u64, i: u64) -> u64 {
    (((a >> i) & 1u64) << 2u64) | (((b >> i) & 1u64) << 1u64) | ((c >> i) & 1u64)
}

pub proof fn pair_selectors(a: u64, b: u64, c: u64, i: u64)
    requires i < 63,
    ensures ({
        let k = pair_key(a,b,c,i);
        &&& k < 64 && pair_low(k) < 8 && pair_high(k) < 8
        &&& pair_low(k) == sum_cell(a,b,c,i)
        &&& pair_high(k) == sum_cell(a,b,c,(i+1) as u64)
    }),
{
    let k = pair_key(a,b,c,i);
    let lo = pair_low(k);
    let hi = pair_high(k);
    let x = a >> i;
    let y = b >> i;
    let z = c >> i;
    assert(k < 64 && lo < 8 && hi < 8
        && lo == (((x & 1u64) << 2u64) | ((y & 1u64) << 1u64) | (z & 1u64))
        && hi == ((((x >> 1u64) & 1u64) << 2u64) | (((y >> 1u64) & 1u64) << 1u64)
            | ((z >> 1u64) & 1u64))) by(bit_vector)
        requires k == (((x & 3u64) << 4u64) | ((y & 3u64) << 2u64) | (z & 3u64)),
            lo == (((k >> 2u64) & 4u64) | ((k >> 1u64) & 2u64) | (k & 1u64)),
            hi == (((k >> 3u64) & 4u64) | ((k >> 2u64) & 2u64) | ((k >> 1u64) & 1u64));
    assert((a >> i) >> 1u64 == a >> i.wrapping_add(1)
        && (b >> i) >> 1u64 == b >> i.wrapping_add(1)
        && (c >> i) >> 1u64 == c >> i.wrapping_add(1)) by(bit_vector) requires i < 63;
}

pub open spec fn sum_keys(a: u64, b: u64, c: u64, n: nat) -> Seq<u64> {
    Seq::new(n,|j:int| (48 + pair_key(a,b,c,(2*j) as u64)) as u64)
}

pub open spec fn sum_text(a: u64, b: u64, c: u64, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 { seq![] }
    else { sum_text(a,b,c,(n-1) as nat) + column_witness(sum_cell(a,b,c,(n-1) as u64)) }
}

/// Content obligation on the 64 entries created after the borrow columns.
/// The padding entry at 112 is not a pair and is excluded.
pub open spec fn sum_pairs(z: ReplayHeap, t: u64) -> bool {
    let entries = z.words()[t as int]@;
    &&& entries.len() >= 112
    &&& forall |k:u64| k < 64 ==> {
        let src = #[trigger] entries[48+k];
        z.words()[src as int]@ == column_witness(pair_low(k)) + column_witness(pair_high(k))
    }
}

proof fn pair_text(z: ReplayHeap, t: u64, a: u64, b: u64, c: u64, n: nat, j: nat)
    requires sum_pairs(z,t), j <= n <= 32,
    ensures cat_words(&z,t,sum_keys(a,b,c,n),j) == sum_text(a,b,c,2*j),
        forall |i:int| 0 <= i < j ==> 48 <= (#[trigger] sum_keys(a,b,c,n)[i]) < 112,
    decreases j,
{
    if j > 0 {
        pair_text(z,t,a,b,c,n,(j-1) as nat);
        let i = (2*(j-1)) as u64;
        pair_selectors(a,b,c,i);
        let k = pair_key(a,b,c,i);
        let keys = sum_keys(a,b,c,n);
        assert(keys[j-1] == 48+k);
        let src = z.words()[t as int]@[48+k];
        let low = column_witness(pair_low(k));
        let high = column_witness(pair_high(k));
        assert(z.words()[src as int]@ == low+high);
        let prior = sum_text(a,b,c,(2*j-2) as nat);
        assert(sum_text(a,b,c,(2*j-1) as nat) == prior+low);
        assert(sum_text(a,b,c,2*j) == (prior+low)+high);
        assert(ext_equal((prior+low)+high,prior+(low+high)));
    }
}

}

const SUM_OPS: [Kind;64] = {
    use Kind::{Local as L,Op};
    use Local::{Get,Push,Set};
    [
        L(Push(0)), L(Set(3)),
        L(Get(3)), L(Push(2)), Op(6), L(Push(4)), Op(7),
        L(Get(3)), L(Push(1)), Op(6), L(Push(2)), Op(7), Op(8),
        L(Get(3)), L(Push(1)), Op(7), Op(8), L(Set(5)),
        L(Get(3)), L(Push(3)), Op(6), L(Push(4)), Op(7),
        L(Get(3)), L(Push(2)), Op(6), L(Push(2)), Op(7), Op(8),
        L(Get(3)), L(Push(1)), Op(6), L(Push(1)), Op(7), Op(8), L(Set(6)),
        Op(12), L(Set(4)),
        L(Get(4)), L(Get(0)), L(Get(5)), Op(14), Op(17),
        L(Get(4)), L(Get(0)), L(Get(6)), Op(14), Op(17),
        L(Get(0)), L(Get(4)), Op(16),
        Op(12), L(Set(4)), L(Push(0)), L(Set(3)),
        L(Get(4)), L(Get(0)), L(Push(48)), Op(14), Op(17),
        L(Get(0)), L(Get(4)), Op(16), L(Push(0)),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
spec fn sum_pc(i:int) -> int {
    if i < 2 { i+56 } else if i < 51 { i+63 } else if i < 55 { i+68 }
    else if i < 60 { i+75 } else { i+80 }
}

pub closed spec fn sum_code(fs: Seq<Function>, id: usize) -> bool {
    let f = fs[id as int];
    &&& id < fs.len() && f.args == 3 && f.slots == 7 && f.code@.len() == 145
    &&& counted_loop(fs,id,58,114,3,64) && counted_loop(fs,id,123,135,3,28)
    &&& forall |i:int| 0 <= i < 64 ==> (#[trigger] f.code@[sum_pc(i)]).kind == SUM_OPS@[i]
    &&& f.code@[144].kind == Kind::Finish
}
}

/// Match the two loops and their exit in extra_tables, from the reset
/// after the eight borrow entries through the return of zero.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> sum_code(fs@,id)))]
pub fn check_sum_code(fs: &[Function], id: usize) -> bool {
    if !check_counted_loop(fs,id,58,114,3,64) || !check_counted_loop(fs,id,123,135,3,28) {
        return false;
    }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 3 || f.slots != 7 || c.len() != 145 || !matches!(c[144].kind,Kind::Finish) {
        return false;
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 64, c.len() == 145, c@ == fs@[id as int].code@,
            forall |j:int| 0 <= j < i ==> (#[trigger] c@[sum_pc(j)]).kind == SUM_OPS@[j],
        decreases 64-i,
    ))]
    while i < 64 {
        let pc = if i < 2 { i+56 } else if i < 51 { i+63 } else if i < 55 { i+68 }
            else if i < 60 { i+75 } else { i+80 };
        if !same_div_op(c[pc].kind,SUM_OPS[i]) { return false; }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
/// A straight piece of the two loops. Slot/operand steps use the
/// numeric and local contracts. Heap steps retain the pre-dispatch state.
pub struct SumPart {
    pub at: Seq<RowPoint>,
    pub ready: Seq<ReplayState>,
}

impl SumPart {
    #[verifier::opaque]
    spec fn edge(self, fs: Seq<Function>, id: usize, p: int) -> bool {
        let a = self.at[p];
        let b = self.at[p+1];
        &&& a.active.id == id && b.active.id == id
        &&& match a.active.kind(fs) {
            Kind::Local(_) => string_local(fs,id,a,b),
            Kind::Op(n) => if n < 12 {
                &&& a.heaps == b.heaps && a.callers == b.callers && a.active.slots == b.active.slots
                &&& blank_op(fs,id,a.active.vm,b.active.vm)
            } else { a.moved(fs,seq![],b,self.ready[p]) },
            _ => false,
        }
    }

    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, lo: int, hi: int) -> bool {
        &&& 0 <= lo <= hi < self.at.len() && hi <= self.ready.len()
        &&& forall |p:int| lo <= p < hi ==> #[trigger] self.edge(fs,id,p)
    }

    spec fn executed(self,fs:Seq<Function>,id:usize,p:int,kind:Kind) -> bool {
        let a = self.at[p];
        let b = self.at[p+1];
        let x = a.active.vm;
        let y = b.active.vm;
        let l = a.active.slots;
        let m = b.active.slots;
        &&& a.active.id == id && b.active.id == id && a.active.kind(fs) == kind
        &&& match kind {
            Kind::Local(op) => string_local(fs,id,a,b)
                && y.frame.pc == p+1 && y.frame.base == x.frame.base && y.frame.depth == x.frame.depth
                && y.fuel+1 == x.fuel && y.stack == crate::control::local_stack(op,x.stack,l)
                && m == crate::control::local_slots(op,x.stack,l),
            Kind::Op(n) => if n < 12 {
                &&& a.heaps == b.heaps && a.callers == b.callers && l == m
                &&& y.frame.pc == p+1 && y.frame.base == x.frame.base && y.frame.depth == x.frame.depth
                &&& y.fuel+4 == x.fuel && y.stack == x.stack.drop_last().drop_last().push(y.stack.last())
                &&& crate::audit_rules::word_result(n,x.stack[x.stack.len()-2].value,
                    x.stack.last().value,y.stack.last().value)
            } else { a.moved(fs,seq![],b,self.ready[p]) },
            _ => false,
        }
    }

    proof fn execute(self,fs:Seq<Function>,id:usize,p:int,kind:Kind)
        requires id < fs.len(), 0 <= p < fs[id as int].code@.len(),
            self.edge(fs,id,p), self.at[p].active.vm.frame.pc == p,
            fs[id as int].code@[p].kind == kind,
        ensures self.executed(fs,id,p,kind),
    {
        reveal(SumPart::edge);
        let a = self.at[p].active.vm;
        let b = self.at[p+1].active.vm;
        if let Kind::Op(n) = kind {
            if n < 12 {
                reveal(blank_op);
                crate::audit_rules::numeric_row(n);
                blank_prefix(n,a,b);
                assert(ext_equal(a.stack.drop_last().drop_last(),a.stack.take(a.stack.len()-2)));
            }
        }
    }

    proof fn op(self, fs: Seq<Function>, id: usize, i: int)
        requires sum_code(fs,id), 0 <= i < 64, self.edge(fs,id,sum_pc(i)),
            self.at[sum_pc(i)].active.vm.frame.pc == sum_pc(i),
        ensures self.executed(fs,id,sum_pc(i),SUM_OPS@[i]),
    {
        self.execute(fs,id,sum_pc(i),SUM_OPS@[i]);
    }
}

/// The boundary of a straight segment leaves caller operands in place.
spec fn sum_frame(a: RowPoint, b: RowPoint, pc: int, cost: int) -> bool {
    let v = a.active.vm;
    let w = b.active.vm;
    &&& b.active.id == a.active.id && a.callers == b.callers
    &&& w.frame.pc == pc && w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
    &&& w.fuel + cost == v.fuel && w.stack == v.stack
}

impl SumPart {
    proof fn low(self, fs: Seq<Function>, id: usize)
        requires sum_code(fs,id), self.steps(fs,id,65,114),
            self.at[65].active.vm.frame.pc == 65, self.at[65].active.slots.len() == 7,
        ensures ({
            let a = self.at[65];
            let b = self.at[81];
            &&& sum_frame(a,b,81,37) && a.heaps == b.heaps && b.active.id == id
            &&& b.active.slots == a.active.slots.update(5,b.active.slots[5])
            &&& b.active.slots[5].value == pair_low(a.active.slots[3].value)
        }),
    {
        self.op(fs,id,2);
        self.op(fs,id,3);
        self.op(fs,id,4);
        self.op(fs,id,5);
        self.op(fs,id,6);
        self.op(fs,id,7);
        self.op(fs,id,8);
        self.op(fs,id,9);
        self.op(fs,id,10);
        self.op(fs,id,11);
        self.op(fs,id,12);
        self.op(fs,id,13);
        self.op(fs,id,14);
        self.op(fs,id,15);
        self.op(fs,id,16);
        self.op(fs,id,17);
        assert(self.at[80].active.vm.stack.last().value == pair_low(self.at[65].active.slots[3].value));
        let a = self.at[65];
        let b = self.at[81];
        let tmp = self.at[80].active.vm.stack;
        assert(ext_equal(tmp.drop_last(),a.active.vm.stack));
        assert(sum_frame(a,b,81,37));
        assert(b.active.slots == a.active.slots.update(5,tmp.last()));
        assert(b.active.slots[5] == tmp.last());
    }

    proof fn high(self, fs: Seq<Function>, id: usize)
        requires sum_code(fs,id), self.steps(fs,id,65,114),
            self.at[81].active.vm.frame.pc == 81, self.at[81].active.slots.len() == 7,
        ensures ({
            let a = self.at[81];
            let b = self.at[99];
            &&& sum_frame(a,b,99,42) && a.heaps == b.heaps && b.active.id == id
            &&& b.active.slots == a.active.slots.update(6,b.active.slots[6])
            &&& b.active.slots[6].value == pair_high(a.active.slots[3].value)
        }),
    {
        self.op(fs,id,18);
        self.op(fs,id,19);
        self.op(fs,id,20);
        self.op(fs,id,21);
        self.op(fs,id,22);
        self.op(fs,id,23);
        self.op(fs,id,24);
        self.op(fs,id,25);
        self.op(fs,id,26);
        self.op(fs,id,27);
        self.op(fs,id,28);
        self.op(fs,id,29);
        self.op(fs,id,30);
        self.op(fs,id,31);
        self.op(fs,id,32);
        self.op(fs,id,33);
        self.op(fs,id,34);
        self.op(fs,id,35);
        assert(self.at[98].active.vm.stack.last().value == pair_high(self.at[81].active.slots[3].value));
        let a = self.at[81];
        let b = self.at[99];
        let tmp = self.at[98].active.vm.stack;
        assert(ext_equal(tmp.drop_last(),a.active.vm.stack));
        assert(sum_frame(a,b,99,42));
        assert(b.active.slots == a.active.slots.update(6,tmp.last()));
        assert(b.active.slots[6] == tmp.last());
    }
}

impl SumPart {
    proof fn fresh(self, fs: Seq<Function>, id: usize, r: int)
        requires sum_code(fs,id),
            r == 36 && self.steps(fs,id,65,114) || r == 51 && self.steps(fs,id,119,123),
            ({
                let a = self.at[sum_pc(r)];
                &&& a.active.vm.frame.pc == sum_pc(r) && a.active.slots.len() == 7
                &&& a.heaps.len() > 0 && a.heaps.last().valid()
            }),
        ensures ({
            let p = sum_pc(r);
            let a = self.at[p];
            let b = self.at[p+2];
            let h = a.heaps.last();
            &&& sum_frame(a,b,p+2,3) && b.active.id == id
            &&& b.active.slots == a.active.slots.update(4,arg(h.words().len() as u64))
            &&& b.heaps.len() > 0 && b.heaps.last().valid() && h.added(&b.heaps.last(),seq![])
            &&& b.active.slots[4].value == h.words().len()
        }),
    {
        let p = sum_pc(r);
        let a = self.at[p];
        let mid = self.at[p+1];
        self.op(fs,id,r);
        assert(a.active.kind(fs) == Kind::Op(12));
        a.allocate_word(fs,seq![],mid,self.ready[p]);
        self.op(fs,id,r+1);
        assert(SUM_OPS@[r+1] == Kind::Local(Local::Set(4)));
        assert(ext_equal(mid.active.vm.stack.drop_last(),a.active.vm.stack));
    }

    proof fn read_cat(self, fs: Seq<Function>, id: usize, r: int)
        requires sum_code(fs,id),
            (r == 38 || r == 43) && self.steps(fs,id,65,114) || r == 55 && self.steps(fs,id,130,135),
            ({
                let a = self.at[sum_pc(r)];
                &&& a.active.vm.frame.pc == sum_pc(r) && a.active.slots.len() == 7
                &&& a.active.vm.stack.len() == a.active.vm.frame.base
                &&& a.heaps.len() > 0 && a.heaps.last().valid()
            }),
            self.at[sum_pc(r)+3].active.vm.frame.pc == sum_pc(r)+3,
            self.at[sum_pc(r)+3].heaps.len() > 0, self.at[sum_pc(r)+3].heaps.last().valid(),
        ensures ({
            let p = sum_pc(r);
            let g = BoardCat { start:self.at[p+3], read:self.ready[p+3], cat:self.at[p+4],
                               write:self.ready[p+4], next:self.at[p+5] };
            &&& g.steps(fs,id)
            &&& fs[id as int].code@[p+3].kind == Kind::Op(14)
            &&& fs[id as int].code@[p+4].kind == Kind::Op(17)
        }),
    {
        let p = sum_pc(r);
        reveal(SumPart::edge);
        reveal(BoardCat::steps);
        assert(self.edge(fs,id,p+3));
        assert(self.edge(fs,id,p+4));
        assert(fs[id as int].code@[sum_pc(r+3)].kind == SUM_OPS@[r+3]);
        assert(fs[id as int].code@[sum_pc(r+4)].kind == SUM_OPS@[r+4]);
        assert(self.at[p+3].active.kind(fs) == Kind::Op(14));
        assert(self.at[p+3].moved(fs,seq![],self.at[p+4],self.ready[p+3]));
        assert(self.at[p+4].active.vm.frame.pc == p+4);
        assert(self.at[p+4].active.kind(fs) == Kind::Op(17));
    }

    proof fn append(self, fs: Seq<Function>, id: usize, r: int)
        requires sum_code(fs,id),
            (r == 38 || r == 43) && self.steps(fs,id,65,114) || r == 55 && self.steps(fs,id,130,135),
            ({
                let a = self.at[sum_pc(r)];
                &&& a.active.vm.frame.pc == sum_pc(r) && a.active.slots.len() == 7
                &&& a.active.vm.stack.len() == a.active.vm.frame.base
                &&& a.heaps.len() > 0 && a.heaps.last().valid()
            }),
        ensures ({
            let p = sum_pc(r);
            let a = self.at[p];
            let b = self.at[p+5];
            let l = a.active.slots;
            let k = if r == 55 {48u64} else if r == 38 {l[5].value} else {l[6].value};
            &&& sum_frame(a,b,p+5,10) && b.active.id == id && b.active.slots == l
            &&& b.heaps.len() > 0 && cat_step(&a.heaps.last(),&b.heaps.last(),l[4].value,l[0].value,k)
        }),
    {
        let p = sum_pc(r);
        let a = self.at[p];
        let l = a.active.slots;
        let s = a.active.vm.stack;
        let top = if r == 55 {arg(48)} else if r == 38 {l[5]} else {l[6]};
        self.op(fs,id,r);
        self.op(fs,id,r+1);
        self.op(fs,id,r+2);
        assert(self.at[p+3].active.vm.stack == s.push(l[4]).push(l[0]).push(top));
        self.read_cat(fs,id,r);
        let g = BoardCat { start:self.at[p+3], read:self.ready[p+3], cat:self.at[p+4],
                           write:self.ready[p+4], next:self.at[p+5] };
        g.advance(fs,id);
        let n = s.len() as int;
        assert(g.start.active.vm.stack[n] == l[4] && g.start.active.vm.stack[n+1] == l[0]
            && g.start.active.vm.stack[n+2] == top);
        assert(ext_equal(g.start.active.vm.stack.take(n),s));
    }

    proof fn push(self, fs: Seq<Function>, id: usize, r: int)
        requires sum_code(fs,id),
            r == 48 && self.steps(fs,id,65,114) || r == 60 && self.steps(fs,id,140,144),
            ({
                let a = self.at[sum_pc(r)];
                &&& a.active.vm.frame.pc == sum_pc(r) && a.active.slots.len() == 7
                &&& a.active.vm.stack.len() == a.active.vm.frame.base
                &&& a.heaps.len() > 0 && a.heaps.last().valid()
            }),
        ensures ({
            let p = sum_pc(r);
            let a = self.at[p];
            let b = self.at[p+3];
            let h = a.heaps.last();
            let z = b.heaps.last();
            let l = a.active.slots;
            let t = l[0].value;
            &&& sum_frame(a,b,p+3,5) && b.active.id == id && b.active.slots == l
            &&& b.heaps.len() > 0 && z.valid() && 0 < t < h.words().len()
            &&& h.edited(&z,t as usize,h.words()[t as int]@.push(l[4].value))
            &&& h.grew(&z,1)
        }),
    {
        let p = sum_pc(r);
        let a = self.at[p];
        let l = a.active.slots;
        let s = a.active.vm.stack;
        let g = self.at[p+2];
        self.op(fs,id,r);
        self.op(fs,id,r+1);
        self.op(fs,id,r+2);
        assert(g.active.vm.stack == s.push(l[0]).push(l[4]));
        g.table_push(fs,self.at[p+3],self.ready[p+2]);
        assert(g.active.vm.stack[s.len() as int] == l[0] && g.active.vm.stack.last() == l[4]);
        assert(ext_equal(g.active.vm.stack.take(s.len() as int),s));
    }
}


pub open spec fn sum_start(a: RowPoint, id: usize, p: int) -> bool {
    &&& a.active.id == id && a.active.slots.len() == 7 && a.active.vm.frame.pc == p
    &&& a.active.vm.stack.len() == a.active.vm.frame.base
    &&& a.heaps.len() > 0 && a.heaps.last().valid()
}

spec fn singles(h: ReplayHeap, t: u64) -> bool {
    &&& 0 < t < h.words().len() && h.words()[t as int]@.len() >= 8
    &&& forall |j:int| 0 <= j < 8 ==> {
        let src = #[trigger] h.words()[t as int]@[j];
        &&& t < src < h.words().len()
        &&& h.words()[src as int]@ == column_witness(j as u64)
    }
}

spec fn pair_string(i:u64) -> Seq<u64> {
    column_witness(pair_low(i)) + column_witness(pair_high(i))
}

spec fn new_entry(h: ReplayHeap, z: ReplayHeap, t: u64, word: Seq<u64>) -> bool {
    let n = h.words().len();
    &&& z.words().len() == n+1 && z.words()[n as int]@ == word
    &&& z.words()[t as int]@ == h.words()[t as int]@.push(n as u64)
    &&& z.used() == h.used()+word.len()+1 && z.active() == h.active()+word.len()+1
    &&& forall |j:int| 0 <= j < n && j != t ==> #[trigger] z.words()[j] == h.words()[j]
}

proof fn selectors_in_range(i:u64)
    ensures pair_low(i) < 8 && pair_high(i) < 8,
{
    assert((((i >> 2u64) & 4u64) | ((i >> 1u64) & 2u64) | (i & 1u64)) < 8
        && (((i >> 3u64) & 4u64) | ((i >> 2u64) & 2u64) | ((i >> 1u64) & 1u64)) < 8)
        by(bit_vector);
}

impl SumPart {
    proof fn pair(self,fs:Seq<Function>,id:usize)
        requires sum_code(fs,id), self.steps(fs,id,65,114), sum_start(self.at[65],id,65),
            singles(self.at[65].heaps.last(),self.at[65].active.slots[0].value),
        ensures ({
            let a = self.at[65];
            let b = self.at[114];
            let l = a.active.slots;
            &&& sum_frame(a,b,114,107) && sum_start(b,id,114)
            &&& forall |j:int| 0 <= j < 4 ==> #[trigger] b.active.slots[j] == l[j]
            &&& new_entry(a.heaps.last(),b.heaps.last(),l[0].value,pair_string(l[3].value))
        }),
    {
        let a = self.at[65];
        let h = a.heaps.last();
        let t = a.active.slots[0].value;
        let i = a.active.slots[3].value;
        let n = h.words().len() as int;
        self.low(fs,id);
        self.high(fs,id);
        self.fresh(fs,id,36);
        self.append(fs,id,38);
        self.append(fs,id,43);
        self.push(fs,id,48);
        let x = self.at[101].heaps.last();
        let y = self.at[106].heaps.last();
        let u = self.at[111].heaps.last();
        let z = self.at[114].heaps.last();
        assert(x.words()[t as int] == h.words()[t as int]);
        assert(y.words()[t as int] == x.words()[t as int]);
        assert(u.words()[t as int] == y.words()[t as int]);
        selectors_in_range(i);
        let lo = h.words()[t as int]@[pair_low(i) as int];
        let hi = h.words()[t as int]@[pair_high(i) as int];
        assert(t < lo < n && t < hi < n);
        assert(x.words()[lo as int] == h.words()[lo as int]);
        assert(x.words()[hi as int] == h.words()[hi as int]);
        assert(y.words()[hi as int] == x.words()[hi as int]);
        assert(ext_equal(seq![] + column_witness(pair_low(i)),column_witness(pair_low(i))));
        assert(y.words()[n]@ == column_witness(pair_low(i)));
        assert(u.words()[n]@ == pair_string(i));
        assert(z.words()[n] == u.words()[n]);
        assert forall |j:int| 0 <= j < n && j != t implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(x.words()[j] == h.words()[j]);
            assert(y.words()[j] == x.words()[j]);
            assert(u.words()[j] == y.words()[j]);
        }
    }
}


/// After the first eight single sums the machine has already built
/// the remaining scalar records. Only these eight sums are read here.
spec fn pair_prefix(h: ReplayHeap, z: ReplayHeap, t: u64, k:nat) -> bool {
    let n = h.words().len() as int;
    let tbl = z.words()[t as int]@;
    &&& z.valid() && singles(z,t) && tbl.len() == 48+k && z.words().len() == n+k
    &&& z.used() == h.used()+37*k && z.active() == h.active()+37*k
    &&& forall |j:int| 0 <= j < n && j != t ==> #[trigger] z.words()[j] == h.words()[j]
    &&& forall |j:int| 0 <= j < 48 ==> #[trigger] tbl[j] == h.words()[t as int]@[j]
    &&& forall |j:int| 48 <= j < 48+k ==> {
        let p = #[trigger] tbl[j];
        &&& p == n+(j-48) && z.words()[p as int]@ == pair_string((j-48) as u64)
    }
}

proof fn pair_grow(h:ReplayHeap, b:ReplayHeap, z:ReplayHeap, t:u64, k:nat)
    requires h.valid(), singles(h,t), pair_prefix(h,b,t,k), k < 64, z.valid(),
        new_entry(b,z,t,pair_string(k as u64)),
    ensures pair_prefix(h,z,t,k+1),
{
    let n = h.words().len() as int;
    let tbl = z.words()[t as int]@;
    assert(pair_string(k as u64).len() == 36);
    assert forall |j:int| 0 <= j < n && j != t implies #[trigger] z.words()[j] == h.words()[j] by {
        assert(z.words()[j] == b.words()[j]);
    }
    assert forall |j:int| 0 <= j < 48 implies #[trigger] tbl[j] == h.words()[t as int]@[j] by {
        assert(tbl[j] == b.words()[t as int]@[j]);
    }
    assert forall |j:int| 0 <= j < 8 implies {
        let src = #[trigger] tbl[j];
        &&& t < src < z.words().len()
        &&& z.words()[src as int]@ == column_witness(j as u64)
    } by {
        let src = h.words()[t as int]@[j];
        assert(tbl[j] == src && t < src < n);
        assert(z.words()[src as int] == h.words()[src as int]);
    }
    assert forall |j:int| 48 <= j < 49+k implies {
        let p = #[trigger] tbl[j];
        &&& p == n+(j-48) && z.words()[p as int]@ == pair_string((j-48) as u64)
    } by {
        if j < 48+k {
            assert(tbl[j] == b.words()[t as int]@[j]);
            assert(z.words()[n+(j-48)] == b.words()[n+(j-48)]);
        } else { assert(j == 48+k); }
    }
}

pub struct SumVisit {
    pub start: RowPoint,
    pub head: DivHead,
    pub part: SumPart,
    pub tail: DivTail,
}

pub struct SumLoop {
    pub visits: Seq<SumVisit>,
    pub stop: RowPoint,
    pub last: DivHead,
    pub exit: RowPoint,
}

impl SumLoop {
    pub open spec fn at(self, i:int) -> RowPoint {
        if i < self.visits.len() { self.visits[i].start } else { self.stop }
    }

    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, pad:bool) -> bool {
        let lo = if pad {130int} else {65int};
        let hi = if pad {135int} else {114int};
        &&& forall |i:int| 0 <= i < self.visits.len() ==> {
            let v = #[trigger] self.visits[i];
            &&& v.head.steps(fs,id,v.start,v.part.at[lo])
            &&& v.part.at[lo].active.vm.frame.pc == lo
            &&& v.part.steps(fs,id,lo,hi)
            &&& v.tail.steps(fs,id,v.part.at[hi],self.at(i+1int))
        }
        &&& self.last.steps(fs,id,self.stop,self.exit)
        &&& self.exit.active.vm.frame.pc == hi+5
    }

    spec fn entry(self, id:usize, pad:bool) -> bool {
        let a = self.at(0);
        &&& sum_start(a,id,if pad {123int} else {58int})
        &&& a.active.slots[3].value == 0
    }

    spec fn counter(self,id:usize,pad:bool,k:nat) -> bool {
        let a = self.at(0);
        let b = self.at(k as int);
        let p = if pad {123int} else {58int};
        &&& sum_start(b,id,p) && sum_frame(a,b,p,if pad {25int*k} else {122int*k})
        &&& b.active.slots[3].value == k
        &&& forall |j:int| 0 <= j < (if pad {5int} else {3int}) && j != 3
            ==> #[trigger] b.active.slots[j] == a.active.slots[j]
    }

    proof fn open_visit(self,fs:Seq<Function>,id:usize,pad:bool,i:nat)
        requires self.steps(fs,id,pad), i < self.visits.len(),
        ensures ({
            let v = self.visits[i as int];
            let lo = if pad {130int} else {65int};
            let hi = if pad {135int} else {114int};
            &&& v.head.steps(fs,id,v.start,v.part.at[lo])
            &&& v.part.at[lo].active.vm.frame.pc == lo
            &&& v.part.steps(fs,id,lo,hi)
            &&& v.tail.steps(fs,id,v.part.at[hi],self.at(i+1int))
        }),
    {
        reveal(SumLoop::steps);
    }

    #[verifier::spinoff_prover]
    proof fn pair_visit(self,fs:Seq<Function>,id:usize,i:nat)
        requires sum_code(fs,id), self.steps(fs,id,false), i < self.visits.len(),
            self.counter(id,false,i), i <= 64,
            singles(self.at(i as int).heaps.last(),self.at(0).active.slots[0].value),
        ensures self.counter(id,false,i+1), i < 64,
            ({
                let l = self.at(0).active.slots;
                let h = self.at(i as int).heaps.last();
                let z = self.at(i+1int).heaps.last();
                new_entry(h,z,l[0].value,pair_string(i as u64))
            }),
    {
        self.open_visit(fs,id,false,i);
        let v = self.visits[i as int];
        let b = self.at(i+1int);
        assert(v.start == self.at(i as int));
        let x = v.part.at[65];
        let y = v.part.at[114];
        v.head.test(fs,id,58,114,3,64,v.start,x);
        assert(i < 64);
        v.part.pair(fs,id);
        assert(y.active.slots[3].value == i);
        v.tail.increment(fs,id,58,114,3,64,y,b);
        assert forall |j:int| 0 <= j < 3 implies #[trigger] b.active.slots[j] == self.at(0).active.slots[j] by {
            assert(y.active.slots[j] == v.start.active.slots[j]);
        }
    }

    proof fn pad_visit(self,fs:Seq<Function>,id:usize,i:nat)
        requires sum_code(fs,id), self.steps(fs,id,true), i < self.visits.len(),
            self.counter(id,true,i), i <= 28,
        ensures self.counter(id,true,i+1), i < 28,
            ({
                let l = self.at(0).active.slots;
                let h = self.at(i as int).heaps.last();
                let z = self.at(i+1int).heaps.last();
                cat_step(&h,&z,l[4].value,l[0].value,48)
            }),
    {
        self.open_visit(fs,id,true,i);
        let v = self.visits[i as int];
        let b = self.at(i+1int);
        assert(v.start == self.at(i as int));
        let x = v.part.at[130];
        let y = v.part.at[135];
        v.head.test(fs,id,123,135,3,28,v.start,x);
        assert(i < 28);
        v.part.append(fs,id,55);
        v.tail.increment(fs,id,123,135,3,28,y,b);
        assert(b.active.slots[0] == v.start.active.slots[0]);
        assert(b.active.slots[4] == v.start.active.slots[4]);
        assert forall |j:int| 0 <= j < 5 && j != 3 implies #[trigger] b.active.slots[j] == self.at(0).active.slots[j] by {
            assert(y.active.slots[j] == v.start.active.slots[j]);
        }
    }

    proof fn pairs(self,fs:Seq<Function>,id:usize,k:nat)
        requires sum_code(fs,id), self.entry(id,false), self.steps(fs,id,false), k <= self.visits.len(),
            ({
                let a = self.at(0);
                let t = a.active.slots[0].value;
                &&& singles(a.heaps.last(),t) && a.heaps.last().words()[t as int]@.len() == 48
            }),
        ensures k <= 64, self.counter(id,false,k),
            pair_prefix(self.at(0).heaps.last(),self.at(k as int).heaps.last(),self.at(0).active.slots[0].value,k),
        decreases k,
    {
        if k > 0 {
            let i = (k-1) as nat;
            self.pairs(fs,id,i);
            self.pair_visit(fs,id,i);
            pair_grow(self.at(0).heaps.last(),self.at(i as int).heaps.last(),
                self.at(k as int).heaps.last(),self.at(0).active.slots[0].value,i);
        }
    }

    proof fn finish(self,fs:Seq<Function>,id:usize,pad:bool)
        requires sum_code(fs,id), self.steps(fs,id,pad), self.counter(id,pad,self.visits.len()),
        ensures self.visits.len() == (if pad {28int} else {64int}),
            sum_start(self.exit,id,if pad {140int} else {119int}),
            self.exit.active.slots == self.stop.active.slots, self.exit.heaps == self.stop.heaps,
            sum_frame(self.at(0),self.exit,if pad {140int} else {119int},if pad {708int} else {7816int}),
    {
        reveal(SumLoop::steps);
        if pad { self.last.test(fs,id,123,135,3,28,self.stop,self.exit); }
        else { self.last.test(fs,id,58,114,3,64,self.stop,self.exit); }
    }
}

pub closed spec fn padding(k:nat) -> Seq<u64>
    decreases k,
{
    if k == 0 { seq![] } else { padding((k-1) as nat) + pair_string(0) }
}

proof fn pad_size(k:nat)
    ensures padding(k).len() == 36*k, padding(k) == sum_text(0,0,0,2*k),
    decreases k,
{
    if k > 0 {
        pad_size((k-1) as nat);
        let prior = padding((k-1) as nat);
        let w = column_witness(0);
        assert forall |j:u64| #[trigger] sum_cell(0,0,0,j) == 0 by {
            assert((((0u64 >> j) & 1u64) << 2u64 | (((0u64 >> j) & 1u64) << 1u64)
                | ((0u64 >> j) & 1u64)) == 0u64) by(bit_vector);
        }
        pair_selectors(0,0,0,0);
        assert((((0u64 >> 0u64) & 3u64) << 4u64 | (((0u64 >> 0u64) & 3u64) << 2u64)
            | ((0u64 >> 0u64) & 3u64)) == 0u64) by(bit_vector);
        assert(pair_key(0,0,0,0) == 0u64);
        assert(pair_low(0) == 0 && pair_high(0) == 0);
        assert(sum_text(0,0,0,(2*k-1) as nat) == prior+w);
        assert(sum_text(0,0,0,2*k) == (prior+w)+w);
        assert(ext_equal((prior+w)+w,prior+(w+w)));
    }
}

impl SumLoop {
    proof fn pads(self,fs:Seq<Function>,id:usize,k:nat)
        requires sum_code(fs,id), self.entry(id,true), self.steps(fs,id,true), k <= self.visits.len(),
            ({
                let a = self.at(0);
                let h = a.heaps.last();
                let t = a.active.slots[0].value;
                let d = a.active.slots[4].value;
                let src = h.words()[t as int]@[48];
                &&& 0 < t < src < d < h.words().len()
                &&& h.words()[t as int]@.len() == 112 && h.words()[d as int]@ == seq![]
                &&& h.words()[src as int]@ == pair_string(0)
            }),
        ensures k <= 28, self.counter(id,true,k), ({
            let a = self.at(0);
            let h = a.heaps.last();
            let z = self.at(k as int).heaps.last();
            &&& h.edited(&z,a.active.slots[4].value as usize,padding(k))
            &&& h.grew(&z,36int*k)
        }),
        decreases k,
    {
        let a = self.at(0);
        let h = a.heaps.last();
        let t = a.active.slots[0].value;
        let d = a.active.slots[4].value;
        let src = h.words()[t as int]@[48];
        if k > 0 {
            let i = (k-1) as nat;
            self.pads(fs,id,i);
            self.pad_visit(fs,id,i);
            let mid = self.at(i as int).heaps.last();
            let z = self.at(k as int).heaps.last();
            assert(mid.words()[t as int] == h.words()[t as int]);
            assert(mid.words()[src as int] == h.words()[src as int]);
            assert(pair_string(0).len() == 36);
            assert forall |j:int| 0 <= j < h.words().len() && j != d implies
                #[trigger] z.words()[j] == h.words()[j] by {
                assert(mid.words()[j] == h.words()[j]);
            }
        }
    }
}


pub struct SumSuffix {
    pub reset: SumPart,
    pub pairs: SumLoop,
    pub init: SumPart,
    pub pads: SumLoop,
    pub output: SumPart,
}

impl SumSuffix {
    pub open spec fn start(self) -> RowPoint { self.reset.at[56] }
    pub open spec fn exit(self) -> RowPoint { self.output.at[144] }

    pub closed spec fn steps(self, fs:Seq<Function>, id:usize) -> bool {
        &&& self.reset.steps(fs,id,56,58) && self.reset.at[58] == self.pairs.at(0)
        &&& self.pairs.steps(fs,id,false) && self.pairs.exit == self.init.at[119]
        &&& self.init.steps(fs,id,119,123) && self.init.at[123] == self.pads.at(0)
        &&& self.pads.steps(fs,id,true) && self.pads.exit == self.output.at[140]
        &&& self.output.steps(fs,id,140,144)
    }

    proof fn first(self,fs:Seq<Function>,id:usize)
        requires sum_code(fs,id), self.steps(fs,id), sum_start(self.start(),id,56),
            ({
                let a = self.start();
                let t = a.active.slots[0].value;
                &&& singles(a.heaps.last(),t) && a.heaps.last().words()[t as int]@.len() == 48
            }),
        ensures ({
            let a = self.start();
            let b = self.pairs.exit;
            &&& self.pairs.visits.len() == 64 && sum_frame(a,b,119,7818) && sum_start(b,id,119)
            &&& b.active.slots[0] == a.active.slots[0]
            &&& pair_prefix(a.heaps.last(),b.heaps.last(),a.active.slots[0].value,64)
        }),
    {
        let a = self.start();
        let b = self.pairs.at(0);
        self.reset.op(fs,id,0);
        self.reset.op(fs,id,1);
        assert(ext_equal(b.active.vm.stack,a.active.vm.stack));
        assert(self.pairs.entry(id,false));
        self.pairs.pairs(fs,id,self.pairs.visits.len());
        self.pairs.finish(fs,id,false);
        assert(self.pairs.stop.active.slots[0] == b.active.slots[0]);
    }

    proof fn second(self,fs:Seq<Function>,id:usize)
        requires sum_code(fs,id), self.steps(fs,id), sum_start(self.pairs.exit,id,119),
            ({
                let a = self.pairs.exit;
                let t = a.active.slots[0].value;
                let h = a.heaps.last();
                let src = h.words()[t as int]@[48];
                &&& 0 < t < src < h.words().len()
                &&& h.words()[t as int]@.len() == 112 && h.words()[src as int]@ == pair_string(0)
            }),
        ensures ({
            let a = self.pairs.exit;
            let b = self.output.at[143];
            &&& self.pads.visits.len() == 28 && sum_frame(a,b,143,718) && sum_start(b,id,143)
            &&& b.active.slots[0] == a.active.slots[0]
            &&& new_entry(a.heaps.last(),b.heaps.last(),a.active.slots[0].value,padding(28))
        }),
    {
        let a = self.pairs.exit;
        let d = self.pads.at(0);
        let h = a.heaps.last();
        let x = d.heaps.last();
        let t = a.active.slots[0].value;
        let src = h.words()[t as int]@[48];
        let n = h.words().len() as int;
        self.init.fresh(fs,id,51);
        self.init.op(fs,id,53);
        self.init.op(fs,id,54);
        assert(ext_equal(d.active.vm.stack,a.active.vm.stack));
        assert(self.pads.entry(id,true));
        assert(x.words()[t as int] == h.words()[t as int]);
        assert(x.words()[src as int] == h.words()[src as int]);
        self.pads.pads(fs,id,self.pads.visits.len());
        self.pads.finish(fs,id,true);
        assert(self.pads.stop.active.slots[4] == d.active.slots[4]);
        assert(self.pads.stop.active.slots[0] == d.active.slots[0]);
        let y = self.pads.exit.heaps.last();
        let z = self.output.at[143].heaps.last();
        assert(y.words()[t as int] == x.words()[t as int]);
        self.output.push(fs,id,60);
        assert(z.words()[n] == y.words()[n]);
        pad_size(28);
        assert forall |j:int| 0 <= j < n && j != t implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(x.words()[j] == h.words()[j]);
            assert(y.words()[j] == x.words()[j]);
        }
    }
}

pub open spec fn built_pairs(h:ReplayHeap,z:ReplayHeap,t:u64) -> bool {
    let n = h.words().len() as int;
    let tbl = z.words()[t as int]@;
    &&& z.valid() && z.words().len() == n+65 && tbl.len() == 113
    &&& z.used() == h.used()+3377 && z.active() == h.active()+3377
    &&& sum_pairs(z,t)
    &&& tbl[112] == n+64 && z.words()[n+64]@ == sum_text(0,0,0,56)
    &&& forall |j:int| 0 <= j < n && j != t ==> #[trigger] z.words()[j] == h.words()[j]
    &&& forall |j:int| 0 <= j < 48 ==> #[trigger] tbl[j] == h.words()[t as int]@[j]
    &&& forall |j:int| 48 <= j < 113 ==> #[trigger] tbl[j] == n+j-48
}

impl SumSuffix {
    /// End at Finish, before the control return. Both loop lengths
    /// follow from the final break, not a supplied count.
    proof fn finish(self, fs:Seq<Function>, id:usize)
        requires sum_code(fs,id), self.steps(fs,id), sum_start(self.start(),id,56), ({
            let a = self.start();
            let t = a.active.slots[0].value;
            &&& singles(a.heaps.last(),t) && a.heaps.last().words()[t as int]@.len() == 48
        }),
        ensures ({
            let a = self.start();
            let b = self.exit();
            let t = a.active.slots[0].value;
            &&& self.pairs.visits.len() == 64 && self.pads.visits.len() == 28
            &&& b.active.id == id && b.active.vm.frame.pc == 144 && b.active.kind(fs) == Kind::Finish
            &&& b.active.vm.frame.base == a.active.vm.frame.base && b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& a.callers == b.callers && b.active.vm.stack == a.active.vm.stack.push(arg(0))
            &&& b.active.vm.fuel+8537 == a.active.vm.fuel
            &&& built_pairs(a.heaps.last(),b.heaps.last(),t)
        }),
    {
        self.first(fs,id);
        let a = self.start();
        let t = a.active.slots[0].value;
        let h = a.heaps.last();
        let n = h.words().len() as int;
        let u = self.pairs.exit.heaps.last();
        assert(u.words()[t as int]@[48] == n && u.words()[n]@ == pair_string(0));
        self.second(fs,id);
        self.output.op(fs,id,63);
        let z = self.exit().heaps.last();
        let tbl = z.words()[t as int]@;
        pad_size(28);
        assert forall |j:int| 0 <= j < n && j != t implies #[trigger] z.words()[j] == h.words()[j] by {
            assert(z.words()[j] == u.words()[j]);
        }
        assert forall |j:int| 0 <= j < 48 implies #[trigger] tbl[j] == h.words()[t as int]@[j] by {
            assert(tbl[j] == u.words()[t as int]@[j]);
        }
        assert forall |j:int| 48 <= j < 113 implies #[trigger] tbl[j] == n+j-48 by {
            if j < 112 {
                assert(u.words()[t as int]@[48+(j-48)] == n+(j-48));
            }
        }
        assert forall |k:u64| k < 64 implies {
            let src = #[trigger] tbl[48+k];
            z.words()[src as int]@ == column_witness(pair_low(k)) + column_witness(pair_high(k))
        } by {
            assert(u.words()[t as int]@[48+k] == n+k);
            assert(u.words()[n+k]@ == pair_string(k));
            assert(z.words()[n+k] == u.words()[n+k]);
        }
    }
}


proof fn keep_built(a:ReplayHeap,h:ReplayHeap,z:ReplayHeap,t:u64)
    requires extended_columns(a,h,t), h.words()[t as int]@.len() == 48, built_pairs(h,z,t),
    ensures extended_columns(a,z,t), z.words()[t+1] == h.words()[t+1],
{
    let n = h.words().len();
    let old = a.words()[t as int]@;
    let tbl = z.words()[t as int]@;
    assert forall |j:int| 0 <= j < a.words().len() && (j < t || t+2 < j) implies
        #[trigger] z.words()[j] == a.words()[j] by {
        assert(h.words()[j] == a.words()[j]);
    }
    assert forall |j:int| 0 <= j < old.len() implies #[trigger] tbl[j] == old[j] by {
        assert(tbl[j] == h.words()[t as int]@[j]);
    }
    assert forall |j:int| old.len() <= j < tbl.len() implies
        ({
            let v = #[trigger] tbl[j];
            a.words().len() <= v < z.words().len()
        }) by {
        if j < 48 { assert(tbl[j] == h.words()[t as int]@[j]); }
        else { assert(tbl[j] == n+j-48); }
    }
    assert(z.words()[t+1] == h.words()[t+1] && z.words()[t+2] == h.words()[t+2]);
    extend_one_table(a,h,z,t+1,false);
    extend_one_table(a,h,z,t+2,true);
}

impl ColumnCall {
    pub open spec fn sum_steps(self,fs:Seq<Function>,parent:usize,id:usize,bytes:Seq<u8>,
        log:Seq<ColumnEffect>,extra:usize,tail:SumSuffix) -> bool {
        &&& column_call_code(fs,parent,id,bytes) && self.steps(fs,parent,id,bytes)
        &&& self.buffers.start.active.slots.len() == 36
        &&& self.buffers.start.active.vm.stack.len() == self.buffers.start.active.vm.frame.base
        &&& sum_code(fs,extra) && tail.steps(fs,extra) && sum_start(tail.start(),extra,56)
        &&& ({
            let h = self.next.heaps.last();
            let l = self.next.active.slots;
            let x = extended_heap(h,log,log.len());
            &&& extensions(h,bytes,l[25].value,log)
            &&& forall |j:int| 0 <= j < log.len() ==> (#[trigger] log[j]).out.is_ok()
            &&& x == tail.start().heaps.last() && tail.start().active.slots[0] == l[25]
            &&& x.words()[l[25].value as int]@.len() == 48
            &&& x.words()[l[26].value as int]@.len() == 42
        })
    }

    pub open spec fn clock_tables(self,tail:SumSuffix) -> bool {
        let l = self.next.active.slots;
        let t = l[25].value;
        let z = tail.exit().heaps.last();
        &&& t < tail.start().heaps.last().words().len()
        &&& built_pairs(tail.start().heaps.last(),z,t)
        &&& division_tables(&z,l[23].value,l[24].value,t,l[26].value)
        &&& 0 < l[23].value < l[24].value < t < l[26].value < z.words().len()
        &&& forall |j:int| 0 <= j < z.words()[l[26].value as int]@.len() ==>
            l[26].value < (#[trigger] z.words()[l[26].value as int]@[j]) < z.words().len()
    }

    /// The checked prefix of expansion now ends at extra_tables PC 56.
    /// The VM suffix proves all 64 pairs and the padding from the
    /// retained single columns, without assuming their final contents.
    #[verifier::spinoff_prover]
    pub proof fn sum_output(self, fs:Seq<Function>, parent:usize, id:usize, bytes:Seq<u8>,
        log:Seq<ColumnEffect>, extra:usize, tail:SumSuffix, a:u64, b:u64, c:u64, n:nat)
        requires self.sum_steps(fs,parent,id,bytes,log,extra,tail), n <= 32,
        ensures ({
            let l = self.next.active.slots;
            let z = tail.exit().heaps.last();
            let keys = sum_keys(a,b,c,n);
            let t = l[25].value;
            &&& self.clock_tables(tail)
            &&& cat_ready(&z,l[23].value,t,keys)
            &&& cat_words(&z,t,keys,n) == sum_text(a,b,c,2*n)
            &&& tail.exit().active.vm.fuel+8537 == tail.start().active.vm.fuel
        }),
    {
        self.finish(fs,parent,id,bytes);
        let l = self.next.active.slots;
        let t = l[25].value;
        let h = self.next.heaps.last();
        let x = tail.start().heaps.last();
        let z = tail.exit().heaps.last();
        keep_columns(h,bytes,t,log,log.len());
        self.published(fs,parent,id,bytes,x);
        assert forall |j:int| 0 <= j < 8 implies {
            let src = #[trigger] x.words()[t as int]@[j];
            &&& t < src < x.words().len()
            &&& x.words()[src as int]@ == column_witness(j as u64)
        } by {
            assert(self.published_column(x,j));
        }
        tail.finish(fs,extra);
        keep_built(h,x,z,t);
        pair_text(z,t,a,b,c,n,n);
        self.readers(fs,parent,id,bytes,z,sum_keys(a,b,c,n));
    }
}

}

// The sum_digits body reads two adjacent bits of each word at a time.
// The width comes from argument 5, and the loop advances by two.
const DIGIT_OPS: [Kind;27] = {
    use Kind::{Local as L,Op};
    use Local::{Get,Push};
    [
        L(Get(0)), L(Get(1)),
        L(Get(2)), L(Get(6)), Op(6), L(Push(3)), Op(7), L(Push(4)), Op(5),
        L(Get(3)), L(Get(6)), Op(6), L(Push(3)), Op(7), L(Push(2)), Op(5), Op(8),
        L(Get(4)), L(Get(6)), Op(6), L(Push(3)), Op(7), Op(8),
        L(Push(48)), Op(0), Op(14), Op(17),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn digit_code(fs:Seq<Function>,id:usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& id < fs.len() && f.args == 6 && f.slots == 7 && c.len() == 41
    &&& c[0].kind == Kind::Loop && c[1].kind == Kind::Local(Local::Get(6))
    &&& c[2].kind == Kind::Local(Local::Get(5)) && c[3].kind == Kind::Op(10)
    &&& c[4].kind == Kind::If(7) && c[5].kind == Kind::Break(39) && c[6].kind == Kind::End(None)
    &&& forall |p:int| 7 <= p < 34 ==> (#[trigger] c[p]).kind == DIGIT_OPS@[p-7]
    &&& c[34].kind == Kind::Local(Local::Get(6)) && c[35].kind == Kind::Local(Local::Push(2))
    &&& c[36].kind == Kind::Op(0) && c[37].kind == Kind::Local(Local::Set(6))
    &&& c[38].kind == Kind::End(Some(0)) && c[39].kind == Kind::Local(Local::Push(0))
    &&& c[40].kind == Kind::Finish
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> digit_code(fs@,id)))]
pub fn check_digit_code(fs:&[Function],id:usize) -> bool {
    use Local::{Get,Push,Set};
    if id >= fs.len() { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 6 || f.slots != 7 || c.len() != 41 { return false; }
    let mut p = 7usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 7 <= p <= 34, c.len() == 41, c@ == fs@[id as int].code@,
            forall |i:int| 7 <= i < p ==> (#[trigger] c@[i]).kind == DIGIT_OPS@[i-7],
        decreases 34-p,
    ))]
    while p < 34 {
        if !same_div_op(c[p].kind,DIGIT_OPS[p-7]) { return false; }
        p += 1;
    }
    matches!(c[0].kind,Kind::Loop) && matches!(c[1].kind,Kind::Local(Get(6)))
        && matches!(c[2].kind,Kind::Local(Get(5))) && matches!(c[3].kind,Kind::Op(10))
        && matches!(c[4].kind,Kind::If(7)) && matches!(c[5].kind,Kind::Break(39))
        && matches!(c[6].kind,Kind::End(None)) && matches!(c[34].kind,Kind::Local(Get(6)))
        && matches!(c[35].kind,Kind::Local(Push(2))) && matches!(c[36].kind,Kind::Op(0))
        && matches!(c[37].kind,Kind::Local(Set(6))) && matches!(c[38].kind,Kind::End(Some(0)))
        && matches!(c[39].kind,Kind::Local(Push(0))) && matches!(c[40].kind,Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
impl DivHead {
    proof fn digit_test(self, fs:Seq<Function>, id:usize, a:RowPoint, b:RowPoint)
        requires digit_code(fs,id), self.steps(fs,id,a,b), sum_start(a,id,0),
        ensures b.heaps == a.heaps, b.active.slots == a.active.slots,
            sum_frame(a,b,if a.active.slots[6].value == a.active.slots[5].value {39int} else {7int},8),
    {
        let s = a.active.vm.stack;
        let v = self.at;
        let i = a.active.slots[6];
        let width = a.active.slots[5];
        assert(v[1].frame.pc == 1 && v[1].stack == s);
        assert(v[2].frame.pc == 2 && v[2].stack == s.push(i));
        assert(v[3].frame.pc == 3 && v[3].stack == s.push(i).push(width));
        blank_binary(fs,id,v[3],v[4],s,i,width,10);
        assert(v[4].frame.pc == 4 && v[4].fuel+7 == a.active.vm.fuel);
        if i.value == width.value {
            assert(v[5].frame.pc == 5 && v[5].stack == s);
            assert(b.active.vm.frame.pc == 39);
            assert(sum_frame(a,b,39,8));
        } else {
            assert(b.active.vm.frame.pc == 7);
            assert(b.active.vm.stack == s);
            assert(sum_frame(a,b,7,8));
        }
    }
}

impl DivTail {
    proof fn digit_increment(self, fs:Seq<Function>, id:usize, a:RowPoint, b:RowPoint)
        requires digit_code(fs,id), self.steps(fs,id,a,b), sum_start(a,id,34),
            a.active.slots[6].value <= 62,
        ensures b.heaps == a.heaps, sum_frame(a,b,0,7),
            b.active.slots == a.active.slots.update(6,self.at[3].stack.last()),
            b.active.slots[6].value == a.active.slots[6].value+2,
    {
        let s = a.active.vm.stack;
        let v = self.at;
        let i = a.active.slots[6];
        assert(v[1].frame.pc == 35 && v[1].stack == s.push(i));
        assert(v[2].frame.pc == 36 && v[2].stack == s.push(i).push(arg(2)));
        reveal(blank_op);
        crate::audit_rules::numeric_row(0);
        blank_prefix(0,v[2],v[3]);
        assert(ext_equal(v[2].stack.take(s.len() as int),s));
        assert(v[3].stack.last().value == i.value+2);
        assert(v[4].frame.pc == 38 && v[4].stack == s);
    }
}

impl SumPart {
    proof fn digit_op(self,fs:Seq<Function>,id:usize,p:int)
        requires digit_code(fs,id), self.steps(fs,id,7,34), 7 <= p < 34,
            self.at[p].active.vm.frame.pc == p,
        ensures self.executed(fs,id,p,DIGIT_OPS@[p-7]),
    {
        self.execute(fs,id,p,DIGIT_OPS@[p-7]);
    }
}

impl SumPart {
    /// At get, the caller's stack is followed by destination, table and
    /// the exact key. The shift count comes from the running counter.
    #[verifier::spinoff_prover]
    proof fn digit_key(self,fs:Seq<Function>,id:usize)
        requires digit_code(fs,id), self.steps(fs,id,7,34), sum_start(self.at[7],id,7),
            self.at[7].active.slots[6].value < 63,
        ensures ({
            let a = self.at[7];
            let b = self.at[32];
            let l = a.active.slots;
            let s = b.active.vm.stack;
            let k = pair_key(l[2].value,l[3].value,l[4].value,l[6].value);
            &&& a.heaps == b.heaps && a.callers == b.callers && b.active.slots == l
            &&& b.active.id == id && b.active.vm.frame.pc == 32
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.fuel+58 == a.active.vm.fuel
            &&& s == a.active.vm.stack.push(l[0]).push(l[1]).push(s.last())
            &&& s.last().value == 48+k && k < 64
        }),
    {
        self.digit_op(fs,id,7);
        self.digit_op(fs,id,8);
        self.digit_op(fs,id,9);
        self.digit_op(fs,id,10);
        self.digit_op(fs,id,11);
        self.digit_op(fs,id,12);
        self.digit_op(fs,id,13);
        self.digit_op(fs,id,14);
        self.digit_op(fs,id,15);
        self.digit_op(fs,id,16);
        self.digit_op(fs,id,17);
        self.digit_op(fs,id,18);
        self.digit_op(fs,id,19);
        self.digit_op(fs,id,20);
        self.digit_op(fs,id,21);
        self.digit_op(fs,id,22);
        self.digit_op(fs,id,23);
        self.digit_op(fs,id,24);
        self.digit_op(fs,id,25);
        self.digit_op(fs,id,26);
        self.digit_op(fs,id,27);
        self.digit_op(fs,id,28);
        self.digit_op(fs,id,29);
        self.digit_op(fs,id,30);
        self.digit_op(fs,id,31);
        let l = self.at[7].active.slots;
        let k = pair_key(l[2].value,l[3].value,l[4].value,l[6].value);
        pair_selectors(l[2].value,l[3].value,l[4].value,l[6].value);
        assert(self.at[30].active.vm.stack.last().value == k);
        let s = self.at[32].active.vm.stack;
        assert(s.last().value == 48+k);
        assert(ext_equal(s,self.at[7].active.vm.stack.push(l[0]).push(l[1]).push(s.last())));
    }

    proof fn digit_append(self,fs:Seq<Function>,id:usize)
        requires digit_code(fs,id), self.steps(fs,id,7,34), sum_start(self.at[7],id,7),
            self.at[7].active.slots[6].value < 63,
        ensures ({
            let a = self.at[7];
            let b = self.at[34];
            let l = a.active.slots;
            let k = pair_key(l[2].value,l[3].value,l[4].value,l[6].value);
            &&& sum_frame(a,b,34,65) && sum_start(b,id,34) && b.active.slots == l
            &&& cat_step(&a.heaps.last(),&b.heaps.last(),l[0].value,l[1].value,(48+k) as u64)
        }),
    {
        self.digit_key(fs,id);
        self.digit_op(fs,id,32);
        assert(self.at[32].moved(fs,seq![],self.at[33],self.ready[32]));
        assert(self.at[33].active.vm.frame.pc == 33);
        self.digit_op(fs,id,33);
        let g = BoardCat { start:self.at[32], read:self.ready[32], cat:self.at[33],
                           write:self.ready[33], next:self.at[34] };
        reveal(BoardCat::steps);
        assert(g.steps(fs,id));
        g.advance(fs,id);
        let a = self.at[7];
        let s = g.start.active.vm.stack;
        let n = a.active.vm.stack.len() as int;
        assert(s[n] == a.active.slots[0] && s[n+1] == a.active.slots[1] && s[n+2] == s.last());
        assert(ext_equal(s.take(n),a.active.vm.stack));
    }
}

impl SumLoop {
    /// Successful records for sum_digits. Neither the iteration count nor
    /// the selected table indices are supplied as execution assumptions.
    #[verifier::opaque]
    pub closed spec fn digit_steps(self,fs:Seq<Function>,id:usize) -> bool {
        &&& forall |i:int| 0 <= i < self.visits.len() ==> {
            let v = #[trigger] self.visits[i];
            &&& v.head.steps(fs,id,v.start,v.part.at[7])
            &&& v.part.at[7].active.vm.frame.pc == 7
            &&& v.part.steps(fs,id,7,34)
            &&& v.tail.steps(fs,id,v.part.at[34],self.at(i+1int))
        }
        &&& self.last.steps(fs,id,self.stop,self.exit)
        &&& self.exit.active.vm.frame.pc == 39
    }

    spec fn digit_entry(self,id:usize,n:nat) -> bool {
        let a = self.at(0);
        let l = a.active.slots;
        &&& sum_start(a,id,0) && l[6].value == 0 && l[5].value == 2*n && n <= 32
        &&& cat_ready(&a.heaps.last(),l[0].value,l[1].value,
            sum_keys(l[2].value,l[3].value,l[4].value,n))
    }

    spec fn digit_prefix(self,id:usize,n:nat,k:nat) -> bool {
        let a = self.at(0);
        let l = a.active.slots;
        let b = self.at(k as int);
        let keys = sum_keys(l[2].value,l[3].value,l[4].value,n);
        &&& k <= n && sum_frame(a,b,0,80int*k) && sum_start(b,id,0)
        &&& b.active.slots[6].value == 2*k
        &&& b.active.slots == l.update(6,b.active.slots[6])
        &&& cat_prefix(&a.heaps.last(),&b.heaps.last(),l[0].value,l[1].value,keys,k)
    }

    #[verifier::spinoff_prover]
    proof fn next_digit(self,fs:Seq<Function>,id:usize,n:nat,i:nat)
        requires digit_code(fs,id), self.digit_steps(fs,id), self.digit_entry(id,n),
            i < self.visits.len(), self.digit_prefix(id,n,i),
        ensures self.digit_prefix(id,n,i+1),
    {
        reveal(SumLoop::digit_steps);
        let a = self.at(0);
        let l = a.active.slots;
        let v = self.visits[i as int];
        let p = v.start;
        let x = v.part.at[7];
        let y = v.part.at[34];
        let b = self.at(i+1int);
        assert(p == self.at(i as int));
        v.head.digit_test(fs,id,p,x);
        assert(i < n);
        assert(x.active.slots[6].value == 2*i);
        v.part.digit_append(fs,id);
        v.tail.digit_increment(fs,id,y,b);
        assert(ext_equal(b.active.slots,l.update(6,b.active.slots[6])));
        let keys = sum_keys(l[2].value,l[3].value,l[4].value,n);
        assert(keys[i as int] == (48+pair_key(l[2].value,l[3].value,l[4].value,(2*i) as u64)) as u64);
        assert(cat_step(&p.heaps.last(),&b.heaps.last(),l[0].value,l[1].value,keys[i as int]));
        cat_extend(&a.heaps.last(),&p.heaps.last(),&b.heaps.last(),l[0].value,l[1].value,keys,i);
    }

    proof fn digits(self,fs:Seq<Function>,id:usize,n:nat,k:nat)
        requires digit_code(fs,id), self.digit_steps(fs,id), self.digit_entry(id,n),
            k <= self.visits.len(),
        ensures self.digit_prefix(id,n,k),
        decreases k,
    {
        if k == 0 {
            let a = self.at(0);
            let l = a.active.slots;
            assert(ext_equal(l,l.update(6,l[6])));
            cat_start(&a.heaps.last(),l[0].value,l[1].value,sum_keys(l[2].value,l[3].value,l[4].value,n));
        } else {
            self.digits(fs,id,n,(k-1) as nat);
            self.next_digit(fs,id,n,(k-1) as nat);
        }
    }

    proof fn digit_exit(self,fs:Seq<Function>,id:usize,n:nat)
        requires digit_code(fs,id), self.digit_steps(fs,id), self.digit_entry(id,n),
        ensures ({
            let a = self.at(0);
            let l = a.active.slots;
            let b = self.exit;
            let keys = sum_keys(l[2].value,l[3].value,l[4].value,n);
            &&& self.visits.len() == n && sum_frame(a,b,39,80int*n+8) && sum_start(b,id,39)
            &&& b.active.slots[6].value == 2*n && b.active.slots == l.update(6,b.active.slots[6])
            &&& cat_prefix(&a.heaps.last(),&b.heaps.last(),l[0].value,l[1].value,keys,n)
        }),
    {
        let k = self.visits.len();
        self.digits(fs,id,n,k);
        assert(self.at(k as int) == self.stop);
        reveal(SumLoop::digit_steps);
        self.last.digit_test(fs,id,self.stop,self.exit);
        assert(self.stop.active.slots[5].value == 2*n);
        assert(k == n);
    }
}

/// The caller has already pushed the six arguments. A successful return
/// replaces them with zero, preserving the suspended stack and frame.
pub struct SumDigitCall {
    pub caller: RowPoint,
    pub body: SumLoop,
    pub finish: RowPoint,
    pub resumed: RowPoint,
}

impl SumDigitCall {
    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize) -> bool {
        let a = self.caller.active;
        &&& a.id < fs.len() && a.vm.frame.pc < fs[a.id as int].code@.len()
        &&& self.caller.call(fs,self.body.at(0)) && self.body.at(0).active.id == id
        &&& self.body.digit_steps(fs,id)
        &&& string_local(fs,id,self.body.exit,self.finish)
        &&& self.finish.resume(fs,self.resumed)
    }

    pub open spec fn arguments(self,dst:u64,t:u64,a:u64,b:u64,c:u64,n:nat) -> bool {
        let s = self.caller.active.vm.stack;
        let m = s.len()-6;
        &&& s.len() >= 6 && self.caller.heaps.len() > 0
        &&& s[m].value == dst && s[m+1].value == t && s[m+2].value == a
        &&& s[m+3].value == b && s[m+4].value == c && s[m+5].value == 2*n
    }

    pub open spec fn returned(self,n:nat) -> bool {
        let a = self.caller.active;
        let b = self.resumed.active;
        let s = a.vm.stack;
        &&& self.body.visits.len() == n && self.resumed.heaps.len() > 0
        &&& self.resumed.callers == self.caller.callers && b.id == a.id && b.slots == a.slots
        &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
        &&& b.vm.frame.pc == a.vm.frame.pc+1 && b.vm.fuel+80*n+15 == a.vm.fuel
        &&& b.vm.stack == s.take(s.len()-6).push(ReplayWord { value: 0, origin: None })
    }

    #[verifier::spinoff_prover]
    pub proof fn read(self,fs:Seq<Function>,id:usize,dst:u64,t:u64,a:u64,b:u64,c:u64,n:nat)
        requires digit_code(fs,id), self.steps(fs,id), self.arguments(dst,t,a,b,c,n),
            n <= 32, cat_ready(&self.caller.heaps.last(),dst,t,sum_keys(a,b,c,n)),
        ensures self.returned(n), cat_prefix(&self.caller.heaps.last(),
            &self.resumed.heaps.last(),dst,t,sum_keys(a,b,c,n),n),
    {
        reveal(SumDigitCall::steps);
        let p = self.caller;
        let v = self.body.at(0);
        let l = v.active.slots;
        let s = p.active.vm.stack;
        let m = s.len()-6;
        assert(v.active.vm.frame.base == m && l.len() == 7);
        assert(l[0] == s[m] && l[1] == s[m+1] && l[2] == s[m+2]);
        assert(l[3] == s[m+3] && l[4] == s[m+4] && l[5] == s[m+5] && l[6] == arg(0));
        assert(self.body.digit_entry(id,n));
        self.body.digit_exit(fs,id,n);
        let e = self.body.exit;
        let r = self.finish;
        assert(e.active.kind(fs) == Kind::Local(Local::Push(0)));
        assert(r.active.vm.frame.pc == 40 && r.active.vm.stack == s.take(m).push(arg(0)));
        assert(r.callers.last() == p.active && r.callers.drop_last() == p.callers);
    }
}

proof fn sum_size(a:u64,b:u64,c:u64,n:nat)
    ensures sum_text(a,b,c,n).len() == 18*n,
    decreases n,
{
    if n > 0 {
        sum_size(a,b,c,(n-1) as nat);
        let i = sum_cell(a,b,c,(n-1) as u64);
        assert(column_witness(i).len() == 18);
    }
}

// Retaining the producer's table and pair strings allows the target to
// accumulate unrelated text and the heap to grow before the read.
proof fn keep_digit_input(h:ReplayHeap,z:ReplayHeap,dst:u64,t:u64,keys:Seq<u64>,n:nat)
    requires cat_ready(&h,dst,t,keys), n <= keys.len(), z.valid(),
        retains(&h,&z,t,h.words().len()),
        forall |i:int| 0 <= i < keys.len() ==> t < h.words()[t as int]@[(#[trigger] keys[i]) as int],
    ensures cat_ready(&z,dst,t,keys), cat_words(&h,t,keys,n) == cat_words(&z,t,keys,n),
    decreases n,
{
    assert(z.words()[t as int] == h.words()[t as int]);
    if n > 0 {
        keep_digit_input(h,z,dst,t,keys,(n-1) as nat);
        let src = h.words()[t as int]@[keys[n-1] as int];
        assert(t < src < h.words().len());
        assert(z.words()[src as int] == h.words()[src as int]);
    }
}

impl ColumnCall {
    /// Compose the column and pair producers with an actual sum_digits
    /// call. The separate padding read in clock_board is outside this call.
    #[verifier::spinoff_prover]
    pub proof fn read_sum_output(self, fs:Seq<Function>, parent:usize, id:usize, bytes:Seq<u8>,
        log:Seq<ColumnEffect>, extra:usize, tail:SumSuffix, a:u64, b:u64, c:u64, n:nat,
        reader:usize, d:SumDigitCall)
        requires self.sum_steps(fs,parent,id,bytes,log,extra,tail), n <= 32,
            digit_code(fs,reader), d.steps(fs,reader), ({
                let l = self.next.active.slots;
                let h = tail.exit().heaps.last();
                let z = d.caller.heaps.last();
                &&& d.arguments(l[23].value,l[25].value,a,b,c,n)
                &&& z.valid() && retains(&h,&z,l[25].value,h.words().len())
            }),
        ensures self.clock_tables(tail), d.returned(n), ({
            let h = d.caller.heaps.last();
            let z = d.resumed.heaps.last();
            let dst = self.next.active.slots[23].value as usize;
            &&& z.valid() && h.edited(&z,dst,h.words()[dst as int]@ + sum_text(a,b,c,2*n))
            &&& h.grew(&z,36int*n)
        }),
    {
        self.sum_output(fs,parent,id,bytes,log,extra,tail,a,b,c,n);
        let h = tail.exit().heaps.last();
        let z = d.caller.heaps.last();
        let t = self.next.active.slots[25].value;
        let dst = self.next.active.slots[23].value;
        let keys = sum_keys(a,b,c,n);
        pair_text(h,t,a,b,c,n,n);
        assert forall |i:int| 0 <= i < keys.len() implies
            t < h.words()[t as int]@[(#[trigger] keys[i]) as int] by {
            let k = keys[i] as int;
            assert(48 <= k < 112);
            assert(h.words()[t as int]@[k] == tail.start().heaps.last().words().len()+k-48);
        }
        keep_digit_input(h,z,dst,t,keys,n);
        d.read(fs,reader,dst,t,a,b,c,n);
        sum_size(a,b,c,2*n);
    }
}

}

const APPEND_WORD: [Kind;7] = {
    use Kind::{Local as L,Op};
    use Local::{Get,Push};
    [L(Get(0)),L(Push(32)),Op(16),L(Get(0)),L(Get(1)),Op(21),L(Push(0))]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn append_code(fs:Seq<Function>,word:usize) -> bool {
    let f = fs[word as int];
    &&& word < fs.len() && f.args == 2 && f.slots == 2 && f.code@.len() == 8
    &&& forall |i:int| 0 <= i < 7 ==> (#[trigger] f.code@[i]).kind == APPEND_WORD@[i]
    &&& f.code@[7].kind == Kind::Finish
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> append_code(fs@,word),
))]
pub fn check_append_word(fs:&[Function],word:usize) -> bool {
    if word >= fs.len() { return false; }
    let f = &fs[word];
    let c = &f.code;
    if f.args != 2 || f.slots != 2 || c.len() != 8 { return false; }
    let mut p = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= 7, c.len() == 8, c@ == fs@[word as int].code@,
            forall |i:int| 0 <= i < p ==> (#[trigger] c@[i]).kind == APPEND_WORD@[i],
        decreases 7-p,
    ))]
    while p < 7 {
        if !same_div_op(c[p].kind,APPEND_WORD[p]) { return false; }
        p += 1;
    }
    matches!(c[7].kind,Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
impl RowPoint {
    proof fn put_decimal(self, fs:Seq<Function>, b:RowPoint, ready:ReplayState)
        requires self.moved(fs,seq![],b,ready),
            self.active.id < fs.len(),
            self.active.vm.frame.pc+1 < fs[self.active.id as int].code@.len(),
            self.active.kind(fs) == Kind::Op(21),
            self.active.vm.stack.len() == self.active.vm.frame.base+2,
            self.heaps.len() > 0 && self.heaps.last().valid(),
        ensures ({
            let a = self.active;
            let u = a.vm;
            let v = b.active.vm;
            let h = self.heaps.last();
            let z = b.heaps.last();
            let n = u.frame.base as int;
            let dst = u.stack[n].value as int;
            let digits = crate::business_render::decimal(u.stack.last().value);
            &&& b.heaps == self.heaps.push(z) && z.valid() && 0 < dst < h.words().len()
            &&& h.edited(&z,dst as usize,h.words()[dst]@+ascii_column(digits))
            &&& h.grew(&z,digits.len() as int)
            &&& b.callers == self.callers && b.active.id == a.id && b.active.slots == a.slots
            &&& v.frame.pc == u.frame.pc+1 && v.frame.depth == u.frame.depth
            &&& v.frame.base == n && v.stack == u.stack.take(n) && v.fuel+3 == u.fuel
        }),
    {
        let h = &self.heaps.last();
        let z = &b.heaps.last();
        let u = self.active.vm;
        let n = u.frame.base as int;
        let k = Kind::Op(21);
        buffer_arity(k);
        let out = choose |r| #[trigger] buffer_completion(k,seq![],h,z,u.stack,ready.stack,
            u.fuel,ready.fuel,r,Ok(()));
        let args = u.stack.subrange(n,n+2);
        assert(buffer_effect(k,seq![],h,z,args,out));
        assert(args[0] == u.stack[n] && args[1] == u.stack.last());
        assert(out == Ok(None));
        assert(h.decimal_effect(z,args[0].value as usize,args[1].value,true));
    }
}

pub open spec fn remainder_text(r:u64) -> Seq<u64> {
    let digits = crate::business_render::decimal(r);
    seq![32u64] + Seq::new(digits.len(),|i:int| digits[i] as u64)
}

pub struct AppendWordCall {
    pub body: SumPart,
}

impl AppendWordCall {
    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,word:usize,a:RowPoint,b:RowPoint) -> bool {
        let x = self.body;
        &&& a.call(fs,x.at[0]) && x.at[0].active.id == word
        &&& x.steps(fs,word,0,7) && x.at[7].resume(fs,b)
    }

    #[verifier::spinoff_prover]
    proof fn append(self,fs:Seq<Function>,word:usize,a:RowPoint,b:RowPoint)
        requires append_code(fs,word), self.steps(fs,word,a,b),
            a.active.vm.stack.len() >= 2, a.heaps.len()>0, a.heaps.last().valid(),
        ensures ({
            let u = a.active;
            let v = b.active;
            let s = u.vm.stack;
            let n = s.len()-2;
            let dst = s[n].value as int;
            let h = a.heaps.last();
            let z = b.heaps.last();
            let text = remainder_text(s.last().value);
            &&& b.heaps.len() == a.heaps.len()+2 && z.valid() && 0 < dst < h.words().len()
            &&& h.edited(&z,dst as usize,h.words()[dst]@+text)
            &&& h.grew(&z,text.len() as int)
            &&& v.vm.stack == s.take(n).push(arg(0))
            &&& v.id == u.id && v.slots == u.slots && v.vm.frame.pc == u.vm.frame.pc+1
            &&& v.vm.frame.base == u.vm.frame.base && v.vm.frame.depth == u.vm.frame.depth
            &&& b.callers == a.callers && v.vm.fuel+13 == u.vm.fuel
        }),
    {
        reveal(AppendWordCall::steps);
        let x = self.body;
        let v = x.at;
        let s = a.active.vm.stack;
        let n = s.len()-2;
        let d = s[n].value as int;
        assert(v[0].active.slots[0] == s[n] && v[0].active.slots[1] == s.last());
        x.execute(fs,word,0,APPEND_WORD@[0]);
        x.execute(fs,word,1,APPEND_WORD@[1]);
        x.execute(fs,word,2,APPEND_WORD@[2]);
        v[2].table_push(fs,v[3],x.ready[2]);
        assert(ext_equal(v[3].active.vm.stack,s.take(n)));
        x.execute(fs,word,3,APPEND_WORD@[3]);
        x.execute(fs,word,4,APPEND_WORD@[4]);
        x.execute(fs,word,5,APPEND_WORD@[5]);
        v[5].put_decimal(fs,v[6],x.ready[5]);
        assert(ext_equal(v[6].active.vm.stack,s.take(n)));
        x.execute(fs,word,6,APPEND_WORD@[6]);
        assert(v[7].callers.last() == a.active && v[7].callers.drop_last() == a.callers);
        let h = a.heaps.last();
        let z = b.heaps.last();
        let text = remainder_text(s.last().value);
        assert(ext_equal(z.words()[d]@,h.words()[d]@+text));
        assert forall |j:int| 0 <= j < h.words().len() && j != d implies
            (#[trigger] z.words()[j]) == h.words()[j] by {
            assert(z.words()[j] == v[3].heaps.last().words()[j]);
        }
    }
}
}

const EUCLID_BODY: [Kind;20] = {
    use Kind::{Local as L,Op};
    use Local::{Get,Set,Push};
    [
        L(Get(12)),L(Get(14)),Op(7),L(Set(12)),
        L(Get(13)),L(Get(14)),Op(4),L(Set(9)),
        L(Get(7)),L(Get(9)),Kind::Call(0),Op(22),
        L(Get(11)),L(Push(1)),Op(0),L(Set(11)),
        L(Get(14)),L(Set(13)),L(Get(9)),L(Set(14)),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
// Bind the two successful guards and the loop. Error text and failure
// dispatch in the two skipped arms need their own rejection proof.
pub closed spec fn euclid_code(fs:Seq<Function>,id:usize,neg:usize,word:usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& id < fs.len() && neg_code(fs,neg) && append_code(fs,word)
    &&& f.args == 8 && f.slots == 15 && c.len() > 47
    &&& c[0].kind == Kind::Local(Local::Get(1)) && c[1].kind == Kind::Call(neg)
    &&& c[2].kind == Kind::If(6)
    &&& c[6].kind == Kind::Local(Local::Get(0)) && c[7].kind == Kind::Local(Local::Set(13))
    &&& c[8].kind == Kind::Local(Local::Get(1)) && c[9].kind == Kind::Local(Local::Set(14))
    &&& c[10].kind == Kind::Local(Local::Push(1)) && c[11].kind == Kind::Local(Local::Set(12))
    &&& c[12].kind == Kind::Loop && c[13].kind == Kind::Local(Local::Get(14))
    &&& c[14].kind == Kind::Call(neg) && c[15].kind == Kind::If(18)
    &&& c[16].kind == Kind::Break(39)
    &&& forall |j:int| 0 <= j < 20 ==> (#[trigger] c[18+j]).kind ==
        (if j == 10 { Kind::Call(word) } else { EUCLID_BODY@[j] })
    &&& c[38].kind == Kind::End(Some(12))
    &&& c[39].kind == Kind::Local(Local::Get(11)) && c[40].kind == Kind::Local(Local::Get(6))
    &&& c[41].kind == Kind::Op(10) && c[42].kind == Kind::Call(neg) && c[43].kind == Kind::If(47)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> euclid_code(fs@,id,neg,word),
))]
pub fn check_clock_prefix(fs:&[Function],id:usize,neg:usize,word:usize) -> bool {
    use Kind::{Local as L,Op,Loop,If,End,Break,Call};
    use Local::{Get,Set,Push};
    if id >= fs.len() || !check_neg_call(fs,neg) || !check_append_word(fs,word) { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 8 || f.slots != 15 || c.len() <= 47 { return false; }
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= 20, c.len() > 47, c@ == fs@[id as int].code@,
            forall |i:int| 0 <= i < j ==> (#[trigger] c@[18+i]).kind ==
                (if i == 10 { Kind::Call(word) } else { EUCLID_BODY@[i] }),
        decreases 20-j,
    ))]
    while j < 20 {
        let op = if j == 10 { Call(word) } else { EUCLID_BODY[j] };
        if !same_div_op(c[18+j].kind,op) { return false; }
        j += 1;
    }
    matches!(c[0].kind,L(Get(1))) && matches!(c[1].kind,Call(k) if k == neg)
        && matches!(c[2].kind,If(6))
        && matches!(c[6].kind,L(Get(0))) && matches!(c[7].kind,L(Set(13)))
        && matches!(c[8].kind,L(Get(1))) && matches!(c[9].kind,L(Set(14)))
        && matches!(c[10].kind,L(Push(1))) && matches!(c[11].kind,L(Set(12)))
        && matches!(c[12].kind,Loop) && matches!(c[13].kind,L(Get(14)))
        && matches!(c[14].kind,Call(k) if k == neg) && matches!(c[15].kind,If(18))
        && matches!(c[16].kind,Break(39)) && matches!(c[38].kind,End(Some(12)))
        && matches!(c[39].kind,L(Get(11))) && matches!(c[40].kind,L(Get(6)))
        && matches!(c[41].kind,Op(10)) && matches!(c[42].kind,Call(k) if k == neg)
        && matches!(c[43].kind,If(47))
}

#[cfg(verus_keep_ghost)]
verus! {
impl SumPart {
    proof fn clock_op(self,fs:Seq<Function>,id:usize,neg:usize,word:usize,p:int)
        requires euclid_code(fs,id,neg,word),18 <= p < 38, p != 28,
            self.edge(fs,id,p), self.at[p].active.vm.frame.pc == p,
        ensures self.executed(fs,id,p,EUCLID_BODY@[p-18]),
    {
        assert(fs[id as int].code@[18+(p-18)].kind == EUCLID_BODY@[p-18]);
        self.execute(fs,id,p,EUCLID_BODY@[p-18]);
    }
}

pub struct EuclidRound {
    pub code: SumPart,
    pub writer: AppendWordCall,
}

impl EuclidRound {
    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,word:usize,b:RowPoint) -> bool {
        let x = self.code;
        &&& x.at.len() > 38
        &&& x.steps(fs,id,18,28) && self.writer.steps(fs,word,x.at[28],x.at[29])
        &&& x.steps(fs,id,29,38) && string_dispatch(fs,id,x.at[38],b)
        &&& crate::procedure::data_effect(x.at[29].active.kind(fs),PRIMITIVES@,
            x.at[29].active.vm.frame.base,x.at[29].active.vm.stack,x.at[29].active.vm.fuel,
            x.ready[29].stack,x.ready[29].fuel)
    }

    #[verifier::spinoff_prover]
    proof fn remainder(self,fs:Seq<Function>,id:usize,neg:usize,word:usize)
        requires euclid_code(fs,id,neg,word), self.code.steps(fs,id,18,28),
            self.code.at[18].active.vm.frame.pc == 18,
            self.code.at[18].active.slots.len() == 15,
        ensures ({
            let a = self.code.at[18];
            let b = self.code.at[28];
            let l = a.active.slots;
            let m = b.active.slots;
            let s = a.active.vm.stack;
            &&& b.active.vm.frame.pc == 28 && b.active.id == id && a.active.id == id
            &&& b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.callers == a.callers && b.heaps == a.heaps
            &&& l[14].value != 0 && m == l.update(12,m[12]).update(9,m[9])
            &&& m[9].value == l[13].value % l[14].value && m[12].value == l[12].value & l[14].value
            &&& b.active.vm.stack == s.push(l[7]).push(m[9])
            &&& b.active.vm.fuel+16 == a.active.vm.fuel
        }),
    {
        let x = self.code;
        let v = x.at;
        let l = v[18].active.slots;
        let s = v[18].active.vm.stack;
        x.clock_op(fs,id,neg,word,18);
        x.clock_op(fs,id,neg,word,19);
        x.clock_op(fs,id,neg,word,20);
        assert(ext_equal(v[21].active.vm.stack.drop_last(),s));
        x.clock_op(fs,id,neg,word,21);
        x.clock_op(fs,id,neg,word,22);
        x.clock_op(fs,id,neg,word,23);
        x.clock_op(fs,id,neg,word,24);
        assert(ext_equal(v[25].active.vm.stack.drop_last(),s));
        x.clock_op(fs,id,neg,word,25);
        x.clock_op(fs,id,neg,word,26);
        x.clock_op(fs,id,neg,word,27);
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize,word:usize,b:RowPoint)
        requires euclid_code(fs,id,neg,word),self.steps(fs,id,word,b),self.code.at.len()>38, ({
            let a = self.code.at[18];
            &&& a.active.vm.frame.pc == 18 && a.active.slots.len() == 15
            &&& a.active.slots[11].value < 92 && a.heaps.len()>0 && a.heaps.last().valid()
        }),
        ensures ({
            let a = self.code.at[18];
            let l = a.active.slots;
            let m = b.active.slots;
            let d = l[7].value as int;
            let h = a.heaps.last();
            let z = b.heaps.last();
            let text = remainder_text(m[14].value);
            &&& sum_frame(a,b,12,42) && b.active.id == id
            &&& l[14].value != 0 && m.len() == 15 && m[13] == l[14]
            &&& m[14].value == l[13].value % l[14].value && m[9] == m[14]
            &&& m[11].value == l[11].value+1 && m[12].value == l[12].value & l[14].value
            &&& forall |j:int| 0 <= j < 11 && j != 9 ==> (#[trigger] m[j]) == l[j]
            &&& b.heaps.len() == a.heaps.len()+2 && z.valid() && 0 < d < h.words().len()
            &&& h.edited(&z,d as usize,h.words()[d]@+text) && h.grew(&z,text.len() as int)
        }),
    {
        reveal(EuclidRound::steps);
        let x = self.code;
        let v = x.at;
        let l = v[18].active.slots;
        let s = v[18].active.vm.stack;
        self.remainder(fs,id,neg,word);
        self.writer.append(fs,word,v[28],v[29]);
        assert(ext_equal(v[28].active.vm.stack.take(s.len() as int),s));
        x.clock_op(fs,id,neg,word,29);
        crate::audit_rules::drop_row();
        assert(v[29].active.vm.frame.pc == 29);
        assert(v[29].active.kind(fs) == Kind::Op(22));
        assert(v[29].moved(fs,seq![],v[30],x.ready[29]));
        assert(v[30].active.vm.fuel+2 == v[29].active.vm.fuel);
        assert(ext_equal(v[30].active.vm.stack,s));
        x.clock_op(fs,id,neg,word,30);
        x.clock_op(fs,id,neg,word,31);
        x.clock_op(fs,id,neg,word,32);
        vstd::arithmetic::div_mod::lemma_small_mod((l[11].value+1) as nat,18446744073709551616nat);
        assert(v[33].active.vm.stack.last().value == l[11].value+1);
        assert(ext_equal(v[33].active.vm.stack.drop_last(),s));
        x.clock_op(fs,id,neg,word,33);
        x.clock_op(fs,id,neg,word,34);
        x.clock_op(fs,id,neg,word,35);
        x.clock_op(fs,id,neg,word,36);
        x.clock_op(fs,id,neg,word,37);
        assert(v[38].active.vm.frame.pc == 38);
        assert(ext_equal(v[38].active.vm.stack,s));
        assert(b.active.vm.frame.pc == 12);
        assert(v[18].active.id == id);
        assert(v[30].active.vm.fuel+2 == v[29].active.vm.fuel);
        assert(b.active.vm.fuel+42 == v[18].active.vm.fuel);
        assert(b.active.vm.stack == s);
        assert(b.callers == v[18].callers);
        assert(b.active.vm.frame.base == v[18].active.vm.frame.base);
        assert(b.active.vm.frame.depth == v[18].active.vm.frame.depth);
        assert(sum_frame(v[18],b,12,42));
    }
}
}

const INCREMENTS: [Kind;39] = {
    use Kind::{Local as L,Op,If,End};
    use Local::{Get,Push,Set};
    [
        L(Get(0)),L(Push(1)),Op(8),L(Set(0)),
        L(Get(1)),If(11),L(Get(0)),L(Push(4)),Op(8),L(Set(0)),End(None),
        L(Push(1)),L(Get(1)),Op(11),If(20),L(Get(0)),L(Push(66)),Op(8),L(Set(0)),End(None),
        L(Push(2)),L(Get(1)),Op(11),If(29),L(Get(0)),L(Push(16)),Op(8),L(Set(0)),End(None),
        L(Push(3)),L(Get(1)),Op(11),If(38),L(Get(0)),L(Push(32)),Op(8),L(Set(0)),End(None),
        L(Get(0)),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn increments_code(fs:Seq<Function>,id:usize) -> bool {
    let f = fs[id as int];
    &&& id < fs.len() && f.args == 2 && f.slots == 2 && f.code@.len() == 40
    &&& forall |i:int| 0 <= i < 39 ==> (#[trigger] f.code@[i]).kind == INCREMENTS@[i]
    &&& f.code@[39].kind == Kind::Finish
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> increments_code(fs@,id),
))]
pub fn check_increments(fs:&[Function],id:usize) -> bool {
    if id >= fs.len() { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 2 || f.slots != 2 || c.len() != 40 { return false; }
    let mut p = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= 39, c.len() == 40, c@ == fs@[id as int].code@,
            forall |i:int| 0 <= i < p ==> (#[trigger] c@[i]).kind == INCREMENTS@[i],
        decreases 39-p,
    ))]
    while p < 39 {
        if !same_div_op(c[p].kind,INCREMENTS[p]) { return false; }
        p += 1;
    }
    matches!(c[39].kind,Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn increment_bits(sel:u64,n:u64) -> u64 {
    let s = sel | 1u64;
    let s = if n > 0 { s | 4u64 } else { s };
    let s = if n > 1 { s | 66u64 } else { s };
    let s = if n > 2 { s | 16u64 } else { s };
    if n > 3 { s | 32u64 } else { s }
}

pub open spec fn increment_ticks(n:u64) -> int {
    33 + (if n > 0 {7int} else {0int}) + (if n > 1 {7int} else {0int})
       + (if n > 2 {7int} else {0int}) + (if n > 3 {7int} else {0int})
}

pub struct IncrementCall {
    pub caller: RowPoint,
    pub body: SumPart,
    pub next: RowPoint,
}

impl IncrementCall {
    #[verifier::opaque]
    spec fn test(self,fs:Seq<Function>,id:usize,p:int) -> bool {
        let x = self.body;
        let a = x.at[p];
        let b = x.at[if a.active.vm.stack.last().value != 0 {p+1} else {p+6}];
        &&& b.active.id == id && b.active.slots == a.active.slots
        &&& b.callers == a.callers && b.heaps == a.heaps
        &&& step_result::<()>(fs,id as int,a.active.vm,b.active.vm,Ok(ReplayProgress::Moved))
        &&& a.active.vm.stack.last().value != 0 ==> {
            let u = x.at[p+5];
            let v = x.at[p+6];
            &&& x.steps(fs,id,p+1,p+5)
            &&& v.active.id == id && v.active.slots == u.active.slots
            &&& v.callers == u.callers && v.heaps == u.heaps
            &&& step_result::<()>(fs,id as int,u.active.vm,v.active.vm,Ok(ReplayProgress::Moved))
        }
    }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize) -> bool {
        let x = self.body;
        &&& self.caller.call(fs,x.at[0]) && x.at[0].active.id == id
        &&& x.steps(fs,id,0,5) && self.test(fs,id,5)
        &&& x.steps(fs,id,11,14) && self.test(fs,id,14)
        &&& x.steps(fs,id,20,23) && self.test(fs,id,23)
        &&& x.steps(fs,id,29,32) && self.test(fs,id,32)
        &&& x.steps(fs,id,38,39) && x.at[39].resume(fs,self.next)
    }

    proof fn flag(self,fs:Seq<Function>,id:usize,p:int,mask:u64)
        requires increments_code(fs,id), self.test(fs,id,p),
            (p == 5 && mask == 4) || (p == 14 && mask == 66) ||
            (p == 23 && mask == 16) || (p == 32 && mask == 32),
            self.body.at.len() >= 40, ({
                let a = self.body.at[p].active;
                &&& a.id == id && a.vm.frame.pc == p && a.slots.len() == 2
                &&& a.vm.stack.len() == a.vm.frame.base+1
            }),
        ensures ({
            let a = self.body.at[p];
            let b = self.body.at[p+6];
            let m = b.active.slots;
            let l = a.active.slots;
            let set = a.active.vm.stack.last().value != 0;
            &&& b.callers == a.callers && b.heaps == a.heaps && b.active.id == id
            &&& b.active.vm.frame.pc == p+6 && b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.stack == a.active.vm.stack.drop_last()
            &&& b.active.vm.fuel + (if set {8int} else {1int}) == a.active.vm.fuel
            &&& m.len() == 2 && m[1] == l[1]
            &&& m[0].value == if set { l[0].value | mask } else { l[0].value }
        }),
    {
        reveal(IncrementCall::test);
        let x = self.body;
        let c = fs[id as int].code@;
        assert(c[p].kind == Kind::If((p+6) as usize));
        if x.at[p].active.vm.stack.last().value != 0 {
            assert(c[p+1].kind == Kind::Local(Local::Get(0)));
            assert(c[p+2].kind == Kind::Local(Local::Push(mask)));
            assert(c[p+3].kind == Kind::Op(8));
            assert(c[p+4].kind == Kind::Local(Local::Set(0)));
            assert(c[p+5].kind == Kind::End(None));
            x.execute(fs,id,p+1,Kind::Local(Local::Get(0)));
            x.execute(fs,id,p+2,Kind::Local(Local::Push(mask)));
            x.execute(fs,id,p+3,Kind::Op(8));
            x.execute(fs,id,p+4,Kind::Local(Local::Set(0)));
        }
    }

    #[verifier::spinoff_prover]
    pub proof fn result(self,fs:Seq<Function>,id:usize)
        requires increments_code(fs,id), self.steps(fs,id), self.caller.active.vm.stack.len() >= 2,
        ensures ({
            let a = self.caller.active;
            let b = self.next.active;
            let s = a.vm.stack;
            let n = s.len()-2;
            &&& b.vm.stack == s.take(n).push(b.vm.stack.last())
            &&& b.vm.stack.last().value == increment_bits(s[n].value,s.last().value)
            &&& b.id == a.id && b.slots == a.slots && b.vm.frame.pc == a.vm.frame.pc+1
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.caller.heaps && self.next.callers == self.caller.callers
            &&& b.vm.fuel+increment_ticks(s.last().value) == a.vm.fuel
        }),
    {
        reveal(IncrementCall::steps);
        let a = self.caller.active;
        let s = a.vm.stack;
        let n = s.len()-2;
        let x = self.body;
        let v = x.at;
        let count = s.last().value;
        assert(v[0].active.slots[0] == s[n] && v[0].active.slots[1] == s.last());
        x.execute(fs,id,0,INCREMENTS@[0]);
        x.execute(fs,id,1,INCREMENTS@[1]);
        x.execute(fs,id,2,INCREMENTS@[2]);
        x.execute(fs,id,3,INCREMENTS@[3]);
        x.execute(fs,id,4,INCREMENTS@[4]);
        assert(v[5].active.vm.stack.last().value == count);
        self.flag(fs,id,5,4);
        x.execute(fs,id,11,INCREMENTS@[11]);
        x.execute(fs,id,12,INCREMENTS@[12]);
        x.execute(fs,id,13,INCREMENTS@[13]);
        assert(v[14].active.vm.stack.last().value != 0 <==> count > 1);
        self.flag(fs,id,14,66);
        x.execute(fs,id,20,INCREMENTS@[20]);
        x.execute(fs,id,21,INCREMENTS@[21]);
        x.execute(fs,id,22,INCREMENTS@[22]);
        assert(v[23].active.vm.stack.last().value != 0 <==> count > 2);
        self.flag(fs,id,23,16);
        x.execute(fs,id,29,INCREMENTS@[29]);
        x.execute(fs,id,30,INCREMENTS@[30]);
        x.execute(fs,id,31,INCREMENTS@[31]);
        assert(v[32].active.vm.stack.last().value != 0 <==> count > 3);
        self.flag(fs,id,32,32);
        assert(v[38].active.slots[0].value == increment_bits(s[n].value,count));
        x.execute(fs,id,38,INCREMENTS@[38]);
        assert(v[39].callers.last() == a && v[39].callers.drop_last() == self.caller.callers);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn clock_increment_code(fs:Seq<Function>,id:usize,inc:usize) -> bool {
    let c = fs[id as int].code@;
    &&& id < fs.len() && 97 < c.len() && increments_code(fs,inc)
    &&& c[93].kind == Kind::Local(Local::Get(8)) && c[94].kind == Kind::Local(Local::Get(11))
    &&& c[95].kind == Kind::Call(inc) && c[96].kind == Kind::Local(Local::Set(8))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> clock_increment_code(fs@,id,inc),
))]
pub fn check_clock_increment(fs:&[Function],id:usize,inc:usize) -> bool {
    if id >= fs.len() || !check_increments(fs,inc) { return false; }
    let c = &fs[id].code;
    c.len() > 97 && matches!(c[93].kind,Kind::Local(Local::Get(8)))
        && matches!(c[94].kind,Kind::Local(Local::Get(11)))
        && matches!(c[95].kind,Kind::Call(k) if k == inc)
        && matches!(c[96].kind,Kind::Local(Local::Set(8)))
}

const CLOCK_SUM: [Kind;14] = {
    use Kind::{Local as L,Op};
    use Local::{Get,Push,Set};
    [L(Get(11)),L(Push(1)),Op(1),L(Set(10)),L(Get(2)),L(Get(4)),L(Get(10)),
     L(Push(1)),L(Get(10)),L(Push(1)),Op(9),L(Get(11)),Op(9),L(Push(8))]
};

const CLOCK_PAD: [Kind;9] = {
    use Kind::{Local as L,Op};
    use Local::{Get,Push};
    [Op(22),L(Get(2)),L(Get(4)),L(Push(112)),Op(14),Op(17),L(Get(3)),L(Get(8)),L(Get(5))]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn clock_sum_code(fs:Seq<Function>,id:usize,reader:usize,board:usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& id < fs.len() && f.args == 8 && f.slots == 15 && c.len() == 123
    &&& forall |i:int| 97 <= i < 111 ==> (#[trigger] c[i]).kind == CLOCK_SUM@[i-97]
    &&& c[111].kind == Kind::Call(reader)
    &&& forall |i:int| 112 <= i < 121 ==> (#[trigger] c[i]).kind == CLOCK_PAD@[i-112]
    &&& c[121].kind == Kind::Call(board) && c[122].kind == Kind::Finish
    &&& digit_code(fs,reader) && board_edges_code(fs,board) && board_body_code(fs,board)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> clock_sum_code(fs@,id,reader,board),
))]
pub fn check_clock_sum(fs:&[Function],id:usize,reader:usize,board:usize) -> bool {
    if id >= fs.len() || !check_digit_code(fs,reader)
        || !check_board_edges(fs,board) || !check_board_body(fs,board) { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 8 || f.slots != 15 || c.len() != 123 { return false; }
    let mut p = 97usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 97 <= p <= 111, c.len() == 123, c@ == fs@[id as int].code@,
            forall |i:int| 97 <= i < p ==> (#[trigger] c@[i]).kind == CLOCK_SUM@[i-97],
        decreases 111-p,
    ))]
    while p < 111 {
        if !same_div_op(c[p].kind,CLOCK_SUM[p-97]) { return false; }
        p += 1;
    }
    p = 112;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 112 <= p <= 121, c.len() == 123, c@ == fs@[id as int].code@,
            forall |i:int| 112 <= i < p ==> (#[trigger] c@[i]).kind == CLOCK_PAD@[i-112],
        decreases 121-p,
    ))]
    while p < 121 {
        if !same_div_op(c[p].kind,CLOCK_PAD[p-112]) { return false; }
        p += 1;
    }
    matches!(c[111].kind,Kind::Call(k) if k == reader)
        && matches!(c[121].kind,Kind::Call(k) if k == board) && matches!(c[122].kind,Kind::Finish)
}

#[cfg(verus_keep_ghost)]
verus! {
/// The suffix starts after the increment selector has been saved.
/// The low byte is computed and the other 56 columns come from sums[112].
pub struct ClockColumns {
    pub code: SumPart,
    pub digits: SumDigitCall,
    pub board: BoardLoop,
    pub next: RowPoint,
}

impl ClockColumns {
    pub open spec fn start(self) -> RowPoint { self.code.at[97] }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,reader:usize,board:usize) -> bool {
        let x = self.code;
        &&& x.steps(fs,id,97,111) && self.digits.caller == x.at[111]
        &&& self.digits.steps(fs,reader) && self.digits.resumed == x.at[112]
        &&& crate::procedure::data_effect(x.at[112].active.kind(fs),PRIMITIVES@,
            x.at[112].active.vm.frame.base,x.at[112].active.vm.stack,x.at[112].active.vm.fuel,
            x.ready[112].stack,x.ready[112].fuel)
        &&& x.steps(fs,id,112,121) && x.at[121].call(fs,self.board.start)
        &&& self.board.steps(fs,board) && self.board.end.next.resume(fs,self.next)
    }

    pub open spec fn entry(self,id:usize) -> bool {
        let a = self.start();
        &&& a.active.id == id && a.active.vm.frame.pc == 97 && a.active.slots.len() == 15
        &&& a.active.vm.stack.len() == a.active.vm.frame.base
        &&& a.heaps.len() > 0 && a.heaps.last().valid()
        &&& 1 <= a.active.slots[11].value < 256
    }

    #[verifier::spinoff_prover]
    proof fn prepare(self,fs:Seq<Function>,id:usize,reader:usize,board:usize)
        requires clock_sum_code(fs,id,reader,board), self.steps(fs,id,reader,board), self.entry(id),
        ensures self.digits.steps(fs,reader), ({
            let a = self.start();
            let l = a.active.slots;
            let m = l[11].value;
            let n = (m-1) as u64;
            let b = self.digits.caller;
            let s = a.active.vm.stack;
            &&& b.active.id == id && b.active.vm.frame.pc == 111 && b.active.vm.fuel+23 == a.active.vm.fuel
            &&& a.heaps == b.heaps && a.callers == b.callers
            &&& b.active.vm.frame.base == a.active.vm.frame.base && b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.slots == l.update(10,b.active.slots[10]) && b.active.slots[10].value == n
            &&& self.digits.arguments(l[2].value,l[4].value,n,1,n ^ 1u64 ^ m,4)
            &&& b.active.vm.stack.len() == s.len()+6 && b.active.vm.stack.take(s.len() as int) == s
        }),
    {
        reveal(ClockColumns::steps);
        let x = self.code;
        x.execute(fs,id,97,CLOCK_SUM@[0]);
        x.execute(fs,id,98,CLOCK_SUM@[1]);
        x.execute(fs,id,99,CLOCK_SUM@[2]);
        x.execute(fs,id,100,CLOCK_SUM@[3]);
        x.execute(fs,id,101,CLOCK_SUM@[4]);
        x.execute(fs,id,102,CLOCK_SUM@[5]);
        x.execute(fs,id,103,CLOCK_SUM@[6]);
        x.execute(fs,id,104,CLOCK_SUM@[7]);
        x.execute(fs,id,105,CLOCK_SUM@[8]);
        x.execute(fs,id,106,CLOCK_SUM@[9]);
        x.execute(fs,id,107,CLOCK_SUM@[10]);
        x.execute(fs,id,108,CLOCK_SUM@[11]);
        x.execute(fs,id,109,CLOCK_SUM@[12]);
        x.execute(fs,id,110,CLOCK_SUM@[13]);
        let l = self.start().active.slots;
        let s = self.start().active.vm.stack;
        let v = self.digits.caller.active.vm.stack;
        assert(x.at[101].active.slots[10].value == l[11].value-1);
        assert(ext_equal(v.take(s.len() as int),s));
        let base = s.len() as int;
        assert(v[base] == l[2] && v[base+1] == l[4]);
        assert(v[base+2].value == l[11].value-1 && v[base+3] == arg(1));
        assert(v[base+4].value == x.at[101].active.slots[10].value ^ 1u64 ^ l[11].value);
        assert(v[base+5] == arg(8));
    }
}


/// The XOR carry into each position is zero beyond the low byte.
/// Prove the emitted suffix matches the ordinary 64-column expansion.
proof fn clock_zero(a:u64,c:u64,i:u64)
    requires a < 256, c < 256, 8 <= i < 64,
    ensures sum_cell(a,1,c,i) == sum_cell(0,0,0,(i-8) as u64),
{
    assert(a >> i == 0u64 && c >> i == 0u64 && 1u64 >> i == 0u64
        && 0u64 >> (i.wrapping_sub(8)) == 0u64) by(bit_vector)
        requires a < 256, c < 256, 8 <= i < 64;
}

proof fn clock_text(a:u64,c:u64,n:nat)
    requires a < 256, c < 256, n <= 56,
    ensures sum_text(a,1,c,8+n) == sum_text(a,1,c,8)+sum_text(0,0,0,n),
    decreases n,
{
    if n == 0 {
        assert(ext_equal(sum_text(a,1,c,8)+seq![],sum_text(a,1,c,8)));
    } else {
        clock_text(a,c,(n-1) as nat);
        let i = (7+n) as u64;
        clock_zero(a,c,i);
        let x = sum_text(a,1,c,8);
        let y = sum_text(0,0,0,(n-1) as nat);
        let z = column_witness(sum_cell(0,0,0,(n-1) as u64));
        assert(sum_text(a,1,c,8+n) == (x+y)+z);
        assert(ext_equal((x+y)+z,x+(y+z)));
    }
}

impl ClockColumns {
    /// Charge drop, the three operands and the get/cat pair. At the
    /// next call site the proof arguments must still use sound and pairs.
    #[verifier::spinoff_prover]
    proof fn pad(self,fs:Seq<Function>,id:usize,reader:usize,board:usize)
        requires clock_sum_code(fs,id,reader,board), self.steps(fs,id,reader,board),
            self.entry(id), self.digits.returned(4), self.digits.resumed.heaps.last().valid(),
        ensures ({
            let x = self.code;
            let a = self.start();
            let l = a.active.slots;
            let b = x.at[121];
            let v = b.active.vm;
            &&& b.active.id == id && v.frame.pc == 121 && b.active.slots == self.digits.caller.active.slots
            &&& b.callers == a.callers && b.heaps.len() > 0
            &&& v.frame.base == a.active.vm.frame.base && v.frame.depth == a.active.vm.frame.depth
            &&& v.fuel+373 == a.active.vm.fuel && x.at[118].active.vm.fuel+370 == a.active.vm.fuel
            &&& v.stack == a.active.vm.stack.push(l[3]).push(l[8]).push(l[5])
            &&& cat_step(&self.digits.resumed.heaps.last(),&b.heaps.last(),l[2].value,l[4].value,112)
        }),
    {
        self.prepare(fs,id,reader,board);
        reveal(ClockColumns::steps);
        let x = self.code;
        let l = self.start().active.slots;
        let s = self.start().active.vm.stack;
        let v = x.at[112].active.vm;
        let m = s.len() as int;
        assert(v.stack == s.push(arg(0)));
        x.execute(fs,id,112,CLOCK_PAD@[0]);
        crate::audit_rules::drop_row();
        assert(ext_equal(v.stack.take(m),s));
        assert(x.at[113].active.vm.frame.pc == 113 && x.at[113].active.vm.stack == s);
        x.execute(fs,id,113,CLOCK_PAD@[1]);
        x.execute(fs,id,114,CLOCK_PAD@[2]);
        x.execute(fs,id,115,CLOCK_PAD@[3]);
        x.execute(fs,id,116,CLOCK_PAD@[4]);
        assert(x.at[117].active.vm.frame.pc == 117);
        x.execute(fs,id,117,CLOCK_PAD@[5]);
        let g = BoardCat { start:x.at[116], read:x.ready[116], cat:x.at[117],
                           write:x.ready[117], next:x.at[118] };
        reveal(BoardCat::steps);
        assert(g.steps(fs,id));
        g.advance(fs,id);
        let w = g.start.active.vm.stack;
        assert(w[m] == l[2] && w[m+1] == l[4] && w[m+2] == arg(112));
        assert(ext_equal(w.take(m),s));
        x.execute(fs,id,118,CLOCK_PAD@[6]);
        x.execute(fs,id,119,CLOCK_PAD@[7]);
        x.execute(fs,id,120,CLOCK_PAD@[8]);
        let b = x.at[121];
        assert(x.at[113].active.vm.fuel + 2 == v.fuel);
        assert(x.at[118].active.vm.fuel+370 == self.start().active.vm.fuel);
        assert(b.active.vm.fuel+373 == self.start().active.vm.fuel);
        assert(b.active.slots == self.digits.caller.active.slots);
        assert(b.callers == self.start().callers && b.heaps.len() > 0);
        assert(ext_equal(b.active.vm.stack,s.push(l[3]).push(l[8]).push(l[5])));
        assert(cat_step(&self.digits.resumed.heaps.last(),&b.heaps.last(),l[2].value,l[4].value,112));
    }
}


/// The initial 8 columns and final 56-column append touch only goal.
/// Source strings may be shared, but the pad must remain read-only.
proof fn clock_append(h:ReplayHeap,x:ReplayHeap,z:ReplayHeap,g:u64,t:u64,a:u64,c:u64)
    requires a < 256, c < 256, 0 < g < t < h.words().len(),
        h.words()[t as int]@.len() == 113, ({
            let pad = h.words()[t as int]@[112] as int;
            &&& t < pad < h.words().len() && h.words()[pad]@ == sum_text(0,0,0,56)
        }),
        h.edited(&x,g as usize,h.words()[g as int]@+sum_text(a,1,c,8)), h.grew(&x,144),
        cat_step(&x,&z,g,t,112),
    ensures h.edited(&z,g as usize,h.words()[g as int]@+sum_text(a,1,c,64)),
        h.grew(&z,1152), z.valid(),
{
    assert(x.words()[t as int] == h.words()[t as int]);
    let pad = h.words()[t as int]@[112] as int;
    assert(x.words()[pad] == h.words()[pad]);
    sum_size(0,0,0,56);
    clock_text(a,c,56);
    let old = h.words()[g as int]@;
    let low = sum_text(a,1,c,8);
    let high = sum_text(0,0,0,56);
    assert(ext_equal((old+low)+high,old+(low+high)));
    assert forall |j:int| 0 <= j < h.words().len() && j != g implies
        (#[trigger] z.words()[j]) == h.words()[j] by { assert(z.words()[j] == x.words()[j]); }
}

proof fn clock_keys(sel:u64)
    ensures forall |i:int| 0 <= i < 21 ==> div_key(#[trigger] board_flags(sel)[i],true),
{
    assert forall |i:int| 0 <= i < 21 implies div_key(#[trigger] board_flags(sel)[i],true)
    by {
        if i < 20 { assert(board_flags(sel)[i] == board_index(sel,i as u64)); }
    }
}

impl ClockColumns {
    /// Finish on the original stack. The last board string at index 41
    /// is included even when none of the first twenty flags is set.
    #[verifier::spinoff_prover]
    proof fn close(self,fs:Seq<Function>,id:usize,reader:usize,board:usize)
        requires clock_sum_code(fs,id,reader,board), self.steps(fs,id,reader,board),
            self.entry(id), self.digits.returned(4), self.digits.resumed.heaps.last().valid(), ({
                let l = self.start().active.slots;
                let z = self.code.at[121].heaps.last();
                &&& cat_ready(&z,l[3].value,l[5].value,board_flags(l[8].value))
            }),
        ensures ({
            let a = self.start();
            let l = a.active.slots;
            let w = self.code.at[121];
            let z = self.next;
            let b = z.active;
            &&& self.board.bodies.len() == 20
            &&& z.callers == a.callers && b.id == id && b.vm.frame.pc == 122 && b.kind(fs) == Kind::Finish
            &&& b.vm.frame.depth == a.active.vm.frame.depth && b.vm.frame.base == a.active.vm.frame.base
            &&& b.vm.stack == a.active.vm.stack.push(arg(0)) && b.slots == w.active.slots
            &&& z.heaps.len() == w.heaps.len()+42
            &&& b.vm.fuel + board_ticks(l[8].value,20) + 22 == w.active.vm.fuel
            &&& 820 <= board_ticks(l[8].value,20) <= 1020
            &&& cat_prefix(&w.heaps.last(),&z.heaps.last(),l[3].value,l[5].value,board_flags(l[8].value),21)
        }),
    {
        self.pad(fs,id,reader,board);
        reveal(ClockColumns::steps);
        let a = self.start();
        let s = a.active.vm.stack;
        let l = a.active.slots;
        let call = self.code.at[121].active;
        let b = self.board.start.active;
        assert(b.id == board && b.vm.frame.base == s.len());
        assert(b.slots[0] == l[3] && b.slots[1] == l[8] && b.slots[2] == l[5]);
        assert(b.slots[3].value == 0);
        assert(ext_equal(call.vm.stack.take(s.len() as int),s));
        self.board.finish(fs,board);
        assert(self.board.end.next.callers.last() == call);
        assert(ext_equal(self.board.end.next.callers.drop_last(),a.callers));
    }
}


/// A retained range protects the table as well as all the proof
/// strings referenced by the mask. Append-only growth is allowed.
proof fn clock_board_words(a:ReplayHeap,z:ReplayHeap,t:u64,u:u64,g:u64,s:u64,sel:u64)
    requires a.valid(), 0 < g < s < t < u < a.words().len(), z.valid(),
        retains(&a,&z,t,a.words().len()), div_table(&a,u,g,s,true),
        forall |j:int| 0 <= j < a.words()[u as int]@.len() ==>
            u < (#[trigger] a.words()[u as int]@[j]) < a.words().len(),
    ensures cat_ready(&z,s,u,board_flags(sel)),
        cat_words(&a,u,board_flags(sel),21) == cat_words(&z,u,board_flags(sel),21),
{
    let f = board_flags(sel);
    clock_keys(sel);
    assert forall |i:int| 0 <= i < f.len() implies {
        let k = #[trigger] f[i];
        let src = a.words()[u as int]@[k as int];
        &&& k < a.words()[u as int]@.len() && u < src < a.words().len()
    } by { assert(div_key(f[i],true)); }
    assert(cat_ready(&a,s,u,f));
    assert(z.words()[u as int] == a.words()[u as int]);
    assert(retains(&a,&z,u,a.words().len()));
    keep_digit_input(a,z,s,u,f,21);
}


impl ColumnCall {
    /// Relate both outputs of clock_board PC 93..122 to the original
    /// tables. The caller supplies the count and pre-increment flags.
    #[verifier::spinoff_prover]
    pub proof fn clock_output(self,fs:Seq<Function>,parent:usize,id:usize,bytes:Seq<u8>,
        log:Seq<ColumnEffect>,extra:usize,tail:SumSuffix,clock:usize,reader:usize,board:usize,
        inc:usize,d:IncrementCall,w:ClockColumns)
        requires self.sum_steps(fs,parent,id,bytes,log,extra,tail),
            clock_increment_code(fs,clock,inc), w.increment_steps(fs,clock,inc,d),
            clock_sum_code(fs,clock,reader,board), w.steps(fs,clock,reader,board), ({
                let l = self.next.active.slots;
                let a = tail.exit().heaps.last();
                let p = w.before_increment();
                let r = p.active.slots;
                &&& p.heaps.len() > 0 && p.heaps.last().valid() && 1 <= r[11].value < 256
                &&& r[2].value == l[23].value && r[3].value == l[24].value
                &&& r[4].value == l[25].value && r[5].value == l[26].value
                &&& retains(&a,&p.heaps.last(),l[25].value,a.words().len())
            }),
        ensures ({
            let p = w.before_increment();
            let r = p.active.slots;
            let m = r[11].value;
            let n = (m-1) as u64;
            let a = tail.exit().heaps.last();
            let h = p.heaps.last();
            let e = w.next.heaps.last();
            let g = r[2].value as int;
            let s = r[3].value as int;
            let sel = increment_bits(r[8].value,m);
            let out = cat_words(&a,r[5].value,board_flags(sel),21);
            &&& w.start().active.slots[8].value == sel
            &&& w.board.bodies.len() == 20 && w.digits.body.visits.len() == 4
            &&& w.code.at[118].active.vm.fuel+373+increment_ticks(m) == p.active.vm.fuel
            &&& w.code.at[121].active.vm.fuel+376+increment_ticks(m) == p.active.vm.fuel
            &&& w.next.active.vm.fuel+398+increment_ticks(m)+board_ticks(sel,20) == p.active.vm.fuel
            &&& 820 <= board_ticks(sel,20) <= 1020
            &&& w.next.active.id == clock && w.next.active.kind(fs) == Kind::Finish
            &&& w.next.active.vm.frame.pc == 122 && w.next.callers == p.callers
            &&& w.next.active.vm.stack == p.active.vm.stack.push(ReplayWord { value: 0, origin: None })
            &&& e.words()[g]@ == h.words()[g]@ + sum_text(n,1,n ^ 1u64 ^ m,64)
            &&& e.words()[s]@ == h.words()[s]@ + out
            &&& h.grew(&e,1152+out.len() as int) && retains(&a,&e,r[4].value,a.words().len())
            &&& forall |j:int| 0 <= j < h.words().len() && j != g && j != s ==>
                (#[trigger] e.words()[j]) == h.words()[j]
        }),
    {
        w.save_increment(fs,clock,inc,d);
        assert(w.entry(clock));
        w.prepare(fs,clock,reader,board);
        let r = w.start().active.slots;
        let (g,s,t,u) = (r[2].value,r[3].value,r[4].value,r[5].value);
        let m = r[11].value;
        let n = (m-1) as u64;
        let c = n ^ 1u64 ^ m;
        assert(c < 256) by(bit_vector) requires n < 256, m < 256, c == n ^ 1u64 ^ m;
        self.read_sum_output(fs,parent,id,bytes,log,extra,tail,n,1,c,4,reader,w.digits);
        w.pad(fs,clock,reader,board);
        let a = tail.exit().heaps.last();
        let h = w.start().heaps.last();
        let x = w.digits.resumed.heaps.last();
        let z = w.code.at[121].heaps.last();
        let e = w.next.heaps.last();
        assert(h.words()[t as int] == a.words()[t as int]);
        let pad = a.words()[t as int]@[112] as int;
        assert(t < pad < a.words().len());
        assert(h.words()[pad] == a.words()[pad]);
        clock_append(h,x,z,g,t,n,c);
        assert forall |j:int| t <= j < a.words().len() implies
            (#[trigger] z.words()[j]) == a.words()[j] by { assert(z.words()[j] == h.words()[j]); }
        clock_board_words(a,z,t,u,g,s,r[8].value);
        w.close(fs,clock,reader,board);
        assert(z.words()[s as int] == h.words()[s as int]);
        assert(e.words()[g as int] == z.words()[g as int]);
        assert forall |j:int| 0 <= j < h.words().len() && j != g && j != s implies
            (#[trigger] e.words()[j]) == h.words()[j] by { assert(z.words()[j] == h.words()[j]); }
        assert forall |j:int| t <= j < a.words().len() implies
            (#[trigger] e.words()[j]) == a.words()[j] by { assert(e.words()[j] == z.words()[j]); }
    }
}

/// Column j reads the old digit, the digit of one, and the carry
/// into j. The low bit of the carry word is always clear.
pub open spec fn increment_column(old:u64,j:u64) -> u64 {
    sum_cell(old,1,old ^ 1u64 ^ old.wrapping_add(1),j)
}

pub open spec fn increment_seen(n:u64,k:u64) -> bool {
    exists |old:u64,j:u64| old < n && j < 64 && #[trigger] increment_column(old,j) == k
}

pub proof fn increment_digit(old:u64,j:u64)
    requires j < 64,
    ensures ({
        let k = increment_column(old,j);
        let after = old.wrapping_add(1);
        let c = old ^ 1u64 ^ after;
        &&& k < 8 && c & 1u64 == 0
        &&& column_bit(k) == (after >> j) & 1u64
        &&& j < 63 ==> column_next(k) == (c >> (j+1) as u64) & 1u64
    }),
{
    let after = old.wrapping_add(1);
    let c = old ^ 1u64 ^ after;
    let k = increment_column(old,j);
    assert(k < 8 && c & 1u64 == 0) by(bit_vector)
        requires c == old ^ 1u64 ^ old.wrapping_add(1),
            k == (((old >> j) & 1u64) << 2u64) | (((1u64 >> j) & 1u64) << 1u64) | ((c >> j) & 1u64);
    column_truth(k);
    let a = (k >> 2u64) & 1u64;
    let b = (k >> 1u64) & 1u64;
    let d = k & 1u64;
    assert(a ^ b ^ d == (after >> j) & 1u64 &&
        (j < 63 ==> ((a & b) | ((a ^ b) & d)) == (c >> j.wrapping_add(1)) & 1u64))
        by(bit_vector)
        requires j < 64, after == old.wrapping_add(1), c == old ^ 1u64 ^ after,
            k == (((old >> j) & 1u64) << 2u64) | (((1u64 >> j) & 1u64) << 1u64) | ((c >> j) & 1u64),
            a == (k >> 2u64) & 1u64, b == (k >> 1u64) & 1u64, d == k & 1u64;
    if j < 63 { assert(j.wrapping_add(1) == j+1) by(bit_vector) requires j < 63; }
}

/// The zero column is padding even for a count of zero. Every other new
/// flag has a witness among the first four additions in the low two bits.
pub proof fn increment_exact(sel:u64,n:u64,k:u64)
    requires k < 64,
    ensures ((increment_bits(sel,n) >> k) & 1u64 != 0) <==>
        ((sel >> k) & 1u64 != 0 || k == 0 || increment_seen(n,k)),
{
    let s0 = sel | 1u64;
    let s1 = if n > 0 { s0 | 4u64 } else { s0 };
    let s2 = if n > 1 { s1 | 66u64 } else { s1 };
    let s3 = if n > 2 { s2 | 16u64 } else { s2 };
    let z = increment_bits(sel,n);
    let found = (k == 2 && n > 0) || ((k == 1 || k == 6) && n > 1)
        || (k == 4 && n > 2) || (k == 5 && n > 3);
    assert(((z >> k) & 1u64 != 0) <==> ((sel >> k) & 1u64 != 0 || k == 0 || found))
        by(bit_vector)
        requires k < 64,
            s0 == sel | 1u64, s1 == (if n > 0 { s0 | 4u64 } else { s0 }),
            s2 == (if n > 1 { s1 | 66u64 } else { s1 }),
            s3 == (if n > 2 { s2 | 16u64 } else { s2 }),
            z == (if n > 3 { s3 | 32u64 } else { s3 }),
            found == ((k == 2 && n > 0) || ((k == 1 || k == 6) && n > 1)
                || (k == 4 && n > 2) || (k == 5 && n > 3));
    if found {
        let old = if k == 2 {0u64} else if k == 1 || k == 6 {1u64} else if k == 4 {2u64} else {3u64};
        let i = if k == 2 || k == 6 {0u64} else {1u64};
        let c = old ^ 1u64 ^ old.wrapping_add(1);
        assert(((((old >> i) & 1u64) << 2u64) | (((1u64 >> i) & 1u64) << 1u64)
            | ((c >> i) & 1u64)) == k) by(bit_vector)
            requires k == 1 || k == 2 || k == 4 || k == 5 || k == 6,
                old == (if k == 2 {0u64} else if k == 1 || k == 6 {1u64} else if k == 4 {2u64} else {3u64}),
                i == (if k == 2 || k == 6 {0u64} else {1u64}), c == old ^ 1u64 ^ old.wrapping_add(1);
        assert(increment_column(old,i) == k);
        assert(old < n && i < 64);
        assert(increment_seen(n,k));
    } else if increment_seen(n,k) {
        let (old,i) = choose |old:u64,i:u64| old < n && i < 64 && #[trigger] increment_column(old,i) == k;
        let c = old ^ 1u64 ^ old.wrapping_add(1);
        assert(k == 0 || k == 2 || ((k == 1 || k == 6) && old >= 1)
            || (k == 4 && old >= 2) || (k == 5 && old >= 3))
            by(bit_vector)
            requires i < 64, c == old ^ 1u64 ^ old.wrapping_add(1),
                k == (((old >> i) & 1u64) << 2u64) | (((1u64 >> i) & 1u64) << 1u64) | ((c >> i) & 1u64);
    }
}

impl ClockColumns {
    pub open spec fn before_increment(self) -> RowPoint { self.code.at[93] }

    pub open spec fn increment_steps(self,fs:Seq<Function>,id:usize,inc:usize,d:IncrementCall) -> bool {
        let x = self.code;
        let a = self.before_increment();
        &&& x.steps(fs,id,93,95) && d.caller == x.at[95] && d.steps(fs,inc)
        &&& d.next == x.at[96] && x.steps(fs,id,96,97)
        &&& a.active.id == id && a.active.vm.frame.pc == 93 && a.active.slots.len() == 15
        &&& a.active.vm.stack.len() == a.active.vm.frame.base
    }

    #[verifier::spinoff_prover]
    proof fn save_increment(self,fs:Seq<Function>,id:usize,inc:usize,d:IncrementCall)
        requires clock_increment_code(fs,id,inc), self.increment_steps(fs,id,inc,d),
        ensures ({
            let a = self.before_increment();
            let b = self.start();
            let l = a.active.slots;
            let r = b.active.slots;
            &&& sum_frame(a,b,97,3+increment_ticks(l[11].value)) && b.heaps == a.heaps
            &&& r == l.update(8,r[8]) && r[8].value == increment_bits(l[8].value,l[11].value)
        }),
    {
        let x = self.code;
        let a = self.before_increment().active;
        x.execute(fs,id,93,Kind::Local(Local::Get(8)));
        x.execute(fs,id,94,Kind::Local(Local::Get(11)));
        let s = d.caller.active.vm.stack;
        let n = a.vm.stack.len() as int;
        assert(s[n] == a.slots[8] && s[n+1] == a.slots[11]);
        assert(ext_equal(s.take(n),a.vm.stack));
        d.result(fs,inc);
        x.execute(fs,id,96,Kind::Local(Local::Set(8)));
        assert(ext_equal(self.start().active.vm.stack,a.vm.stack));
    }
}

pub struct EuclidGuard {
    pub head: RowPoint,
    pub load: RowPoint,
    pub negation: NegCall,
    pub branch: RowPoint,
}

impl EuclidGuard {
    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize,to:RowPoint,last:bool) -> bool {
        &&& string_dispatch(fs,id,self.head,self.load)
        &&& string_local(fs,id,self.load,self.negation.caller)
        &&& self.negation.steps(fs,neg)
        &&& string_dispatch(fs,id,self.negation.next,self.branch)
        &&& if last { self.branch.active.vm.frame.pc == 16 && string_dispatch(fs,id,self.branch,to) }
            else { self.branch.active.vm.frame.pc == 18 && self.branch == to }
    }

    #[verifier::spinoff_prover]
    proof fn test(self,fs:Seq<Function>,id:usize,neg:usize,word:usize,to:RowPoint,last:bool)
        requires euclid_code(fs,id,neg,word),self.steps(fs,id,neg,to,last),
            self.head.active.vm.frame.pc == 12,self.head.active.slots.len() == 15,
        ensures ({
            let a = self.head;
            &&& a.active.id == id && to.active.id == id
            &&& sum_frame(a,to,if last {39int} else {18int},10)
            &&& to.active.slots == a.active.slots && to.heaps == a.heaps
            &&& last == (a.active.slots[14].value == 0)
        }),
    {
        reveal(EuclidGuard::steps);
        let a = self.head;
        let s = a.active.vm.stack;
        let n = self.negation;
        assert(self.load.active.vm.frame.pc == 13);
        assert(n.caller.active.vm.stack == s.push(a.active.slots[14]));
        n.advance(fs,neg);
        assert(ext_equal(n.caller.active.vm.stack.take(s.len() as int),s));
        assert(n.next.active.vm.frame.pc == 15);
        assert(self.branch.active.vm.frame.pc == if a.active.slots[14].value == 0 {16int} else {18int});
        assert(ext_equal(self.branch.active.vm.stack,s));
    }
}

pub open spec fn euclid_text(a:u64,b:u64) -> Seq<u64>
    decreases b,
{
    if b == 0 { seq![] } else {
        let r = (a % b) as u64;
        remainder_text(r) + euclid_text(b,r)
    }
}

pub open spec fn divisor_mask(a:u64,b:u64,mask:u64) -> u64
    decreases b,
{
    if b == 0 { mask } else { divisor_mask(b,(a % b) as u64,mask & b) }
}

pub struct EuclidLoop {
    pub visits: Seq<EuclidGuard>,
    pub rounds: Seq<EuclidRound>,
    pub exit: RowPoint,
}

impl EuclidLoop {
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize,word:usize) -> bool {
        let n = self.rounds.len() as int;
        &&& self.visits.len() == n+1
        &&& self.visits[n].steps(fs,id,neg,self.exit,true)
        &&& forall |i:int| 0 <= i < n ==> {
            let r = #[trigger] self.rounds[i];
            &&& r.code.at.len() > 38
            &&& self.visits[i].steps(fs,id,neg,r.code.at[18],false)
            &&& r.steps(fs,id,word,self.visits[i+1].head)
        }
    }
    #[verifier::spinoff_prover]
    proof fn suffix(self,fs:Seq<Function>,id:usize,neg:usize,word:usize,i:int)
        requires euclid_code(fs,id,neg,word), self.steps(fs,id,neg,word),
            0 <= i <= self.rounds.len(), ({
            let a = self.visits[i].head;
            let l = a.active.slots;
            &&& a.active.vm.frame.pc == 12 && l.len() == 15
            &&& a.heaps.len()>0 && a.heaps.last().valid()
            &&& 0 < l[7].value < a.heaps.last().words().len()
            &&& l[11].value + crate::native_k5::divisions(l[13].value,l[14].value) <= 92
        }),
        ensures ({
            let a = self.visits[i].head;
            let l = a.active.slots;
            let b = self.exit;
            let m = b.active.slots;
            let n = self.rounds.len()-i;
            let x = l[13].value;
            let y = l[14].value;
            let d = l[7].value as int;
            let h = a.heaps.last();
            let z = b.heaps.last();
            let text = euclid_text(x,y);
            &&& sum_frame(a,b,39,10+52*n) && a.active.id == id
            &&& m.len() == 15 && m[11].value == l[11].value+n && m[14].value == 0
            &&& m[12].value == divisor_mask(x,y,l[12].value)
            &&& forall |j:int| 0 <= j < 11 && j != 9 ==> (#[trigger] m[j]) == l[j]
            &&& n == crate::native_k5::divisions(x,y)
            &&& text.len() == crate::business_bounds::clock_bytes(x,y)
            &&& b.heaps.len() == a.heaps.len()+2*n && z.valid()
            &&& h.edited(&z,d as usize,h.words()[d]@+text) && h.grew(&z,text.len() as int)
        }),
        decreases self.rounds.len()-i,
    {
        let g = self.visits[i];
        let a = g.head;
        let l = a.active.slots;
        let b = self.exit;
        let x = l[13].value;
        let y = l[14].value;
        let d = l[7].value as int;
        let h = a.heaps.last();
        let z = b.heaps.last();
        if i == self.rounds.len() {
            g.test(fs,id,neg,word,b,true);
            assert(y == 0);
            assert(ext_equal(h.words()[d]@+euclid_text(x,y),h.words()[d]@));
            assert(h.grew(&z,0));
        } else {
            let r = self.rounds[i];
            let q = self.visits[i+1].head;
            let p = r.code.at[18];
            g.test(fs,id,neg,word,p,false);
            assert(y != 0);
            let t = (x%y) as u64;
            assert(crate::native_k5::divisions(x,y) == 1+crate::native_k5::divisions(y,t));
            remainder_length(y,t);
            r.advance(fs,id,neg,word,q);
            assert(q.active.slots[7] == l[7]);
            assert(q.active.slots[13].value == y && q.active.slots[14].value == t);
            self.suffix(fs,id,neg,word,i+1);
            let k = q.heaps.last();
            assert(sum_frame(a,b,39,10+52*(self.rounds.len()-i)));
            assert(ext_equal(z.words()[d]@,h.words()[d]@+euclid_text(x,y)));
            assert forall |j:int| 0 <= j < h.words().len() && j != d implies
                #[trigger] z.words()[j] == h.words()[j] by { assert(k.words()[j] == h.words()[j]); }
            assert forall |j:int| 0 <= j < 11 && j != 9 implies
                #[trigger] b.active.slots[j] == l[j] by { assert(q.active.slots[j] == l[j]); }
        }
    }
}

proof fn remainder_length(a:u64,b:u64)
    ensures 0 <= crate::native_k5::divisions(a,b) <= crate::business_bounds::clock_bytes(a,b),
        euclid_text(a,b).len() == crate::business_bounds::clock_bytes(a,b),
    decreases b,
{
    if b != 0 { remainder_length(b,(a%b) as u64); }
}

pub struct EuclidPrefix {
    pub start: SumPart,
    pub divisor: NegCall,
    pub scan: EuclidLoop,
    pub check: SumPart,
    pub mismatch: NegCall,
    pub next: RowPoint,
}

impl EuclidPrefix {
    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize,word:usize) -> bool {
        let x = self.start;
        let y = self.check;
        &&& x.steps(fs,id,0,1) && x.at[1] == self.divisor.caller
        &&& self.divisor.steps(fs,neg) && string_dispatch(fs,id,self.divisor.next,x.at[6])
        &&& x.steps(fs,id,6,12) && x.at[12] == self.scan.visits[0].head
        &&& self.scan.steps(fs,id,neg,word)
        &&& self.scan.exit == y.at[39] && y.steps(fs,id,39,42)
        &&& self.mismatch.caller == y.at[42] && self.mismatch.steps(fs,neg)
        &&& string_dispatch(fs,id,self.mismatch.next,self.next) && self.next.active.vm.frame.pc == 47
    }

    #[verifier::spinoff_prover]
    proof fn initialize(self,fs:Seq<Function>,id:usize,neg:usize,word:usize)
        requires euclid_code(fs,id,neg,word), self.steps(fs,id,neg,word),self.start.at.len()>12, ({
            let a = self.start.at[0].active;
            &&& a.vm.frame.pc == 0 && a.slots.len() == 15 && a.slots[1].value != 0
        }),
        ensures ({
            let a = self.start.at[0];
            let b = self.scan.visits[0].head;
            let l = a.active.slots;
            &&& sum_frame(a,b,12,15) && a.active.id == id && b.heaps == a.heaps
            &&& b.active.slots == l.update(13,l[0]).update(14,l[1]).update(12,arg(1))
        }),
    {
        reveal(EuclidPrefix::steps);
        let x = self.start;
        let a = x.at[0];
        let s = a.active.vm.stack;
        let d = self.divisor;
        x.execute(fs,id,0,Kind::Local(Local::Get(1)));
        d.advance(fs,neg);
        assert(ext_equal(d.caller.active.vm.stack.take(s.len() as int),s));
        assert(d.next.active.vm.frame.pc == 2 && d.next.active.vm.stack.last().value == 0);
        assert(x.at[6].active.vm.frame.pc == 6 && x.at[6].active.vm.stack == s);
        x.execute(fs,id,6,Kind::Local(Local::Get(0)));
        x.execute(fs,id,7,Kind::Local(Local::Set(13)));
        x.execute(fs,id,8,Kind::Local(Local::Get(1)));
        x.execute(fs,id,9,Kind::Local(Local::Set(14)));
        x.execute(fs,id,10,Kind::Local(Local::Push(1)));
        x.execute(fs,id,11,Kind::Local(Local::Set(12)));
        let l = a.active.slots;
        assert(ext_equal(x.at[8].active.vm.stack,s));
        assert(ext_equal(x.at[10].active.vm.stack,s));
        assert(ext_equal(x.at[12].active.vm.stack,s));
        assert(x.at[12].active.slots == l.update(13,l[0]).update(14,l[1]).update(12,arg(1)));
        assert(sum_frame(a,x.at[12],12,15));
    }

    #[verifier::spinoff_prover]
    proof fn compare(self,fs:Seq<Function>,id:usize,neg:usize,word:usize)
        requires euclid_code(fs,id,neg,word), self.steps(fs,id,neg,word),
            self.scan.exit.active.vm.frame.pc == 39, self.scan.exit.active.slots.len() == 15,
        ensures ({
            let a = self.scan.exit;
            let b = self.next;
            &&& sum_frame(a,b,47,14) && b.heaps == a.heaps && b.active.slots == a.active.slots
            &&& a.active.slots[11].value == a.active.slots[6].value
        }),
    {
        reveal(EuclidPrefix::steps);
        let x = self.check;
        let s = self.scan.exit.active.vm.stack;
        let d = self.mismatch;
        x.execute(fs,id,39,Kind::Local(Local::Get(11)));
        x.execute(fs,id,40,Kind::Local(Local::Get(6)));
        x.execute(fs,id,41,Kind::Op(10));
        d.advance(fs,neg);
        assert(ext_equal(d.caller.active.vm.stack.take(s.len() as int),s));
        assert(d.next.active.vm.frame.pc == 43 && d.next.active.vm.stack.last().value == 0);
        assert(ext_equal(self.next.active.vm.stack,s));
    }

    /// A successful pass through the count check binds the supplied
    /// answer to the same divisions that produced the trace in nodes.
    #[verifier::spinoff_prover]
    pub proof fn counted(self,fs:Seq<Function>,id:usize,neg:usize,word:usize,caller:RowPoint)
        requires euclid_code(fs,id,neg,word),self.steps(fs,id,neg,word),
            self.start.at.len() > 12,caller.call(fs,self.start.at[0]),
            self.start.at[0].active.id == id,caller.heaps.len()>0 && caller.heaps.last().valid(),
            self.start.at[0].active.slots[1].value > 0,
            0 < self.start.at[0].active.slots[7].value < caller.heaps.last().words().len(),
        ensures ({
            let a = self.start.at[0];
            let b = self.next;
            let l = a.active.slots;
            let m = b.active.slots;
            let x = l[0].value;
            let y = l[1].value;
            let d = l[7].value as int;
            let n = self.scan.rounds.len();
            let h = caller.heaps.last();
            let z = b.heaps.last();
            let text = euclid_text(x,y);
            &&& 1 <= n <= 92 && n == crate::native_k5::divisions(x,y)
            &&& l[6].value == n && m[11].value == n && m[12].value == divisor_mask(x,y,1)
            &&& m[14].value == 0 && m.len() == 15
            &&& forall |j:int| 0 <= j < 8 ==> (#[trigger] m[j]) == l[j]
            &&& b.active.id == id && b.active.vm.frame.pc == 47 && b.callers == a.callers
            &&& b.active.vm.stack == a.active.vm.stack && b.active.vm.frame.base == a.active.vm.frame.base
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth
            &&& b.active.vm.fuel+39+52*n == a.active.vm.fuel
            &&& text.len() == crate::business_bounds::clock_bytes(x,y) <= 2048
            &&& h.edited(&z,d as usize,h.words()[d]@+text) && z.valid()
            &&& h.grew(&z,text.len() as int) && b.heaps.len() == caller.heaps.len()+2*n
        }),
    {
        reveal(EuclidPrefix::steps);
        let a = self.start.at[0];
        let l = a.active.slots;
        let x = l[0].value;
        let y = l[1].value;
        assert(l[11].value == 0);
        self.initialize(fs,id,neg,word);
        let j = self.scan.visits[0].head;
        crate::business_bounds::ordinary_clock_bound(x,y);
        self.scan.suffix(fs,id,neg,word,0);
        self.compare(fs,id,neg,word);
        assert(self.scan.exit.active.slots[6] == l[6]);
        remainder_length(y,(x%y) as u64);
        assert(crate::native_k5::divisions(x,y) > 0);
        assert forall |i:int| 0 <= i < 8 implies (#[trigger] self.next.active.slots[i]) == l[i] by {
            assert(self.scan.exit.active.slots[i] == j.active.slots[i]);
        }
    }
}

}

// clock_trials, from the last restoring trial to the test for all eight flags.
const CLOCK_FINAL: [Kind;64] = {
    use Kind::{Local as L,Op,If,Else,Call,End};
    use Local::{Get,Set,Push};
    [
        L(Get(3)),L(Push(1)),Op(6),L(Get(4)),Op(4),L(Push(1)),Op(5),
        L(Get(3)),L(Push(1)),Op(7),Op(8),L(Set(6)),
        L(Get(6)),L(Get(4)),Op(1),L(Set(7)),L(Get(10)),If(78),
        L(Get(8)),L(Get(6)),L(Get(4)),L(Get(7)),L(Push(8)),Call(0),L(Set(8)),Else(116),
        L(Get(6)),L(Get(4)),Op(7),L(Set(11)),
        L(Get(6)),L(Get(11)),Op(9),L(Set(12)),
        L(Get(12)),L(Get(7)),Op(7),L(Set(13)),
        L(Get(13)),If(97),L(Get(8)),L(Push(4096)),Op(8),L(Set(8)),End(None),
        L(Get(12)),L(Get(13)),Op(9),If(106),L(Get(8)),L(Push(8192)),Op(8),L(Set(8)),End(None),
        L(Get(11)),L(Get(7)),Op(7),If(115),L(Get(8)),L(Push(32768)),Op(8),L(Set(8)),End(None),
        End(None),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn clock_final_code(fs:Seq<Function>,id:usize,used:usize) -> bool {
    let c = fs[id as int].code@;
    &&& used < id < fs.len() && used_code(fs,used)
    &&& fs[id as int].args == 3 && fs[id as int].slots == 14 && c.len() > 116
    &&& forall |p:int| 52 <= p < 116 ==> (#[trigger] c[p]).kind ==
        (if p == 75 { Kind::Call(used) } else { CLOCK_FINAL@[p-52] })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> clock_final_code(fs@,id,used),
))]
pub fn check_clock_final(fs:&[Function],id:usize,used:usize) -> bool {
    if used >= id || id >= fs.len() || !check_div_used(fs,used)
        || fs[id].args != 3 || fs[id].slots != 14
    { return false; }
    let c = &fs[id].code;
    if c.len() <= 116 { return false; }
    let mut p = 52usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 52 <= p <= 116, c.len() > 116, c@ == fs@[id as int].code@,
            forall |i:int| 52 <= i < p ==> (#[trigger] c@[i]).kind ==
                (if i == 75 { Kind::Call(used) } else { CLOCK_FINAL@[i-52] }),
        decreases 116-p,
    ))]
    while p < 116 {
        let op = if p == 75 {Kind::Call(used)} else {CLOCK_FINAL[p-52]};
        if !same_div_op(c[p].kind,op) { return false; }
        p += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn final_scan_code(fs:Seq<Function>,id:usize,neg:usize,used:usize) -> bool {
    let c = fs[id as int].code@;
    &&& clock_final_code(fs,id,used) && neg_code(fs,neg) && neg < id && c.len() > 132
    &&& c[46].kind == Kind::Loop && c[47].kind == Kind::Local(Local::Get(4))
    &&& c[48].kind == Kind::Call(neg) && c[49].kind == Kind::If(52)
    &&& c[50].kind == Kind::Break(132) && c[51].kind == Kind::End(None)
    &&& c[116].kind == Kind::Local(Local::Get(8)) && c[117].kind == Kind::Local(Local::Push(65280))
    &&& c[118].kind == Kind::Op(10) && c[119].kind == Kind::If(123)
    &&& c[120].kind == Kind::Local(Local::Get(8)) && c[121].kind == Kind::Return
    &&& c[122].kind == Kind::End(None)
    &&& c[123].kind == Kind::Local(Local::Get(3)) && c[124].kind == Kind::Local(Local::Get(4))
    &&& c[125].kind == Kind::Op(4) && c[126].kind == Kind::Local(Local::Set(5))
    &&& c[127].kind == Kind::Local(Local::Get(4)) && c[128].kind == Kind::Local(Local::Set(3))
    &&& c[129].kind == Kind::Local(Local::Get(5)) && c[130].kind == Kind::Local(Local::Set(4))
    &&& c[131].kind == Kind::End(Some(46)) && c[132].kind == Kind::Loop
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> final_scan_code(fs@,id,neg,used),
))]
pub fn check_final_scan(fs:&[Function],id:usize,neg:usize,used:usize) -> bool {
    use Kind::{Local as L,Op,Loop,If,End,Break,Call,Return};
    use Local::{Get,Set,Push};
    if !check_clock_final(fs,id,used) || neg >= id || !check_neg_call(fs,neg) || id >= fs.len() {
        return false;
    }
    let c = &fs[id].code;
    c.len() > 132
        && matches!(c[46].kind,Loop) && matches!(c[47].kind,L(Get(4)))
        && matches!(c[48].kind,Call(j) if j == neg) && matches!(c[49].kind,If(52))
        && matches!(c[50].kind,Break(132)) && matches!(c[51].kind,End(None))
        && matches!(c[116].kind,L(Get(8))) && matches!(c[117].kind,L(Push(65280)))
        && matches!(c[118].kind,Op(10)) && matches!(c[119].kind,If(123))
        && matches!(c[120].kind,L(Get(8))) && matches!(c[121].kind,Return)
        && matches!(c[122].kind,End(None))
        && matches!(c[123].kind,L(Get(3))) && matches!(c[124].kind,L(Get(4)))
        && matches!(c[125].kind,Op(4)) && matches!(c[126].kind,L(Set(5)))
        && matches!(c[127].kind,L(Get(4))) && matches!(c[128].kind,L(Set(3)))
        && matches!(c[129].kind,L(Get(5))) && matches!(c[130].kind,L(Set(4)))
        && matches!(c[131].kind,End(Some(46))) && matches!(c[132].kind,Loop)
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn proper_scan_code(fs:Seq<Function>,id:usize,neg:usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& neg < id < fs.len() && neg_code(fs,neg)
    &&& f.args == 3 && f.slots == 14 && c.len() == 176
    &&& c[132].kind == Kind::Loop && c[133].kind == Kind::Local(Local::Get(1))
    &&& c[134].kind == Kind::Call(neg) && c[135].kind == Kind::If(138)
    &&& c[136].kind == Kind::Break(174) && c[137].kind == Kind::End(None)
    &&& c[159].kind == Kind::Local(Local::Get(8)) && c[160].kind == Kind::Local(Local::Push(65280))
    &&& c[161].kind == Kind::Op(10) && c[162].kind == Kind::If(165)
    &&& c[163].kind == Kind::Break(174) && c[164].kind == Kind::End(None)
    &&& c[165].kind == Kind::Local(Local::Get(0)) && c[166].kind == Kind::Local(Local::Get(1))
    &&& c[167].kind == Kind::Op(4) && c[168].kind == Kind::Local(Local::Set(5))
    &&& c[169].kind == Kind::Local(Local::Get(1)) && c[170].kind == Kind::Local(Local::Set(0))
    &&& c[171].kind == Kind::Local(Local::Get(5)) && c[172].kind == Kind::Local(Local::Set(1))
    &&& c[173].kind == Kind::End(Some(132)) && c[174].kind == Kind::Local(Local::Get(8))
    &&& c[175].kind == Kind::Finish
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> proper_scan_code(fs@,id,neg),
))]
pub fn check_proper_scan(fs:&[Function],id:usize,neg:usize) -> bool {
    use Kind::{Local as L,Op,Loop,If,End,Break,Call,Finish};
    use Local::{Get,Set,Push};
    if neg >= id || id >= fs.len() || !check_neg_call(fs,neg) { return false; }
    let f = &fs[id];
    let c = &f.code;
    f.args == 3 && f.slots == 14 && c.len() == 176
        && matches!(c[132].kind,Loop) && matches!(c[133].kind,L(Get(1)))
        && matches!(c[134].kind,Call(j) if j == neg) && matches!(c[135].kind,If(138))
        && matches!(c[136].kind,Break(174)) && matches!(c[137].kind,End(None))
        && matches!(c[159].kind,L(Get(8))) && matches!(c[160].kind,L(Push(65280)))
        && matches!(c[161].kind,Op(10)) && matches!(c[162].kind,If(165))
        && matches!(c[163].kind,Break(174)) && matches!(c[164].kind,End(None))
        && matches!(c[165].kind,L(Get(0))) && matches!(c[166].kind,L(Get(1)))
        && matches!(c[167].kind,Op(4)) && matches!(c[168].kind,L(Set(5)))
        && matches!(c[169].kind,L(Get(1))) && matches!(c[170].kind,L(Set(0)))
        && matches!(c[171].kind,L(Get(5))) && matches!(c[172].kind,L(Set(1)))
        && matches!(c[173].kind,End(Some(132))) && matches!(c[174].kind,L(Get(8)))
        && matches!(c[175].kind,Finish)
}

const TRIAL_DISPATCH: [Kind;21] = {
    use Kind::{Local as L,Op,Call,If,Else,End};
    use Local::{Get,Set,Push};
    [
        L(Get(2)),L(Push(4)),Op(11),If(153),
        L(Get(8)),L(Get(0)),L(Get(1)),L(Get(9)),Call(0),L(Set(8)),
        L(Get(9)),L(Push(1)),Op(0),L(Set(9)),Else(159),
        L(Get(8)),L(Get(0)),L(Get(1)),Call(0),L(Set(8)),End(None),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn trial_dispatch_code(fs:Seq<Function>,id:usize,slots:usize,hard:usize) -> bool {
    let f = fs[id as int];
    &&& slots < id < fs.len() && hard < id
    &&& fs[slots as int].args == 4 && fs[slots as int].slots >= 4
    &&& fs[hard as int].args == 3 && fs[hard as int].slots >= 3
    &&& f.args == 3 && f.slots == 14 && f.code@.len() > 159
    &&& forall |p:int| 138 <= p < 159 ==> (#[trigger] f.code@[p]).kind ==
        (if p == 146 { Kind::Call(slots) } else if p == 156 { Kind::Call(hard) }
         else { TRIAL_DISPATCH@[p-138] })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> trial_dispatch_code(fs@,id,slots,hard),
))]
pub fn check_trial_dispatch(fs:&[Function],id:usize,slots:usize,hard:usize) -> bool {
    if slots >= id || hard >= id || id >= fs.len()
        || fs[slots].args != 4 || fs[slots].slots < 4
        || fs[hard].args != 3 || fs[hard].slots < 3
        || fs[id].args != 3 || fs[id].slots != 14 { return false; }
    let c = &fs[id].code;
    if c.len() <= 159 { return false; }
    let mut p = 138usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 138 <= p <= 159, c.len() > 159, c@ == fs@[id as int].code@,
            forall |i:int| 138 <= i < p ==> (#[trigger] c@[i]).kind ==
                (if i == 146 { Kind::Call(slots) } else if i == 156 { Kind::Call(hard) }
                 else { TRIAL_DISPATCH@[i-138] }),
        decreases 159-p,
    ))]
    while p < 159 {
        let op = match p {
            146 => Kind::Call(slots),
            156 => Kind::Call(hard),
            _ => TRIAL_DISPATCH[p-138],
        };
        if !same_div_op(c[p].kind,op) { return false; }
        p += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub struct TrialDispatch {
    pub code: SumPart,
    pub entered: RowPoint,
    pub exit: RowPoint,
}

impl TrialDispatch {
    pub open spec fn start(self) -> RowPoint { self.code.at[138] }
    pub open spec fn end(self) -> RowPoint { self.code.at[159] }

    pub open spec fn cost(self) -> int {
        (if self.start().active.slots[2].value < 4 {23int} else {14int})
            + self.entered.active.vm.fuel - self.exit.active.vm.fuel
    }

    /// The selected child preserves the caller's stack prefix and returns one word.
    /// Its value and the number of ticks in the body are left to the child proof.
    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,slots:usize,hard:usize) -> bool {
        let c = self.code;
        let t = c.at;
        let short = t[141].active.vm.stack.last().value != 0;
        let a = self.entered;
        let b = self.exit;
        let v = a.active.vm;
        let w = b.active.vm;
        &&& t.len() > 159 && c.steps(fs,id,138,141)
        &&& string_dispatch(fs,id,t[141],t[if short {142int} else {153int}])
        &&& a.active.id == b.active.id && (b.active.id == slots || b.active.id == hard)
        &&& a.heaps == b.heaps && a.callers == b.callers
        &&& w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
        &&& w.stack == v.stack.push(w.stack.last()) && w.fuel <= v.fuel
        &&& if short {
            &&& c.steps(fs,id,142,146) && t[146].call(fs,a) && b.resume(fs,t[147])
            &&& c.steps(fs,id,147,152) && string_dispatch(fs,id,t[152],t[159])
        } else {
            &&& c.steps(fs,id,153,156) && t[156].call(fs,a) && b.resume(fs,t[157])
            &&& c.steps(fs,id,157,158) && string_dispatch(fs,id,t[158],t[159])
        }
    }

    proof fn op(self,fs:Seq<Function>,id:usize,slots:usize,hard:usize,p:int)
        requires trial_dispatch_code(fs,id,slots,hard),138 <= p < 159,p != 146,p != 156,
            self.code.edge(fs,id,p),self.code.at[p].active.vm.frame.pc == p,
        ensures self.code.executed(fs,id,p,TRIAL_DISPATCH@[p-138]),
    {
        assert(fs[id as int].code@[p].kind == TRIAL_DISPATCH@[p-138]);
        self.code.execute(fs,id,p,TRIAL_DISPATCH@[p-138]);
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,slots:usize,hard:usize)
        requires trial_dispatch_code(fs,id,slots,hard),self.steps(fs,id,slots,hard),
            self.start().active.vm.frame.pc == 138,self.start().active.slots.len() == 14,
        ensures ({
            let a = self.start();
            let b = self.end();
            let l = a.active.slots;
            let r = b.active.slots;
            let short = l[2].value < 4;
            let e = self.entered.active;
            let z = self.exit.active;
            &&& a.active.id == id && sum_frame(a,b,159,self.cost()) && a.heaps == b.heaps
            &&& e.id == (if short {slots} else {hard}) && z.id == e.id
            &&& e.vm.stack == a.active.vm.stack && self.entered.heaps == a.heaps
            &&& z.vm.fuel <= e.vm.fuel && z.vm.stack == e.vm.stack.push(r[8])
            &&& e.slots[0] == l[8] && e.slots[1] == l[0] && e.slots[2] == l[1]
            &&& r[8] == z.vm.stack.last()
            &&& if short {
                &&& self.code.at[146].call(fs,self.entered) && self.exit.resume(fs,self.code.at[147])
                &&& e.slots[3] == l[9]
                &&& r == l.update(8,r[8]).update(9,r[9])
                &&& r[9].value == l[9].value.wrapping_add(1)
            } else {
                &&& self.code.at[156].call(fs,self.entered) && self.exit.resume(fs,self.code.at[157])
                &&& r == l.update(8,r[8])
            }
        }),
    {
        reveal(TrialDispatch::steps);
        let t = self.code.at;
        let s = t[138].active.vm.stack;
        let l = t[138].active.slots;
        let e = self.entered.active;
        let z = self.exit;
        let n = s.len() as int;
        self.op(fs,id,slots,hard,138);
        self.op(fs,id,slots,hard,139);
        self.op(fs,id,slots,hard,140);
        assert(fs[id as int].code@[141].kind == Kind::If(153));
        assert(ext_equal(t[141].active.vm.stack.drop_last(),s));
        assert((t[141].active.vm.stack.last().value != 0) == (l[2].value < 4));
        if l[2].value < 4 {
            self.op(fs,id,slots,hard,142);
            self.op(fs,id,slots,hard,143);
            self.op(fs,id,slots,hard,144);
            self.op(fs,id,slots,hard,145);
            let q = t[146].active;
            assert(q.vm.frame.pc == 146 && fs[id as int].code@[146].kind == Kind::Call(slots));
            assert(e.id == slots && e.vm.frame.base == n);
            assert(e.slots[0] == q.vm.stack[n] && e.slots[1] == q.vm.stack[n+1]);
            assert(e.slots[2] == q.vm.stack[n+2] && e.slots[3] == q.vm.stack[n+3]);
            assert(ext_equal(e.vm.stack,s));
            assert(z.callers.last() == q && ext_equal(z.callers.drop_last(),t[146].callers));
            assert(t[147].active.vm.frame.pc == 147);
            self.op(fs,id,slots,hard,147);
            assert(ext_equal(t[148].active.vm.stack,s));
            self.op(fs,id,slots,hard,148);
            self.op(fs,id,slots,hard,149);
            self.op(fs,id,slots,hard,150);
            assert(t[151].active.vm.stack.last().value == l[9].value.wrapping_add(1));
            self.op(fs,id,slots,hard,151);
            assert(fs[id as int].code@[152].kind == Kind::Else(159));
            assert(ext_equal(t[152].active.vm.stack,s));
        } else {
            self.op(fs,id,slots,hard,153);
            self.op(fs,id,slots,hard,154);
            self.op(fs,id,slots,hard,155);
            let q = t[156].active;
            assert(q.vm.frame.pc == 156 && fs[id as int].code@[156].kind == Kind::Call(hard));
            assert(e.id == hard && e.vm.frame.base == n);
            assert(e.slots[0] == q.vm.stack[n] && e.slots[1] == q.vm.stack[n+1]);
            assert(e.slots[2] == q.vm.stack[n+2]);
            assert(ext_equal(e.vm.stack,s));
            assert(z.callers.last() == q && ext_equal(z.callers.drop_last(),t[156].callers));
            assert(t[157].active.vm.frame.pc == 157);
            self.op(fs,id,slots,hard,157);
            assert(fs[id as int].code@[158].kind == Kind::End(None));
            assert(ext_equal(t[158].active.vm.stack,s));
        }
    }
}
}

const SLOTS_THREE_IN: [Kind;20] = {
    use Kind::{Local as L,Op,If};
    use Local::{Get,Push,Set};
    [
        L(Get(1)),L(Push(1)),Op(6),L(Set(13)),
        L(Get(2)),L(Push(3)),Op(10),If(103),
        L(Get(13)),L(Push(0)),L(Get(13)),Op(1),Op(7),L(Set(7)),
        L(Get(13)),L(Get(13)),L(Get(7)),Op(0),Op(7),If(44),
    ]
};

const SLOTS_THREE_BODY: [Kind;16] = {
    use Kind::{Local as L,Op};
    use Local::{Get,Push,Set};
    [
        L(Get(0)),L(Push(28478732096638464)),L(Get(13)),L(Push(6)),Op(4),L(Push(3)),
        Op(5),Op(6),L(Push(65280)),Op(7),Op(8),L(Set(0)),
        L(Get(13)),L(Push(1)),Op(6),L(Set(13)),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn slots_three_code(fs:Seq<Function>,id:usize,neg:usize) -> bool {
    let f = fs[id as int];
    let c = f.code@;
    &&& neg < id < fs.len() && neg_code(fs,neg)
    &&& f.args == 4 && f.slots == 19 && c.len() > 103
    &&& forall |p:int| 0 <= p < 20 ==> (#[trigger] c[p]).kind == SLOTS_THREE_IN@[p]
    &&& c[20].kind == Kind::Loop && c[21].kind == Kind::Local(Local::Get(13))
    &&& c[22].kind == Kind::Call(neg) && c[23].kind == Kind::If(26)
    &&& c[24].kind == Kind::Break(43) && c[25].kind == Kind::End(None)
    &&& forall |p:int| 26 <= p < 42 ==> (#[trigger] c[p]).kind == SLOTS_THREE_BODY@[p-26]
    &&& c[42].kind == Kind::End(Some(20)) && c[43].kind == Kind::Else(90)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> slots_three_code(fs@,id,neg),
))]
pub fn check_slots_three(fs:&[Function],id:usize,neg:usize) -> bool {
    use Kind::{Local as L,Call,Loop,If,Break,End,Else};
    if neg >= id || id >= fs.len() || !check_neg_call(fs,neg) { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 4 || f.slots != 19 || c.len() <= 103 { return false; }
    let mut p = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= 20, c.len() > 103, c@ == fs@[id as int].code@,
            forall |i:int| 0 <= i < p ==> (#[trigger] c@[i]).kind == SLOTS_THREE_IN@[i],
        decreases 20-p,
    ))]
    while p < 20 {
        if !same_div_op(c[p].kind,SLOTS_THREE_IN[p]) { return false; }
        p += 1;
    }
    p = 26;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 26 <= p <= 42, c.len() > 103, c@ == fs@[id as int].code@,
            forall |i:int| 26 <= i < p ==> (#[trigger] c@[i]).kind == SLOTS_THREE_BODY@[i-26],
        decreases 42-p,
    ))]
    while p < 42 {
        if !same_div_op(c[p].kind,SLOTS_THREE_BODY[p-26]) { return false; }
        p += 1;
    }
    matches!(c[20].kind,Loop) && matches!(c[21].kind,L(Local::Get(13)))
        && matches!(c[22].kind,Call(n) if n == neg) && matches!(c[23].kind,If(26))
        && matches!(c[24].kind,Break(43)) && matches!(c[25].kind,End(None))
        && matches!(c[42].kind,End(Some(20))) && matches!(c[43].kind,Else(90))
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn slots_three_sparse(p:u64) -> bool {
    p & p.wrapping_add(p & 0u64.wrapping_sub(p)) != 0
}

pub open spec fn slots_three_mask(p:u64) -> u64 {
    (28478732096638464u64 >> (((p%6) as u64) << 3)) & 65280u64
}

pub proof fn slots_three_lookup(p:u64)
    ensures slots_three_mask(p) == used_bits(0,(p%6) as u64,3,((p%6) as u64).wrapping_sub(3),8),
{
    let n = (p%6) as u64;
    assert(n < 6);
    assert((28478732096638464u64 >> (n << 3)) & 65280u64
        == used_bits(0,n,3,n.wrapping_sub(3),8)) by (bit_vector)
        requires n < 6;
}

pub open spec fn slots_three_scan(sel:u64,p:u64) -> (u64,int)
    decreases p,
{
    if p == 0 { (sel,10int) } else {
        let r = slots_three_scan(sel | slots_three_mask(p),(p/2) as u64);
        (r.0,44+r.1)
    }
}

pub proof fn slots_three_step(sel:u64,p:u64)
    ensures slots_three_scan(sel,p) == if p == 0 { (sel,10int) } else {
        let r = slots_three_scan(sel | slots_three_mask(p),p >> 1);
        (r.0,44+r.1)
    },
{
    assert((p/2) as u64 == p >> 1) by (bit_vector);
}

pub struct SlotsThreeStart {
    pub code: SumPart,
    pub end: RowPoint,
}

impl SlotsThreeStart {
    pub open spec fn start(self) -> RowPoint { self.code.at[0] }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize) -> bool {
        let c = self.code;
        let t = c.at;
        let take = t[7].active.vm.stack.last().value != 0;
        &&& c.steps(fs,id,0,7)
        &&& string_dispatch(fs,id,t[7],if take { t[8] } else { self.end })
        &&& take ==> c.steps(fs,id,8,19) && string_dispatch(fs,id,t[19],self.end)
    }

    proof fn op(self,fs:Seq<Function>,id:usize,neg:usize,p:int)
        requires slots_three_code(fs,id,neg),0 <= p < 20,self.code.edge(fs,id,p),
            self.code.at[p].active.vm.frame.pc == p,
        ensures self.code.executed(fs,id,p,SLOTS_THREE_IN@[p]),
    {
        assert(fs[id as int].code@[p].kind == SLOTS_THREE_IN@[p]);
        self.code.execute(fs,id,p,SLOTS_THREE_IN@[p]);
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize,caller:RowPoint)
        requires slots_three_code(fs,id,neg),self.steps(fs,id),caller.call(fs,self.start()),
        ensures ({
            let a = self.start();
            let l = a.active.slots;
            let z = self.end;
            let m = z.active.slots;
            let p = l[1].value >> 1;
            &&& a.active.id == id && l.len() == 19 && a.active.vm.frame.pc == 0
            &&& a.active.vm.fuel+4 == caller.active.vm.fuel
            &&& forall |i:int| 4 <= i < 19 ==> (#[trigger] l[i]) == arg(0)
            &&& z.heaps == a.heaps && m[13].value == p
            &&& if l[2].value == 3 {
                &&& sum_frame(a,z,if slots_three_sparse(p) {20} else {44},38)
                &&& m == l.update(13,m[13]).update(7,m[7])
                &&& m[7].value == p & 0u64.wrapping_sub(p)
            } else {
                &&& sum_frame(a,z,103,14) && m == l.update(13,m[13])
            }
        }),
    {
        reveal(SlotsThreeStart::steps);
        let t = self.code.at;
        let s = t[0].active.vm.stack;
        let l = t[0].active.slots;
        self.op(fs,id,neg,0);
        self.op(fs,id,neg,1);
        self.op(fs,id,neg,2);
        self.op(fs,id,neg,3);
        assert(ext_equal(t[4].active.vm.stack,s));
        self.op(fs,id,neg,4);
        self.op(fs,id,neg,5);
        self.op(fs,id,neg,6);
        assert(ext_equal(t[7].active.vm.stack.drop_last(),s));
        assert(fs[id as int].code@[7].kind == Kind::If(103));
        if l[2].value == 3 {
            let p = l[1].value >> 1;
            self.op(fs,id,neg,8);
            self.op(fs,id,neg,9);
            self.op(fs,id,neg,10);
            self.op(fs,id,neg,11);
            assert(t[12].active.vm.stack.last().value == 0u64.wrapping_sub(p));
            self.op(fs,id,neg,12);
            self.op(fs,id,neg,13);
            assert(ext_equal(t[14].active.vm.stack,s));
            let c = p & 0u64.wrapping_sub(p);
            assert(t[14].active.slots[7].value == c);
            self.op(fs,id,neg,14);
            self.op(fs,id,neg,15);
            self.op(fs,id,neg,16);
            self.op(fs,id,neg,17);
            assert(t[18].active.vm.stack.last().value == p.wrapping_add(c));
            self.op(fs,id,neg,18);
            assert(ext_equal(t[19].active.vm.stack.drop_last(),s));
            assert(fs[id as int].code@[19].kind == Kind::If(44));
            assert((t[19].active.vm.stack.last().value != 0) == slots_three_sparse(p));
        }
    }
}

pub struct SlotsThreeRound {
    pub code: SumPart,
}

impl SlotsThreeRound {
    pub open spec fn start(self) -> RowPoint { self.code.at[26] }

    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,to:RowPoint) -> bool {
        &&& self.code.steps(fs,id,26,42)
        &&& string_dispatch(fs,id,self.code.at[42],to)
    }

    proof fn op(self,fs:Seq<Function>,id:usize,neg:usize,p:int)
        requires slots_three_code(fs,id,neg),26 <= p < 42,self.code.edge(fs,id,p),
            self.code.at[p].active.vm.frame.pc == p,
        ensures self.code.executed(fs,id,p,SLOTS_THREE_BODY@[p-26]),
    {
        assert(fs[id as int].code@[p].kind == SLOTS_THREE_BODY@[p-26]);
        self.code.execute(fs,id,p,SLOTS_THREE_BODY@[p-26]);
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize,to:RowPoint)
        requires slots_three_code(fs,id,neg),self.steps(fs,id,to),
            self.start().active.vm.frame.pc == 26,self.start().active.slots.len() == 19,
        ensures ({
            let a = self.start();
            let l = a.active.slots;
            let m = to.active.slots;
            &&& a.active.id == id && sum_frame(a,to,20,34) && a.heaps == to.heaps
            &&& m == l.update(0,m[0]).update(13,m[13])
            &&& m[0].value == l[0].value | slots_three_mask(l[13].value)
            &&& m[13].value == l[13].value >> 1
        }),
    {
        let t = self.code.at;
        let s = t[26].active.vm.stack;
        let p = t[26].active.slots[13].value;
        self.op(fs,id,neg,26);
        self.op(fs,id,neg,27);
        self.op(fs,id,neg,28);
        self.op(fs,id,neg,29);
        self.op(fs,id,neg,30);
        self.op(fs,id,neg,31);
        self.op(fs,id,neg,32);
        let n = (p%6) as u64;
        assert(n < 6);
        assert(n << 3 < 64) by (bit_vector) requires n < 6;
        assert(t[33].active.vm.stack.last().value == n << 3);
        self.op(fs,id,neg,33);
        self.op(fs,id,neg,34);
        self.op(fs,id,neg,35);
        assert(t[36].active.vm.stack.last().value == slots_three_mask(p));
        self.op(fs,id,neg,36);
        self.op(fs,id,neg,37);
        assert(ext_equal(t[38].active.vm.stack,s));
        self.op(fs,id,neg,38);
        self.op(fs,id,neg,39);
        self.op(fs,id,neg,40);
        self.op(fs,id,neg,41);
        assert(fs[id as int].code@[42].kind == Kind::End(Some(20)));
        assert(ext_equal(t[42].active.vm.stack,s));
    }
}

pub struct SlotsThreeLoop {
    pub visits: Seq<EuclidGuard>,
    pub rounds: Seq<SlotsThreeRound>,
    pub leave: RowPoint,
    pub end: RowPoint,
}

impl SlotsThreeLoop {
    pub open spec fn start(self) -> RowPoint { self.visits[0].head }

    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let n = self.rounds.len() as int;
        &&& self.visits.len() == n+1
        &&& self.visits[n].scan_steps(fs,id,neg,self.leave,true,20)
        &&& string_dispatch(fs,id,self.leave,self.end)
        &&& forall |i:int| 0 <= i < n ==> {
            let r = #[trigger] self.rounds[i];
            &&& self.visits[i].scan_steps(fs,id,neg,r.start(),false,20)
            &&& r.steps(fs,id,self.visits[i+1].head)
        }
    }

    #[verifier::spinoff_prover]
    proof fn suffix(self,fs:Seq<Function>,id:usize,neg:usize,i:int)
        requires slots_three_code(fs,id,neg),self.steps(fs,id,neg),0 <= i < self.visits.len(),
            self.visits[i].head.active.vm.frame.pc == 20,self.visits[i].head.active.slots.len() == 19,
        ensures ({
            let a = self.visits[i].head;
            let l = a.active.slots;
            let m = self.end.active.slots;
            let out = slots_three_scan(l[0].value,l[13].value);
            &&& a.active.id == id && sum_frame(a,self.end,90,out.1) && a.heaps == self.end.heaps
            &&& m == l.update(0,m[0]).update(13,m[13])
            &&& m[0].value == out.0 && m[13].value == 0
            &&& out.1 == 44 * (self.rounds.len()-i) + 10
        }),
        decreases self.visits.len()-i,
    {
        let g = self.visits[i];
        let l = g.head.active.slots;
        let m = self.end.active.slots;
        let sel = l[0].value;
        let p = l[13].value;
        slots_three_step(sel,p);
        if i == self.rounds.len() {
            g.scan_test(fs,id,neg,self.leave,true,20,13,43);
            assert(p == 0);
        } else {
            let r = self.rounds[i];
            let to = self.visits[i+1].head;
            g.scan_test(fs,id,neg,r.start(),false,20,13,43);
            assert(p != 0);
            r.advance(fs,id,neg,to);
            self.suffix(fs,id,neg,i+1);
        }
        assert(ext_equal(m,l.update(0,m[0]).update(13,m[13])));
    }

    #[verifier::spinoff_prover]
    proof fn from_entry(self,fs:Seq<Function>,id:usize,neg:usize,caller:RowPoint,entry:SlotsThreeStart)
        requires slots_three_code(fs,id,neg),entry.steps(fs,id),caller.call(fs,entry.start()),
            self.steps(fs,id,neg),entry.end == self.start(),entry.start().active.slots[2].value == 3,
            slots_three_sparse(entry.start().active.slots[1].value >> 1),
        ensures ({
            let a = entry.start();
            let l = a.active.slots;
            let m = self.end.active.slots;
            let p = l[1].value >> 1;
            let out = slots_three_scan(l[0].value,p);
            &&& a.active.id == id && a.active.vm.frame.pc == 0 && l.len() == 19
            &&& sum_frame(a,self.end,90,38+out.1) && self.end.heaps == a.heaps
            &&& m == l.update(0,m[0]).update(7,m[7]).update(13,m[13])
            &&& m[0].value == out.0 && m[13].value == 0 && m[7].value == p & 0u64.wrapping_sub(p)
            &&& out.1 == 44*self.rounds.len()+10
        }),
    {
        entry.advance(fs,id,neg,caller);
        let l = entry.start().active.slots;
        let m = self.end.active.slots;
        self.suffix(fs,id,neg,0);
        assert(ext_equal(m,l.update(0,m[0]).update(7,m[7]).update(13,m[13])));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> slots_three_return_code(fs@,id,neg),
))]
pub fn check_slots_three_return(fs:&[Function],id:usize,neg:usize) -> bool {
    use Kind::{Local as L,Call,If,End,Op,Return};
    use Local::{Get,Push,Set};
    if !check_slots_three(fs,id,neg) { return false; }
    let c = &fs[id].code;
    matches!(c[90].kind,L(Get(1))) && matches!(c[91].kind,L(Push(63)))
        && matches!(c[92].kind,Op(6)) && matches!(c[93].kind,Call(n) if n==neg)
        && matches!(c[94].kind,If(100)) && matches!(c[95].kind,L(Get(0)))
        && matches!(c[96].kind,L(Push(3584))) && matches!(c[97].kind,Op(8))
        && matches!(c[98].kind,L(Set(0))) && matches!(c[99].kind,End(None))
        && matches!(c[100].kind,L(Get(0))) && matches!(c[101].kind,Return)
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn slots_three_return_code(fs:Seq<Function>,id:usize,neg:usize) -> bool {
    let c = fs[id as int].code@;
    &&& slots_three_code(fs,id,neg)
    &&& c[90].kind == Kind::Local(Local::Get(1)) && c[91].kind == Kind::Local(Local::Push(63))
    &&& c[92].kind == Kind::Op(6) && c[93].kind == Kind::Call(neg)
    &&& c[94].kind == Kind::If(100) && c[95].kind == Kind::Local(Local::Get(0))
    &&& c[96].kind == Kind::Local(Local::Push(3584)) && c[97].kind == Kind::Op(8)
    &&& c[98].kind == Kind::Local(Local::Set(0)) && c[99].kind == Kind::End(None)
    &&& c[100].kind == Kind::Local(Local::Get(0)) && c[101].kind == Kind::Return
}
}

const SLOTS_RUN: [Kind;46] = {
    use Kind::{Local as L,Call,Op,If,End,Else};
    use Local::{Get,Push,Set};
    [
        L(Get(13)),If(51),L(Get(0)),L(Push(17920)),Op(8),L(Set(0)),End(None),
        L(Get(13)),L(Get(7)),Op(10),Call(0),If(61),
        L(Get(0)),L(Push(16640)),Op(8),L(Set(0)),End(None),
        L(Push(1)),L(Get(7)),Op(11),If(89),
        L(Get(13)),L(Push(6)),Op(4),If(83),
        L(Get(0)),L(Push(34304)),Op(8),L(Set(0)),
        L(Push(2)),L(Get(7)),Op(11),If(82),
        L(Get(0)),L(Push(11520)),Op(8),L(Set(0)),End(None),Else(88),
        L(Get(0)),L(Push(3584)),Op(8),L(Set(0)),End(None),End(None),End(None),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn slots_run_code(fs:Seq<Function>,id:usize,neg:usize) -> bool {
    let c = fs[id as int].code@;
    &&& slots_three_return_code(fs,id,neg)
    &&& forall |p:int| 44 <= p < 90 ==> (#[trigger] c[p]).kind ==
        (if p == 54 { Kind::Call(neg) } else { SLOTS_RUN@[p-44] })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> slots_run_code(fs@,id,neg),
))]
pub fn check_slots_run(fs:&[Function],id:usize,neg:usize) -> bool {
    if !check_slots_three_return(fs,id,neg) { return false; }
    let c = &fs[id].code;
    let mut p = 44usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 44 <= p <= 90, c.len() > 103, c@ == fs@[id as int].code@,
            forall |i:int| 44 <= i < p ==> (#[trigger] c@[i]).kind ==
                (if i == 54 { Kind::Call(neg) } else { SLOTS_RUN@[i-44] }),
        decreases 90-p,
    ))]
    while p < 90 {
        let op = if p == 54 { Kind::Call(neg) } else { SLOTS_RUN[p-44] };
        if !same_div_op(c[p].kind,op) { return false; }
        p += 1;
    }
    true
}

const SLOTS_POWER: [Kind;81] = {
    use Kind::{Local as L,Call,Op,If,End,Else,Return};
    use Local::{Get,Push,Set};
    [
        L(Get(2)),L(Push(0)),L(Get(2)),Op(1),Op(7),L(Set(4)),
        L(Get(2)),L(Get(4)),Op(10),If(185),
        L(Get(4)),L(Push(1)),Op(10),If(135),
        L(Get(13)),If(124),L(Get(0)),L(Push(16640)),Op(8),L(Set(0)),End(None),
        L(Get(1)),L(Push(u64::MAX)),Op(10),Call(0),If(134),
        L(Get(0)),L(Push(1536)),Op(8),L(Set(0)),End(None),Else(182),
        L(Get(0)),L(Push(1024)),Op(8),L(Set(0)),
        L(Get(13)),If(146),L(Get(0)),L(Push(4096)),Op(8),L(Set(0)),End(None),
        L(Get(4)),L(Push(2)),Op(10),Call(0),L(Get(1)),L(Push(u64::MAX)),Op(10),Call(0),
        Op(8),If(161),L(Get(0)),L(Push(256)),Op(8),L(Set(0)),End(None),
        L(Get(13)),L(Get(4)),Op(11),Call(0),If(171),
        L(Get(0)),L(Push(16640)),Op(8),L(Set(0)),End(None),
        L(Get(4)),L(Push(63)),Op(6),Call(0),If(181),
        L(Get(0)),L(Push(512)),Op(8),L(Set(0)),End(None),
        End(None),L(Get(0)),Return,
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn slots_power_code(fs:Seq<Function>,id:usize,neg:usize) -> bool {
    let c = fs[id as int].code@;
    &&& slots_three_code(fs,id,neg) && c.len() > 184
    &&& forall |p:int| 103 <= p < 184 ==> (#[trigger] c[p]).kind ==
        (if p == 127 || p == 149 || p == 153 || p == 164 || p == 174 {
            Kind::Call(neg)
        } else { SLOTS_POWER@[p-103] })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> slots_power_code(fs@,id,neg),
))]
pub fn check_slots_power(fs:&[Function],id:usize,neg:usize) -> bool {
    if !check_slots_three(fs,id,neg) { return false; }
    let c = &fs[id].code;
    if c.len() <= 184 || !matches!(c[183].kind,Kind::Return) { return false; }
    let mut p = 103usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 103 <= p <= 183, c.len() > 184, c@ == fs@[id as int].code@,
            forall |i:int| 103 <= i < p ==> (#[trigger] c@[i]).kind ==
                (if i == 127 || i == 149 || i == 153 || i == 164 || i == 174 {
                    Kind::Call(neg)
                } else { SLOTS_POWER@[i-103] }),
        decreases 183-p,
    ))]
    while p < 183 {
        let op = if matches!(p,127|149|153|164|174) {Kind::Call(neg)} else {SLOTS_POWER[p-103]};
        if !same_div_op(c[p].kind,op) { return false; }
        p += 1;
    }
    true
}

const TRIAL_START: [Kind;46] = {
    use Kind::{Local as L,Op,Call,If,End};
    use Local::{Get,Set,Push};
    [
        L(Get(2)),L(Push(4)),Op(11),L(Set(10)),L(Get(10)),Call(0),If(42),
        L(Push(20224)),L(Set(8)),
        L(Push(18)),L(Get(2)),Op(11),If(16),L(Push(24320)),L(Set(8)),End(None),
        L(Push(21)),L(Get(2)),Op(11),If(23),L(Push(57088)),L(Set(8)),End(None),
        L(Get(2)),L(Push(4)),Op(10),If(41),
        L(Get(1)),L(Push(9223372036854775809)),Op(10),
        L(Get(0)),L(Get(1)),Op(1),L(Push(4611686018427387905)),Op(10),Op(7),If(40),
        L(Push(18176)),L(Set(8)),End(None),End(None),End(None),
        L(Get(0)),L(Set(3)),L(Get(1)),L(Set(4)),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn trial_start_code(fs:Seq<Function>,id:usize,neg:usize) -> bool {
    let f = fs[id as int];
    &&& neg < id < fs.len() && neg_code(fs,neg)
    &&& f.args == 3 && f.slots == 14 && f.code@.len() > 46
    &&& f.code@[46].kind == Kind::Loop
    &&& forall |p:int| 0 <= p < 46 ==> (#[trigger] f.code@[p]).kind ==
        (if p == 5 { Kind::Call(neg) } else { TRIAL_START@[p] })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> trial_start_code(fs@,id,neg),
))]
pub fn check_trial_start(fs:&[Function],id:usize,neg:usize) -> bool {
    if neg >= id || id >= fs.len() || !check_neg_call(fs,neg) { return false; }
    let f = &fs[id];
    let c = &f.code;
    if f.args != 3 || f.slots != 14 || c.len() <= 46 || !matches!(c[46].kind,Kind::Loop) {
        return false;
    }
    let mut p = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= 46, c.len() > 46, c@ == fs@[id as int].code@,
            forall |i:int| 0 <= i < p ==> (#[trigger] c@[i]).kind ==
                (if i == 5 { Kind::Call(neg) } else { TRIAL_START@[i] }),
        decreases 46-p,
    ))]
    while p < 46 {
        let op = if p == 5 { Kind::Call(neg) } else { TRIAL_START[p] };
        if !same_div_op(c[p].kind,op) { return false; }
        p += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn trial_start_exception(x:u64,y:u64) -> bool {
    y == 9223372036854775809 && x.wrapping_sub(y) == 4611686018427387905
}

pub open spec fn trial_start_mask(x:u64,y:u64,count:u64) -> u64 {
    if count < 4 { 0 }
    else if count == 4 && trial_start_exception(x,y) { 18176 }
    else if count > 21 { 57088 }
    else if count > 18 { 24320 }
    else { 20224 }
}

/// From the entered frame to the first Loop, excluding the caller's argument charge.
pub open spec fn trial_start_cost(x:u64,y:u64,count:u64) -> int {
    if count < 4 { 20 }
    else if count == 4 { if trial_start_exception(x,y) { 67 } else { 65 } }
    else if count > 21 { 47 }
    else if count > 18 { 45 }
    else { 43 }
}

impl SumPart {
    proof fn trial_start_op(self,fs:Seq<Function>,id:usize,neg:usize,p:int)
        requires trial_start_code(fs,id,neg),0 <= p < 46,p != 5,
            self.edge(fs,id,p),self.at[p].active.vm.frame.pc == p,
        ensures self.executed(fs,id,p,TRIAL_START@[p]),
    {
        assert(fs[id as int].code@[p].kind == TRIAL_START@[p]);
        self.execute(fs,id,p,TRIAL_START@[p]);
    }

    spec fn trial_start_taken(self,p:int) -> bool {
        self.at[p].active.vm.stack.last().value != 0
    }

    spec fn trial_start_if(self,fs:Seq<Function>,id:usize,p:int,skip:int) -> bool {
        string_dispatch(fs,id,self.at[p],self.at[if self.trial_start_taken(p) {p+1} else {skip}])
    }

    spec fn trial_start_write(self,fs:Seq<Function>,id:usize,p:int) -> bool {
        &&& p+3 < self.at.len()
        &&& self.steps(fs,id,p,p+2)
        &&& string_dispatch(fs,id,self.at[p+2],self.at[p+3])
    }

    #[verifier::spinoff_prover]
    proof fn trial_start_store(self,fs:Seq<Function>,id:usize,neg:usize,p:int,val:u64)
        requires trial_start_code(fs,id,neg),self.trial_start_write(fs,id,p),
            (p == 13 && val == 24320) || (p == 20 && val == 57088) || (p == 37 && val == 18176),
            self.at[p].active.vm.frame.pc == p,self.at[p].active.slots.len() == 14,
        ensures ({
            let a = self.at[p];
            let b = self.at[p+3];
            &&& sum_frame(a,b,p+3,2) && a.heaps == b.heaps
            &&& b.active.slots == a.active.slots.update(8,arg(val))
        }),
    {
        self.trial_start_op(fs,id,neg,p);
        self.trial_start_op(fs,id,neg,p+1);
        assert(TRIAL_START@[p] == Kind::Local(Local::Push(val)));
        assert(TRIAL_START@[p+1] == Kind::Local(Local::Set(8)));
        assert(fs[id as int].code@[p+2].kind == Kind::End(None));
        assert(ext_equal(self.at[p+2].active.vm.stack,self.at[p].active.vm.stack));
    }

    spec fn trial_start_threshold(self,fs:Seq<Function>,id:usize,p:int) -> bool {
        &&& self.steps(fs,id,p,p+3)
        &&& self.trial_start_if(fs,id,p+3,p+7)
        &&& self.trial_start_taken(p+3) ==> self.trial_start_write(fs,id,p+4)
    }

    #[verifier::spinoff_prover]
    proof fn trial_start_limit(self,fs:Seq<Function>,id:usize,neg:usize,p:int,limit:u64,val:u64)
        requires trial_start_code(fs,id,neg),self.trial_start_threshold(fs,id,p),
            (p == 9 && limit == 18 && val == 24320) || (p == 16 && limit == 21 && val == 57088),
            self.at[p].active.vm.frame.pc == p,self.at[p].active.slots.len() == 14,
        ensures ({
            let a = self.at[p];
            let b = self.at[p+7];
            let take = a.active.slots[2].value > limit;
            &&& sum_frame(a,b,p+7,if take {9} else {7}) && a.heaps == b.heaps
            &&& b.active.slots == if take { a.active.slots.update(8,arg(val)) } else { a.active.slots }
        }),
    {
        self.trial_start_op(fs,id,neg,p);
        self.trial_start_op(fs,id,neg,p+1);
        self.trial_start_op(fs,id,neg,p+2);
        assert(TRIAL_START@[p] == Kind::Local(Local::Push(limit)));
        assert(TRIAL_START@[p+1] == Kind::Local(Local::Get(2)));
        assert(TRIAL_START@[p+2] == Kind::Op(11));
        assert(fs[id as int].code@[p+3].kind == Kind::If((p+7) as usize));
        assert(ext_equal(self.at[p+3].active.vm.stack.drop_last(),self.at[p].active.vm.stack));
        if self.trial_start_taken(p+3) {
            self.trial_start_store(fs,id,neg,p+4,val);
        }
    }

    spec fn trial_start_four(self,fs:Seq<Function>,id:usize) -> bool {
        &&& self.at.len() > 41
        &&& self.steps(fs,id,27,36) && self.trial_start_if(fs,id,36,40)
        &&& self.trial_start_taken(36) ==> self.trial_start_write(fs,id,37)
        &&& string_dispatch(fs,id,self.at[40],self.at[41])
    }

    #[verifier::spinoff_prover]
    proof fn trial_start_special(self,fs:Seq<Function>,id:usize,neg:usize)
        requires trial_start_code(fs,id,neg),self.trial_start_four(fs,id),
            self.at[27].active.vm.frame.pc == 27,self.at[27].active.slots.len() == 14,
        ensures ({
            let a = self.at[27];
            let b = self.at[41];
            let take = trial_start_exception(a.active.slots[0].value,a.active.slots[1].value);
            &&& sum_frame(a,b,41,if take {24} else {22}) && a.heaps == b.heaps
            &&& b.active.slots == if take { a.active.slots.update(8,arg(18176)) } else { a.active.slots }
        }),
    {
        let t = self.at;
        let s = t[27].active.vm.stack;
        let x = t[27].active.slots[0].value;
        let y = t[27].active.slots[1].value;
        self.trial_start_op(fs,id,neg,27);
        self.trial_start_op(fs,id,neg,28);
        self.trial_start_op(fs,id,neg,29);
        assert(ext_equal(t[30].active.vm.stack.drop_last(),s));
        self.trial_start_op(fs,id,neg,30);
        self.trial_start_op(fs,id,neg,31);
        self.trial_start_op(fs,id,neg,32);
        assert(t[33].active.vm.stack.last().value == x.wrapping_sub(y));
        self.trial_start_op(fs,id,neg,33);
        self.trial_start_op(fs,id,neg,34);
        self.trial_start_op(fs,id,neg,35);
        assert(ext_equal(t[36].active.vm.stack.drop_last(),s));
        let i = t[30].active.vm.stack.last().value;
        let j = t[35].active.vm.stack.last().value;
        assert(i <= 1 && j <= 1);
        assert((i & j != 0) == (i != 0 && j != 0)) by (bit_vector)
            requires i <= 1, j <= 1;
        assert(fs[id as int].code@[36].kind == Kind::If(40));
        assert(fs[id as int].code@[40].kind == Kind::End(None));
        assert(self.trial_start_taken(36) == trial_start_exception(x,y));
        if self.trial_start_taken(36) {
            self.trial_start_store(fs,id,neg,37,18176);
        }
    }
}

pub struct TrialStart {
    pub code: SumPart,
    pub negation: NegCall,
}

impl TrialStart {
    pub open spec fn start(self) -> RowPoint { self.code.at[0] }
    pub open spec fn end(self) -> RowPoint { self.code.at[46] }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let c = self.code;
        &&& c.steps(fs,id,0,5)
        &&& self.negation.caller == c.at[5] && self.negation.next == c.at[6]
        &&& self.negation.steps(fs,neg) && c.trial_start_if(fs,id,6,42)
        &&& c.trial_start_taken(6) ==> {
            &&& c.steps(fs,id,7,9)
            &&& c.trial_start_threshold(fs,id,9) && c.trial_start_threshold(fs,id,16)
            &&& c.steps(fs,id,23,26) && c.trial_start_if(fs,id,26,41)
            &&& c.trial_start_taken(26) ==> c.trial_start_four(fs,id)
            &&& string_dispatch(fs,id,c.at[41],c.at[42])
        }
        &&& c.steps(fs,id,42,46)
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize,caller:RowPoint)
        requires trial_start_code(fs,id,neg),self.steps(fs,id,neg),caller.call(fs,self.start()),
        ensures ({
            let a = self.start();
            let b = self.end();
            let l = a.active.slots;
            let r = b.active.slots;
            let x = l[0].value;
            let y = l[1].value;
            let count = l[2].value;
            &&& a.active.id == id && a.active.vm.frame.pc == 0 && a.active.vm.fuel+3 == caller.active.vm.fuel
            &&& l.len() == 14 && forall |i:int| 3 <= i < 14 ==> (#[trigger] l[i]) == arg(0)
            &&& sum_frame(a,b,46,trial_start_cost(x,y,count)) && b.heaps == a.heaps
            &&& r == l.update(3,l[0]).update(4,l[1]).update(8,r[8]).update(10,r[10])
            &&& r[8].value == trial_start_mask(x,y,count) && r[10].value == (count < 4) as u64
        }),
    {
        reveal(TrialStart::steps);
        let c = self.code;
        let t = c.at;
        let l = t[0].active.slots;
        let s = t[0].active.vm.stack;
        c.trial_start_op(fs,id,neg,0);
        let count = l[2].value;
        c.trial_start_op(fs,id,neg,1);
        c.trial_start_op(fs,id,neg,2);
        c.trial_start_op(fs,id,neg,3);
        c.trial_start_op(fs,id,neg,4);
        assert(ext_equal(t[5].active.vm.stack.drop_last(),s));
        self.negation.advance(fs,neg);
        assert(ext_equal(t[6].active.vm.stack.drop_last(),s));
        assert(fs[id as int].code@[6].kind == Kind::If(42));
        assert(c.trial_start_taken(6) == (count >= 4));
        assert(l[8] == arg(0));
        if count >= 4 {
            c.trial_start_op(fs,id,neg,7);
            c.trial_start_op(fs,id,neg,8);
            assert(ext_equal(t[9].active.vm.stack,s));
            c.trial_start_limit(fs,id,neg,9,18,24320);
            c.trial_start_limit(fs,id,neg,16,21,57088);
            c.trial_start_op(fs,id,neg,23);
            c.trial_start_op(fs,id,neg,24);
            c.trial_start_op(fs,id,neg,25);
            assert(ext_equal(t[26].active.vm.stack.drop_last(),s));
            assert(fs[id as int].code@[26].kind == Kind::If(41));
            assert(c.trial_start_taken(26) == (count == 4));
            if count == 4 { c.trial_start_special(fs,id,neg); }
            assert(fs[id as int].code@[41].kind == Kind::End(None));
        }
        c.trial_start_op(fs,id,neg,42);
        c.trial_start_op(fs,id,neg,43);
        c.trial_start_op(fs,id,neg,44);
        c.trial_start_op(fs,id,neg,45);
        assert(ext_equal(t[46].active.vm.stack,s));
        let r = t[46].active.slots;
        assert(r[8].value == trial_start_mask(l[0].value,l[1].value,count));
        assert(sum_frame(t[0],t[46],46,trial_start_cost(l[0].value,l[1].value,count)));
        assert(ext_equal(r,l.update(3,l[0]).update(4,l[1]).update(8,r[8]).update(10,r[10])));
    }
}
}

const CLOCK_SELECT: [Kind;46] = {
    use Kind::{Local as L,Op,If,Else,Call,End};
    use Local::{Get,Set,Push};
    [
        L(Get(11)),L(Push(28)),Op(11),If(57),
        L(Get(0)),L(Get(1)),L(Get(11)),Call(0),L(Set(8)),Else(60),
        L(Push(65280)),L(Set(8)),End(None),
        L(Get(11)),L(Push(3)),Op(11),If(80),
        L(Get(8)),L(Get(1)),Call(0),L(Set(8)),
        L(Get(0)),L(Get(1)),Op(4),L(Set(9)),L(Get(9)),If(79),
        L(Get(8)),L(Get(9)),Call(0),L(Set(8)),End(None),Else(93),
        L(Get(8)),L(Push(917504)),Op(8),L(Set(8)),
        L(Get(12)),Call(0),If(92),
        L(Get(8)),L(Push(65536)),Op(8),L(Set(8)),End(None),End(None),
    ]
};

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn select_clock_code(fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize) -> bool {
    let c = fs[id as int].code@;
    &&& trial < id < fs.len() && guard < id && guard_code(fs,guard,neg)
    &&& fs[trial as int].args == 3 && fs[trial as int].slots >= 3
    &&& fs[id as int].args == 8 && fs[id as int].slots == 15 && c.len() > 93
    &&& forall |p:int| 47 <= p < 93 ==> (#[trigger] c[p]).kind ==
        (if p == 54 { Kind::Call(trial) } else if p == 66 || p == 76 { Kind::Call(guard) }
         else if p == 85 { Kind::Call(neg) } else { CLOCK_SELECT@[p-47] })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> select_clock_code(fs@,id,trial,guard,neg),
))]
pub fn check_clock_select(fs:&[Function],id:usize,trial:usize,guard:usize,neg:usize) -> bool {
    if trial >= id || guard >= id || id >= fs.len() || !check_guard_set(fs,guard,neg)
        || fs[trial].args != 3 || fs[trial].slots < 3 || fs[id].args != 8 || fs[id].slots != 15
    { return false; }
    let c = &fs[id].code;
    if c.len() <= 93 { return false; }
    let mut p = 47usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 47 <= p <= 93, c.len() > 93, c@ == fs@[id as int].code@,
            forall |i:int| 47 <= i < p ==> (#[trigger] c@[i]).kind ==
                (if i == 54 { Kind::Call(trial) } else if i == 66 || i == 76 { Kind::Call(guard) }
                 else if i == 85 { Kind::Call(neg) } else { CLOCK_SELECT@[i-47] }),
        decreases 93-p,
    ))]
    while p < 93 {
        let op = match p {
            54 => Kind::Call(trial),
            66 | 76 => Kind::Call(guard),
            85 => Kind::Call(neg),
            _ => CLOCK_SELECT[p-47],
        };
        if !same_div_op(c[p].kind,op) { return false; }
        p += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
impl SumPart {
    proof fn select_op(self,fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize,p:int)
        requires select_clock_code(fs,id,trial,guard,neg),47 <= p < 93,
            p != 54, p != 66, p != 76, p != 85, self.edge(fs,id,p),
            self.at[p].active.vm.frame.pc == p,
        ensures self.executed(fs,id,p,CLOCK_SELECT@[p-47]),
    {
        assert(fs[id as int].code@[p].kind == CLOCK_SELECT@[p-47]);
        self.execute(fs,id,p,CLOCK_SELECT@[p-47]);
    }

    // Both switches read count and leave all slots unchanged.
    #[verifier::spinoff_prover]
    proof fn select_limit(self,fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize,p:int,
        limit:u64,skip:int)
        requires select_clock_code(fs,id,trial,guard,neg),
            (p == 47 && limit == 28 && skip == 57) || (p == 60 && limit == 3 && skip == 80),
            self.steps(fs,id,p,p+3), self.at[p].active.vm.frame.pc == p, self.at[p].active.slots.len() == 15,
            string_dispatch(fs,id,self.at[p+3],
                self.at[if self.at[p+3].active.vm.stack.last().value != 0 {p+4} else {skip}]),
        ensures ({
            let a = self.at[p];
            let q = if a.active.slots[11].value < limit {p+4} else {skip};
            let b = self.at[q];
            &&& a.active.id == id && sum_frame(a,b,q,7)
            &&& a.active.slots == b.active.slots && a.heaps == b.heaps
            &&& (self.at[p+3].active.vm.stack.last().value != 0) == (a.active.slots[11].value < limit)
        }),
    {
        let s = self.at[p].active.vm.stack;
        self.select_op(fs,id,trial,guard,neg,p);
        self.select_op(fs,id,trial,guard,neg,p+1);
        self.select_op(fs,id,trial,guard,neg,p+2);
        assert(CLOCK_SELECT@[p-47] == Kind::Local(Local::Get(11)));
        assert(CLOCK_SELECT@[p+1-47] == Kind::Local(Local::Push(limit)));
        assert(CLOCK_SELECT@[p+2-47] == Kind::Op(11));
        assert(fs[id as int].code@[p+3].kind == Kind::If(skip as usize));
        let v = self.at[p+3].active.vm;
        assert(ext_equal(v.stack.drop_last(),s));
    }
}

/// The separate clock_trials proof must supply the body between entry
/// and return. Its argument order and the charged caller are checked here.
pub struct ClockSelect {
    pub code: SumPart,
    pub entered: RowPoint,
    pub exit: RowPoint,
    pub first: GuardCall,
    pub second: GuardCall,
    pub parity: NegCall,
}

impl ClockSelect {
    pub open spec fn start(self) -> RowPoint { self.code.at[47] }
    pub open spec fn end(self) -> RowPoint { self.code.at[93] }

    #[verifier::opaque]
    pub closed spec fn trial_steps(self,fs:Seq<Function>,id:usize,trial:usize) -> bool {
        let x = self.code;
        let a = self.entered;
        let b = self.exit;
        let v = a.active.vm;
        let w = b.active.vm;
        let take = x.at[50].active.vm.stack.last().value != 0;
        &&& x.at.len() > 93 && x.steps(fs,id,47,50)
        &&& string_dispatch(fs,id,x.at[50],x.at[if take {51int} else {57int}])
        &&& if take {
            &&& x.steps(fs,id,51,54) && x.at[54].call(fs,a) && a.active.id == trial
            &&& b.active.id == trial && a.heaps == b.heaps && a.callers == b.callers
            &&& w.frame.base == v.frame.base && w.frame.depth == v.frame.depth && w.fuel <= v.fuel
            &&& w.stack == v.stack.push(w.stack.last()) && b.resume(fs,x.at[55])
            &&& x.steps(fs,id,55,56) && string_dispatch(fs,id,x.at[56],x.at[60])
        } else {
            x.steps(fs,id,57,59) && string_dispatch(fs,id,x.at[59],x.at[60])
        }
    }

    pub open spec fn trial_mask(self) -> u64 {
        if self.start().active.slots[11].value < 28 { self.exit.active.vm.stack.last().value }
        else { 65280u64 }
    }

    pub open spec fn trial_cost(self) -> int {
        if self.start().active.slots[11].value < 28 {
            11 + self.code.at[54].active.vm.fuel - self.exit.active.vm.fuel
        } else { 9 }
    }

    #[verifier::spinoff_prover]
    proof fn trials(self,fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize)
        requires select_clock_code(fs,id,trial,guard,neg), self.trial_steps(fs,id,trial),
            self.start().active.vm.frame.pc == 47, self.start().active.slots.len() == 15,
        ensures ({
            let a = self.start();
            let b = self.code.at[60];
            let l = a.active.slots;
            let r = b.active.slots;
            let t = self.entered.active.slots;
            &&& a.active.id == id && sum_frame(a,b,60,self.trial_cost()) && b.heaps == a.heaps
            &&& r == l.update(8,r[8]) && r[8].value == self.trial_mask()
            &&& l[11].value < 28 ==> t[0] == l[0] && t[1] == l[1] && t[2] == l[11]
                && self.trial_cost() == 14 + self.entered.active.vm.fuel - self.exit.active.vm.fuel
                && self.code.at[54].call(fs,self.entered)
        }),
    {
        reveal(ClockSelect::trial_steps);
        let x = self.code;
        let z = x.at;
        let a = z[47].active;
        let s = a.vm.stack;
        x.select_limit(fs,id,trial,guard,neg,47,28,57);
        if a.slots[11].value < 28 {
            x.select_op(fs,id,trial,guard,neg,51);
            x.select_op(fs,id,trial,guard,neg,52);
            x.select_op(fs,id,trial,guard,neg,53);
            let e = self.entered.active;
            let n = s.len() as int;
            assert(z[54].active.vm.frame.pc == 54);
            assert(e.vm.frame.base == n);
            assert(e.slots[0] == z[54].active.vm.stack[n]);
            assert(e.slots[1] == z[54].active.vm.stack[n+1]);
            assert(e.slots[2] == z[54].active.vm.stack[n+2]);
            assert(ext_equal(e.vm.stack,s));
            assert(self.exit.callers.last() == z[54].active);
            assert(ext_equal(self.exit.callers.drop_last(),z[54].callers));
            assert(z[55].active.vm.frame.pc == 55);
            x.select_op(fs,id,trial,guard,neg,55);
            assert(fs[id as int].code@[56].kind == Kind::Else(60));
            assert(ext_equal(z[56].active.vm.stack,s));
        } else {
            x.select_op(fs,id,trial,guard,neg,57);
            x.select_op(fs,id,trial,guard,neg,58);
            assert(fs[id as int].code@[59].kind == Kind::End(None));
            assert(ext_equal(z[59].active.vm.stack,s));
        }
    }
}
pub open spec fn clock_guards(x:u64,y:u64,sel:u64)->u64
    decreases y,
{
    if y==0 {sel} else {clock_guards(y,(x%y) as u64,guard_bits(sel,y))}
}

pub open spec fn clock_guards_rev(x:u64,y:u64,sel:u64)->u64
    decreases y,
{
    if y==0 {sel} else {guard_bits(clock_guards_rev(y,(x%y) as u64,sel),y)}
}

// A smaller one-bit divisor divides the larger one exactly.
proof fn clock_powers(a:u64,b:u64)
    requires 0<b<a, a & 0u64.wrapping_sub(a) == a, b & 0u64.wrapping_sub(b) == b,
    ensures exists |k:int| a == #[trigger] (k * (b as int)),
    decreases b,
{
    if b==1 {
        assert(a==(a as int)*(b as int));
    } else {
        assert((a>>1u64) & 0u64.wrapping_sub(a>>1u64)==a>>1u64
            && (b>>1u64) & 0u64.wrapping_sub(b>>1u64)==b>>1u64
            && 0u64 < b>>1u64 && b>>1u64 < a>>1u64
            && (a>>1u64)<<1u64 == a && (b>>1u64)<<1u64 == b) by(bit_vector)
            requires 1u64<b, b<a, a & 0u64.wrapping_sub(a)==a, b & 0u64.wrapping_sub(b)==b;
        let u=a>>1u64;
        let v=b>>1u64;
        assert(u==a/2 && v==b/2 && a%2==0 && b%2==0) by(bit_vector)
            requires u==a>>1u64,v==b>>1u64,u<<1u64==a,v<<1u64==b;
        clock_powers(u,v);
        let k=choose |k:int| u==#[trigger] (k * (v as int));
        assert(a==k*b) by(nonlinear_arith)
            requires a==2*u,b==2*v,u==k*v;
    }
}

proof fn guard_one(sel:u64,b:u64)
    requires b>0,
    ensures guard_bits(sel,b)==sel|guard_bits(0,b),
        guard_bits(0,b)|917504u64==if (1u64&b)==0 {983040u64} else {917504u64},
        b & 0u64.wrapping_sub(b)!=b ==> guard_bits(0,b) & 524288u64 !=0,
        b<9223372036854775808u64 ==> guard_bits(0,b) & 262144u64 !=0,
        guard_bits(0,b) & 131072u64 !=0,
{
    let low=b & 0u64.wrapping_sub(b);
    let rest=b^low;
    let upper=0u64.wrapping_sub(low<<1u64);
    assert((low!=1u64)==((1u64&b)==0) && (rest!=0)==(low!=b)
        && (b<9223372036854775808u64 ==> rest!=upper)) by(bit_vector)
        requires b>0,low==b & 0u64.wrapping_sub(b),rest==b^low,
            upper==0u64.wrapping_sub(low<<1u64);
    let v=guard_bits(0,b);
    let w=guard_bits(sel,b);
    assert forall |t:u64| #[trigger] (t|0u64)==t by {assert(t|0u64==t) by(bit_vector);}
    assert(w==sel|v && v|917504u64==if low!=1 {983040u64} else {917504u64}
        && (rest!=0 ==> v&524288u64!=0) && (rest!=upper ==> v&262144u64!=0)
        && v&131072u64!=0) by(bit_vector)
        requires v==((0u64|131072u64) | (if low!=1 {65536u64}else{0u64})
            | (if rest!=upper {262144u64}else{0u64}) | (if rest!=0 {524288u64}else{0u64})),
            w==((sel|131072u64) | (if low!=1 {65536u64}else{0u64})
            | (if rest!=upper {262144u64}else{0u64}) | (if rest!=0 {524288u64}else{0u64}));
}

proof fn guard_fold(x:u64,y:u64,sel:u64)
    ensures ({
        let q=clock_guards_rev(x,y,0);
        &&& clock_guards(x,y,sel)==sel|q
        &&& clock_guards_rev(x,y,sel)==sel|q
        &&& divisor_mask(x,y,0)==0
        &&& q|917504u64==(if divisor_mask(x,y,1)==0 {983040u64} else {917504u64})
    }),
    decreases y,
{
    if y==0 {
        assert(sel|0u64==sel && 0u64|917504u64==917504u64) by(bit_vector);
    } else {
        let r=(x%y) as u64;
        let z=guard_bits(0,y);
        let q=clock_guards_rev(y,r,0);
        let t=clock_guards_rev(y,r,sel);
        guard_one(sel,y); guard_one(q,y); guard_one(t,y);
        guard_fold(y,r,sel);
        guard_fold(y,r,guard_bits(sel,y));
        assert((sel|z)|q==sel|(q|z) && (sel|q)|z==sel|(q|z)
            && 0u64&y==0 && 1u64&y<=1) by(bit_vector);
        let d=divisor_mask(y,r,1);
        assert((q|z)|917504u64==(if d==0 || (1u64&y)==0 {983040u64} else {917504u64}))
            by(bit_vector)
            requires q|917504u64==(if d==0 {983040u64} else {917504u64}),
                z|917504u64==(if (1u64&y)==0 {983040u64} else {917504u64});
    }
}

pub proof fn clock_guard_mask(x:u64,y:u64,sel:u64)
    requires crate::native_k5::divisions(x,y)>=3,
    ensures clock_guards(x,y,sel)==sel|917504u64|(if divisor_mask(x,y,1)==0 {65536u64}else{0u64}),
        clock_guards_rev(x,y,sel)==clock_guards(x,y,sel),
{
    use vstd::arithmetic::div_mod::*;
    reveal_with_fuel(crate::native_k5::divisions,3);
    assert(y>0);
    let r=(x%y) as u64;
    assert(0<r<y);
    let s=(y%r) as u64;
    assert(0<s<r<y);
    if y & 0u64.wrapping_sub(y)==y && r & 0u64.wrapping_sub(r)==r {
        clock_powers(y,r);
        let k=choose |k:int| y==#[trigger] (k * (r as int));
        lemma_mod_multiples_basic(k,r as int);
        assert(false);
    }
    if r>=9223372036854775808u64 {
        lemma_fundamental_div_mod_converse(y as int,r as int,1,y-r);
    }
    assert(s<9223372036854775808u64);
    let a=guard_bits(0,y);
    let b=guard_bits(0,r);
    let c=guard_bits(0,s);
    guard_one(0,y); guard_one(0,r); guard_one(0,s);
    let t=clock_guards_rev(s,(r%s) as u64,0);
    guard_one(t,s);
    guard_one(t|c,r);
    guard_one((t|c)|b,y);
    let q=clock_guards_rev(x,y,0);
    reveal_with_fuel(clock_guards_rev,3);
    assert(q==((t|c)|b)|a);
    assert(q|917504u64==q) by(bit_vector)
        requires q==((t|c)|b)|a,a&131072u64!=0,c&262144u64!=0,
            a&524288u64!=0 || b&524288u64!=0;
    guard_fold(x,y,sel);
    assert(sel|983040u64==sel|917504u64|65536u64 && sel|917504u64==sel|917504u64|0u64)
        by(bit_vector);
}
impl ClockSelect {
    #[verifier::opaque]
    spec fn short_steps(self,fs:Seq<Function>,id:usize,guard:usize,neg:usize) -> bool {
        let x = self.code;
        let z = x.at;
        let again = z[73].active.vm.stack.last().value != 0;
        &&& x.steps(fs,id,64,66) && self.first.caller == z[66]
        &&& self.first.steps(fs,guard,neg) && self.first.next == z[67]
        &&& x.steps(fs,id,67,73)
        &&& string_dispatch(fs,id,z[73],z[if again {74int} else {79int}])
        &&& again ==> {
            &&& x.steps(fs,id,74,76) && self.second.caller == z[76]
            &&& self.second.steps(fs,guard,neg) && self.second.next == z[77]
            &&& x.steps(fs,id,77,78) && string_dispatch(fs,id,z[78],z[79])
        }
        &&& string_dispatch(fs,id,z[79],z[93])
    }

    #[verifier::spinoff_prover]
    proof fn short(self,fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize)
        requires select_clock_code(fs,id,trial,guard,neg), self.short_steps(fs,id,guard,neg),
            self.code.at.len() > 93, ({
                let a = self.code.at[64].active;
                &&& a.vm.frame.pc == 64 && a.slots.len() == 15 && a.slots[1].value > 0
                &&& crate::native_k5::divisions(a.slots[0].value,a.slots[1].value) < 3
            }),
        ensures ({
            let a = self.code.at[64];
            let b = self.end();
            let l = a.active.slots;
            let m = b.active.slots;
            let r = (l[0].value % l[1].value) as u64;
            &&& sum_frame(a,b,93,12+guard_ticks(l[1].value)+(if r == 0 {0int} else {3+guard_ticks(r)}))
            &&& b.heaps == a.heaps && m == l.update(8,m[8]).update(9,m[9]) && m[9].value == r
            &&& m[8].value == clock_guards(l[0].value,l[1].value,l[8].value)
        }),
    {
        reveal(ClockSelect::short_steps);
        reveal_with_fuel(crate::native_k5::divisions,3);
        reveal_with_fuel(clock_guards,3);
        let x = self.code;
        let z = x.at;
        let l = z[64].active.slots;
        let s = z[64].active.vm.stack;
        let n = s.len() as int;
        let r = (l[0].value % l[1].value) as u64;
        x.select_op(fs,id,trial,guard,neg,64);
        x.select_op(fs,id,trial,guard,neg,65);
        assert(z[66].active.vm.stack[n] == l[8] && z[66].active.vm.stack[n+1] == l[1]);
        self.first.advance(fs,guard,neg);
        assert(ext_equal(z[66].active.vm.stack.take(n),s));
        x.select_op(fs,id,trial,guard,neg,67);
        assert(ext_equal(z[68].active.vm.stack,s));
        assert(z[68].active.slots[8].value == guard_bits(l[8].value,l[1].value));
        x.select_op(fs,id,trial,guard,neg,68);
        x.select_op(fs,id,trial,guard,neg,69);
        x.select_op(fs,id,trial,guard,neg,70);
        x.select_op(fs,id,trial,guard,neg,71);
        x.select_op(fs,id,trial,guard,neg,72);
        assert(z[73].active.vm.stack.last().value == r);
        assert(ext_equal(z[73].active.vm.stack.drop_last(),s));
        assert(fs[id as int].code@[73].kind == Kind::If(79));
        if r != 0 {
            let y = l[1].value;
            let t = (y % r) as u64;
            assert(crate::native_k5::divisions(l[0].value,y) == 1 + crate::native_k5::divisions(y,r));
            assert(crate::native_k5::divisions(y,r) == 1 + crate::native_k5::divisions(r,t));
            if t != 0 {
                remainder_length(t,(r%t) as u64);
                assert(crate::native_k5::divisions(r,t) == 1 + crate::native_k5::divisions(t,(r%t) as u64));
                assert(false);
            }
            assert(l[1].value%r == 0);
            x.select_op(fs,id,trial,guard,neg,74);
            x.select_op(fs,id,trial,guard,neg,75);
            assert(z[76].active.vm.stack[n] == z[68].active.slots[8]);
            assert(z[76].active.vm.stack[n+1].value == r);
            self.second.advance(fs,guard,neg);
            assert(ext_equal(z[76].active.vm.stack.take(n),s));
            x.select_op(fs,id,trial,guard,neg,77);
            assert(ext_equal(z[78].active.vm.stack,s));
            assert(fs[id as int].code@[78].kind == Kind::End(None));
        }
        assert(z[79].active.vm.frame.pc == 79);
        assert(fs[id as int].code@[79].kind == Kind::Else(93));
        let m = z[79].active.slots;
        assert(ext_equal(m,l.update(8,m[8]).update(9,m[9])));
    }

    #[verifier::opaque]
    spec fn long_steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let x = self.code;
        let z = x.at;
        let more = z[86].active.vm.stack.last().value != 0;
        &&& x.steps(fs,id,80,85)
        &&& self.parity.caller == z[85] && self.parity.steps(fs,neg) && self.parity.next == z[86]
        &&& string_dispatch(fs,id,z[86],z[if more {87int} else {92int}])
        &&& more ==> x.steps(fs,id,87,91) && string_dispatch(fs,id,z[91],z[92])
        &&& string_dispatch(fs,id,z[92],z[93])
    }

    #[verifier::spinoff_prover]
    proof fn long(self,fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize)
        requires select_clock_code(fs,id,trial,guard,neg), self.long_steps(fs,id,neg),
            self.code.at.len() > 93, ({
                let a = self.code.at[80].active;
                let l = a.slots;
                &&& a.vm.frame.pc == 80 && l.len() == 15
                &&& crate::native_k5::divisions(l[0].value,l[1].value) >= 3
                &&& l[12].value == divisor_mask(l[0].value,l[1].value,1)
            }),
        ensures ({
            let a = self.code.at[80];
            let b = self.end();
            let l = a.active.slots;
            let m = b.active.slots;
            &&& sum_frame(a,b,93,if l[12].value == 0 {23int} else {16int})
            &&& b.heaps == a.heaps && m == l.update(8,m[8])
            &&& m[8].value == clock_guards(l[0].value,l[1].value,l[8].value)
        }),
    {
        reveal(ClockSelect::long_steps);
        let x = self.code;
        let z = x.at;
        let l = z[80].active.slots;
        let s = z[80].active.vm.stack;
        x.select_op(fs,id,trial,guard,neg,80);
        x.select_op(fs,id,trial,guard,neg,81);
        x.select_op(fs,id,trial,guard,neg,82);
        x.select_op(fs,id,trial,guard,neg,83);
        x.select_op(fs,id,trial,guard,neg,84);
        assert(z[84].active.slots[8].value == l[8].value | 917504u64);
        assert(ext_equal(z[84].active.vm.stack,s));
        self.parity.advance(fs,neg);
        assert(ext_equal(z[85].active.vm.stack.take(s.len() as int),s));
        assert(z[86].active.vm.frame.pc == 86);
        assert(fs[id as int].code@[86].kind == Kind::If(92));
        assert(ext_equal(z[86].active.vm.stack.drop_last(),s));
        clock_guard_mask(l[0].value,l[1].value,l[8].value);
        if l[12].value == 0 {
            x.select_op(fs,id,trial,guard,neg,87);
            x.select_op(fs,id,trial,guard,neg,88);
            x.select_op(fs,id,trial,guard,neg,89);
            x.select_op(fs,id,trial,guard,neg,90);
            assert(ext_equal(z[91].active.vm.stack,s));
            assert(fs[id as int].code@[91].kind == Kind::End(None));
        } else {
            let v = z[84].active.slots[8].value;
            assert(v | 0u64 == v) by(bit_vector);
        }
        assert(z[92].active.vm.frame.pc == 92);
        assert(fs[id as int].code@[92].kind == Kind::End(None));
        let m = z[92].active.slots;
        assert(ext_equal(m,l.update(8,m[8])));
    }

    pub open spec fn guard_cost(self) -> int {
        let l = self.start().active.slots;
        let r = (l[0].value % l[1].value) as u64;
        if l[11].value < 3 {
            19+guard_ticks(l[1].value)+(if r == 0 {0int} else {3+guard_ticks(r)})
        } else if l[12].value == 0 {30int} else {23int}
    }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize) -> bool {
        let x = self.code;
        let take = x.at[63].active.vm.stack.last().value != 0;
        &&& self.trial_steps(fs,id,trial) && x.steps(fs,id,60,63)
        &&& string_dispatch(fs,id,x.at[63],x.at[if take {64int} else {80int}])
        &&& if take { self.short_steps(fs,id,guard,neg) } else { self.long_steps(fs,id,neg) }
    }

    #[verifier::spinoff_prover]
    proof fn selected(self,fs:Seq<Function>,id:usize,trial:usize,guard:usize,neg:usize)
        requires select_clock_code(fs,id,trial,guard,neg), self.steps(fs,id,trial,guard,neg), ({
            let a = self.start().active;
            let l = a.slots;
            &&& a.vm.frame.pc == 47 && l.len() == 15 && l[1].value > 0
            &&& l[11].value == crate::native_k5::divisions(l[0].value,l[1].value)
            &&& l[12].value == divisor_mask(l[0].value,l[1].value,1)
        }),
        ensures ({
            let a = self.start();
            let l = a.active.slots;
            let b = self.end();
            let m = b.active.slots;
            let t = self.entered.active.slots;
            &&& a.active.id == id && sum_frame(a,b,93,self.trial_cost()+self.guard_cost())
            &&& b.heaps == a.heaps && m.len() == 15
            &&& forall |j:int| 0 <= j < 15 && j != 8 && j != 9 ==> (#[trigger] m[j]) == l[j]
            &&& m[8].value == clock_guards(l[0].value,l[1].value,self.trial_mask())
            &&& l[11].value < 28 ==> t[0] == l[0] && t[1] == l[1] && t[2] == l[11]
                && self.trial_cost() == 14 + self.entered.active.vm.fuel - self.exit.active.vm.fuel
        }),
    {
        reveal(ClockSelect::steps);
        reveal(ClockSelect::trial_steps);
        self.trials(fs,id,trial,guard,neg);
        self.code.select_limit(fs,id,trial,guard,neg,60,3,80);
        let l = self.start().active.slots;
        let m = self.end().active.slots;
        if l[11].value < 3 { self.short(fs,id,trial,guard,neg); }
        else { self.long(fs,id,trial,guard,neg); }
        assert forall |j:int| 0 <= j < 15 && j != 8 && j != 9 implies (#[trigger] m[j]) == l[j] by {
            assert(self.code.at[60].active.slots[j] == l[j]);
        }
    }
}
impl ColumnCall {
    /// For a successful clock_board trace, without assuming the count
    /// or either guard mask. clock_trials still owes its subtraction mask.
    #[verifier::spinoff_prover]
    pub proof fn clock_trace(self,fs:Seq<Function>,parent:usize,id:usize,bytes:Seq<u8>,
        log:Seq<ColumnEffect>,extra:usize,tail:SumSuffix,clock:usize,reader:usize,board:usize,
        inc:usize,d:IncrementCall,w:ClockColumns,neg:usize,word:usize,trial:usize,guard:usize,
        caller:RowPoint,p:EuclidPrefix,q:ClockSelect)
        requires self.sum_steps(fs,parent,id,bytes,log,extra,tail),
            euclid_code(fs,clock,neg,word), p.steps(fs,clock,neg,word),
            select_clock_code(fs,clock,trial,guard,neg), q.steps(fs,clock,trial,guard,neg),
            p.next == q.start(), q.end() == w.before_increment(),
            clock_increment_code(fs,clock,inc), w.increment_steps(fs,clock,inc,d),
            clock_sum_code(fs,clock,reader,board), w.steps(fs,clock,reader,board), ({
                let a = p.start.at[0];
                let l = a.active.slots;
                let t = self.next.active.slots;
                let h = caller.heaps.last();
                let z = tail.exit().heaps.last();
                &&& p.start.at.len() > 12 && caller.call(fs,a) && a.active.id == clock
                &&& caller.heaps.len() > 0 && h.valid() && l[1].value > 0
                &&& 0 < l[7].value < l[2].value < l[3].value < l[4].value < h.words().len()
                &&& l[2].value == t[23].value && l[3].value == t[24].value
                &&& l[4].value == t[25].value && l[5].value == t[26].value
                &&& retains(&z,&h,l[4].value,z.words().len())
            }),
        ensures ({
            let a = p.start.at[0];
            let l = a.active.slots;
            let x = l[0].value;
            let y = l[1].value;
            let m = l[6].value;
            let n = (m-1) as u64;
            let h = caller.heaps.last();
            let e = w.next.heaps.last();
            let z = tail.exit().heaps.last();
            let g = l[2].value as int;
            let s = l[3].value as int;
            let dst = l[7].value as int;
            let sel = increment_bits(clock_guards(x,y,q.trial_mask()),m);
            let out = cat_words(&z,l[5].value,board_flags(sel),21);
            &&& 1 <= m <= 92 && m == crate::native_k5::divisions(x,y)
            &&& m < 28 ==> q.entered.active.slots[0] == l[0]
                && q.entered.active.slots[1] == l[1] && q.entered.active.slots[2].value == m
            &&& m >= 28 ==> q.trial_mask() == 65280 && q.trial_cost() == 9
            &&& w.start().active.slots[8].value == sel
            &&& e.words()[dst]@ == h.words()[dst]@ + euclid_text(x,y)
            &&& e.words()[g]@ == h.words()[g]@ + sum_text(n,1,n ^ 1u64 ^ m,64)
            &&& e.words()[s]@ == h.words()[s]@ + out
            &&& h.grew(&e,crate::business_bounds::clock_bytes(x,y)+1152+out.len() as int)
            &&& retains(&z,&e,l[4].value,z.words().len())
            &&& w.code.at[121].active.vm.fuel+415+52*m+q.trial_cost()+q.guard_cost()
                +increment_ticks(m) == a.active.vm.fuel
            &&& w.next.active.vm.fuel+445+52*m+q.trial_cost()+q.guard_cost()
                +increment_ticks(m)+board_ticks(sel,20) == caller.active.vm.fuel
            &&& 820 <= board_ticks(sel,20) <= 1020
            &&& w.next.active.id == clock && w.next.active.kind(fs) == Kind::Finish
            &&& w.next.active.vm.frame.pc == 122 && w.next.callers == a.callers
            &&& w.next.active.vm.stack == a.active.vm.stack.push(ReplayWord { value: 0, origin: None })
        }),
    {
        p.counted(fs,clock,neg,word,caller);
        let a = p.start.at[0];
        let l = a.active.slots;
        let b = q.start().active.slots;
        assert(b[0] == l[0] && b[1] == l[1]);
        q.selected(fs,clock,trial,guard,neg);
        let v = w.before_increment();
        let r = v.active.slots;
        assert(r[0] == b[0] && r[1] == b[1] && r[11] == b[11]);
        assert(r[2] == b[2] && r[3] == b[3] && r[4] == b[4] && r[5] == b[5]);
        let h = caller.heaps.last();
        let z = tail.exit().heaps.last();
        let mid = v.heaps.last();
        assert forall |j:int| l[4].value <= j < z.words().len() implies
            (#[trigger] mid.words()[j]) == z.words()[j] by { assert(mid.words()[j] == h.words()[j]); }
        self.clock_output(fs,parent,id,bytes,log,extra,tail,clock,reader,board,inc,d,w);
        let e = w.next.heaps.last();
        assert(e.words()[l[7].value as int] == mid.words()[l[7].value as int]);
        assert(mid.words()[l[2].value as int] == h.words()[l[2].value as int]);
        assert(mid.words()[l[3].value as int] == h.words()[l[3].value as int]);
    }
}
impl SumPart {
    proof fn final_op(self,fs:Seq<Function>,id:usize,used:usize,p:int)
        requires clock_final_code(fs,id,used), 52 <= p < 116, p != 75,
            self.edge(fs,id,p), self.at[p].active.vm.frame.pc == p,
        ensures self.executed(fs,id,p,CLOCK_FINAL@[p-52]),
    {
        assert(fs[id as int].code@[p].kind == CLOCK_FINAL@[p-52]);
        self.execute(fs,id,p,CLOCK_FINAL@[p-52]);
    }
}

pub struct ClockFinal {
    pub code: SumPart,
    pub used: UsedCall,
}

pub open spec fn clock_final_ticks(n:u64,b:u64,short:bool) -> int {
    let d = n.wrapping_sub(b);
    let both = n & b;
    let only = n ^ both;
    let kept = only & d;
    if short { 42 + used_ticks(n,b,d) } else {
        73 + (if kept != 0 {7int} else {0int})
            + (if only ^ kept != 0 {7int} else {0int})
            + (if both & d != 0 {7int} else {0int})
    }
}

impl ClockFinal {
    pub open spec fn start(self) -> RowPoint { self.code.at[52] }
    pub open spec fn end(self) -> RowPoint { self.code.at[116] }

    #[verifier::opaque]
    spec fn short_steps(self,fs:Seq<Function>,id:usize,used:usize) -> bool {
        let x = self.code;
        &&& x.steps(fs,id,70,75)
        &&& self.used.caller == x.at[75] && self.used.steps(fs,used) && self.used.next == x.at[76]
        &&& x.steps(fs,id,76,77) && string_dispatch(fs,id,x.at[77],x.at[116])
    }

    #[verifier::opaque]
    spec fn write_steps(self,fs:Seq<Function>,id:usize,p:int) -> bool {
        let x = self.code;
        let z = x.at;
        let take = z[p].active.vm.stack.last().value != 0;
        &&& string_dispatch(fs,id,z[p],z[if take {p+1} else {p+6}])
        &&& take ==> x.steps(fs,id,p+1,p+5) && string_dispatch(fs,id,z[p+5],z[p+6])
    }

    #[verifier::opaque]
    spec fn long_steps(self,fs:Seq<Function>,id:usize) -> bool {
        let x = self.code;
        &&& x.steps(fs,id,78,91) && self.write_steps(fs,id,91)
        &&& x.steps(fs,id,97,100) && self.write_steps(fs,id,100)
        &&& x.steps(fs,id,106,109) && self.write_steps(fs,id,109)
        &&& string_dispatch(fs,id,x.at[115],x.at[116])
    }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,used:usize) -> bool {
        let x = self.code;
        let take = x.at[69].active.vm.stack.last().value != 0;
        &&& x.at.len() > 116 && x.steps(fs,id,52,69)
        &&& string_dispatch(fs,id,x.at[69],x.at[if take {70int} else {78int}])
        &&& if take {self.short_steps(fs,id,used)} else {self.long_steps(fs,id)}
    }

    #[verifier::spinoff_prover]
    proof fn prepare(self,fs:Seq<Function>,id:usize,used:usize)
        requires clock_final_code(fs,id,used), self.steps(fs,id,used),
            self.start().active.vm.frame.pc == 52, self.start().active.slots.len() == 14,
            self.start().active.slots[4].value > 0,
        ensures ({
            let a = self.start();
            let l = a.active.slots;
            let take = l[10].value != 0;
            let q = if take {70int} else {78int};
            let b = self.code.at[q];
            let m = b.active.slots;
            &&& a.active.id == id && sum_frame(a,b,q,36) && a.heaps == b.heaps
            &&& m == l.update(6,m[6]).update(7,m[7])
            &&& m[6].value == crate::division_proof::trial_word(l[3].value,l[4].value,0)
            &&& m[7].value == m[6].value.wrapping_sub(l[4].value)
            &&& (self.code.at[69].active.vm.stack.last().value != 0) == take
        }),
    {
        reveal(ClockFinal::steps);
        let x = self.code;
        let z = x.at;
        let l = self.start().active.slots;
        let a = l[3].value;
        let b = l[4].value;
        let s = self.start().active.vm.stack;
        x.final_op(fs,id,used,52);
        x.final_op(fs,id,used,53);
        x.final_op(fs,id,used,54);
        x.final_op(fs,id,used,55);
        x.final_op(fs,id,used,56);
        x.final_op(fs,id,used,57);
        x.final_op(fs,id,used,58);
        x.final_op(fs,id,used,59);
        x.final_op(fs,id,used,60);
        x.final_op(fs,id,used,61);
        x.final_op(fs,id,used,62);
        x.final_op(fs,id,used,63);
        assert(a >> 0u64 == a) by(bit_vector);
        assert(z[64].active.slots[6].value == crate::division_proof::trial_word(a,b,0));
        assert(ext_equal(z[64].active.vm.stack,s));
        x.final_op(fs,id,used,64);
        x.final_op(fs,id,used,65);
        x.final_op(fs,id,used,66);
        x.final_op(fs,id,used,67);
        x.final_op(fs,id,used,68);
        assert(z[69].active.vm.frame.pc == 69);
        assert(fs[id as int].code@[69].kind == Kind::If(78));
        assert(ext_equal(z[69].active.vm.stack.drop_last(),s));
    }

    #[verifier::spinoff_prover]
    proof fn short(self,fs:Seq<Function>,id:usize,used:usize)
        requires clock_final_code(fs,id,used), self.code.at.len() > 116, self.short_steps(fs,id,used),
            self.code.at[70].active.vm.frame.pc == 70, self.code.at[70].active.slots.len() == 14,
        ensures ({
            let a = self.code.at[70];
            let l = a.active.slots;
            let b = self.end();
            let m = b.active.slots;
            &&& a.active.id == id && sum_frame(a,b,116,6+used_ticks(l[6].value,l[4].value,l[7].value))
            &&& a.heaps == b.heaps && m == l.update(8,m[8])
            &&& m[8].value == used_bits(l[8].value,l[6].value,l[4].value,l[7].value,8)
        }),
    {
        reveal(ClockFinal::short_steps);
        let x = self.code;
        let z = x.at;
        let s = z[70].active.vm.stack;
        let l = z[70].active.slots;
        x.final_op(fs,id,used,70);
        x.final_op(fs,id,used,71);
        x.final_op(fs,id,used,72);
        x.final_op(fs,id,used,73);
        x.final_op(fs,id,used,74);
        let t = z[75].active.vm.stack;
        let k = s.len() as int;
        assert(t[k] == l[8] && t[k+1] == l[6] && t[k+2] == l[4] && t[k+3] == l[7] && t[k+4].value == 8);
        assert(ext_equal(t.take(k),s));
        self.used.advance(fs,used);
        x.final_op(fs,id,used,76);
        assert(ext_equal(z[77].active.vm.stack,s));
        assert(fs[id as int].code@[77].kind == Kind::Else(116));
    }
}

impl ClockFinal {
    // All three updates have the same shape. The If consumes one word
    // and the taken branch pays for Get, Push, Or and Set.
    #[verifier::spinoff_prover]
    proof fn write(self,fs:Seq<Function>,id:usize,used:usize,p:int,flag:u64)
        requires clock_final_code(fs,id,used), self.code.at.len() > 116,
            self.write_steps(fs,id,p), self.code.at[p].active.vm.frame.pc == p,
            self.code.at[p].active.slots.len() == 14,
            (p == 91 && flag == 4096) || (p == 100 && flag == 8192) || (p == 109 && flag == 32768),
        ensures ({
            let a = self.code.at[p];
            let b = self.code.at[p+6];
            let v = a.active.vm;
            let w = b.active.vm;
            let l = a.active.slots;
            let m = b.active.slots;
            let take = v.stack.last().value != 0;
            &&& b.active.id == id && a.active.id == id && a.heaps == b.heaps && a.callers == b.callers
            &&& w.frame.pc == p+6 && v.frame.depth == w.frame.depth && v.frame.base == w.frame.base
            &&& w.stack == v.stack.drop_last() && w.fuel + (if take {8int} else {1int}) == v.fuel
            &&& m == l.update(8,m[8]) && m[8].value == (if take {l[8].value | flag} else {l[8].value})
        }),
    {
        reveal(ClockFinal::write_steps);
        let x = self.code;
        let z = x.at;
        let s = z[p].active.vm.stack;
        assert(fs[id as int].code@[p].kind == Kind::If((p+6) as usize));
        if s.last().value != 0 {
            assert(CLOCK_FINAL@[p+1-52] == Kind::Local(Local::Get(8)));
            assert(CLOCK_FINAL@[p+2-52] == Kind::Local(Local::Push(flag)));
            assert(CLOCK_FINAL@[p+3-52] == Kind::Op(8));
            assert(CLOCK_FINAL@[p+4-52] == Kind::Local(Local::Set(8)));
            x.final_op(fs,id,used,p+1);
            x.final_op(fs,id,used,p+2);
            x.final_op(fs,id,used,p+3);
            x.final_op(fs,id,used,p+4);
            assert(fs[id as int].code@[p+5].kind == Kind::End(None));
            assert(ext_equal(z[p+5].active.vm.stack,s.drop_last()));
        } else {
            let l = z[p].active.slots;
            assert(ext_equal(l.update(8,l[8]),l));
        }
    }

    #[verifier::spinoff_prover]
    proof fn long(self,fs:Seq<Function>,id:usize,used:usize)
        requires clock_final_code(fs,id,used), self.code.at.len() > 116, self.long_steps(fs,id),
            self.code.at[78].active.vm.frame.pc == 78, self.code.at[78].active.slots.len() == 14,
            self.code.at[78].active.slots[7].value ==
                self.code.at[78].active.slots[6].value.wrapping_sub(self.code.at[78].active.slots[4].value),
        ensures ({
            let a = self.code.at[78];
            let l = a.active.slots;
            let b = self.end();
            let m = b.active.slots;
            let common = l[6].value & l[4].value;
            let only = l[6].value ^ common;
            let kept = only & l[7].value;
            let r = if kept != 0 {l[8].value | 4096u64} else {l[8].value};
            let r = if only ^ kept != 0 {r | 8192u64} else {r};
            &&& a.active.id == id && sum_frame(a,b,116,clock_final_ticks(l[6].value,l[4].value,false)-36)
            &&& a.heaps == b.heaps && m == l.update(8,m[8]).update(11,m[11]).update(12,m[12]).update(13,m[13])
            &&& m[8].value == if common & l[7].value != 0 {r | 32768u64} else {r}
        }),
    {
        reveal(ClockFinal::long_steps);
        let x = self.code;
        let z = x.at;
        let s = z[78].active.vm.stack;
        let l = z[78].active.slots;
        x.final_op(fs,id,used,78);
        x.final_op(fs,id,used,79);
        x.final_op(fs,id,used,80);
        x.final_op(fs,id,used,81);
        x.final_op(fs,id,used,82);
        x.final_op(fs,id,used,83);
        x.final_op(fs,id,used,84);
        x.final_op(fs,id,used,85);
        x.final_op(fs,id,used,86);
        x.final_op(fs,id,used,87);
        x.final_op(fs,id,used,88);
        x.final_op(fs,id,used,89);
        x.final_op(fs,id,used,90);
        assert(ext_equal(z[91].active.vm.stack.drop_last(),s));
        self.write(fs,id,used,91,4096);
        x.final_op(fs,id,used,97);
        x.final_op(fs,id,used,98);
        x.final_op(fs,id,used,99);
        assert(ext_equal(z[100].active.vm.stack.drop_last(),s));
        self.write(fs,id,used,100,8192);
        x.final_op(fs,id,used,106);
        x.final_op(fs,id,used,107);
        x.final_op(fs,id,used,108);
        assert(ext_equal(z[109].active.vm.stack.drop_last(),s));
        self.write(fs,id,used,109,32768);
        assert(fs[id as int].code@[115].kind == Kind::End(None));
        let m = z[115].active.slots;
        assert(ext_equal(m,l.update(8,m[8]).update(11,m[11]).update(12,m[12]).update(13,m[13])));
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,used:usize,slot:u64)
        requires clock_final_code(fs,id,used), self.steps(fs,id,used), slot < 64, ({
            let a = self.start().active;
            &&& a.vm.frame.pc == 52 && a.slots.len() == 14 && a.slots[4].value > 0
            &&& (a.slots[10].value != 0) == (a.slots[2].value < 4)
        }),
        ensures ({
            let a = self.start();
            let b = self.end();
            let l = a.active.slots;
            let m = b.active.slots;
            let short = l[2].value < 4;
            let n = m[6].value;
            let y = l[4].value;
            &&& a.active.id == id && sum_frame(a,b,116,clock_final_ticks(n,y,short))
            &&& b.heaps == a.heaps && m.len() == 14
            &&& forall |j:int| 0 <= j < 14 && j != 6 && j != 7 && j != 8 && (short || j < 11)
                ==> (#[trigger] m[j]) == l[j]
            &&& n == crate::division_proof::trial_word(l[3].value,y,0)
            &&& m[7].value == n.wrapping_sub(y)
            &&& (if n < y {n} else {m[7].value}) == l[3].value % y
            &&& m[8].value == clock_final_bits(l[8].value,l[3].value,y,short)
            &&& (m[8].value & (1u64 << slot) != 0) == (l[8].value & (1u64 << slot) != 0
                || ((if short {8 <= slot < 16} else {slot == 12 || slot == 13 || slot == 15})
                    && exists |j:u64| j < 64 && #[trigger] crate::division_proof::trial_column(n,y,j) == slot))
        }),
    {
        reveal(ClockFinal::steps);
        self.prepare(fs,id,used);
        let l = self.start().active.slots;
        clock_final_exact(l[8].value,l[3].value,l[4].value,l[2].value < 4,slot);
        if l[2].value < 4 { self.short(fs,id,used); } else { self.long(fs,id,used); }
    }
}

// Both scans test a divisor at the loop head and skip the body on zero.
impl EuclidGuard {
    #[verifier::opaque]
    pub closed spec fn scan_steps(self,fs:Seq<Function>,id:usize,neg:usize,to:RowPoint,last:bool,p:int) -> bool {
        &&& string_dispatch(fs,id,self.head,self.load)
        &&& string_local(fs,id,self.load,self.negation.caller)
        &&& self.negation.steps(fs,neg)
        &&& string_dispatch(fs,id,self.negation.next,self.branch)
        &&& if last { self.branch.active.vm.frame.pc == p+4 && string_dispatch(fs,id,self.branch,to) }
            else { self.branch.active.vm.frame.pc == p+6 && self.branch == to }
    }

    #[verifier::spinoff_prover]
    proof fn scan_test(self,fs:Seq<Function>,id:usize,neg:usize,to:RowPoint,last:bool,
        p:int,slot:usize,stop:int)
        requires id < fs.len(), neg_code(fs,neg), self.scan_steps(fs,id,neg,to,last,p),
            self.head.active.vm.frame.pc == p,slot < self.head.active.slots.len(),
            0 <= p && p+6 <= usize::MAX && 0 <= stop <= usize::MAX && ({
                let c = fs[id as int].code@;
                &&& p+6 < c.len() && stop < c.len()
                &&& c[p].kind == Kind::Loop && c[p+1].kind == Kind::Local(Local::Get(slot))
                &&& c[p+2].kind == Kind::Call(neg) && c[p+3].kind == Kind::If((p+6) as usize)
                &&& c[p+4].kind == Kind::Break(stop as usize)
            }),
        ensures ({
            let a = self.head;
            &&& a.active.id == id && to.active.id == id
            &&& sum_frame(a,to,if last {stop} else {p+6},10)
            &&& to.active.slots == a.active.slots && to.heaps == a.heaps
            &&& last == (a.active.slots[slot as int].value == 0)
        }),
    {
        reveal(EuclidGuard::scan_steps);
        let a = self.head;
        let s = a.active.vm.stack;
        let n = self.negation;
        assert(self.load.active.vm.frame.pc == p+1);
        assert(n.caller.active.vm.stack == s.push(a.active.slots[slot as int]));
        n.advance(fs,neg);
        assert(ext_equal(n.caller.active.vm.stack.take(s.len() as int),s));
        assert(n.next.active.vm.frame.pc == p+3);
        assert(self.branch.active.vm.frame.pc == if a.active.slots[slot as int].value == 0 {p+4} else {p+6});
        assert(ext_equal(self.branch.active.vm.stack,s));
    }
}

impl ClockFinal {
    #[verifier::opaque]
    pub closed spec fn tail_steps(self,fs:Seq<Function>,id:usize,to:RowPoint,full:bool) -> bool {
        let x = self.code;
        let z = x.at;
        &&& z.len() > 131 && x.steps(fs,id,116,119)
        &&& string_dispatch(fs,id,z[119],z[if full {120int} else {123int}])
        &&& if full {
            &&& z[120].active.vm.frame.pc == 120 && x.steps(fs,id,120,121)
            &&& to == z[121]
        } else {
            &&& z[123].active.vm.frame.pc == 123 && x.steps(fs,id,123,131)
            &&& string_dispatch(fs,id,z[131],to)
        }
    }

    #[verifier::spinoff_prover]
    proof fn tail(self,fs:Seq<Function>,id:usize,neg:usize,used:usize,to:RowPoint,full:bool)
        requires final_scan_code(fs,id,neg,used), self.tail_steps(fs,id,to,full),
            self.end().active.vm.frame.pc == 116, self.end().active.slots.len() == 14,
            self.end().active.slots[4].value > 0,
        ensures ({
            let a = self.end();
            let l = a.active.slots;
            let m = to.active.slots;
            let v = a.active.vm;
            let w = to.active.vm;
            &&& a.active.id == id && to.active.id == id && to.heaps == a.heaps
            &&& full == (l[8].value == 65280)
            &&& if full {
                &&& w.stack == v.stack.push(l[8]) && w.frame.pc == 121 && m == l
                &&& w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
                &&& w.fuel+8 == v.fuel && to.callers == a.callers
            } else {
                &&& sum_frame(a,to,46,18) && m.len() == 14
                &&& m == l.update(3,l[4]).update(4,m[5]).update(5,m[5])
                &&& m[5].value == l[3].value % l[4].value
            }
        }),
    {
        reveal(ClockFinal::tail_steps);
        let x = self.code;
        let z = x.at;
        let s = self.end().active.vm.stack;
        let l = self.end().active.slots;
        x.execute(fs,id,116,Kind::Local(Local::Get(8)));
        x.execute(fs,id,117,Kind::Local(Local::Push(65280)));
        x.execute(fs,id,118,Kind::Op(10));
        assert(ext_equal(z[119].active.vm.stack.drop_last(),s));
        if full {
            x.execute(fs,id,120,Kind::Local(Local::Get(8)));
        } else {
            x.execute(fs,id,123,Kind::Local(Local::Get(3)));
            x.execute(fs,id,124,Kind::Local(Local::Get(4)));
            x.execute(fs,id,125,Kind::Op(4));
            x.execute(fs,id,126,Kind::Local(Local::Set(5)));
            x.execute(fs,id,127,Kind::Local(Local::Get(4)));
            x.execute(fs,id,128,Kind::Local(Local::Set(3)));
            x.execute(fs,id,129,Kind::Local(Local::Get(5)));
            x.execute(fs,id,130,Kind::Local(Local::Set(4)));
            assert(ext_equal(z[131].active.vm.stack,s));
            let m = z[131].active.slots;
            assert(ext_equal(m,l.update(3,l[4]).update(4,m[5]).update(5,m[5])));
        }
    }
}

// A full mask returns immediately. An exhausted divisor transfers the
// accumulated mask and the original x,y to the proper-prefix scan.
pub open spec fn last_trials(a:u64,b:u64,sel:u64,short:bool) -> (u64,int,bool)
    decreases b,
{
    if b == 0 { (sel,10int,false) } else {
        let n = crate::division_proof::trial_word(a,b,0);
        let out = clock_final_bits(sel,a,b,short);
        let ticks = 10 + clock_final_ticks(n,b,short);
        if out == 65280 { (out,ticks+8,true) } else {
            let r = last_trials(b,(a%b) as u64,out,short);
            (r.0,ticks+18+r.1,r.2)
        }
    }
}

pub struct FinalScan {
    pub visits: Seq<EuclidGuard>,
    pub rounds: Seq<ClockFinal>,
    pub exit: RowPoint,
    pub returns: bool,
}

impl FinalScan {
    pub open spec fn start(self) -> RowPoint { self.visits[0].head }

    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize,used:usize) -> bool {
        let n = self.rounds.len() as int;
        &&& if self.returns { n > 0 && self.visits.len() == n } else {
            self.visits.len() == n+1 && self.visits[n].scan_steps(fs,id,neg,self.exit,true,46)
        }
        &&& forall |i:int| 0 <= i < n ==> {
            let r = #[trigger] self.rounds[i];
            let full = self.returns && i+1 == n;
            let to = if full {self.exit} else {self.visits[i+1].head};
            &&& self.visits[i].scan_steps(fs,id,neg,r.start(),false,46)
            &&& r.steps(fs,id,used)
            &&& r.tail_steps(fs,id,to,full)
        }
    }

    #[verifier::spinoff_prover]
    pub proof fn from_entry(self,fs:Seq<Function>,id:usize,neg:usize,used:usize,
        prefix:TrialStart,caller:RowPoint)
        requires trial_start_code(fs,id,neg), prefix.steps(fs,id,neg), caller.call(fs,prefix.start()),
            final_scan_code(fs,id,neg,used), self.steps(fs,id,neg,used), self.start() == prefix.end(),
        ensures ({
            let a = prefix.start();
            let b = self.exit;
            let l = a.active.slots;
            let m = b.active.slots;
            let v = a.active.vm;
            let w = b.active.vm;
            let x = l[0].value;
            let y = l[1].value;
            let count = l[2].value;
            let r = last_trials(x,y,trial_start_mask(x,y,count),count < 4);
            &&& a.active.id == id && v.frame.pc == 0 && l.len() == 14
            &&& b.active.id == id && b.heaps == a.heaps && b.callers == a.callers
            &&& w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
            &&& w.fuel + trial_start_cost(x,y,count) + r.1 == v.fuel
            &&& m.len() == 14 && m[0] == l[0] && m[1] == l[1] && m[2] == l[2]
            &&& m[8].value == r.0 && m[9].value == 0 && m[10].value == (count < 4) as u64
            &&& self.returns == r.2
            &&& if self.returns {
                w.frame.pc == 121 && w.stack == v.stack.push(m[8]) && r.0 == 65280
            } else {
                w.frame.pc == 132 && w.stack == v.stack && m[4].value == 0
            }
        }),
    {
        prefix.advance(fs,id,neg,caller);
        let l = prefix.start().active.slots;
        let m = self.start().active.slots;
        assert(self.visits.len() > 0);
        assert(l[9] == arg(0));
        assert(m[3] == l[0] && m[4] == l[1] && m[9] == l[9]);
        self.suffix(fs,id,neg,used,0);
    }

    // A completed mask discharges the caller's result and charge directly.
    // Otherwise this witness ends at the next loop, before the remaining trials.
    #[verifier::spinoff_prover]
    pub proof fn selected(self,fs:Seq<Function>,board:usize,id:usize,guard:usize,
        neg:usize,used:usize,prefix:TrialStart,select:ClockSelect)
        requires select_clock_code(fs,board,id,guard,neg), select.trial_steps(fs,board,id),
            select.start().active.vm.frame.pc == 47, select.start().active.slots.len() == 15,
            select.start().active.slots[11].value < 28, select.entered == prefix.start(),
            trial_start_code(fs,id,neg), prefix.steps(fs,id,neg),
            final_scan_code(fs,id,neg,used), self.steps(fs,id,neg,used), self.start() == prefix.end(),
            self.returns ==> self.exit == select.exit,
        ensures ({
            let l = select.start().active.slots;
            let x = l[0].value;
            let y = l[1].value;
            let count = l[11].value;
            let r = last_trials(x,y,trial_start_mask(x,y,count),count < 4);
            let cost = 14 + trial_start_cost(x,y,count) + r.1;
            &&& self.returns == r.2
            &&& if r.2 {
                select.trial_mask() == 65280 && select.trial_cost() == cost
            } else {
                let t = self.exit.active;
                &&& t.vm.frame.pc == 132 && t.slots[0] == l[0] && t.slots[1] == l[1]
                &&& t.slots.len() == 14 && t.slots[2] == l[11]
                &&& t.slots[8].value == r.0 && t.slots[9].value == 0
                &&& select.trial_cost() == cost + t.vm.fuel - select.exit.active.vm.fuel
            }
        }),
    {
        select.trials(fs,board,id,guard,neg);
        self.from_entry(fs,id,neg,used,prefix,select.code.at[54]);
    }

    pub open spec fn outcome(self,i:int) -> bool {
        let a = self.visits[i].head;
        let l = a.active.slots;
        let b = self.exit;
        let m = b.active.slots;
        let v = a.active.vm;
        let w = b.active.vm;
        let r = last_trials(l[3].value,l[4].value,l[8].value,l[2].value < 4);
        &&& self.returns == r.2 && m.len() == 14 && m[8].value == r.0
        &&& b.active.id == a.active.id && b.heaps == a.heaps && b.callers == a.callers
        &&& w.frame.base == v.frame.base && w.frame.depth == v.frame.depth && w.fuel + r.1 == v.fuel
        &&& m[0] == l[0] && m[1] == l[1] && m[2] == l[2] && m[9] == l[9] && m[10] == l[10]
        &&& if self.returns {
            w.frame.pc == 121 && w.stack == v.stack.push(m[8]) && r.0 == 65280
        } else {
            w.frame.pc == 132 && w.stack == v.stack && m[4].value == 0
        }
    }

    #[verifier::spinoff_prover]
    pub proof fn suffix(self,fs:Seq<Function>,id:usize,neg:usize,used:usize,i:int)
        requires final_scan_code(fs,id,neg,used), self.steps(fs,id,neg,used),
            0 <= i < self.visits.len(), ({
                let a = self.visits[i].head.active;
                &&& a.vm.frame.pc == 46 && a.slots.len() == 14
                &&& (a.slots[10].value != 0) == (a.slots[2].value < 4)
            }),
        ensures self.outcome(i), self.visits[i].head.active.id == id,
        decreases self.visits.len()-i,
    {
        let g = self.visits[i];
        let l = g.head.active.slots;
        let a = l[3].value;
        let b = l[4].value;
        let sel = l[8].value;
        let short = l[2].value < 4;
        let n = self.rounds.len() as int;
        if i == n {
            g.scan_test(fs,id,neg,self.exit,true,46,4,132);
            assert(b == 0);
        } else {
            let r = self.rounds[i];
            let full = self.returns && i+1 == n;
            let to = if full {self.exit} else {self.visits[i+1].head};
            g.scan_test(fs,id,neg,r.start(),false,46,4,132);
            assert(b > 0);
            r.advance(fs,id,used,0);
            let t = r.end().active.slots;
            assert(t[0] == l[0] && t[1] == l[1] && t[2] == l[2]);
            assert(t[3] == l[3] && t[4] == l[4] && t[9] == l[9] && t[10] == l[10]);
            r.tail(fs,id,neg,used,to,full);
            let out = clock_final_bits(sel,a,b,short);
            assert(full == (out == 65280));
            if !full {
                let u = to.active.slots;
                assert(u[3].value == b && u[4].value == a%b && u[8].value == out);
                self.suffix(fs,id,neg,used,i+1);
                let rest = last_trials(b,(a%b) as u64,out,short);
                assert(last_trials(a,b,sel,short).1 == 28
                    + clock_final_ticks(t[6].value,b,short) + rest.1);
            }
        }
    }
}

impl TrialDispatch {
    #[verifier::opaque]
    pub closed spec fn tail_steps(self,fs:Seq<Function>,id:usize,to:RowPoint,full:bool) -> bool {
        let x = self.code;
        let z = x.at;
        &&& z.len() > 173 && x.steps(fs,id,159,162)
        &&& string_dispatch(fs,id,z[162],z[if full {163int} else {165int}])
        &&& if full {
            z[163].active.vm.frame.pc == 163 && string_dispatch(fs,id,z[163],to)
        } else {
            &&& z[165].active.vm.frame.pc == 165 && x.steps(fs,id,165,173)
            &&& string_dispatch(fs,id,z[173],to)
        }
    }

    #[verifier::spinoff_prover]
    proof fn tail(self,fs:Seq<Function>,id:usize,neg:usize,to:RowPoint,full:bool)
        requires proper_scan_code(fs,id,neg), self.tail_steps(fs,id,to,full),
            self.end().active.vm.frame.pc == 159, self.end().active.slots.len() == 14,
            self.end().active.slots[1].value > 0,
        ensures ({
            let a = self.end();
            let l = a.active.slots;
            let m = to.active.slots;
            &&& a.active.id == id && to.active.id == id && to.heaps == a.heaps
            &&& full == (l[8].value == 65280)
            &&& if full {
                sum_frame(a,to,174,7) && m == l
            } else {
                &&& sum_frame(a,to,132,18) && m.len() == 14
                &&& m == l.update(0,l[1]).update(1,m[5]).update(5,m[5])
                &&& m[5].value == l[0].value % l[1].value
            }
        }),
    {
        reveal(TrialDispatch::tail_steps);
        let x = self.code;
        let z = x.at;
        let s = self.end().active.vm.stack;
        let l = self.end().active.slots;
        x.execute(fs,id,159,Kind::Local(Local::Get(8)));
        x.execute(fs,id,160,Kind::Local(Local::Push(65280)));
        x.execute(fs,id,161,Kind::Op(10));
        assert(ext_equal(z[162].active.vm.stack.drop_last(),s));
        if !full {
            x.execute(fs,id,165,Kind::Local(Local::Get(0)));
            x.execute(fs,id,166,Kind::Local(Local::Get(1)));
            x.execute(fs,id,167,Kind::Op(4));
            x.execute(fs,id,168,Kind::Local(Local::Set(5)));
            x.execute(fs,id,169,Kind::Local(Local::Get(1)));
            x.execute(fs,id,170,Kind::Local(Local::Set(0)));
            x.execute(fs,id,171,Kind::Local(Local::Get(5)));
            x.execute(fs,id,172,Kind::Local(Local::Set(1)));
            assert(ext_equal(z[173].active.vm.stack,s));
            let m = z[173].active.slots;
            assert(ext_equal(m,l.update(0,l[1]).update(1,m[5]).update(5,m[5])));
        }
    }
}

// A successful prefix scan starts from the saved dividend and divisor.
// Its actual child calls determine the accumulated mask and the body charge.
pub struct ProperScan {
    pub visits: Seq<EuclidGuard>,
    pub rounds: Seq<TrialDispatch>,
    pub returned: RowPoint,
    pub exit: RowPoint,
    pub full: bool,
}

impl ProperScan {
    pub open spec fn start(self) -> RowPoint { self.visits[0].head }

    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize,slots:usize,hard:usize) -> bool {
        let n = self.rounds.len() as int;
        &&& if self.full { n > 0 && self.visits.len() == n } else {
            self.visits.len() == n+1 && self.visits[n].scan_steps(fs,id,neg,self.returned,true,132)
        }
        &&& forall |i:int| 0 <= i < n ==> {
            let r = #[trigger] self.rounds[i];
            let done = self.full && i+1 == n;
            let to = if done {self.returned} else {self.visits[i+1].head};
            &&& self.visits[i].scan_steps(fs,id,neg,r.start(),false,132)
            &&& r.steps(fs,id,slots,hard)
            &&& r.tail_steps(fs,id,to,done)
        }
        &&& string_local(fs,id,self.returned,self.exit)
    }

    pub open spec fn charge(self,i:int) -> int
        decreases self.rounds.len()-i,
    {
        if i >= self.rounds.len() { 10 } else {
            10 + self.rounds[i].cost() +
                if self.full && i+1 == self.rounds.len() {7int} else {18+self.charge(i+1)}
        }
    }

    pub open spec fn aligned(self,i:int,slots:usize,hard:usize,count:u64) -> bool {
        let h = self.visits[i].head.active.slots;
        let r = self.rounds[i];
        let e = r.entered.active;
        let v = r.exit.active.vm.stack.last();
        let t = self.full && i+1 == self.rounds.len();
        let u = if t {self.returned} else {self.visits[i+1].head};
        &&& e.id == (if count < 4 {slots} else {hard})
        &&& r.start().active.vm.frame.pc == 138 && r.start().active.slots == h && h.len() == 14
        &&& e.slots[0] == h[8] && e.slots[1] == h[0] && e.slots[2] == h[1]
        &&& count < 4 ==> e.slots[3].value == i
        &&& h[1].value > 0 && h[2].value == count
        &&& i + crate::native_k5::divisions(h[0].value,h[1].value) == count
        &&& (v.value == 65280) == t && u.active.slots[8] == v
        &&& !t ==> u.active.slots[0] == h[1] && u.active.slots[1].value == h[0].value % h[1].value
    }

    pub open spec fn outcome(self,i:int) -> bool {
        let a = self.visits[i].head;
        let l = a.active.slots;
        let n = self.rounds.len() as int;
        let m = self.returned.active.slots;
        &&& self.returned.heaps == a.heaps && m.len() == 14 && m[2] == l[2]
        &&& self.returned.active.vm.frame.pc == 174
        &&& self.returned.active.vm.stack == a.active.vm.stack
        &&& self.returned.active.vm.fuel + self.charge(i) == a.active.vm.fuel
        &&& self.returned.active.vm.frame.base == a.active.vm.frame.base
        &&& self.returned.active.vm.frame.depth == a.active.vm.frame.depth
        &&& self.returned.callers == a.callers
        &&& n <= l[2].value
        &&& self.visits.len() == n + if self.full {0int} else {1int}
        &&& !self.full ==> self.visits[n].head.active.slots == m
        &&& if self.full {m[8].value == 65280} else {n == l[2].value && m[1].value == 0}
        &&& m[8] == if i < n { self.rounds[n-1].exit.active.vm.stack.last() } else {l[8]}
    }

    #[verifier::spinoff_prover]
    pub proof fn suffix(self,fs:Seq<Function>,id:usize,neg:usize,slots:usize,hard:usize,
        count:u64,i:int)
        requires proper_scan_code(fs,id,neg),trial_dispatch_code(fs,id,slots,hard),
            self.steps(fs,id,neg,slots,hard), 0 <= i < self.visits.len(), count < 28, ({
                let a = self.visits[i].head.active;
                let l = a.slots;
                &&& a.vm.frame.pc == 132 && l.len() == 14 && l[2].value == count
                &&& i + crate::native_k5::divisions(l[0].value,l[1].value) == count
                &&& l[9].value == if count < 4 {i} else {0int}
            }),
        ensures self.outcome(i), self.visits[i].head.active.id == id, self.returned.active.id == id,
            forall |j:int| i <= j < self.rounds.len() ==> #[trigger] self.aligned(j,slots,hard,count),
        decreases self.visits.len()-i,
    {
        let g = self.visits[i];
        let l = g.head.active.slots;
        let a = l[0].value;
        let b = l[1].value;
        let n = self.rounds.len() as int;
        if i == n {
            g.scan_test(fs,id,neg,self.returned,true,132,1,174);
            assert(b == 0);
            assert(crate::native_k5::divisions(a,b) == 0);
        } else {
            let r = self.rounds[i];
            let done = self.full && i+1 == n;
            let to = if done {self.returned} else {self.visits[i+1].head};
            g.scan_test(fs,id,neg,r.start(),false,132,1,174);
            assert(b > 0);
            remainder_length(b,(a%b) as u64);
            assert(i + 1 + crate::native_k5::divisions(b,(a%b) as u64) == count);
            assert(i < count);
            r.advance(fs,id,slots,hard);
            let t = r.end().active.slots;
            assert(t[0] == l[0] && t[1] == l[1] && t[2] == l[2]);
            if count < 4 {
                assert(l[9].value.wrapping_add(1) == i+1);
            }
            assert(t[9].value == if count < 4 {i+1} else {0int});
            r.tail(fs,id,neg,to,done);
            assert(self.aligned(i,slots,hard,count));
            if !done {
                let u = to.active.slots;
                assert(u[0].value == b && u[1].value == a%b && u[8] == t[8] && u[9] == t[9]);
                self.suffix(fs,id,neg,slots,hard,count,i+1);
                assert(self.charge(i) == 28 + r.cost() + self.charge(i+1));
            }
            assert forall |j:int| i <= j < n implies #[trigger] self.aligned(j,slots,hard,count) by {
                if j > i { assert(!done); }
            }
        }
    }

    // PC 174 loads the last accumulated word. Finish itself is free.
    #[verifier::spinoff_prover]
    pub proof fn finish(self,fs:Seq<Function>,id:usize,neg:usize,slots:usize,hard:usize,
        count:u64)
        requires proper_scan_code(fs,id,neg),trial_dispatch_code(fs,id,slots,hard),
            self.steps(fs,id,neg,slots,hard), count < 28, ({
                let a = self.start().active;
                let l = a.slots;
                &&& a.vm.frame.pc == 132 && l.len() == 14 && l[2].value == count
                &&& crate::native_k5::divisions(l[0].value,l[1].value) == count && l[9].value == 0
            }),
        ensures self.outcome(0),
            forall |j:int| 0 <= j < self.rounds.len() ==> #[trigger] self.aligned(j,slots,hard,count),
            ({
                let a = self.start();
                let b = self.exit;
                let v = a.active.vm;
                let w = b.active.vm;
                &&& b.active.id == id && w.frame.pc == 175
                &&& w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
                &&& b.callers == a.callers && b.heaps == a.heaps
                &&& w.fuel + self.charge(0) + 1 == v.fuel
                &&& w.stack == v.stack.push(self.returned.active.slots[8])
            }),
    {
        assert(self.visits.len() > 0);
        self.suffix(fs,id,neg,slots,hard,count,0);
        let a = self.returned.active;
        assert(fs[id as int].code@[174].kind == Kind::Local(Local::Get(8)));
        assert(self.exit.active.vm.stack == a.vm.stack.push(a.slots[8]));
    }
}

impl FinalScan {
    // Combine the successful scans. This does not assume that a child has
    // returned the mathematically correct flags for its input pair.
    #[verifier::spinoff_prover]
    pub proof fn composed(self,fs:Seq<Function>,board:usize,id:usize,guard:usize,
        neg:usize,used:usize,slots:usize,hard:usize,prefix:TrialStart,select:ClockSelect,
        scan:ProperScan)
        requires select_clock_code(fs,board,id,guard,neg),select.trial_steps(fs,board,id),
            select.start().active.vm.frame.pc == 47,select.start().active.slots.len() == 15,
            select.start().active.slots[11].value < 28,select.entered == prefix.start(),
            select.start().active.slots[11].value == crate::native_k5::divisions(
                select.start().active.slots[0].value,select.start().active.slots[1].value),
            trial_start_code(fs,id,neg),prefix.steps(fs,id,neg),
            final_scan_code(fs,id,neg,used),self.steps(fs,id,neg,used),self.start() == prefix.end(),
            proper_scan_code(fs,id,neg),trial_dispatch_code(fs,id,slots,hard),
            if self.returns {self.exit == select.exit} else {
                scan.steps(fs,id,neg,slots,hard) && scan.start() == self.exit && scan.exit == select.exit
            },
        ensures ({
            let l = select.start().active.slots;
            let x = l[0].value;
            let y = l[1].value;
            let count = l[11].value;
            let r = last_trials(x,y,trial_start_mask(x,y,count),count < 4);
            &&& self.returns == r.2
            &&& select.trial_cost() == 14 + trial_start_cost(x,y,count) + r.1
                + if r.2 {0int} else {scan.charge(0)+1}
            &&& if r.2 {select.trial_mask() == 65280} else {
                &&& scan.outcome(0) && scan.start() == self.exit
                &&& scan.start().active.slots[0] == l[0] && scan.start().active.slots[1] == l[1]
                &&& scan.start().active.slots[8].value == r.0
                &&& select.trial_mask() == scan.returned.active.slots[8].value
                &&& forall |j:int| 0 <= j < scan.rounds.len() ==>
                    #[trigger] scan.aligned(j,slots,hard,count)
            }
        }),
    {
        self.selected(fs,board,id,guard,neg,used,prefix,select);
        if !self.returns {
            scan.finish(fs,id,neg,slots,hard,select.start().active.slots[11].value);
        }
    }
}

// Read the subtraction columns directly, independently of the optimized
// dispatch, lookup tables and the point where the VM stops scanning.
pub open spec fn trial_seen(a:u64,b:u64,k:u64,slot:u64) -> bool {
    exists |j:u64| j < 64 && #[trigger] crate::division_proof::trial_column(
        crate::division_proof::trial_word(a,b,k),b,j) == slot
}

pub open spec fn pair_seen(a:u64,b:u64,slot:u64) -> bool {
    exists |k:u64| k < 64 && #[trigger] trial_seen(a,b,k,slot)
}

pub open spec fn chain_seen(a:u64,b:u64,slot:u64) -> bool
    decreases b,
{
    b != 0 && (pair_seen(a,b,slot) || chain_seen(b,(a%b) as u64,slot))
}

pub open spec fn slot_set(mask:u64,slot:u64) -> bool {
    mask & (1u64 << slot) != 0
}

proof fn full_slot(slot:u64)
    requires 8 <= slot < 16,
    ensures slot_set(65280,slot),
{
    assert(65280u64 & (1u64 << slot) != 0) by(bit_vector) requires 8 <= slot < 16;
}

pub proof fn pair_seen_exact(a:u64,b:u64,sel:u64,slot:u64)
    requires b > 0,8 <= slot < 16,
    ensures slot_set(crate::division_proof::trial_board(sel,a,b,64),slot)
        == (slot_set(sel,slot) || pair_seen(a,b,slot)),
{
    use crate::division_proof::{division_trial_slots,trial_column,trial_word};
    division_trial_slots(30,a,b,0,sel,slot);
    if pair_seen(a,b,slot) {
        let k = choose |k:u64| k < 64 && #[trigger] trial_seen(a,b,k,slot);
        let j = choose |j:u64| j < 64 && #[trigger] trial_column(trial_word(a,b,k),b,j) == slot;
        assert(trial_column(trial_word(a,b,k),b,j) == slot);
    } else if exists |k:u64,j:u64| k < 64 && j < 64 &&
        #[trigger] trial_column(trial_word(a,b,k),b,j) == slot {
        let (k,j) = choose |k:u64,j:u64| k < 64 && j < 64 &&
            #[trigger] trial_column(trial_word(a,b,k),b,j) == slot;
        assert(trial_seen(a,b,k,slot));
    }
}

// The last trial (k=0) for every pair in the remaining Euclidean chain.
pub open spec fn last_seen(a:u64,b:u64,slot:u64) -> bool
    decreases b,
{
    b != 0 && (trial_seen(a,b,0,slot) || last_seen(b,(a%b) as u64,slot))
}

// The first pass can only add real columns. Even a saturated first pass
// must provide a witness for every bit not present in its original seed.
#[verifier::spinoff_prover]
proof fn last_trials_sound(a:u64,b:u64,sel:u64,short:bool,slot:u64)
    requires 8 <= slot < 16,
    ensures ({
        let v = last_trials(a,b,sel,short);
        &&& slot_set(sel,slot) ==> slot_set(v.0,slot)
        &&& slot_set(v.0,slot) ==> slot_set(sel,slot) || chain_seen(a,b,slot)
        &&& (short || slot == 12 || slot == 13 || slot == 15) && last_seen(a,b,slot)
            ==> slot_set(v.0,slot)
        &&& v.2 ==> v.0 == 65280
    }),
    decreases b,
{
    if b != 0 {
        clock_final_exact(sel,a,b,short,slot);
        let out = clock_final_bits(sel,a,b,short);
        if slot_set(out,slot) && !slot_set(sel,slot) {
            assert(trial_seen(a,b,0,slot));
            assert(pair_seen(a,b,slot));
        }
        if out != 65280 { last_trials_sound(b,(a%b) as u64,out,short,slot); }
        else { full_slot(slot); }
    }
}

impl TrialDispatch {
    // This condition is established by the first pass and propagated by
    // read_slot. The child need not scan k=0 again on the short path.
    pub open spec fn prefix_contract(self,slot:u64,count:u64) -> bool {
        let e = self.entered.active.slots;
        let recorded = count < 4 || slot == 12 || slot == 13 || slot == 15;
        (recorded && trial_seen(e[1].value,e[2].value,0,slot) ==> slot_set(e[0].value,slot))
            ==> self.covers(slot)
    }

    pub open spec fn covers(self,slot:u64) -> bool {
        let e = self.entered.active.slots;
        let out = self.exit.active.vm.stack.last().value;
        slot_set(out,slot) == (slot_set(e[0].value,slot) || pair_seen(e[1].value,e[2].value,slot))
    }
}

impl ProperScan {
    #[verifier::spinoff_prover]
    proof fn read_slot(self,i:int,slot:u64,slots:usize,hard:usize,count:u64)
        requires 8 <= slot < 16,0 <= i < self.visits.len(),self.outcome(0),
            ({
                let l = self.visits[i].head.active.slots;
                (count < 4 || slot == 12 || slot == 13 || slot == 15)
                    && last_seen(l[0].value,l[1].value,slot) ==> slot_set(l[8].value,slot)
            }),
            forall |j:int| i <= j < self.rounds.len() ==> #[trigger] self.aligned(j,slots,hard,count),
            forall |j:int| i <= j < self.rounds.len() ==> (#[trigger] self.rounds[j]).prefix_contract(slot,count),
        ensures ({
            let l = self.visits[i].head.active.slots;
            slot_set(self.returned.active.slots[8].value,slot)
                == (slot_set(l[8].value,slot) || chain_seen(l[0].value,l[1].value,slot))
        }),
        decreases self.visits.len()-i,
    {
        let n = self.rounds.len() as int;
        let l = self.visits[i].head.active.slots;
        if i == n {
            assert(l[1].value == 0);
        } else {
            let r = self.rounds[i];
            assert(self.aligned(i,slots,hard,count));
            assert(l[1].value > 0);
            assert(r.prefix_contract(slot,count));
            assert(r.covers(slot));
            if self.full && i+1 == n {
                full_slot(slot);
            } else {
                let t = self.visits[i+1].head.active.slots;
                assert(t[1].value == l[0].value % l[1].value);
                assert(slot_set(l[8].value,slot) ==> slot_set(t[8].value,slot));
                self.read_slot(i+1,slot,slots,hard,count);
            }
        }
    }
}

impl FinalScan {
    // Only the two long-chain presets still need separate witnesses.
    // As in composed, the child calls require successful execution traces.
    #[verifier::spinoff_prover]
    pub proof fn exact_slot(self,fs:Seq<Function>,board:usize,id:usize,guard:usize,
        neg:usize,used:usize,slots:usize,hard:usize,prefix:TrialStart,select:ClockSelect,
        scan:ProperScan,slot:u64)
        requires 8 <= slot < 16, select_clock_code(fs,board,id,guard,neg),select.trial_steps(fs,board,id),
            select.start().active.vm.frame.pc == 47,select.start().active.slots.len() == 15,
            select.start().active.slots[11].value < 28,select.entered == prefix.start(),
            select.start().active.slots[11].value == crate::native_k5::divisions(
                select.start().active.slots[0].value,select.start().active.slots[1].value),
            trial_start_code(fs,id,neg),prefix.steps(fs,id,neg),
            final_scan_code(fs,id,neg,used),self.steps(fs,id,neg,used),self.start() == prefix.end(),
            proper_scan_code(fs,id,neg),trial_dispatch_code(fs,id,slots,hard),
            if self.returns {self.exit == select.exit} else {
                scan.steps(fs,id,neg,slots,hard) && scan.start() == self.exit && scan.exit == select.exit
            },
            slots_run_code(fs,slots,neg),slots_power_code(fs,slots,neg),
            !self.returns ==> forall |j:int| 0 <= j < scan.rounds.len() ==> {
                let r = #[trigger] scan.rounds[j];
                let count = select.start().active.slots[11].value;
                let b = r.entered.active.slots[2].value;
                if count < 4 && b == 3 {
                    exists |t:SlotsThreeTrace| #[trigger] t.steps(r,fs,slots,neg)
                } else if count < 4 && b == b & 0u64.wrapping_sub(b) {
                    exists |t:SlotsPowerTrace| #[trigger] t.steps(r,fs,slots,neg)
                } else { r.prefix_contract(slot,count) }
            },
        ensures ({
            let l = select.start().active.slots;
            let x = l[0].value;
            let y = l[1].value;
            let count = l[11].value;
            slot_set(select.trial_mask(),slot) ==
                (chain_seen(x,y,slot) || (count >= 19 && slot == 12) || (count >= 22 && slot == 15))
        }),
    {
        self.composed(fs,board,id,guard,neg,used,slots,hard,prefix,select,scan);
        let l = select.start().active.slots;
        let x = l[0].value;
        let y = l[1].value;
        let count = l[11].value;
        let sel = trial_start_mask(x,y,count);
        trial_preset_exact(x,y,count,slot);
        last_trials_sound(x,y,sel,count < 4,slot);
        if self.returns {
            full_slot(slot);
        } else {
            assert(scan.visits.len() > 0);
            assert forall |j:int| 0 <= j < scan.rounds.len() implies
                (#[trigger] scan.rounds[j]).prefix_contract(slot,count) by {
                let r = scan.rounds[j];
                assert(scan.aligned(j,slots,hard,count));
                let b = r.entered.active.slots[2].value;
                if count < 4 && b == 3 {
                    let trace = choose |t:SlotsThreeTrace| #[trigger] t.steps(r,fs,slots,neg);
                    assert(r.steps(fs,id,slots,hard));
                    r.three(fs,id,slots,hard,neg,trace,slot);
                } else if count < 4 && b == b & 0u64.wrapping_sub(b) {
                    let trace = choose |t:SlotsPowerTrace| #[trigger] t.steps(r,fs,slots,neg);
                    assert(r.steps(fs,id,slots,hard));
                    r.power(fs,id,slots,hard,neg,trace,slot);
                }
            }
            scan.read_slot(0,slot,slots,hard,count);
        }
    }
}

// The table loop stops before zero. The epilogue supplies that column
// exactly when at least one of the 63 proper prefixes is zero.
proof fn three_column(a:u64,k:u64,slot:u64)
    requires k < 64, 8 <= slot < 16,
    ensures slot_set(slots_three_mask(a >> k),slot) == trial_seen(a,3,k,slot),
{
    use crate::division_proof::{trial_exact,trial_word};
    let p = a >> k;
    slots_three_lookup(p);
    trial_exact(a,3,k);
    trial_exact(p,3,0);
    assert(p >> 0u64 == p) by(bit_vector);
    assert(trial_word(a,3,k) == trial_word(p,3,0));
    assert(trial_word(a,3,k) == p%6);
    clock_final_exact(0,p,3,true,slot);
    assert(slots_three_mask(p) == clock_final_bits(0,p,3,true));
    assert(0u64 & (1u64 << slot) == 0) by(bit_vector);
}

pub open spec fn three_zero(a:u64) -> u64 {
    if a >> 63u64 == 0 {3584} else {0}
}

proof fn three_nonzero(sel:u64,a:u64,k:u64,slot:u64)
    requires 1 <= k < 64, 8 <= slot < 16,
    ensures ({
        let p = a >> k;
        let v = slots_three_scan(sel,p);
        &&& slot_set(v.0,slot) == (slot_set(sel,slot) || exists |j:u64| k <= j < 64
            && a >> j != 0 && #[trigger] trial_seen(a,3,j,slot))
        &&& 10 <= v.1 <= 10+44*(64-k)
    }),
    decreases 64-k,
{
    let p = a >> k;
    slots_three_step(sel,p);
    if p == 0 {
        assert forall |j:u64| k <= j < 64 implies a >> j == 0 by {
            assert(a >> j == 0) by(bit_vector) requires k <= j < 64, a >> k == 0;
        }
    } else {
        three_column(a,k,slot);
        let m = slots_three_mask(p);
        let next = sel | m;
        assert(((sel | m) & (1u64 << slot) != 0)
            == (sel & (1u64 << slot) != 0 || m & (1u64 << slot) != 0)) by(bit_vector);
        let r = slots_three_scan(next,p >> 1);
        if k == 63 {
            assert(p >> 1u64 == 0) by(bit_vector) requires p == a >> 63u64;
            slots_three_step(next,0);
        } else {
            assert(p >> 1u64 == a >> ((k+1) as u64)) by(bit_vector)
                requires p == a >> k,k < 63;
            three_nonzero(next,a,(k+1) as u64,slot);
        }
        if slot_set(r.0,slot) && !slot_set(next,slot) {
            assert(k < 63);
            let j = choose |j:u64| (k+1) as u64 <= j < 64 &&
                a >> j != 0 && #[trigger] trial_seen(a,3,j,slot);
            assert(k <= j && trial_seen(a,3,j,slot));
        } else if !slot_set(r.0,slot) {
            assert forall |j:u64| k <= j < 64 && a >> j != 0 implies
                !(#[trigger] trial_seen(a,3,j,slot)) by {
                if j > k { assert((k+1) as u64 <= j); }
            }
        }
    }
}

pub proof fn slots_three_exact(sel:u64,a:u64,slot:u64)
    requires 8 <= slot < 16,
    ensures ({
        let r = slots_three_scan(sel,a >> 1);
        &&& slot_set(r.0 | three_zero(a),slot) == (slot_set(sel,slot)
            || exists |j:u64| 1 <= j < 64 && #[trigger] trial_seen(a,3,j,slot))
        &&& 10 <= r.1 <= 2782
    }),
{
    three_nonzero(sel,a,1,slot);
    let m = slots_three_scan(sel,a >> 1).0;
    let z = three_zero(a);
    assert(((m | z) & (1u64 << slot) != 0)
        == (m & (1u64 << slot) != 0 || z & (1u64 << slot) != 0)) by(bit_vector);
    assert(slots_three_mask(0) == 3584) by(compute_only);
    if a >> 63u64 == 0 {
        three_column(a,63,slot);
        assert(slot_set(z,slot) == trial_seen(a,3,63,slot));
    } else {
        assert(0u64 & (1u64 << slot) == 0) by(bit_vector);
    }
    if !slot_set(m | z,slot) {
        assert forall |j:u64| 1 <= j < 64 implies !(#[trigger] trial_seen(a,3,j,slot)) by {
            if a >> j == 0 {
                assert(a >> 63u64 == 0) by(bit_vector) requires j < 64, a >> j == 0;
                three_column(a,j,slot);
            }
        }
    } else if slot_set(m,slot) && !slot_set(sel,slot) {
        let j = choose |j:u64| 1 <= j < 64 && a >> j != 0 && #[trigger] trial_seen(a,3,j,slot);
        assert(trial_seen(a,3,j,slot));
    }
}

pub struct SlotsThreeReturn {
    pub code: SumPart,
    pub test: NegCall,
}

impl SlotsThreeReturn {
    pub open spec fn start(self) -> RowPoint { self.code.at[90] }
    pub open spec fn end(self) -> RowPoint { self.code.at[101] }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let x = self.code;
        let z = x.at;
        let take = z[94].active.vm.stack.last().value != 0;
        &&& z.len() > 101 && x.steps(fs,id,90,93)
        &&& self.test.caller == z[93] && self.test.steps(fs,neg) && self.test.next == z[94]
        &&& string_dispatch(fs,id,z[94],z[if take {95int} else {100int}])
        &&& take ==> (x.steps(fs,id,95,99) && string_dispatch(fs,id,z[99],z[100]))
        &&& string_local(fs,id,z[100],z[101])
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize)
        requires slots_three_return_code(fs,id,neg), self.steps(fs,id,neg),
            self.start().active.vm.frame.pc == 90, self.start().active.slots.len() == 19,
        ensures ({
            let a = self.start();
            let b = self.end();
            let v = a.active.vm;
            let w = b.active.vm;
            let l = a.active.slots;
            &&& a.active.id == id && b.active.id == id
            &&& a.heaps == b.heaps && a.callers == b.callers
            &&& w.frame.pc == 101 && w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
            &&& w.stack == v.stack.push(w.stack.last())
            &&& w.stack.last().value == l[0].value | three_zero(l[1].value)
            &&& w.fuel + 15 + (if l[1].value >> 63u64 == 0 {7int} else {0int}) == v.fuel
        }),
    {
        reveal(SlotsThreeReturn::steps);
        let x = self.code;
        let z = x.at;
        let s = z[90].active.vm.stack;
        let l = z[90].active.slots;
        x.execute(fs,id,90,Kind::Local(Local::Get(1)));
        x.execute(fs,id,91,Kind::Local(Local::Push(63)));
        x.execute(fs,id,92,Kind::Op(6));
        self.test.advance(fs,neg);
        assert(ext_equal(z[93].active.vm.stack.take(s.len() as int),s));
        assert(ext_equal(z[94].active.vm.stack.drop_last(),s));
        if l[1].value >> 63u64 == 0 {
            x.execute(fs,id,95,Kind::Local(Local::Get(0)));
            x.execute(fs,id,96,Kind::Local(Local::Push(3584)));
            x.execute(fs,id,97,Kind::Op(8));
            x.execute(fs,id,98,Kind::Local(Local::Set(0)));
            assert(ext_equal(z[99].active.vm.stack,s));
        } else {
            let v = l[0].value;
            assert(v | 0u64 == v) by(bit_vector);
        }
    }
}

pub struct SlotsThreeTrace {
    pub entry: SlotsThreeStart,
    pub body: SlotsThreeLoop,
    pub run: SlotsRun,
    pub ret: SlotsThreeReturn,
}

impl SlotsThreeTrace {
    pub open spec fn steps(self,r:TrialDispatch,fs:Seq<Function>,slots:usize,neg:usize) -> bool {
        let e = self.entry;
        &&& e.steps(fs,slots) && self.ret.steps(fs,slots,neg)
        &&& r.entered == e.start() && r.exit == self.ret.end()
        &&& if slots_three_sparse(r.entered.active.slots[1].value >> 1) {
            &&& self.body.steps(fs,slots,neg) && e.end == self.body.start()
            &&& self.body.end == self.ret.start()
        } else {
            &&& self.run.steps(fs,slots,neg) && e.end == self.run.start()
            &&& self.run.end() == self.ret.start()
        }
    }
}

impl TrialDispatch {
    #[verifier::spinoff_prover]
    pub proof fn three(self,fs:Seq<Function>,id:usize,slots:usize,hard:usize,neg:usize,
        trace:SlotsThreeTrace,slot:u64)
        requires trial_dispatch_code(fs,id,slots,hard),self.steps(fs,id,slots,hard),
            self.start().active.vm.frame.pc == 138,self.start().active.slots.len() == 14,
            self.start().active.slots[2].value < 4,self.start().active.slots[1].value == 3,
            slots_run_code(fs,slots,neg),trace.steps(self,fs,slots,neg),8 <= slot < 16,
        ensures ({
            let l = self.start().active.slots;
            let sel = l[8].value;
            let a = l[0].value;
            let p = a >> 1;
            let ticks = if slots_three_sparse(p) {44int*trace.body.rounds.len()+10} else {run_ticks(p)};
            &&& slot_set(self.end().active.slots[8].value,slot) == (slot_set(sel,slot)
                || exists |j:u64| 1 <= j < 64 && #[trigger] trial_seen(a,3,j,slot))
            &&& self.prefix_contract(slot,l[2].value)
            &&& self.cost() == 23+38+ticks+15+(if a >> 63u64 == 0 {7int} else {0int})
            &&& !slots_three_sparse(p) ==> self.cost() <= 148
            &&& self.cost() <= 2865
        }),
    {
        self.advance(fs,id,slots,hard);
        let entry = trace.entry;
        if slots_three_sparse(self.entered.active.slots[1].value >> 1) {
            trace.body.from_entry(fs,slots,neg,self.code.at[146],entry);
        } else {
            entry.advance(fs,slots,neg,self.code.at[146]);
            trace.run.advance(fs,slots,neg);
        }
        trace.ret.advance(fs,slots,neg);
        let l = self.start().active.slots;
        let a = l[0].value;
        let sel = l[8].value;
        slots_three_exact(sel,a,slot);
        if pair_seen(a,3,slot) {
            let k = choose |k:u64| k < 64 && #[trigger] trial_seen(a,3,k,slot);
            if k != 0 {
                assert(exists |j:u64| 1 <= j < 64 && #[trigger] trial_seen(a,3,j,slot));
            }
        } else if exists |j:u64| 1 <= j < 64 && #[trigger] trial_seen(a,3,j,slot) {
            let j = choose |j:u64| 1 <= j < 64 && #[trigger] trial_seen(a,3,j,slot);
            assert(pair_seen(a,3,slot));
        }
    }
}

pub open spec fn slots_three_run(sel:u64,p:u64) -> u64 {
    let c = p & 0u64.wrapping_sub(p);
    let a = if p != 0 { sel | 17920u64 } else { sel };
    let b = if p != c { a | 16640u64 } else { a };
    if 1 < c {
        if p%6 != 0 {
            let d = b | 34304u64;
            if 2 < c { d | 11520u64 } else { d }
        } else { b | 3584u64 }
    } else { b }
}

// A positive odd run is 1 or 3 mod 6. Shifting it left once
// gives residue 0 or 2. Both facts propagate when dropping one bit.
pub proof fn slots_three_run_exact(sel:u64,p:u64)
    requires !slots_three_sparse(p),
    ensures slots_three_run(sel,p) == slots_three_scan(sel,p).0,
        p%2 == 1 ==> p%6 == 1 || p%6 == 3,
        p%4 == 2 ==> p%6 == 0 || p%6 == 2,
    decreases p,
{
    if p == 0 {
        assert(0u64 & 0u64.wrapping_sub(0) == 0) by (bit_vector);
        return;
    }
    let q = p >> 1;
    assert((p/2) as u64 == q) by (bit_vector) requires q == p >> 1;
    assert(!slots_three_sparse(q) && (p%2 == 1 && p > 1 ==> q%2 == 1)) by (bit_vector)
        requires !slots_three_sparse(p),q == p >> 1;
    let x = sel | slots_three_mask(p);
    slots_three_run_exact(x,q);
    slots_three_step(sel,p);
    assert(p%6 == (2*(q%6)+p%2)%6);
    assert(p%2 == 1 ==> p%6 == 1 || p%6 == 3);
    assert(p%4 == 2 ==> p%6 == 0 || p%6 == 2);
    assert(slots_three_run(sel,p) == slots_three_run(sel | slots_three_mask(p),q)) by (bit_vector)
        requires p > 0, q == p >> 1, !slots_three_sparse(p),
            p%2 == 1 ==> p%6 == 1 || p%6 == 3,
            q%2 == 1 ==> q%6 == 1 || q%6 == 3,
            q%4 == 2 ==> q%6 == 0 || q%6 == 2,
            p%6 == (2*(q%6)+p%2)%6;
}

pub open spec fn run_middle_ticks(p:u64,c:u64) -> int {
    if c <= 1 { 0 } else if p%6 == 0 { 14 } else if c > 2 { 28 } else { 21 }
}

pub open spec fn run_ticks(p:u64) -> int {
    let c = p & 0u64.wrapping_sub(p);
    23 + (if p != 0 {7int} else {0int}) + (if p != c {7int} else {0int})
       + run_middle_ticks(p,c)
}

pub struct SlotsRun {
    pub code: SumPart,
    pub test: NegCall,
}

impl SlotsRun {
    pub open spec fn start(self) -> RowPoint { self.code.at[44] }
    pub open spec fn end(self) -> RowPoint { self.code.at[90] }

    spec fn store_steps(self,fs:Seq<Function>,id:usize,i:int) -> bool {
        let x = self.code;
        x.steps(fs,id,i,i+4) && string_dispatch(fs,id,x.at[i+4],x.at[i+5])
    }

    spec fn offset_steps(self,fs:Seq<Function>,id:usize) -> bool {
        let x = self.code;
        let z = x.at;
        &&& z.len() > 90 && x.steps(fs,id,65,68) && x.trial_start_if(fs,id,68,83)
        &&& if x.trial_start_taken(68) {
            &&& x.steps(fs,id,69,76) && x.trial_start_if(fs,id,76,82)
            &&& x.trial_start_taken(76) ==> self.store_steps(fs,id,77)
            &&& string_dispatch(fs,id,z[82],z[88])
        } else { self.store_steps(fs,id,83) }
        &&& string_dispatch(fs,id,z[88],z[89])
    }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let x = self.code;
        let z = x.at;
        &&& z.len() > 90 && x.steps(fs,id,44,45) && x.trial_start_if(fs,id,45,51)
        &&& x.trial_start_taken(45) ==> self.store_steps(fs,id,46)
        &&& x.steps(fs,id,51,54) && self.test.caller == z[54] && self.test.next == z[55]
        &&& self.test.steps(fs,neg) && x.trial_start_if(fs,id,55,61)
        &&& x.trial_start_taken(55) ==> self.store_steps(fs,id,56)
        &&& x.steps(fs,id,61,64) && x.trial_start_if(fs,id,64,89)
        &&& x.trial_start_taken(64) ==> self.offset_steps(fs,id)
        &&& string_dispatch(fs,id,z[89],z[90])
    }

    proof fn op(self,fs:Seq<Function>,id:usize,neg:usize,i:int)
        requires slots_run_code(fs,id,neg),44 <= i < 90,i != 54,
            self.code.edge(fs,id,i),self.code.at[i].active.vm.frame.pc == i,
        ensures self.code.executed(fs,id,i,SLOTS_RUN@[i-44]),
    {
        assert(fs[id as int].code@[i].kind == SLOTS_RUN@[i-44]);
        self.code.execute(fs,id,i,SLOTS_RUN@[i-44]);
    }

    #[verifier::spinoff_prover]
    proof fn store(self,fs:Seq<Function>,id:usize,neg:usize,i:int,v:u64)
        requires slots_run_code(fs,id,neg),self.store_steps(fs,id,i),
            (i == 46 && v == 17920) || (i == 56 && v == 16640)
                || (i == 77 && v == 11520) || (i == 83 && v == 3584),
            self.code.at[i].active.vm.frame.pc == i,self.code.at[i].active.slots.len() == 19,
        ensures ({
            let a = self.code.at[i];
            let b = self.code.at[i+5];
            let l = a.active.slots;
            let m = b.active.slots;
            &&& sum_frame(a,b,i+5,7) && a.heaps == b.heaps
            &&& m == l.update(0,m[0]) && m[0].value == l[0].value | v
        }),
    {
        let z = self.code.at;
        self.op(fs,id,neg,i);
        self.op(fs,id,neg,i+1);
        self.op(fs,id,neg,i+2);
        self.op(fs,id,neg,i+3);
        assert(SLOTS_RUN@[i-44] == Kind::Local(Local::Get(0)));
        assert(SLOTS_RUN@[i+1-44] == Kind::Local(Local::Push(v)));
        assert(SLOTS_RUN@[i+2-44] == Kind::Op(8));
        assert(SLOTS_RUN@[i+3-44] == Kind::Local(Local::Set(0)));
        assert(fs[id as int].code@[i+4].kind == Kind::End(None));
        assert(ext_equal(z[i+4].active.vm.stack,z[i].active.vm.stack));
    }

    #[verifier::spinoff_prover]
    proof fn offset(self,fs:Seq<Function>,id:usize,neg:usize)
        requires slots_run_code(fs,id,neg),self.offset_steps(fs,id),
            self.code.at[65].active.vm.frame.pc == 65, self.code.at[65].active.slots.len() == 19,
            self.code.at[65].active.slots[7].value > 1,
        ensures ({
            let a = self.code.at[65];
            let b = self.code.at[89];
            let l = a.active.slots;
            let m = b.active.slots;
            let p = l[13].value;
            let c = l[7].value;
            let v = l[0].value;
            &&& sum_frame(a,b,89,run_middle_ticks(p,c)) && a.heaps == b.heaps
            &&& m == l.update(0,m[0])
            &&& m[0].value == if p%6 == 0 {v | 3584u64} else if c > 2 {
                (v | 34304u64) | 11520u64
            } else {v | 34304u64}
        }),
    {
        let z = self.code.at;
        let s = z[65].active.vm.stack;
        let l = z[65].active.slots;
        let c = fs[id as int].code@;
        self.op(fs,id,neg,65);
        self.op(fs,id,neg,66);
        self.op(fs,id,neg,67);
        assert(c[68].kind == Kind::If(83));
        assert(ext_equal(z[68].active.vm.stack.drop_last(),s));
        if l[13].value%6 != 0 {
            self.op(fs,id,neg,69);
            self.op(fs,id,neg,70);
            self.op(fs,id,neg,71);
            self.op(fs,id,neg,72);
            assert(ext_equal(z[73].active.vm.stack,s));
            self.op(fs,id,neg,73);
            self.op(fs,id,neg,74);
            self.op(fs,id,neg,75);
            assert(c[76].kind == Kind::If(82));
            assert(ext_equal(z[76].active.vm.stack.drop_last(),s));
            if l[7].value > 2 { self.store(fs,id,neg,77,11520); }
            assert(c[82].kind == Kind::Else(88));
        } else {
            self.store(fs,id,neg,83,3584);
        }
        assert(c[88].kind == Kind::End(None));
        let m = z[89].active.slots;
        assert(ext_equal(m,l.update(0,m[0])));
    }

    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize)
        requires slots_run_code(fs,id,neg), self.steps(fs,id,neg),
            self.start().active.vm.frame.pc == 44,self.start().active.slots.len() == 19,
            ({
                let l = self.start().active.slots;
                let p = l[13].value;
                !slots_three_sparse(p) && l[7].value == p & 0u64.wrapping_sub(p)
            }),
        ensures ({
            let a = self.start();
            let b = self.end();
            let l = a.active.slots;
            let m = b.active.slots;
            let p = l[13].value;
            &&& sum_frame(a,b,90,run_ticks(p)) && a.heaps == b.heaps
            &&& m == l.update(0,m[0]) && m[0].value == slots_three_scan(l[0].value,p).0
            &&& 23 <= run_ticks(p) <= 65
        }),
    {
        reveal(SlotsRun::steps);
        let z = self.code.at;
        let s = z[44].active.vm.stack;
        let l = z[44].active.slots;
        let p = l[13].value;
        let c = fs[id as int].code@;
        self.op(fs,id,neg,44);
        assert(c[45].kind == Kind::If(51));
        assert(ext_equal(z[45].active.vm.stack.drop_last(),s));
        if p != 0 { self.store(fs,id,neg,46,17920); }
        self.op(fs,id,neg,51);
        self.op(fs,id,neg,52);
        self.op(fs,id,neg,53);
        self.test.advance(fs,neg);
        assert(ext_equal(z[54].active.vm.stack.take(s.len() as int),s));
        assert(ext_equal(z[55].active.vm.stack.drop_last(),s));
        assert(c[55].kind == Kind::If(61));
        if p != l[7].value { self.store(fs,id,neg,56,16640); }
        self.op(fs,id,neg,61);
        self.op(fs,id,neg,62);
        self.op(fs,id,neg,63);
        assert(ext_equal(z[64].active.vm.stack.drop_last(),s));
        assert(c[64].kind == Kind::If(89));
        if 1 < l[7].value { self.offset(fs,id,neg); }
        assert(c[89].kind == Kind::End(None));
        let m = z[90].active.slots;
        assert(ext_equal(m,l.update(0,m[0])));
        assert(m[0].value == slots_three_run(l[0].value,p));
        slots_three_run_exact(l[0].value,p);
    }
}

pub open spec fn slots_power(sel:u64,a:u64,b:u64) -> u64 {
    let p = a >> 1;
    let low = b & 0u64.wrapping_sub(b);
    if low == 1 {
        let s = if p != 0 { sel | 16640u64 } else { sel };
        if a != u64::MAX { s | 1536u64 } else { s }
    } else {
        let s = sel | 1024u64;
        let t = if p != 0 { s | 4096u64 } else { s };
        let u = if low != 2 || a != u64::MAX { t | 256u64 } else { t };
        let v = if p >= low { u | 16640u64 } else { u };
        if low >> 63 == 0 { v | 512u64 } else { v }
    }
}

// For a one-bit divisor the remainder consists of exactly the lower bits.
proof fn slots_power_low(x:u64,b:u64)
    requires b > 0, b == b & 0u64.wrapping_sub(b),
    ensures (x%b) as u64 == x & b.wrapping_sub(1),
    decreases b,
{
    if b == 1 {
        assert(x & 1u64.wrapping_sub(1) == 0) by(bit_vector);
    } else {
        let d = b >> 1;
        let h = x >> 1;
        assert(d > 0 && d < b && d == d & 0u64.wrapping_sub(d)
            && 2u128 * d as u128 == b as u128) by(bit_vector)
            requires b > 1, b == b & 0u64.wrapping_sub(b), d == b >> 1;
        slots_power_low(h,d);
        let r = (h%d) as u64;
        let q = h as int / d as int;
        let t = x & b.wrapping_sub(1);
        assert(t < b && x as u128 == 2u128 * h as u128 + (x&1u64) as u128
            && t as u128 == 2u128 * r as u128 + (x&1u64) as u128) by(bit_vector)
            requires b > 1, b == b & 0u64.wrapping_sub(b), d == b >> 1, h == x >> 1,
                r == h & d.wrapping_sub(1), t == x & b.wrapping_sub(1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(h as int,d as int);
        assert(q * (b as int) == 2 * (d as int * q)) by(nonlinear_arith)
            requires b as int == 2 * (d as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x as int,b as int,q,t as int);
    }
}

// A shift witnessing a one at b exists exactly when x reaches b.
proof fn slots_power_find(x:u64,b:u64) -> (k:u64)
    requires b > 0, b == b & 0u64.wrapping_sub(b), x >= b,
    ensures k < 64, (x >> k) & b != 0,
    decreases x,
{
    let z = x >> 1;
    if z < b {
        assert((x >> 0u64) & b != 0) by(bit_vector)
            requires b > 0,b == b & 0u64.wrapping_sub(b),x >= b,x >> 1 < b;
        0
    } else {
        assert(z < x) by(bit_vector) requires z == x >> 1,x > 0;
        let r = slots_power_find(z,b);
        assert(r < 63 && (x >> r.wrapping_add(1)) == z >> r) by(bit_vector)
            requires r < 64,z == x >> 1,(z >> r) & b != 0;
        assert(r.wrapping_add(1) == (r+1) as u64) by(bit_vector);
        (r+1) as u64
    }
}

// At b the incoming borrow is zero. Above b a borrow persists only
// when the trial lacks that bit. Digits below b pass through unchanged.
spec fn slots_power_hit(x:u64,b:u64,slot:u64) -> bool {
    let below = b.wrapping_sub(1);
    let take = x & b != 0;
    let higher = b >> 63 == 0;
    if slot == 8 { x & below != below || (take && higher) }
    else if slot == 9 { !take && higher }
    else if slot == 10 { !take }
    else if slot == 12 { x & below != 0 }
    else { slot == 14 && take }
}

proof fn slots_power_column(a:u64,b:u64,k:u64,slot:u64)
    requires b > 0, b == b & 0u64.wrapping_sub(b), k < 64, 8 <= slot < 16,
    ensures trial_seen(a,b,k,slot) == slots_power_hit(a >> k,b,slot),
{
    use crate::division_proof::trial_word;
    let x = a >> k;
    let n = trial_word(a,b,k);
    slots_power_low(x >> 1,b);
    assert(x >> 0u64 == x) by(bit_vector);
    assert(n == trial_word(x,b,0));
    assert(n == x & (b | b.wrapping_sub(1))) by(bit_vector)
        requires b > 0, b == b & 0u64.wrapping_sub(b),
            n == ((((x >> 1) & b.wrapping_sub(1)) << 1) | (x & 1));
    clock_final_exact(0,x,b,true,slot);
    assert(0u64 & (1u64 << slot) == 0) by(bit_vector);
    assert(slot_set(used_bits(0,n,b,n.wrapping_sub(b),8),slot) == slots_power_hit(x,b,slot))
        by(bit_vector) requires b > 0, b == b & 0u64.wrapping_sub(b), 8 <= slot < 16,
            n == x & (b | b.wrapping_sub(1));
}

spec fn slots_power_all(a:u64,b:u64,slot:u64) -> bool {
    if b == 1 {
        ((slot == 8 || slot == 14) && a != 0) || ((slot == 9 || slot == 10) && a != u64::MAX)
    } else {
        slot == 8 || slot == 10 || (slot == 9 && b >> 63 == 0)
            || (slot == 12 && a != 0) || (slot == 14 && a >= b)
    }
}

proof fn slots_power_pair(a:u64,b:u64,slot:u64)
    requires b > 0, b == b & 0u64.wrapping_sub(b),8 <= slot < 16,
    ensures pair_seen(a,b,slot) == slots_power_all(a,b,slot),
{
    if pair_seen(a,b,slot) {
        let k = choose |k:u64| k < 64 && #[trigger] trial_seen(a,b,k,slot);
        slots_power_column(a,b,k,slot);
        assert(slots_power_all(a,b,slot)) by(bit_vector)
            requires k < 64,b > 0,b == b & 0u64.wrapping_sub(b),8 <= slot < 16,
                slots_power_hit(a >> k,b,slot);
    } else if slots_power_all(a,b,slot) {
        assert(1u64 & 0u64.wrapping_sub(1) == 1) by(bit_vector);
        let k = if slot == 14 {
            let i = slots_power_find(a,b);
            assert(slots_power_hit(a >> i,b,slot)) by(bit_vector)
                requires slot == 14,(a >> i) & b != 0;
            i
        } else if (b == 1 && slot == 8) || slot == 12 {
            let i = slots_power_find(a,1);
            assert(slots_power_hit(a >> i,b,slot)) by(bit_vector)
                requires (b == 1 && slot == 8) || (b > 1 && slot == 12),
                    b == b & 0u64.wrapping_sub(b),(a >> i) & 1 != 0;
            i
        } else if b == 1 || (slot == 8 && b == 2 && a != u64::MAX) {
            let z = a ^ u64::MAX;
            assert(z >= 1) by(bit_vector) requires z == a ^ u64::MAX,a != u64::MAX;
            let i = slots_power_find(z,1);
            assert(slots_power_hit(a >> i,b,slot)) by(bit_vector)
                requires (b == 1 && (slot == 9 || slot == 10)) || (slot == 8 && b == 2),
                    z == a ^ u64::MAX,(z >> i) & 1 != 0;
            i
        } else if b == 2 && slot == 8 {
            assert(slots_power_hit(a >> 0u64,b,slot)) by(bit_vector)
                requires b == 2,slot == 8,a == u64::MAX;
            0u64
        } else {
            assert(slots_power_hit(a >> 63u64,b,slot)) by(bit_vector)
                requires b > 1,b == b & 0u64.wrapping_sub(b),
                    (slot == 8 && b != 2) || slot == 10 || (slot == 9 && b >> 63 == 0);
            63u64
        };
        slots_power_column(a,b,k,slot);
        assert(trial_seen(a,b,k,slot));
    }
}

pub proof fn slots_power_exact(sel:u64,a:u64,b:u64,slot:u64)
    requires b > 0,b == b & 0u64.wrapping_sub(b),8 <= slot < 16,
        trial_seen(a,b,0,slot) ==> slot_set(sel,slot),
    ensures slot_set(slots_power(sel,a,b),slot) == (slot_set(sel,slot) || pair_seen(a,b,slot)),
{
    slots_power_pair(a,b,slot);
    slots_power_column(a,b,0,slot);
    assert(a >> 0u64 == a) by(bit_vector);
    assert(slot_set(slots_power(sel,a,b),slot) == (slot_set(sel,slot) || slots_power_all(a,b,slot)))
        by(bit_vector) requires b > 0,b == b & 0u64.wrapping_sub(b),8 <= slot < 16,
            slots_power_hit(a,b,slot) ==> slot_set(sel,slot);
}
pub open spec fn power_ticks(a:u64,b:u64) -> int {
    let p = a >> 1;
    41 + (if p != 0 {7int} else {0int}) + if b == 1 {
        16 + (if a != u64::MAX {7int} else {0int})
    } else {
        68 + (if b != 2 || a != u64::MAX {7int} else {0int})
            + (if p >= b {7int} else {0int}) + (if b >> 63 == 0 {7int} else {0int})
    }
}

pub struct SlotsPower {
    pub code: SumPart,
    pub max_one: NegCall,
    pub two: NegCall,
    pub max_many: NegCall,
    pub reaches: NegCall,
    pub high: NegCall,
}

impl SlotsPower {
    pub open spec fn start(self) -> RowPoint { self.code.at[103] }
    pub open spec fn end(self) -> RowPoint { self.code.at[183] }

    spec fn neg_steps(self,fs:Seq<Function>,neg:usize,i:int,n:NegCall) -> bool {
        n.caller == self.code.at[i] && n.steps(fs,neg) && n.next == self.code.at[i+1]
    }

    spec fn or_steps(self,fs:Seq<Function>,id:usize,i:int) -> bool {
        let x = self.code;
        &&& x.trial_start_if(fs,id,i,i+6)
        &&& x.trial_start_taken(i) ==> x.steps(fs,id,i+1,i+5)
            && string_dispatch(fs,id,x.at[i+5],x.at[i+6])
    }

    spec fn one_steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let x = self.code;
        &&& x.steps(fs,id,117,118) && self.or_steps(fs,id,118)
        &&& x.steps(fs,id,124,127) && self.neg_steps(fs,neg,127,self.max_one)
        &&& self.or_steps(fs,id,128) && string_dispatch(fs,id,x.at[134],x.at[182])
    }

    spec fn many_steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let x = self.code;
        &&& x.steps(fs,id,135,140) && self.or_steps(fs,id,140)
        &&& x.steps(fs,id,146,149) && self.neg_steps(fs,neg,149,self.two)
        &&& x.steps(fs,id,150,153) && self.neg_steps(fs,neg,153,self.max_many)
        &&& x.steps(fs,id,154,155) && self.or_steps(fs,id,155)
        &&& x.steps(fs,id,161,164) && self.neg_steps(fs,neg,164,self.reaches)
        &&& self.or_steps(fs,id,165)
        &&& x.steps(fs,id,171,174) && self.neg_steps(fs,neg,174,self.high)
        &&& self.or_steps(fs,id,175) && string_dispatch(fs,id,x.at[181],x.at[182])
    }

    #[verifier::opaque]
    pub closed spec fn steps(self,fs:Seq<Function>,id:usize,neg:usize) -> bool {
        let x = self.code;
        &&& x.at.len() > 183 && x.steps(fs,id,103,112)
        &&& string_dispatch(fs,id,x.at[112],x.at[113])
        &&& x.steps(fs,id,113,116) && x.trial_start_if(fs,id,116,135)
        &&& if x.trial_start_taken(116) { self.one_steps(fs,id,neg) }
            else { self.many_steps(fs,id,neg) }
        &&& string_local(fs,id,x.at[182],x.at[183])
    }

    proof fn op(self,fs:Seq<Function>,id:usize,neg:usize,i:int)
        requires slots_power_code(fs,id,neg),103 <= i < 183,
            i != 127,i != 149,i != 153,i != 164,i != 174,
            self.code.edge(fs,id,i),self.code.at[i].active.vm.frame.pc == i,
        ensures self.code.executed(fs,id,i,SLOTS_POWER@[i-103]),
    {
        assert(fs[id as int].code@[i].kind == SLOTS_POWER@[i-103]);
        self.code.execute(fs,id,i,SLOTS_POWER@[i-103]);
    }


    // Each conditional OR consumes the condition and leaves the previous
    // stack intact. No other local changes, even on a skipped update.
    #[verifier::spinoff_prover]
    proof fn flag(self,fs:Seq<Function>,id:usize,neg:usize,i:int,val:u64)
        requires slots_power_code(fs,id,neg),self.or_steps(fs,id,i),
            (i == 118 && val == 16640) || (i == 128 && val == 1536)
            || (i == 140 && val == 4096) || (i == 155 && val == 256)
            || (i == 165 && val == 16640) || (i == 175 && val == 512),
            self.code.at[i].active.vm.frame.pc == i,self.code.at[i].active.slots.len() == 19,
        ensures ({
            let a = self.code.at[i];
            let b = self.code.at[i+6];
            let v = a.active.vm;
            let w = b.active.vm;
            let take = v.stack.last().value != 0;
            let l = a.active.slots;
            let m = b.active.slots;
            &&& b.active.id == a.active.id && a.callers == b.callers && a.heaps == b.heaps
            &&& w.frame.pc == i+6 && w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
            &&& w.stack == v.stack.drop_last() && w.fuel + (if take {8int} else {1int}) == v.fuel
            &&& m == l.update(0,m[0]) && m[0].value == if take {l[0].value | val} else {l[0].value}
        }),
    {
        let z = self.code.at;
        assert(fs[id as int].code@[i].kind == Kind::If((i+6) as usize));
        if self.code.trial_start_taken(i) {
            self.op(fs,id,neg,i+1);
            self.op(fs,id,neg,i+2);
            self.op(fs,id,neg,i+3);
            self.op(fs,id,neg,i+4);
            assert(SLOTS_POWER@[i+1-103] == Kind::Local(Local::Get(0)));
            assert(SLOTS_POWER@[i+2-103] == Kind::Local(Local::Push(val)));
            assert(SLOTS_POWER@[i+3-103] == Kind::Op(8));
            assert(SLOTS_POWER@[i+4-103] == Kind::Local(Local::Set(0)));
            assert(ext_equal(z[i+5].active.vm.stack,z[i].active.vm.stack.drop_last()));
            assert(fs[id as int].code@[i+5].kind == Kind::End(None));
        }
        let m = z[i+6].active.slots;
        assert(ext_equal(m,z[i].active.slots.update(0,m[0])));
    }

    #[verifier::spinoff_prover]
    proof fn one(self,fs:Seq<Function>,id:usize,neg:usize)
        requires slots_power_code(fs,id,neg), self.one_steps(fs,id,neg),
            self.code.at[117].active.vm.frame.pc == 117,self.code.at[117].active.slots.len() == 19,
        ensures ({
            let a = self.code.at[117];
            let b = self.code.at[182];
            let l = a.active.slots;
            let m = b.active.slots;
            let p = l[13].value;
            let s = if p != 0 {l[0].value | 16640u64} else {l[0].value};
            &&& sum_frame(a,b,182,16 + (if p != 0 {7int} else {0int})
                + (if l[1].value != u64::MAX {7int} else {0int})) && a.heaps == b.heaps
            &&& m == l.update(0,m[0])
            &&& m[0].value == if l[1].value != u64::MAX {s | 1536u64} else {s}
        }),
    {
        let z = self.code.at;
        let s = z[117].active.vm.stack;
        self.op(fs,id,neg,117);
        self.flag(fs,id,neg,118,16640);
        assert(ext_equal(z[124].active.vm.stack,s));
        self.op(fs,id,neg,124);
        self.op(fs,id,neg,125);
        self.op(fs,id,neg,126);
        self.max_one.advance(fs,neg);
        assert(ext_equal(z[127].active.vm.stack.take(s.len() as int),s));
        self.flag(fs,id,neg,128,1536);
        assert(ext_equal(z[134].active.vm.stack,s));
        assert(fs[id as int].code@[134].kind == Kind::Else(182));
        let m = z[182].active.slots;
        assert(ext_equal(m,z[117].active.slots.update(0,m[0])));
    }


    #[verifier::spinoff_prover]
    proof fn many(self,fs:Seq<Function>,id:usize,neg:usize)
        requires slots_power_code(fs,id,neg),self.many_steps(fs,id,neg),
            self.code.at[135].active.vm.frame.pc == 135,self.code.at[135].active.slots.len() == 19,
        ensures ({
            let a = self.code.at[135];
            let b = self.code.at[182];
            let l = a.active.slots;
            let m = b.active.slots;
            let p = l[13].value;
            let low = l[4].value;
            let v = l[0].value | 1024u64;
            let t = if p != 0 {v | 4096u64} else {v};
            let u = if low != 2 || l[1].value != u64::MAX {t | 256u64} else {t};
            let r = if p >= low {u | 16640u64} else {u};
            &&& sum_frame(a,b,182,68 + (if p != 0 {7int} else {0int})
                + (if low != 2 || l[1].value != u64::MAX {7int} else {0int})
                + (if p >= low {7int} else {0int}) + (if low >> 63 == 0 {7int} else {0int}))
            &&& a.heaps == b.heaps && m == l.update(0,m[0])
            &&& m[0].value == if low >> 63 == 0 {r | 512u64} else {r}
        }),
    {
        let z = self.code.at;
        let s = z[135].active.vm.stack;
        self.op(fs,id,neg,135);
        self.op(fs,id,neg,136);
        self.op(fs,id,neg,137);
        self.op(fs,id,neg,138);
        assert(ext_equal(z[139].active.vm.stack,s));
        self.op(fs,id,neg,139);
        self.flag(fs,id,neg,140,4096);
        assert(ext_equal(z[146].active.vm.stack,s));
        self.op(fs,id,neg,146);
        self.op(fs,id,neg,147);
        self.op(fs,id,neg,148);
        self.two.advance(fs,neg);
        assert(ext_equal(z[149].active.vm.stack.take(s.len() as int),s));
        self.op(fs,id,neg,150);
        self.op(fs,id,neg,151);
        self.op(fs,id,neg,152);
        self.max_many.advance(fs,neg);
        assert(ext_equal(z[153].active.vm.stack.take(s.len() as int+1),z[150].active.vm.stack));
        self.op(fs,id,neg,154);
        let x = z[150].active.vm.stack.last().value;
        let y = z[154].active.vm.stack.last().value;
        assert((x | y != 0) == (x != 0 || y != 0)) by(bit_vector);
        self.flag(fs,id,neg,155,256);
        assert(ext_equal(z[161].active.vm.stack,s));
        self.op(fs,id,neg,161);
        self.op(fs,id,neg,162);
        self.op(fs,id,neg,163);
        self.reaches.advance(fs,neg);
        assert(ext_equal(z[164].active.vm.stack.take(s.len() as int),s));
        self.flag(fs,id,neg,165,16640);
        assert(ext_equal(z[171].active.vm.stack,s));
        self.op(fs,id,neg,171);
        self.op(fs,id,neg,172);
        self.op(fs,id,neg,173);
        self.high.advance(fs,neg);
        assert(ext_equal(z[174].active.vm.stack.take(s.len() as int),s));
        self.flag(fs,id,neg,175,512);
        assert(ext_equal(z[181].active.vm.stack,s));
        assert(fs[id as int].code@[181].kind == Kind::End(None));
        let m = z[182].active.slots;
        assert(ext_equal(m,z[135].active.slots.update(0,m[0])));
    }


    #[verifier::spinoff_prover]
    proof fn advance(self,fs:Seq<Function>,id:usize,neg:usize)
        requires slots_power_code(fs,id,neg),self.steps(fs,id,neg),
            self.start().active.vm.frame.pc == 103,self.start().active.slots.len() == 19,
            ({
                let l = self.start().active.slots;
                let b = l[2].value;
                b > 0 && b == b & 0u64.wrapping_sub(b) && l[13].value == l[1].value >> 1
            }),
        ensures ({
            let a = self.start();
            let b = self.end();
            let v = a.active.vm;
            let w = b.active.vm;
            let l = a.active.slots;
            &&& a.active.id == id && b.active.id == id && b.callers == a.callers && b.heaps == a.heaps
            &&& w.frame.pc == 183 && w.frame.base == v.frame.base && w.frame.depth == v.frame.depth
            &&& w.stack == v.stack.push(w.stack.last())
            &&& w.stack.last().value == slots_power(l[0].value,l[1].value,l[2].value)
            &&& w.fuel + power_ticks(l[1].value,l[2].value) == v.fuel+14
        }),
    {
        reveal(SlotsPower::steps);
        let z = self.code.at;
        let l = z[103].active.slots;
        let s = z[103].active.vm.stack;
        let c = fs[id as int].code@;
        self.op(fs,id,neg,103);
        self.op(fs,id,neg,104);
        self.op(fs,id,neg,105);
        self.op(fs,id,neg,106);
        self.op(fs,id,neg,107);
        self.op(fs,id,neg,108);
        assert(z[109].active.slots[4].value == l[2].value);
        assert(ext_equal(z[109].active.vm.stack,s));
        self.op(fs,id,neg,109);
        self.op(fs,id,neg,110);
        self.op(fs,id,neg,111);
        assert(c[112].kind == Kind::If(185));
        assert(ext_equal(z[112].active.vm.stack.drop_last(),s));
        self.op(fs,id,neg,113);
        self.op(fs,id,neg,114);
        self.op(fs,id,neg,115);
        assert(c[116].kind == Kind::If(135));
        assert(ext_equal(z[116].active.vm.stack.drop_last(),s));
        if l[2].value == 1 {
            self.one(fs,id,neg);
        } else {
            self.many(fs,id,neg);
        }
        assert(c[182].kind == Kind::Local(Local::Get(0)));
    }
}

pub struct SlotsPowerTrace {
    pub entry: SlotsThreeStart,
    pub body: SlotsPower,
}

impl SlotsPowerTrace {
    pub open spec fn steps(self,r:TrialDispatch,fs:Seq<Function>,slots:usize,neg:usize) -> bool {
        &&& self.entry.steps(fs,slots) && self.body.steps(fs,slots,neg)
        &&& r.entered == self.entry.start() && self.entry.end == self.body.start()
        &&& r.exit == self.body.end()
    }
}

impl TrialDispatch {
    #[verifier::spinoff_prover]
    pub proof fn power(self,fs:Seq<Function>,id:usize,slots:usize,hard:usize,neg:usize,
        trace:SlotsPowerTrace,slot:u64)
        requires trial_dispatch_code(fs,id,slots,hard),self.steps(fs,id,slots,hard),
            self.start().active.vm.frame.pc == 138,self.start().active.slots.len() == 14,
            self.start().active.slots[2].value < 4,({
                let b = self.start().active.slots[1].value;
                b > 0 && b == b & 0u64.wrapping_sub(b)
            }),
            slots_power_code(fs,slots,neg),trace.steps(self,fs,slots,neg),8 <= slot < 16,
        ensures ({
            let l = self.start().active.slots;
            let a = l[0].value;
            let b = l[1].value;
            &&& self.end().active.slots[8].value == slots_power(l[8].value,a,b)
            &&& self.prefix_contract(slot,l[2].value)
            &&& self.cost() == 23+power_ticks(a,b) && self.cost() <= 160
        }),
    {
        self.advance(fs,id,slots,hard);
        let l = self.start().active.slots;
        let sel = l[8].value;
        let a = l[0].value;
        let b = l[1].value;
        assert(b != 3u64) by(bit_vector) requires b == b & 0u64.wrapping_sub(b);
        trace.entry.advance(fs,slots,neg,self.code.at[146]);
        trace.body.advance(fs,slots,neg);
        if !trial_seen(a,b,0,slot) || slot_set(sel,slot) {
            slots_power_exact(sel,a,b,slot);
        }
    }
}

// The shortest prefix reaching t is still below 2*t, even for t=2^63.
proof fn reaching_prefix(a:u64,t:u64) -> (k:u64)
    requires 0 < t <= a,
    ensures k < 64, t <= a >> k, (a >> k) >> 1 < t,
    decreases a,
{
    let h = a >> 1;
    if h < t {
        assert(a >> 0u64 == a) by(bit_vector);
        0
    } else {
        assert(h < a) by(bit_vector) requires h == a >> 1, a > 0;
        let j = reaching_prefix(h,t);
        assert(j < 63 && a >> j.wrapping_add(1) == h >> j) by(bit_vector)
            requires h == a >> 1, j < 64, h >> j != 0;
        assert(j.wrapping_add(1) == (j+1) as u64) by(bit_vector);
        (j+1) as u64
    }
}

proof fn unreduced_prefix(a:u64,b:u64,k:u64,slot:u64)
    requires b > 0, k < 64, (a >> k) >> 1 < b, 8 <= slot < 16,
        slot_set(used_bits(0,a >> k,b,(a >> k).wrapping_sub(b),8),slot),
    ensures pair_seen(a,b,slot),
{
    use crate::division_proof::trial_word;
    let x = a >> k;
    let h = x >> 1;
    vstd::arithmetic::div_mod::lemma_small_mod(h as nat,b as nat);
    assert(((h << 1) | (x & 1u64)) == x && x >> 0u64 == x) by(bit_vector)
        requires h == x >> 1;
    clock_final_exact(0,x,b,true,slot);
    assert(trial_word(a,b,k) == x && trial_word(x,b,0) == x);
    assert(0u64 & (1u64 << slot) == 0) by(bit_vector);
    assert(trial_seen(a,b,k,slot));
}

// For the fourth division, both operands fit in 63 bits. A zero
// prefix and two first crossings witness four of the preset columns.
proof fn four_prefix_slots(a:u64,b:u64,slot:u64)
    requires 0 < b < a < 9223372036854775808u64,
        slot == 8 || slot == 9 || slot == 10 || slot == 14,
    ensures pair_seen(a,b,slot),
{
    if slot == 8 {
        let k = reaching_prefix(a,b);
        let x = a >> k;
        assert(x < 9223372036854775808u64) by(bit_vector)
            requires a < 9223372036854775808u64,x == a >> k,k < 64;
        assert(slot_set(used_bits(0,x,b,x.wrapping_sub(b),8),8)) by(bit_vector)
            requires b <= x, x < 9223372036854775808u64;
        unreduced_prefix(a,b,k,slot);
    } else if slot == 14 {
        let low = b & 0u64.wrapping_sub(b);
        assert(0 < low <= b) by(bit_vector) requires b > 0, low == b & 0u64.wrapping_sub(b);
        let k = reaching_prefix(a,low);
        let x = a >> k;
        assert(slot_set(used_bits(0,x,b,x.wrapping_sub(b),8),14)) by(bit_vector)
            requires low == b & 0u64.wrapping_sub(b), low <= x, x >> 1 < low;
        unreduced_prefix(a,b,k,slot);
    } else {
        assert(a >> 63u64 == 0 && (0u64 >> 1) == 0) by(bit_vector)
            requires a < 9223372036854775808u64;
        assert(slot_set(used_bits(0,0,b,0u64.wrapping_sub(b),8),slot)) by(bit_vector)
            requires 0 < b < 9223372036854775808u64, slot == 9 || slot == 10;
        unreduced_prefix(a,b,63,slot);
    }
}

pub proof fn preset_four(x:u64,y:u64,slot:u64)
    requires crate::native_k5::divisions(x,y) >= 4,
        slot == 8 || slot == 9 || slot == 10 || slot == 14,
    ensures chain_seen(x,y,slot),
{
    reveal_with_fuel(crate::native_k5::divisions,4);
    assert(y > 0);
    let r = (x%y) as u64;
    let s = (y%r) as u64;
    let t = (r%s) as u64;
    assert(0 < t < s < r < y);
    if r >= 9223372036854775808u64 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y as int,r as int,1,y-r);
    }
    assert(s < 9223372036854775808u64);
    four_prefix_slots(s,t,slot);
    reveal_with_fuel(chain_seen,4);
}

proof fn eleven_high(b:u64) -> (j:u64)
    requires b > 0,
    ensures j < 64, b >> j == 1,
    decreases b,
{
    if b == 1 { assert(1u64 >> 0u64 == 1) by(bit_vector); 0 }
    else {
        let h = b >> 1;
        assert(0 < h < b) by(bit_vector) requires b > 1,h == b >> 1;
        let i = eleven_high(h);
        assert(i < 63 && b >> ((i+1) as u64) == 1) by(bit_vector)
            requires i < 64,(b >> 1) >> i == 1;
        (i+1) as u64
    }
}

// At the divisor's highest bit, trial 63 supplies either 0 or 1.
// Any larger lower part of b would borrow into that bit and exhibit 011.
proof fn eleven_shape(a:u64,b:u64) -> (j:u64)
    requires b > 0,!pair_seen(a,b,11),
    ensures j < 64, b >> j == 1,
        b == 1u64 << j || (a >= 9223372036854775808 && b as int == (1u64 << j) as int + 1),
{
    use crate::division_proof::{trial_word,trial_column};
    let j = eleven_high(b);
    let w = a >> 63u64;
    assert(w >> 1 == 0 && w & 1 == w) by(bit_vector) requires w == a >> 63u64;
    assert(0u64 % b == 0);
    assert((0u64 << 1) | w == w) by(bit_vector);
    assert(trial_word(a,b,63) == w);
    if trial_column(w,b,j) == 11 {
        assert(trial_seen(a,b,63,11));
        assert(pair_seen(a,b,11));
    }
    assert(b == 1u64 << j || (a >= 9223372036854775808 && b == (1u64 << j).wrapping_add(1)))
        by(bit_vector) requires j < 64,b >> j == 1,trial_column(a >> 63u64,b,j) != 11;
    assert((1u64 << j).wrapping_add(1) as u128 == (1u64 << j) as u128 + 1)
        by(bit_vector) requires j < 64;
    j
}

// For the next divisor 2^j+1, the prefix 2^(j+1) supplies 011 at j.
// Only a low one in the full-width dividend can obstruct this prefix.
proof fn eleven_double(a:u64,b:u64,j:u64)
    requires a == 9223372036854775808 || a == 9223372036854775809,
        1 <= j <= 62, b as int == (1u64 << j) as int + 1, !pair_seen(a,b,11),
    ensures a == 9223372036854775809 && j == 62 && b == 4611686018427387905,
{
    use crate::division_proof::{trial_word,trial_column};
    if a == 9223372036854775808 || j < 62 {
        let k = (62-j) as u64;
        let w = a >> k;
        assert(w >> 1 == 1u64 << j && w & 1 == 0 && ((w >> 1) << 1) | (w & 1) == w)
            by(bit_vector) requires 1 <= j <= 62,k == 62u64.wrapping_sub(j),
                w == a >> k,a == 9223372036854775808 || (a == 9223372036854775809 && j < 62);
        let h = (w >> 1) as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(h,b as int,0,h);
        assert((w >> 1) % b == w >> 1);
        assert(trial_word(a,b,k) == w);
        assert(b == (1u64 << j).wrapping_add(1));
        assert(trial_column(w,b,j) == 11) by(bit_vector)
            requires 1 <= j <= 62,b == (1u64 << j).wrapping_add(1),w >> 1 == 1u64 << j,w & 1 == 0;
        assert(trial_seen(a,b,k,11));
        assert(pair_seen(a,b,11));
    }
    assert(1u64 << 62 == 4611686018427387904) by(bit_vector);
}

pub proof fn preset_eleven(x:u64,y:u64)
    requires crate::native_k5::divisions(x,y) >= 4,
        !(crate::native_k5::divisions(x,y) == 4 && trial_start_exception(x,y)),
    ensures chain_seen(x,y,11),
{
    use crate::native_k5::divisions;
    reveal_with_fuel(divisions,5);
    reveal_with_fuel(chain_seen,4);
    if chain_seen(x,y,11) { return; }
    assert(y > 0);
    let r = (x%y) as u64;
    assert(r > 0 && divisions(y,r) >= 3 && !chain_seen(y,r,11));
    let t = (y%r) as u64;
    assert(t > 0 && divisions(r,t) >= 2 && !chain_seen(r,t,11));
    assert(r%t != 0);
    let j = eleven_shape(y,r);
    let d = 1u64 << j;
    if y < 9223372036854775808 {
        let i = eleven_shape(r,t);
        assert(t == 1u64 << i);
        assert(t == t & 0u64.wrapping_sub(t)) by(bit_vector) requires t == 1u64 << i;
        slots_power_low(r,t);
        assert(r & t.wrapping_sub(1) == 0) by(bit_vector)
            requires i < 64,j < 64,t == 1u64 << i,r == 1u64 << j,t < r;
        assert(false);
    }
    let h = eleven_shape(x,y);
    assert(h == 63) by(bit_vector) requires h < 64,y >= 9223372036854775808,y >> h == 1;
    assert(1u64 << 63 == 9223372036854775808) by(bit_vector);
    assert(y == 9223372036854775808 || y == 9223372036854775809);
    if r == d {
        assert(r == r & 0u64.wrapping_sub(r)) by(bit_vector) requires r == 1u64 << j;
        slots_power_low(y,r);
        assert(y & r.wrapping_sub(1) <= 1) by(bit_vector)
            requires r == 1u64 << j,j < 64,
                y == 9223372036854775808 || y == 9223372036854775809;
        assert(t == 1);
        assert(false);
    }
    assert(1 <= j <= 62) by(bit_vector)
        requires j < 64,r >> j == 1,r != 1u64 << j,r < 9223372036854775809;
    eleven_double(y,r,j);
    assert(x >= 9223372036854775808);
    if x < y {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x as int,y as int,0,x as int);
        assert(false);
    }
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        x as int,y as int,1,x as int-y as int);
    assert(x.wrapping_sub(y) == 4611686018427387905);
    assert(divisions(9223372036854775809,4611686018427387905) == 3) by(compute);
}

// For the exceptional first two pairs k=0 is unreduced. All subsequent
// prefixes are positive and no wider than the divisor's highest bit.
proof fn eleven_absent_pair(a:u64,b:u64)
    requires (a == 13835058055282163714 && b == 9223372036854775809)
        || (a == 9223372036854775809 && b == 4611686018427387905),
    ensures !pair_seen(a,b,11),
{
    use crate::division_proof::{trial_word,trial_column};
    if pair_seen(a,b,11) {
        let k = choose |k:u64| k < 64 && #[trigger] trial_seen(a,b,k,11);
        let x = a >> k;
        let h = x >> 1;
        assert(h < b && ((h << 1) | (x & 1u64)) == x) by(bit_vector)
            requires k < 64,x == a >> k,h == x >> 1,
                (a == 13835058055282163714 && b == 9223372036854775809)
                || (a == 9223372036854775809 && b == 4611686018427387905);
        vstd::arithmetic::div_mod::lemma_small_mod(h as nat,b as nat);
        assert(trial_word(a,b,k) == x);
        let j = choose |j:u64| j < 64 && #[trigger] trial_column(trial_word(a,b,k),b,j) == 11;
        assert(trial_column(x,b,j) != 11) by(bit_vector)
            requires k < 64,j < 64,x == a >> k,
                (a == 13835058055282163714 && b == 9223372036854775809)
                || (a == 9223372036854775809 && b == 4611686018427387905);
    }
}

proof fn eleven_exception(x:u64,y:u64)
    requires trial_start_exception(x,y),
    ensures !chain_seen(x,y,11),crate::native_k5::divisions(x,y) == 4,
{
    let r = 4611686018427387905u64;
    let t = 4611686018427387904u64;
    assert(x == 13835058055282163714) by(bit_vector)
        requires y == 9223372036854775809,x.wrapping_sub(y) == 4611686018427387905;
    assert(x%y == r && y%r == t && r%t == 1 && t%1 == 0);
    eleven_absent_pair(x,y);
    eleven_absent_pair(y,r);
    assert(t == t & 0u64.wrapping_sub(t) && 1u64 == 1u64 & 0u64.wrapping_sub(1)) by(bit_vector)
        requires t == 4611686018427387904;
    slots_power_pair(r,t,11);
    slots_power_pair(t,1,11);
    reveal_with_fuel(chain_seen,5);
    reveal_with_fuel(crate::native_k5::divisions,5);
}

// A preset is not itself evidence. Account for 100 and 111 separately.
pub proof fn trial_preset_exact(x:u64,y:u64,count:u64,slot:u64)
    requires count == crate::native_k5::divisions(x,y),8 <= slot < 16,
    ensures ({
        let set = slot_set(trial_start_mask(x,y,count),slot);
        &&& (set || chain_seen(x,y,slot)) == (chain_seen(x,y,slot)
            || (count >= 19 && slot == 12) || (count >= 22 && slot == 15))
        &&& count >= 4 && slot == 11 ==> chain_seen(x,y,slot) == !trial_start_exception(x,y)
    }),
{
    let exc = trial_start_exception(x,y);
    let sel = trial_start_mask(x,y,count);
    assert(slot_set(sel,slot) == ((count >= 4 && (slot == 8 || slot == 9 || slot == 10
        || slot == 14 || (slot == 11 && !(count == 4 && exc))))
        || (count >= 19 && slot == 12) || (count >= 22 && slot == 15))) by(bit_vector)
        requires 8 <= slot < 16,sel == if count < 4 {0u64}
            else if count == 4 && exc {18176u64} else if count > 21 {57088u64}
            else if count > 18 {24320u64} else {20224u64};
    if count >= 4 {
        if slot == 11 {
            if exc { eleven_exception(x,y); } else { preset_eleven(x,y); }
        } else if slot == 8 || slot == 9 || slot == 10 || slot == 14 {
            preset_four(x,y,slot);
        }
    }
}

/// Shared space call and form-feed test, starting at PC 21 or PC 46.
pub struct FieldSpace {
    pub call: RowPoint,
    pub entered: RowPoint,
    pub space: Seq<ReplayState>,
    pub exit: RowPoint,
    pub resumed: RowPoint,
    pub literal: ReplayState,
    pub equal: ReplayState,
    pub combine: ReplayState,
    pub test: ReplayState,
}

impl FieldSpace {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, start: RowPoint) -> bool {
        let a = start.active;
        let b = self.call.active;
        let c = self.entered.active;
        let d = self.exit.active;
        let e = self.resumed.active;
        &&& b.id == id && parse_local(fs, id, a.vm, b.vm, a.slots, b.slots)
        &&& self.call.heaps == start.heaps && self.call.callers == start.callers
        &&& self.call.call(fs, self.entered)
        &&& self.space.len() == 16 && c.vm == self.space[0] && d.vm == self.space[15]
        &&& d.id == c.id && d.slots == c.slots
        &&& self.piece(fs, 0) && self.piece(fs, 3) && self.piece(fs, 7) && self.piece(fs, 11)
        &&& self.exit.callers == self.entered.callers && self.exit.heaps == self.entered.heaps
        &&& self.exit.resume(fs, self.resumed)
        &&& parse_local(fs, id, e.vm, self.literal, e.slots, e.slots)
        &&& parse_local(fs, id, self.literal, self.equal, e.slots, e.slots)
        &&& blank_op(fs, id, self.equal, self.combine)
        &&& blank_op(fs, id, self.combine, self.test)
    }

    #[verifier::opaque]
    pub open spec fn piece(self, fs: Seq<Function>, i: int) -> bool {
        let a = self.entered.active;
        let v = self.space;
        &&& parse_local(fs, a.id, v[i], v[i+1], a.slots, a.slots)
        &&& parse_local(fs, a.id, v[i+1], v[i+2], a.slots, a.slots)
        &&& blank_op(fs, a.id, v[i+2], v[i+3])
        &&& i != 0 ==> blank_op(fs, a.id, v[i+3], v[i+4])
    }

    proof fn digit(self, fs: Seq<Function>, i: int, literal: u64, prev: bool)
        requires self.space.len() == 16, self.piece(fs, i),
            space_code(fs, self.entered.active.id), self.entered.active.slots.len() == 1,
            (i == 0 && literal == 32 && !prev) || (i == 3 && literal == 9)
                || (i == 7 && literal == 10) || (i == 11 && literal == 13),
            self.space[i].frame.pc == i,
            self.space[i].stack.len() == self.space[i].frame.base + if i == 0 {0int} else {1int},
            i != 0 ==> self.space[i].stack.last().value == prev as u64,
        ensures ({
            let a = self.space[i];
            let j = if i == 0 {3int} else {i+4};
            let b = self.space[j];
            &&& b.frame.pc == j && b.frame.depth == a.frame.depth && b.frame.base == a.frame.base
            &&& b.fuel + (if i == 0 {6int} else {10int}) == a.fuel
            &&& b.stack == a.stack.take(a.frame.base as int).push(b.stack.last())
            &&& b.stack.last().value == (prev || self.entered.active.slots[0].value == literal) as u64
        }),
    {
        reveal(FieldSpace::piece);
        let id = self.entered.active.id;
        let x = self.entered.active.slots[0];
        let s = self.space;
        let a = s[i];
        assert(s[i+1].frame.pc == i+1 && s[i+1].stack == a.stack.push(x));
        assert(s[i+2].frame.pc == i+2 && s[i+2].stack == s[i+1].stack.push(arg(literal)));
        blank_binary(fs, id, s[i+2], s[i+3], a.stack, x, arg(literal), 10);
        let base = a.stack.take(a.frame.base as int);
        if i == 0 {
            assert(ext_equal(base, a.stack));
        } else {
            assert(ext_equal(a.stack, base.push(a.stack.last())));
            blank_binary(fs, id, s[i+3], s[i+4], base, a.stack.last(), s[i+3].stack.last(), 8);
            assert((0u64 | 0u64) == 0u64 && (1u64 | 0u64) == 1u64 &&
                (0u64 | 1u64) == 1u64 && (1u64 | 1u64) == 1u64) by (compute);
            if prev {}
            if x.value == literal {}
        }
    }

    proof fn child(self, fs: Seq<Function>, id: usize, start: RowPoint)
        requires scan_steps(fs,id), self.steps(fs,id,start), start.active.id == id,
            start.active.vm.frame.pc == 21 || start.active.vm.frame.pc == 46,
            start.active.vm.frame.base == start.active.vm.stack.len(),
            start.active.slots.len() == 7,
        ensures ({
            let a = start.active;
            let b = self.resumed.active;
            &&& self.entered.active.slots[0] == a.slots[5]
            &&& self.exit.active.vm.fuel + 36 == self.entered.active.vm.fuel
            &&& b.id == id && b.vm.frame.pc == a.vm.frame.pc + 2 && b.slots == a.slots
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.fuel + 38 == a.vm.fuel
            &&& b.vm.stack == a.vm.stack.push(b.vm.stack.last())
            &&& b.vm.stack.last().value == whitespace(a.slots[5].value) as u64
            &&& self.resumed.heaps == start.heaps && self.resumed.callers == start.callers
        }),
    {
        reveal(FieldSpace::steps);
        let a = start.active;
        let call = self.call.active;
        let c = self.entered.active;
        let s = self.space;
        let x = a.slots[5].value;
        let stack = a.vm.stack;
        assert(call.vm.frame.pc == a.vm.frame.pc + 1 && call.vm.stack == stack.push(a.slots[5]));
        assert(space_code(fs,c.id));
        assert(c.vm.frame.base == stack.len());
        assert(ext_equal(c.vm.stack, stack));
        assert(c.slots[0] == call.vm.stack[stack.len() as int]);
        self.digit(fs, 0, 32, false);
        self.digit(fs, 3, 9, x == 32);
        self.digit(fs, 7, 10, x == 32 || x == 9);
        self.digit(fs, 11, 13, x == 32 || x == 9 || x == 10);
        assert(ext_equal(s[3].stack.take(stack.len() as int), stack));
        assert(ext_equal(s[7].stack.take(stack.len() as int), stack));
        assert(ext_equal(s[11].stack.take(stack.len() as int), stack));
        assert(self.exit.callers.last() == call);
        assert(self.exit.callers.drop_last() == start.callers);
        assert(self.resumed.active.vm.stack == s[15].stack);
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, start: RowPoint)
        requires scan_steps(fs,id), self.steps(fs,id,start), start.active.id == id,
            start.active.vm.frame.pc == 21 || start.active.vm.frame.pc == 46,
            start.active.vm.frame.base == start.active.vm.stack.len(),
            start.active.slots.len() == 7,
        ensures ({
            let a = start.active;
            let x = a.slots[5].value;
            let t = self.test;
            &&& self.entered.active.slots[0] == a.slots[5]
            &&& self.exit.active.vm.fuel + 36 == self.entered.active.vm.fuel
            &&& self.resumed.active.slots == a.slots
            &&& self.resumed.heaps == start.heaps && self.resumed.callers == start.callers
            &&& t.frame.pc == a.vm.frame.pc + 6 && t.fuel + 48 == a.vm.fuel
            &&& t.frame.base == a.vm.frame.base && t.frame.depth == a.vm.frame.depth
            &&& t.stack == a.vm.stack.push(t.stack.last())
            &&& t.stack.last().value == (whitespace(x) || x == 12) as u64
        }),
    {
        self.child(fs, id, start);
        reveal(FieldSpace::steps);
        let a = start.active;
        let x = a.slots[5];
        let b = self.resumed.active.vm;
        assert(self.literal.frame.pc == b.frame.pc + 1 && self.literal.stack == b.stack.push(x));
        assert(self.equal.frame.pc == b.frame.pc + 2 && self.equal.stack == self.literal.stack.push(arg(12)));
        blank_binary(fs, id, self.equal, self.combine, b.stack, x, arg(12), 10);
        blank_binary(fs, id, self.combine, self.test, a.vm.stack,
            b.stack.last(), self.combine.stack.last(), 8);
        mask_facts(x.value);
    }
}

pub struct FieldBlank {
    pub start: RowPoint,
    pub prefix: FieldSpace,
    pub next: RowPoint,
}

impl FieldBlank {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let r = self.prefix.resumed;
        let b = self.next.active;
        &&& self.prefix.steps(fs, id, self.start)
        &&& step_result::<()>(fs, id as int, self.prefix.test, b.vm, Ok(ReplayProgress::Moved))
        &&& b.id == id && b.slots == r.active.slots
        &&& self.next.heaps == r.heaps && self.next.callers == r.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize)
        requires scan_steps(fs,id), self.steps(fs,id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 21,
            self.start.active.vm.frame.base == self.start.active.vm.stack.len(),
            self.start.active.slots.len() == 7,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let x = a.slots[5].value;
            &&& self.prefix.entered.active.slots[0] == a.slots[5]
            &&& self.prefix.exit.active.vm.fuel + 36 == self.prefix.entered.active.vm.fuel
            &&& b.id == id && b.slots == a.slots && b.vm.stack == a.vm.stack
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.fuel + 49 == a.vm.fuel
            &&& self.next.heaps == self.start.heaps && self.next.callers == self.start.callers
            &&& b.vm.frame.pc == if whitespace(x) || x == 12 { 28usize } else { 33usize }
        }),
    {
        reveal(FieldBlank::steps);
        self.prefix.advance(fs, id, self.start);
        assert(self.prefix.test.stack.drop_last() == self.start.active.vm.stack);
    }
}

/// The inner scan runs the same hash test above the pending space result.
#[verifier::opaque]
pub open spec fn hash_steps(fs: Seq<Function>, id: usize, v: Seq<ReplayState>, i: int,
    l: Seq<ReplayWord>) -> bool {
    &&& parse_local(fs, id, v[i], v[i+1], l, l)
    &&& parse_local(fs, id, v[i+1], v[i+2], l, l)
    &&& blank_op(fs, id, v[i+2], v[i+3])
    &&& parse_local(fs, id, v[i+3], v[i+4], l, l)
    &&& blank_op(fs, id, v[i+4], v[i+5])
}

proof fn hash_value(fs: Seq<Function>, id: usize, v: Seq<ReplayState>, i: int, l: Seq<ReplayWord>)
    requires scan_steps(fs, id), hash_steps(fs, id, v, i, l), 0 <= i, i+5 < v.len(),
        v[i].frame.pc == 13 || v[i].frame.pc == 52, v[i].frame.base <= v[i].stack.len(),
        l.len() == 7, l[3].value == 1,
    ensures ({
        let a = v[i];
        let b = v[i+5];
        &&& b.frame.pc == a.frame.pc + 5 && b.fuel + 11 == a.fuel
        &&& b.frame.depth == a.frame.depth && b.frame.base == a.frame.base
        &&& b.stack == a.stack.push(b.stack.last())
        &&& b.stack.last().value == (l[5].value == 35) as u64
    }),
{
    reveal(hash_steps);
    let a = v[i];
    let x = l[5];
    assert(v[i+1].frame.pc == a.frame.pc+1 && v[i+1].stack == a.stack.push(x));
    assert(v[i+2].frame.pc == a.frame.pc+2 && v[i+2].stack == v[i+1].stack.push(arg(35)));
    blank_binary(fs, id, v[i+2], v[i+3], a.stack, x, arg(35), 10);
    assert(v[i+4].frame.pc == a.frame.pc+4 && v[i+4].stack == v[i+3].stack.push(l[3]));
    blank_binary(fs, id, v[i+4], v[i+5], a.stack, v[i+3].stack.last(), l[3], 7);
    mask_facts(x.value);
}

/// The inner scan combines both predicates before the branch at PC 58.
pub struct FieldInnerBlank {
    pub start: RowPoint,
    pub prefix: FieldSpace,
    pub at: Seq<ReplayState>,
    pub jump: Option<ReplayState>,
    pub next: RowPoint,
}

impl FieldInnerBlank {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let r = self.prefix.resumed;
        let v = self.at;
        let b = self.next.active;
        &&& self.prefix.steps(fs, id, self.start)
        &&& v.len() == 7 && v[0] == self.prefix.test
        &&& hash_steps(fs, id, v, 0, r.active.slots)
        &&& blank_op(fs, id, v[5], v[6])
        &&& if v[6].stack.last().value != 0 {
            &&& self.jump is Some
            &&& step_result::<()>(fs, id as int, v[6], self.jump.unwrap(), Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs, id as int, self.jump.unwrap(), b.vm, Ok(ReplayProgress::Moved))
        } else {
            &&& self.jump is None
            &&& step_result::<()>(fs, id as int, v[6], b.vm, Ok(ReplayProgress::Moved))
        }
        &&& b.id == id && b.slots == r.active.slots
        &&& self.next.heaps == r.heaps && self.next.callers == r.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize)
        requires scan_steps(fs, id), self.steps(fs, id), self.start.active.id == id,
            self.start.active.vm.frame.pc == 46,
            self.start.active.vm.frame.base == self.start.active.vm.stack.len(),
            self.start.active.slots.len() == 7, self.start.active.slots[3].value == 1,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let x = a.slots[5].value;
            &&& self.prefix.entered.active.slots[0] == a.slots[5]
            &&& self.prefix.exit.active.vm.fuel + 36 == self.prefix.entered.active.vm.fuel
            &&& b.id == id && b.slots == a.slots && b.vm.stack == a.vm.stack
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.fuel + 64 == a.vm.fuel
            &&& self.next.heaps == self.start.heaps && self.next.callers == self.start.callers
            &&& if whitespace(x) || x == 12 || x == 35 {
                self.jump is Some && self.jump.unwrap().frame.pc == 59 && b.vm.frame.pc == 66
            } else { self.jump is None && b.vm.frame.pc == 61 }
        }),
    {
        reveal(FieldInnerBlank::steps);
        self.prefix.advance(fs, id, self.start);
        let a = self.start.active;
        let x = a.slots[5].value;
        let v = self.at;
        hash_value(fs, id, v, 0, a.slots);
        blank_binary(fs, id, v[5], v[6], a.vm.stack, v[0].stack.last(), v[5].stack.last(), 8);
        mask_facts(x);
        assert((v[6].stack.last().value != 0) == (whitespace(x) || x == 12 || x == 35));
        assert(v[6].stack.drop_last() == a.vm.stack);
        if v[6].stack.last().value != 0 { assert(self.jump.unwrap().frame.pc == 59); }
    }
}

#[verifier::opaque]
pub closed spec fn byte_steps(fs: Seq<Function>, id: usize, point: RowPoint, v: Seq<ReplayState>,
    m: Seq<ReplayWord>) -> bool {
    let a = point.active;
    let l = a.slots;
    let h = &point.heaps.last();
    let k = fs[id as int].code@[v[2].frame.pc as int].kind;
    let ready = ReplayState { frame: v[2].frame, ..v[3] };
    &&& v.len() >= 5 && v[0] == a.vm && point.heaps.len() > 0
    &&& parse_local(fs, id, v[0], v[1], l, l)
    &&& parse_local(fs, id, v[1], v[2], l, l)
    &&& buffer_transition(k, seq![], h, h, v[2].frame.base, v[2].stack, v[3].stack,
        v[2].fuel, v[3].fuel, Ok(()))
    &&& step_result::<()>(fs, id as int, ready, v[3], Ok(ReplayProgress::Moved))
    &&& parse_local(fs, id, v[3], v[4], l, m)
}

proof fn byte_value(fs: Seq<Function>, id: usize, point: RowPoint, v: Seq<ReplayState>,
    m: Seq<ReplayWord>, s: Seq<u8>)
    requires scan_steps(fs, id), byte_steps(fs, id, point, v, m), point.active.id == id,
        point.active.vm.frame.pc == 9 || point.active.vm.frame.pc == 42,
        point.active.vm.frame.base == point.active.vm.stack.len(), point.active.slots.len() == 7,
        point.heaps.len() > 0, token_bytes(&point.heaps.last(), point.active.slots[0].value, s),
        point.active.slots[1].value < s.len(),
    ensures ({
        let a = point.active;
        let x = arg(s[a.slots[1].value as int] as u64);
        &&& v[3].stack == a.vm.stack.push(x) && m == a.slots.update(5, x)
        &&& v[4].frame.pc == a.vm.frame.pc+4 && v[4].frame.base == a.vm.frame.base
        &&& v[4].frame.depth == a.vm.frame.depth && v[4].stack == a.vm.stack
        &&& v[4].fuel + 7 == a.vm.fuel
    }),
{
    reveal(byte_steps);
    let a = point.active;
    let stack = a.vm.stack;
    let pc = a.vm.frame.pc as int;
    if pc == 9 {} else { assert(pc == 42); }
    let l = a.slots;
    let h = &point.heaps.last();
    let src = l[0].value;
    let i = l[1].value as int;
    let x = arg(s[i] as u64);
    assert(v[1].frame.pc == pc+1 && v[1].stack == stack.push(l[0]));
    assert(v[2].frame.pc == pc+2 && v[2].stack == v[1].stack.push(l[1]));
    let k = Kind::Op(14);
    buffer_arity(k);
    let r = choose |r| #[trigger] buffer_completion(k, seq![], h, h, v[2].stack,
        v[3].stack, v[2].fuel, v[3].fuel, r, Ok(()));
    let args = v[2].stack.subrange(stack.len() as int, v[2].stack.len() as int);
    assert(buffer_effect(k, seq![], h, h, args, r));
    assert(args[0].value == src && args[1].value == i);
    assert(h.words()[src as int]@[i] == s[i] as u64);
    assert(ext_equal(v[2].stack.take(stack.len() as int), stack));
    assert(v[3].stack == stack.push(x) && v[3].frame.pc == pc+3);
    assert(m == l.update(5, x));
    assert(v[4].stack == stack && v[4].frame.pc == pc+4);
}

/// The nonempty visit reads the current cursor, then tests the fetched
/// byte against '#' before calling space. The ten states cover PCs 9..18.
pub struct FieldRead {
    pub at: Seq<ReplayState>,
    pub jump: Option<ReplayState>,
    pub next: RowPoint,
}

impl FieldRead {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, point: RowPoint) -> bool {
        let v = self.at;
        let b = self.next.active;
        let m = b.slots;
        &&& v.len() == 10 && byte_steps(fs, id, point, v, m)
        &&& hash_steps(fs, id, v, 4, m)
        &&& if v[9].stack.last().value != 0 {
            &&& self.jump is Some
            &&& step_result::<()>(fs, id as int, v[9], self.jump.unwrap(), Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs, id as int, self.jump.unwrap(), b.vm, Ok(ReplayProgress::Moved))
        } else {
            &&& self.jump is None
            &&& step_result::<()>(fs, id as int, v[9], b.vm, Ok(ReplayProgress::Moved))
        }
        &&& b.id == id && self.next.heaps == point.heaps && self.next.callers == point.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, point: RowPoint, s: Seq<u8>)
        requires scan_steps(fs, id), self.steps(fs, id, point), point.active.id == id,
            point.active.vm.frame.pc == 9, point.active.vm.frame.base == point.active.vm.stack.len(),
            point.active.slots.len() == 7, point.active.slots[3].value == 1,
            point.heaps.len() > 0, token_bytes(&point.heaps.last(), point.active.slots[0].value, s),
            point.active.slots[1].value < s.len(),
        ensures ({
            let a = point.active;
            let b = self.next.active;
            let byte = s[a.slots[1].value as int];
            &&& self.at[3].stack == a.vm.stack.push(ReplayWord { value: byte as u64, origin: None })
            &&& b.slots == a.slots.update(5, ReplayWord { value: byte as u64, origin: None })
            &&& b.id == id && b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.stack == a.vm.stack && b.vm.fuel + 19 == a.vm.fuel
            &&& self.next.heaps == point.heaps && self.next.callers == point.callers
            &&& b.vm.frame.pc == if byte == 35 { 83usize } else { 21usize }
        }),
    {
        reveal(FieldRead::steps);
        let v = self.at;
        let stack = point.active.vm.stack;
        let i = point.active.slots[1].value as int;
        byte_value(fs, id, point, v, self.next.active.slots, s);
        hash_value(fs, id, v, 4, self.next.active.slots);
        assert((v[9].stack.last().value != 0) == (s[i] == 35));
        assert(v[9].stack.drop_last() == stack);
        if s[i] == 35 { assert(self.jump.unwrap().frame.pc == 19); }
    }
}

/// Both loops advance the cursor. Only the outer path visits Else.
pub struct FieldSkip {
    pub start: RowPoint,
    pub one: ReplayState,
    pub add: ReplayState,
    pub store: ReplayState,
    pub jump: Option<ReplayState>,
    pub back: ReplayState,
    pub head: ReplayState,
    pub next: RowPoint,
}

impl FieldSkip {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.start.active;
        let b = self.next.active;
        &&& parse_local(fs, id, a.vm, self.one, a.slots, a.slots)
        &&& parse_local(fs, id, self.one, self.add, a.slots, a.slots)
        &&& blank_op(fs, id, self.add, self.store)
        &&& match self.jump {
            Some(j) => j.frame.pc == 32 && parse_local(fs, id, self.store, j, a.slots, b.slots)
                && step_result::<()>(fs, id as int, j, self.back, Ok(ReplayProgress::Moved)),
            None => self.back.frame.pc == 65 && parse_local(fs, id, self.store, self.back, a.slots, b.slots),
        }
        &&& step_result::<()>(fs, id as int, self.back, self.head, Ok(ReplayProgress::Moved))
        &&& step_result::<()>(fs, id as int, self.head, b.vm, Ok(ReplayProgress::Moved))
        &&& b.id == id && self.next.heaps == self.start.heaps
        &&& self.next.callers == self.start.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id),
            self.start.active.id == id, self.start.active.vm.frame.pc == 28 || self.start.active.vm.frame.pc == 61,
            self.start.active.vm.frame.base == self.start.active.vm.stack.len(),
            self.start.active.slots.len() == 7,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let cursor = a.slots[1];
            &&& self.add.stack == a.vm.stack.push(cursor).push(arg(1))
            &&& self.store.stack == a.vm.stack.push(b.slots[1])
            &&& b.slots == a.slots.update(1, self.store.stack.last())
            &&& b.slots[1].origin.is_some()
            &&& b.slots[1].value == if cursor.value == u64::MAX { 0int } else { cursor.value + 1 }
            &&& b.id == id && b.vm.stack == a.vm.stack
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.fuel + 8 == a.vm.fuel
            &&& if a.vm.frame.pc == 28 {
                self.jump is Some && self.back.frame.pc == 82 && self.head.frame.pc == 2
                    && b.vm.frame.pc == 3
            } else {
                self.jump is None && self.back.frame.pc == 65 && self.head.frame.pc == 35
                    && b.vm.frame.pc == 36
            }
            &&& self.next.heaps == self.start.heaps && self.next.callers == self.start.callers
        }),
    {
        reveal(FieldSkip::steps);
        let a = self.start.active;
        let stack = a.vm.stack;
        let cursor = a.slots[1];
        let pc = a.vm.frame.pc as int;
        if pc == 28 {} else { assert(pc == 61); }
        assert(self.one.frame.pc == pc+1 && self.one.stack == stack.push(cursor));
        assert(self.add.frame.pc == pc+2 && self.add.stack == self.one.stack.push(arg(1)));
        reveal(blank_op);
        crate::audit_rules::numeric_row(0);
        blank_prefix(0, self.add, self.store);
        assert(ext_equal(self.add.stack.take(stack.len() as int), stack));
        assert(self.store.frame.pc == pc+3 && self.store.stack.len() == stack.len()+1);
        assert(self.store.stack.last().value == (cursor.value + 1) % 0x10000000000000000);
        if self.jump is Some {
            let j = self.jump.unwrap();
            assert(j.frame.pc == pc+4 && j.stack == stack);
            assert(pc == 28);
            assert(self.back.frame.pc == 82 && self.head.frame.pc == 2);
        } else {
            assert(self.back.frame.pc == pc+4 && self.back.stack == stack);
            assert(pc == 61);
            assert(self.head.frame.pc == 35 && self.next.active.vm.frame.pc == 36);
        }
    }
}

/// The first two loads use the cursor and line limit from the current
/// fields_of loop head. Both loops break at the limit before any byte read.
pub struct FieldGuard {
    pub limit: ReplayState,
    pub compare: ReplayState,
    pub test: ReplayState,
    pub jump: Option<ReplayState>,
    pub next: RowPoint,
}

impl FieldGuard {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, point: RowPoint) -> bool {
        let slots = point.active.slots;
        let a = self.compare;
        let b = self.test;
        let out = self.next.active;
        &&& parse_local(fs, id, point.active.vm, self.limit, slots, slots)
        &&& parse_local(fs, id, self.limit, a, slots, slots)
        &&& blank_op(fs, id, a, b)
        &&& if b.stack.last().value != 0 {
            &&& self.jump is Some
            &&& step_result::<()>(fs, id as int, b, self.jump.unwrap(), Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs, id as int, self.jump.unwrap(), out.vm, Ok(ReplayProgress::Moved))
        } else {
            &&& self.jump is None
            &&& step_result::<()>(fs, id as int, b, out.vm, Ok(ReplayProgress::Moved))
        }
        &&& out.id == id && out.slots == slots
        &&& self.next.heaps == point.heaps && self.next.callers == point.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, point: RowPoint)
        requires scan_steps(fs, id), self.steps(fs, id, point), point.active.id == id,
            (point.active.vm.frame.pc == 3 || point.active.vm.frame.pc == 36), point.active.vm.stack.len() == point.active.vm.frame.base,
            point.active.slots.len() == 7,
        ensures ({
            let start = point.active.vm;
            let slots = point.active.slots;
            let outer = start.frame.pc == 3;
            let end = self.next.active;
            &&& self.limit.stack == start.stack.push(slots[1])
            &&& self.compare.stack == self.limit.stack.push(slots[2])
            &&& end.id == id && end.slots == slots && end.vm.stack == start.stack
            &&& end.vm.frame.base == start.frame.base && end.vm.frame.depth == start.frame.depth
            &&& end.vm.fuel + 7 == start.fuel
            &&& self.next.heaps == point.heaps && self.next.callers == point.callers
            &&& if slots[1].value == slots[2].value {
                self.jump is Some && self.jump.unwrap().frame.pc == start.frame.pc+4
                    && end.vm.frame.pc == if outer {83usize} else {66}
            } else { self.jump is None && end.vm.frame.pc == start.frame.pc+6 }
        }),
    {
        reveal(FieldGuard::steps);
        let slots = point.active.slots;
        let start = point.active.vm;
        let a = self.compare;
        let b = self.test;
        let pc = start.frame.pc as int;
        if pc == 3 {} else { assert(pc == 36); }
        assert(self.limit.frame.pc == pc+1 && self.limit.stack == start.stack.push(slots[1]));
        assert(a.frame.pc == pc+2 && a.stack == self.limit.stack.push(slots[2]));
        blank_binary(fs, id, a, b, start.stack, slots[1], slots[2], 10);
        assert(b.frame.pc == pc+3 && b.stack.drop_last() == start.stack);
        assert((b.stack.last().value != 0) == (slots[1].value == slots[2].value));
        if slots[1].value == slots[2].value {
            assert(self.jump.unwrap().frame.pc == pc+4);
            assert(self.jump.unwrap().stack == start.stack);
        }
    }
}

/// One visit to the outer loop, ending at the next head, a token or return.
pub struct FieldVisit {
    pub guard: FieldGuard,
    pub read: Option<FieldRead>,
    pub blank: Option<FieldBlank>,
    pub skip: Option<FieldSkip>,
}

impl FieldVisit {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint) -> bool {
        let g = self.guard.next;
        let r = self.read.unwrap();
        let w = self.blank.unwrap();
        let j = self.skip.unwrap();
        &&& self.guard.steps(fs, id, a)
        &&& if g.active.vm.frame.pc == 83 {
            self.read is None && self.blank is None && self.skip is None && b == g
        } else {
            &&& self.read is Some && r.steps(fs, id, g)
            &&& if r.next.active.vm.frame.pc == 83 {
                self.blank is None && self.skip is None && b == r.next
            } else {
                &&& self.blank is Some && w.start == r.next && w.steps(fs, id)
                &&& if w.next.active.vm.frame.pc == 28 {
                    self.skip is Some && j.start == w.next && j.steps(fs, id) && b == j.next
                } else { self.skip is None && b == w.next }
            }
        }
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint, s: Seq<u8>)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a, b),
            a.active.id == id, a.active.vm.frame.pc == 3,
            a.active.vm.frame.base == a.active.vm.stack.len(), a.active.slots.len() == 7,
            a.heaps.len() > 0, token_bytes(&a.heaps.last(), a.active.slots[0].value, s),
            a.active.slots[1].value <= a.active.slots[2].value <= s.len(),
            a.active.slots[3].value == 1,
        ensures ({
            let x = a.active;
            let y = b.active;
            let i = x.slots[1].value as int;
            let lf = x.slots[2].value as int;
            &&& y.id == id && y.vm.frame.base == x.vm.frame.base && y.vm.frame.depth == x.vm.frame.depth
            &&& y.vm.stack == x.vm.stack && b.heaps == a.heaps && b.callers == a.callers
            &&& if i == lf {
                y.vm.frame.pc == 83 && y.slots == x.slots && y.vm.fuel + 7 == x.vm.fuel
            } else {
                let loaded = x.slots.update(5, ReplayWord { value: s[i] as u64, origin: None });
                if s[i] == 35 {
                    y.vm.frame.pc == 83 && y.slots == loaded && y.vm.fuel + 26 == x.vm.fuel
                } else if separator(s, i) {
                    &&& y.vm.frame.pc == 3 && y.vm.fuel + 83 == x.vm.fuel
                    &&& y.slots == loaded.update(1, y.slots[1])
                    &&& y.slots[1].origin.is_some() && y.slots[1].value == i + 1
                } else {
                    y.vm.frame.pc == 33 && y.slots == loaded && y.vm.fuel + 75 == x.vm.fuel
                }
            }
        }),
    {
        reveal(FieldVisit::steps);
        self.guard.advance(fs, id, a);
        let g = self.guard.next;
        if g.active.vm.frame.pc != 83 {
            let r = self.read.unwrap();
            r.advance(fs, id, g, s);
            if r.next.active.vm.frame.pc != 83 {
                let w = self.blank.unwrap();
                w.advance(fs, id);
                if w.next.active.vm.frame.pc == 28 {
                    self.skip.unwrap().advance(fs, id);
                    assert(a.active.slots[1].value < u64::MAX);
                }
            }
        }
    }
}

/// Consecutive outer visits up to and including the first non-blank decision.
/// Only the VM trace is an input. Cursor, case and charge follow from the bytes.
pub struct FieldLead {
    pub heads: Seq<RowPoint>,
    pub visits: Seq<FieldVisit>,
}

impl FieldLead {
    spec fn visit(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        self.visits[i].steps(fs, id, self.heads[i], self.heads[i+1])
    }

    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, start: RowPoint) -> bool {
        &&& self.visits.len() > 0 && self.heads.len() == self.visits.len()+1
        &&& self.heads[0] == start && self.heads.last().active.vm.frame.pc != 3
        &&& forall |i:int| 0 <= i < self.visits.len() ==> self.heads[i].active.vm.frame.pc == 3
            && #[trigger] self.visit(fs, id, i)
    }

    spec fn ready(a: RowPoint, id: usize, s: Seq<u8>, p: int, lf: int) -> bool {
        &&& a.active.id == id && a.active.vm.frame.base == a.active.vm.stack.len()
        &&& a.heaps.len() > 0 && a.active.slots.len() == 7
        &&& token_bytes(&a.heaps.last(), a.active.slots[0].value, s)
        &&& a.active.slots[1].value == p && a.active.slots[2].value == lf
        &&& a.active.slots[3].value == 1 && 0 <= p <= lf <= s.len()
    }

    proof fn prefix(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>,
        p: int, lf: int, n: nat)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            Self::ready(a, id, s, p, lf), lf == line_limit(s, p), n < self.visits.len(),
        ensures ({
            let b = self.heads[n as int];
            &&& Self::ready(b, id, s, p+n, lf) && b.active.vm.frame.pc == 3
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth && b.active.vm.stack == a.active.vm.stack
            &&& b.heaps == a.heaps && b.callers == a.callers
            &&& b.active.slots[0] == a.active.slots[0] && b.active.slots[4] == a.active.slots[4]
            &&& b.active.slots[6] == a.active.slots[6]
            &&& b.active.vm.fuel + 83*n == a.active.vm.fuel
            &&& stop(s, p, lf, Scan::Blank) == stop(s, p+n, lf, Scan::Blank)
        }),
        decreases n,
    {
        reveal(FieldLead::steps);
        assert(self.visit(fs, id, n as int));
        if n > 0 {
            let i = n-1;
            self.prefix(fs, id, a, s, p, lf, i as nat);
            assert(self.visit(fs, id, i));
            self.visits[i].advance(fs, id, self.heads[i], self.heads[i+1], s);
            assert(p+i < lf && separator(s, p+i));
            extent(s, p, s.len() as int, Scan::Line);
            assert(s[p+i] != 10);
            assert(stop(s, p+i, lf, Scan::Blank) == stop(s, p+n, lf, Scan::Blank));
        }
    }

    proof fn project_from(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>,
        p: int, lf: int, n: nat)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            Self::ready(a, id, s, p, lf), lf == line_limit(s, p), n < self.visits.len(),
        ensures field_walk(fs, id, &a.heaps.last(), s,
            crate::control::values(self.heads[n as int].active.slots), false,
            (self.visits.len()-n) as nat, crate::control::values(self.heads.last().active.slots)),
        decreases self.visits.len()-n,
    {
        reveal(FieldLead::steps);
        let i = n as int;
        let x = self.heads[i];
        let y = self.heads[i+1];
        self.prefix(fs, id, a, s, p, lf, n);
        assert(self.visit(fs, id, i));
        self.visits[i].advance(fs, id, x, y, s);
        let h = &a.heaps.last();
        let l = crate::control::values(x.active.slots);
        let m = crate::control::values(y.active.slots);
        assert(scan_frame(h, l, s) && scan_test(fs, id, h, l, s));
        if p+i < lf {
            let b = s[p+i] as u64;
            assert(h.words()[l[0] as int]@[p+i] == b);
            if s[p+i] == 35 || !separator(s, p+i) {
                assert(ext_equal(m, l.update(5, b)));
            } else {
                assert(ext_equal(m, l.update(5, b).update(1, (p+i+1) as u64)));
            }
        }
        if n+1 < self.visits.len() {
            assert(self.visit(fs, id, i+1));
            self.project_from(fs, id, a, s, p, lf, n+1);
        } else {
            assert(y == self.heads.last());
        }
    }

    proof fn project(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>, p: int, lf: int)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            Self::ready(a, id, s, p, lf), lf == line_limit(s, p),
        ensures field_walk(fs, id, &a.heaps.last(), s, crate::control::values(a.active.slots),
            false, self.visits.len(), crate::control::values(self.heads.last().active.slots)),
    {
        reveal(FieldLead::steps);
        self.project_from(fs, id, a, s, p, lf, 0);
    }

    proof fn finish(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>, p: int, lf: int)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            Self::ready(a, id, s, p, lf), lf == line_limit(s, p),
        ensures ({
            let q = stop(s, p, lf, Scan::Blank);
            let b = self.heads.last();
            &&& p <= q <= lf && self.visits.len() == q-p+1
            &&& Self::ready(b, id, s, q, lf)
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth && b.active.vm.stack == a.active.vm.stack
            &&& b.heaps == a.heaps && b.callers == a.callers
            &&& b.active.slots[0] == a.active.slots[0] && b.active.slots[4] == a.active.slots[4]
            &&& b.active.slots[6] == a.active.slots[6]
            &&& q < lf ==> b.active.slots[5].value == s[q]
            &&& b.active.vm.frame.pc == if q == lf || s[q] == 35 { 83usize } else { 33usize }
            &&& b.active.vm.fuel + 83*(q-p) + (if q == lf { 7int } else if s[q] == 35 { 26 }
                else { 75 }) == a.active.vm.fuel
        }),
    {
        reveal(FieldLead::steps);
        let i = self.visits.len()-1;
        self.prefix(fs, id, a, s, p, lf, i as nat);
        assert(self.visit(fs, id, i));
        self.visits[i].advance(fs, id, self.heads[i], self.heads[i+1], s);
        assert(self.heads[i+1] == self.heads.last());
        assert(p+i == lf || !separator(s, p+i));
        assert(stop(s, p+i, lf, Scan::Blank) == p+i);
    }
}

/// A successful field-body visit tests the line limit before reading a byte.
/// The delimiter stays under the cursor for the outer scan.
pub struct FieldInnerVisit {
    pub guard: FieldGuard,
    pub read: Seq<ReplayState>,
    pub blank: Option<FieldInnerBlank>,
    pub skip: Option<FieldSkip>,
}

impl FieldInnerVisit {
    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint) -> bool {
        let g = self.guard.next;
        let w = self.blank.unwrap();
        let j = self.skip.unwrap();
        &&& self.guard.steps(fs, id, a)
        &&& if g.active.vm.frame.pc == 66 {
            self.blank is None && self.skip is None && self.read.len() == 0 && g == b
        } else {
            &&& self.blank is Some && self.read.len() == 5
            &&& byte_steps(fs, id, g, self.read, w.start.active.slots)
            &&& w.start == RowPoint { active: RowFrame { vm: self.read[4],
                slots: w.start.active.slots, id }, ..g }
            &&& w.steps(fs, id)
            &&& if w.next.active.vm.frame.pc == 61 {
                self.skip is Some && j.start == w.next && j.steps(fs, id) && b == j.next
            } else { self.skip is None && b == w.next }
        }
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint,
        s: Seq<u8>, i: int, lf: int)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a, b),
            FieldLead::ready(a, id, s, i, lf), a.active.vm.frame.pc == 36,
        ensures ({
            let x = a.active;
            let y = b.active;
            &&& y.id == id && y.vm.frame.base == x.vm.frame.base && y.vm.frame.depth == x.vm.frame.depth
            &&& y.vm.stack == x.vm.stack && b.heaps == a.heaps && b.callers == a.callers
            &&& if i == lf {
                y.vm.frame.pc == 66 && y.slots == x.slots && y.vm.fuel + 7 == x.vm.fuel
            } else {
                let loaded = x.slots.update(5, ReplayWord { value: s[i] as u64, origin: None });
                if s[i] == 35 || separator(s, i) {
                    y.vm.frame.pc == 66 && y.slots == loaded && y.vm.fuel + 78 == x.vm.fuel
                } else {
                    &&& y.vm.frame.pc == 36 && y.vm.fuel + 86 == x.vm.fuel
                    &&& y.slots == loaded.update(1, y.slots[1])
                    &&& y.slots[1].origin.is_some() && y.slots[1].value == i+1
                }
            }
        }),
    {
        reveal(FieldInnerVisit::steps);
        self.guard.advance(fs, id, a);
        let g = self.guard.next;
        if g.active.vm.frame.pc != 66 {
            let w = self.blank.unwrap();
            byte_value(fs, id, g, self.read, w.start.active.slots, s);
            w.advance(fs, id);
            if w.next.active.vm.frame.pc == 61 {
                self.skip.unwrap().advance(fs, id);
                assert(i < u64::MAX);
            }
        }
    }
}

/// Save the token start, then follow the successful inner visits to Slice's arguments.
pub struct FieldBody {
    pub store: ReplayState,
    pub head: ReplayState,
    pub heads: Seq<RowPoint>,
    pub visits: Seq<FieldInnerVisit>,
}

/// PC 33 through the last delimiter decision, on a line with a token.
pub closed spec fn first_scan_cost(s: Seq<u8>, p: int) -> int {
    let n = source_field(s, p, 0).len() as int;
    3 + 86*n + (if leading_end(s, p)+n == line_limit(s, p) { 7int } else { 78 })
}

impl FieldBody {
    spec fn visit(self, fs: Seq<Function>, id: usize, i: int) -> bool {
        self.visits[i].steps(fs, id, self.heads[i], self.heads[i+1])
    }

    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint) -> bool {
        let x = a.active;
        let y = self.heads[0].active;
        &&& self.visits.len() > 0 && self.heads.len() == self.visits.len()+1
        &&& parse_local(fs, id, x.vm, self.store, x.slots, x.slots)
        &&& parse_local(fs, id, self.store, self.head, x.slots, y.slots)
        &&& step_result::<()>(fs, id as int, self.head, y.vm, Ok(ReplayProgress::Moved))
        &&& y.id == id && self.heads[0].heaps == a.heaps && self.heads[0].callers == a.callers
        &&& self.heads.last().active.vm.frame.pc != 36
        &&& forall |i:int| 0 <= i < self.visits.len() ==> self.heads[i].active.vm.frame.pc == 36
            && #[trigger] self.visit(fs, id, i)
    }

    proof fn prefix(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>,
        q: int, lf: int, n: nat)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            FieldLead::ready(a, id, s, q, lf), a.active.vm.frame.pc == 33, n < self.visits.len(),
        ensures ({
            let b = self.heads[n as int];
            &&& FieldLead::ready(b, id, s, q+n, lf) && b.active.vm.frame.pc == 36
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth && b.active.vm.stack == a.active.vm.stack
            &&& b.heaps == a.heaps && b.callers == a.callers
            &&& b.active.slots[0] == a.active.slots[0] && b.active.slots[4] == a.active.slots[4]
            &&& b.active.slots[6] == a.active.slots[1]
            &&& b.active.vm.fuel + 3 + 86*n == a.active.vm.fuel
            &&& forall |j:int| q <= j < q+n ==> (#[trigger] s[j]) != 35 && !separator(s, j)
        }),
        decreases n,
    {
        reveal(FieldBody::steps);
        assert(self.visit(fs, id, n as int));
        if n == 0 {
            assert(self.store.frame.pc == 34 && self.store.stack == a.active.vm.stack.push(a.active.slots[1]));
            assert(self.head.frame.pc == 35 && self.head.stack == a.active.vm.stack);
        } else {
            let i = n-1;
            self.prefix(fs, id, a, s, q, lf, i as nat);
            assert(self.visit(fs, id, i));
            self.visits[i].advance(fs, id, self.heads[i], self.heads[i+1], s, q+i, lf);
            assert(q+i < lf && s[q+i] != 35 && !separator(s, q+i));
            assert forall |j:int| q <= j < q+n implies (#[trigger] s[j]) != 35 && !separator(s, j)
                by { if j == q+i {} }
        }
    }

    proof fn project_from(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>,
        q: int, lf: int, n: nat)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            FieldLead::ready(a, id, s, q, lf), a.active.vm.frame.pc == 33, n < self.visits.len(),
        ensures field_walk(fs, id, &a.heaps.last(), s,
            crate::control::values(self.heads[n as int].active.slots), true,
            (self.visits.len()-n) as nat, crate::control::values(self.heads.last().active.slots)),
        decreases self.visits.len()-n,
    {
        reveal(FieldBody::steps);
        let i = n as int;
        let x = self.heads[i];
        let y = self.heads[i+1];
        self.prefix(fs, id, a, s, q, lf, n);
        assert(self.visit(fs, id, i));
        self.visits[i].advance(fs, id, x, y, s, q+i, lf);
        let h = &a.heaps.last();
        let l = crate::control::values(x.active.slots);
        let m = crate::control::values(y.active.slots);
        assert(scan_frame(h, l, s) && scan_test(fs, id, h, l, s));
        if q+i < lf {
            let b = s[q+i] as u64;
            assert(h.words()[l[0] as int]@[q+i] == b);
            if s[q+i] == 35 || separator(s, q+i) {
                assert(ext_equal(m, l.update(5, b)));
            } else {
                assert(ext_equal(m, l.update(5, b).update(1, (q+i+1) as u64)));
            }
        }
        if n+1 < self.visits.len() {
            assert(self.visit(fs, id, i+1));
            self.project_from(fs, id, a, s, q, lf, n+1);
        } else {
            assert(y == self.heads.last());
        }
    }

    proof fn project(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>,
        p: int, q: int, lf: int)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            FieldLead::ready(a, id, s, q, lf), a.active.vm.frame.pc == 33,
        ensures ({
            let l = crate::control::values(a.active.slots);
            field_walk(fs, id, &a.heaps.last(), s, l.update(6, l[1]), true,
                self.visits.len(), crate::control::values(self.heads.last().active.slots))
        }),
    {
        reveal(FieldBody::steps);
        self.project_from(fs, id, a, s, q, lf, 0);
        let l = crate::control::values(a.active.slots);
        assert(self.store.frame.pc == 34 && self.store.stack == a.active.vm.stack.push(a.active.slots[1]));
        assert(self.heads[0].active.slots == a.active.slots.update(6, a.active.slots[1]));
        assert(ext_equal(crate::control::values(self.heads[0].active.slots), l.update(6, l[1])));
    }

    proof fn finish(self, fs: Seq<Function>, id: usize, a: RowPoint, s: Seq<u8>,
        p: int, q: int, lf: int)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id, a),
            FieldLead::ready(a, id, s, q, lf), a.active.vm.frame.pc == 33,
            0 <= p <= q < lf, lf == line_limit(s, p), q == leading_end(s, p), s[q] != 35,
        ensures ({
            let b = self.heads.last();
            let h = q + source_field(s, p, 0).len();
            &&& q < h <= lf && self.visits.len() == h-q+1
            &&& (q,h) == field(s, p, content_limit(s,p)) && h <= content_limit(s,p)
            &&& FieldLead::ready(b, id, s, h, lf) && b.active.vm.frame.pc == 66
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth && b.active.vm.stack == a.active.vm.stack
            &&& b.heaps == a.heaps && b.callers == a.callers
            &&& b.active.slots[0] == a.active.slots[0] && b.active.slots[4] == a.active.slots[4]
            &&& b.active.slots[6] == a.active.slots[1] && s.subrange(q,h) == source_field(s,p,0)
            &&& b.active.vm.fuel + 3 + 86*(h-q) + (if h == lf {7int} else {78}) == a.active.vm.fuel
        }),
    {
        reveal(FieldBody::steps);
        let i = self.visits.len()-1;
        let h = q+i;
        self.prefix(fs, id, a, s, q, lf, i as nat);
        assert(self.visit(fs, id, i));
        self.visits[i].advance(fs, id, self.heads[i], self.heads[i+1], s, h, lf);
        assert(self.heads[i+1] == self.heads.last());
        assert(h == lf || s[h] == 35 || separator(s, h));
        extent(s, p, s.len() as int, Scan::Line);
        extent(s, p, lf, Scan::Blank);
        extent(s, p, lf, Scan::Content);
        assert(s[q] != 10 && !separator(s, q));
        assert(q < h);
        assert forall |j:int| p <= j < q implies j < lf && (#[trigger] s[j]) != 35 && separator(s, j)
            by {}
        assert(observed(s, p, lf, q, h));
        same_range(s, p, p, lf, content_limit(s,p), q, h);
        assert(s.subrange(q,h) == source_field(s,p,0));
    }
}

/// Replay the five loads, subtraction, slice and push at PCs 66..73.
/// The slice consumes a length with an arithmetic origin, not a literal.
pub struct FieldAppend {
    pub start: RowPoint,
    pub states: Seq<ReplayState>,
    pub copy: ReplayHeap,
    pub next: RowPoint,
}

impl FieldAppend {
    pub open spec fn loads(fs: Seq<Function>, id: usize, start: RowPoint,
        v: Seq<ReplayState>, n: int) -> bool {
        let l = start.active.slots;
        &&& 0 <= n <= 5 && v.len() > n && v[0] == start.active.vm
        &&& n >= 1 ==> parse_local(fs, id, v[0], v[1], l, l)
        &&& n >= 2 ==> parse_local(fs, id, v[1], v[2], l, l)
        &&& n >= 3 ==> parse_local(fs, id, v[2], v[3], l, l)
        &&& n >= 4 ==> parse_local(fs, id, v[3], v[4], l, l)
        &&& n >= 5 ==> parse_local(fs, id, v[4], v[5], l, l)
    }

    #[verifier::opaque]
    pub open spec fn prepare(fs: Seq<Function>, id: usize, start: RowPoint, v: Seq<ReplayState>) -> bool {
        v.len() >= 7 && Self::loads(fs, id, start, v, 5) && blank_op(fs, id, v[5], v[6])
    }

    proof fn prepared(fs: Seq<Function>, id: usize, start: RowPoint, v: Seq<ReplayState>)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), Self::prepare(fs, id, start, v),
            start.active.id == id, start.active.vm.frame.pc == 66,
            start.active.vm.frame.base == start.active.vm.stack.len(), start.active.slots.len() == 7,
            start.active.slots[6].value < start.active.slots[1].value,
        ensures ({
            let l = start.active.slots;
            let a = start.active.vm;
            let m = v[6];
            &&& v.len() >= 7 && v[0] == a && m.frame.pc == 72 && m.fuel+9 == a.fuel
            &&& m.frame.base == a.frame.base && m.frame.depth == a.frame.depth
            &&& m.stack == a.stack.push(l[4]).push(l[0]).push(l[6]).push(m.stack.last())
            &&& m.stack.last().value == l[1].value-l[6].value && m.stack.last().origin.is_some()
            &&& m.stack.len() <= 16384
        }),
    {
        reveal(FieldAppend::prepare);
        let l = start.active.slots;
        let args = v[0].stack.push(l[4]).push(l[0]).push(l[6]);
        assert(v[5].frame.pc == 71 && v[5].stack == args.push(l[1]).push(l[6]));
        reveal(blank_op);
        crate::audit_rules::numeric_row(1);
        blank_prefix(1, v[5], v[6]);
        assert(ext_equal(v[5].stack.take(args.len() as int), args));
    }

    pub open spec fn sliced(fs: Seq<Function>, id: usize, start: RowPoint,
        v: Seq<ReplayState>, copy: &ReplayHeap) -> bool {
        &&& v.len() >= 8 && Self::prepare(fs, id, start, v) && copy.valid()
        &&& buffer_transition(fs[id as int].code@[v[6].frame.pc as int].kind, seq![],
            &start.heaps.last(), copy, v[6].frame.base, v[6].stack, v[7].stack,
            v[6].fuel, v[7].fuel, Ok(()))
        &&& step_result::<()>(fs, id as int, ReplayState { frame: v[6].frame, ..v[7] },
            v[7], Ok(ReplayProgress::Moved))
    }

    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let v = self.states;
        let l = self.start.active.slots;
        let after = self.next.heaps.last();
        let c = fs[id as int].code@;
        &&& v.len() == 9 && v[8] == self.next.active.vm
        &&& self.next.active.id == id && self.next.active.slots == l
        &&& self.next.callers == self.start.callers
        &&& self.next.heaps == self.start.heaps.push(self.copy).push(after)
        &&& Self::sliced(fs, id, self.start, v, &self.copy) && after.valid()
        &&& buffer_transition(c[v[7].frame.pc as int].kind, seq![], &self.copy, &after,
            v[7].frame.base, v[7].stack, v[8].stack, v[7].fuel, v[8].fuel, Ok(()))
        &&& step_result::<()>(fs, id as int, ReplayState { frame: v[7].frame, ..v[8] },
            v[8], Ok(ReplayProgress::Moved))
    }

    proof fn advance(self, fs: Seq<Function>, id: usize)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id),
            self.start.active.id == id, self.start.active.vm.frame.pc == 66,
            self.start.active.vm.frame.base == self.start.active.vm.stack.len(),
            self.start.active.slots.len() == 7, self.start.heaps.len() > 0,
            self.start.active.slots[6].value < self.start.active.slots[1].value,
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let l = crate::control::values(a.slots);
            &&& b.id == id && b.slots == a.slots && b.vm.frame.pc == 74
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& b.vm.fuel + 17 == a.vm.fuel && b.vm.stack == a.vm.stack
            &&& self.next.callers == self.start.callers
            &&& self.next.heaps == self.start.heaps.push(self.copy).push(self.next.heaps.last())
            &&& self.copy.valid() && self.next.heaps.last().valid()
            &&& buffer_run(Kind::Op(19), &self.start.heaps.last(), &self.copy,
                seq![l[0], l[6], (l[1]-l[6]) as u64], Some(self.states[7].stack.last().value))
            &&& buffer_run(Kind::Op(16), &self.copy, &self.next.heaps.last(),
                seq![l[4], self.states[7].stack.last().value], None)
            &&& appended_field(fs[id as int].code@, l, &self.start.heaps.last(),
                &self.copy, &self.next.heaps.last(), self.states[7].stack.last().value)
        }),
    {
        reveal(FieldAppend::steps);
        let v = self.states;
        let stack = v[0].stack;
        let l = self.start.active.slots;
        let x = crate::control::values(l);
        let h = &self.start.heaps.last();
        let after = &self.next.heaps.last();
        let pre = stack.push(l[4]);
        Self::prepared(fs, id, self.start, v);
        buffer_arity(Kind::Op(19));
        let r = choose |r| #[trigger] buffer_completion(Kind::Op(19), seq![], h, &self.copy,
            v[6].stack, v[7].stack, v[6].fuel, v[7].fuel, r, Ok(()));
        assert(r is Ok && r.unwrap() is Some && v[7].stack.last() == r.unwrap().unwrap());
        let token = v[7].stack.last().value;
        assert(ext_equal(v[6].stack.take(pre.len() as int), pre));
        assert(v[7].frame.pc == 73 && v[7].stack == pre.push(arg(token)));
        buffer_arity(Kind::Op(16));
        let z = choose |z| #[trigger] buffer_completion(Kind::Op(16), seq![], &self.copy, after,
            v[7].stack, v[8].stack, v[7].fuel, v[8].fuel, z, Ok(()));
        assert(z == Ok(None));
        assert(ext_equal(v[7].stack.take(stack.len() as int), stack));
        reveal(buffer_run);
        assert(buffer_run(Kind::Op(19), h, &self.copy,
            seq![x[0], x[6], (x[1]-x[6]) as u64], Some(token)));
        assert(buffer_run(Kind::Op(16), &self.copy, after, seq![x[4], token], None));
        word_buffers(fs[id as int].code@, x, h, &self.copy, after, token);
    }
}

/// The fifth insertion exits immediately. Otherwise the back edge executes
/// the outer Loop once before the next cursor test.
pub struct FieldCount {
    pub start: RowPoint,
    pub measure: ReplayState,
    pub limit: ReplayState,
    pub compare: ReplayState,
    pub test: ReplayState,
    pub branch: ReplayState,
    pub again: Option<(ReplayState, ReplayState)>,
    pub next: RowPoint,
}

impl FieldCount {
    #[verifier::opaque]
    pub open spec fn steps(self, fs: Seq<Function>, id: usize) -> bool {
        let a = self.start.active;
        let b = self.next.active;
        let h = &self.start.heaps.last();
        let m = self.measure;
        let r = self.limit;
        let ready = ReplayState { frame: m.frame, ..r };
        &&& parse_local(fs, id, a.vm, m, a.slots, a.slots)
        &&& buffer_transition(fs[id as int].code@[m.frame.pc as int].kind, seq![], h, h,
            m.frame.base, m.stack, r.stack, m.fuel, r.fuel, Ok(()))
        &&& step_result::<()>(fs, id as int, ready, r, Ok(ReplayProgress::Moved))
        &&& parse_local(fs, id, r, self.compare, a.slots, a.slots)
        &&& blank_op(fs, id, self.compare, self.test)
        &&& step_result::<()>(fs, id as int, self.test, self.branch, Ok(ReplayProgress::Moved))
        &&& if self.test.stack.last().value != 0 {
            &&& self.again is None
            &&& step_result::<()>(fs, id as int, self.branch, b.vm, Ok(ReplayProgress::Moved))
        } else {
            let (back, head) = self.again.unwrap();
            &&& self.again is Some
            &&& step_result::<()>(fs, id as int, self.branch, back, Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs, id as int, back, head, Ok(ReplayProgress::Moved))
            &&& step_result::<()>(fs, id as int, head, b.vm, Ok(ReplayProgress::Moved))
        }
        &&& b.id == id && b.slots == a.slots
        &&& self.next.heaps == self.start.heaps && self.next.callers == self.start.callers
    }

    proof fn advance(self, fs: Seq<Function>, id: usize)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs, id),
            self.start.active.id == id, self.start.active.vm.frame.pc == 74,
            self.start.active.vm.frame.base == self.start.active.vm.stack.len(),
            self.start.active.slots.len() == 7, self.start.heaps.len() > 0,
            self.start.heaps.last().valid(), self.start.active.slots[4].value <= usize::MAX,
            self.start.heaps.last().handle(self.start.active.slots[4].value as usize),
        ensures ({
            let a = self.start.active;
            let b = self.next.active;
            let n = self.start.heaps.last().words()[a.slots[4].value as int]@.len();
            &&& self.measure.stack == a.vm.stack.push(a.slots[4])
            &&& self.limit.stack == a.vm.stack.push(arg(n as u64))
            &&& self.limit.stack.last().value == n
            &&& b.id == id && b.slots == a.slots && b.vm.stack == a.vm.stack
            &&& b.vm.frame.base == a.vm.frame.base && b.vm.frame.depth == a.vm.frame.depth
            &&& self.next.heaps == self.start.heaps && self.next.callers == self.start.callers
            &&& if n == 5 {
                self.again is None && self.branch.frame.pc == 79
                    && b.vm.frame.pc == 83 && b.vm.fuel + 10 == a.vm.fuel
            } else {
                self.again is Some && self.branch.frame.pc == 81
                    && b.vm.frame.pc == 3 && b.vm.fuel + 11 == a.vm.fuel
            }
        }),
    {
        reveal(FieldCount::steps);
        let a = self.start.active;
        let stack = a.vm.stack;
        let h = &self.start.heaps.last();
        let t = a.slots[4];
        let n = h.words()[t.value as int]@.len();
        assert(h.words()[t.value as int].len() == n);
        let m = self.measure;
        let r = self.limit;
        assert(m.frame.pc == 75 && m.stack == stack.push(t));
        let k = Kind::Op(13);
        buffer_arity(k);
        let res = choose |res| #[trigger] buffer_completion(k, seq![], h, h,
            m.stack, r.stack, m.fuel, r.fuel, res, Ok(()));
        let args = m.stack.subrange(m.stack.len()-1, m.stack.len() as int);
        assert(args[0] == t && buffer_effect(k, seq![], h, h, args, res));
        assert(res == returned(n as u64));
        assert(ext_equal(m.stack.take(m.stack.len()-1), stack));
        assert(r.frame.pc == 76 && r.stack == stack.push(arg(n as u64)));
        assert(self.compare.frame.pc == 77 && self.compare.stack == r.stack.push(arg(5)));
        blank_binary(fs, id, self.compare, self.test, stack, arg(n as u64), arg(5), 10);
        assert(self.test.stack.drop_last() == stack);
        if n == 5 {
            assert(self.branch.frame.pc == 79);
        } else {
            assert(self.branch.frame.pc == 81);
            let (back, head) = self.again.unwrap();
            assert(back.frame.pc == 82 && head.frame.pc == 2);
        }
    }
}

/// Every cursor reached on this line sees the same line and comment limits.
proof fn suffix_stop(s: Seq<u8>, p: int, q: int, end: int, mode: Scan)
    requires 0 <= p <= q <= stop(s,p,end,mode), p <= end <= s.len(),
    ensures stop(s,q,end,mode) == stop(s,p,end,mode),
    decreases q-p,
{
    if p < q {
        extent(s, p, end, mode);
        assert(crate::business_input::continues(s[p], mode));
        suffix_stop(s, p+1, q, end, mode);
    }
}

pub struct FieldRound {
    pub lead: FieldLead,
    pub body: FieldBody,
    pub append: FieldAppend,
    pub count: FieldCount,
}

impl FieldTrace {
    spec fn word_ticks(self, p: int, n: nat) -> int
        decreases n,
    {
        if n == 0 { 0 } else {
            let cursor = cursor_at(p, self.log, (n-1) as nat);
            let lo = self.log[n-1][6] as int;
            let hi = self.log[n-1][1] as int;
            self.word_ticks(p, (n-1) as nat) + 83*(lo-cursor) + 75 + 3 + 86*(hi-lo)
                + (if hi == self.stop { 7int } else { 78 }) + 17 + (if n == 5 { 10int } else { 11 })
        }
    }

    /// PC 3 through arrival at PC 83. The fifth push bypasses the last blank scan.
    pub closed spec fn field_ticks(self, p: int) -> int {
        let n = self.log.len();
        self.word_ticks(p,n) + if self.tail is Some {
            83*(self.finish()-cursor_at(p,self.log,n)) + (if self.finish() == self.stop { 7int } else { 26 })
        } else { 0int }
    }
}

impl FieldRound {
    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint,
        run: FieldTrace, j: int) -> bool {
        let x = self.lead.heads.last();
        let y = self.body.heads.last();
        &&& self.lead.steps(fs,id,a) && x.active.vm.frame.pc == 33
        &&& self.body.steps(fs,id,x) && self.append.start == y
        &&& self.append.steps(fs,id) && self.count.start == self.append.next
        &&& self.count.steps(fs,id)
        &&& run.outer[j] == self.lead.visits.len() && run.inner[j] == self.body.visits.len()
        &&& run.starts[j] == crate::control::values(x.active.slots)
        &&& run.log[j] == crate::control::values(y.active.slots)
        &&& run.ids[j] == self.append.states[7].stack.last().value
        &&& run.heap[2*j+1] == self.append.copy && run.heap[2*j+2] == self.append.next.heaps.last()
    }

    proof fn advance(self, fs: Seq<Function>, id: usize, a: RowPoint, run: FieldTrace,
        j: int, s: Seq<u8>, p: int, src: u64, t: u64)
        requires scan_steps(fs, id), table_sites(fs[id as int].code@), self.steps(fs,id,a,run,j),
            0 <= j < 5, run.stop == line_limit(s,p), 0 <= p <= s.len(),
            FieldLead::ready(a,id,s,cursor_at(p,run.log,j as nat),run.stop as int),
            a.active.vm.frame.pc == 3, a.heaps.last() == run.heap[2*j],
            crate::control::values(a.active.slots) == run.frame(p,src,run.stop as int,t,j),
            a.active.slots[0].value == src, a.active.slots[4].value == t,
            field_table(&run.heap[2*j],src,t,s,p,content_limit(s,p),j as nat),
            p <= cursor_at(p,run.log,j as nat) <= content_limit(s,p),
            j > 0 ==> cursor_at(p,run.log,j as nat) == field_at(s,p,content_limit(s,p),(j-1) as nat).1,
        ensures ({
            let b = self.count.next;
            let hi = run.log[j][1] as int;
            let end = content_limit(s,p);
            &&& FieldLead::ready(b,id,s,hi,run.stop as int)
            &&& b.active.slots[0] == a.active.slots[0] && b.active.slots[4] == a.active.slots[4]
            &&& crate::control::values(b.active.slots) == run.log[j]
            &&& b.active.vm.frame.depth == a.active.vm.frame.depth && b.active.vm.stack == a.active.vm.stack
            &&& b.active.vm.frame.pc == if j == 4 { 83usize } else { 3usize }
            &&& b.callers == a.callers && b.heaps == a.heaps.push(run.heap[2*j+1]).push(run.heap[2*j+2])
            &&& run.heap[2*j+1].valid() && run.heap[2*j+2].valid()
            &&& p < hi <= end && hi == field_at(s,p,end,j as nat).1
            &&& field_table(&run.heap[2*j+2],src,t,s,p,end,(j+1) as nat)
            &&& b.active.vm.fuel + run.word_ticks(p,(j+1) as nat) == a.active.vm.fuel + run.word_ticks(p,j as nat)
            &&& b.active.vm.fuel < self.body.heads.last().active.vm.fuel < a.active.vm.fuel
            &&& ((j == 4) == (j+1 == run.log.len() && run.tail is None)) ==>
                one_word(fs,id,s,p,src,t,run,j)
        }),
    {
        reveal(FieldRound::steps);
        let lf = run.stop as int;
        let r = cursor_at(p,run.log,j as nat);
        suffix_stop(s,p,r,s.len() as int,Scan::Line);
        suffix_stop(s,p,r,lf,Scan::Content);
        self.lead.finish(fs,id,a,s,r,lf);
        let x = self.lead.heads.last();
        let q = leading_end(s,r);
        self.body.finish(fs,id,x,s,r,q,lf);
        let y = self.body.heads.last();
        let l = run.log[j];
        let hi = l[1] as int;
        assert(l.len() == 7 && l[6] == q && hi == q + source_field(s,r,0).len());
        assert(field_at(s,p,content_limit(s,p),j as nat) == (q,hi));
        self.append.advance(fs,id);
        let h = &run.heap[2*j];
        let copy = &run.heap[2*j+1];
        let next = &run.heap[2*j+2];
        let c = fs[id as int].code@;
        assert(l[0] == src && l[4] == t);
        extend_table(h,copy,next,l,s,p,content_limit(s,p),j as nat,run.ids[j],c);
        self.count.advance(fs,id);
        assert(self.count.next.heaps.last() == *next);
        assert(run.starts[j][1] == q && run.starts[j][5] == s[q]);
        self.lead.project(fs,id,a,s,r,lf);
        self.body.project(fs,id,x,s,r,q,lf);
        assert(word_walk(fs,id,h,s,run.frame(p,src,lf,t,j),run.starts[j],l,run.outer[j],run.inner[j]));
    }
}

pub struct FieldScan {
    pub words: Seq<FieldRound>,
    pub tail: Option<FieldLead>,
}

impl FieldScan {
    spec fn at(self, a: RowPoint, n: int) -> RowPoint {
        if n == 0 { a } else { self.words[n-1].count.next }
    }

    // A partial execution has complete records only for committed fields.
    // It need not have a final blank scan or a return instruction.
    #[verifier::opaque]
    spec fn rounds(self, fs: Seq<Function>, id: usize, a: RowPoint,
        run: FieldTrace) -> bool {
        let n = self.words.len();
        &&& run.log.len() == n && run.heap.len() == 2*n+1 && run.ids.len() == n
        &&& run.starts.len() == n && run.outer.len() == n && run.inner.len() == n
        &&& forall |j:int| 0 <= j < n ==> #[trigger] self.words[j].steps(fs,id,self.at(a,j),run,j)
            && self.at(a,j).active.vm.frame.pc == 3
    }

    #[verifier::opaque]
    pub closed spec fn steps(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint,
        run: FieldTrace) -> bool {
        let n = self.words.len();
        let last = self.at(a,n as int);
        &&& self.rounds(fs,id,a,run)
        &&& b.active.vm.frame.pc == 83
        &&& match self.tail {
            None => run.tail is None && b == last,
            Some(tail) => {
                &&& tail.steps(fs,id,last) && last.active.vm.frame.pc == 3 && b == tail.heads.last()
                &&& run.tail == Some((tail.visits.len(),crate::control::values(b.active.slots)))
            },
        }
    }

    spec fn initial(a: RowPoint, run: FieldTrace, id: usize,
        s: Seq<u8>, p: int, src: u64, t: u64) -> bool {
        &&& a.heaps == seq![run.heap[0]] && run.heap[0].valid()
        &&& field_table(&run.heap[0],src,t,s,p,content_limit(s,p),0)
        &&& a.active.vm.frame.pc == 3 && run.stop == line_limit(s,p)
        &&& FieldLead::ready(a,id,s,p,run.stop as int)
        &&& crate::control::values(a.active.slots) == entry_locals(src,p,run.stop as int,t)
    }

    proof fn prefix(self, fs: Seq<Function>, id: usize, a: RowPoint, run: FieldTrace,
        s: Seq<u8>, p: int, src: u64, t: u64, n: nat)
        requires scan_steps(fs,id), table_sites(fs[id as int].code@), self.rounds(fs,id,a,run),
            Self::initial(a,run,id,s,p,src,t), n <= self.words.len(),
        ensures ({
            let x = self.at(a,n as int);
            let r = cursor_at(p,run.log,n);
            let end = content_limit(s,p);
            &&& n <= 5 && p <= r <= end
            &&& n > 0 ==> r == field_at(s,p,end,(n-1) as nat).1
            &&& FieldLead::ready(x,id,s,r,run.stop as int)
            &&& x.active.slots[0].value == src && x.active.slots[4].value == t
            &&& crate::control::values(x.active.slots) == run.frame(p,src,run.stop as int,t,n as int)
            &&& x.active.vm.frame.depth == a.active.vm.frame.depth && x.active.vm.stack == a.active.vm.stack
            &&& x.active.vm.frame.pc == if n == 5 { 83usize } else { 3usize }
            &&& x.active.vm.fuel + run.word_ticks(p,n) == a.active.vm.fuel
            &&& n > 0 ==> x.active.vm.fuel < self.words[0].body.heads.last().active.vm.fuel
            &&& x.callers == a.callers && x.heaps == run.heap.take(2*(n as int)+1)
            &&& x.heaps.last() == run.heap[2*n as int]
            &&& field_table(&run.heap[2*n as int],src,t,s,p,end,n)
            &&& forall |j:int| 0 <= j <= 2*n ==> #[trigger] run.heap[j].valid()
            &&& forall |j:int| 0 <= j < n && ((j == 4) == (j+1 == run.log.len() && run.tail is None))
                ==> #[trigger] one_word(fs,id,s,p,src,t,run,j)
        }),
        decreases n,
    {
        reveal(FieldScan::rounds);
        let x = self.at(a,n as int);
        if n == 0 {
            assert(ext_equal(run.heap.take(1),a.heaps));
            assert(crate::control::values(a.active.slots)[0] == a.active.slots[0].value);
            assert(crate::control::values(a.active.slots)[4] == a.active.slots[4].value);
        } else {
            let j = n-1;
            self.prefix(fs,id,a,run,s,p,src,t,j as nat);
            let y = self.at(a,j);
            assert(self.words[j].steps(fs,id,y,run,j));
            assert(j < 5);
            self.words[j].advance(fs,id,y,run,j,s,p,src,t);
            assert(ext_equal(x.heaps,run.heap.take(2*(n as int)+1)));
            assert forall |k:int| 0 <= k < n && ((k == 4) == (k+1 == run.log.len() && run.tail is None))
                implies #[trigger] one_word(fs,id,s,p,src,t,run,k) by {
                if k == j { assert(one_word(fs,id,s,p,src,t,run,j)); }
            }
            assert forall |k:int| 0 <= k <= 2*n implies #[trigger] run.heap[k].valid() by {
                if k > 2*j { assert(k == 2*j+1 || k == 2*j+2); }
            }
        }
    }
}

impl FieldScan {
    proof fn finish(self, fs: Seq<Function>, id: usize, a: RowPoint, b: RowPoint, run: FieldTrace,
        s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap)
        requires scan_steps(fs,id), table_sites(fs[id as int].code@), self.steps(fs,id,a,b,run),
            Self::initial(a,run,id,s,p,src,t), token_bytes(before,src,s),
            run.entry.steps(fs,id,before,&run.heap[0],t),
        ensures field_execution(fs,id,s,p,src,t,before,run), b.active.id == id,
            b.active.slots.len() == 7,
            b.active.vm.frame.pc == 83 && b.active.vm.stack == a.active.vm.stack,
            b.active.vm.frame.depth == a.active.vm.frame.depth && b.active.vm.frame.base == a.active.vm.frame.base,
            b.callers == a.callers && b.heaps == run.heap,
            b.active.slots[4].value == t && crate::control::values(b.active.slots) == run.exit_slots(),
            b.active.vm.fuel + run.field_ticks(p) == a.active.vm.fuel,
            run.log.len() == self.words.len(),
            run.log.len() > 0 ==> self.words[0].steps(fs,id,a,run,0)
                && b.active.vm.fuel < self.words[0].body.heads.last().active.vm.fuel,
            run.log.len() == 0 ==> self.tail is Some && self.tail.unwrap().steps(fs,id,a)
                && b == self.tail.unwrap().heads.last(),
    {
        reveal(FieldScan::steps);
        reveal(FieldScan::rounds);
        let n = self.words.len();
        self.prefix(fs,id,a,run,s,p,src,t,n);
        let x = self.at(a,n as int);
        let r = cursor_at(p,run.log,n);
        assert(ext_equal(x.heaps,run.heap));
        if self.tail is Some {
            let tail = self.tail.unwrap();
            suffix_stop(s,p,r,s.len() as int,Scan::Line);
            tail.finish(fs,id,x,s,r,run.stop as int);
            tail.project(fs,id,x,s,r,run.stop as int);
            let q = leading_end(s,r);
            assert(run.finish() == q);
            assert(q == run.stop || s[q] == 35);
            assert(run.tail.unwrap().1[1] == run.stop || run.tail.unwrap().1[5] == 35);
        } else {
            assert(n == 5);
        }
        assert forall |j:int| 0 <= j < n implies #[trigger] one_word(fs,id,s,p,src,t,run,j) by {
            assert((j == 4) == (j+1 == run.log.len() && run.tail is None));
        }
        if n > 0 { assert(self.words[0].steps(fs,id,self.at(a,0),run,0)); }
    }
}

/// From the parser call through every table write to the caller continuation.
pub struct FieldReturn {
    pub line_call: LineCall,
    pub setup: FieldSetup,
    pub caller: RowPoint,
    pub entered: RowPoint,
    pub scan: FieldScan,
    pub load: RowFrame,
    pub exit: RowPoint,
    pub resumed: RowPoint,
}

impl FieldReturn {
    pub open spec fn lead(self) -> FieldLead {
        if self.scan.words.len() == 0 { self.scan.tail.unwrap() } else { self.scan.words[0].lead }
    }

    pub open spec fn body(self) -> Option<FieldBody> {
        if self.scan.words.len() == 0 { None } else { Some(self.scan.words[0].body) }
    }

    pub open spec fn begin(self, run: FieldTrace) -> RowPoint {
        RowPoint {
            active: RowFrame { vm: run.entry.first, ..run.entry.head },
            heaps: seq![run.heap[0]],
            callers: self.entered.callers,
        }
    }

    #[verifier::opaque]
    pub closed spec fn called(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        frame: Seq<u64>, run: FieldTrace,
        before: &ReplayHeap) -> bool {
        let p = self.caller.active;
        let a = self.entered.active;
        &&& p.id == parse && self.setup.states[5] == p.vm
        &&& self.line_call.scan == run.line
        &&& self.line_call.observed(fs, parse, line, frame, before, self.setup, self.caller)
        &&& self.setup.locals(fs, parse, p.slots, 5)
        &&& self.caller.call(fs, self.entered) && a.id == fields && a == run.entry.start
    }

    /// The call already binds the source and line limit when the first
    /// allocation fails. No table handle or post-allocation heap is needed.
    proof fn before_table(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, before: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int)
        requires field_sites(fs, parse, line, fields, row), frame.len() == 8,
            frame[0] == src, frame[3] == p, token_bytes(before, src, s), 0 <= p <= s.len(),
            run.line.steps(fs, line, before, src, p, run.line_visits, run.stop),
            self.called(fs, parse, line, fields, frame, run, before),
        ensures run.stop == line_limit(s,p),
            self.setup.old == self.line_call.caller.active.slots,
            self.line_call.caller.active.slots.len() == 8,
            self.line_call.scan.end.slots.len() == 2,
            self.setup.states[0].stack.last() == self.line_call.scan.end.slots[1],
            self.entered.heaps.len() > 0,
            self.caller.active.vm.frame.pc == 25, self.caller.call(fs, self.entered),
            self.entered.active == run.entry.start, self.entered.active.id == fields,
            crate::control::values(self.caller.active.slots) == frame.update(5, run.stop),
            self.caller.callers == self.line_call.caller.callers,
            self.entered.heaps == self.line_call.caller.heaps && self.entered.heaps.last() == *before,
            self.entered.active.vm.stack == self.line_call.start.stack,
            self.entered.active.vm.fuel + 14 + 30*(run.stop-p)
                + (if run.stop == s.len() { 11int } else { 23int }) == self.line_call.start.fuel,
            self.caller.active.slots == self.line_call.caller.active.slots.update(5, self.line_call.scan.end.slots[1]),
            ({
                let a = self.entered.active;
                let start = self.setup.states[0];
                &&& a.vm.frame.pc == 0 && a.vm.frame.base == a.vm.stack.len() && a.slots.len() == 7
                &&& a.slots[0] == self.setup.old[0] && a.slots[1] == self.setup.old[3]
                &&& a.slots[2] == start.stack.last()
                &&& a.slots[3] == ReplayWord { value: 1, origin: None }
                &&& a.slots[5] == arg(0) && a.slots[6] == arg(0)
                &&& a.vm.fuel + 9 == start.fuel && a.vm.stack == start.stack.drop_last()
                &&& self.caller.active.slots == self.setup.old.update(5, start.stack.last())
                &&& a.slots[0].value == frame[0] && a.slots[1].value == frame[3]
                &&& a.slots[2].value == run.stop && a.slots[3].value == 1
                &&& a.vm.fuel + 4 == self.caller.active.vm.fuel
                &&& a.vm.stack == self.caller.active.vm.stack.take(self.caller.active.vm.frame.base as int)
            }),
    {
        reveal(FieldReturn::called);
        self.line_call.resume(fs, parse, line, fields, row, frame, before, self.setup,
            self.caller, s, src, p, run);
        let a = self.entered.active;
        let b = self.caller.active;
        self.setup.replay(fs, parse, line, fields, row, frame, run.stop, b.slots, 5);
        let start = self.setup.states[0];
        let base = start.frame.base as int;
        assert(b.vm.frame.pc == 25 && b.vm.stack.len() == base + 4);
        assert(ext_equal(b.vm.stack.take(base), start.stack.drop_last()));
        assert(a.slots[0] == b.vm.stack[base] && a.slots[1] == b.vm.stack[base+1]);
        assert(a.slots[2] == b.vm.stack[base+2] && a.slots[3] == b.vm.stack[base+3]);
        assert(a.slots[5] == arg(0) && a.slots[6] == arg(0));
        run.line.finish(fs, parse, line, fields, row, before, s, src, p, run.line_visits, run.stop);
    }

    // Replay until the field table exists, even if no scan ever returns.
    proof fn start_scan(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64,
        before: &ReplayHeap, s: Seq<u8>, src: u64, p: int)
        requires field_sites(fs, parse, line, fields, row), frame.len() == 8,
            frame[0] == src, frame[3] == p, token_bytes(before, src, s), 0 <= p <= s.len(),
            run.line.steps(fs, line, before, src, p, run.line_visits, run.stop),
            run.heap.len() > 0, run.heap[0].valid(),
            run.entry.steps(fs, fields, before, &run.heap[0], t),
            self.called(fs, parse, line, fields, frame, run, before),
        ensures FieldScan::initial(self.begin(run), run, fields, s, p, src, t),
            run.stop == line_limit(s,p), t == before.words().len(),
            self.caller.active.vm.frame.pc == 25, self.caller.call(fs, self.entered),
            self.entered.active == run.entry.start, self.entered.active.id == fields,
            crate::control::values(self.caller.active.slots) == frame.update(5, run.stop),
            run.entry.first.fuel + 4 == self.entered.active.vm.fuel,
            run.entry.first.stack == self.entered.active.vm.stack,
            run.entry.first.frame.pc == 3 && run.entry.head.vm.frame.pc == 2,
            run.entry.head.slots == self.entered.active.slots.update(4,
                ReplayWord { value: t, origin: None }),
            crate::control::values(run.entry.head.slots)
                == seq![src, p as u64, run.stop, 1u64, t, 0u64, 0u64],
            self.caller.callers == self.line_call.caller.callers,
            self.entered.heaps == self.line_call.caller.heaps && self.entered.heaps.last() == *before,
            self.entered.active.vm.stack == self.line_call.start.stack,
            self.entered.active.vm.fuel + 14 + 30*(run.stop-p)
                + (if run.stop == s.len() { 11int } else { 23int }) == self.line_call.start.fuel,
            self.caller.active.slots == self.line_call.caller.active.slots.update(5, self.line_call.scan.end.slots[1]),
            ({
                let a = self.entered.active;
                let start = self.setup.states[0];
                &&& a.slots[0] == self.setup.old[0] && a.slots[1] == self.setup.old[3]
                &&& a.slots[2] == start.stack.last()
                &&& a.slots[3] == ReplayWord { value: 1, origin: None }
                &&& a.vm.fuel + 9 == start.fuel && a.vm.stack == start.stack.drop_last()
                &&& self.caller.active.slots == self.setup.old.update(5, start.stack.last())
                &&& a.slots[0].value == frame[0] && a.slots[1].value == frame[3]
                &&& a.slots[2].value == run.stop && a.slots[3].value == 1
                &&& a.vm.fuel + 4 == self.caller.active.vm.fuel
                &&& a.vm.stack == self.caller.active.vm.stack.take(self.caller.active.vm.frame.base as int)
            }),
    {
        self.before_table(fs, parse, line, fields, row, frame, run, before, s, src, p);
        run.entry.replay(fs, fields, before, &run.heap[0], t);
        let p = self.caller.active;
        assert(ext_equal(crate::control::values(run.entry.head.slots),
            entry_locals(src, frame[3] as int, run.stop as int, t)));
        assert(run.entry.head.slots.len() == 7);
        let h = &run.heap[0];
        let r = choose |r| #[trigger] crate::procedure::issued(r) == returned(t)
            && before.allocate_effect(h, seq![], r);
        assert(r is Ok);
        assert(h.words()[src as int] == before.words()[src as int]);
        assert(token_bytes(h, src, s));
        run.line.finish(fs, parse, line, fields, row, before, s, src, frame[3] as int,
            run.line_visits, run.stop);
        assert(run.entry.head.slots[1].value == frame[3]);
        assert(run.entry.head.slots[2].value == run.stop);
        assert(self.begin(run).heaps.last() == *h);
        assert(self.begin(run).active.slots[0].value == src);
        assert(self.begin(run).active.slots[3].value == 1);
        extent(s, frame[3] as int, s.len() as int, Scan::Line);
        assert(run.stop <= s.len());
        assert(FieldLead::ready(self.begin(run), fields, s, frame[3] as int, run.stop as int));
        let init = self.begin(run);
        let pos = frame[3] as int;
        extent(s, pos, run.stop as int, Scan::Content);
        assert(h.words()[t as int]@.len() == 0);
        assert(field_table(h,src,t,s,pos,content_limit(s,pos),0));
        assert(FieldScan::initial(init,run,fields,s,pos,src,t));
    }

    #[verifier::opaque]
    pub open spec fn observed(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        frame: Seq<u64>, run: FieldTrace, store: ReplayState, old: Seq<ReplayWord>,
        before: &ReplayHeap) -> bool {
        let b = self.load;
        let c = self.exit.active;
        &&& self.called(fs, parse, line, fields, frame, run, before)
        &&& self.scan.steps(fs, fields, self.begin(run), RowPoint {
            active: b, heaps: run.heap, callers: self.entered.callers,
        }, run)
        &&& self.exit.callers == self.entered.callers && self.exit.heaps == run.heap
        &&& c.id == fields && parse_local(fs, fields, b.vm, c.vm, b.slots, c.slots)
        &&& self.exit.resume(fs, self.resumed)
        &&& self.resumed.active.vm == store && self.resumed.active.slots == old
    }

    // The current field need not be copied. Only earlier rounds are complete.
    #[verifier::opaque]
    pub closed spec fn scanning(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        frame: Seq<u64>, run: FieldTrace, before: &ReplayHeap, lead: FieldLead, body: FieldBody) -> bool {
        let a = self.begin(run);
        let x = self.scan.at(a, self.scan.words.len() as int);
        &&& self.called(fs,parse,line,fields,frame,run,before)
        &&& self.scan.rounds(fs,fields,a,run)
        &&& lead.steps(fs,fields,x) && x.active.vm.frame.pc == 3
        &&& lead.heads.last().active.vm.frame.pc == 33
        &&& body.steps(fs,fields,lead.heads.last())
    }

    /// From parse PC 17 to the actual start of the copying instructions.
    proof fn copy_entry(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64,
        before: &ReplayHeap, s: Seq<u8>, src: u64, p: int, lead: FieldLead, body: FieldBody)
        requires field_sites(fs, parse, line, fields, row), frame.len() == 8,
            frame[0] == src, frame[3] == p, token_bytes(before, src, s), 0 <= p <= s.len(),
            run.line.steps(fs, line, before, src, p, run.line_visits, run.stop),
            run.heap.len() > 0, run.heap[0].valid(),
            run.entry.steps(fs, fields, before, &run.heap[0], t),
            self.scanning(fs,parse,line,fields,frame,run,before,lead,body),
        ensures ({
            let y = body.heads.last();
            let v = y.active.vm;
            let l = y.active.slots;
            let j = self.scan.words.len();
            let r = cursor_at(p,run.log,j);
            let lo = l[6].value as int;
            let hi = l[1].value as int;
            &&& j == run.log.len() && j < 5 && body.heads.len() > 0
            &&& run.stop == line_limit(s,p) && t == before.words().len()
            &&& y.active.id == fields && v.frame.pc == 66 && v.frame.base == v.stack.len()
            &&& v.stack == self.line_call.start.stack && y.callers == self.entered.callers
            &&& l.len() == 7 && l[0].value == src && l[4].value == t
            &&& y.heaps == run.heap && y.heaps.len() == 2*j+1
            &&& field_table(&y.heaps.last(),src,t,s,p,content_limit(s,p),j)
            &&& p <= r <= lo < hi <= run.stop <= s.len()
            &&& (lo,hi) == field_at(s,p,content_limit(s,p),j)
            &&& s.subrange(lo,hi) == source_field(s,p,j)
            &&& v.fuel + run.word_ticks(p,j) + 83*(lo-r) + 75 + first_scan_cost(s,r)
                + 18 + 30*(run.stop-p) + (if run.stop == s.len() { 11int } else { 23int })
                == self.line_call.start.fuel
        }),
    {
        reveal(FieldReturn::scanning);
        reveal(FieldScan::rounds);
        self.start_scan(fs,parse,line,fields,row,frame,run,t,before,s,src,p);
        let a = self.begin(run);
        let j = self.scan.words.len();
        self.scan.prefix(fs,fields,a,run,s,p,src,t,j);
        let r = cursor_at(p,run.log,j);
        let lf = run.stop as int;
        suffix_stop(s,p,r,s.len() as int,Scan::Line);
        suffix_stop(s,p,r,lf,Scan::Content);
        let x = self.scan.at(a,j as int);
        lead.finish(fs,fields,x,s,r,lf);
        let q = leading_end(s,r);
        body.finish(fs,fields,lead.heads.last(),s,r,q,lf);
        let hi = body.heads.last().active.slots[1].value as int;
        assert(field_at(s,p,content_limit(s,p),j) == (q,hi));
        assert(ext_equal(x.heaps, run.heap));
        reveal(FieldBody::steps);
    }

    pub proof fn resume_table(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64, store: ReplayState, old: Seq<ReplayWord>,
        before: &ReplayHeap, s: Seq<u8>, src: u64, p: int)
        requires field_sites(fs, parse, line, fields, row), frame.len() == 8,
            frame[0] == src, frame[3] == p, token_bytes(before, src, s), 0 <= p <= s.len(),
            run.line.steps(fs, line, before, src, p, run.line_visits, run.stop),
            run.heap.len() > 0, run.heap[0].valid(),
            run.entry.steps(fs, fields, before, &run.heap[0], t),
            self.observed(fs, parse, line, fields, frame, run, store, old, before),
        ensures front_execution(fs, line, fields, s, p, src, t, before, run),
            self.load.vm.fuel + run.field_ticks(p) == run.entry.first.fuel,
            store.frame.pc == 26, store.stack.len() == store.frame.base + 1,
            store.stack.last().value == t, store.stack == self.entered.active.vm.stack.push(self.load.slots[4]),
            crate::control::values(old) == frame.update(5, run.stop),
            store.fuel + 1 == self.load.vm.fuel, self.exit.active.vm.frame.pc == 84,
            run.stop == line_limit(s, p),
            ({
                let q = leading_end(s, p);
                let x = self.lead().heads.last();
                &&& p <= q <= run.stop <= s.len() && self.lead().visits.len() == q-p+1
                &&& x.active.slots[1].value == q && x.active.slots[4].value == t
                &&& q < run.stop ==> x.active.slots[5].value == s[q]
                &&& self.load.vm.fuel <= x.active.vm.fuel
                &&& x.active.vm.fuel + 83*(q-p) + (if q == run.stop { 7int }
                    else if s[q] == 35 { 26 } else { 75 }) == run.entry.first.fuel
                &&& x.active.vm.stack == run.entry.first.stack
                &&& x.heaps == seq![run.heap[0]] && x.callers == self.entered.callers
                &&& if q == run.stop || s[q] == 35 {
                    x.active == self.load && self.load.vm.frame.pc == 83 && run.heap.len() == 1
                } else {
                    let y = self.body().unwrap().heads.last().active;
                    let h = q + source_field(s, p, 0).len();
                    &&& x.active.vm.frame.pc == 33 && self.body() is Some
                    &&& q < h <= run.stop && y.vm.frame.pc == 66
                    &&& y.slots[1].value == h && y.slots[6].value == q
                    &&& s.subrange(q,h) == source_field(s,p,0) && self.load.vm.fuel <= y.vm.fuel
                    &&& y.vm.fuel + 3 + 86*(h-q) + (if h == run.stop {7int} else {78})
                        == x.active.vm.fuel
                }
            }),
            run.entry.first.fuel + 4 == self.entered.active.vm.fuel,
            run.entry.first.stack == self.entered.active.vm.stack,
            run.entry.first.frame.pc == 3 && run.entry.head.vm.frame.pc == 2,
            run.entry.head.slots == self.entered.active.slots.update(4,
                ReplayWord { value: t, origin: None }),
            crate::control::values(run.entry.head.slots)
                == seq![src, p as u64, run.stop, 1u64, t, 0u64, 0u64],
            self.resumed.callers == self.caller.callers, old == self.caller.active.slots,
            self.resumed.callers == self.line_call.caller.callers,
            self.entered.heaps == self.line_call.caller.heaps && self.entered.heaps.last() == *before,
            self.entered.active.vm.stack == self.line_call.start.stack,
            self.entered.active.vm.fuel + 14 + 30*(run.stop-p)
                + (if run.stop == s.len() { 11int } else { 23int }) == self.line_call.start.fuel,
            old == self.line_call.caller.active.slots.update(5, self.line_call.scan.end.slots[1]),
            ({
                let a = self.entered.active;
                let start = self.setup.states[0];
                &&& a.slots[0] == self.setup.old[0] && a.slots[1] == self.setup.old[3]
                &&& a.slots[2] == start.stack.last()
                &&& a.slots[3] == ReplayWord { value: 1, origin: None }
                &&& a.vm.fuel + 9 == start.fuel && a.vm.stack == start.stack.drop_last()
                &&& old == self.setup.old.update(5, start.stack.last())
                &&& a.slots[0].value == frame[0] && a.slots[1].value == frame[3]
                &&& a.slots[2].value == run.stop && a.slots[3].value == 1
                &&& a.vm.fuel + 4 == self.caller.active.vm.fuel
                &&& a.vm.stack == self.caller.active.vm.stack.take(store.frame.base as int)
            }),
    {
        reveal(FieldReturn::observed);
        self.start_scan(fs,parse,line,fields,row,frame,run,t,before,s,src,p);
        let p = self.caller.active;
        let a = self.entered.active;
        let b = self.load;
        let c = self.exit.active;
        let init = self.begin(run);
        let pos = frame[3] as int;
        let end = RowPoint { active: b, heaps: run.heap, callers: self.entered.callers };
        self.scan.finish(fs,fields,init,end,run,s,pos,src,t,before);
        reveal(FieldRound::steps);
        reveal(FieldLead::steps);
        assert(self.lead().steps(fs,fields,init));
        assert(self.lead().heads.len() > 0);
        self.lead().finish(fs, fields, self.begin(run), s, frame[3] as int, run.stop as int);
        if self.lead().heads.last().active.vm.frame.pc == 83 {
            assert(b == self.lead().heads.last().active);
            assert(b.slots[4].value == t);
        } else {
            let q = leading_end(s, frame[3] as int);
            self.body().unwrap().finish(fs, fields, self.lead().heads.last(), s,
                frame[3] as int, q, run.stop as int);
        }
        assert(dispatch(fs[parse as int].code@, frame, run.stop, t, false, line, fields, row));
        assert(a.vm.frame.base == p.vm.frame.base);
        assert(self.exit.callers.last() == p);
        assert(self.exit.callers.drop_last() == self.caller.callers);
        assert(crate::control::values(b.slots)[4] == b.slots[4].value);
        assert(c.vm.stack == b.vm.stack.push(b.slots[4]));
        assert(c.vm.frame.pc == 84);
        assert(store.stack == c.vm.stack);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
use crate::procedure::{BufferFault, DataFault};
use crate::control::{Fault, LocalFault, local_status};
use crate::buffer_rules::{HeapFault, HANDLE_LIMIT, MEMORY_BYTES, WORD_BYTES};

impl FieldReturn {
    /// The table buffer may exist even when its handle cannot be returned.
    pub proof fn table_result(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, before: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int, after: &ReplayHeap, post: Seq<ReplayWord>, left: usize,
        out: Result<(), DataFault<BufferFault>>)
        requires field_sites(fs, parse, line, fields, row), frame.len() == 8,
            frame[0] == src, frame[3] == p, token_bytes(before, src, s), 0 <= p <= s.len(),
            run.line.steps(fs, line, before, src, p, run.line_visits, run.stop),
            self.called(fs, parse, line, fields, frame, run, before), after.valid(),
            ({
                let a = self.entered.active;
                buffer_transition(a.kind(fs), seq![], before, after,
                    a.vm.frame.base, a.vm.stack, post, a.vm.fuel, left, out)
            }),
        ensures ({
            let a = self.entered.active;
            let f = a.vm.fuel;
            let stack = self.line_call.start.stack;
            let n = before.words().len();
            &&& a.id == fields && a.vm.frame.pc == 0 && a.vm.stack == stack
            &&& a.slots[0] == self.line_call.caller.active.slots[0] && a.slots[0].value == src
            &&& a.slots[1] == self.line_call.caller.active.slots[3] && a.slots[1].value == p
            &&& a.slots[2] == self.line_call.scan.end.slots[1] && a.slots[2].value == line_limit(s,p)
            &&& a.slots[3] == ReplayWord { value: 1, origin: None }
            &&& self.entered.heaps.last() == *before && token_bytes(after, src, s)
            &&& f + 14 + 30*(run.stop-p) + (if run.stop == s.len() {11int} else {23int})
                == self.line_call.start.fuel
            &&& after.used() == before.used() && after.active() == before.active()
            &&& after.high() == before.high()
            &&& post == if out.is_ok() {
                stack.push(ReplayWord { value: n as u64, origin: None })
            } else { stack }
            &&& if f == 0 {
                *after == *before && left == 0 && out == Err(DataFault::Take(Fault::Fuel))
            } else if n > HANDLE_LIMIT {
                after.words() == before.words() && left+1 == f
                    && out == Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles)))
            } else {
                &&& before.added(after, seq![])
                &&& out == if f == 1 { Err(DataFault::Output(Fault::Fuel)) }
                    else if stack.len() >= 16384 { Err(DataFault::Output(Fault::Stack)) }
                    else { Ok(()) }
                &&& left + (if f == 1 {1int} else {2int}) == f
            }
        }),
    {
        self.before_table(fs, parse, line, fields, row, frame, run, before, s, src, p);
        let a = self.entered.active;
        let k = Kind::Op(12);
        crate::buffer_rules::replay_limits();
        crate::audit_rules::buffer_rows();
        buffer_arity(k);
        assert(a.kind(fs) == k);
        assert(a.slots[0] == self.line_call.caller.active.slots[0]);
        assert(a.slots[1] == self.line_call.caller.active.slots[3]);
        assert(a.slots[2] == self.line_call.scan.end.slots[1]);
        assert(crate::procedure::can_invoke(k, PRIMITIVES@, before.words().len() as usize,
            a.vm.frame.base, a.vm.stack, a.vm.fuel) == (a.vm.fuel > 0));
        if a.vm.fuel > 0 {
            let r = choose |r| #[trigger] buffer_completion(k, seq![], before, after,
                a.vm.stack, post, a.vm.fuel, left, r, out);
            let handle = choose |handle| #[trigger] crate::procedure::issued(handle) == r
                && before.allocate_effect(after, seq![], handle);
            if before.words().len() > HANDLE_LIMIT {
                assert(handle == Err(HeapFault::Handles));
                assert(out == Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles))));
            } else {
                assert(handle is Ok && r == returned(before.words().len() as u64));
                assert(ext_equal(after.words()[before.words().len() as int]@, seq![]));
                assert(before.added(after, seq![]));
                assert(after.high() == before.high());
                if a.vm.fuel == 1 {
                    assert(out == Err(DataFault::Output(Fault::Fuel)));
                } else if a.vm.stack.len() >= 16384 {
                    assert(out == Err(DataFault::Output(Fault::Stack)));
                } else { assert(out == Ok(())); }
            }
        } else {
            assert(out == Err(DataFault::Take(Fault::Fuel)));
            assert(left == 0);
        }
        assert(ext_equal(a.vm.stack.take(a.vm.stack.len() as int), a.vm.stack));
        assert(after.words()[src as int] == before.words()[src as int]);
        assert(token_bytes(after, src, s));
    }
}

impl FieldAppend {
    // Feed the partial scan directly into the buffer checks. No PC, source
    // range, stack height or handle on the failed field is a premise.
    pub closed spec fn reaching_copy(fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64, before: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int, ret: FieldReturn, lead: FieldLead, body: FieldBody) -> bool {
        &&& field_sites(fs, parse, line, fields, row) && frame.len() == 8
        &&& frame[0] == src && frame[3] == p && token_bytes(before,src,s) && 0 <= p <= s.len()
        &&& run.line.steps(fs,line,before,src,p,run.line_visits,run.stop)
        &&& run.heap.len() > 0 && run.heap[0].valid()
        &&& run.entry.steps(fs,fields,before,&run.heap[0],t)
        &&& ret.scanning(fs,parse,line,fields,frame,run,before,lead,body)
    }

    pub closed spec fn ticks_to_copy(s: Seq<u8>, p: int, run: FieldTrace) -> int {
        let j = run.log.len();
        let r = cursor_at(p,run.log,j);
        let lo = field_at(s,p,content_limit(s,p),j).0;
        run.word_ticks(p,j) + 83*(lo-r) + 75 + first_scan_cost(s,r)
            + 18 + 30*(run.stop-p) + (if run.stop == s.len() { 11int } else { 23int })
    }

    pub proof fn load_status(fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64, before: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int, ret: FieldReturn, lead: FieldLead, body: FieldBody,
        v: Seq<ReplayState>, n: int, op: Local)
        requires Self::reaching_copy(fs,parse,line,fields,row,frame,run,t,before,s,src,p,ret,lead,body),
            Self::loads(fs,fields,body.heads.last(),v,n), n < 5,
            fs[fields as int].code@[v[n].frame.pc as int].kind == Kind::Local(op),
        ensures ({
            let y = body.heads.last();
            let a = y.active.vm;
            let l = y.active.slots;
            let args = a.stack.push(l[4]).push(l[0]).push(l[6]).push(l[1]).push(l[6]);
            let m = v[n];
            &&& m.frame.pc == 66+n && m.frame.base == a.stack.len()
            &&& m.stack == args.take(a.stack.len()+n)
            &&& m.fuel+n+Self::ticks_to_copy(s,p,run) == ret.line_call.start.fuel
            &&& local_status(op,l.len(),m.frame.base,m.stack.len(),m.fuel) ==
                if m.fuel == 0 { Err(LocalFault::Fuel) }
                else if m.stack.len() >= 16384 { Err(LocalFault::Overflow) } else { Ok(()) }
        }),
    {
        ret.copy_entry(fs,parse,line,fields,row,frame,run,t,before,s,src,p,lead,body);
        let a = v[0];
        let l = body.heads.last().active.slots;
        let args = a.stack.push(l[4]).push(l[0]).push(l[6]).push(l[1]).push(l[6]);
        assert(0 <= n <= 4);
        assert(ext_equal(v[n].stack, args.take(a.stack.len()+n)));
    }

    pub proof fn length_fault(fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64, before: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int, ret: FieldReturn, lead: FieldLead, body: FieldBody, v: Seq<ReplayState>,
        prev: &crate::scalar_closure::ReplaySegment, next: &crate::scalar_closure::ReplaySegment,
        post: Seq<ReplayWord>, left: usize, out: crate::procedure::NumericStatus)
        requires Self::reaching_copy(fs,parse,line,fields,row,frame,run,t,before,s,src,p,ret,lead,body),
            Self::loads(fs,fields,body.heads.last(),v,5), v[5].fuel < 4,
            crate::procedure::numeric_instruction(1,prev,next,v[5].frame.base,v[5].stack,
                post,v[5].fuel,left,out),
        ensures ({
            let l = body.heads.last().active.slots;
            let args = v[0].stack.push(l[4]).push(l[0]).push(l[6]);
            let m = v[5];
            &&& m.frame.pc == 71 && fs[fields as int].code@[71].kind == Kind::Op(1)
            &&& m.stack == args.push(l[1]).push(l[6])
            &&& m.fuel+5+Self::ticks_to_copy(s,p,run) == ret.line_call.start.fuel && left == 0
            &&& if m.fuel < 3 {
                &&& out == (Err(DataFault::Take(Fault::Fuel)),None) && *next == *prev
                &&& post == if m.fuel == 2 { args.push(l[1]) } else { m.stack }
            } else {
                &&& post == args
                &&& if out.1.is_some() { out.0 == Err(DataFault::Output(Fault::Fuel)) }
                    else { matches!(out.0,Err(DataFault::Host(crate::procedure::NumericFault::Seal(_))))
                        && *next == *prev }
            }
        }),
    {
        ret.copy_entry(fs,parse,line,fields,row,frame,run,t,before,s,src,p,lead,body);
        let l = body.heads.last().active.slots;
        let args = v[0].stack.push(l[4]).push(l[0]).push(l[6]);
        let m = v[5];
        assert(m.stack == args.push(l[1]).push(l[6]));
        crate::audit_rules::numeric_row(1);
        if m.fuel < 3 {
            assert(ext_equal(m.stack.take(m.stack.len() as int), m.stack));
            assert(ext_equal(m.stack.take(m.stack.len()-1), args.push(l[1])));
        } else {
            assert(ext_equal(m.stack.take(m.stack.len()-2), args));
            let r = choose |r| #[trigger] crate::procedure::numeric_completion(1,prev,next,
                m.stack,post,m.fuel,left,r,out);
            match r { Ok((_,None)) => { assert(false); }, _ => {} }
        }
    }

    pub proof fn copy_field(fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64, before: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int, ret: FieldReturn, lead: FieldLead, body: FieldBody,
        v: Seq<ReplayState>, after: &ReplayHeap, post: Seq<ReplayWord>, left: usize,
        out: Result<(), DataFault<BufferFault>>)
        requires Self::reaching_copy(fs,parse,line,fields,row,frame,run,t,before,s,src,p,ret,lead,body),
            Self::prepare(fs,fields,body.heads.last(),v),
            buffer_transition(fs[fields as int].code@[v[6].frame.pc as int].kind, seq![],
                &run.heap.last(), after, v[6].frame.base, v[6].stack, post, v[6].fuel, left, out),
        ensures ({
            let m = v[6];
            let h = &run.heap.last();
            let j = run.log.len();
            let token = source_field(s,p,j);
            let free = MEMORY_BYTES / WORD_BYTES - h.used();
            let copied = if token.len() > free { free } else { token.len() as int };
            let idx = h.words().len() as int;
            &&& j < 5 && token.len() > 0 && h.words()[t as int]@.len() == j
            &&& m.frame.pc == 72 && m.stack.last().value == token.len()
            &&& m.fuel + 9 + Self::ticks_to_copy(s,p,run) == ret.line_call.start.fuel
            &&& if m.fuel < 4 {
                out == Err(DataFault::Take(Fault::Fuel)) && left == 0 && *after == *h
            } else if idx > HANDLE_LIMIT {
                out == Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles))) && *after == *h
            } else {
                &&& after.words().len() == idx+1 && after.used() == h.used()+copied
                &&& after.words()[t as int] == h.words()[t as int]
                &&& after.words()[idx]@.len() == copied
                &&& forall |k:int| 0 <= k < copied ==> #[trigger] after.words()[idx]@[k] == token[k] as u64
                &&& out == if token.len() > free { Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells))) }
                    else if m.fuel == 4 { Err(DataFault::Output(Fault::Fuel)) } else { Ok(()) }
            }
        }),
    {
        ret.copy_entry(fs,parse,line,fields,row,frame,run,t,before,s,src,p,lead,body);
        let y = body.heads.last();
        let h = &run.heap.last();
        let j = run.log.len();
        let lo = y.active.slots[6].value as int;
        let hi = y.active.slots[1].value as int;
        Self::slice_result(fs,parse,line,fields,row,y,v,after,post,left,out);
        if v[6].fuel >= 4 && h.words().len() <= HANDLE_LIMIT {
            let idx = h.words().len() as int;
            let free = MEMORY_BYTES / WORD_BYTES - h.used();
            let end = if hi-lo > free { lo+free } else { hi };
            assert(h.added(after,h.words()[src as int]@.subrange(lo,end)));
            assert forall |k:int| 0 <= k < end-lo implies
                #[trigger] after.words()[idx]@[k] == source_field(s,p,j)[k] as u64 by {
                assert(after.words()[idx]@[k] == h.words()[src as int]@[lo+k]);
                assert(source_field(s,p,j)[k] == s[lo+k]);
            }
        }
    }

    pub proof fn insert_field(fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, run: FieldTrace, t: u64, before: &ReplayHeap, s: Seq<u8>,
        src: u64, p: int, ret: FieldReturn, lead: FieldLead, body: FieldBody,
        v: Seq<ReplayState>, copy: &ReplayHeap, after: &ReplayHeap,
        post: Seq<ReplayWord>, left: usize, out: Result<(), DataFault<BufferFault>>)
        requires Self::reaching_copy(fs,parse,line,fields,row,frame,run,t,before,s,src,p,ret,lead,body),
            Self::sliced(fs,fields,body.heads.last(),v,copy),
            buffer_transition(fs[fields as int].code@[v[7].frame.pc as int].kind, seq![],
                copy, after, v[7].frame.base, v[7].stack, post, v[7].fuel, left, out),
        ensures ({
            let m = v[7];
            let h = &run.heap.last();
            let j = run.log.len();
            let token = h.words().len() as u64;
            &&& j < 5 && h.words()[t as int]@.len() == j
            &&& m.frame.pc == 73 && m.fuel + 14 + Self::ticks_to_copy(s,p,run) == ret.line_call.start.fuel
            &&& token_bytes(copy,token,source_field(s,p,j))
            &&& copy.words()[t as int] == h.words()[t as int]
            &&& out.is_err() ==> *after == *copy
            &&& if m.fuel < 3 {
                out == Err(DataFault::Take(Fault::Fuel)) && left == 0
            } else if copy.used() >= MEMORY_BYTES / WORD_BYTES {
                out == Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))
            } else {
                &&& out == Ok(()) && left + 17 + Self::ticks_to_copy(s,p,run) == ret.line_call.start.fuel
                &&& post == ret.line_call.start.stack
                &&& after.words()[t as int]@ == h.words()[t as int]@.push(token)
                &&& after.words()[token as int] == copy.words()[token as int]
            }
        }),
    {
        ret.copy_entry(fs,parse,line,fields,row,frame,run,t,before,s,src,p,lead,body);
        Self::copy_field(fs,parse,line,fields,row,frame,run,t,before,s,src,p,ret,lead,body,
            v,copy,v[7].stack,v[7].fuel,Ok(()));
        Self::push_result(fs,parse,line,fields,row,body.heads.last(),v,copy,after,post,left,out);
        let h = &run.heap.last();
        let idx = h.words().len() as int;
        assert(t < idx && copy.handle(t as usize));
        assert(token_bytes(copy,idx as u64,source_field(s,p,run.log.len())));
    }

    /// The slice at PC 72 checks its arguments before allocating. A cells
    /// failure retains the copied prefix, and an output failure retains
    /// the complete allocation even though the handle never reaches PC 73.
    pub proof fn slice_result(fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, start: RowPoint, v: Seq<ReplayState>, after: &ReplayHeap,
        post: Seq<ReplayWord>, left: usize, out: Result<(), DataFault<BufferFault>>)
        requires field_sites(fs, parse, line, fields, row), Self::prepare(fs, fields, start, v),
            start.active.id == fields, start.active.vm.frame.pc == 66,
            start.active.vm.frame.base == start.active.vm.stack.len(), start.active.slots.len() == 7,
            start.active.slots[6].value < start.active.slots[1].value,
            start.heaps.len() > 0, start.heaps.last().valid(),
            buffer_transition(fs[fields as int].code@[v[6].frame.pc as int].kind, seq![],
                &start.heaps.last(), after, v[6].frame.base, v[6].stack, post, v[6].fuel, left, out),
        ensures ({
            let m = v[6];
            let h = &start.heaps.last();
            let l = start.active.slots;
            let pre = start.active.vm.stack.push(l[4]);
            let src = l[0].value;
            let lo = l[6].value;
            let hi = l[1].value;
            let free = MEMORY_BYTES / WORD_BYTES - h.used();
            &&& m.frame.pc == 72 && m.fuel + 9 == start.active.vm.fuel
            &&& m.frame.base == start.active.vm.frame.base && m.frame.depth == start.active.vm.frame.depth
            &&& m.stack == pre.push(l[0]).push(l[6]).push(m.stack.last())
            &&& m.stack.last().origin.is_some() && m.stack.last().value == hi-lo
            &&& if m.fuel < 4 {
                &&& out == Err(DataFault::Take(Fault::Fuel)) && left == 0 && *after == *h
                &&& post == m.stack.take(m.stack.len() - (if m.fuel == 0 { 0int } else { m.fuel-1 }))
            } else {
                &&& post == if out.is_ok() {
                    pre.push(ReplayWord { value: h.words().len() as u64, origin: None })
                } else { pre }
                &&& left + (if out.is_ok() { 5int } else { 4int }) == m.fuel
                &&& if src > usize::MAX {
                    out == Err(DataFault::Host(BufferFault::Index)) && *after == *h
                } else if !h.handle(src as usize) {
                    out == Err(DataFault::Host(BufferFault::Handle(src))) && *after == *h
                } else if hi > h.words()[src as int]@.len() {
                    out == Err(DataFault::Host(BufferFault::Heap(HeapFault::Range))) && *after == *h
                } else if h.words().len() > HANDLE_LIMIT {
                    out == Err(DataFault::Host(BufferFault::Heap(HeapFault::Handles))) && *after == *h
                } else {
                    let end = if hi-lo > free { lo+free } else { hi as int };
                    &&& h.added(after, h.words()[src as int]@.subrange(lo as int, end))
                    &&& out == if hi-lo > free { Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells))) }
                        else if m.fuel == 4 { Err(DataFault::Output(Fault::Fuel)) } else { Ok(()) }
                }
            }
        }),
    {
        Self::prepared(fs, fields, start, v);
        let m = v[6];
        let h = &start.heaps.last();
        let l = start.active.slots;
        let pre = start.active.vm.stack.push(l[4]);
        let src = l[0].value;
        let lo = l[6].value;
        let n = (l[1].value-lo) as u64;
        let k = Kind::Op(19);
        crate::audit_rules::buffer_rows();
        buffer_arity(k);
        assert(crate::procedure::can_invoke(k, PRIMITIVES@, h.words().len() as usize,
            m.frame.base, m.stack, m.fuel) == (m.fuel >= 4));
        if m.fuel >= 4 {
            let r = choose |r| #[trigger] buffer_completion(k, seq![], h, after,
                m.stack, post, m.fuel, left, r, out);
            let args = m.stack.subrange(m.stack.len()-3, m.stack.len() as int);
            assert(buffer_effect(k, seq![], h, after, args, r));
            assert(args[0].value == src && args[1].value == lo && args[2].value == n);
            assert(ext_equal(m.stack.take(m.stack.len()-3), pre));
            if src <= usize::MAX && h.handle(src as usize) {
                let result = choose |result| #[trigger] crate::procedure::issued(result) == r
                    && h.slice_effect(after, src as usize, lo, n, result);
                if result is Ok { assert(r == returned(h.words().len() as u64)); }
            }
        }
    }

    /// A failed table push leaves the complete slice allocated. With fewer
    /// than three ticks even a bad table handle has not yet been checked.
    pub proof fn push_result(fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, start: RowPoint, v: Seq<ReplayState>, copy: &ReplayHeap, after: &ReplayHeap,
        post: Seq<ReplayWord>, left: usize, out: Result<(), DataFault<BufferFault>>)
        requires field_sites(fs, parse, line, fields, row), Self::sliced(fs, fields, start, v, copy),
            start.active.id == fields, start.active.vm.frame.pc == 66,
            start.active.vm.frame.base == start.active.vm.stack.len(), start.active.slots.len() == 7,
            start.active.slots[6].value < start.active.slots[1].value,
            start.heaps.len() > 0, start.heaps.last().valid(),
            buffer_transition(fs[fields as int].code@[v[7].frame.pc as int].kind, seq![],
                copy, after, v[7].frame.base, v[7].stack, post, v[7].fuel, left, out),
        ensures ({
            let m = v[7];
            let h = &start.heaps.last();
            let l = start.active.slots;
            let token = h.words().len() as u64;
            let table = l[4].value;
            &&& m.frame.pc == 73 && m.fuel + 14 == start.active.vm.fuel
            &&& m.frame.base == start.active.vm.frame.base && m.frame.depth == start.active.vm.frame.depth
            &&& m.stack == start.active.vm.stack.push(l[4]).push(ReplayWord { value: token, origin: None })
            &&& h.added(copy, h.words()[l[0].value as int]@.subrange(l[6].value as int, l[1].value as int))
            &&& out.is_err() ==> *after == *copy
            &&& if m.fuel < 3 {
                &&& out == Err(DataFault::Take(Fault::Fuel)) && left == 0
                &&& post == if m.fuel == 2 { m.stack.drop_last() } else { m.stack }
            } else {
                &&& post == start.active.vm.stack && left + 3 == m.fuel
                &&& if table > usize::MAX {
                    out == Err(DataFault::Host(BufferFault::Index))
                } else if !copy.handle(table as usize) {
                    out == Err(DataFault::Host(BufferFault::Handle(table)))
                } else if copy.used() >= MEMORY_BYTES / WORD_BYTES {
                    out == Err(DataFault::Host(BufferFault::Heap(HeapFault::Cells)))
                } else {
                    out == Ok(()) && copy.grew(after, 1)
                        && copy.edited(after, table as usize, copy.words()[table as int]@.push(token))
                }
            }
        }),
    {
        let m = v[7];
        Self::slice_result(fs, parse, line, fields, row, start, v, copy, m.stack, m.fuel, Ok(()));
        let k = Kind::Op(16);
        let table = start.active.slots[4];
        crate::audit_rules::buffer_rows();
        buffer_arity(k);
        assert(m.frame.pc == 73 && m.stack.len() == m.frame.base+2);
        assert(crate::procedure::can_invoke(k, PRIMITIVES@, copy.words().len() as usize,
            m.frame.base, m.stack, m.fuel) == (m.fuel >= 3));
        if m.fuel >= 3 {
            let r = choose |r| #[trigger] buffer_completion(k, seq![], copy, after,
                m.stack, post, m.fuel, left, r, out);
            let args = m.stack.subrange(m.stack.len()-2, m.stack.len() as int);
            assert(buffer_effect(k, seq![], copy, after, args, r));
            assert(args[0] == table && args[1] == m.stack.last());
            assert(ext_equal(m.stack.take(m.stack.len()-2), start.active.vm.stack));
        } else if m.fuel == 2 {
            assert(ext_equal(m.stack.take(m.stack.len()-1), m.stack.drop_last()));
        } else {
            assert(ext_equal(m.stack.take(m.stack.len() as int), m.stack));
        }
    }
}

impl FieldSetup {
    /// At the first unexecuted local, fuel is checked before stack
    /// capacity. Set consumes the stop word before any of the four loads.
    pub proof fn first_fault(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, stop: u64, saved: Seq<ReplayWord>, n: int, op: Local)
        requires field_sites(fs, parse, line, fields, row), frame.len() == 8,
            self.prefix(fs, parse, frame, stop, saved, n), n < 5,
            self.states[0].stack.len() <= 16384,
            fs[parse as int].code@[self.states[n].frame.pc as int].kind == Kind::Local(op),
        ensures ({
            let a = self.states[0];
            let b = self.states[n];
            &&& b.frame.pc == 20+n && b.fuel+n == a.fuel
            &&& local_status(op, saved.len(), b.frame.base, b.stack.len(), b.fuel) ==
                if a.fuel == n { Err(LocalFault::Fuel) }
                else if n > 0 && a.frame.base+n-1 >= 16384 { Err(LocalFault::Overflow) }
                else { Ok(()) }
            &&& saved == if n == 0 { self.old } else { self.old.update(5, a.stack.last()) }
        }),
    {
        self.replay(fs, parse, line, fields, row, frame, stop, saved, n);
        assert(dispatch(fs[parse as int].code@, frame, stop, 0, false, line, fields, row));
        assert(crate::control::values(self.old).len() == self.old.len());
        assert(saved.len() == 8);
        if n == 0 { assert(op == Local::Set(5)); }
        else {
            assert(self.states[n].stack.len() == self.states[0].frame.base+n-1);
            assert(op is Get || op is Push);
        }
    }
}

impl TableBranch {
    /// Local failures leave the saved words alone. Successful locals use
    /// the same dispatch as the full path. The last host call may fail
    /// before reading the handle, or after reading it but before output.
    pub open spec fn attempt(self, fs: Seq<Function>, parse: usize, bytes: Seq<u8>, run: FieldTrace,
        status: Result<(), DataFault<BufferFault>>, end: ReplayState, kept: Seq<ReplayWord>) -> bool {
        let a = self.store;
        let b = self.read;
        let m = self.measure;
        let c = fs[parse as int].code@;
        let first = c[a.frame.pc as int].kind;
        let set = match first {
            Kind::Local(op) => local_status(op, self.old.len(), a.frame.base, a.stack.len(), a.fuel),
            _ => Err(LocalFault::Slot),
        };
        &&& first is Local
        &&& if set.is_err() {
            &&& status == Err(DataFault::Local(set.unwrap_err()))
            &&& kept == self.old && self.heap == run.heap.last()
            &&& end.frame == a.frame && end.stack == a.stack
            &&& end.fuel + (if a.fuel > 0 { 1int } else { 0int }) == a.fuel
        } else {
            let second = c[b.frame.pc as int].kind;
            let get = match second {
                Kind::Local(op) => local_status(op, self.slots.len(), b.frame.base, b.stack.len(), b.fuel),
                _ => Err(LocalFault::Slot),
            };
            &&& parse_local(fs, parse, a, b, self.old, self.slots)
            &&& kept == self.slots && second is Local
            &&& if get.is_err() {
                &&& status == Err(DataFault::Local(get.unwrap_err()))
                &&& self.heap == run.heap.last()
                &&& end.frame == b.frame && end.stack == b.stack
                &&& end.fuel + (if b.fuel > 0 { 1int } else { 0int }) == b.fuel
            } else {
                &&& parse_local(fs, parse, b, m, self.slots, self.slots)
                &&& end.frame == m.frame
                &&& buffer_transition(c[m.frame.pc as int].kind, bytes, &run.heap.last(), &self.heap,
                    m.frame.base, m.stack, end.stack, m.fuel, end.fuel, status)
            }
        }
    }

    #[verifier::spinoff_prover]
    pub proof fn early_fuel(self, fs: Seq<Function>, parse: usize, line: usize, fields: usize,
        row: usize, frame: Seq<u64>, s: Seq<u8>, p: int, src: u64, t: u64,
        before: &ReplayHeap, run: FieldTrace, bytes: Seq<u8>, ret: FieldReturn,
        status: Result<(), DataFault<BufferFault>>, end: ReplayState, kept: Seq<ReplayWord>)
        requires field_sites(fs, parse, line, fields, row),
            token_bytes(before, src, s), 0 <= p <= s.len(),
            run.line.steps(fs, line, before, src, p, run.line_visits, run.stop),
            run.heap.len() > 0, run.heap[0].valid(), run.entry.steps(fs, fields, before, &run.heap[0], t),
            frame.len() == 8, frame[0] == src, frame[3] == p,
            ret.observed(fs, parse, line, fields, frame, run, self.store, self.old, before),
            self.store.stack.len() <= 16384, self.store.fuel < 5,
            self.attempt(fs, parse, bytes, run, status, end, kept),
        ensures end.fuel == 0, self.heap == run.heap.last(), ({
            let a = self.store;
            let f = a.fuel;
            &&& end.frame.base == a.frame.base && end.frame.depth == a.frame.depth
            &&& end.frame.pc == if f == 0 { 26usize } else if f == 1 { 27 } else { 28 }
            &&& status == if f < 2 { Err(DataFault::Local(LocalFault::Fuel)) }
                else if f < 4 { Err(DataFault::Take(Fault::Fuel)) }
                else { Err(DataFault::Output(Fault::Fuel)) }
            &&& kept == if f == 0 { self.old } else { self.old.update(6, a.stack.last()) }
            &&& end.stack == if f == 1 || f == 4 { a.stack.drop_last() } else { a.stack }
        }),
    {
        let a = self.store;
        let b = self.read;
        let m = self.measure;
        ret.resume_table(fs, parse, line, fields, row, frame, run, t, a, self.old, before, s, src, p);
        source_fields(fs, parse, line, fields, row, frame, s, p, src, t, before, run);
        assert(dispatch(fs[parse as int].code@, frame, run.stop, t, false, line, fields, row));
        assert(crate::control::values(self.old).len() == self.old.len());
        assert(frame.update(5, run.stop).len() == 8);
        assert(self.old.len() == 8);
        if a.fuel > 0 {
            assert(b.frame.pc == 27);
            assert(b.stack == a.stack.drop_last());
            assert(self.slots == self.old.update(6, a.stack.last()));
            if a.fuel > 1 {
                assert(m.frame.pc == 28);
                assert(m.stack == a.stack);
                let h = &run.heap.last();
                let k = Kind::Op(13);
                crate::audit_rules::buffer_rows();
                buffer_arity(k);
                if m.fuel < 2 {
                    assert(!crate::procedure::can_invoke(k, PRIMITIVES@, h.words().len() as usize,
                        m.frame.base, m.stack, m.fuel));
                    assert(ext_equal(m.stack.take(m.stack.len() as int), a.stack));
                } else {
                    let r = choose |r| #[trigger] buffer_completion(k, bytes, h, &self.heap,
                        m.stack, end.stack, m.fuel, end.fuel, r, status);
                    let args = m.stack.subrange(m.stack.len()-1, m.stack.len() as int);
                    assert(args[0].value == t);
                    assert(buffer_effect(k, bytes, h, &self.heap, args, r));
                    assert(r == returned(run.log.len() as u64));
                    assert(ext_equal(m.stack.take(m.stack.len()-1), a.stack.drop_last()));
                }
            }
        }
    }
}
}
