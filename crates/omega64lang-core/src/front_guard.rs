//! Bind the decoded operand-resolution path in parse_row to the graph
//! specification and check its read-only scalar helpers symbolically.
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
use crate::control::ReplayWord;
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

pub(crate) open spec fn field_table(
    h: &ReplayHeap, src: u64, table: u64, s: Seq<u8>, p: int, end: int, n: nat,
) -> bool {
    &&& token_bytes(h, src, s) && src < table <= usize::MAX && h.handle(table as usize)
    &&& 0 <= p <= end <= s.len() && n <= 5
    &&& h.words()[table as int]@.len() == n
    &&& forall |j: int| 0 <= j < n ==> {
        let token = #[trigger] h.words()[table as int]@[j];
        let (a, b) = field_at(s, p, end, j as nat);
        &&& table < token && p <= a < b <= end
        &&& token_bytes(h, token, s.subrange(a, b))
    }
}

spec fn arg(x: u64) -> ReplayWord { ReplayWord { value: x, origin: None } }

/// Argument order and results at the actual slice and push sites.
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
    assert forall |j: int| 0 <= j < n+1 implies {
        let t = #[trigger] next.words()[table as int]@[j];
        let (x, y) = field_at(s, p, end, j as nat);
        &&& table < t && p <= x < y <= end
        &&& token_bytes(next, t, s.subrange(x, y))
    } by {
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
    &&& forall |h: &ReplayHeap, l: Seq<u64>, s: Seq<u8>|
        l.len() == 2 && token_bytes(h, l[0], s) && l[1] <= s.len()
        ==> #[trigger] line_step(c, h, l, s)
}

spec fn whitespace(b: u64) -> bool { b == 32 || b == 9 || b == 10 || b == 13 }

spec fn space_value(fs: Seq<Function>, id: usize, b: u64) -> bool {
    frame_result(fs, id, 0, seq![b], seq![], whitespace(b) as u64, PATH_LIMIT as nat)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> id < fs@.len() && fs@[id as int].args == 2 && fs@[id as int].slots == 2
        && line_steps(fs@[id as int].code@),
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
    ensures ok ==> forall |b: u64| b < 256 ==> #[trigger] space_value(fs@, id, b),
))]
fn check_space(fs: &[Function], id: usize) -> bool {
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

spec fn line_limit(s: Seq<u8>, p: int) -> int {
    stop(s, p, s.len() as int, Scan::Line)
}

spec fn content_limit(s: Seq<u8>, p: int) -> int {
    stop(s, p, line_limit(s, p), Scan::Content)
}

spec fn cursor_at(p: int, log: Seq<Seq<u64>>, n: nat) -> int {
    if n == 0 { p } else { log[n-1][1] as int }
}

/// Successful effects only. heap[0] follows buf. Each pair of further
/// snapshots is taken after slice and push, respectively. log[j] records
/// the seven locals just before the j-th slice, including its byte bounds.
spec fn scan_log(c: Seq<Instruction>, s: Seq<u8>, p: int, src: u64, t: u64,
    before: &ReplayHeap, heap: Seq<ReplayHeap>, log: Seq<Seq<u64>>, ids: Seq<u64>) -> bool {
    let lf = line_limit(s, p);
    &&& 0 <= p <= s.len() && token_bytes(before, src, s)
    &&& log.len() <= 5 && heap.len() == 2*log.len()+1 && ids.len() == log.len()
    &&& forall |i:int| 0 <= i < heap.len() ==> #[trigger] heap[i].valid()
    &&& crate::procedure::buffer_effect(c[0].kind, seq![], before, &heap[0], seq![],
        crate::procedure::returned(t))
    &&& forall |j:int| 0 <= j < log.len() ==> {
        let l = #[trigger] log[j];
        &&& l.len() == 7 && l[0] == src && l[2] == lf && l[3] == 1 && l[4] == t && l[6] < l[1]
        &&& observed(s, cursor_at(p, log, j as nat), lf, l[6] as int, l[1] as int)
        &&& crate::procedure::buffer_effect(c[72].kind, seq![], &heap[2*j], &heap[2*j+1],
            seq![arg(src), arg(l[6]), arg((l[1]-l[6]) as u64)], crate::procedure::returned(ids[j]))
        &&& crate::procedure::buffer_effect(c[73].kind, seq![], &heap[2*j+1], &heap[2*j+2],
            seq![arg(t), arg(ids[j])], Ok(None))
    }
}

proof fn log_prefix(c: Seq<Instruction>, s: Seq<u8>, p: int, src: u64, t: u64,
    before: &ReplayHeap, heap: Seq<ReplayHeap>, log: Seq<Seq<u64>>, ids: Seq<u64>, n: nat)
    requires table_sites(c), scan_log(c, s, p, src, t, before, heap, log, ids), n <= log.len(),
    ensures field_table(&heap[2*(n as int)], src, t, s, p, content_limit(s, p), n),
        p <= cursor_at(p, log, n) <= content_limit(s, p),
        n > 0 ==> cursor_at(p, log, n) == field_at(s, p, content_limit(s, p), (n-1) as nat).1,
        n > 0 ==> table_exit(c, log[n-1], &heap[2*(n as int)], n as u64),
    decreases n,
{
    let end = content_limit(s, p);
    if n == 0 {
        extent(s, p, s.len() as int, Scan::Line);
        extent(s, p, line_limit(s, p), Scan::Content);
        let r = choose |r| #[trigger] crate::procedure::issued(r) == crate::procedure::returned(t)
            && before.allocate_effect(&heap[0], seq![], r);
        assert(r is Ok && before.words().len() == t);
        assert(heap[0].words()[src as int] == before.words()[src as int]);
        assert(token_bytes(&heap[0], src, s));
        assert(heap[0].words()[t as int]@.len() == 0);
    } else {
        let j = (n-1) as nat;
        log_prefix(c, s, p, src, t, before, heap, log, ids, j);
        let l = log[j as int];
        assert(l.len() == 7 && l[6] < l[1]);
        let cursor = cursor_at(p, log, j);
        same_range(s, p, cursor, line_limit(s, p), end, l[6] as int, l[1] as int);
        assert(field_at(s, p, end, j) == (l[6] as int, l[1] as int));
        assert(slice_args(c, l));
        assert(appended_field(c, l, &heap[2*(j as int)], &heap[2*(j as int)+1], &heap[2*(n as int)], ids[j as int]));
        extend_table(&heap[2*(j as int)], &heap[2*(j as int)+1], &heap[2*(n as int)], l, s, p, end, j, ids[j as int], c);
        assert(table_exit(c, l, &heap[2*(n as int)], n as u64));
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn dispatch(c: Seq<Instruction>, l: Seq<u64>, lf: u64, t: u64, has_fields: bool,
    line: usize, fields: usize, row: usize) -> bool {
    let a = l.update(5, lf);
    let b = a.update(6, t);
    &&& read(c, 17, l, l[0]) && read(c, 18, l, l[3]) && c[19].kind == Kind::Call(line)
    &&& write(c, 20, l, lf, a)
    &&& read(c, 21, a, l[0]) && read(c, 22, a, l[3]) && read(c, 23, a, lf)
    &&& read(c, 24, a, 1) && c[25].kind == Kind::Call(fields) && write(c, 26, a, t, b)
    &&& read(c, 27, b, t) && c[28].kind == Kind::Op(13)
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
/// Ordinary source only. A successful return either stopped at five
/// fields or observed a final run of blanks ending at '#' or line end.
pub closed spec fn source_scan(
    fs: Seq<Function>, fields: usize, s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap,
    heap: Seq<ReplayHeap>, log: Seq<Seq<u64>>, ids: Seq<u64>, finish: int,
) -> bool {
    &&& scan_log(fs[fields as int].code@, s, p, src, t, before, heap, log, ids)
    &&& log.len() == 5 || observed(s, cursor_at(p, log, log.len()), line_limit(s, p), finish, finish)
}

pub closed spec fn source_field(s: Seq<u8>, p: int, index: nat) -> Seq<u8> {
    let (a, b) = field_at(s, p, content_limit(s, p), index);
    s.subrange(a, b)
}

pub proof fn source_fields(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize, frame: Seq<u64>,
    s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap, heap: Seq<ReplayHeap>,
    log: Seq<Seq<u64>>, ids: Seq<u64>, finish: int,
)
    requires field_sites(fs, parse, line, fields, row),
        source_scan(fs, fields, s, p, src, t, before, heap, log, ids, finish),
        frame.len() == 8, frame[0] == src, frame[3] == p,
    ensures ({
        let h = heap.last();
        &&& log.len() <= 5 && h.valid() && t <= usize::MAX && h.handle(t as usize)
        &&& h.words()[t as int]@.len() == log.len()
        &&& forall |j: nat| j < log.len() ==> {
            let word = #[trigger] source_field(s, p, j);
            &&& word.len() > 0 && token_bytes(&h, h.words()[t as int]@[j as int], word)
        }
        &&& log.len() < 5 ==> source_field(s, p, log.len()).len() == 0
    }),
{
    let c = fs[fields as int].code@;
    let lf = line_limit(s, p);
    let end = content_limit(s, p);
    let n = log.len();
    scan_line(fs[line as int].code@, before, src, s, p);
    log_prefix(c, s, p, src, t, before, heap, log, ids, n);
    let h = heap.last();
    assert(field_table(&h, src, t, s, p, end, n));
    assert(dispatch(fs[parse as int].code@, frame, lf as u64, t, n != 0, line, fields, row));
    assert(crate::procedure::buffer_effect(fs[parse as int].code@[28].kind, seq![], &h, &h,
        seq![arg(t)], crate::procedure::returned(n as u64)));
    if n < 5 {
        let cursor = cursor_at(p, log, n);
        same_range(s, p, cursor, lf, end, finish, finish);
        assert(field_at(s, p, end, n) == (finish, finish));
    }
    assert forall |j: nat| j < n implies {
        let word = #[trigger] source_field(s, p, j);
        &&& word.len() > 0 && token_bytes(&h, h.words()[t as int]@[j as int], word)
    } by {
        let (a, b) = field_at(s, p, end, j);
        assert(token_bytes(&h, h.words()[t as int]@[j as int], s.subrange(a, b)));
        assert(a < b);
    }
}

/// Parsing earlier operands can allocate and edit other buffers. Require
/// preservation only of this table and the handle it selects.
pub proof fn source_operand(
    fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize, frame: Seq<u64>,
    s: Seq<u8>, p: int, src: u64, t: u64, before: &ReplayHeap, heap: Seq<ReplayHeap>,
    log: Seq<Seq<u64>>, ids: Seq<u64>, finish: int, h: &ReplayHeap, l: Seq<u64>, token: u64,
    number: usize, start: usize, outputs: Seq<u64>, views: Seq<Layout>,
)
    requires field_sites(fs, parse, line, fields, row),
        source_scan(fs, fields, s, p, src, t, before, heap, log, ids, finish),
        frame.len() == 8, frame[0] == src, frame[3] == p,
        l.len() == 24, l[0] == t, l[9] < 3, l[10] == l[9]+1, l[10] < log.len(),
        h.valid(), heap.last().words().len() <= h.words().len(),
        heap.last().words()[t as int] == h.words()[t as int],
        token == h.words()[t as int]@[l[10] as int],
        heap.last().words()[token as int] == h.words()[token as int],
        row_storage(h, l, outputs, views), 1 <= l[6] <= 33, l[7] == machine_arity(l[6]),
        forall |op: u64, slot: u64, edge: bool| 1 <= op <= 33 && slot < 3
            ==> #[trigger] covered(fs, row, number, start, op, slot, edge),
    ensures operand_path(fs, row, number, start, h, l, token,
        source_field(s, p, l[10] as nat), outputs, views),
{
    source_fields(fs, parse, line, fields, row, frame, s, p, src, t, before, heap, log, ids, finish);
    let word = source_field(s, p, l[10] as nat);
    assert(token_bytes(&heap.last(), token, word));
    assert(selected_field(h, l, token, word));
    assert(covered(fs, row, number, start, l[6], l[9], crate::operand_prefix(word).0));
}
}
