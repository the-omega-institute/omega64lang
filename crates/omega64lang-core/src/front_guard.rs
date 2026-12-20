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
pub open spec fn row_prefix(
    h: &ReplayHeap, l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>, edge: bool,
) -> bool {
    &&& l.len() == 24 && l[9] < 3 && l[13] == edge as u64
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
    let handle = ReplayWord { value: l[1], origin: None };
    let offset = ReplayWord { value: off, origin: None };
    &&& read(code, pc, l, l[1]) && read(code, pc+1, l, l[17]) && read(code, pc+2, l, col)
    &&& binary_at(code, pc+3, l[17], col, off)
    &&& code[pc+4].kind == Kind::Op(14)
    &&& crate::procedure::buffer_effect(code[pc+4].kind, seq![], h, h, seq![handle, offset],
        crate::procedure::returned(value))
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
    ensures ok ==> caller < fs@.len() && 40 < start < fs@[caller as int].code@.len()
        && width_site(fs@, caller, w, width) && guard_site(fs@, caller, start, accepts, neg)
        && (forall |locals: Seq<u64>| locals.len() == 24 && locals[6] == op
            ==> #[trigger] width_transfer(fs@, caller, w, locals))
        && (forall |i: int| 0 <= i < fs@[caller as int].code@.len()
            && #[trigger] fs@[caller as int].code@[i].kind == Kind::Local(Local::Set(7))
            ==> i == w + 2)
        && fs@[caller as int].code@[start-41].kind == Kind::Call(number)
        && forall |h: &ReplayHeap, l: Seq<u64>, outputs: Seq<u64>, views: Seq<Layout>, raw: u64|
            row_prefix(h, l, outputs, views, edge)
            && l[6] == op && l[7] == machine_arity(op) && l[9] == slot
            ==> #[trigger] resolution(fs@, caller, start, h, l, outputs, views, raw, edge),
))]
pub fn check_resolution(
    fs: &[Function], caller: usize, width: usize, accepts: usize, neg: usize, number: usize,
    w: usize, start: usize, op: u64, slot: u64, edge: bool,
) -> bool {
    use Local::{Get, Push, Set};
    if !check_call(fs, caller, width, accepts, neg, w, start, op, slot, edge)
        || number >= caller || start <= 40 || start - 40 <= w+2 { return false; }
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
    }
    true
}
