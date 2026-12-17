//! Local execution and reachability checks for procedure control flow.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use alloc::vec::Vec;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Control {
    If,
    Loop,
    Return,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    Fuel,
    Stack,
}

/// Report the ticks consumed even when inspecting an empty condition stack.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.0 <= fuel,
        result.0 == if kind == Control::Return || fuel == 0 { 0usize } else { 1usize },
        result.1 == if kind == Control::Return {
            if local == 1 { None } else { Some(Fault::Stack) }
        } else if fuel == 0 {
            Some(Fault::Fuel)
        } else if kind == Control::If && local == 0 {
            Some(Fault::Stack)
        } else {
            None
        },
))]
pub fn control_meter(kind: Control, fuel: usize, local: usize) -> (usize, Option<Fault>) {
    match kind {
        Control::Return if local == 1 => (0, None),
        Control::Return => (0, Some(Fault::Stack)),
        _ if fuel == 0 => (0, Some(Fault::Fuel)),
        Control::If if local == 0 => (1, Some(Fault::Stack)),
        _ => (1, None),
    }
}

/// Choose the local instruction index. A forged target is rejected even when
/// the condition selects fallthrough. Direction comes from the decoded token.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_some() <==> (pc < len
        && (target.is_none() || target.unwrap() < len
            && if backward { target.unwrap() < pc } else { pc < target.unwrap() })
        && (jump && target.is_some() || pc + 1 < len)),
        result.is_some() ==> result.unwrap() as int ==
            if jump && target.is_some() { target.unwrap() as int } else { pc as int + 1 },
))]
pub fn next_pc(
    pc: usize, len: usize, target: Option<usize>, jump: bool, backward: bool,
) -> Option<usize> {
    if pc >= len {
        return None;
    }
    if let Some(to) = target {
        if to >= len || if backward { to >= pc } else { to <= pc } {
            return None;
        }
        if jump {
            return Some(to);
        }
    }
    let next = pc + 1;
    if next < len { Some(next) } else { None }
}

/// Check a call's prior-function edge, caller prefix and argument slot count.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_some() <==> call_allowed(caller, callee, args, depth, prefix, local as nat),
        result.is_some() ==> {
            let (base, child) = result.unwrap();
            &&& base as int + args == local
            &&& child as int == prefix as int + base
            &&& child as int + 128 <= 16384
            &&& child as int <= depth as int * 127
        },
))]
pub fn call_frame(
    caller: usize, callee: usize, args: usize, depth: usize, prefix: usize, local: usize,
) -> Option<(usize, usize)> {
    if callee >= caller || args > 64 {
        return None;
    }
    let child = crate::audit_rules::call_prefix(depth, prefix, local, args)?;
    Some((child - prefix, child))
}

/// Callee entry pops arguments from the shared stack in reverse slot order.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.0 <= fuel, result.0 <= args,
        result.1 == (args <= fuel),
        result.0 == if args <= fuel { args } else { fuel },
))]
pub fn argument_ticks(fuel: usize, args: usize) -> (usize, bool) {
    (fuel.min(args), args <= fuel)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BlockKind { If, Loop, Else }

#[derive(Clone, Copy)]
pub struct Reach {
    pub kind: BlockKind,
    pub entry: bool,
    pub fallthrough: bool,
}

/// A closed if without else can fall through via its false condition.
/// A closed loop can fall through only via a reachable innermost break.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (block.entry && match block.kind {
        BlockKind::If => true,
        BlockKind::Loop => block.fallthrough,
        BlockKind::Else => block.fallthrough || tail,
    }),
))]
pub fn close_reach(block: Reach, tail: bool) -> bool {
    block.entry && match block.kind {
        BlockKind::If => true,
        BlockKind::Loop => block.fallthrough,
        BlockKind::Else => block.fallthrough || tail,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn call_allowed(
    caller: usize, callee: usize, args: usize, depth: usize, prefix: usize, local: nat,
) -> bool {
    callee < caller && args <= 64
        && 1 <= depth < 128 && prefix as int <= (depth as int - 1) * 127
        && args <= local <= 128 && local as int - args < 128
}

pub open spec fn fall_code(block: Reach, tail: bool) -> bool {
    match block.kind {
        BlockKind::If => block.entry,
        BlockKind::Loop => block.fallthrough,
        BlockKind::Else => block.fallthrough || tail,
    }
}

/// compile.o64's stored fallthrough or break bit is only set from a live
/// statement. With that invariant the renderer's explicit entry gate agrees.
pub proof fn closing_live_agrees(block: Reach, tail: bool)
    requires !block.entry ==> !block.fallthrough && !tail,
    ensures fall_code(block, tail) == (block.entry && match block.kind {
        BlockKind::If => true,
        BlockKind::Loop => block.fallthrough,
        BlockKind::Else => block.fallthrough || tail,
    }),
{
}
}

/// Copy the stack arguments in pop order into the callee's slots.
/// Fuel failure retains the already completed pops.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires args <= old(caller)@.len(), args <= N,
    ensures
        result.0 == if fuel < args { fuel } else { args },
        result.1 == (args <= fuel),
        ext_equal(final(caller)@, old(caller)@.take(old(caller)@.len() as int - result.0 as int)),
        forall |i: int| 0 <= i < N ==> #[trigger] final(slots)@[i] ==
            if args as int - result.0 as int <= i < args {
                old(caller)@[old(caller)@.len() as int - args as int + i]
            } else {
                old(slots)@[i]
            },
))]
pub fn transfer_arguments<T: Copy, const N: usize>(
    caller: &mut Vec<T>, slots: &mut [T; N], args: usize, fuel: usize,
) -> (usize, bool) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = caller@; let ghost prior = slots@; }
    let (spent, ready) = argument_ticks(fuel, args);
    let mut i = args;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant spent <= args, args - spent <= i <= args <= N,
            prior.len() == N,
            ext_equal(caller@, before.take(before.len() as int - (args as int - i as int))),
            args <= before.len(),
            forall |j: int| 0 <= j < N ==> #[trigger] slots@[j] ==
                if i <= j < args {
                    before[before.len() as int - args as int + j]
                } else {
                    prior[j]
                },
        decreases i - (args as int - spent as int),
    ))]
    while i > args - spent {
        i -= 1;
        slots[i] = caller.pop().expect("validated call argument");
    }
    (spent, ready)
}

/// These primitives validate the top handle before taking their other word.
#[cfg_attr(verus_keep_ghost, verus_spec(split =>
    ensures split == (op == 17 || op == 20 || op == 24),
))]
pub fn has_first_handle_guard(op: usize) -> bool {
    matches!(op, 17 | 20 | 24)
}

/// Take one uninterrupted group of operands, optionally including the
/// dispatch tick. An empty pop spends a tick only if fuel was available.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires base <= old(stack)@.len(), take <= 4,
    ensures
        out.0 <= fuel,
        out.0 == operand_ticks(old(stack)@.len() - base, take, fuel, dispatch),
        ext_equal(final(stack)@, old(stack)@.take(
            old(stack)@.len() as int - paid_pops(old(stack)@.len() - base, take, fuel, dispatch) as int)),
        frame_prefix(old(stack)@, final(stack)@, base as nat),
        out.1.is_ok() <==> (take <= old(stack)@.len() - base && (fuel as int) >= dispatch_tick(dispatch) + take),
        out.1 == Err(Fault::Fuel) <==> ((fuel as int) < dispatch_tick(dispatch) +
            if old(stack)@.len() - base >= take { take as int } else { old(stack)@.len() - base + 1 }),
        out.1.is_ok() ==> forall |i: int| 0 <= i < take ==> #[trigger] final(words)@[i] ==
            old(stack)@[old(stack)@.len() as int - take as int + i],
))]
pub fn take_operands<T: Copy>(
    stack: &mut Vec<T>, words: &mut [T; 4], base: usize, take: usize, fuel: usize, dispatch: bool,
) -> (usize, Result<(), Fault>) {
    let initial = if dispatch { 1 } else { 0 };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = stack@; }
    let Some(available) = crate::charge(fuel, initial) else {
        return (0, Err(Fault::Fuel));
    };
    let local = stack.len() - base;
    let count = local.min(take);
    let (popped, _) = transfer_arguments(stack, words, count, available);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(local == before.len() - base);
        assert(available + initial == fuel);
        assert(popped == paid_pops(local as int, take, fuel, dispatch));
    }
    let spent = initial + popped;
    if popped == take {
        (spent, Ok(()))
    } else if popped == available {
        (spent, Err(Fault::Fuel))
    } else {
        (spent + 1, Err(Fault::Stack))
    }
}

/// Commit an instruction's result, with the same order as H.p.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires base <= old(stack)@.len(),
    ensures
        out.0 == if output.is_some() && fuel > 0 {1usize} else {0usize},
        out.0 <= fuel,
        out.1 == if output.is_none() { Ok(()) }
            else if fuel == 0 { Err(Fault::Fuel) }
            else if old(stack)@.len() >= 16384 { Err(Fault::Stack) }
            else { Ok(()) },
        ext_equal(final(stack)@, if output.is_some() && out.1.is_ok() {
            old(stack)@.push(output.unwrap())
        } else {
            old(stack)@
        }),
        frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn commit_output<T>(
    stack: &mut Vec<T>, base: usize, output: Option<T>, fuel: usize,
) -> (usize, Result<(), Fault>) {
    let Some(word) = output else {
        return (0, Ok(()));
    };
    if fuel == 0 {
        return (0, Err(Fault::Fuel));
    }
    if stack.len() >= 16384 {
        return (1, Err(Fault::Stack));
    }
    push_frame(stack, base, word);
    (1, Ok(()))
}

/// Validate the active suffix of the shared stack before transferring operands.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.0 <= fuel,
        match result.1 {
            Err(Fault::Stack) => !shared_call_allowed(caller, callee, args, depth, prefix, old(stack)@.len())
                && result.0 == 0,
            Err(Fault::Fuel) => shared_call_allowed(caller, callee, args, depth, prefix, old(stack)@.len())
                && fuel < args && result.0 == fuel,
            Ok(child) => shared_call_allowed(caller, callee, args, depth, prefix, old(stack)@.len())
                && args <= fuel && result.0 == args && child == final(stack)@.len()
                && child + 128 <= 16384 && child <= depth as int * 127,
        },
        ext_equal(final(stack)@, old(stack)@.take(old(stack)@.len() as int - result.0 as int)),
        prefix <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, prefix as nat),
        forall |i: int| 0 <= i < 64 ==> #[trigger] final(slots)@[i] ==
            if args as int - result.0 as int <= i < args {
                old(stack)@[old(stack)@.len() as int - args as int + i]
            } else {
                old(slots)@[i]
            },
))]
pub fn start_call<T: Copy>(
    stack: &mut Vec<T>, slots: &mut [T; 64], caller: usize, callee: usize,
    args: usize, depth: usize, prefix: usize, fuel: usize,
) -> (usize, Result<usize, Fault>) {
    let Some(local) = crate::charge(stack.len(), prefix) else {
        return (0, Err(Fault::Stack));
    };
    let Some((_, child)) = call_frame(caller, callee, args, depth, prefix, local) else {
        return (0, Err(Fault::Stack));
    };
    let (spent, ready) = transfer_arguments(stack, slots, args, fuel);
    (spent, if ready { Ok(child) } else { Err(Fault::Fuel) })
}

/// A returning frame leaves its sole word at its base on the shared stack.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_some() <==> base + 1 == stack@.len(),
        result.is_some() ==> result.unwrap() == stack@[base as int],
))]
pub fn return_word<T: Copy>(stack: &[T], base: usize) -> Option<T> {
    if stack.len().checked_sub(base) == Some(1) { Some(stack[base]) } else { None }
}

/// Pop only a word owned by the active frame.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> base < old(stack)@.len(),
        out.is_some() ==> out.unwrap() == old(stack)@.last()
            && ext_equal(final(stack)@, old(stack)@.drop_last()),
        out.is_none() ==> ext_equal(final(stack)@, old(stack)@),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn pop_frame<T>(stack: &mut Vec<T>, base: usize) -> Option<T> {
    if stack.len() > base { stack.pop() } else { None }
}

/// Truncation for consuming an operation's arguments.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires base <= keep <= old(stack)@.len(),
    ensures ext_equal(final(stack)@, old(stack)@.take(keep as int)),
        frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn truncate_frame<T>(stack: &mut Vec<T>, base: usize, keep: usize) {
    let _ = base;
    stack.truncate(keep);
}

/// Append a word to the active frame.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires base <= old(stack)@.len(),
    ensures ext_equal(final(stack)@, old(stack)@.push(word)),
        frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn push_frame<T>(stack: &mut Vec<T>, base: usize, word: T) {
    let _ = base;
    stack.push(word);
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn shared_call_allowed(
    caller: usize, callee: usize, args: usize, depth: usize, base: usize, height: nat,
) -> bool {
    base <= height && call_allowed(caller, callee, args, depth, base, (height - base) as nat)
}

pub open spec fn dispatch_tick(dispatch: bool) -> int {
    if dispatch { 1 } else { 0 }
}

pub open spec fn paid_pops(local: int, take: usize, fuel: usize, dispatch: bool) -> nat {
    let available = if fuel < dispatch_tick(dispatch) {
        0nat
    } else {
        (fuel as int - dispatch_tick(dispatch)) as nat
    };
    let available_words = if local < take { local } else { take as int };
    if available < available_words { available } else { available_words as nat }
}

pub open spec fn operand_ticks(local: int, take: usize, fuel: usize, dispatch: bool) -> int {
    let required = dispatch_tick(dispatch) + if local < take { local + 1 } else { take as int };
    if fuel < required { fuel as int } else { required }
}

/// When the guard between two reads rejects, the first group's suffix is
/// already removed and no additional group is charged. Otherwise the second
/// group's removal composes with the first, including an unsuccessful pop.
pub proof fn guarded_pop_refines_frame<T, E>(
    before: Seq<T>, after_first: Seq<T>, after: Seq<T>, cuts: Seq<nat>,
    first: nat, second: nat, error: Option<E>,
)
    requires
        frame_bases(cuts, before.len()), first + second <= before.len() - cuts.last(),
        ext_equal(after_first, before.take(before.len() as int - first as int)),
        ext_equal(after, after_first.take(after_first.len() as int - second as int)),
    ensures
        ext_equal(after, before.take(before.len() as int - first as int - second as int)),
        frame_step(
            FrameState { stack: before, cuts, error: None::<E> },
            FrameState { stack: after, cuts, error },
        ),
{
    let remain = before.len() as int - first as int - second as int;
    assert(ext_equal(after, before.take(remain)));
    assert(ext_equal(before.take(cuts.last() as int), after.take(cuts.last() as int)));
    reveal(frame_step);
}

pub open spec fn frame_prefix<T>(before: Seq<T>, after: Seq<T>, base: nat) -> bool {
    &&& base <= before.len() && base <= after.len()
    &&& ext_equal(before.take(base as int), after.take(base as int))
}

/// A chronological sequence of frame bases starts at zero. Equal
/// neighboring bases describe an empty suspended frame.
pub open spec fn frame_bases(cuts: Seq<nat>, height: nat) -> bool {
    &&& cuts.len() > 0 && cuts[0] == 0
    &&& forall |i: int| 0 <= i < cuts.len() ==> #[trigger] cuts[i] <= height
    &&& forall |i: int| 0 <= i < cuts.len() - 1 ==> #[trigger] cuts[i] <= cuts[i + 1]
}

pub open spec fn frame_slice<T>(stack: Seq<T>, cuts: Seq<nat>, index: int) -> Seq<T> {
    let end = if index + 1 < cuts.len() { cuts[index + 1] } else { stack.len() };
    stack.subrange(cuts[index] as int, end as int)
}

pub open spec fn join_frames<T>(stack: Seq<T>, cuts: Seq<nat>, count: nat) -> Seq<T>
    decreases count,
{
    if count == 0 {
        Seq::empty()
    } else {
        join_frames(stack, cuts, (count - 1) as nat) + frame_slice(stack, cuts, count as int - 1)
    }
}

/// Induction over the number of physical frames. Every local view,
/// including empty frames, contributes exactly its own interval.
pub proof fn join_frames_is_shared_stack<T>(stack: Seq<T>, cuts: Seq<nat>, count: nat)
    requires frame_bases(cuts, stack.len()), count <= cuts.len(),
    ensures ext_equal(join_frames(stack, cuts, count),
        stack.take(if count < cuts.len() { cuts[count as int] as int } else { stack.len() as int })),
    decreases count,
{
    if count > 0 {
        let previous = (count - 1) as nat;
        join_frames_is_shared_stack(stack, cuts, previous);
        let lo = cuts[previous as int] as int;
        let hi = if count < cuts.len() { cuts[count as int] as int } else { stack.len() as int };
        assert(0 <= lo <= hi <= stack.len());
        assert(ext_equal(stack.take(lo) + stack.subrange(lo, hi), stack.take(hi)));
    } else {
        assert(cuts[0] == 0);
    }
}

/// Each instruction and call transfer that preserves the active frame's
/// prefix also preserves every suspended frame beneath it.
pub proof fn suspended_frames_unchanged<T>(before: Seq<T>, after: Seq<T>, cuts: Seq<nat>)
    requires frame_bases(cuts, before.len()), frame_prefix(before, after, cuts.last()),
    ensures frame_bases(cuts, after.len()),
        forall |i: int| 0 <= i < cuts.len() - 1 ==> #[trigger]
            ext_equal(frame_slice(before, cuts, i), frame_slice(after, cuts, i)),
{
    frame_bounds_transitive(cuts, (cuts.len() - 1) as nat);
    assert forall |i: int| 0 <= i < cuts.len() implies #[trigger] cuts[i] <= after.len() by {
        assert(cuts[i] <= cuts.last());
    }
    assert forall |i: int| 0 <= i < cuts.len() - 1 implies #[trigger]
        ext_equal(frame_slice(before, cuts, i), frame_slice(after, cuts, i)) by {
        let lo = cuts[i] as int;
        let hi = cuts[i + 1] as int;
        let bound = cuts.last() as int;
        assert(0 <= lo <= hi <= bound);
        let a = frame_slice(before, cuts, i);
        let b = frame_slice(after, cuts, i);
        assert(a.len() == hi - lo && b.len() == hi - lo);
        assert forall |j: int| 0 <= j < a.len() implies #[trigger] a[j] == b[j] by {
            assert(a[j] == before[lo + j] && b[j] == after[lo + j]);
            assert(before.take(bound)[lo + j] == before[lo + j]);
            assert(after.take(bound)[lo + j] == after[lo + j]);
        }
        assert(ext_equal(a, b));
    }
}

/// On entering a child the caller's committed remainder becomes the last
/// suspended slice. Older slices are still at the same indices.
pub proof fn child_frame_started<T>(before: Seq<T>, committed: Seq<T>, cuts: Seq<nat>)
    requires frame_bases(cuts, before.len()), frame_prefix(before, committed, cuts.last()),
    ensures frame_bases(cuts.push(committed.len()), committed.len()),
        frame_slice(committed, cuts.push(committed.len()), cuts.len() as int) == Seq::<T>::empty(),
        ext_equal(frame_slice(committed, cuts.push(committed.len()), cuts.len() as int - 1),
            frame_slice(committed, cuts, cuts.len() as int - 1)),
        forall |i: int| 0 <= i < cuts.len() - 1 ==> #[trigger]
            ext_equal(frame_slice(before, cuts, i), frame_slice(committed, cuts.push(committed.len()), i)),
{
    suspended_frames_unchanged(before, committed, cuts);
    let next = cuts.push(committed.len());
    child_cuts_valid(cuts, committed.len());
    let depth = cuts.len() as int;
    let height = committed.len() as int;
    assert(next[depth] == height && next[depth - 1] == cuts[depth - 1]);
    assert(frame_slice(committed, next, depth) == committed.subrange(height, height));
    assert(ext_equal(committed.subrange(height, height), Seq::<T>::empty()));
    assert(frame_slice(committed, next, depth - 1) == frame_slice(committed, cuts, depth - 1));
    assert forall |i: int| 0 <= i < cuts.len() - 1 implies #[trigger]
        ext_equal(frame_slice(before, cuts, i), frame_slice(committed, next, i)) by {
        prior_slice_after_entry(committed, cuts, i);
        assert(ext_equal(frame_slice(before, cuts, i), frame_slice(committed, cuts, i)));
    }
}

proof fn child_cuts_valid(cuts: Seq<nat>, height: nat)
    requires frame_bases(cuts, height),
    ensures frame_bases(cuts.push(height), height),
{
    let next = cuts.push(height);
    assert forall |i: int| 0 <= i < next.len() implies #[trigger] next[i] <= height by {
        if i < cuts.len() { assert(next[i] == cuts[i]); }
    }
    assert forall |i: int| 0 <= i < next.len() - 1 implies #[trigger] next[i] <= next[i+1] by {
        if i + 1 < cuts.len() { assert(next[i + 1] == cuts[i + 1]); }
        assert(next[i] == cuts[i]);
    }
}

proof fn prior_slice_after_entry<T>(committed: Seq<T>, cuts: Seq<nat>, i: int)
    requires 0 <= i < cuts.len() - 1,
    ensures frame_slice(committed, cuts.push(committed.len()), i) == frame_slice(committed, cuts, i),
{
    let next = cuts.push(committed.len());
    assert(next[i] == cuts[i] && next[i+1] == cuts[i+1]);
}

/// With one word in a child, its removal from the frame path merges exactly
/// that word into the caller's view without a store or a copy.
pub proof fn child_frame_returned<T>(stack: Seq<T>, cuts: Seq<nat>)
    requires frame_bases(cuts, stack.len()), cuts.len() >= 2, cuts.last() + 1 == stack.len(),
    ensures frame_bases(cuts.drop_last(), stack.len()),
        ext_equal(frame_slice(stack, cuts.drop_last(), cuts.len() as int - 2),
            frame_slice(stack, cuts, cuts.len() as int - 2).push(stack.last())),
        forall |i: int| 0 <= i < cuts.len() - 2 ==> #[trigger]
            ext_equal(frame_slice(stack, cuts, i), frame_slice(stack, cuts.drop_last(), i)),
{
    let parent = cuts.drop_last();
    assert forall |i: int| 0 <= i < parent.len() implies #[trigger] parent[i] <= stack.len() by {
        assert(parent[i] == cuts[i]);
    }
    assert forall |i: int| 0 <= i < parent.len() - 1 implies #[trigger] parent[i] <= parent[i+1] by {
        assert(parent[i] == cuts[i] && parent[i+1] == cuts[i+1]);
    }
    assert forall |i: int| 0 <= i < cuts.len() - 2 implies #[trigger]
        ext_equal(frame_slice(stack, cuts, i), frame_slice(stack, parent, i)) by {
        assert(parent[i] == cuts[i] && parent[i+1] == cuts[i+1]);
    }
    let i = cuts.len() as int - 2;
    let lo = cuts[i] as int;
    let hi = cuts.last() as int;
    assert(0 <= lo <= hi < stack.len());
    assert(ext_equal(stack.subrange(lo, hi+1), stack.subrange(lo, hi).push(stack.last())));
}

pub struct FrameState<T, E> {
    pub stack: Seq<T>,
    pub cuts: Seq<nat>,
    pub error: Option<E>,
}

/// The boundary actions of production replay. Ordinary instructions
/// preserve the active prefix. Entry commits the stack before opening a
/// child. Return reuses the child's word in place. An error freezes both
/// the stack and the frame layout at the failure point during unwinding.
#[verifier::opaque]
pub open spec fn frame_step<T, E>(a: FrameState<T, E>, b: FrameState<T, E>) -> bool {
    if a.error.is_some() {
        b == a
    } else if b.error.is_some() {
        b.cuts == a.cuts && frame_prefix(a.stack, b.stack, a.cuts.last())
    } else {
        (b.cuts == a.cuts && frame_prefix(a.stack, b.stack, a.cuts.last()))
        || (b.cuts == a.cuts.push(b.stack.len()) && frame_prefix(a.stack, b.stack, a.cuts.last()))
        || (a.cuts.len() >= 2 && a.cuts.last() + 1 == a.stack.len()
            && b.cuts == a.cuts.drop_last() && b.stack == a.stack)
    }
}

proof fn frame_step_valid<T, E>(a: FrameState<T,E>, b: FrameState<T,E>)
    requires frame_bases(a.cuts, a.stack.len()), frame_step(a,b),
    ensures frame_bases(b.cuts, b.stack.len()),
{
    reveal(frame_step);
    if a.error.is_some() {
        assert(b == a);
    } else if b.cuts == a.cuts {
        suspended_frames_unchanged(a.stack, b.stack, a.cuts);
    } else if b.cuts == a.cuts.push(b.stack.len()) {
        child_frame_started(a.stack, b.stack, a.cuts);
    } else {
        child_frame_returned(a.stack, a.cuts);
    }
}

/// Induct across entries and returns in any finite execution prefix.
pub proof fn nested_frame_composition<T, E>(states: Seq<FrameState<T, E>>, last: nat)
    requires last < states.len(),
        frame_bases(states[0].cuts, states[0].stack.len()),
        forall |i: int| 0 <= i < last ==> #[trigger] frame_step(states[i], states[i+1]),
    ensures frame_bases(states[last as int].cuts, states[last as int].stack.len()),
        ext_equal(join_frames(states[last as int].stack, states[last as int].cuts,
            states[last as int].cuts.len()), states[last as int].stack),
    decreases last,
{
    let b = states[last as int];
    if last > 0 {
        let i = (last - 1) as nat;
        assert forall |j: int| 0 <= j < i implies #[trigger] frame_step(states[j], states[j+1]) by {
            assert(frame_step(states[j], states[j+1]));
        }
        nested_frame_composition(states, i);
        assert(frame_step(states[i as int], states[i as int + 1]));
        frame_step_valid(states[i as int], b);
    }
    join_frames_is_shared_stack(b.stack, b.cuts, b.cuts.len());
}

proof fn propagate_original_error<T,E>(a: FrameState<T,E>, b: FrameState<T,E>)
    requires a.error.is_some(), frame_step(a,b),
    ensures b == a,
{
    reveal(frame_step);
}

/// Every outward propagation keeps the original error and the physical
/// stack at the failure point, including the deepest failing suffix.
pub proof fn failed_frame_unwind<T,E>(states: Seq<FrameState<T,E>>, first: nat, last: nat)
    requires first <= last < states.len(), states[first as int].error.is_some(),
        forall |i: int| first <= i < last ==> #[trigger] frame_step(states[i], states[i+1]),
    ensures states[last as int] == states[first as int],
    decreases last - first,
{
    if first < last {
        let i = (last-1) as nat;
        assert forall |j: int| first <= j < i implies #[trigger] frame_step(states[j], states[j+1]) by {
            assert(frame_step(states[j], states[j+1]));
        }
        failed_frame_unwind(states, first, i);
        assert(frame_step(states[i as int], states[i as int + 1]));
        propagate_original_error(states[i as int],states[last as int]);
    }
}

proof fn frame_bounds_transitive(cuts: Seq<nat>, last: nat)
    requires last < cuts.len(),
        forall |i: int| 0 <= i < cuts.len() - 1 ==> #[trigger] cuts[i] <= cuts[i+1],
    ensures forall |i: int| 0 <= i <= last ==> #[trigger] cuts[i] <= cuts[last as int],
    decreases last,
{
    if last > 0 {
        frame_bounds_transitive(cuts, (last-1) as nat);
        assert(cuts[last as int - 1] <= cuts[last as int]);
    }
}

/// The local stack in replay is the last part of the generated shared stack.
/// Both a partially paid transfer and a fully paid transfer remove this suffix.
pub proof fn shared_stack_after_arguments<T>(outer: Seq<T>, local: Seq<T>, spent: nat)
    requires spent <= local.len(),
    ensures ext_equal(
        outer + local.take(local.len() as int - spent as int),
        (outer + local).take((outer + local).len() as int - spent as int),
    ),
{
    assert forall |i: int| 0 <= i < local.len() - spent implies
        #[trigger] local.take(local.len() as int - spent as int)[i] == local[i] by {}
}

/// Adding a return word to the local prefix resumes the shared stack.
pub proof fn shared_stack_after_return<T>(outer: Seq<T>, local: Seq<T>, args: nat, result: T)
    requires args <= local.len(),
    ensures ext_equal(
        outer + local.take(local.len() as int - args as int).push(result),
        (outer + local).take((outer + local).len() as int - args as int).push(result),
    ),
{
    shared_stack_after_arguments(outer, local, args);
    let prefix = local.take(local.len() as int - args as int);
    assert(ext_equal(outer + prefix.push(result), (outer + prefix).push(result)));
}
}
