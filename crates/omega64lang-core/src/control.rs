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
    requires args <= old(caller)@.len(), args <= 64,
    ensures
        result.0 == if fuel < args { fuel } else { args },
        result.1 == (args <= fuel),
        ext_equal(final(caller)@, old(caller)@.take(old(caller)@.len() as int - result.0 as int)),
        forall |i: int| 0 <= i < 64 ==> #[trigger] final(slots)@[i] ==
            if args as int - result.0 as int <= i < args {
                old(caller)@[old(caller)@.len() as int - args as int + i]
            } else {
                old(slots)@[i]
            },
))]
pub fn transfer_arguments<T: Copy>(
    caller: &mut Vec<T>, slots: &mut [T; 64], args: usize, fuel: usize,
) -> (usize, bool) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = caller@; let ghost prior = slots@; }
    let (spent, ready) = argument_ticks(fuel, args);
    let mut i = args;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant spent <= args, args - spent <= i <= args <= 64,
            prior.len() == 64,
            ext_equal(caller@, before.take(before.len() as int - (args as int - i as int))),
            args <= before.len(),
            forall |j: int| 0 <= j < 64 ==> #[trigger] slots@[j] ==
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

/// Validate the call before transferring any operands.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.0 <= fuel,
        match result.1 {
            Err(Fault::Stack) => !call_allowed(caller, callee, args, depth, prefix, old(stack)@.len())
                && result.0 == 0,
            Err(Fault::Fuel) => call_allowed(caller, callee, args, depth, prefix, old(stack)@.len())
                && fuel < args && result.0 == fuel,
            Ok(child) => call_allowed(caller, callee, args, depth, prefix, old(stack)@.len())
                && args <= fuel && result.0 == args && child == prefix + final(stack)@.len()
                && child + 128 <= 16384 && child <= depth as int * 127,
        },
        ext_equal(final(stack)@, old(stack)@.take(old(stack)@.len() as int - result.0 as int)),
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
    let Some((_, child)) = call_frame(caller, callee, args, depth, prefix, stack.len()) else {
        return (0, Err(Fault::Stack));
    };
    let (spent, ready) = transfer_arguments(stack, slots, args, fuel);
    (spent, if ready { Ok(child) } else { Err(Fault::Fuel) })
}

/// A returning frame owns exactly one local value.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_some() <==> local@.len() == 1,
        result.is_some() ==> result.unwrap() == local@[0],
))]
pub fn return_word<T: Copy>(local: &[T]) -> Option<T> {
    if local.len() == 1 { Some(local[0]) } else { None }
}

/// Resume a caller after the committed argument transfer.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        match result {
            Ok(word) => out == Ok(()) && ext_equal(final(caller)@, old(caller)@.push(word)),
            Err(error) => out == Err(error) && ext_equal(final(caller)@, old(caller)@),
        },
))]
pub fn finish_call<T, E>(caller: &mut Vec<T>, result: Result<T, E>) -> Result<(), E> {
    caller.push(result?);
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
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
