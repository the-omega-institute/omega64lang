//! Local execution and reachability checks for procedure control flow.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    ensures result.is_some() <==> (callee < caller && args <= 64
        && 1 <= depth < 128 && prefix as int <= (depth as int - 1) * 127
        && args <= local <= 128 && local as int - args < 128),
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
