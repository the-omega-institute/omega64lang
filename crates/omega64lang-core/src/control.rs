//! Local execution and reachability checks for procedure control flow.
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, prelude::*};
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReplayFrame {
    pub pc: usize,
    pub depth: usize,
    pub base: usize,
}

#[derive(Clone, Copy)]
pub enum PcMove {
    Next,
    Forward(usize),
    Backward(usize),
    IfFalse { target: usize, truth: bool },
}

/// Commit the instruction pointer only after the selected edge is valid.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == valid_pc_move(old(frame).pc, len, edge),
        final(frame).pc as int ==
            if ok { selected_pc(old(frame).pc, edge) } else { old(frame).pc as int },
        final(frame).base == old(frame).base, final(frame).depth == old(frame).depth,
))]
pub fn advance_replay_pc(frame: &mut ReplayFrame, len: usize, edge: PcMove) -> bool {
    let (target, jump, backward) = match edge {
        PcMove::Next => (None, false, false),
        PcMove::Forward(to) => (Some(to), true, false),
        PcMove::Backward(to) => (Some(to), true, true),
        PcMove::IfFalse { target, truth } => (Some(target), !truth, false),
    };
    let Some(next) = next_pc(frame.pc, len, target, jump, backward) else {
        return false;
    };
    frame.pc = next;
    true
}

/// Apply an existing metering result directly to replay's remaining fuel.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (spent <= *old(fuel)),
        *final(fuel) as int == if ok { *old(fuel) as int - spent as int } else { *old(fuel) as int },
))]
pub fn debit_replay_ticks(fuel: &mut usize, spent: usize) -> bool {
    let Some(left) = crate::charge(*fuel, spent) else {
        return false;
    };
    *fuel = left;
    true
}

/// The if and set instructions both pay for one take before looking at the
/// active frame. An available tick is spent even when the frame is empty.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == if *old(fuel) == 0 { Err(Fault::Fuel) }
            else if base >= old(stack)@.len() { Err(Fault::Stack) }
            else { Ok(old(stack)@.last()) },
        *final(fuel) as int == if *old(fuel) == 0 { 0 } else { *old(fuel) as int - 1 },
        ext_equal(final(stack)@, if out.is_ok() { old(stack)@.drop_last() } else { old(stack)@ }),
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn take_replay_word<T>(
    stack: &mut Vec<T>, base: usize, fuel: &mut usize,
) -> Result<T, Fault> {
    if !debit_replay_ticks(fuel, 1) {
        return Err(Fault::Fuel);
    }
    pop_frame(stack, base).ok_or(Fault::Stack)
}

#[derive(Clone, Copy)]
pub enum ReplayControl {
    If(usize),
    Loop,
    Move(PcMove),
    Return,
}

#[derive(PartialEq, Eq)]
pub enum ReplayProgress<T> {
    Moved,
    Condition { target: usize, word: T },
    Returned,
    Fuel,
    EmptyFrame,
    InvalidTarget,
    InvalidReturn,
}

/// Execute the control part of one real replay instruction. The if word is
/// returned with its PC still pending so the caller can record the K5 rows.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == replay_control_outcome(old(stack)@, *old(frame), len, *old(fuel), control),
        final(frame).depth == old(frame).depth && final(frame).base == old(frame).base,
        final(frame).pc as int == if out == ReplayProgress::Moved {
            selected_pc(old(frame).pc, direct_control_move(control))
        } else { old(frame).pc as int },
        *final(fuel) as int == *old(fuel) as int - replay_control_ticks(*old(fuel), control),
        ext_equal(final(stack)@, replay_control_stack(old(stack)@, out)),
        old(frame).base <= old(stack)@.len() ==>
            frame_prefix(old(stack)@, final(stack)@, old(frame).base as nat),
))]
pub fn replay_control_step<T: Copy>(
    stack: &mut Vec<T>, frame: &mut ReplayFrame, len: usize, fuel: &mut usize,
    control: ReplayControl,
) -> ReplayProgress<T> {
    let edge = match control {
        ReplayControl::If(target) => {
            return match take_replay_word(stack, frame.base, fuel) {
                Ok(word) => ReplayProgress::Condition { target, word },
                Err(Fault::Fuel) => ReplayProgress::Fuel,
                Err(Fault::Stack) => ReplayProgress::EmptyFrame,
            };
        }
        ReplayControl::Loop => {
            if !debit_replay_ticks(fuel, 1) {
                return ReplayProgress::Fuel;
            }
            PcMove::Next
        }
        ReplayControl::Move(edge) => edge,
        ReplayControl::Return => {
            return if return_word(stack, frame.base).is_some() {
                ReplayProgress::Returned
            } else {
                ReplayProgress::InvalidReturn
            };
        }
    };
    if advance_replay_pc(frame, len, edge) {
        ReplayProgress::Moved
    } else {
        ReplayProgress::InvalidTarget
    }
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
pub open spec fn valid_pc_move(pc: usize, len: usize, edge: PcMove) -> bool {
    pc < len && match edge {
        PcMove::Next => pc + 1 < len,
        PcMove::Forward(to) => pc < to < len,
        PcMove::Backward(to) => to < pc && to < len,
        PcMove::IfFalse { target, truth } => pc < target < len && (!truth || pc + 1 < len),
    }
}

pub open spec fn selected_pc(pc: usize, edge: PcMove) -> int {
    match edge {
        PcMove::Next => pc as int + 1,
        PcMove::Forward(to) | PcMove::Backward(to) => to as int,
        PcMove::IfFalse { target, truth } => if truth { pc as int + 1 } else { target as int },
    }
}

pub open spec fn direct_control_move(control: ReplayControl) -> PcMove {
    match control {
        ReplayControl::Move(edge) => edge,
        _ => PcMove::Next,
    }
}

pub open spec fn replay_control_ticks(fuel: usize, control: ReplayControl) -> int {
    if fuel > 0 && matches!(control, ReplayControl::If(_) | ReplayControl::Loop) { 1 } else { 0 }
}

pub open spec fn replay_control_outcome<T>(
    stack: Seq<T>, frame: ReplayFrame, len: usize, fuel: usize, control: ReplayControl,
) -> ReplayProgress<T> {
    match control {
        ReplayControl::If(target) => {
            if fuel == 0 { ReplayProgress::Fuel }
            else if frame.base >= stack.len() { ReplayProgress::EmptyFrame }
            else { ReplayProgress::Condition { target, word: stack.last() } }
        }
        ReplayControl::Return => {
            if frame.base + 1 == stack.len() { ReplayProgress::Returned }
            else { ReplayProgress::InvalidReturn }
        }
        _ => {
            if matches!(control, ReplayControl::Loop) && fuel == 0 { ReplayProgress::Fuel }
            else if valid_pc_move(frame.pc, len, direct_control_move(control)) { ReplayProgress::Moved }
            else { ReplayProgress::InvalidTarget }
        }
    }
}

pub open spec fn replay_control_stack<T>(stack: Seq<T>, out: ReplayProgress<T>) -> Seq<T> {
    match out {
        ReplayProgress::Condition { .. } => stack.drop_last(),
        _ => stack,
    }
}

/// Substitute the executable control step's postconditions into the
/// existing frame transition. Returning from the root keeps its final slice.
pub proof fn replay_control_refines_frames<T>(
    stack: Seq<T>, after: Seq<T>, cuts: Seq<nat>, frame: ReplayFrame, len: usize,
    fuel: usize, control: ReplayControl, out: ReplayProgress<T>,
)
    requires frame_bases(cuts, stack.len()), frame.base == cuts.last(),
        out == replay_control_outcome(stack, frame, len, fuel, control),
        ext_equal(after, replay_control_stack(stack, out)),
    ensures frame_step(
        FrameState { stack, cuts, error: None::<ReplayProgress<T>> },
        FrameState {
            stack: after,
            cuts: if out == ReplayProgress::Returned && cuts.len() > 1 { cuts.drop_last() } else { cuts },
            error: match out {
                ReplayProgress::Moved | ReplayProgress::Returned | ReplayProgress::Condition { .. } => None,
                _ => Some(out),
            },
        },
    ),
{
    reveal(frame_step);
    if matches!(out, ReplayProgress::Condition { .. }) {
        assert(frame.base < stack.len());
        assert(ext_equal(stack.take(frame.base as int), after.take(frame.base as int)));
    }
    if out == ReplayProgress::Returned {
        assert(cuts.last() + 1 == stack.len());
    }
}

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

/// Values keep their K5 source across a local load or store.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReplayWord {
    pub value: u64,
    pub origin: Option<(usize, u64)>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.value == value, out.origin.is_none(),
))]
pub fn literal(value: u64) -> ReplayWord {
    ReplayWord { value, origin: None }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Local {
    Push(u64),
    Get(usize),
    Set(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalFault {
    Slot,
    Frame,
    Fuel,
    Underflow,
    Overflow,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn local_slot_ok(op: Local, count: nat) -> bool {
    match op {
        Local::Push(_) => true,
        Local::Get(i) | Local::Set(i) => i < count,
    }
}

pub open spec fn local_status(op: Local, count: nat, base: usize, height: nat, fuel: usize)
    -> Result<(), LocalFault>
{
    if !local_slot_ok(op, count) { Err(LocalFault::Slot) }
    else if base > height { Err(LocalFault::Frame) }
    else if fuel == 0 { Err(LocalFault::Fuel) }
    else if op is Set {
        if base == height { Err(LocalFault::Underflow) } else { Ok(()) }
    } else if height >= 16384 { Err(LocalFault::Overflow) }
    else { Ok(()) }
}

pub open spec fn local_stack(op: Local, stack: Seq<ReplayWord>, slots: Seq<ReplayWord>)
    -> Seq<ReplayWord>
{
    match op {
        Local::Push(n) => stack.push(ReplayWord { value: n, origin: None }),
        Local::Get(i) => stack.push(slots[i as int]),
        Local::Set(_) => stack.drop_last(),
    }
}

pub open spec fn local_slots(op: Local, stack: Seq<ReplayWord>, slots: Seq<ReplayWord>)
    -> Seq<ReplayWord>
{
    match op {
        Local::Set(i) => slots.update(i as int, stack.last()),
        _ => slots,
    }
}
}

pub const LOCAL_PUSH: &[u8; 4] = &[b'h', b'.', b'p', b'('];
pub const LOCAL_GET: &[u8; 6] = &[b'h', b'.', b'p', b'(', b'r', b'['];
pub const LOCAL_SET: &[u8; 2] = &[b'r', b'['];

#[cfg(verus_keep_ghost)]
use crate::business_render::{decimal, decimal_law, decimal_value};

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn local_statement(op: Local) -> Seq<u8> {
    match op {
        Local::Push(n) => LOCAL_PUSH@ + decimal(n) + b");\n"@,
        Local::Get(i) => LOCAL_GET@ + decimal(i as u64) + b"]);\n"@,
        Local::Set(i) => LOCAL_SET@ + decimal(i as u64) + b"]=h.take();\n"@,
    }
}

pub open spec fn local_node(op: Local) -> Seq<u8> {
    match op {
        Local::Push(n) => b"push "@ + decimal(n) + b"\n"@,
        Local::Get(i) => b"get "@ + decimal(i as u64) + b"\n"@,
        Local::Set(i) => b"set "@ + decimal(i as u64) + b"\n"@,
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
// Recover bytes at their original offsets before interpreting any digits.
proof fn same_argument(prefix: Seq<u8>, a: Seq<u8>, b: Seq<u8>, suffix: Seq<u8>)
    requires prefix + a + suffix == prefix + b + suffix,
    ensures a == b,
{
    let left = prefix + a + suffix;
    let right = prefix + b + suffix;
    assert((prefix + a).len() == prefix.len() + a.len());
    assert((prefix + b).len() == prefix.len() + b.len());
    assert(left.len() == (prefix + a).len() + suffix.len());
    assert(right.len() == (prefix + b).len() + suffix.len());
    assert(a.len() == b.len());
    assert_seqs_equal!(a, b, i => {
        let k = prefix.len() + i;
        assert(left[k] == (prefix + a)[k] == a[i]);
        assert(right[k] == (prefix + b)[k] == b[i]);
    });
}

proof fn same_decimal(prefix: Seq<u8>, x: u64, y: u64, suffix: Seq<u8>)
    requires prefix + decimal(x) + suffix == prefix + decimal(y) + suffix,
    ensures x == y,
{
    same_argument(prefix, decimal(x), decimal(y), suffix);
    decimal_law(x);
    decimal_law(y);
}

proof fn local_tag(op: Local)
    ensures
        (local_statement(op)[0] == b'r') == (op is Set),
        !(op is Set) ==> ((local_statement(op)[4] == b'r') == (op is Get)),
{
    let s = local_statement(op);
    match op {
        Local::Push(n) => {
            decimal_law(n);
            assert(s[0] == b'h');
            assert(s[4] == decimal(n)[0]);
            assert(b'0' <= decimal(n)[0] <= b'9');
        },
        Local::Get(_) => { assert(s[0] == b'h'); assert(s[4] == b'r'); },
        Local::Set(_) => { assert(s[0] == b'r'); },
    }
}

/// Equal live statements recover the operation and its raw argument, even
/// when two distinct local slots hold equal words.
pub proof fn local_injective(a: Local, b: Local)
    requires local_statement(a) == local_statement(b),
    ensures a == b,
{
    local_tag(a);
    local_tag(b);
    match (a, b) {
        (Local::Push(x), Local::Push(y)) => same_decimal(LOCAL_PUSH@, x, y, b");\n"@),
        (Local::Get(x), Local::Get(y)) => same_decimal(LOCAL_GET@, x as u64, y as u64, b"]);\n"@),
        (Local::Set(x), Local::Set(y)) => same_decimal(LOCAL_SET@, x as u64, y as u64, b"]=h.take();\n"@),
        _ => {},
    }
}
}

/// The node is present even when control flow omits the Rust statement.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(nodes)@ == old(nodes)@ + local_node(op),
        final(rust)@ == if live { old(rust)@ + local_statement(op) } else { old(rust)@ },
))]
pub fn append_local(rust: &mut Vec<u8>, nodes: &mut Vec<u8>, op: Local, live: bool) {
    use crate::business_render::{append, write_decimal};
    let (name, prefix, n, suffix): (&[u8], &[u8], u64, &[u8]) = match op {
        Local::Push(n) => (b"push ", LOCAL_PUSH, n, b");\n"),
        Local::Get(i) => (b"get ", LOCAL_GET, i as u64, b"]);\n"),
        Local::Set(i) => (b"set ", LOCAL_SET, i as u64, b"]=h.take();\n"),
    };
    append(nodes, name);
    write_decimal(nodes, n);
    append(nodes, b"\n");
    if live {
        append(rust, prefix);
        write_decimal(rust, n);
        append(rust, suffix);
    }
}

/// Supply the parser's stack_after check and its underflow diagnostic.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if op is Set { (1usize, 0usize) } else { (0usize, 1usize) },
))]
pub fn local_effect(op: Local) -> (usize, usize) {
    match op {
        Local::Set(_) => (1, 0),
        _ => (0, 1),
    }
}

/// H.p and H.take charge before checking stack capacity or underflow.
/// A malformed decoded slot or frame is rejected before either call.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == local_status(op, old(slots)@.len(), base, old(stack)@.len(), *old(fuel)),
        *final(fuel) as int == if local_slot_ok(op, old(slots)@.len())
            && base <= old(stack)@.len() && *old(fuel) > 0 {
            *old(fuel) as int - 1
        } else { *old(fuel) as int },
        final(stack)@ == if out.is_ok() { local_stack(op, old(stack)@, old(slots)@) }
            else { old(stack)@ },
        final(slots)@ == if out.is_ok() { local_slots(op, old(stack)@, old(slots)@) }
            else { old(slots)@ },
        base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, base as nat),
))]
pub fn replay_local(
    op: Local, stack: &mut Vec<ReplayWord>, slots: &mut [ReplayWord], base: usize, fuel: &mut usize,
) -> Result<(), LocalFault> {
    if let Local::Get(i) | Local::Set(i) = op {
        if i >= slots.len() {
            return Err(LocalFault::Slot);
        }
    }
    if base > stack.len() {
        return Err(LocalFault::Frame);
    }
    let word = match op {
        Local::Set(i) => {
            let taken = match take_replay_word(stack, base, fuel) {
                Ok(word) => word,
                Err(Fault::Fuel) => return Err(LocalFault::Fuel),
                Err(Fault::Stack) => return Err(LocalFault::Underflow),
            };
            slots[i] = taken;
            return Ok(());
        }
        Local::Get(i) => slots[i],
        Local::Push(n) => literal(n),
    };
    let (spent, status) = commit_output(stack, base, Some(word), *fuel);
    *fuel -= spent;
    match status {
        Ok(()) => Ok(()),
        Err(Fault::Fuel) => Err(LocalFault::Fuel),
        Err(Fault::Stack) => Err(LocalFault::Overflow),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn values(words: Seq<ReplayWord>) -> Seq<u64> {
    Seq::new(words.len(), |i: int| words[i].value)
}

/// Physical H.p / H.take semantics in bootstrap/runtime.o64. The generated
/// stack carries no K5 origins and H.take cannot see the caller's frame base.
pub open spec fn physical_local(op: Local, stack: Seq<u64>, slots: Seq<u64>, fuel: usize)
    -> (Seq<u64>, Seq<u64>, Result<(), LocalFault>)
    recommends local_slot_ok(op, slots.len()),
{
    if fuel == 0 {
        (stack, slots, Err(LocalFault::Fuel))
    } else {
        match op {
            Local::Set(i) => if stack.len() == 0 {
                (stack, slots, Err(LocalFault::Underflow))
            } else {
                (stack.drop_last(), slots.update(i as int, stack.last()), Ok(()))
            },
            _ if stack.len() >= 16384 => (stack, slots, Err(LocalFault::Overflow)),
            Local::Get(i) => (stack.push(slots[i as int]), slots, Ok(())),
            Local::Push(n) => (stack.push(n), slots, Ok(())),
        }
    }
}

/// A live local statement selects one transition. A set in a nested frame
/// needs a local word: on an empty suffix, the physical pop could otherwise
/// consume a caller word. At the root both machines report underflow.
pub proof fn local_correspondence(
    emitted: Local, op: Local, stack: Seq<ReplayWord>, slots: Seq<ReplayWord>,
    base: usize, fuel: usize,
)
    requires
        local_statement(emitted) == local_statement(op),
        local_slot_ok(op, slots.len()),
        base <= stack.len(),
        op is Set && base > 0 && fuel > 0 ==> base < stack.len(),
    ensures ({
        let status = local_status(op, slots.len(), base, stack.len(), fuel);
        let after = if status.is_ok() { local_stack(op, stack, slots) } else { stack };
        let locals = if status.is_ok() { local_slots(op, stack, slots) } else { slots };
        physical_local(emitted, values(stack), values(slots), fuel)
            == (values(after), values(locals), status)
    }),
{
    local_injective(emitted, op);
    if local_status(op, slots.len(), base, stack.len(), fuel).is_ok() {
        match op {
            Local::Push(n) => {
                assert_seqs_equal!(values(local_stack(op, stack, slots)), values(stack).push(n));
            },
            Local::Get(i) => {
                assert_seqs_equal!(values(local_stack(op, stack, slots)), values(stack).push(values(slots)[i as int]));
            },
            Local::Set(i) => {
                assert_seqs_equal!(values(stack.drop_last()), values(stack).drop_last());
                assert_seqs_equal!(values(local_slots(op, stack, slots)),
                    values(slots).update(i as int, values(stack).last()));
            },
        }
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Compose local_effect and stack_after with the depth observed on arrival,
/// then consume replay_local's actual return. Neither a local operand nor a
/// successful transition is assumed. A mismatched arrival is rejected first.
pub proof fn parsed_local_step(
    op: Local, emitted: Local, depth: usize, take: usize, give: usize, next: usize,
    stack: Seq<ReplayWord>, slots: Seq<ReplayWord>, base: usize, fuel: usize,
    after: Seq<ReplayWord>, locals: Seq<ReplayWord>, left: usize, out: Result<(), LocalFault>,
)
    requires
        local_statement(op) == local_statement(emitted),
        local_slot_ok(op, slots.len()),
        (take, give) == if op is Set { (1usize, 0usize) } else { (0usize, 1usize) },
        take <= depth,
        next == depth - take + give,
        stack.len() == base + depth,
        out == local_status(op, slots.len(), base, stack.len(), fuel),
        left as int == if fuel > 0 { fuel - 1 } else { fuel as int },
        after == if out.is_ok() { local_stack(op, stack, slots) } else { stack },
        locals == if out.is_ok() { local_slots(op, stack, slots) } else { slots },
    ensures
        emitted == op,
        physical_local(emitted, values(stack), values(slots), fuel)
            == (values(after), values(locals), out),
        out.is_ok() ==> after.len() == base + next,
        out.is_err() ==> after == stack && locals == slots,
        (out == Err(LocalFault::Fuel)) == (fuel == 0),
        (out == Err(LocalFault::Overflow)) == (fuel > 0 && !(op is Set) && stack.len() >= 16384),
        out.is_ok() || out == Err(LocalFault::Fuel) || out == Err(LocalFault::Overflow),
        left as int == if out == Err(LocalFault::Fuel) { fuel as int } else { fuel - 1 },
{
    local_injective(op, emitted);
    local_correspondence(emitted, op, stack, slots, base, fuel);
    match op {
        Local::Set(_) => { assert(base < stack.len()); },
        _ => {},
    }
}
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

/// Enter a child with its own cursor, keeping the parent cursor available for
/// resumption. A failed entry still commits the ticks and pops already paid.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        *final(fuel) <= *old(fuel),
        ext_equal(final(stack)@, old(stack)@.take(
            old(stack)@.len() as int - (*old(fuel) as int - *final(fuel) as int))),
        parent.base <= old(stack)@.len() ==> frame_prefix(old(stack)@, final(stack)@, parent.base as nat),
        match out {
            Err(Fault::Stack) =>
                !shared_call_allowed(caller, callee, args, parent.depth, parent.base, old(stack)@.len())
                && *final(fuel) == *old(fuel),
            Err(Fault::Fuel) =>
                shared_call_allowed(caller, callee, args, parent.depth, parent.base, old(stack)@.len())
                && *old(fuel) < args && *final(fuel) == 0,
            Ok(child) =>
                shared_call_allowed(caller, callee, args, parent.depth, parent.base, old(stack)@.len())
                && *final(fuel) as int + args == *old(fuel)
                && child.pc == 0 && child.depth == parent.depth + 1 && child.depth <= 128
                && child.base == final(stack)@.len() && child.base >= parent.base
                && child.base + 128 <= 16384,
        },
        forall |i: int| 0 <= i < 64 ==> #[trigger] final(slots)@[i] ==
            if args as int - (*old(fuel) as int - *final(fuel) as int) <= i < args {
                old(stack)@[old(stack)@.len() as int - args as int + i]
            } else {
                old(slots)@[i]
            },
))]
pub fn enter_replay_child<T: Copy>(
    stack: &mut Vec<T>, slots: &mut [T; 64], caller: usize, callee: usize,
    args: usize, parent: ReplayFrame, fuel: &mut usize,
) -> Result<ReplayFrame, Fault> {
    let (spent, entry) = start_call(stack, slots, caller, callee, args, parent.depth, parent.base, *fuel);
    let charged = debit_replay_ticks(fuel, spent);
    #[cfg(verus_keep_ghost)]
    proof! { assert(charged); }
    let _ = charged;
    let base = entry?;
    Ok(ReplayFrame { pc: 0, depth: parent.depth + 1, base })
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
