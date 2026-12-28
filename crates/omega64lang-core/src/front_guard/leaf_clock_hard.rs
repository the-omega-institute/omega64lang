//! The two selector branches at the start of clock_hard.
use super::*;
use alloc::boxed::Box;
use super::helper_progress::{bit, calls, gave};
use super::leaf_clock::{last_body, last_call, returned};
use super::leaf_clock_100::{zero_body, zero_call};
use super::leaf_clock_100_code::{zero_audited, zero_id};
use super::leaf_clock_code::{clock_audited, last_id};
use super::leaf_scalars::{at, binary_by, branch, combine, enter, goes, goes_on, inner, load, one};
use super::leaf_walks::{goes_walks, stores, stores_walks, walks_back, walks_goes, walks_on, walks_run};
use super::plain::*;

verus! {
/// The two headers are read from the same table that check_last_code checks.
proof fn early_listed(fs: Seq<Function>, hard: usize)
    requires last_code(fs, hard),
    ensures
        fs[hard as int].args == 3, fs[hard as int].slots == 16,
        zero_id(fs, hard) < hard, last_id(fs, hard) < hard,
        ({
            let c = fs[hard as int].code@;
            &&& c[0].kind == Kind::Local(Local::Get(0)) && c[1].kind == Kind::Local(Local::Push(61184))
            &&& c[2].kind == Kind::Op(10) && c[3].kind == Kind::If(11)
            &&& c[4].kind == Kind::Local(Local::Get(0)) && c[5].kind == Kind::Local(Local::Get(1))
            &&& c[6].kind == Kind::Local(Local::Get(2)) && c[7].kind == Kind::Call(zero_id(fs, hard))
            &&& c[8].kind == Kind::Op(8) && c[9].kind == Kind::Return
            &&& c[11].kind == Kind::Local(Local::Get(0)) && c[12].kind == Kind::Local(Local::Push(32512))
            &&& c[13].kind == Kind::Op(10) && c[14].kind == Kind::If(22)
            &&& c[15].kind == Kind::Local(Local::Get(0)) && c[16].kind == Kind::Local(Local::Get(1))
            &&& c[17].kind == Kind::Local(Local::Get(2)) && c[18].kind == Kind::Call(last_id(fs, hard))
            &&& c[19].kind == Kind::Op(8) && c[20].kind == Kind::Return
        }),
{
    reveal(last_code);
    zero_audited(fs, hard);
    clock_audited(fs, hard);
}

pub(super) open spec fn hard_slots(sel: u64, a: u64, b: u64) -> Seq<u64> {
    seq![sel, a, b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}

/// sel key eq if
proof fn selector_test(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, key: u64) -> (q: Plain)
    requires p.pc < 900, p.l.len() > 0, p.x == Words::Empty,
        at(fs, p, 0) == Kind::Local(Local::Get(0)), at(fs, p, 1) == Kind::Local(Local::Push(key)),
        at(fs, p, 2) == Kind::Op(10), at(fs, p, 3) == Kind::If((p.pc + 11) as usize),
    ensures goes(fs, bytes, p, 4, q),
        q == (Plain { pc: (p.pc + if p.l[0] == key { 4usize } else { 11usize }) as usize, paid: p.paid + 7, ..p }),
{
    let r = binary_by(fs, bytes, p, 0, key, 10);
    let q = branch(fs, bytes, r, (p.pc + 11) as usize, bit(p.l[0] == key), Words::Empty);
    goes_on(fs, bytes, p, 3, r, 1, q);
    q
}

/// Call 89, take the matching selector branch, and execute its Return.
/// Counts start at the parent's Call and include the Return.
pub(super) proof fn hard_early_call(fs: Seq<Function>, bytes: Seq<u8>, hard: usize, p: Plain, x: Words,
    sel: u64, a: u64, b: u64)
    requires last_code(fs, hard), calls(fs, p, hard), sel == 61184 || sel == 32512 && b != 0,
        p.x == Words::Put(b, Box::new(Words::Put(a, Box::new(Words::Put(sel, Box::new(x)))))),
    ensures ({
        let zero = sel == 61184;
        let s = if zero { zero_body(a, b) } else { last_body(a, b) };
        let value = sel | s.value;
        let steps = (if zero { 11nat } else { 15nat }) + s.steps;
        let ticks = (if zero { 19int } else { 26int }) + s.ticks;
        let pc = if zero { 9usize } else { 20usize };
        let r = inner(p, hard, x, pc, one(value), hard_slots(sel, a, b), ticks);
        &&& p.run(fs, bytes, (steps - 1) as nat) == Turn::Go(r)
        &&& at(fs, r, 0) == Kind::Return
        &&& r.turn(fs, bytes) == Turn::Go(gave(p, value, x, p.paid + ticks))
        &&& stores(fs, bytes, p, x, value, steps, ticks, p.h, 0)
    }),
{
    early_listed(fs, hard);
    zero_audited(fs, hard);
    clock_audited(fs, hard);
    let args = seq![sel, a, b];
    let l = hard_slots(sel, a, b);
    assert(top(p.x, 3) == Some((args, x))) by {
        reveal_with_fuel(top, 4);
        assert(top(p.x, 3)->Some_0.0 =~= args);
    }
    let entry = enter(fs, bytes, p, x, hard, args, l);
    let first = selector_test(fs, bytes, entry, 61184);
    goes_on(fs, bytes, p, 1, entry, 4, first);
    let zero = sel == 61184;
    let start = if zero { first } else {
        let next = selector_test(fs, bytes, first, 32512);
        goes_on(fs, bytes, p, 5, first, 4, next);
        next
    };
    let before: nat = if zero { 5 } else { 9 };
    let a0 = load(fs, bytes, start, 0);
    let a1 = load(fs, bytes, a0, 1);
    let call = load(fs, bytes, a1, 2);
    goes_on(fs, bytes, p, before, start, 1, a0);
    goes_on(fs, bytes, p, before + 1, a0, 1, a1);
    goes_on(fs, bytes, p, before + 2, a1, 1, call);

    if zero { zero_call(fs, bytes, hard, call, one(sel), a, b); }
    else { last_call(fs, bytes, hard, call, one(sel), a, b); }
    let s = if zero { zero_body(a, b) } else { last_body(a, b) };
    stores_walks(fs, bytes, call, one(sel), s.value, 1 + s.steps, 2 + s.ticks, call.h, 0);
    let merged = gave(call, s.value, one(sel), call.paid + 2 + s.ticks);
    let n = before + 4 + s.steps;
    goes_walks(fs, bytes, p, before + 3, call);
    walks_on(fs, bytes, p, before + 3, call, 1 + s.steps, merged);
    let r = combine(fs, bytes, merged, 8, sel, s.value, Words::Empty);
    walks_goes(fs, bytes, p, n, merged, 1, r);
    walks_run(fs, bytes, p, n + 1, r);
    let q = returned(fs, bytes, r, sel | s.value);
    assert(r.turn(fs, bytes) == Turn::Go(q)) by { reveal_with_fuel(goes, 2); }
    walks_goes(fs, bytes, p, n + 1, r, 1, q);
    walks_back(fs, bytes, p, x, sel | s.value, n + 2, q.paid - p.paid, p.h, 0);
}
}
