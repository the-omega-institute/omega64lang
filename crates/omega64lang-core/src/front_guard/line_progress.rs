//! line_end returns at the end of the line for every byte string and every
//! cursor inside it. No recorded run is a premise here.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::replay_link::*;

verus! {
/// The facts that check_line establishes on the decoded production code.
pub(super) open spec fn line_code(fs: Seq<Function>, line: usize) -> bool {
    &&& line < fs.len() && fs[line as int].args == 2 && fs[line as int].slots == 2
    &&& line_steps(fs[line as int].code@)
    &&& fs[line as int].code@[21].kind == Kind::Local(Local::Get(1))
    &&& fs[line as int].code@[22].kind == Kind::Finish
}

/// Ticks of one call, read off the input.
pub(super) open spec fn line_price(s: Seq<u8>, from: int) -> int {
    let end = line_limit(s, from);
    2 + 30 * (end - from) + if end == s.len() { 12int } else { 24int }
}

/// One pass of the loop reads at most one byte. It stops at the end of the
/// string and at a line feed.
proof fn pass(fs: Seq<Function>, bytes: Seq<u8>, line: usize, p: Plain, s: Seq<u8>, src: u64, i: int)
    -> (q: Plain)
    requires line_code(fs, line), p.id == line, p.pc == 0, p.x == Words::Empty, p.l == seq![src, i as u64],
        0 <= i <= s.len() <= u64::MAX, held(p.h, src), p.h[src as int] == cells(s),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == if i == s.len() { Plain { pc: 21, paid: p.paid + 11, ..p } }
            else if s[i] == 10 { Plain { pc: 21, paid: p.paid + 23, ..p } }
            else { Plain { pc: 0, l: seq![src, (i + 1) as u64], paid: p.paid + 30, ..p } },
{
    if i == s.len() {
        let q = Plain { pc: 21, paid: p.paid + 11, ..p };
        assert(p.run(fs, bytes, 7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 8); }
        return q;
    }
    let b = Plain { pc: 8, paid: p.paid + 11, ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 7); }
    if s[i] == 10 {
        let q = Plain { pc: 21, paid: p.paid + 23, ..p };
        assert(b.run(fs, bytes, 7) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 8); }
        p.follow(fs, bytes, b, Turn::Go(q));
        return q;
    }
    let c = Plain { pc: 16, paid: p.paid + 23, ..p };
    assert(b.run(fs, bytes, 6) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 7); }
    p.follow(fs, bytes, b, Turn::Go(c));
    let q = Plain { pc: 0, l: p.l.update(1, (i + 1) as u64), paid: p.paid + 30, ..p };
    assert(c.run(fs, bytes, 5) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 6); }
    p.follow(fs, bytes, c, Turn::Go(q));
    assert(q.l =~= seq![src, (i + 1) as u64]);
    q
}

/// From the loop head to the return.
proof fn scan(fs: Seq<Function>, bytes: Seq<u8>, line: usize, p: Plain, s: Seq<u8>, src: u64, i: int)
    -> (q: Plain)
    requires line_code(fs, line), p.id == line, p.pc == 0, p.x == Words::Empty, p.l == seq![src, i as u64],
        0 <= i <= s.len() <= u64::MAX, held(p.h, src), p.h[src as int] == cells(s),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: 22, x: Words::Put(line_limit(s, i) as u64, Box::new(Words::Empty)),
            l: seq![src, line_limit(s, i) as u64], paid: p.paid + line_price(s, i) - 2, ..p }),
        i <= line_limit(s, i) <= s.len(),
    decreases s.len() - i,
{
    extent(s, i, s.len() as int, Scan::Line);
    let a = pass(fs, bytes, line, p, s, src, i);
    if i < s.len() && s[i] != 10 {
        let q = scan(fs, bytes, line, a, s, src, i + 1);
        p.follow(fs, bytes, a, Turn::Go(q));
        q
    } else {
        let q = Plain { pc: 22, x: Words::Put(i as u64, Box::new(Words::Empty)), paid: a.paid + 1, ..a };
        assert(a.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
        p.follow(fs, bytes, a, Turn::Go(q));
        q
    }
}

/// The caller finds one word for its two arguments, at an exact price.
pub(super) open spec fn line_done(p: Plain, x: Words, s: Seq<u8>, from: int) -> Plain {
    Plain { pc: (p.pc + 1) as usize, x: Words::Put(line_limit(s, from) as u64, Box::new(x)),
        paid: p.paid + line_price(s, from), ..p }
}

pub(super) proof fn line_returns(fs: Seq<Function>, bytes: Seq<u8>, line: usize, p: Plain, x: Words,
    s: Seq<u8>, src: u64, from: int)
    requires line_code(fs, line), line < p.id, p.depth < 128,
        fs[p.id as int].code@[p.pc as int].kind == Kind::Call(line),
        0 <= from <= s.len() <= u64::MAX, held(p.h, src), p.h[src as int] == cells(s),
        p.x == Words::Put(from as u64, Box::new(Words::Put(src, Box::new(x)))),
    ensures p.leads(fs, bytes, Turn::Go(line_done(p, x, s, from))),
        from <= line_limit(s, from) <= s.len(),
{
    reveal_with_fuel(top, 3);
    let a = p.turn(fs, bytes)->Go_0;
    assert(p.run(fs, bytes, 1) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 2); }
    assert(a.l =~= seq![src, from as u64]);
    let b = scan(fs, bytes, line, a, s, src, from);
    p.follow(fs, bytes, a, Turn::Go(b));
    assert(b.run(fs, bytes, 1) == Turn::Go(line_done(p, x, s, from))) by { reveal_with_fuel(Plain::run, 2); }
    p.follow(fs, bytes, b, Turn::Go(line_done(p, x, s, from)));
}

/// line_end always returns: every outcome that the replay contracts allow
/// ends at the caller's next instruction. The price is the only resource.
pub(super) proof fn line_always_returns(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine,
    line: usize, p: Plain, x: Words, s: Seq<u8>, src: u64, from: int) -> (n: nat)
    requires line_code(fs, line), poised(fs, total, m, p), line < p.id, p.depth < 128,
        fs[p.id as int].code@[p.pc as int].kind == Kind::Call(line),
        0 <= from <= s.len(), held(p.h, src), p.h[src as int] == cells(s),
        p.x == Words::Put(from as u64, Box::new(Words::Put(src, Box::new(x)))),
        p.paid + line_price(s, from) <= total,
    ensures surely(fs, bytes, total, m, n, Turn::Go(line_done(p, x, s, from))),
{
    let q = line_done(p, x, s, from);
    sized(fs, total, m, p);
    assert(cells(s).len() == s.len());
    line_returns(fs, bytes, line, p, x, s, src, from);
    carried(fs, bytes, total, m, p, Turn::Go(q))
}
}
