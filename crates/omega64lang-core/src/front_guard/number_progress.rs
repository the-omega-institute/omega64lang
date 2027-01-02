//! number and operation_id on every token. Both end. number stops at the
//! caller's message for each token outside the numeral grammar.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::row_code::*;
use super::helper_progress::*;
use crate::{ascii_digit, digits_in_base, number_valid, numeral, supported_radix};
use crate::business_input::{front_hit, front_id, front_slot, lookup_agrees};

verus! {
pub(super) proof fn pile_one(a: u64, x: Words)
    ensures piled(seq![a], x) == Words::Put(a, Box::new(x)),
{
    reveal_with_fuel(piled, 2);
    assert(seq![a].drop_last() =~= seq![]);
}

/// A run that only spends ticks before it stops.
pub(super) open spec fn still(p: Plain, q: Plain) -> bool { q.h == p.h && q.used == p.used }

spec fn reading(p: Plain, w: Parser, s: Seq<u8>, start: usize, radix: u64, i: int) -> bool {
    &&& p.id == w.number && p.pc == 9 && p.x == Words::Empty && p.l.len() == 6
    &&& held(p.h, p.l[0]) && p.h[p.l[0] as int] == cells(s)
    &&& p.l[1] == i && p.l[2] == radix && supported_radix(radix)
    &&& start < s.len() <= u64::MAX && start <= i <= s.len()
    &&& digits_in_base(s, start as int, i, radix) && p.l[4] == numeral(s, start as int, i, radix)
    &&& p.rest is Above && 0 <= p.depth && p.depth + p.id < 128
}

/// One pass of the digit loop up to the test of the digit.
proof fn digit_read(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>, start: usize,
    radix: u64, i: int) -> (q: Plain)
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), reading(p, w, s, start, radix, i),
        i < s.len(),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: 26, x: q.x, l: q.l, paid: q.paid, ..p }),
        q.l == p.l.update(5, ascii_digit(s[i] as u64)),
        q.x == Words::Put(bit(ascii_digit(s[i] as u64) >= radix), Box::new(Words::Empty)),
        q.paid <= p.paid + 11 + 6 + 160 + 14,
{
    hide(Plain::run);
    hide(Plain::turn);
    let e = Words::Empty;
    let b = s[i] as u64;
    let d = ascii_digit(b);
    assert(cells(s).len() == s.len() && cells(s)[i] == b);
    let c = digit_load(fs, bytes, w, p, i, b);
    assert(digit_result(fs, w.digit, b));
    pile_one(b, e);
    let t = computed(fs, bytes, c, e, w.digit, seq![b], d);
    let g = gave(c, d, e, t);
    p.follow(fs, bytes, c, Turn::Go(g));
    let h = digit_test(fs, bytes, w, g, d);
    p.follow(fs, bytes, g, Turn::Go(h));
    neg_call(fs, bytes, w, h, e, bit(d < radix));
    let q = gave(h, bit(d >= radix), e, h.paid + 7);
    p.follow(fs, bytes, h, Turn::Go(q));
    q
}

proof fn digit_load(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, i: int, b: u64) -> (c: Plain)
    requires number_code(fs, bytes, w), p.id == w.number, p.pc == 9, p.l.len() == 6, p.x == Words::Empty,
        held(p.h, p.l[0]), p.l[1] == i, 0 <= i < p.h[p.l[0] as int].len() <= u64::MAX,
        p.h[p.l[0] as int][i] == b,
    ensures p.leads(fs, bytes, Turn::Go(c)),
        c == (Plain { pc: 20, x: Words::Put(b, Box::new(Words::Empty)), paid: p.paid + 17, ..p }),
{
    let a = Plain { pc: 17, paid: p.paid + 11, ..p };
    assert(p.run(fs, bytes, 6) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 7); }
    let c = Plain { pc: 20, x: Words::Put(b, Box::new(Words::Empty)), paid: a.paid + 6, ..a };
    assert(a.run(fs, bytes, 3) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 4); }
    p.follow(fs, bytes, a, Turn::Go(c));
    c
}

proof fn digit_test(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, g: Plain, d: u64) -> (h: Plain)
    requires number_code(fs, bytes, w), g.id == w.number, g.pc == 21, g.l.len() == 6,
        g.x == Words::Put(d, Box::new(Words::Empty)),
    ensures g.leads(fs, bytes, Turn::Go(h)),
        h == (Plain { pc: 25, x: Words::Put(bit(d < g.l[2]), Box::new(Words::Empty)), l: g.l.update(5, d),
            paid: g.paid + 7, ..g }),
{
    let h = Plain { pc: 25, x: Words::Put(bit(d < g.l[2]), Box::new(Words::Empty)), l: g.l.update(5, d),
        paid: g.paid + 7, ..g };
    assert(g.run(fs, bytes, 4) == Turn::Go(h)) by { reveal_with_fuel(Plain::run, 5); }
    h
}

/// The five word operations on a digit, as values.
proof fn sums(old: u64, radix: u64, d: u64)
    requires supported_radix(radix), d < radix,
    ensures ({
        let v = old as int * radix + d;
        let r = (0xffff_ffff_ffff_ffffu64 - d) as u64;
        &&& numeric(1, 0xffff_ffff_ffff_ffffu64, d) == Some(r) && numeric(3, r, radix) == Some(r / radix)
        &&& numeric(11, r / radix, old) == Some(bit(v > u64::MAX))
        &&& v <= u64::MAX ==> {
            let m = (old * radix) as u64;
            numeric(2, old, radix) == Some(m) && numeric(0, m, d) == Some(v as u64)
        }
    }),
{
    crate::threshold(old, radix, d);
    assert(old as int * radix >= 0) by (nonlinear_arith) requires old >= 0, radix >= 0;
    if old as int * radix + d <= u64::MAX {
        assert((old * radix) % 0x10000000000000000 == old * radix) by (nonlinear_arith)
            requires 0 <= old * radix < 0x10000000000000000;
    }
}

/// A digit inside the radix: refuse overflow or keep the new prefix.
proof fn digit_kept(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, a: Plain, i: int, radix: u64, old: u64,
    d: u64) -> (q: Plain)
    requires number_code(fs, bytes, w), a.id == w.number, a.pc == 26, a.l.len() == 6,
        a.x == Words::Put(0, Box::new(Words::Empty)), 0 <= i < u64::MAX,
        a.l[1] == i, a.l[2] == radix, a.l[4] == old, a.l[5] == d, supported_radix(radix), d < radix,
    ensures still(a, q), q.paid <= a.paid + 38, ({
        let v = old as int * radix + d;
        if v > u64::MAX { a.leads(fs, bytes, Turn::Fail(a.l[3], q)) && q.id == a.id && q.pc == 39 } else {
            a.leads(fs, bytes, Turn::Go(q)) && q == (Plain { pc: 9, x: Words::Empty, paid: q.paid,
                l: a.l.update(4, v as u64).update(1, (i + 1) as u64), ..a })
        }
    }),
{
    let e = Words::Empty;
    let v = old as int * radix + d;
    sums(old, radix, d);
    let r = (0xffff_ffff_ffff_ffffu64 - d) as u64;
    let b = room_test(fs, bytes, w, a, r, r / radix, bit(v > u64::MAX));
    if v > u64::MAX {
        let q = Plain { x: e, paid: b.paid + 4, pc: 39, ..b };
        assert(b.run(fs, bytes, 3) == Turn::Fail(a.l[3], q)) by { reveal_with_fuel(Plain::run, 4); }
        a.follow(fs, bytes, b, Turn::Fail(a.l[3], q));
        return q;
    }
    let g = prefix_kept(fs, bytes, w, b, i, (old * radix) as u64, v as u64);
    a.follow(fs, bytes, b, Turn::Go(g));
    g
}

proof fn room_test(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, a: Plain, r: u64, s: u64, o: u64)
    -> (b: Plain)
    requires number_code(fs, bytes, w), a.id == w.number, a.pc == 26, a.l.len() == 6,
        a.x == Words::Put(0, Box::new(Words::Empty)),
        numeric(1, 0xffff_ffff_ffff_ffffu64, a.l[5]) == Some(r), numeric(3, r, a.l[2]) == Some(s),
        numeric(11, s, a.l[4]) == Some(o),
    ensures a.leads(fs, bytes, Turn::Go(b)),
        b == (Plain { pc: 37, x: Words::Put(o, Box::new(Words::Empty)), paid: a.paid + 17, ..a }),
{
    hide(numeric);
    let b = Plain { pc: 37, x: Words::Put(o, Box::new(Words::Empty)), paid: a.paid + 17, ..a };
    assert(a.run(fs, bytes, 8) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 9); }
    b
}

pub(super) proof fn after_one(i: int)
    requires 0 <= i < u64::MAX,
    ensures numeric(0, i as u64, 1) == Some((i + 1) as u64),
{}

proof fn prefix_kept(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, b: Plain, i: int, m: u64, v: u64)
    -> (g: Plain)
    requires number_code(fs, bytes, w), b.id == w.number, b.pc == 37, b.l.len() == 6,
        b.x == Words::Put(0, Box::new(Words::Empty)), 0 <= i < u64::MAX, b.l[1] == i,
        numeric(2, b.l[4], b.l[2]) == Some(m), numeric(0, m, b.l[5]) == Some(v),
    ensures b.leads(fs, bytes, Turn::Go(g)),
        g == (Plain { pc: 9, x: Words::Empty, paid: b.paid + 20,
            l: b.l.update(4, v).update(1, (i + 1) as u64), ..b }),
{
    hide(numeric);
    let e = Words::Empty;
    let c = Plain { pc: 47, x: e, l: b.l.update(4, v), paid: b.paid + 13, ..b };
    after_one(i);
    assert(b.run(fs, bytes, 7) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 8); }
    let g = Plain { pc: 9, l: c.l.update(1, (i + 1) as u64), paid: c.paid + 7, ..c };
    assert(c.run(fs, bytes, 5) == Turn::Go(g)) by { reveal_with_fuel(Plain::run, 6); }
    b.follow(fs, bytes, c, Turn::Go(g));
    g
}

proof fn digits_end(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>, start: usize,
    radix: u64) -> (q: Plain)
    requires number_code(fs, bytes, w), reading(p, w, s, start, radix, s.len() as int),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == leaves(p, p.l[4], p.paid + 12),
{
    let q = leaves(p, p.l[4], p.paid + 12);
    let a = Plain { pc: 52, paid: p.paid + 11, ..p };
    assert(cells(s).len() == s.len());
    assert(p.run(fs, bytes, 7) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 8); }
    assert(a.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    p.follow(fs, bytes, a, Turn::Go(q));
    q
}

proof fn digit_refused(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, a: Plain) -> (q: Plain)
    requires number_code(fs, bytes, w), a.id == w.number, a.pc == 26, a.l.len() == 6,
        a.x == Words::Put(1, Box::new(Words::Empty)),
    ensures a.leads(fs, bytes, Turn::Fail(a.l[3], q)), still(a, q), q.paid == a.paid + 4, q.id == a.id, q.pc == 28,
{
    let q = Plain { x: Words::Empty, paid: a.paid + 4, pc: 28, ..a };
    assert(a.run(fs, bytes, 3) == Turn::Fail(a.l[3], q)) by { reveal_with_fuel(Plain::run, 4); }
    q
}

/// Where number stops: no digit, a digit outside the radix, or a prefix
/// beyond the word. The first such byte decides.
pub(super) open spec fn number_site(s: Seq<u8>, start: int, radix: u64, i: int) -> int
    decreases s.len() - i,
{
    if i >= s.len() { 7 } else if ascii_digit(s[i] as u64) >= radix { 28 }
    else if numeral(s, start, i + 1, radix) > u64::MAX { 39 } else { number_site(s, start, radix, i + 1) }
}

/// The rest of the loop. The value is the numeral of the whole token.
proof fn digits(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, s: Seq<u8>, start: usize,
    radix: u64, i: int) -> (q: Plain)
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), reading(p, w, s, start, radix, i),
    ensures still(p, q), q.paid <= p.paid + 230 * (s.len() - i) + 14,
        number_valid(s, start, radix) ==> p.leads(fs, bytes, Turn::Go(q))
            && q == leaves(p, numeral(s, start as int, s.len() as int, radix) as u64, q.paid),
        !number_valid(s, start, radix) ==> p.leads(fs, bytes, Turn::Fail(p.l[3], q))
            && q.id == w.number && q.pc == number_site(s, start as int, radix, i),
    decreases s.len() - i,
{
    hide(Plain::run);
    hide(Plain::turn);
    let len = s.len() as int;
    if i == len { return digits_end(fs, bytes, w, p, s, start, radix); }
    let d = ascii_digit(s[i] as u64);
    let old = p.l[4];
    let a = digit_read(fs, bytes, w, p, s, start, radix, i);
    let v = old as int * radix + d;
    assert(numeral(s, start as int, i + 1, radix) == v);
    if d >= radix {
        let q = digit_refused(fs, bytes, w, a);
        p.follow(fs, bytes, a, Turn::Fail(p.l[3], q));
        return q;
    }
    let g = digit_kept(fs, bytes, w, a, i, radix, old, d);
    if v > u64::MAX {
        crate::numeral_monotone(s, start as int, i + 1, len, radix);
        p.follow(fs, bytes, a, Turn::Fail(p.l[3], g));
        return g;
    }
    p.follow(fs, bytes, a, Turn::Go(g));
    let q = digits(fs, bytes, w, g, s, start, radix, i + 1);
    if number_valid(s, start, radix) { p.follow(fs, bytes, g, Turn::Go(q)); }
    else { p.follow(fs, bytes, g, Turn::Fail(p.l[3], q)); }
    q
}

/// number returns the numeral of a token inside the grammar. Any other
/// token stops the program at the message the caller passed.
pub(super) proof fn number_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words,
    s: Seq<u8>, token: u64, start: usize, radix: u64, err: u64) -> (q: Plain)
    requires helper_code(fs, bytes, w), number_code(fs, bytes, w), calls(fs, p, w.number),
        p.x == Words::Put(err, Box::new(Words::Put(radix, Box::new(Words::Put(start as u64,
            Box::new(Words::Put(token, Box::new(x)))))))),
        held(p.h, token), p.h[token as int] == cells(s), s.len() <= u64::MAX, supported_radix(radix),
    ensures still(p, q), q.paid <= p.paid + 230 * s.len() + 40,
        number_valid(s, start, radix) ==> p.leads(fs, bytes, Turn::Go(q))
            && q == gave(p, numeral(s, start as int, s.len() as int, radix) as u64, x, q.paid),
        !number_valid(s, start, radix) ==> p.leads(fs, bytes, Turn::Fail(err, q))
            && q.id == w.number && q.pc == number_site(s, start as int, radix, start as int),
{
    let e = Words::Empty;
    let l = seq![token, start as u64, radix, err, 0u64, 0u64];
    let rest = Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) };
    let some = start < s.len();
    assert(cells(s).len() == s.len());
    let a = Plain { id: w.number, pc: 4, x: Words::Put(bit(some), Box::new(e)), l, rest,
        depth: p.depth + 1, paid: p.paid + 13, ..p };
    assert(p.run(fs, bytes, 5) == Turn::Go(a)) by {
        reveal_with_fuel(top, 5);
        reveal_with_fuel(Plain::run, 6);
        assert(a.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    neg_call(fs, bytes, w, a, e, bit(some));
    let b = gave(a, bit(!some), e, a.paid + 7);
    p.follow(fs, bytes, a, Turn::Go(b));
    if !some {
        let q = Plain { pc: 7, x: e, paid: b.paid + 4, ..b };
        assert(b.run(fs, bytes, 3) == Turn::Fail(err, q)) by { reveal_with_fuel(Plain::run, 4); }
        p.follow(fs, bytes, b, Turn::Fail(err, q));
        return q;
    }
    let c = Plain { pc: 9, x: e, paid: b.paid + 1, ..b };
    assert(b.run(fs, bytes, 1) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 2); }
    p.follow(fs, bytes, b, Turn::Go(c));
    let q = digits(fs, bytes, w, c, s, start, radix, start as int);
    assert(230 * (s.len() - start) <= 230 * s.len());
    if number_valid(s, start, radix) { p.follow(fs, bytes, c, Turn::Go(q)); }
    else { p.follow(fs, bytes, c, Turn::Fail(err, q)); }
    q
}

/// The buffers that hold the names of the operations.
pub(super) open spec fn named_at(h: Seq<Seq<u64>>, names: u64, table: Seq<Seq<u8>>) -> bool {
    &&& held(h, names) && h[names as int].len() == table.len()
    &&& forall |i: int| 0 <= i < table.len() ==> held(h, #[trigger] h[names as int][i])
        && h[h[names as int][i] as int] == cells(table[i])
}

pub(super) proof fn cells_same(a: Seq<u8>, b: Seq<u8>)
    ensures (cells(a) == cells(b)) == (a == b),
{
    if cells(a) == cells(b) {
        assert(a.len() == cells(a).len() && b.len() == cells(b).len());
        assert forall |i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(cells(a)[i] == cells(b)[i]);
        }
        assert(a =~= b);
    }
}

/// The word operations of the slot formula, as values.
proof fn slot_steps(s: Seq<u8>) -> (r: (u64, u64, u64))
    requires 2 <= s.len() <= u64::MAX,
    ensures ({
        let n = s.len() as u64;
        let last = s.last() as u64;
        &&& numeric(2, n, 12) == Some(r.0) && numeric(0, s[0] as u64, r.0) == Some(r.1)
        &&& numeric(1, n, 1) == Some((n - 1) as u64) && numeric(5, last, 4) == Some(last << 4)
        &&& numeric(1, r.1, last << 4) == Some(r.2) && numeric(7, r.2, 63) == Some(front_slot(s))
    }),
{
    let m = s.len() as u64;
    let last = s.last() as u64;
    let a = numeric(2, m, 12)->Some_0;
    let b = numeric(0, s[0] as u64, a)->Some_0;
    let c = numeric(1, b, last << 4)->Some_0;
    assert(m.wrapping_mul(12) == (m * 12) % 0x10000000000000000);
    (a, b, c)
}

/// The active frame of operation_id between its blocks.
spec fn looking(p: Plain, w: Parser, pc: int) -> bool {
    p.id == w.lookup && p.pc == pc && p.l.len() == 6 && p.x == Words::Empty && p.rest is Above
}

proof fn lookup_enter(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words, names: u64,
    index: u64, word: u64) -> (a: Plain)
    requires lookup_code(fs, bytes, w), calls(fs, p, w.lookup), held(p.h, word),
        p.x == Words::Put(word, Box::new(Words::Put(index, Box::new(Words::Put(names, Box::new(x)))))),
        p.h[word as int].len() <= u64::MAX,
    ensures p.leads(fs, bytes, Turn::Go(a)), a.rest == (Frames::Above { id: p.id, pc: p.pc, x, l: p.l,
            rest: Box::new(p.rest) }),
        looking(a, w, if p.h[word as int].len() < 2 { 7 } else { 10 }), still(p, a),
        a.l == seq![names, index, word, p.h[word as int].len() as u64, 0u64, 0u64],
        a.depth == p.depth + 1, a.paid == p.paid + 15,
{
    let e = Words::Empty;
    let n = p.h[word as int].len() as u64;
    let rest = Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) };
    let o = Plain { id: w.lookup, pc: 0, x: e, l: seq![names, index, word, 0u64, 0u64, 0u64], rest,
        depth: p.depth + 1, paid: p.paid + 3, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(o)) by {
        reveal_with_fuel(top, 4);
        reveal_with_fuel(Plain::run, 2);
        assert(o.l =~= p.turn(fs, bytes)->Go_0.l);
    }
    let l = seq![names, index, word, n, 0u64, 0u64];
    assert(o.l.update(3, n) =~= l);
    let a = Plain { pc: if n < 2 { 7 } else { 10 }, l, paid: o.paid + 12, ..o };
    assert(o.run(fs, bytes, 7) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 8); }
    p.follow(fs, bytes, o, Turn::Go(a));
    a
}

/// Read the two ends and retain the partial sum underneath the last byte.
#[verifier::spinoff_prover]
proof fn lookup_slot_ends(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, a: Plain, s: Seq<u8>, v0: u64)
    -> (c: Plain)
    requires lookup_code(fs, bytes, w), looking(a, w, 10), held(a.h, a.l[2]),
        a.h[a.l[2] as int] == cells(s), 2 <= s.len() <= u64::MAX, a.l[3] == s.len(),
        exists |v2: u64| numeric(2, s.len() as u64, 12) == Some(v2)
            && numeric(0, s[0] as u64, v2) == Some(v0),
        numeric(1, s.len() as u64, 1) == Some((s.len() - 1) as u64),
    ensures a.leads(fs, bytes, Turn::Go(c)),
        c == (Plain { pc: 22, x: Words::Put(s.last() as u64,
            Box::new(Words::Put(v0, Box::new(Words::Empty)))), paid: a.paid + 27, ..a }),
{
    hide(numeric);
    let e = Words::Empty;
    let n = s.len() as u64;
    assert(cells(s).len() == s.len() && cells(s)[0] == s[0] as u64 && cells(s)[n - 1] == s.last() as u64);
    let last = s.last() as u64;
    let v2 = choose |v2: u64| numeric(2, s.len() as u64, 12) == Some(v2)
        && numeric(0, s[0] as u64, v2) == Some(v0);
    let b = Plain { pc: 17, x: Words::Put(v0, Box::new(e)), paid: a.paid + 16, ..a };
    assert(a.run(fs, bytes, 7) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 8); }
    let c = Plain { pc: 22, x: Words::Put(last, Box::new(b.x)), paid: b.paid + 11, ..b };
    assert(b.run(fs, bytes, 5) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 6); }
    a.follow(fs, bytes, b, Turn::Go(c));
    c
}

/// Slot of a name from its ends and its length.
#[verifier::spinoff_prover]
proof fn lookup_slot(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, a: Plain, s: Seq<u8>) -> (d: Plain)
    requires lookup_code(fs, bytes, w), looking(a, w, 10), held(a.h, a.l[2]),
        a.h[a.l[2] as int] == cells(s), 2 <= s.len() <= u64::MAX, a.l[3] == s.len(),
    ensures a.leads(fs, bytes, Turn::Go(d)),
        d == (Plain { pc: 28, l: a.l.update(4, front_slot(s)), paid: a.paid + 42, ..a }),
{
    hide(numeric);
    let e = Words::Empty;
    let (v2, v0, v1) = slot_steps(s);
    let c = lookup_slot_ends(fs, bytes, w, a, s, v0);
    let d = Plain { pc: 28, x: e, l: a.l.update(4, front_slot(s)), paid: c.paid + 15, ..c };
    assert(c.run(fs, bytes, 6) == Turn::Go(d)) by { reveal_with_fuel(Plain::run, 7); }
    a.follow(fs, bytes, c, Turn::Go(d));
    d
}

/// The entry of the table at that slot.
proof fn lookup_entry(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, d: Plain, i: u64, op: u64) -> (g: Plain)
    requires lookup_code(fs, bytes, w), looking(d, w, 28), held(d.h, d.l[1]), d.l[4] == i,
        i < d.h[d.l[1] as int].len(), numeric(1, d.h[d.l[1] as int][i as int], 48) == Some(op),
    ensures d.leads(fs, bytes, Turn::Go(g)),
        g == (Plain { pc: if op != 0 { 36 } else { 48 }, l: d.l.update(5, op), paid: d.paid + 14, ..d }),
{
    hide(numeric);
    let g = Plain { pc: if op != 0 { 36 } else { 48 }, l: d.l.update(5, op), paid: d.paid + 14, ..d };
    assert(d.run(fs, bytes, 8) == Turn::Go(g)) by { reveal_with_fuel(Plain::run, 9); }
    g
}

/// The comparison with the whole name at that entry.
proof fn lookup_compare(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, g: Plain, op: u64) -> (k: Plain)
    requires lookup_code(fs, bytes, w), looking(g, w, 36), held(g.h, g.l[0]), held(g.h, g.l[2]),
        g.l[5] == op, 0 < op <= g.h[g.l[0] as int].len(), held(g.h, g.h[g.l[0] as int][op - 1]),
    ensures g.leads(fs, bytes, Turn::Go(k)), k == (Plain { paid: g.paid + 17,
        pc: if g.h[g.h[g.l[0] as int][op - 1] as int] == g.h[g.l[2] as int] { 44 } else { 48 }, ..g }),
{
    hide(numeric);
    let name = g.h[g.l[0] as int][op - 1];
    assert(numeric(1, op, 1) == Some((op - 1) as u64)) by { reveal(numeric); }
    let c = Plain { pc: 41, x: Words::Put(name, Box::new(Words::Empty)), paid: g.paid + 11, ..g };
    assert(g.run(fs, bytes, 5) == Turn::Go(c)) by { reveal_with_fuel(Plain::run, 6); }
    let same = g.h[name as int] == g.h[g.l[2] as int];
    let k = Plain { pc: if same { 44 } else { 47 }, paid: g.paid + 17, ..g };
    assert(c.run(fs, bytes, 3) == Turn::Go(k)) by { reveal_with_fuel(Plain::run, 4); }
    g.follow(fs, bytes, c, Turn::Go(k));
    if same { return k; }
    let z = Plain { pc: 48, ..k };
    assert(k.run(fs, bytes, 1) == Turn::Go(z)) by { reveal_with_fuel(Plain::run, 2); }
    g.follow(fs, bytes, k, Turn::Go(z));
    z
}

proof fn lookup_leave(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, a: Plain) -> (q: Plain)
    requires lookup_code(fs, bytes, w), looking(a, w, 7) || looking(a, w, 44) || looking(a, w, 48),
    ensures a.leads(fs, bytes, Turn::Go(q)),
        q == leaves(a, if a.pc == 44 { a.l[5] } else { 0 }, a.paid + 1),
{
    let q = leaves(a, if a.pc == 44 { a.l[5] } else { 0 }, a.paid + 1);
    assert(a.run(fs, bytes, 2) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 3); }
    q
}

proof fn entry_value(s: Seq<u8>)
    requires 2 <= s.len(),
    ensures front_slot(s) < 64, numeric(1, NAME_INDEX@[front_slot(s) as int] as u64, 48)
        == Some(front_hit(NAME_INDEX@, s)),
{
    let n = (s[0] as u64).wrapping_add((s.len() as u64).wrapping_mul(12))
        .wrapping_sub((s.last() as u64) << 4);
    assert(n & 63u64 < 64u64) by (bit_vector);
}

/// operation_id finds the operation with this exact name, or zero.
pub(super) proof fn lookup_call(fs: Seq<Function>, bytes: Seq<u8>, w: Parser, p: Plain, x: Words,
    s: Seq<u8>, names: u64, index: u64, word: u64, table: Seq<Seq<u8>>) -> (q: Plain)
    requires lookup_code(fs, bytes, w), calls(fs, p, w.lookup),
        p.x == Words::Put(word, Box::new(Words::Put(index, Box::new(Words::Put(names, Box::new(x)))))),
        held(p.h, word), p.h[word as int] == cells(s), s.len() <= u64::MAX,
        held(p.h, index), p.h[index as int] == cells(NAME_INDEX@),
        named_at(p.h, names, table), lookup_agrees(NAME_INDEX@, table, s),
    ensures p.leads(fs, bytes, Turn::Go(q)), q.paid <= p.paid + 100,
        q == gave(p, front_id(NAME_INDEX@, table, s), x, q.paid),
{
    hide(Plain::run);
    hide(Plain::turn);
    hide(numeric);
    hide(front_slot);
    assert(cells(s).len() == s.len());
    let mut a = lookup_enter(fs, bytes, w, p, x, names, index, word);
    if s.len() >= 2 {
        let d = lookup_slot(fs, bytes, w, a, s);
        p.follow(fs, bytes, a, Turn::Go(d));
        let op = front_hit(NAME_INDEX@, s);
        entry_value(s);
        assert(NAME_INDEX@.len() == 64);
        assert(cells(NAME_INDEX@)[front_slot(s) as int] == NAME_INDEX@[front_slot(s) as int] as u64);
        let g = lookup_entry(fs, bytes, w, d, front_slot(s), op);
        p.follow(fs, bytes, d, Turn::Go(g));
        a = g;
        if op != 0 {
            assert(held(p.h, p.h[names as int][op - 1]));
            cells_same(table[op - 1], s);
            a = lookup_compare(fs, bytes, w, g, op);
            p.follow(fs, bytes, g, Turn::Go(a));
        }
    }
    let q = lookup_leave(fs, bytes, w, a);
    p.follow(fs, bytes, a, Turn::Go(q));
    q
}
}
