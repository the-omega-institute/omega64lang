// The 93 steps of end_body keep the rules of both streams. The end state
// cannot show this: a value above 255 could be written and overwritten in
// between. The instructions are followed once more, in the same pieces.
verus! {
proof fn end_compare_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, k: u64, to: usize) -> (q: Plain)
    requires p.id == 27, p.pc <= 347, p.l.len() == 30, p.x == Words::Empty,
        27 < fs.len(), end_test(fs[27].code@, p.pc as int, k, to),
    ensures p.run(fs, bytes, 4) == Turn::Go(q), p.safe(fs, bytes, 4),
        q == (Plain { pc: if k == p.l[19] { (p.pc + 4) as usize } else { to }, paid: p.paid + 7, ..p }),
{
    reveal_with_fuel(Plain::safe, 5);
    end_compare(fs, bytes, p, k, to)
}

proof fn end_not_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, v: u64)
    requires super::neg_code(fs, 0), p.id == 27, p.x == Words::Put(v, Box::new(Words::Empty)),
        fs[27].code@[p.pc as int].kind == Kind::Call(0), p.depth == 4,
    ensures p.safe(fs, bytes, 5),
        p.run(fs, bytes, 5) == Turn::Go(gave(p, if v == 0 { 1 } else { 0 }, Words::Empty, p.paid + 7)),
{
    reveal_with_fuel(top, 2);
    reveal_with_fuel(Plain::run, 6);
    reveal_with_fuel(Plain::safe, 6);
}

#[verifier::spinoff_prover]
proof fn end_stack_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires body_scan_code(fs), end_code(fs, bytes), super::neg_code(fs, 0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[18] == 0, p.l[19] == 3,
    ensures p.safe(fs, bytes, 25),
{
    let e = Words::Empty;
    let zz = Words::Put(0, Box::new(Words::Put(0, Box::new(e))));
    let a = Plain { pc: 215, paid: p.paid + 7, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(a) && p.safe(fs, bytes, 4)) by {
        reveal_with_fuel(Plain::run, 5); reveal_with_fuel(Plain::safe, 5);
    }
    let b = Plain { pc: 219, x: zz, paid: a.paid + 7, ..a };
    assert(a.run(fs, bytes, 4) == Turn::Go(b) && a.safe(fs, bytes, 4)) by {
        reveal_with_fuel(Plain::run, 5); reveal_with_fuel(Plain::safe, 5);
    }
    assert((0u64 | 0u64) == 0u64) by (compute);
    let c = Plain { pc: 223, paid: b.paid + 10, ..b };
    assert(b.run(fs, bytes, 4) == Turn::Go(c) && b.safe(fs, bytes, 4)) by {
        reveal_with_fuel(Plain::run, 5); reveal_with_fuel(Plain::safe, 5);
    }
    let d = Plain { pc: 228, x: Words::Put(1, Box::new(e)), paid: c.paid + 14, ..c };
    assert(c.run(fs, bytes, 5) == Turn::Go(d) && c.safe(fs, bytes, 5)) by {
        reveal_with_fuel(Plain::run, 6); reveal_with_fuel(Plain::safe, 6);
    }
    end_not_safe(fs, bytes, d, 1);
    let f = gave(d, 0, e, d.paid + 7);
    assert(f.safe(fs, bytes, 3)) by { reveal_with_fuel(Plain::safe, 4); }
    safe_chain(fs, bytes, d, 5, f, 3);
    safe_chain(fs, bytes, c, 5, d, 8);
    safe_chain(fs, bytes, b, 4, c, 13);
    safe_chain(fs, bytes, a, 4, b, 17);
    safe_chain(fs, bytes, p, 4, a, 21);
}

#[verifier::spinoff_prover]
proof fn end_guard_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires body_scan_code(fs), end_code(fs, bytes), super::neg_code(fs, 0),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[18] == 0, p.l[19] == 3, held(p.h, p.l[27]), p.h[p.l[27] as int].len() <= 64,
    ensures p.safe(fs, bytes, 58),
{
    let s = end_stack(fs, bytes, p);
    end_stack_safe(fs, bytes, p);
    let a = end_compare_safe(fs, bytes, s, 6, 251);
    let b = end_compare_safe(fs, bytes, a, 0, 263);
    let c = end_compare_safe(fs, bytes, b, 1, 275);
    let d = Plain { pc: 283, paid: c.paid + 10, ..c };
    assert(c.run(fs, bytes, 5) == Turn::Go(d) && c.safe(fs, bytes, 5)) by {
        reveal_with_fuel(Plain::run, 6); reveal_with_fuel(Plain::safe, 6);
    }
    let e = end_compare_safe(fs, bytes, d, 2, 316);
    let f = end_compare_safe(fs, bytes, e, 3, 338);
    let n = p.h[p.l[27] as int].len() as u64;
    let g = Plain { pc: 322, x: Words::Put(n, Box::new(Words::Empty)), paid: f.paid + 4, ..f };
    assert(f.run(fs, bytes, 2) == Turn::Go(g) && f.safe(fs, bytes, 2)) by {
        reveal_with_fuel(Plain::run, 3); reveal_with_fuel(Plain::safe, 3);
    }
    end_not_safe(fs, bytes, g, n);
    let k = gave(g, if n == 0 { 1 } else { 0 }, Words::Empty, g.paid + 7);
    assert(k.safe(fs, bytes, 1)) by { reveal_with_fuel(Plain::safe, 2); }
    safe_chain(fs, bytes, g, 5, k, 1);
    safe_chain(fs, bytes, f, 2, g, 6);
    safe_chain(fs, bytes, e, 4, f, 8);
    safe_chain(fs, bytes, d, 4, e, 12);
    safe_chain(fs, bytes, c, 5, d, 16);
    safe_chain(fs, bytes, b, 4, c, 21);
    safe_chain(fs, bytes, a, 4, b, 25);
    safe_chain(fs, bytes, s, 4, a, 29);
    safe_chain(fs, bytes, p, 25, s, 33);
}

/// One LF goes to buffer 41, which is not a stream.
proof fn end_lf_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires nt_helpers(fs), p.id == 13, p.pc == 4, p.depth <= 126, 41 < p.h.len(),
        p.x == Words::Put(41, Box::new(Words::Empty)),
    ensures p.safe(fs, bytes, 6),
{
    let e = Words::Empty;
    let a = Plain { id: 5, pc: 0, x: e, l: seq![41u64], depth: p.depth + 1, paid: p.paid + 1,
        rest: Frames::Above { id: 13, pc: 4, x: e, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a) && p.safe(fs, bytes, 1)) by {
        reveal_with_fuel(top, 2); reveal_with_fuel(Plain::run, 2); reveal_with_fuel(Plain::safe, 2);
        assert(ext_equal(a.l, p.turn(fs, bytes)->Go_0.l));
    }
    assert(a.safe(fs, bytes, 5)) by { reveal_with_fuel(Plain::safe, 6); }
    safe_chain(fs, bytes, p, 1, a, 5);
}

/// output_line appends the text and the LF to the same buffer.
proof fn end_output_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, text: u64)
    requires nt_helpers(fs), 13 < p.id < fs.len(), p.pc < fs[p.id as int].code@.len(), p.depth <= 125,
        fs[p.id as int].code@[p.pc as int].kind == Kind::Call(13), 41 < text < p.h.len(),
        p.x == Words::Put(text, Box::new(Words::Put(41, Box::new(Words::Empty)))),
    ensures p.safe(fs, bytes, 14),
{
    let e = Words::Empty;
    let a = Plain { id: 13, pc: 0, x: e, l: seq![41u64, text], depth: p.depth + 1, paid: p.paid + 2,
        rest: Frames::Above { id: p.id, pc: p.pc, x: e, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 1) == Turn::Go(a) && p.safe(fs, bytes, 1)) by {
        reveal_with_fuel(top, 3); reveal_with_fuel(Plain::run, 2); reveal_with_fuel(Plain::safe, 2);
        assert(ext_equal(a.l, p.turn(fs, bytes)->Go_0.l));
    }
    let b = Plain { pc: 4, x: Words::Put(41, Box::new(e)), h: p.h.update(41, p.h[41] + p.h[text as int]),
        used: p.used + p.h[text as int].len(), paid: a.paid + 6, ..a };
    assert(a.run(fs, bytes, 4) == Turn::Go(b)) by { reveal_with_fuel(Plain::run, 5); }
    assert(a.safe(fs, bytes, 4)) by { reveal_with_fuel(Plain::safe, 5); }
    let c = nt_lf(fs, bytes, b);
    end_lf_safe(fs, bytes, b);
    assert(c.safe(fs, bytes, 3)) by { reveal_with_fuel(Plain::safe, 4); }
    safe_chain(fs, bytes, b, 6, c, 3);
    safe_chain(fs, bytes, a, 4, b, 9);
    safe_chain(fs, bytes, p, 1, a, 13);
}

proof fn end_line_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires end_code(fs, bytes), nt_helpers(fs), p.id == 27, p.pc == 333, p.depth == 4,
        p.x == Words::Empty, p.l.len() == 30, p.l[1] == 41, 41 < p.h.len() < u64::MAX,
    ensures p.safe(fs, bytes, 17),
{
    let t = p.h.len() as u64;
    let a = Plain { pc: 335, h: p.h.push(seq![125u64]), paid: p.paid + 2, used: p.used + 1,
        x: Words::Put(t, Box::new(Words::Put(41, Box::new(Words::Empty)))), ..p };
    assert(ext_equal(cells(seq![125u8]), seq![125u64]));
    assert(p.run(fs, bytes, 2) == Turn::Go(a)) by { reveal_with_fuel(Plain::run, 3); }
    assert(p.safe(fs, bytes, 2)) by { reveal_with_fuel(Plain::safe, 3); }
    let b = nt_line(fs, bytes, a, t);
    end_output_safe(fs, bytes, a, t);
    assert(b.safe(fs, bytes, 1)) by { reveal_with_fuel(Plain::safe, 2); }
    safe_chain(fs, bytes, a, 14, b, 1);
    safe_chain(fs, bytes, p, 2, a, 15);
}

pub(super) proof fn end_body_safe(fs: Seq<Function>, bytes: Seq<u8>, p: Plain)
    requires body_scan_code(fs), end_code(fs, bytes), super::neg_code(fs, 0), nt_helpers(fs),
        p.id == 27, p.pc == 211, p.depth == 4, p.l.len() == 30, p.x == Words::Empty,
        p.l[1] == 41, p.l[18] == 0, p.l[19] == 3, 41 < p.h.len() < u64::MAX,
        held(p.h, p.l[27]), p.l[27] != 41, 0 < p.h[p.l[27] as int].len() <= 64,
    ensures p.safe(fs, bytes, 93),
{
    let a = end_guard(fs, bytes, p);
    end_guard_safe(fs, bytes, p);
    let b = end_cut(fs, bytes, a);
    assert(a.safe(fs, bytes, 6)) by { reveal_with_fuel(Plain::safe, 7); }
    let c = end_line(fs, bytes, b);
    end_line_safe(fs, bytes, b);
    let d = Plain { pc: 338, ..c };
    assert(c.run(fs, bytes, 1) == Turn::Go(d) && c.safe(fs, bytes, 1)) by {
        reveal_with_fuel(Plain::run, 2); reveal_with_fuel(Plain::safe, 2);
    }
    let e = end_compare_safe(fs, bytes, d, 4, 347);
    let f = end_compare_safe(fs, bytes, e, 5, 380);
    assert(f.safe(fs, bytes, 3)) by { reveal_with_fuel(Plain::safe, 4); }
    safe_chain(fs, bytes, e, 4, f, 3);
    safe_chain(fs, bytes, d, 4, e, 7);
    safe_chain(fs, bytes, c, 1, d, 11);
    safe_chain(fs, bytes, b, 17, c, 12);
    safe_chain(fs, bytes, a, 6, b, 29);
    safe_chain(fs, bytes, p, 58, a, 35);
}
}
