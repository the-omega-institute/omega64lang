//! fields_of returns on every line it can be given, and its table holds the
//! fields of that line. Costs are bounds in the length of the line.
use super::*;
use alloc::boxed::Box;
use super::plain::*;
use super::replay_link::*;
use super::line_progress::line_code;
use crate::business_input::continues;

verus! {
/// Slots fixed for one call of fields_of, and the span it may read.
pub struct Line {
    pub s: Seq<u8>,
    pub src: u64,
    pub from: int,
    pub t: u64,
}

pub(super) open spec fn empty(x: Words) -> bool { x == Words::Empty }

impl Line {
    spec fn lf(self) -> int { line_limit(self.s, self.from) }

    spec fn end(self) -> int { content_limit(self.s, self.from) }

    spec fn valid(self, h: Seq<Seq<u64>>) -> bool {
        &&& 0 <= self.from <= self.s.len() <= u64::MAX
        &&& held(h, self.src) && h[self.src as int] == cells(self.s)
    }

    /// The bytes decide the two stop tests in the same way as the grammar.
    proof fn bytes_at(self, i: int)
        requires 0 <= self.from <= self.s.len(), self.from <= i <= self.end(),
        ensures self.from <= self.end() <= self.lf() <= self.s.len(),
            i < self.end() ==> i < self.lf() && self.s[i] != 35 && self.s[i] != 10
                && continues(self.s[i], Scan::Blank) == (whitespace(self.s[i] as u64) || self.s[i] == 12)
                && continues(self.s[i], Scan::Word) == !continues(self.s[i], Scan::Blank),
            i == self.end() ==> i == self.lf() || self.s[i] == 35,
    {
        extent(self.s, self.from, self.s.len() as int, Scan::Line);
        extent(self.s, self.from, self.lf(), Scan::Content);
    }
}

/// Each extra byte test compares the argument and folds it into the previous bit.
#[verifier::spinoff_prover]
proof fn space_or(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, prev: bool, k: u64) -> (q: Plain)
    requires p.id < fs.len(), p.l.len() == 1, p.pc <= 11,
        p.x == Words::Put(if prev { 1 } else { 0 }, Box::new(Words::Empty)), ({
            let c = fs[p.id as int].code@;
            &&& p.pc + 3 < c.len()
            &&& c[p.pc as int].kind == Kind::Local(Local::Get(0))
            &&& c[p.pc + 1].kind == Kind::Local(Local::Push(k))
            &&& c[p.pc + 2].kind == Kind::Op(10)
            &&& c[p.pc + 3].kind == Kind::Op(8)
        }),
    ensures p.leads(fs, bytes, Turn::Go(q)), q == (Plain { pc: (p.pc + 4) as usize,
        x: Words::Put(if prev || p.l[0] == k { 1 } else { 0 }, Box::new(Words::Empty)),
        paid: p.paid + 10, ..p }),
{
    let q = Plain { pc: (p.pc + 4) as usize,
        x: Words::Put(if prev || p.l[0] == k { 1 } else { 0 }, Box::new(Words::Empty)),
        paid: p.paid + 10, ..p };
    assert((0u64 | 0u64) == 0u64 && (0u64 | 1u64) == 1u64
        && (1u64 | 0u64) == 1u64 && (1u64 | 1u64) == 1u64) by (compute);
    reveal_with_fuel(Plain::run, 5);
    assert(p.run(fs, bytes, 4) == Turn::Go(q));
    q
}

/// The whole call of space, from its Call instruction to the next one.
#[verifier::spinoff_prover]
pub(super) proof fn space_call(fs: Seq<Function>, bytes: Seq<u8>, space: usize, p: Plain, b: u64, x: Words)
    -> (q: Plain)
    requires space_code(fs, space), space < p.id, p.depth < 128, b < 256,
        fs[p.id as int].code@[p.pc as int].kind == Kind::Call(space),
        p.x == Words::Put(b, Box::new(x)),
    ensures p.leads(fs, bytes, Turn::Go(q)),
        q == (Plain { pc: (p.pc + 1) as usize, paid: p.paid + 37,
            x: Words::Put(if whitespace(b) { 1 } else { 0 }, Box::new(x)), ..p }),
{
    // Enter, then compare against the ordinary space. Subsequent tests
    // keep one accumulated bit on this frame until Finish returns it.
    let a = Plain { id: space, pc: 3, l: seq![b], depth: p.depth + 1, paid: p.paid + 7,
        x: Words::Put(if b == 32 { 1 } else { 0 }, Box::new(Words::Empty)),
        rest: Frames::Above { id: p.id, pc: p.pc, x, l: p.l, rest: Box::new(p.rest) }, ..p };
    assert(p.run(fs, bytes, 4) == Turn::Go(a)) by {
        reveal_with_fuel(top, 2);
        assert(ext_equal(p.turn(fs, bytes)->Go_0.l, a.l));
        reveal_with_fuel(Plain::run, 5);
    }
    let t = space_or(fs, bytes, a, b == 32, 9);
    let n = space_or(fs, bytes, t, b == 32 || b == 9, 10);
    let r = space_or(fs, bytes, n, b == 32 || b == 9 || b == 10, 13);
    let q = Plain { pc: (p.pc + 1) as usize, paid: p.paid + 37,
        x: Words::Put(if whitespace(b) { 1 } else { 0 }, Box::new(x)), ..p };
    assert(r.run(fs, bytes, 1) == Turn::Go(q)) by { reveal_with_fuel(Plain::run, 2); }
    n.follow(fs, bytes, r, Turn::Go(q));
    t.follow(fs, bytes, n, Turn::Go(q));
    a.follow(fs, bytes, t, Turn::Go(q));
    p.follow(fs, bytes, a, Turn::Go(q));
    q
}

/// Everything the caller owned is untouched. New buffers come after it.
pub(super) open spec fn grown(old: Seq<Seq<u64>>, h: Seq<Seq<u64>>) -> bool {
    old.len() <= h.len() && forall |j: int| 0 <= j < old.len() ==> #[trigger] h[j] == old[j]
}

/// The table of a call holds one new buffer for each field.
pub(super) open spec fn listed(h: Seq<Seq<u64>>, t: u64, s: Seq<u8>, p: int, n: nat) -> bool {
    &&& held(h, t) && h[t as int].len() == n
    &&& forall |j: int| 0 <= j < n ==> {
        let w = #[trigger] h[t as int][j];
        t < w < h.len() && h[w as int] == cells(source_field(s, p, j as nat))
            && source_field(s, p, j as nat).len() > 0
    }
}

pub(super) open spec fn fields_code(fs: Seq<Function>, id: usize) -> bool {
    scan_steps(fs, id) && table_sites(fs[id as int].code@)
}

pub(super) open spec fn space_of(fs: Seq<Function>, id: usize) -> usize {
    match fs[id as int].code@[22].kind { Kind::Call(c) => c, _ => 0 }
}

/// Parts of the state that a loop pass leaves alone.
pub(super) open spec fn same_call(p: Plain, q: Plain) -> bool {
    q.id == p.id && q.rest == p.rest && q.depth == p.depth
}

impl Line {
    spec fn frame(self, p: Plain, id: usize, i: int) -> bool {
        &&& p.id == id && p.x == Words::Empty && p.l.len() == 7 && p.depth < 128
        &&& p.l[0] == self.src && p.l[1] == i && p.l[2] == self.lf() && p.l[3] == 1 && p.l[4] == self.t
        &&& self.valid(p.h) && self.from <= i <= self.end()
    }

    /// Loop head, end test: the same five instructions at pc 2 and 35.
    proof fn bound_test(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, i: int)
        requires fields_code(fs, id), self.frame(p, id, i), p.pc == 2 || p.pc == 35,
        ensures ({
            let to = if i == self.lf() { if p.pc == 2 { 83usize } else { 66 } }
                else { (p.pc + 7) as usize };
            p.leads(fs, bytes, Turn::Go(Plain { pc: to, paid: p.paid + 8, ..p }))
        }),
    {
        self.bytes_at(i);
        reveal_with_fuel(Plain::run, 7);
        let to = if i == self.lf() { if p.pc == 2 { 83usize } else { 66 } } else { (p.pc + 7) as usize };
        let q = Plain { pc: to, paid: p.paid + 8, ..p };
        if i == self.lf() { assert(p.run(fs, bytes, 6) == Turn::Go(q)); }
        else { assert(p.run(fs, bytes, 5) == Turn::Go(q)); }
    }

    /// Read the byte at the cursor and test it for a comment.
    proof fn outer_byte(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, i: int) -> (q: Plain)
        requires fields_code(fs, id), self.frame(p, id, i), p.pc == 9, i < self.lf(),
        ensures ({
            let v = self.s[i] as u64;
            &&& p.leads(fs, bytes, Turn::Go(q))
            &&& q == if v == 35 { Plain { pc: 83, l: p.l.update(5, v), paid: p.paid + 19, ..p } }
                else { Plain { pc: 22, l: p.l.update(5, v), x: Words::Put(v, Box::new(Words::Empty)),
                    paid: p.paid + 20, ..p } }
        }),
    {
        self.bytes_at(i);
        let v = self.s[i] as u64;
        mask_facts(v);
        reveal_with_fuel(Plain::run, 12);
        if v == 35 {
            let q = Plain { pc: 83, l: p.l.update(5, v), paid: p.paid + 19, ..p };
            assert(p.run(fs, bytes, 11) == Turn::Go(q));
            q
        } else {
            let q = Plain { pc: 22, l: p.l.update(5, v), x: Words::Put(v, Box::new(Words::Empty)),
                paid: p.paid + 20, ..p };
            assert(p.run(fs, bytes, 11) == Turn::Go(q));
            q
        }
    }

    proof fn inner_byte(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, i: int) -> (q: Plain)
        requires fields_code(fs, id), self.frame(p, id, i), p.pc == 42, i < self.lf(),
        ensures p.leads(fs, bytes, Turn::Go(q)),
            q == (Plain { pc: 47, l: p.l.update(5, self.s[i] as u64),
                x: Words::Put(self.s[i] as u64, Box::new(Words::Empty)), paid: p.paid + 8, ..p }),
    {
        self.bytes_at(i);
        let v = self.s[i] as u64;
        reveal_with_fuel(Plain::run, 6);
        let q = Plain { pc: 47, l: p.l.update(5, v), x: Words::Put(v, Box::new(Words::Empty)),
            paid: p.paid + 8, ..p };
        assert(p.run(fs, bytes, 5) == Turn::Go(q));
        q
    }

    /// The word ends at a blank or a comment mark. Otherwise move on.
    proof fn inner_test(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, i: int, v: u64)
        -> (q: Plain)
        requires fields_code(fs, id), p.pc == 48, p.id == id, p.l.len() == 7, p.l[1] == i < u64::MAX,
            p.l[3] == 1, p.l[5] == v, v < 256,
            p.x == Words::Put(if whitespace(v) { 1 } else { 0 }, Box::new(Words::Empty)),
        ensures p.leads(fs, bytes, Turn::Go(q)),
            q == if whitespace(v) || v == 12 || v == 35 {
                Plain { pc: 66, x: Words::Empty, paid: p.paid + 26, ..p }
            } else { Plain { pc: 35, x: Words::Empty, l: p.l.update(1, (i + 1) as u64),
                paid: p.paid + 33, ..p } },
    {
        mask_facts(v);
        reveal_with_fuel(Plain::run, 12);
        let m = Plain { pc: if whitespace(v) || v == 12 || v == 35 { 59 } else { 61 }, x: Words::Empty,
            paid: p.paid + 26, ..p };
        assert(p.run(fs, bytes, 11) == Turn::Go(m));
        let q = if m.pc == 59 { Plain { pc: 66, ..m } }
            else { Plain { pc: 35, l: p.l.update(1, (i + 1) as u64), paid: m.paid + 7, ..m } };
        if m.pc == 59 { assert(m.run(fs, bytes, 1) == Turn::Go(q)); }
        else { assert(m.run(fs, bytes, 5) == Turn::Go(q)); }
        p.follow(fs, bytes, m, Turn::Go(q));
        q
    }

    /// From the inner loop head to the first byte after the word.
    proof fn word(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, i: int) -> (q: Plain)
        requires fields_code(fs, id), self.frame(p, id, i), p.pc == 35,
        ensures ({
            let b = stop(self.s, i, self.end(), Scan::Word);
            &&& p.leads(fs, bytes, Turn::Go(q)) && q.pc == 66 && self.frame(q, id, b)
            &&& same_call(p, q) && q.h == p.h && q.used == p.used && q.l[6] == p.l[6]
            &&& i <= b && q.paid <= p.paid + 86 * (b - i) + 79
        }),
        decreases self.end() - i,
    {
        self.bytes_at(i);
        let b = stop(self.s, i, self.end(), Scan::Word);
        extent(self.s, i, self.end(), Scan::Word);
        self.bound_test(fs, bytes, id, p, i);
        if i == self.lf() { return Plain { pc: 66, paid: p.paid + 8, ..p }; }
        let a = Plain { pc: 42, paid: p.paid + 8, ..p };
        let v = self.s[i] as u64;
        let c = self.inner_byte(fs, bytes, id, a, i);
        p.follow(fs, bytes, a, Turn::Go(c));
        let d = space_call(fs, bytes, space_of(fs, id), c, v, Words::Empty);
        p.follow(fs, bytes, c, Turn::Go(d));
        let e = self.inner_test(fs, bytes, id, d, i, v);
        p.follow(fs, bytes, d, Turn::Go(e));
        if i == b { e } else {
            let q = self.word(fs, bytes, id, e, i + 1);
            p.follow(fs, bytes, e, Turn::Go(q));
            q
        }
    }

    /// A blank moves the cursor. Any other byte opens a word.
    proof fn outer_test(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, i: int, v: u64)
        -> (q: Plain)
        requires fields_code(fs, id), p.pc == 23, p.id == id, p.l.len() == 7, p.l[1] == i < u64::MAX,
            p.l[5] == v, v < 256,
            p.x == Words::Put(if whitespace(v) { 1 } else { 0 }, Box::new(Words::Empty)),
        ensures p.leads(fs, bytes, Turn::Go(q)),
            q == if whitespace(v) || v == 12 {
                Plain { pc: 2, x: Words::Empty, l: p.l.update(1, (i + 1) as u64), paid: p.paid + 18, ..p }
            } else { Plain { pc: 35, x: Words::Empty, l: p.l.update(6, i as u64), paid: p.paid + 13, ..p } },
    {
        mask_facts(v);
        reveal_with_fuel(Plain::run, 8);
        let yes = whitespace(v) || v == 12;
        let m = Plain { pc: if yes { 28 } else { 33 }, x: Words::Empty, paid: p.paid + 11, ..p };
        assert(p.run(fs, bytes, 5) == Turn::Go(m));
        let q = if yes { Plain { pc: 2, l: p.l.update(1, (i + 1) as u64), paid: m.paid + 7, ..m } }
            else { Plain { pc: 35, l: p.l.update(6, i as u64), paid: m.paid + 2, ..m } };
        if yes { assert(m.run(fs, bytes, 6) == Turn::Go(q)); }
        else { assert(m.run(fs, bytes, 2) == Turn::Go(q)); }
        p.follow(fs, bytes, m, Turn::Go(q));
        q
    }

    /// Copy the word to a new buffer and list it. Five fields are enough.
    proof fn list(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, a: int, b: int) -> (q: Plain)
        requires fields_code(fs, id), self.frame(p, id, b), p.pc == 66, p.l[6] == a, 0 <= a <= b,
            held(p.h, self.t), p.h.len() < u64::MAX, p.h[self.t as int].len() < u64::MAX,
        ensures ({
            let w = p.h.len() as u64;
            let c = p.h[self.t as int].push(w);
            &&& p.leads(fs, bytes, Turn::Go(q))
            &&& q == Plain { pc: if c.len() == 5 { 83 } else { 2 },
                h: p.h.push(cells(self.s.subrange(a, b))).update(self.t as int, c),
                used: p.used + (b - a) + 1, paid: p.paid + 27, ..p }
        }),
    {
        self.bytes_at(b);
        let w = p.h.len() as u64;
        let c = p.h[self.t as int].push(w);
        let h = p.h.push(cells(self.s.subrange(a, b)));
        reveal_with_fuel(Plain::run, 8);
        assert(p.h[self.src as int].subrange(a, b) =~= cells(self.s.subrange(a, b)));
        assert(h[self.t as int] == p.h[self.t as int]);
        let m = Plain { pc: 74, h: h.update(self.t as int, c), used: p.used + (b - a) + 1,
            paid: p.paid + 17, ..p };
        let g = Plain { pc: 72, paid: p.paid + 9, x: Words::Put((b - a) as u64, Box::new(
            Words::Put(a as u64, Box::new(Words::Put(self.src, Box::new(
            Words::Put(self.t, Box::new(Words::Empty)))))))), ..p };
        assert(p.run(fs, bytes, 6) == Turn::Go(g));
        assert(g.run(fs, bytes, 2) == Turn::Go(m));
        p.follow(fs, bytes, g, Turn::Go(m));
        let q = Plain { pc: if c.len() == 5 { 83 } else { 2 }, paid: p.paid + 27, ..m };
        assert(m.h[self.t as int] == c);
        if c.len() == 5 { assert(m.run(fs, bytes, 6) == Turn::Go(q)); }
        else { assert(m.run(fs, bytes, 7) == Turn::Go(q)); }
        p.follow(fs, bytes, m, Turn::Go(q));
        q
    }

    /// From the outer loop head to the exit, one blank or one field a pass.
    proof fn outer(self, fs: Seq<Function>, bytes: Seq<u8>, id: usize, old: Seq<Seq<u64>>,
        p: Plain, i: int, n: nat) -> (r: (Plain, nat))
        requires fields_code(fs, id), self.frame(p, id, i), p.pc == 2, n < 5,
            self.t == old.len(), old.len() + 10 < u64::MAX, p.h.len() == old.len() + 1 + n,
            held(old, self.src), grown(old, p.h), listed(p.h, self.t, self.s, self.from, n),
            field(self.s, i, self.end()) == field_at(self.s, self.from, self.end(), n),
        ensures ({
            let (q, m) = r;
            &&& p.leads(fs, bytes, Turn::Go(q)) && q.pc == 83 && same_call(p, q)
            &&& q.x == Words::Empty && q.l.len() == 7 && q.l[4] == self.t
            &&& n <= m <= 5 && q.h.len() == old.len() + 1 + m
            &&& grown(old, q.h) && listed(q.h, self.t, self.s, self.from, m)
            &&& m < 5 ==> source_field(self.s, self.from, m).len() == 0
            &&& p.used <= q.used <= p.used + (self.end() - i) + (m - n)
            &&& q.paid <= p.paid + 86 * (self.end() - i) + 184 * (m - n) + 27
        }),
        decreases self.end() - i,
    {
        self.bytes_at(i);
        let end = self.end();
        let (a, b) = field(self.s, i, end);
        extent(self.s, i, end, Scan::Blank);
        extent(self.s, a, end, Scan::Word);
        self.bound_test(fs, bytes, id, p, i);
        if i == self.lf() {
            assert(source_field(self.s, self.from, n).len() == 0);
            return (Plain { pc: 83, paid: p.paid + 8, ..p }, n);
        }
        let k = Plain { pc: 9, paid: p.paid + 8, ..p };
        let c = self.outer_byte(fs, bytes, id, k, i);
        p.follow(fs, bytes, k, Turn::Go(c));
        if i == end {
            assert(source_field(self.s, self.from, n).len() == 0);
            return (c, n);
        }
        let v = self.s[i] as u64;
        let d = space_call(fs, bytes, space_of(fs, id), c, v, Words::Empty);
        p.follow(fs, bytes, c, Turn::Go(d));
        let e = self.outer_test(fs, bytes, id, d, i, v);
        p.follow(fs, bytes, d, Turn::Go(e));
        if continues(self.s[i], Scan::Blank) {
            assert(field(self.s, i + 1, end) == (a, b));
            let (q, m) = self.outer(fs, bytes, id, old, e, i + 1, n);
            p.follow(fs, bytes, e, Turn::Go(q));
            (q, m)
        } else {
            assert(a == i && i < b);
            let g = self.word(fs, bytes, id, e, i);
            p.follow(fs, bytes, e, Turn::Go(g));
            let u = self.list(fs, bytes, id, g, i, b);
            p.follow(fs, bytes, g, Turn::Go(u));
            self.listing(old, g.h, u.h, i, b, n);
            if n == 4 { (u, 5) } else {
                assert(field_at(self.s, self.from, end, n + 1) == field(self.s, b, end));
                let (q, m) = self.outer(fs, bytes, id, old, u, b, n + 1);
                p.follow(fs, bytes, u, Turn::Go(q));
                (q, m)
            }
        }
    }

    proof fn listing(self, old: Seq<Seq<u64>>, h: Seq<Seq<u64>>, next: Seq<Seq<u64>>, a: int, b: int, n: nat)
        requires self.t == old.len(), h.len() == old.len() + 1 + n, h.len() < u64::MAX, a < b,
            grown(old, h), listed(h, self.t, self.s, self.from, n), held(old, self.src),
            next == h.push(cells(self.s.subrange(a, b))).update(self.t as int, h[self.t as int].push(h.len() as u64)),
            field_at(self.s, self.from, self.end(), n) == (a, b),
            0 <= a, b <= self.s.len(),
        ensures grown(old, next), listed(next, self.t, self.s, self.from, n + 1),
            next[self.src as int] == h[self.src as int],
    {
        let w = h.len() as u64;
        assert(source_field(self.s, self.from, n) == self.s.subrange(a, b));
        assert forall |j: int| 0 <= j < n + 1 implies ({
            let w = #[trigger] next[self.t as int][j];
            self.t < w < next.len() && next[w as int] == cells(source_field(self.s, self.from, j as nat))
                && source_field(self.s, self.from, j as nat).len() > 0
        }) by {
            if j < n { assert(h[self.t as int][j] == next[self.t as int][j]); }
            else { assert(next[self.t as int][j] == w); }
        }
    }
}

/// What the caller finds after one call of fields_of on a line.
pub(super) open spec fn fields_done(p: Plain, x: Words, s: Seq<u8>, from: int, q: Plain, n: nat) -> bool {
    let t = p.h.len() as u64;
    let end = content_limit(s, from);
    &&& q == Plain { pc: (p.pc + 1) as usize, x: Words::Put(t, Box::new(x)), h: q.h, used: q.used, paid: q.paid, ..p }
    &&& n <= 5 && q.h.len() == p.h.len() + 1 + n && grown(p.h, q.h) && listed(q.h, t, s, from, n)
    &&& n < 5 ==> source_field(s, from, n).len() == 0
    &&& p.used <= q.used <= p.used + (end - from) + n
    &&& q.paid <= p.paid + 86 * (end - from) + 184 * n + 36
}

/// Every call of fields_of on a line of a byte string returns its table.
/// There is no condition on the bytes, so no line can make it fail.
pub(super) proof fn fields_return(fs: Seq<Function>, bytes: Seq<u8>, id: usize, p: Plain, x: Words,
    s: Seq<u8>, src: u64, from: int) -> (r: (Plain, nat))
    requires fields_code(fs, id), id < p.id, p.depth < 127,
        fs[p.id as int].code@[p.pc as int].kind == Kind::Call(id),
        0 <= from <= s.len() <= u64::MAX, held(p.h, src), p.h[src as int] == cells(s),
        p.h.len() + 10 < u64::MAX,
        p.x == Words::Put(1, Box::new(Words::Put(line_limit(s, from) as u64,
            Box::new(Words::Put(from as u64, Box::new(Words::Put(src, Box::new(x)))))))),
    ensures p.leads(fs, bytes, Turn::Go(r.0)), fields_done(p, x, s, from, r.0, r.1),
{
    let c = Line { s, src, from, t: p.h.len() as u64 };
    extent(s, from, s.len() as int, Scan::Line);
    extent(s, from, c.lf(), Scan::Content);
    c.bytes_at(from);
    reveal_with_fuel(top, 5);
    reveal_with_fuel(Plain::run, 4);
    let a = p.run(fs, bytes, 3)->Go_0;
    assert(a.pc == 2 && a.id == id);
    assert(a.h =~= p.h.push(seq![]));
    assert(field_at(s, from, c.end(), 0) == field(s, from, c.end()));
    let (b, m) = c.outer(fs, bytes, id, p.h, a, from, 0);
    p.follow(fs, bytes, a, Turn::Go(b));
    let q = b.run(fs, bytes, 2)->Go_0;
    p.follow(fs, bytes, b, Turn::Go(q));
    (q, m)
}

/// fields_of always returns: every outcome that the replay contracts allow
/// ends at the caller's next instruction with the table of the line. The
/// ticks, handles and cells are bounded by the length of the line.
pub(super) proof fn fields_always_return(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine,
    id: usize, p: Plain, x: Words, s: Seq<u8>, src: u64, from: int) -> (r: (nat, Plain, nat))
    requires fields_code(fs, id), poised(fs, total, m, p), id < p.id, p.depth < 127,
        fs[p.id as int].code@[p.pc as int].kind == Kind::Call(id),
        0 <= from <= s.len(), held(p.h, src), p.h[src as int] == cells(s),
        p.x == Words::Put(1, Box::new(Words::Put(line_limit(s, from) as u64,
            Box::new(Words::Put(from as u64, Box::new(Words::Put(src, Box::new(x)))))))),
        p.paid + 86 * (content_limit(s, from) - from) + 956 <= total,
        p.h.len() + 6 <= 2_000_001,
        p.used + (content_limit(s, from) - from) + 5 <= 32_000_000,
    ensures surely(fs, bytes, total, m, r.0, Turn::Go(r.1)), fields_done(p, x, s, from, r.1, r.2),
{
    sized(fs, total, m, p);
    assert(cells(s).len() == s.len());
    let (q, k) = fields_return(fs, bytes, id, p, x, s, src, from);
    (carried(fs, bytes, total, m, p, Turn::Go(q)), q, k)
}

/// The production parser calls both functions. check_fields supplies the
/// premise for the decoded source of the compiler.
pub(super) proof fn parse_calls(fs: Seq<Function>, parse: usize, line: usize, fields: usize, row: usize)
    requires field_sites(fs, parse, line, fields, row),
    ensures line_code(fs, line), fields_code(fs, fields),
        fs[parse as int].code@[19].kind == Kind::Call(line),
        fs[parse as int].code@[25].kind == Kind::Call(fields),
{
    let l = Seq::new(8, |i: int| 0u64);
    assert(dispatch(fs[parse as int].code@, l, 0, 0, false, line, fields, row));
}
}
