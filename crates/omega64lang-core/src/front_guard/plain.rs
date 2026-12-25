//! The replay machine on plain values. One function gives the next state of
//! any instruction the parser uses. Proofs about the source text run on
//! this function. The theorem at the end carries them to every outcome that
//! the contracts of the replay operations allow.
use super::*;
use alloc::boxed::Box;

verus! {
/// Operands of one frame, last word first.
pub enum Words { Empty, Put(u64, Box<Words>) }

/// Suspended callers. Each keeps the operands that remain below its call.
pub enum Frames {
    Bottom,
    Above { id: usize, pc: usize, x: Words, l: Seq<u64>, rest: Box<Frames> },
}

/// Running totals grow with every step, so one comparison at the end of a
/// run covers all earlier states.
pub struct Plain {
    pub id: usize,
    pub pc: usize,
    pub x: Words,
    pub l: Seq<u64>,
    pub rest: Frames,
    pub depth: int,
    pub h: Seq<Seq<u64>>,
    pub used: int,
    pub paid: int,
}

pub enum Turn { Go(Plain), Fail(u64, Plain), Stuck }

pub open spec fn top(x: Words, n: nat) -> Option<(Seq<u64>, Words)>
    decreases n,
{
    if n == 0 { Some((seq![], x)) } else {
        match x {
            Words::Put(v, r) => match top(*r, (n-1) as nat) {
                Some((a, s)) => Some((a.push(v), s)),
                None => None,
            },
            Words::Empty => None,
        }
    }
}

pub open spec fn numeric(n: usize, a: u64, b: u64) -> Option<u64> {
    match n {
        0 => Some(if a + b <= u64::MAX { (a + b) as u64 } else { (a + b - 0x10000000000000000) as u64 }),
        1 => Some(if a >= b { (a - b) as u64 } else { (a - b + 0x10000000000000000) as u64 }),
        2 => Some(((a * b) % 0x10000000000000000) as u64),
        3 => if b != 0 { Some(a / b) } else { None },
        4 => if b != 0 { Some(a % b) } else { None },
        5 => Some(if b < 64 { a << b } else { 0 }),
        6 => Some(if b < 64 { a >> b } else { 0 }),
        7 => Some(a & b),
        8 => Some(a | b),
        9 => Some(a ^ b),
        10 => Some(if a == b { 1 } else { 0 }),
        11 => Some(if a < b { 1 } else { 0 }),
        _ => None,
    }
}

pub open spec fn cells(s: Seq<u8>) -> Seq<u64> { Seq::new(s.len(), |i: int| s[i] as u64) }

pub open spec fn held(h: Seq<Seq<u64>>, w: u64) -> bool { 0 < w < h.len() }

/// The value of a K5 row at its exact inputs.
pub open spec fn row_value(op: u64, x: u64, y: u64, z: u64) -> u64 {
    choose |v: u64| crate::business_graph::replay_accepts(op, x, y, z, v)
}

impl Plain {
    pub open spec fn then(self, x: Words, ticks: int) -> Turn {
        Turn::Go(Plain { pc: (self.pc + 1) as usize, x, paid: self.paid + ticks, ..self })
    }

    pub open spec fn give(self, v: u64, x: Words, ticks: int) -> Turn {
        self.then(Words::Put(v, Box::new(x)), ticks)
    }

    pub open spec fn jump(self, pc: usize, x: Words, ticks: int) -> Turn {
        Turn::Go(Plain { pc, x, paid: self.paid + ticks, ..self })
    }

    pub open spec fn wrote(self, h: Seq<Seq<u64>>, more: int, x: Words, ticks: int) -> Turn {
        Turn::Go(Plain { pc: (self.pc + 1) as usize, x, h, used: self.used + more,
            paid: self.paid + ticks, ..self })
    }

    pub open spec fn fresh(self, c: Seq<u64>, x: Words, ticks: int) -> Turn {
        self.wrote(self.h.push(c), c.len() as int, Words::Put(self.h.len() as u64, Box::new(x)), ticks)
    }

    pub open spec fn local(self, op: Local) -> Turn {
        match op {
            Local::Push(v) => self.give(v, self.x, 1),
            Local::Get(i) => if i < self.l.len() { self.give(self.l[i as int], self.x, 1) } else { Turn::Stuck },
            Local::Set(i) => match self.x {
                Words::Put(v, r) if i < self.l.len() => Turn::Go(Plain { pc: (self.pc + 1) as usize,
                    x: *r, l: self.l.update(i as int, v), paid: self.paid + 1, ..self }),
                _ => Turn::Stuck,
            },
        }
    }

    pub open spec fn one(self, n: usize, a: u64, x: Words) -> Turn {
        match n {
            13 => if held(self.h, a) { self.give(self.h[a as int].len() as u64, x, 3) } else { Turn::Stuck },
            22 => self.then(x, 2),
            23 => Turn::Fail(a, Plain { x, paid: self.paid + 2, ..self }),
            _ => Turn::Stuck,
        }
    }

    pub open spec fn two(self, n: usize, a: u64, b: u64, x: Words) -> Turn {
        let h = self.h;
        let c = h[a as int];
        if n <= 11 {
            match numeric(n, a, b) { Some(v) => self.give(v, x, 4), None => Turn::Stuck }
        } else if !held(h, a) { Turn::Stuck } else {
            match n {
                14 => if b < c.len() { self.give(c[b as int], x, 4) } else { Turn::Stuck },
                16 => self.wrote(h.update(a as int, c.push(b)), 1, x, 3),
                17 => if held(h, b) {
                    self.wrote(h.update(a as int, c + h[b as int]), h[b as int].len() as int, x, 3)
                } else { Turn::Stuck },
                // Replay keeps the charge even when the active buffer shrinks.
                18 => if b <= c.len() {
                    self.wrote(h.update(a as int, c.take(b as int)), 0, x, 3)
                } else { Turn::Stuck },
                20 => if held(h, b) {
                    self.give(if c == h[b as int] { 1 } else { 0 }, x, 4)
                } else { Turn::Stuck },
                21 => {
                    let d = cells(crate::business_render::decimal(b));
                    self.wrote(h.update(a as int, c + d), d.len() as int, x, 3)
                },
                _ => Turn::Stuck,
            }
        }
    }

    pub open spec fn three(self, n: usize, a: u64, b: u64, v: u64, x: Words) -> Turn {
        let h = self.h;
        let c = h[a as int];
        if !held(h, a) { Turn::Stuck } else {
            match n {
                15 => if b < c.len() {
                    self.wrote(h.update(a as int, c.update(b as int, v)), 0, x, 4)
                } else { Turn::Stuck },
                19 => if b + v <= c.len() { self.fresh(c.subrange(b as int, b + v), x, 5) }
                    else { Turn::Stuck },
                _ => Turn::Stuck,
            }
        }
    }

    pub open spec fn four(self, n: usize, op: u64, a: u64, b: u64, c: u64, x: Words) -> Turn {
        let ok = crate::business_graph::row_domain(op, a, b, c);
        if n == 26 { self.give(if ok { 1 } else { 0 }, x, 6) }
        else if n == 25 { self.give(if ok { row_value(op, a, b, c) } else { 0 }, x, 6) }
        else { Turn::Stuck }
    }

    pub open spec fn operate(self, n: usize) -> Turn {
        if n == 12 { self.fresh(seq![], self.x, 2) } else {
            match self.x {
                Words::Empty => Turn::Stuck,
                Words::Put(d, r) => if n == 13 || n == 22 || n == 23 { self.one(n, d, *r) } else {
                    match *r {
                        Words::Empty => Turn::Stuck,
                        Words::Put(c, r) => if n <= 21 && n != 15 && n != 19 { self.two(n, c, d, *r) } else {
                            match *r {
                                Words::Empty => Turn::Stuck,
                                Words::Put(b, r) => if n <= 21 { self.three(n, b, c, d, *r) } else {
                                    match *r {
                                        Words::Empty => Turn::Stuck,
                                        Words::Put(a, r) => self.four(n, a, b, c, d, *r),
                                    }
                                },
                            }
                        },
                    }
                },
            }
        }
    }

    pub open spec fn call(self, fs: Seq<Function>, callee: usize) -> Turn {
        let f = fs[callee as int];
        match top(self.x, f.args as nat) {
            Some((a, x)) if callee < self.id && self.depth < 128 => Turn::Go(Plain {
                id: callee, pc: 0, x: Words::Empty, depth: self.depth + 1, paid: self.paid + f.args,
                l: Seq::new(f.slots as nat, |i: int| if i < f.args { a[i] } else { 0 }),
                rest: Frames::Above { id: self.id, pc: self.pc, x, l: self.l, rest: Box::new(self.rest) },
                ..self
            }),
            _ => Turn::Stuck,
        }
    }

    pub open spec fn back(self) -> Turn {
        match (self.x, self.rest) {
            (Words::Put(v, _), Frames::Above { id, pc, x, l, rest }) => Turn::Go(Plain {
                id, pc: (pc + 1) as usize, x: Words::Put(v, Box::new(x)), l, rest: *rest,
                depth: self.depth - 1, ..self
            }),
            _ => Turn::Stuck,
        }
    }

    pub open spec fn turn(self, fs: Seq<Function>, bytes: Seq<u8>) -> Turn {
        match fs[self.id as int].code@[self.pc as int].kind {
            Kind::Local(op) => self.local(op),
            Kind::Op(n) => self.operate(n),
            Kind::Text { start, end } => if start <= end <= bytes.len() {
                self.fresh(cells(bytes.subrange(start as int, end as int)), self.x, 1)
            } else { Turn::Stuck },
            Kind::Call(callee) => self.call(fs, callee),
            Kind::If(to) => match self.x {
                Words::Put(v, r) => self.jump(if v != 0 { (self.pc + 1) as usize } else { to }, *r, 1),
                Words::Empty => Turn::Stuck,
            },
            Kind::Else(to) | Kind::Break(to) | Kind::End(Some(to)) => self.jump(to, self.x, 0),
            Kind::Loop => self.then(self.x, 1),
            Kind::End(None) => self.then(self.x, 0),
            Kind::Return | Kind::Finish => self.back(),
        }
    }

    pub open spec fn run(self, fs: Seq<Function>, bytes: Seq<u8>, n: nat) -> Turn
        decreases n,
    {
        if n == 0 { Turn::Go(self) } else {
            match self.turn(fs, bytes) {
                Turn::Go(q) => q.run(fs, bytes, (n-1) as nat),
                other => other,
            }
        }
    }

    /// Some finite number of steps gives this result.
    pub open spec fn leads(self, fs: Seq<Function>, bytes: Seq<u8>, out: Turn) -> bool {
        exists |n: nat| #[trigger] self.run(fs, bytes, n) == out
    }

    pub proof fn chain(self, fs: Seq<Function>, bytes: Seq<u8>, n: nat, q: Plain, m: nat)
        requires self.run(fs, bytes, n) == Turn::Go(q),
        ensures self.run(fs, bytes, n + m) == q.run(fs, bytes, m),
        decreases n,
    {
        if n > 0 {
            match self.turn(fs, bytes) {
                Turn::Go(r) => r.chain(fs, bytes, (n-1) as nat, q, m),
                _ => {},
            }
        }
    }

    pub proof fn follow(self, fs: Seq<Function>, bytes: Seq<u8>, q: Plain, out: Turn)
        requires self.leads(fs, bytes, Turn::Go(q)), q.leads(fs, bytes, out),
        ensures self.leads(fs, bytes, out),
    {
        let n = choose |n: nat| #[trigger] self.run(fs, bytes, n) == Turn::Go(q);
        let m = choose |m: nat| #[trigger] q.run(fs, bytes, m) == out;
        self.chain(fs, bytes, n, q, m);
        assert(self.run(fs, bytes, n + m) == out);
    }
}
}
