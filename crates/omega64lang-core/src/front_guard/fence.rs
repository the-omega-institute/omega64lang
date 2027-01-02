//! Which buffers can a call write to? Each word of a frame carries a mark:
//! the word names no buffer of a protected range. A checked plan gives the
//! marks at every instruction that the call runs, also in what it calls,
//! until it first comes to a chosen instruction of its own. No step up to
//! there writes into the range, however long that takes.
use super::*;

/// Marks of one frame at one instruction, the last operand last.
pub struct Marks {
    pub l: Vec<bool>,
    pub x: Vec<bool>,
}

/// Marks of one function. An instruction without marks is never reached.
pub struct Plan {
    pub at: Vec<Option<Marks>>,
    pub gives: bool,
}

#[cfg(verus_keep_ghost)]
use super::plain::*;
#[cfg(verus_keep_ghost)]
use super::leaf_scalars::at;
#[cfg(verus_keep_ghost)]
use super::replay_link::spills;
#[cfg(verus_keep_ghost)]
use alloc::boxed::Box;

#[cfg(verus_keep_ghost)]
verus! {
pub struct Note { pub l: Seq<bool>, pub x: Seq<bool> }

pub open spec fn seen(ps: Seq<Plan>, id: int, pc: int) -> Option<Note> {
    if 0 <= id < ps.len() && 0 <= pc < ps[id].at@.len() {
        match ps[id].at@[pc] { Some(m) => Some(Note { l: m.l@, x: m.x@ }), None => None }
    } else { None }
}

/// Operands of a primitive, its result, and the buffer it writes. The
/// primitives save and mode end a plain run, so they carry no claim.
pub open spec fn takes(i: usize) -> int {
    match i { 12 | 27 => 0, 13 | 22 | 23 => 1, 15 | 19 => 3, 25 | 26 => 4, _ => 2 }
}

pub open spec fn yields(i: usize) -> bool { !matches!(i, 15 | 16 | 17 | 18 | 21 | 22 | 23 | 24) }

pub open spec fn writes(i: usize) -> bool { matches!(i, 15 | 16 | 17 | 18 | 21) }

/// The marks after one instruction. None refuses a write to an unmarked word.
pub open spec fn after(fs: Seq<Function>, ps: Seq<Plan>, low: u64, gives: bool, k: Kind, m: Note) -> Option<Note> {
    let n = m.x.len() as int;
    match k {
        Kind::Local(Local::Push(v)) => Some(Note { x: m.x.push(v < low), ..m }),
        Kind::Local(Local::Get(i)) => if i < m.l.len() { Some(Note { x: m.x.push(m.l[i as int]), ..m }) } else { None },
        Kind::Local(Local::Set(i)) => if i < m.l.len() && n > 0 {
            Some(Note { l: m.l.update(i as int, m.x[n - 1]), x: m.x.take(n - 1) })
        } else { None },
        Kind::Text { .. } => Some(Note { x: m.x.push(true), ..m }),
        Kind::Op(i) => {
            let t = n - takes(i);
            if t < 0 || (writes(i) && !m.x[t]) { None }
            else if yields(i) { Some(Note { x: m.x.take(t).push(i == 12 || i == 19), ..m }) }
            else { Some(Note { x: m.x.take(t), ..m }) }
        },
        Kind::Call(c) => match seen(ps, c as int, 0) {
            Some(e) => {
                let t = n - fs[c as int].args;
                if t >= 0 && entering(fs[c as int], m.x.skip(t), e) {
                    Some(Note { x: m.x.take(t).push(ps[c as int].gives), ..m })
                } else { None }
            },
            None => None,
        },
        Kind::If(_) => if n > 0 { Some(Note { x: m.x.take(n - 1), ..m }) } else { None },
        Kind::Return | Kind::Finish => if n > 0 && (gives ==> m.x[n - 1]) { Some(m) } else { None },
        _ => Some(m),
    }
}

/// The plan of a function may rely on these marks of its arguments.
pub open spec fn entering(f: Function, a: Seq<bool>, e: Note) -> bool {
    &&& e.x.len() == 0 && e.l.len() == f.slots && f.args == a.len() && f.args <= f.slots
    &&& forall |j: int| 0 <= j < a.len() && #[trigger] e.l[j] ==> a[j]
}

/// The next instruction relies on no more than what this one leaves.
pub open spec fn relies(b: Option<Note>, a: Note) -> bool {
    match b {
        Some(b) => {
            &&& b.l.len() == a.l.len() && b.x.len() == a.x.len()
            &&& forall |j: int| 0 <= j < a.l.len() && #[trigger] b.l[j] ==> a.l[j]
            &&& forall |j: int| 0 <= j < a.x.len() && #[trigger] b.x[j] ==> a.x[j]
        },
        None => false,
    }
}

pub open spec fn passes(fs: Seq<Function>, ps: Seq<Plan>, low: u64, id: int, pc: int) -> bool {
    let k = fs[id].code@[pc].kind;
    match seen(ps, id, pc) {
        None => true,
        Some(m) => match after(fs, ps, low, ps[id].gives, k, m) {
            None => false,
            Some(a) => match k {
                Kind::If(to) => relies(seen(ps, id, pc + 1), a) && relies(seen(ps, id, to as int), a),
                Kind::Else(to) | Kind::Break(to) | Kind::End(Some(to)) => relies(seen(ps, id, to as int), a),
                Kind::Return | Kind::Finish => true,
                _ => relies(seen(ps, id, pc + 1), a),
            },
        },
    }
}

/// The plan covers top until it first comes to the instruction stop. It says
/// nothing of what follows. A frame that waits in a call never stands there.
pub open spec fn fenced(fs: Seq<Function>, ps: Seq<Plan>, low: u64, top: int, stop: int) -> bool {
    &&& ps.len() == fs.len() && 0 <= top < fs.len() && 0 <= stop < fs[top].code@.len()
    &&& !(fs[top].code@[stop].kind is Call)
    &&& forall |id: int| 0 <= id < fs.len() ==> (#[trigger] ps[id]).at@.len() == fs[id].code@.len()
    &&& forall |id: int, pc: int| 0 <= id < fs.len() && 0 <= pc < fs[id].code@.len()
        && !(id == top && pc == stop) ==> #[trigger] passes(fs, ps, low, id, pc)
}

/// No instruction of this function assigns the local.
pub open spec fn unset(f: Function, slot: int) -> bool {
    forall |pc: int| 0 <= pc < f.code@.len() ==> match (#[trigger] f.code@[pc]).kind {
        Kind::Local(Local::Set(i)) => i != slot,
        _ => true,
    }
}

/// The call under study and the buffers lo up to hi as they stood then.
pub struct Fence {
    pub id: usize,
    pub depth: int,
    pub slots: int,
    pub slot: int,
    pub stop: int,
    pub value: u64,
    pub lo: int,
    pub hi: int,
    pub h: Seq<Seq<u64>>,
}

impl Fence {
    /// The instruction at which the claim ends.
    pub open spec fn ended(self, p: Plain) -> bool { p.id == self.id && p.pc == self.stop }

    pub open spec fn free(self, v: u64) -> bool { v < self.lo || v >= self.hi }

    pub open spec fn words(self, x: Words, m: Seq<bool>) -> bool
        decreases m.len(),
    {
        if m.len() == 0 { x is Empty } else {
            match x {
                Words::Put(v, r) => (m.last() ==> self.free(v)) && self.words(*r, m.drop_last()),
                Words::Empty => false,
            }
        }
    }

    pub open spec fn locals(self, l: Seq<u64>, m: Seq<bool>) -> bool {
        l.len() == m.len() && forall |j: int| 0 <= j < m.len() && #[trigger] m[j] ==> self.free(l[j])
    }

    /// The frame of the call itself keeps its local.
    pub open spec fn root(self, id: usize, depth: int, l: Seq<u64>) -> bool {
        depth == self.depth ==> id == self.id && l.len() == self.slots && l[self.slot] == self.value
    }

    /// The frames that wait between the call and the running function.
    pub open spec fn waits(self, fs: Seq<Function>, ps: Seq<Plan>, rest: Frames, child: usize, depth: int) -> bool
        decreases rest,
    {
        depth > self.depth ==> match rest {
            Frames::Above { id, pc, x, l, rest } => {
                &&& id < fs.len() && pc < fs[id as int].code@.len()
                &&& fs[id as int].code@[pc as int].kind == Kind::Call(child)
                &&& match seen(ps, id as int, pc as int) {
                    Some(m) => fs[child as int].args <= m.x.len() && self.locals(l, m.l)
                        && self.words(x, m.x.take(m.x.len() - fs[child as int].args)),
                    None => false,
                }
                &&& child < id && self.root(id, depth - 1, l) && self.waits(fs, ps, *rest, id, depth - 1)
            },
            Frames::Bottom => false,
        }
    }

    pub open spec fn same(self, h: Seq<Seq<u64>>) -> bool {
        self.hi <= h.len() && forall |i: int| self.lo <= i < self.hi ==> #[trigger] h[i] == self.h[i]
    }

    /// Everything the plan promises, at one state of the run.
    pub open spec fn keeps(self, fs: Seq<Function>, ps: Seq<Plan>, p: Plain) -> bool {
        &&& p.id < fs.len() && p.pc < fs[p.id as int].code@.len() && self.depth <= p.depth
        &&& match seen(ps, p.id as int, p.pc as int) {
            Some(m) => self.words(p.x, m.x) && self.locals(p.l, m.l),
            None => false,
        }
        &&& self.root(p.id, p.depth, p.l) && self.waits(fs, ps, p.rest, p.id, p.depth) && self.same(p.h)
    }

    proof fn weaker(self, x: Words, a: Seq<bool>, b: Seq<bool>)
        requires self.words(x, a), a.len() == b.len(), forall |j: int| 0 <= j < a.len() && #[trigger] b[j] ==> a[j],
        ensures self.words(x, b),
        decreases a.len(),
    {
        if a.len() > 0 {
            if let Words::Put(v, r) = x {
                assert forall |j: int| 0 <= j < a.len() - 1 && #[trigger] b.drop_last()[j] implies a.drop_last()[j] by {
                    assert(b[j]);
                }
                assert(b.last() ==> b[b.len() - 1]);
                self.weaker(*r, a.drop_last(), b.drop_last());
            }
        }
    }

    proof fn popped(self, x: Words, m: Seq<bool>) -> (r: (u64, Words))
        requires self.words(x, m), m.len() > 0,
        ensures x == Words::Put(r.0, Box::new(r.1)), m[m.len() - 1] ==> self.free(r.0),
            self.words(r.1, m.take(m.len() - 1)),
    {
        assert(m.drop_last() =~= m.take(m.len() - 1));
        match x { Words::Put(v, r) => (v, *r), Words::Empty => (0, x) }
    }

    proof fn pushed(self, v: u64, x: Words, m: Seq<bool>, b: bool)
        requires self.words(x, m), b ==> self.free(v),
        ensures self.words(Words::Put(v, Box::new(x)), m.push(b)),
    {
        assert(m.push(b).drop_last() =~= m);
    }

    /// The arguments leave the operands and become the first locals.
    proof fn handed(self, x: Words, m: Seq<bool>, n: nat)
        requires self.words(x, m), n <= m.len(),
        ensures top(x, n) matches Some((a, r)) && a.len() == n && self.words(r, m.take(m.len() - n))
            && forall |j: int| 0 <= j < n && #[trigger] m.skip(m.len() - n)[j] ==> self.free(a[j]),
        decreases n,
    {
        if n == 0 { assert(m.take(m.len() as int) =~= m); } else {
            let (v, r) = self.popped(x, m);
            let b = m.take(m.len() - 1);
            self.handed(r, b, (n - 1) as nat);
            assert(b.take(b.len() - (n - 1)) =~= m.take(m.len() - n));
            let a = top(r, (n - 1) as nat)->Some_0.0;
            assert forall |j: int| 0 <= j < n && #[trigger] m.skip(m.len() - n)[j] implies self.free(a.push(v)[j]) by {
                if j < n - 1 { assert(b.skip(b.len() - (n - 1))[j]); }
            }
        }
    }

    /// The part of keeps that the next instruction reads, before its plan
    /// marks replace the marks this instruction leaves.
    pub open spec fn leaves(self, fs: Seq<Function>, ps: Seq<Plan>, p: Plain, a: Note) -> bool {
        &&& p.id < fs.len() && self.depth <= p.depth && self.words(p.x, a.x) && self.locals(p.l, a.l)
        &&& self.root(p.id, p.depth, p.l) && self.waits(fs, ps, p.rest, p.id, p.depth) && self.same(p.h)
    }

    /// The premises on the protected range and on the code.
    pub open spec fn guards(self, fs: Seq<Function>, ps: Seq<Plan>, low: u64) -> bool {
        &&& fenced(fs, ps, low, self.id as int, self.stop) && self.id < fs.len()
        &&& 0 < self.lo && low <= self.lo < self.hi
        &&& unset(fs[self.id as int], self.slot) && 0 <= self.slot < self.slots
        &&& forall |i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).code@.len() <= usize::MAX
    }

    proof fn arrives(self, fs: Seq<Function>, ps: Seq<Plan>, p: Plain, a: Note)
        requires self.leaves(fs, ps, p, a), relies(seen(ps, p.id as int, p.pc as int), a),
            ps.len() == fs.len(), ps[p.id as int].at@.len() == fs[p.id as int].code@.len(),
        ensures self.keeps(fs, ps, p),
    {
        let b = seen(ps, p.id as int, p.pc as int)->Some_0;
        self.weaker(p.x, a.x, b.x);
    }

    /// A buffer outside the range may change. The range stays.
    proof fn stored(self, h: Seq<Seq<u64>>, a: u64, c: Seq<u64>)
        requires self.same(h), self.free(a), a < h.len(),
        ensures self.same(h.update(a as int, c)),
    {
        assert forall |i: int| self.lo <= i < self.hi implies #[trigger] h.update(a as int, c)[i] == self.h[i] by {
            assert(h[i] == self.h[i]);
        }
    }

    proof fn added(self, h: Seq<Seq<u64>>, c: Seq<u64>)
        requires self.same(h),
        ensures self.same(h.push(c)),
    {
        assert forall |i: int| self.lo <= i < self.hi implies #[trigger] h.push(c)[i] == self.h[i] by {
            assert(h[i] == self.h[i]);
        }
    }

    proof fn local_kept(self, fs: Seq<Function>, bytes: Seq<u8>, ps: Seq<Plan>, low: u64, p: Plain, q: Plain)
        requires self.guards(fs, ps, low), self.keeps(fs, ps, p), p.turn(fs, bytes) == Turn::Go(q), !self.ended(p),
            fs[p.id as int].code@[p.pc as int].kind is Local,
        ensures self.keeps(fs, ps, q),
    {
        let k = fs[p.id as int].code@[p.pc as int].kind;
        assert(passes(fs, ps, low, p.id as int, p.pc as int));
        let m = seen(ps, p.id as int, p.pc as int)->Some_0;
        let a = after(fs, ps, low, ps[p.id as int].gives, k, m)->Some_0;
        match k {
            Kind::Local(Local::Push(v)) => { self.pushed(v, p.x, m.x, v < low); },
            Kind::Local(Local::Get(i)) => { self.pushed(p.l[i as int], p.x, m.x, m.l[i as int]); },
            Kind::Local(Local::Set(i)) => {
                let (v, r) = self.popped(p.x, m.x);
                assert(p.depth == self.depth ==> i != self.slot);
                assert(q.l == p.l.update(i as int, v));
                assert forall |j: int| 0 <= j < a.l.len() && #[trigger] a.l[j] implies self.free(q.l[j]) by {
                    if j != i { assert(m.l[j]); }
                }
            },
            _ => {},
        }
        assert(ps[p.id as int].at@.len() == fs[p.id as int].code@.len());
        assert(self.leaves(fs, ps, q, a));
        self.arrives(fs, ps, q, a);
    }

    proof fn control_kept(self, fs: Seq<Function>, bytes: Seq<u8>, ps: Seq<Plan>, low: u64, p: Plain, q: Plain)
        requires self.guards(fs, ps, low), self.keeps(fs, ps, p), p.turn(fs, bytes) == Turn::Go(q), !self.ended(p),
            controls(fs[p.id as int].code@[p.pc as int].kind), q.h.len() <= u64::MAX,
        ensures self.keeps(fs, ps, q),
    {
        let k = fs[p.id as int].code@[p.pc as int].kind;
        assert(passes(fs, ps, low, p.id as int, p.pc as int));
        let m = seen(ps, p.id as int, p.pc as int)->Some_0;
        let a = after(fs, ps, low, ps[p.id as int].gives, k, m)->Some_0;
        assert(ps[p.id as int].at@.len() == fs[p.id as int].code@.len());
        match k {
            Kind::If(_) => { self.popped(p.x, m.x); },
            Kind::Text { start, end } => {
                self.pushed(p.h.len() as u64, p.x, m.x, true);
                self.added(p.h, cells(bytes.subrange(start as int, end as int)));
            },
            _ => {},
        }
        assert(self.leaves(fs, ps, q, a));
        self.arrives(fs, ps, q, a);
    }

    /// The operands of a primitive, first operand first.
    proof fn operands(self, x: Words, m: Seq<bool>, t: nat) -> (r: (Seq<u64>, Words))
        requires self.words(x, m), t <= m.len(), t <= 4,
        ensures top(x, t) == Some(r), r.0.len() == t, self.words(r.1, m.take(m.len() - t)),
            t > 0 && m[m.len() - t] ==> self.free(r.0[0]),
    {
        self.handed(x, m, t);
        if t > 0 { assert(m.skip(m.len() - t)[0] == m[m.len() - t]); }
        top(x, t)->Some_0
    }

    proof fn primitive_kept(self, fs: Seq<Function>, bytes: Seq<u8>, ps: Seq<Plan>, low: u64, p: Plain, q: Plain)
        requires self.guards(fs, ps, low), self.keeps(fs, ps, p), p.turn(fs, bytes) == Turn::Go(q), !self.ended(p),
            fs[p.id as int].code@[p.pc as int].kind is Op, q.h.len() <= u64::MAX,
        ensures self.keeps(fs, ps, q),
    {
        let k = fs[p.id as int].code@[p.pc as int].kind;
        let i = match k { Kind::Op(i) => i, _ => 0 };
        assert(passes(fs, ps, low, p.id as int, p.pc as int));
        let m = seen(ps, p.id as int, p.pc as int)->Some_0;
        let a = after(fs, ps, low, ps[p.id as int].gives, k, m)->Some_0;
        assert(ps[p.id as int].at@.len() == fs[p.id as int].code@.len());
        let (w, r) = self.operands(p.x, m.x, takes(i) as nat);
        let b = m.x.take(m.x.len() - takes(i));
        operated(p, i, q, w, r);
        if writes(i) {
            self.stored(p.h, w[0], q.h[w[0] as int]);
        } else if i == 12 || i == 19 {
            self.added(p.h, q.h.last());
            self.pushed(p.h.len() as u64, r, b, true);
        } else if yields(i) {
            self.pushed(q.x->Put_0, r, b, false);
        }
        assert(self.leaves(fs, ps, q, a));
        self.arrives(fs, ps, q, a);
    }
}

pub open spec fn leaving(k: Kind) -> bool { matches!(k, Kind::Return | Kind::Finish) }

pub open spec fn controls(k: Kind) -> bool {
    matches!(k, Kind::If(_) | Kind::Else(_) | Kind::Break(_) | Kind::End(_) | Kind::Loop | Kind::Text { .. })
}

/// The shape of every primitive step: what it takes, returns and writes.
proof fn operated(p: Plain, i: usize, q: Plain, w: Seq<u64>, r: Words)
    requires p.operate(i) == Turn::Go(q), top(p.x, takes(i) as nat) == Some((w, r)),
    ensures q.id == p.id && q.pc == (p.pc + 1) as usize && q.l == p.l && q.rest == p.rest && q.depth == p.depth,
        writes(i) ==> w[0] < p.h.len() && w[0] > 0 && q.h == p.h.update(w[0] as int, q.h[w[0] as int]) && q.x == r,
        i == 12 || i == 19 ==> q.h == p.h.push(q.h.last()) && q.x == Words::Put(p.h.len() as u64, Box::new(r)),
        !writes(i) && i != 12 && i != 19 ==> q.h == p.h,
        yields(i) ==> (q.x matches Words::Put(v, z) && *z == r),
        !yields(i) ==> q.x == r,
{
    reveal_with_fuel(top, 5);
}

impl Fence {
    proof fn call_kept(self, fs: Seq<Function>, bytes: Seq<u8>, ps: Seq<Plan>, low: u64, p: Plain, q: Plain,
        c: usize)
        requires self.guards(fs, ps, low), self.keeps(fs, ps, p), p.turn(fs, bytes) == Turn::Go(q), !self.ended(p),
            fs[p.id as int].code@[p.pc as int].kind == Kind::Call(c),
        ensures self.keeps(fs, ps, q),
    {
        assert(passes(fs, ps, low, p.id as int, p.pc as int));
        let m = seen(ps, p.id as int, p.pc as int)->Some_0;
        let e = seen(ps, c as int, 0)->Some_0;
        let n = fs[c as int].args as nat;
        assert(ps[c as int].at@.len() == fs[c as int].code@.len());
        self.handed(p.x, m.x, n);
        let a = top(p.x, n)->Some_0.0;
        assert forall |j: int| 0 <= j < e.l.len() && #[trigger] e.l[j] implies self.free(q.l[j]) by {
            if j < n { assert(m.x.skip(m.x.len() - n)[j]); }
        }
        assert(self.waits(fs, ps, q.rest, c, q.depth));
    }

    /// A return either leaves the call under study or resumes its caller.
    proof fn back_kept(self, fs: Seq<Function>, bytes: Seq<u8>, ps: Seq<Plan>, low: u64, p: Plain, q: Plain)
        requires self.guards(fs, ps, low), self.keeps(fs, ps, p), p.turn(fs, bytes) == Turn::Go(q), !self.ended(p),
            leaving(fs[p.id as int].code@[p.pc as int].kind),
        ensures q.depth < self.depth || self.keeps(fs, ps, q),
    {
        assert(passes(fs, ps, low, p.id as int, p.pc as int));
        let m = seen(ps, p.id as int, p.pc as int)->Some_0;
        let (v, _) = self.popped(p.x, m.x);
        if p.depth > self.depth {
            if let Frames::Above { id, pc, x, l, rest } = p.rest {
                assert(passes(fs, ps, low, id as int, pc as int));
                let w = seen(ps, id as int, pc as int)->Some_0;
                let t = w.x.len() - fs[p.id as int].args;
                let gives = ps[p.id as int].gives;
                self.pushed(v, x, w.x.take(t), gives);
                assert(ps[id as int].at@.len() == fs[id as int].code@.len());
                self.arrives(fs, ps, q, Note { x: w.x.take(t).push(gives), ..w });
            }
        }
    }

    pub(super) proof fn step_kept(self, fs: Seq<Function>, bytes: Seq<u8>, ps: Seq<Plan>, low: u64, p: Plain,
        q: Plain)
        requires self.guards(fs, ps, low), self.keeps(fs, ps, p), p.turn(fs, bytes) == Turn::Go(q), !self.ended(p),
            q.h.len() <= u64::MAX,
        ensures q.depth < self.depth || self.keeps(fs, ps, q),
    {
        match fs[p.id as int].code@[p.pc as int].kind {
            Kind::Local(_) => self.local_kept(fs, bytes, ps, low, p, q),
            Kind::Op(_) => self.primitive_kept(fs, bytes, ps, low, p, q),
            Kind::Call(c) => self.call_kept(fs, bytes, ps, low, p, q, c),
            Kind::Return | Kind::Finish => self.back_kept(fs, bytes, ps, low, p, q),
            _ => self.control_kept(fs, bytes, ps, low, p, q),
        }
    }

    /// Callees have smaller numbers, so only the call itself runs its code.
    pub(super) proof fn own_frame(self, fs: Seq<Function>, ps: Seq<Plan>, rest: Frames, child: usize, depth: int)
        requires self.waits(fs, ps, rest, child, depth), depth > self.depth,
        ensures child < self.id,
        decreases rest,
    {
        if let Frames::Above { id, rest, .. } = rest {
            if depth - 1 > self.depth { self.own_frame(fs, ps, *rest, id, depth - 1); }
        }
    }

    /// Any number of steps, as long as the call has neither returned nor ended.
    pub(super) proof fn run_kept(self, fs: Seq<Function>, bytes: Seq<u8>, ps: Seq<Plan>, low: u64, p: Plain,
        q: Plain, n: nat)
        requires self.guards(fs, ps, low), self.keeps(fs, ps, p), p.run(fs, bytes, n) == Turn::Go(q),
            stays(fs, bytes, p, n, self.depth, self.id, self.stop), q.h.len() <= u64::MAX,
        ensures self.keeps(fs, ps, q),
        decreases n,
    {
        if n > 0 {
            let r = p.turn(fs, bytes)->Go_0;
            heap_grows(fs, bytes, r, q, (n - 1) as nat);
            self.step_kept(fs, bytes, ps, low, p, r);
            self.run_kept(fs, bytes, ps, low, r, q, (n - 1) as nat);
        }
    }
}

/// None of the first n steps returns below this depth or starts from this
/// instruction.
pub open spec fn stays(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, n: nat, depth: int, id: usize, stop: int)
    -> bool
    decreases n,
{
    p.depth >= depth && (n > 0 ==> !(p.id == id && p.pc == stop) && match p.turn(fs, bytes) {
        Turn::Go(q) => stays(fs, bytes, q, (n - 1) as nat, depth, id, stop),
        _ => true,
    })
}

pub(super) proof fn join_stays(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, mid: Plain,
    before: nat, after: nat, depth: int, id: usize)
    requires p.run(fs, bytes, before) == Turn::Go(mid),
        stays(fs, bytes, p, before, depth, id, -1),
        stays(fs, bytes, mid, after, depth, id, -1),
    ensures stays(fs, bytes, p, before + after, depth, id, -1),
    decreases before,
{
    reveal_with_fuel(Plain::run, 2);
    reveal_with_fuel(stays, 2);
    if before > 0 {
        let next = p.turn(fs, bytes)->Go_0;
        join_stays(fs, bytes, next, mid, (before - 1) as nat, after, depth, id);
    }
}

// Replace one suspended caller in a proof of the run. The machine stops
// at Finish in that caller because it has no suspended frame of its own.
pub(super) open spec fn stopping_parent(rest: Frames, nested: nat, id: usize, stop: usize) -> Frames
    decreases nested,
{
    if nested == 0 {
        Frames::Above { id, pc: (stop - 1) as usize, x: Words::Empty, l: Seq::empty(),
            rest: Box::new(Frames::Bottom) }
    } else if let Frames::Above { id: caller, pc, x, l, rest } = rest {
        Frames::Above { id: caller, pc, x, l,
            rest: Box::new(stopping_parent(*rest, (nested-1) as nat, id, stop)) }
    } else {
        rest
    }
}

spec fn saved_parent(rest: Frames, nested: nat) -> Frames
    decreases nested,
{
    if nested == 0 { rest }
    else if let Frames::Above { rest, .. } = rest { saved_parent(*rest, (nested - 1) as nat) }
    else { Frames::Bottom }
}

spec fn frame_at_depth(p: Plain, depth: int) -> usize {
    if p.depth == depth { p.id }
    else {
        match saved_parent(p.rest, (p.depth - depth - 1) as nat) {
            Frames::Above { id, .. } => id,
            Frames::Bottom => 0,
        }
    }
}

#[verifier::spinoff_prover]
proof fn matching_step(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, stop: usize,
    depth: int, step: Plain) -> (q: Plain)
    requires p.depth >= depth, p.depth > depth || !leaving(at(fs, p, 0)),
        (Plain { rest: stopping_parent(p.rest, (p.depth - depth) as nat, id, stop), ..p })
            .turn(fs, bytes) == Turn::Go(step),
    ensures p.turn(fs, bytes) == Turn::Go(q), q.depth >= depth,
        step == (Plain { rest: stopping_parent(q.rest, (q.depth - depth) as nat, id, stop), ..q }),
        saved_parent(q.rest, (q.depth - depth) as nat) == saved_parent(p.rest, (p.depth - depth) as nat),
        frame_at_depth(q, depth) == frame_at_depth(p, depth),
{
    let nested = (p.depth - depth) as nat;
    let fenced = Plain { rest: stopping_parent(p.rest, nested, id, stop), ..p };
    let q = p.turn(fs, bytes)->Go_0;
    match at(fs, p, 0) {
        Kind::Return | Kind::Finish => {
            assert(nested > 0);
            assert(p.rest is Above) by {
                reveal_with_fuel(stopping_parent, 2);
                if p.rest is Bottom { assert(fenced.turn(fs, bytes) == Turn::Stuck); }
            }
            assert(p.turn(fs, bytes) == Turn::Go(q) && q.depth == p.depth - 1);
            assert(step == (Plain { rest: stopping_parent(q.rest, (nested - 1) as nat, id, stop), ..q })) by {
                reveal_with_fuel(stopping_parent, 2);
            }
            reveal_with_fuel(saved_parent, 2);
        },
        Kind::Call(_) => {
            assert(p.turn(fs, bytes) == Turn::Go(q) && q.depth == p.depth + 1);
            assert(step == (Plain { rest: stopping_parent(q.rest, nested + 1, id, stop), ..q })) by {
                reveal_with_fuel(stopping_parent, 2);
            }
            reveal_with_fuel(saved_parent, 2);
        },
        _ => {
            assert(p.turn(fs, bytes) == Turn::Go(q) && q.id == p.id && q.depth == p.depth && q.rest == p.rest);
            assert(step == (Plain { rest: fenced.rest, ..q }));
        },
    }
    q
}

// A prefix that reaches the cut with that caller cannot have left the frame.
// Calls push above the replaced caller, and only a return can read it.
#[verifier::spinoff_prover]
pub(super) proof fn prefix_stays_with_stopping_parent(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, id: usize, depth: int,
    stop: usize, n: nat, cut: Plain)
    requires p.depth >= depth, cut.depth >= depth, stop > 0, fs[id as int].code@[stop as int].kind == Kind::Finish,
        (Plain { rest: stopping_parent(p.rest, (p.depth-depth) as nat, id, stop), ..p })
            .run(fs, bytes, n) == Turn::Go(cut),
    ensures stays(fs, bytes, p, n, depth, id, -1),
    decreases n,
{
    reveal_with_fuel(stays, 2);
    if n == 0 { return; }
    let nested = (p.depth-depth) as nat;
    let fenced = Plain { rest: stopping_parent(p.rest, nested, id, stop), ..p };
    let step = fenced.turn(fs, bytes)->Go_0;
    let remaining = (n-1) as nat;
    assert(fenced.turn(fs, bytes) == Turn::Go(step)
        && step.run(fs, bytes, remaining) == Turn::Go(cut)) by {
        reveal_with_fuel(Plain::run, 2);
    }
    let kind = at(fs, p, 0);
    if nested == 0 && (kind is Return || kind is Finish) {
        assert(step.id == id && step.pc == stop && step.rest == Frames::Bottom
            && step.depth == depth-1);
        if remaining == 0 {
            assert(step == cut);
        } else {
            assert(step.turn(fs, bytes) == Turn::Stuck);
            assert(step.run(fs, bytes, remaining) == Turn::Stuck) by {
                reveal_with_fuel(Plain::run, 2);
            }
        }
        assert(false);
        return;
    }
    let q = matching_step(fs, bytes, p, id, stop, depth, step);
    prefix_stays_with_stopping_parent(fs, bytes, q, id, depth, stop, remaining, cut);
}

/// Lift a returning run to its real saved caller. The resumed shadow caller
/// can take no steps, so the original frame's return occurs at the last step.
/// Before that return, replacing the saved caller preserves the inputs to spills.
#[verifier::spinoff_prover]
proof fn lift_return(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, depth: int, id: usize,
    stop: usize, n: nat, end: Plain) -> (out: (Plain, Plain))
    requires p.depth >= depth, n > 0, stop > 0, fs[id as int].code@[stop as int].kind == Kind::Finish,
        saved_parent(p.rest, (p.depth - depth) as nat) is Above,
        end.depth == depth - 1, end.id == id, end.pc == stop, end.rest is Bottom, end.x is Put,
        (Plain { rest: stopping_parent(p.rest, (p.depth - depth) as nat, id, stop), ..p })
            .run(fs, bytes, n) == Turn::Go(end),
    ensures ({
        let (cut, returned) = out;
        let saved = saved_parent(p.rest, (p.depth - depth) as nat);
        let root = Plain { rest: saved, depth, h: end.h, used: end.used, ..p };
        let shadow = Plain { rest: stopping_parent(p.rest, (p.depth - depth) as nat, id, stop), ..p };
        &&& stays(fs, bytes, p, (n - 1) as nat, depth, id, -1)
        &&& p.run(fs, bytes, (n - 1) as nat) == Turn::Go(cut)
        &&& p.run(fs, bytes, n) == Turn::Go(returned)
        &&& cut.id == frame_at_depth(p, depth) && cut.depth == depth && leaving(at(fs, cut, 0))
        &&& shadow.run(fs, bytes, (n - 1) as nat)
            == Turn::Go(Plain { rest: stopping_parent(cut.rest, 0, id, stop), ..cut })
        &&& cut.turn(fs, bytes) == Turn::Go(returned)
        &&& returned == super::helper_progress::leaves(root, end.x->Put_0, end.paid)
        &&& (shadow.safe(fs, bytes, n) ==> p.safe(fs, bytes, n))
    }),
    decreases n,
{
    let nested = (p.depth - depth) as nat;
    let shadow = Plain { rest: stopping_parent(p.rest, nested, id, stop), ..p };
    let step = shadow.turn(fs, bytes)->Go_0;
    let rest = (n - 1) as nat;
    assert(shadow.turn(fs, bytes) == Turn::Go(step) && step.run(fs, bytes, rest) == Turn::Go(end)) by {
        reveal_with_fuel(Plain::run, 2);
    }

    if nested == 0 && leaving(at(fs, p, 0)) {
        assert(step.id == id && step.pc == stop && step.rest is Bottom && step.depth == depth - 1);
        if rest > 0 {
            assert(step.turn(fs, bytes) == Turn::Stuck);
            assert(step.run(fs, bytes, rest) == Turn::Stuck) by { reveal_with_fuel(Plain::run, 2); }
            assert(false);
        }
        assert(rest == 0 && step == end);
        assert(p.rest is Above && p.x is Put);
        let q = p.turn(fs, bytes)->Go_0;
        assert(p.turn(fs, bytes) == Turn::Go(q));
        assert(p.safe(fs, bytes, n)) by { reveal_with_fuel(Plain::safe, 2); }
        reveal_with_fuel(stays, 2);
        reveal_with_fuel(Plain::run, 2);
        return (p, q);
    }

    let q = matching_step(fs, bytes, p, id, stop, depth, step);
    assert(rest > 0) by {
        if rest == 0 { assert(step == end); }
    }
    let out = lift_return(fs, bytes, q, depth, id, stop, rest, end);
    assert(shadow.safe(fs, bytes, n) ==> p.safe(fs, bytes, n)) by {
        if shadow.safe(fs, bytes, n) {
            reveal_with_fuel(Plain::safe, 2);
            assert(spills(fs, p) == spills(fs, shadow));
            assert(step.safe(fs, bytes, rest));
            assert(q.safe(fs, bytes, rest));
        }
    };
    reveal_with_fuel(stays, 2);
    reveal_with_fuel(Plain::run, 2);
    out
}

pub(super) proof fn first_return_from_shadow(fs: Seq<Function>, bytes: Seq<u8>, p: Plain,
    stop: usize, n: nat, end: Plain) -> (out: (Plain, Plain))
    requires n > 0, p.rest is Above, stop > 0, fs[p.id as int].code@[stop as int].kind == Kind::Finish,
        (Plain { rest: stopping_parent(p.rest, 0, p.id, stop), ..p }).run(fs, bytes, n) == Turn::Go(end),
        end.depth == p.depth - 1, end.id == p.id, end.pc == stop, end.rest is Bottom, end.x is Put,
        end.h == p.h, end.used == p.used,
    ensures ({
        let (cut, returned) = out;
        let shadow = Plain { rest: stopping_parent(p.rest, 0, p.id, stop), ..p };
        &&& stays(fs, bytes, p, (n - 1) as nat, p.depth, p.id, -1)
        &&& p.run(fs, bytes, (n - 1) as nat) == Turn::Go(cut) && p.run(fs, bytes, n) == Turn::Go(returned)
        &&& cut.id == p.id && cut.depth == p.depth && leaving(at(fs, cut, 0))
        &&& shadow.run(fs, bytes, (n - 1) as nat)
            == Turn::Go(Plain { rest: stopping_parent(cut.rest, 0, p.id, stop), ..cut })
        &&& cut.turn(fs, bytes) == Turn::Go(returned)
        &&& returned == super::helper_progress::leaves(p, end.x->Put_0, end.paid)
        &&& (shadow.safe(fs, bytes, n) ==> p.safe(fs, bytes, n))
    }),
{
    lift_return(fs, bytes, p, p.depth, p.id, stop, n, end)
}

proof fn heap_grows(fs: Seq<Function>, bytes: Seq<u8>, p: Plain, q: Plain, n: nat)
    requires p.run(fs, bytes, n) == Turn::Go(q),
    ensures p.h.len() <= q.h.len(),
    decreases n,
{
    if n > 0 {
        let r = p.turn(fs, bytes)->Go_0;
        assert(p.h.len() <= r.h.len());
        heap_grows(fs, bytes, r, q, (n - 1) as nat);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn read(m: Marks) -> Note { Note { l: m.l@, x: m.x@ } }

/// The plan covers a call of top whose arguments carry at least these marks.
pub open spec fn opens(fs: Seq<Function>, ps: Seq<Plan>, top: int, args: Seq<bool>) -> bool {
    match seen(ps, top, 0) { Some(e) => entering(fs[top], args, e), None => false }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires n <= v@.len(), ensures r@ == v@.take(n as int)))]
fn part(v: &[bool], n: usize) -> Vec<bool> {
    let mut r = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n <= v@.len(), r@ == v@.take(i as int),
        decreases n - i,
    ))]
    while i < n {
        r.push(v[i]);
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(r@, v@.take(i as int))); }
    }
    r
}

/// Every mark of b, moved up by t, stands in a as well.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires t <= a@.len(),
    ensures ok == (b@.len() >= a@.len() - t
        && forall |j: int| 0 <= j < a@.len() - t && #[trigger] b@[j] ==> a@[t + j]),
))]
fn within_marks(b: &[bool], a: &[bool], t: usize) -> bool {
    let all = a.len();
    let n = all - t;
    if b.len() < n { return false; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n <= b@.len(), n + t == a@.len() <= usize::MAX,
            forall |j: int| 0 <= j < i && #[trigger] b@[j] ==> a@[t + j],
        decreases n - i,
    ))]
    while i < n {
        if b[i] && !a[t + i] { return false; }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == takes(i)))]
fn taken(i: usize) -> usize {
    match i { 12 | 27 => 0, 13 | 22 | 23 => 1, 15 | 19 => 3, 25 | 26 => 4, _ => 2 }
}

/// The executable form of after.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires fs@.len() == ps@.len(),
    ensures r matches Some(a) ==> after(fs@, ps@, low, gives, k, read(*m)) == Some(read(a)),
))]
fn marks_after(fs: &[Function], ps: &[Plan], low: u64, gives: bool, k: Kind, m: &Marks) -> Option<Marks> {
    let n = m.x.len();
    let mut l = part(&m.l, m.l.len());
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(l@, m.l@)); assert(ext_equal(m.x@.take(n as int), m.x@)); }
    let x = match k {
        Kind::Local(Local::Push(v)) => { let mut x = part(&m.x, n); x.push(v < low); x },
        Kind::Local(Local::Get(i)) => {
            if i >= m.l.len() { return None; }
            let mut x = part(&m.x, n);
            x.push(m.l[i]);
            x
        },
        Kind::Local(Local::Set(i)) => {
            if i >= m.l.len() || n == 0 { return None; }
            l[i] = m.x[n - 1];
            part(&m.x, n - 1)
        },
        Kind::Text { .. } => { let mut x = part(&m.x, n); x.push(true); x },
        Kind::Op(i) => {
            let t = taken(i);
            if n < t { return None; }
            if matches!(i, 15 | 16 | 17 | 18 | 21) && !m.x[n - t] { return None; }
            let mut x = part(&m.x, n - t);
            if !matches!(i, 15 | 16 | 17 | 18 | 21 | 22 | 23 | 24) { x.push(i == 12 || i == 19); }
            x
        },
        Kind::Call(c) => {
            if c >= fs.len() || ps[c].at.len() == 0 { return None; }
            let f = &fs[c];
            let e = match &ps[c].at[0] { Some(e) => e, None => return None };
            if n < f.args || f.args > f.slots || e.x.len() != 0 || e.l.len() != f.slots { return None; }
            if !within_marks(&e.l, &m.x, n - f.args) { return None; }
            #[cfg(verus_keep_ghost)]
            proof! {
                let t = n - f.args;
                assert forall |j: int| 0 <= j < f.args && #[trigger] e.l@[j] implies m.x@.skip(t)[j] by {}
                assert(entering(fs@[c as int], m.x@.skip(t), read(*e)));
            }
            let mut x = part(&m.x, n - f.args);
            x.push(ps[c].gives);
            x
        },
        Kind::If(_) => { if n == 0 { return None; } part(&m.x, n - 1) },
        Kind::Return | Kind::Finish => {
            if n == 0 || gives && !m.x[n - 1] { return None; }
            part(&m.x, n)
        },
        _ => part(&m.x, n),
    };
    Some(Marks { l, x })
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires id < ps@.len(),
    ensures ok ==> relies(seen(ps@, id as int, pc as int), read(*a)),
))]
fn check_next(ps: &[Plan], id: usize, pc: usize, a: &Marks) -> bool {
    if pc >= ps[id].at.len() { return false; }
    match &ps[id].at[pc] {
        Some(b) => b.l.len() == a.l.len() && b.x.len() == a.x.len()
            && within_marks(&b.l, &a.l, 0) && within_marks(&b.x, &a.x, 0),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires fs@.len() == ps@.len(), id < fs@.len(), pc < fs@[id as int].code@.len(),
        ps@[id as int].at@.len() == fs@[id as int].code@.len(),
    ensures ok ==> passes(fs@, ps@, low, id as int, pc as int),
))]
fn check_step(fs: &[Function], ps: &[Plan], low: u64, id: usize, pc: usize) -> bool {
    let k = fs[id].code[pc].kind;
    let m = match &ps[id].at[pc] { Some(m) => m, None => return true };
    let a = match marks_after(fs, ps, low, ps[id].gives, k, m) { Some(a) => a, None => return false };
    match k {
        Kind::If(to) => pc < usize::MAX && check_next(ps, id, pc + 1, &a) && check_next(ps, id, to, &a),
        Kind::Else(to) | Kind::Break(to) | Kind::End(Some(to)) => check_next(ps, id, to, &a),
        Kind::Return | Kind::Finish => true,
        _ => pc < usize::MAX && check_next(ps, id, pc + 1, &a),
    }
}

/// Check a plan against the code, whoever wrote the plan.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> fenced(fs@, ps@, low, top as int, stop as int)))]
pub fn check_plan(fs: &[Function], ps: &[Plan], low: u64, top: usize, stop: usize) -> bool {
    if ps.len() != fs.len() || top >= fs.len() || stop >= fs[top].code.len() { return false; }
    if matches!(fs[top].code[stop].kind, Kind::Call(_)) { return false; }
    let mut id = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant id <= fs@.len() == ps@.len(),
            forall |i: int| 0 <= i < id ==> (#[trigger] ps@[i]).at@.len() == fs@[i].code@.len(),
            forall |i: int, pc: int| 0 <= i < id && 0 <= pc < fs@[i].code@.len()
                && !(i == top && pc == stop) ==> #[trigger] passes(fs@, ps@, low, i, pc),
        decreases fs@.len() - id,
    ))]
    while id < fs.len() {
        let n = fs[id].code.len();
        if ps[id].at.len() != n { return false; }
        let mut pc = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant id < fs@.len() == ps@.len(), pc <= n == fs@[id as int].code@.len(),
                ps@[id as int].at@.len() == n,
                forall |j: int| 0 <= j < pc && !(id == top && j == stop)
                    ==> #[trigger] passes(fs@, ps@, low, id as int, j),
            decreases n - pc,
        ))]
        while pc < n {
            if !(id == top && pc == stop) && !check_step(fs, ps, low, id, pc) { return false; }
            pc += 1;
        }
        id += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> unset(*f, slot as int)))]
pub fn check_unset(f: &Function, slot: usize) -> bool {
    let mut pc = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pc <= f.code@.len(), forall |j: int| 0 <= j < pc ==> match (#[trigger] f.code@[j]).kind {
            Kind::Local(Local::Set(i)) => i != slot,
            _ => true,
        },
        decreases f.code@.len() - pc,
    ))]
    while pc < f.code.len() {
        if let Kind::Local(Local::Set(i)) = f.code[pc].kind {
            if i == slot { return false; }
        }
        pc += 1;
    }
    true
}

/// Keep only the marks that both ways to an instruction have.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures final(at)@.len() == old(at)@.len()))]
fn meet(at: &mut Vec<Option<Marks>>, pc: usize, a: &Marks) -> bool {
    if pc >= at.len() { return false; }
    let mut l = part(&a.l, a.l.len());
    let mut x = part(&a.x, a.x.len());
    let changed = match &at[pc] {
        Some(b) => {
            let p = common(&mut l, &b.l);
            let q = common(&mut x, &b.x);
            p || q
        },
        None => true,
    };
    if changed { at[pc] = Some(Marks { l, x }); }
    changed
}

/// Drop the marks of a that b lacks. True when b had one that a lacks.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures final(a)@.len() == old(a)@.len()))]
fn common(a: &mut Vec<bool>, b: &[bool]) -> bool {
    let n = a.len();
    let mut lost = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n == a@.len() == old(a)@.len(),
        decreases n - i,
    ))]
    while i < n && i < b.len() {
        if b[i] && !a[i] { lost = true; }
        if !b[i] { a[i] = false; }
        i += 1;
    }
    lost
}

/// The arguments of a call as the first marks of the function it enters.
/// The other locals start at zero, which names no buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(e) ==> entering(*f, args@, read(e)),
))]
fn entry_marks(f: &Function, args: &[bool]) -> Option<Marks> {
    let n = args.len();
    if f.args != n || f.args > f.slots { return None; }
    let mut l = part(args, n);
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(l@, args@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n == args@.len() <= l@.len() <= f.slots,
            forall |j: int| 0 <= j < n ==> #[trigger] l@[j] == args@[j],
        decreases f.slots - l@.len(),
    ))]
    while l.len() < f.slots { l.push(true); }
    Some(Marks { l, x: Vec::new() })
}

/// Pass the marks of one instruction on. True when the plan changed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires fs@.len() == old(ps)@.len(), id < fs@.len(), pc < fs@[id as int].code@.len(),
    ensures final(ps)@.len() == old(ps)@.len(),
))]
fn spread(fs: &[Function], ps: &mut Vec<Plan>, low: u64, id: usize, pc: usize) -> bool {
    if pc >= ps[id].at.len() { return false; }
    let k = fs[id].code[pc].kind;
    let m = match &ps[id].at[pc] {
        Some(m) => Marks { l: part(&m.l, m.l.len()), x: part(&m.x, m.x.len()) },
        None => return false,
    };
    let n = m.x.len();
    let mut changed = false;
    if let Kind::Call(c) = k {
        if c >= id || n < fs[c].args { return false; }
        let mut args = Vec::new();
        let mut i = n - fs[c].args;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n == m.x@.len(), decreases n - i))]
        while i < n { args.push(m.x[i]); i += 1; }
        if let Some(e) = entry_marks(&fs[c], &args) { changed = meet(&mut ps[c].at, 0, &e); }
    }
    if matches!(k, Kind::Return | Kind::Finish) {
        if n > 0 && !m.x[n - 1] && ps[id].gives {
            ps[id].gives = false;
            return true;
        }
        return false;
    }
    let a = match marks_after(fs, ps, low, false, k, &m) { Some(a) => a, None => return changed };
    let next = if pc < usize::MAX { pc + 1 } else { pc };
    let (one, two) = match k {
        Kind::If(to) => (next, to),
        Kind::Else(to) | Kind::Break(to) | Kind::End(Some(to)) => (to, to),
        _ => (next, next),
    };
    let p = meet(&mut ps[id].at, one, &a);
    let q = meet(&mut ps[id].at, two, &a);
    changed || p || q
}

/// A plan with every mark that the code cannot justify.
#[cfg_attr(verus_keep_ghost, verus_spec(ps => ensures ps@.len() == fs@.len()))]
fn blank(fs: &[Function]) -> Vec<Plan> {
    let mut ps: Vec<Plan> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ps@.len() <= fs@.len(), decreases fs@.len() - ps@.len(),
    ))]
    while ps.len() < fs.len() {
        let n = fs[ps.len()].code.len();
        let mut at = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant at@.len() <= n, decreases n - at@.len()))]
        while at.len() < n { at.push(None); }
        ps.push(Plan { at, gives: true });
    }
    ps
}

/// Find the marks for a call of top with these arguments, up to stop. The
/// search is a convenience: only check_plan decides, so a poor one can only refuse.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(ps) ==> fenced(fs@, ps@, low, top as int, stop as int)
        && opens(fs@, ps@, top as int, args@),
))]
pub fn fence_plan(fs: &[Function], top: usize, stop: usize, args: &[bool], low: u64) -> Option<Vec<Plan>> {
    let count = fs.len();
    if top >= count { return None; }
    let first = match entry_marks(&fs[top], args) { Some(e) => e, None => return None };
    let mut ps = blank(fs);
    meet(&mut ps[top].at, 0, &first);
    let mut left = 64;
    let mut changed = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ps@.len() == fs@.len(), top < count == fs@.len(),
        decreases left,
    ))]
    while changed && left > 0 {
        changed = false;
        left -= 1;
        let mut id = top + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant ps@.len() == fs@.len(), id <= fs@.len(),
            decreases id,
        ))]
        while id > 0 {
            id -= 1;
            let n = fs[id].code.len();
            let mut pc = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant ps@.len() == fs@.len(), id < fs@.len(), n == fs@[id as int].code@.len(),
                decreases n - pc,
            ))]
            while pc < n {
                if !(id == top && pc == stop) && spread(fs, &mut ps, low, id, pc) { changed = true; }
                pc += 1;
            }
        }
    }
    if ps[top].at.len() == 0 { return None; }
    let opened = match &ps[top].at[0] {
        Some(e) => e.x.len() == 0 && e.l.len() == first.l.len() && within_marks(&e.l, &first.l, 0),
        None => false,
    };
    if opened && check_plan(fs, &ps, low, top, stop) { Some(ps) } else { None }
}

#[cfg(verus_keep_ghost)]
verus! {
/// The host makes five buffers before main starts, two of them for the
/// output of render. Everything from here on belongs to the program.
pub open spec fn first_own() -> u64 { 6 }

/// The arguments of render for one part, where ordered holds no operand.
pub open spec fn part_pc() -> usize { 261 }

pub open spec fn names_plan(fs: Seq<Function>, ps: Seq<Plan>, ordered: usize) -> bool {
    &&& fenced(fs, ps, first_own(), ordered as int, part_pc() as int)
    &&& opens(fs, ps, ordered as int, seq![false, false, true])
    &&& seen(ps, ordered as int, part_pc() as int) matches Some(m) && m.x.len() == 0
}

/// Until its first part is complete, ordered may write to its third argument
/// and to what it makes itself. After that it also cuts buffers whose numbers
/// it reads from its list of parts, which marks do not follow.
/// It never assigns the local that holds the table of names.
pub open spec fn names_fenced(fs: Seq<Function>, ordered: usize) -> bool {
    &&& ordered < fs.len() && unset(fs[ordered as int], 1)
    &&& exists |ps: Seq<Plan>| #[trigger] names_plan(fs, ps, ordered)
}
}

/// Establish names_fenced on the decoded functions.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==> names_fenced(fs@, ordered)))]
pub fn check_names_fence(fs: &[Function], ordered: usize) -> bool {
    if ordered >= fs.len() || !check_unset(&fs[ordered], 1) { return false; }
    let args = [false, false, true];
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(args@, seq![false, false, true])); }
    let ps = match fence_plan(fs, ordered, 261, &args, 6) { Some(ps) => ps, None => return false };
    if ps[ordered].at.len() <= 261 { return false; }
    let flat = match &ps[ordered].at[261] { Some(m) => m.x.len() == 0, None => false };
    #[cfg(verus_keep_ghost)]
    proof! { if flat { assert(names_plan(fs@, ps@, ordered)); } }
    flat
}
