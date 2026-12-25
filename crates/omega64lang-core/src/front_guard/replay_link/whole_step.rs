// The plain step for every instruction of every checked program. Each
// outcome that the replay contracts allow is the plain next state, the
// end of the root function, or the one hazard that the plain state names.
use crate::audit_rules::{drop_row, mode_row, numeric_row, raw_rows, save_row};
use crate::procedure::{buffer_kind, byte_cells, byte_values, can_invoke, data_cost, ARTIFACT_LIMIT,
    BufferResult, NODES_NAME, RUST_NAME};

verus! {
/// Why no next state exists. Each entry is a fact about the state before
/// the instruction. If several hold, the first one in this order is named.
pub enum Hazard {
    /// The ticks left are fewer than the price.
    Fuel,
    /// Division or remainder by zero.
    Divisor,
    /// A literal outside the program text.
    Text,
    /// A word used as a handle does not name a buffer.
    Handle,
    /// An offset, a cut or a slice beyond the end of its buffer.
    Range,
    /// No handle is left for a new buffer.
    Handles,
    /// The rule of the replay heap refuses the cells of this write.
    Cells,
    /// The program itself reports this word.
    Fail(u64),
    /// The host refuses the name or the contents of a file.
    Save,
    /// A call from a frame at depth 128.
    Depth,
    /// The shape of the code does not fit the state. No run gets here.
    Shape,
}

/// The parser's plain state together with the files saved so far.
pub struct Whole { pub p: Plain, pub files: ReplayFiles }

pub enum Step { Go(Whole), Done, Stop(Hazard) }

/// The operand below i others.
pub open spec fn nth(x: Words, i: nat) -> u64
    decreases i,
{
    match x {
        Words::Put(v, r) => if i == 0 { v } else { nth(*r, (i-1) as nat) },
        Words::Empty => 0,
    }
}

pub open spec fn below(x: Words) -> Words {
    match x { Words::Put(_, r) => *r, Words::Empty => x }
}

/// Ticks of an instruction that completes.
pub open spec fn price(fs: Seq<Function>, k: Kind) -> int {
    match k {
        Kind::Local(_) | Kind::Text { .. } | Kind::Loop | Kind::If(_) => 1,
        Kind::Op(n) => if n <= 11 || n == 14 || n == 15 || n == 20 { 4 }
            else if n == 12 || n == 22 || n == 23 || n == 27 { 2 }
            else if n == 19 { 5 } else if n == 25 || n == 26 { 6 } else { 3 },
        Kind::Call(c) => fs[c as int].args as int,
        _ => 0,
    }
}

/// The files after a save, if the host accepts it.
pub open spec fn publish(h: Seq<Seq<u64>>, files: ReplayFiles, name: u64, data: u64) -> Option<ReplayFiles> {
    let n = h[name as int];
    let d = h[data as int];
    let nodes = byte_values(n) == NODES_NAME@;
    if byte_cells(n) && byte_cells(d) && d.len() <= ARTIFACT_LIMIT
        && (nodes || byte_values(n) == RUST_NAME@) && files.at(nodes) is None {
        Some(if nodes { ReplayFiles { nodes: Some(byte_values(d)), ..files } }
            else { ReplayFiles { rust: Some(byte_values(d)), ..files } })
    } else { None }
}

impl Whole {
    pub open spec fn kind(self, fs: Seq<Function>) -> Kind { fs[self.p.id as int].code@[self.p.pc as int].kind }

    /// A write of this many cells, perhaps into a new buffer.
    pub open spec fn room(self, cells: int, new: bool) -> Option<Hazard> {
        if new && self.p.h.len() > 2_000_000 { Some(Hazard::Handles) }
        else if self.p.used + cells > 32_000_000 { Some(Hazard::Cells) }
        else { None }
    }

    pub open spec fn operand(self, i: nat) -> u64 { nth(self.p.x, i) }

    /// Length of the buffer that an operand names.
    pub open spec fn len(self, i: nat) -> int { self.p.h[self.operand(i) as int].len() as int }

    pub open spec fn named(self, i: nat) -> bool { held(self.p.h, self.operand(i)) }

    /// Cells of a decimal, read off the parser layer's own step.
    pub open spec fn printed(self) -> int {
        match self.p.two(21, self.operand(1), self.operand(0), self.p.x) {
            Turn::Go(q) => q.used - self.p.used,
            _ => 0,
        }
    }

    pub open spec fn op_hazard(self, n: usize) -> Option<Hazard> {
        match n {
            3 | 4 => if self.operand(0) == 0 { Some(Hazard::Divisor) } else { None },
            12 => self.room(0, true),
            13 => if !self.named(0) { Some(Hazard::Handle) } else { None },
            14 => if !self.named(1) { Some(Hazard::Handle) }
                else if self.operand(0) >= self.len(1) { Some(Hazard::Range) } else { None },
            15 => if !self.named(2) { Some(Hazard::Handle) }
                else if self.operand(1) >= self.len(2) { Some(Hazard::Range) } else { None },
            16 => if !self.named(1) { Some(Hazard::Handle) } else { self.room(1, false) },
            17 => if !self.named(0) || !self.named(1) { Some(Hazard::Handle) }
                else { self.room(self.len(0), false) },
            18 => if !self.named(1) { Some(Hazard::Handle) }
                else if self.operand(0) > self.len(1) { Some(Hazard::Range) } else { None },
            19 => if !self.named(2) { Some(Hazard::Handle) }
                else if self.operand(1) + self.operand(0) > self.len(2) { Some(Hazard::Range) }
                else { self.room(self.operand(0) as int, true) },
            20 => if !self.named(0) || !self.named(1) { Some(Hazard::Handle) } else { None },
            21 => if !self.named(1) { Some(Hazard::Handle) }
                else { self.room(self.printed(), false) },
            23 => Some(Hazard::Fail(self.operand(0))),
            24 => if !self.named(0) || !self.named(1) { Some(Hazard::Handle) }
                else if publish(self.p.h, self.files, self.operand(1), self.operand(0)) is None { Some(Hazard::Save) }
                else { None },
            _ => None,
        }
    }

    pub open spec fn hazard(self, fs: Seq<Function>, bytes: Seq<u8>, total: int) -> Option<Hazard> {
        let k = self.kind(fs);
        if self.p.paid + price(fs, k) > total { Some(Hazard::Fuel) } else {
            match k {
                Kind::Op(n) => self.op_hazard(n),
                Kind::Text { start, end } => if !(start <= end <= bytes.len()) { Some(Hazard::Text) }
                    else { self.room(end - start, true) },
                Kind::Call(_) => if self.p.depth >= 128 { Some(Hazard::Depth) } else { None },
                _ => None,
            }
        }
    }

    /// The three operations that the parser does not use come first. All
    /// others are the parser's own plain step.
    pub open spec fn next(self, fs: Seq<Function>, bytes: Seq<u8>) -> Step {
        let p = self.p;
        let old = match self.kind(fs) {
            Kind::Op(18) => p.wrote(p.h.update(self.operand(1) as int,
                p.h[self.operand(1) as int].take(self.operand(0) as int)), 0, below(below(p.x)), 3),
            Kind::Op(24) => p.then(below(below(p.x)), 3),
            Kind::Op(27) => p.give(REPLAY_MODE, p.x, 2),
            _ => p.turn(fs, bytes),
        };
        let files = if self.kind(fs) == Kind::Op(24) {
            publish(p.h, self.files, self.operand(1), self.operand(0)).unwrap()
        } else { self.files };
        match old { Turn::Go(q) => Step::Go(Whole { p: q, files }), _ => Step::Stop(Hazard::Shape) }
    }

    pub open spec fn step(self, fs: Seq<Function>, bytes: Seq<u8>, total: int) -> Step {
        match self.hazard(fs, bytes, total) {
            Some(why) => Step::Stop(why),
            None => if (self.kind(fs) is Return || self.kind(fs) is Finish) && self.p.rest is Bottom { Step::Done }
                else { self.next(fs, bytes) },
        }
    }
}

/// Each frame has as many slots as its function declares.
pub(super) open spec fn slotted(fs: Seq<Function>, m: Machine) -> bool {
    &&& m.b.slots.len() == fs[m.id as int].slots
    &&& forall |i: int| 0 <= i < m.callers.len() ==>
        (#[trigger] m.callers[i]).slots.len() == fs[m.callers[i].id as int].slots
}

/// More than the instructions of any function.
pub open spec fn width(fs: Seq<Function>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { width(fs, (n-1) as nat) + fs[n-1].code@.len() }
}

/// One step at a depth outweighs all steps in deeper frames that cost
/// nothing. k is the number of frames that still fit.
pub open spec fn weight(b: nat, k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { b * weight(b, (k-1) as nat) }
}

/// Instructions ahead in one function. A loop head costs a tick, so a jump
/// back to it counts as progress.
pub open spec fn offset(fs: Seq<Function>, id: usize, pc: usize) -> nat {
    let code = fs[id as int].code@;
    if code[pc as int].kind is Loop || pc >= code.len() { 0 } else { (code.len() - pc) as nat }
}

pub open spec fn waiting(fs: Seq<Function>, rest: Frames, depth: int) -> nat
    decreases rest,
{
    match rest {
        Frames::Bottom => 0,
        Frames::Above { id, pc, rest, .. } => {
            let n = fs[id as int].code@.len();
            let more = if pc < n { (n - pc - 1) as nat } else { 0 };
            more * weight(width(fs, fs.len()), (128 - depth) as nat) + waiting(fs, *rest, depth - 1)
        },
    }
}

/// Steps ahead that may cost nothing.
pub open spec fn ahead(fs: Seq<Function>, p: Plain) -> nat {
    offset(fs, p.id, p.pc) * weight(width(fs, fs.len()), (128 - p.depth) as nat)
        + waiting(fs, p.rest, p.depth - 1)
}

/// Every step pays a tick or leaves fewer steps ahead.
pub open spec fn closer(fs: Seq<Function>, q: Plain, p: Plain) -> bool {
    q.paid > p.paid || q.paid == p.paid && ahead(fs, q) < ahead(fs, p)
}

proof fn nths(x: Words, s: Seq<ReplayWord>, base: int, n: int, i: nat)
    requires stands(x, s, base, n), i < n - base, n <= s.len(), 0 <= base,
    ensures nth(x, i) == s[n - 1 - i].value, x is Put, stands(below(x), s, base, n - 1),
    decreases i,
{
    if i > 0 { nths(below(x), s, base, n - 1, (i-1) as nat); }
}

proof fn tops(x: Words, k: nat, s: Seq<ReplayWord>, base: int, n: int)
    requires stands(x, s, base, n), k <= n - base, n <= s.len(), 0 <= base,
    ensures top(x, k) is Some,
    decreases k,
{
    if k > 0 { tops(below(x), (k-1) as nat, s, base, n - 1); }
}

/// The checked height covers the operands of the instruction.
proof fn supplied_height(fs: Seq<Function>, total: int, m: Machine, p: Plain)
    requires poised(fs, total, m, p),
    ensures ({
        let k = kind_at(fs, p);
        let n = m.b.vm.stack.len() - m.b.vm.frame.base;
        &&& PRIMITIVES@.len() == 28 && n <= 128
        &&& match k {
            Kind::Op(i) => i < 28 && PRIMITIVES@[i as int].1 <= n,
            Kind::Local(Local::Set(_)) => n >= 1,
            Kind::Call(c) => c < p.id && fs[c as int].args <= n,
            Kind::If(_) | Kind::Return | Kind::Finish => n == 1,
            _ => true,
        }
    }),
{
    drop_row();
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, p.id as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, p.id as int, p.pc as int));
    crate::procedure::arrived_height(fs, PRIMITIVES@, p.id as int, point(m.b.vm));
}

/// The four words that an instruction can read from the top of the stack.
proof fn seen(fs: Seq<Function>, total: int, m: Machine, w: Whole, k: nat)
    requires poised(fs, total, m, w.p), k <= m.b.vm.stack.len() - m.b.vm.frame.base, k <= 4,
    ensures
        k > 0 ==> w.operand(0) == m.b.vm.stack[m.b.vm.stack.len() - 1].value,
        k > 1 ==> w.operand(1) == m.b.vm.stack[m.b.vm.stack.len() - 2].value,
        k > 2 ==> w.operand(2) == m.b.vm.stack[m.b.vm.stack.len() - 3].value,
        k > 3 ==> w.operand(3) == m.b.vm.stack[m.b.vm.stack.len() - 4].value,
{
    let s = m.b.vm.stack;
    let b = m.b.vm.frame.base as int;
    if k > 0 { nths(w.p.x, s, b, s.len() as int, 0); }
    if k > 1 { nths(w.p.x, s, b, s.len() as int, 1); }
    if k > 2 { nths(w.p.x, s, b, s.len() as int, 2); }
    if k > 3 { nths(w.p.x, s, b, s.len() as int, 3); }
}
}

verus! {
/// Without a hazard the plain step of the parser layer is defined and its
/// totals are inside the limits.
proof fn legal(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, w: Whole)
    requires poised(fs, total, m, w.p), m.b.slots.len() == fs[m.id as int].slots,
        w.hazard(fs, bytes, total) is None,
    ensures match w.kind(fs) {
            Kind::Op(18 | 24 | 27) => true,
            Kind::Return | Kind::Finish => w.p.rest is Bottom || w.p.turn(fs, bytes) is Go,
            _ => w.p.turn(fs, bytes) is Go,
        },
        w.p.turn(fs, bytes) is Go ==> within(total, w.p.turn(fs, bytes)->Go_0),
{
    let k = w.kind(fs);
    let s = m.b.vm.stack;
    let base = m.b.vm.frame.base as int;
    supplied_height(fs, total, m, w.p);
    sized(fs, total, m, w.p);
    crate::audit_rules::buffer_rows();
    raw_rows();
    reveal_with_fuel(stands, 5);
    reveal_with_fuel(nth, 4);
    match k {
        Kind::Op(n) => {
            if n <= 11 { numeric_row(n); }
            else if n == 22 { drop_row(); }
        },
        Kind::Call(c) => { tops(w.p.x, fs[c as int].args as nat, s, base, s.len() as int); },
        Kind::Local(op) => {
            assert(crate::procedure::valid_function(fs, PRIMITIVES@, w.p.id as int));
            assert(crate::procedure::valid_row(fs, PRIMITIVES@, w.p.id as int, w.p.pc as int));
            assert(crate::control::local_slot_ok(op, w.p.l.len()));
            assert(w.p.turn(fs, bytes) is Go);
        },
        _ => {},
    }
}

/// A buffer operation is refused when the plain state names a hazard.
proof fn buffer_refused(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    w: Whole, op: Operation)
    requires poised(fs, total, m, w.p), buffer_kind(w.kind(fs)), w.hazard(fs, bytes, total) is Some,
        m.b.applied(w.kind(fs), REPLAY_MODE, bytes, n.b, op),
    ensures !op.completed(), !(op is Fail),
{
    let kind = w.kind(fs);
    crate::audit_rules::buffer_rows();
    crate::buffer_rules::replay_limits();
    buffer_arity(kind);
    supplied_height(fs, total, m, w.p);
    let s = m.b.vm.stack;
    let len = s.len() as int;
    let h = m.b.heap;
    let told = match op { Operation::Buffer(q) => q, _ => Ok(()) };
    assert(op == Operation::Buffer(told));
    let (k, give, ticks) = data_cost(kind, PRIMITIVES@).unwrap();
    seen(fs, total, m, w, k);
    if can_invoke(kind, PRIMITIVES@, h.words().len() as usize, m.b.vm.frame.base, s, m.b.vm.fuel) {
        let r = choose |v: BufferResult| #[trigger] buffer_completion(kind, bytes, &h, &n.b.heap,
            s, n.b.vm.stack, m.b.vm.fuel, n.b.vm.fuel, v, told);
        let args = s.subrange(len - k, len);
        assert forall |i: int| 0 <= i < k implies #[trigger] args[i] == s[len - k + i] by {}
        if w.hazard(fs, bytes, total) != Some(Hazard::Fuel) {
            match kind {
                Kind::Text { start, end } => {},
                Kind::Op(i) => if i != 12 {
                    assert(args[0] == s[len - k]);
                    if k > 1 { assert(args[1] == s[len - k + 1]); }
                    if k > 2 { assert(args[2] == s[len - k + 2]); }
                    let a = args[0].value;
                    if held(w.p.h, a) { assert(h.words()[a as int]@ == w.p.h[a as int]); }
                    if i == 17 && held(w.p.h, args[1].value) {
                        assert(h.words()[args[1].value as int]@ == w.p.h[args[1].value as int]);
                    }
                },
                _ => {},
            }
            assert(r is Err);
        }
    }
}

/// So is any other data instruction.
proof fn data_refused(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    w: Whole, out: Answer)
    requires poised(fs, total, m, w.p), PRIMITIVES@[23].1 == 1, w.files == m.b.files, host(fs, bytes, m, n, out),
        matches!(w.kind(fs), Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)),
        w.hazard(fs, bytes, total) is Some,
    ensures match w.hazard(fs, bytes, total).unwrap() {
        Hazard::Fail(v) => out is Failed && out->Failed_0.value == v,
        _ => out == Answer::Stopped,
    },
{
    let (op, r) = data_entry(fs, bytes, total, m, n, w.p, out);
    let s = m.b.vm.stack;
    let len = s.len() as int;
    supplied_height(fs, total, m, w.p);
    match w.kind(fs) {
        Kind::Text { .. } => buffer_refused(fs, bytes, total, m, n, w, op),
        Kind::Op(i) => {
            if i <= 11 {
                numeric_row(i);
                seen(fs, total, m, w, 2);
                let told = match op { Operation::Numeric(q) => q, _ => (Ok(()), None) };
                assert(op == Operation::Numeric(told));
                if can_invoke(Kind::Op(i), PRIMITIVES@, 0, m.b.vm.frame.base, s, m.b.vm.fuel) {
                    let c = choose |c: Receipt| #[trigger] crate::procedure::numeric_completion(i, &m.b.segment,
                        &n.b.segment, s, n.b.vm.stack, m.b.vm.fuel, n.b.vm.fuel, c, told);
                    assert(sourced(&m.b.segment, s[len-2]) && sourced(&m.b.segment, s[len-1]));
                    if w.hazard(fs, bytes, total) == Some(Hazard::Divisor) {
                        assert(!expansion::defined(operands(i, s)));
                    }
                    assert(!op.completed());
                }
            } else if i <= 21 {
                buffer_refused(fs, bytes, total, m, n, w, op);
            } else if i == 25 || i == 26 {
                raw_rows();
                let told = match op { Operation::Raw(q) => q, _ => (Ok(()), None) };
                assert(op == Operation::Raw(told));
                assert(!op.completed());
            } else if i == 24 {
                save_row();
                crate::buffer_rules::replay_limits();
                seen(fs, total, m, w, 2);
                let told = match op { Operation::Save(q) => q, _ => Ok(()) };
                assert(op == Operation::Save(told));
                if told is Ok { let _ = saved(fs, total, m, n, w); }
            } else if i == 23 {
                seen(fs, total, m, w, 1);
                let told = match op { Operation::Fail(f) => f, _ => crate::procedure::DataFault::Frame };
                assert(op == Operation::Fail(told));
            } else {
                drop_row();
                mode_row();
                assert(op is Intrinsic && !op.completed());
            }
        },
        _ => { assert(op is Intrinsic && !op.completed()); },
    }
}
}

verus! {
/// A completed save published the bytes that the plain state names.
proof fn saved(fs: Seq<Function>, total: int, m: Machine, n: Machine, w: Whole)
    -> (files: ReplayFiles)
    requires poised(fs, total, m, w.p), w.files == m.b.files, w.kind(fs) == Kind::Op(24),
        crate::procedure::save_commit(&m.b.heap, m.b.vm.frame.base, m.b.vm.stack, m.b.vm.fuel,
            ARTIFACT_LIMIT, m.b.files, n.b.vm.stack, n.b.vm.fuel, n.b.files, Ok(())),
    ensures m.b.vm.fuel >= 3, w.named(0), w.named(1), files == n.b.files,
        publish(w.p.h, w.files, w.operand(1), w.operand(0)) == Some(files),
        n.b.vm.stack == m.b.vm.stack.take(m.b.vm.stack.len() - 2), n.b.vm.fuel + 3 == m.b.vm.fuel,
{
    save_row();
    crate::buffer_rules::replay_limits();
    supplied_height(fs, total, m, w.p);
    seen(fs, total, m, w, 2);
    let s = m.b.vm.stack;
    let f = choose |f: crate::procedure::SavedFile| #[trigger] crate::procedure::save_transition(&m.b.heap,
        m.b.vm.frame.base, s, m.b.vm.fuel, ARTIFACT_LIMIT, m.b.files.present(), n.b.vm.stack,
        n.b.vm.fuel, Ok(f)) && m.b.files.at(f.nodes).is_none() && n.b.files == m.b.files.insert(f);
    let name = s[s.len()-2].value;
    let data = s[s.len()-1].value;
    let plan = crate::procedure::save_plan(&m.b.heap, name, data, ARTIFACT_LIMIT, m.b.files.present());
    assert(plan == Ok::<(bool, Seq<u8>), crate::procedure::DataFault<crate::procedure::SaveFault>>((f.nodes, f.bytes@)));
    assert(m.b.heap.words()[name as int]@ == w.p.h[name as int]);
    assert(m.b.heap.words()[data as int]@ == w.p.h[data as int]);
    n.b.files
}

/// The host accepts every save that the plain state accepts.
proof fn save_accepted(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    w: Whole, op: Operation)
    requires poised(fs, total, m, w.p), w.files == m.b.files, w.kind(fs) == Kind::Op(24),
        w.hazard(fs, bytes, total) is None, m.b.applied(Kind::Op(24), REPLAY_MODE, bytes, n.b, op),
    ensures op == Operation::Save(Ok(())),
{
    save_row();
    crate::buffer_rules::replay_limits();
    supplied_height(fs, total, m, w.p);
    seen(fs, total, m, w, 2);
    let s = m.b.vm.stack;
    let name = s[s.len()-2].value;
    let data = s[s.len()-1].value;
    assert(m.b.heap.words()[name as int]@ == w.p.h[name as int]);
    assert(m.b.heap.words()[data as int]@ == w.p.h[data as int]);
    let told = match op { Operation::Save(q) => q, _ => Ok(()) };
    assert(op == Operation::Save(told));
    let h = m.b.heap;
    assert(held(w.p.h, name) && held(w.p.h, data));
    assert(publish(w.p.h, w.files, name, data) is Some);
    let plan = crate::procedure::save_plan(&h, name, data, ARTIFACT_LIMIT, m.b.files.present());
    assert(plan is Ok);
    match told {
        Ok(u) => { assert(u == ()); },
        Err(e) => {
            assert(plan == Err::<(bool, Seq<u8>), crate::procedure::DataFault<crate::procedure::SaveFault>>(e));
            assert(false);
        },
    }
}

/// The three operations added here agree with their plain step.
proof fn added_mirrored(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    w: Whole, v: Whole, out: Answer)
    requires poised(fs, total, m, w.p), w.files == m.b.files, host(fs, bytes, m, n, out),
        matches!(w.kind(fs), Kind::Op(18 | 24 | 27)), w.hazard(fs, bytes, total) is None,
        w.next(fs, bytes) == Step::Go(v),
    ensures out == Answer::Moved, agrees(fs, total, n, v.p), v.files == n.b.files,
{
    let p = w.p;
    let q = v.p;
    let (op, r) = data_entry(fs, bytes, total, m, n, p, out);
    let s = m.b.vm.stack;
    let len = s.len() as int;
    let kind = w.kind(fs);
    supplied_height(fs, total, m, p);
    reveal_with_fuel(stands, 3);
    match kind {
        Kind::Op(18) => {
            crate::audit_rules::buffer_rows();
            crate::buffer_rules::replay_limits();
            buffer_arity(kind);
            seen(fs, total, m, w, 2);
            let told = match op { Operation::Buffer(q) => q, _ => Ok(()) };
            assert(op == Operation::Buffer(told));
            assert(can_invoke(kind, PRIMITIVES@, m.b.heap.words().len() as usize,
                m.b.vm.frame.base, s, m.b.vm.fuel));
            let r1 = choose |v: BufferResult| #[trigger] buffer_completion(kind, bytes, &m.b.heap, &n.b.heap,
                s, n.b.vm.stack, m.b.vm.fuel, n.b.vm.fuel, v, told);
            let args = s.subrange(len - 2, len);
            assert(args[0] == s[len-2] && args[1] == s[len-1]);
            assert(m.b.heap.words()[args[0].value as int]@ == p.h[args[0].value as int]);
            let c = m.b.heap.words()[args[0].value as int];
            assert(c.len() == c@.len());
            assert(r1 is Ok);
            landed(fs, total, m, n, p, q, 2, below(below(p.x)), None, op, r);
        },
        Kind::Op(24) => {
            save_accepted(fs, bytes, total, m, n, w, op);
            save_row();
            let files = saved(fs, total, m, n, w);
            landed(fs, total, m, n, p, q, 2, below(below(p.x)), None, op, r);
        },
        _ => {
            mode_row();
            assert(op is Intrinsic && op.completed());
            assert(s.take(len) =~= s);
            landed(fs, total, m, n, p, q, 0, p.x, Some(arg(REPLAY_MODE)), op, r);
        },
    }
}

/// Only a save changes the files. No step changes the number of slots.
proof fn quiet(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine, w: Whole)
    requires host(fs, bytes, m, n, Answer::Moved), poised(fs, total, m, w.p),
        m.b.slots.len() == fs[m.id as int].slots,
        forall |i: int| 0 <= i < m.callers.len() ==>
            (#[trigger] m.callers[i]).slots.len() == fs[m.callers[i].id as int].slots,
    ensures w.kind(fs) != Kind::Op(24) ==> n.b.files == m.b.files,
        n.b.slots.len() == fs[n.id as int].slots,
        forall |i: int| 0 <= i < n.callers.len() ==>
            (#[trigger] n.callers[i]).slots.len() == fs[n.callers[i].id as int].slots,
{
    if let Kind::Call(c) = w.kind(fs) {
        supplied_height(fs, total, m, w.p);
        assert(crate::procedure::valid_function(fs, PRIMITIVES@, c as int));
    }
}
}

verus! {
proof fn wide(fs: Seq<Function>, n: nat, i: int)
    requires 0 <= i < n <= fs.len(),
    ensures fs[i].code@.len() < width(fs, n), 1 <= width(fs, (n-1) as nat),
    decreases n,
{
    assert(width(fs, 0) == 1);
    assert(width(fs, n) == width(fs, (n-1) as nat) + fs[n-1].code@.len());
    if n > 1 { wide(fs, (n-1) as nat, if i < n - 1 { i } else { 0 }); }
}

proof fn heavy(b: nat, k: nat)
    requires b >= 1,
    ensures weight(b, k) >= 1,
    decreases k,
{
    if k > 0 {
        heavy(b, (k-1) as nat);
        let u = weight(b, (k-1) as nat);
        assert(b * u >= 1) by(nonlinear_arith) requires b >= 1, u >= 1;
    }
}

/// Each move pays or comes nearer to the end.
proof fn nearer(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine, w: Whole, v: Whole)
    requires poised(fs, total, m, w.p), agrees(fs, total, n, v.p),
        w.next(fs, bytes) == Step::Go(v), w.hazard(fs, bytes, total) is None,
    ensures closer(fs, v.p, w.p),
{
    let p = w.p;
    let q = v.p;
    let b = width(fs, fs.len());
    let u = weight(b, (128 - p.depth) as nat);
    let x = offset(fs, p.id, p.pc);
    let y = offset(fs, q.id, q.pc);
    supplied_height(fs, total, m, p);
    wide(fs, fs.len(), p.id as int);
    wide(fs, fs.len(), q.id as int);
    heavy(b, (128 - p.depth) as nat);
    if q.paid == p.paid {
        match w.kind(fs) {
            Kind::Call(c) => {
                let t = weight(b, (128 - q.depth) as nat);
                assert(u == b * t);
                heavy(b, (128 - q.depth) as nat);
                assert(y * t + (x - 1) * u < x * u) by(nonlinear_arith)
                    requires u == b * t, y < b, t >= 1, x >= 1;
            },
            Kind::Return | Kind::Finish => {
                let t = weight(b, (128 - q.depth) as nat);
                assert(t == b * u);
                if let Frames::Above { id, pc, rest, .. } = p.rest {
                    let c = fs[id as int].code@.len();
                    let more = (c - pc - 1) as nat;
                    assert(q.id == id && q.pc == pc + 1 && q.rest == *rest);
                    assert(pc < c);
                    assert(waiting(fs, p.rest, p.depth - 1) == more * t + waiting(fs, *rest, p.depth - 2));
                    assert(y * t < x * u + more * t) by(nonlinear_arith) requires y <= more, x >= 1, u >= 1, t >= 0;
                }
            },
            _ => {
                assert(crate::procedure::valid_function(fs, PRIMITIVES@, p.id as int));
                assert(crate::procedure::valid_row(fs, PRIMITIVES@, p.id as int, p.pc as int));
                assert(y * u < x * u) by(nonlinear_arith) requires y < x, u >= 1;
            },
        }
    }
}

/// The return of the root function leaves the state as it is.
proof fn ended(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine, w: Whole, out: Answer)
    requires poised(fs, total, m, w.p), host(fs, bytes, m, n, out),
        w.kind(fs) is Return || w.kind(fs) is Finish, w.p.rest is Bottom,
    ensures out == Answer::Returned, n.b.vm == m.b.vm, n.b.files == m.b.files, n.b.heap == m.b.heap,
{
    let kind = w.kind(fs);
    let len = fs[m.id as int].code@.len() as usize;
    let (mid, r) = choose |mid: DataBoundary, r: DispatchStatus| #[trigger] controlled(kind, len, m.b, mid, r)
        && if r.0 == Ok::<_, SealFault>(ReplayProgress::Returned) && m.callers.len() > 0 {
            resumed(fs, m.callers, mid, n, out)
        } else {
            n == (Machine { b: mid, ..m }) && out == answer(r, mid.vm)
        };
    dispatch_step(fs, PRIMITIVES@, m.id as int, m.b.vm, m.b.vm, mid.vm, r.0);
}

/// Control and calls stop for want of fuel or depth only.
proof fn control_refused(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    w: Whole, out: Answer)
    requires poised(fs, total, m, w.p), host(fs, bytes, m, n, out), w.hazard(fs, bytes, total) is Some,
        !matches!(w.kind(fs), Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)),
    ensures out == Answer::Stopped, !(w.hazard(fs, bytes, total) == Some(Hazard::Shape)),
        !(w.hazard(fs, bytes, total).unwrap() is Fail),
{
    let kind = w.kind(fs);
    supplied_height(fs, total, m, w.p);
    if let Kind::Call(c) = kind {
        assert(crate::procedure::valid_function(fs, PRIMITIVES@, c as int));
    } else {
        let len = fs[m.id as int].code@.len() as usize;
        let (mid, r) = choose |mid: DataBoundary, r: DispatchStatus| #[trigger] controlled(kind, len, m.b, mid, r)
            && if r.0 == Ok::<_, SealFault>(ReplayProgress::Returned) && m.callers.len() > 0 {
                resumed(fs, m.callers, mid, n, out)
            } else {
                n == (Machine { b: mid, ..m }) && out == answer(r, mid.vm)
            };
        dispatch_step(fs, PRIMITIVES@, m.id as int, m.b.vm, m.b.vm, mid.vm, r.0);
    }
}

/// Step totality. Whatever outcome the contracts allow, it is the one that
/// the plain step names. No recorded run and no success is a premise.
pub(super) proof fn step_total(fs: Seq<Function>, bytes: Seq<u8>, total: int, m: Machine, n: Machine,
    w: Whole, out: Answer)
    requires poised(fs, total, m, w.p), w.files == m.b.files, PRIMITIVES@[23].1 == 1, slotted(fs, m),
        host(fs, bytes, m, n, out),
    ensures match w.step(fs, bytes, total) {
        Step::Go(v) => out == Answer::Moved && poised(fs, total, n, v.p) && v.files == n.b.files
            && slotted(fs, n) && closer(fs, v.p, w.p) && v.p.paid <= total,
        Step::Done => out == Answer::Returned && n.b.vm == m.b.vm && n.b.files == w.files
            && n.b.heap == m.b.heap,
        Step::Stop(Hazard::Fail(v)) => out is Failed && out->Failed_0.value == v,
        Step::Stop(why) => out == Answer::Stopped && !(why is Shape),
    },
{
    let kind = w.kind(fs);
    if w.hazard(fs, bytes, total) is Some {
        if matches!(kind, Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)) {
            data_refused(fs, bytes, total, m, n, w, out);
        } else {
            control_refused(fs, bytes, total, m, n, w, out);
        }
    } else if (kind is Return || kind is Finish) && w.p.rest is Bottom {
        ended(fs, bytes, total, m, n, w, out);
    } else {
        legal(fs, bytes, total, m, w);
        let v = match w.next(fs, bytes) { Step::Go(v) => v, _ => w };
        assert(w.next(fs, bytes) == Step::Go(v));
        if matches!(kind, Kind::Op(18 | 24 | 27)) {
            added_mirrored(fs, bytes, total, m, n, w, v, out);
        } else {
            mirrored(fs, bytes, total, m, n, w.p, v.p, out);
        }
        quiet(fs, bytes, total, m, n, w);
        nearer(fs, bytes, total, m, n, w, v);
    }
}

/// No endless run of allowed moves exists, for any program and any fuel.
/// By step_total each run is therefore over at the return of the root
/// function or at a named hazard.
pub(super) proof fn every_run_ends(fs: Seq<Function>, bytes: Seq<u8>, total: int, run: spec_fn(nat) -> Machine,
    i: nat, w: Whole)
    requires poised(fs, total, run(i), w.p), w.files == run(i).b.files, PRIMITIVES@[23].1 == 1,
        slotted(fs, run(i)),
        forall |j: nat, k: nat| k == j + 1 ==> #[trigger] host(fs, bytes, run(j), run(k), Answer::Moved),
    ensures false,
    decreases (total - w.p.paid) as nat, ahead(fs, w.p),
{
    assert(host(fs, bytes, run(i), run(i + 1), Answer::Moved));
    step_total(fs, bytes, total, run(i), run(i + 1), w, Answer::Moved);
    if let Step::Go(v) = w.step(fs, bytes, total) { every_run_ends(fs, bytes, total, run, i + 1, v); }
}

/// A checked branch goes forward and a checked call names an earlier
/// function. The bound on the number of steps rests on both.
pub(super) proof fn no_way_back(fs: Seq<Function>, total: int, m: Machine, w: Whole)
    requires poised(fs, total, m, w.p),
    ensures match w.kind(fs) {
        Kind::If(to) => w.p.pc < to < fs[w.p.id as int].code@.len(),
        Kind::Call(c) => c < w.p.id,
        _ => true,
    },
{
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, w.p.id as int));
    assert(crate::procedure::valid_row(fs, PRIMITIVES@, w.p.id as int, w.p.pc as int));
}
}

verus! {
/// The plain state of a machine that has just entered the root function.
pub(super) open spec fn opening(m: Machine, h: Seq<Seq<u64>>, used: int) -> Whole {
    Whole {
        p: Plain {
            id: m.id, pc: 0, x: Words::Empty, l: Seq::new(m.b.slots.len(), |i: int| m.b.slots[i].value),
            rest: Frames::Bottom, depth: 1,
            h, used, paid: 0,
        },
        files: m.b.files,
    }
}

/// The state that begin_replay builds is a sound start.
proof fn opened(fs: Seq<Function>, m: Machine, h: Seq<Seq<u64>>)
    requires valid_program(fs, PRIMITIVES@), PRIMITIVES@[23].1 == 1,
        forall |i: int| 0 <= i < fs.len() ==> #[trigger] fs[i].code@.len() <= usize::MAX,
        m.id < fs.len(), m.callers.len() == 0, m.b.vm.stack.len() == 0,
        m.b.vm.frame == (ReplayFrame { pc: 0, base: 0, depth: 1 }),
        m.b.slots.len() == fs[m.id as int].slots,
        forall |i: int| 0 <= i < m.b.slots.len() ==> #[trigger] m.b.slots[i] == (ReplayWord { value: 0, origin: None }),
        m.b.segment.shaped(), m.b.segment.number() == 0, m.b.segment.nodes().len() == 0, m.b.heap.valid(),
        h.len() == m.b.heap.words().len(), forall |i: int| 0 <= i < h.len() ==> #[trigger] m.b.heap.words()[i]@ == h[i],
    ensures poised(fs, m.b.vm.fuel as int, m, opening(m, h, m.b.heap.used() as int).p), slotted(fs, m),
{
    assert(crate::procedure::valid_function(fs, PRIMITIVES@, m.id as int));
    crate::procedure::destination_arrived(fs, PRIMITIVES@, m.id as int, point(m.b.vm));
}

/// The real entries, called from the real start until they stop. It ends
/// for each checked program, each text and each budget.
fn run_program(fs: &[Function], bytes: &[u8], budget: usize) -> (out: Option<Answer>)
    ensures match out {
        Some(Answer::Returned | Answer::Stopped | Answer::Failed(_)) => true,
        Some(Answer::Moved) => false,
        None => true,
    },
{
    if PRIMITIVES[23].1 != 1 { return None; }
    let begun = match crate::procedure::begin_replay(fs, bytes, budget) { Ok(s) => s, Err(_) => return None };
    let crate::procedure::ReplayStart { id, frame, slots, stack, heap, segment, files, fuel } = begun;
    assert(crate::procedure::valid_function(fs@, PRIMITIVES@, id as int));
    let mut heap = heap;
    let mut segment = segment;
    let mut files = files;
    let mut stack = stack;
    let mut fuel = fuel;
    let mut active = Active { id, frame, slots: first(&slots, fs[id].slots),
        at: Ghost(ReplayState { frame, stack: stack@, fuel }) };
    let mut callers: Vec<Active> = Vec::new();
    let ghost m = machine(active, callers@, stack@, fuel, heap, segment, files.view());
    let ghost total = fuel as int;
    let ghost h = Seq::new(heap.words().len(), |i: int| heap.words()[i]@);
    let ghost mut w = opening(m, h, heap.used() as int);
    proof { opened(fs@, m, h); }
    loop
        invariant heap.valid(), segment.shaped(), valid_program(fs@, PRIMITIVES@), rested(fs@, callers@),
            poised(fs@, total, machine(active, callers@, stack@, fuel, heap, segment, files.view()), w.p),
            slotted(fs@, machine(active, callers@, stack@, fuel, heap, segment, files.view())),
            w.files == files.view(), PRIMITIVES@[23].1 == 1,
        decreases (total - w.p.paid) as nat, ahead(fs@, w.p),
    {
        let ghost m = machine(active, callers@, stack@, fuel, heap, segment, files.view());
        let out = round(fs, bytes, &mut heap, &mut segment, &mut files, &mut active, &mut callers, &mut stack, &mut fuel);
        let ghost n = machine(active, callers@, stack@, fuel, heap, segment, files.view());
        proof {
            step_total(fs@, bytes@, total, m, n, w, out);
            if let Step::Go(v) = w.step(fs@, bytes@, total) { w = v; }
        }
        match out { Answer::Moved => {}, _ => { return Some(out); } }
    }
}

/// Both machines represent the same ordinary state. Each one keeps its
/// own segment, operand origins, and the fuel left in suspended frames.
pub(super) open spec fn reflects(fs: Seq<Function>, total: int, m: Machine, w: Whole) -> bool {
    poised(fs, total, m, w.p) && slotted(fs, m) && m.b.files == w.files
}

/// Increasing the budget preserves all completed instructions. The second
/// execution need only offer the host's next outcome after each of its moves.
/// A shortage in the first run does not constrain what follows in the second.
#[verifier::spinoff_prover]
pub(super) proof fn lift_prefix(fs: Seq<Function>, bytes: Seq<u8>, low: int, high: int,
    a: spec_fn(int) -> Machine, b: spec_fn(int) -> Machine, result: spec_fn(int) -> Answer,
    start: Whole, n: nat) -> (w: Whole)
    requires
        low <= high, PRIMITIVES@[23].1 == 1,
        reflects(fs, low, a(0), start), reflects(fs, high, b(0), start),
        forall |i: int| 0 <= i < n ==> #[trigger] host(fs, bytes, a(i), a(i+1), Answer::Moved),
        forall |i: int| 0 <= i < n && (i == 0 || result(i-1) == Answer::Moved)
            ==> #[trigger] host(fs, bytes, b(i), b(i+1), result(i)),
    ensures
        reflects(fs, low, a(n as int), w), reflects(fs, high, b(n as int), w),
        b(n as int).b.vm.fuel == a(n as int).b.vm.fuel + (high - low),
        forall |i: int| 0 <= i < n ==> #[trigger] result(i) == Answer::Moved,
        w.step(fs, bytes, low) != Step::Stop(Hazard::Fuel)
            ==> w.step(fs, bytes, high) == w.step(fs, bytes, low),
    decreases n,
{
    if n == 0 {
        start
    } else {
        let i = n - 1;
        let v = lift_prefix(fs, bytes, low, high, a, b, result, start, i as nat);
        assert(host(fs, bytes, a(i), a(i+1), Answer::Moved));
        step_total(fs, bytes, low, a(i), a(i+1), v, Answer::Moved);
        assert(v.step(fs, bytes, low) is Go);
        if i > 0 { assert(result(i-1) == Answer::Moved); }
        assert(host(fs, bytes, b(i), b(i+1), result(i)));
        step_total(fs, bytes, high, b(i), b(i+1), v, result(i));
        assert(result(i) == Answer::Moved);
        assert forall |j: int| 0 <= j < n implies #[trigger] result(j) == Answer::Moved by {
            if j != i { assert(j < i); }
        }
        match v.step(fs, bytes, low) {
            Step::Go(next) => next,
            _ => { assert(false); v },
        }
    }
}
}
