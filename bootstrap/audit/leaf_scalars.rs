//! The nine selector functions without a loop. Each one runs in the
//! production program through the proved driver. The expected values are
//! counted column by column here and do not come from the proof. The steps
//! and ticks are the exact numbers in front_guard/leaf_scalars.rs.

use crate::{meter::COMPILER, source};
use omega64lang_core::control::Local;
use omega64lang_core::front_guard::{check_leaves, drive_replay, DriveFault, Leaves, ReplayObserver};
use omega64lang_core::procedure::{
    begin_replay, DispatchStatus, FinishFault, Function, Instruction, Kind, Operation,
};

const FUEL: usize = 100_000;

/// Words with empty, full, sparse and dense halves.
pub(super) const WORDS: [u64; 12] = [
    0, 1, 2, 3, 6, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, 0xaaaa_aaaa_aaaa_aaaa,
    0x5555_5555_5555_5555, 0x8000_0000_0000_0001, 0x0123_4567_89ab_cdef, u64::MAX,
];

pub(super) fn program() -> Vec<Function> { source::parse(COMPILER.as_bytes()).unwrap() }

fn leaves(program: &[Function]) -> Leaves {
    let id = |name: &str| program.iter()
        .position(|f| source::function_name(COMPILER.as_bytes(), f).unwrap() == name).unwrap();
    Leaves {
        neg: id("not"), between: id("between"), bit: id("sel_bit"), kind: id("sel_column_kind"),
        swap: id("sel_transpose_swap"), factor: id("factor_slots"), used: id("div_used"),
        trial: id("trial_slots"), rise: id("increments"), ones: id("clock_ones"), tail: id("clock_tail"),
    }
}

#[derive(Default)]
pub(super) struct Count { pub(super) steps: usize }

impl ReplayObserver for Count {
    fn instruction(&mut self, _: &Instruction, _: usize, _: usize) { self.steps += 1; }
    fn data(&mut self, _: &Operation, _: usize) {}
    fn control(&mut self, _: &DispatchStatus, _: usize) {}
    fn moved(&mut self, _: usize, _: usize) {}
    fn finishing(&mut self) {}
}

/// The production functions up to id, called from a main that pushes the
/// arguments. The result is the value, the steps and the ticks of the call.
struct Bench { program: Vec<Function>, args: usize }

impl Bench {
    fn new(id: usize) -> Self {
        let mut program = program();
        program.truncate(id + 1);
        let args = program[id].args;
        let mut code: Vec<_> = (0..args)
            .map(|i| Instruction { pos: 0, depth: i, kind: Kind::Local(Local::Push(0)) }).collect();
        code.push(Instruction { pos: 0, depth: args, kind: Kind::Call(id) });
        code.push(Instruction { pos: 0, depth: 1, kind: Kind::Finish });
        program.push(Function { pos: 0, args: 0, slots: 0, code });
        Bench { program, args }
    }

    fn call(&mut self, args: &[u64]) -> (u64, usize, usize) {
        assert_eq!(args.len(), self.args);
        for (ins, &word) in self.program.last_mut().unwrap().code.iter_mut().zip(args) {
            ins.kind = Kind::Local(Local::Push(word));
        }
        let mut root = begin_replay(&self.program, b"text", FUEL).unwrap();
        let before = root.heap.counters();
        let mut count = Count::default();
        match drive_replay(&self.program, b"text", FUEL, &mut root, &mut count) {
            // The driver reports a result other than zero after the run.
            Ok(_) | Err(DriveFault::Finish(FinishFault::Nonzero(_))) => {}
            Err(_) => panic!("the call must return"),
        }
        assert_eq!(root.heap.counters(), before);
        assert_eq!(root.heap.buffers().len(), 4);
        assert_eq!(root.stack.len(), 1);
        (root.stack[0].value, count.steps - args.len() - 1, FUEL - 3 - root.fuel - args.len())
    }
}

fn digit(word: u64, column: usize) -> usize { (word >> column & 1) as usize }

/// A different instruction in the place of kind: a negated condition, a
/// wrong local, constant or target, or another operation.
pub(super) fn altered(kind: Kind) -> Kind {
    match kind {
        Kind::Local(Local::Get(i)) => Kind::Local(Local::Get(i + 1)),
        Kind::Local(Local::Set(i)) => Kind::Local(Local::Set(i + 1)),
        Kind::Local(Local::Push(v)) => Kind::Local(Local::Push(v ^ 1)),
        Kind::Op(10) => Kind::Op(9),
        Kind::Op(n) => Kind::Op(n + 1),
        Kind::If(to) => Kind::If(to - 1),
        Kind::Else(to) => Kind::Else(to - 1),
        Kind::Break(to) => Kind::Break(to - 1),
        Kind::End(Some(to)) => Kind::End(Some(to + 1)),
        Kind::Call(callee) => Kind::Call(callee + 1),
        Kind::Return => Kind::Finish,
        Kind::Finish => Kind::Return,
        Kind::Loop => Kind::End(None),
        _ => Kind::Loop,
    }
}

#[test]
fn the_production_program_has_the_nine_proved_functions() {
    let mut program = program();
    let w = leaves(&program);
    assert!(check_leaves(&program, &w));
    let mut checked = 0;
    for id in [w.neg, w.between, w.bit, w.kind, w.swap, w.factor, w.used, w.trial, w.rise, w.ones, w.tail] {
        for pc in 0..program[id].code.len() {
            let kind = program[id].code[pc].kind;
            program[id].code[pc].kind = altered(kind);
            assert!(!check_leaves(&program, &w), "function {id} instruction {pc}");
            program[id].code[pc].kind = kind;
            checked += 1;
        }
        program[id].slots += 1;
        assert!(!check_leaves(&program, &w), "function {id} slots");
        program[id].slots -= 1;
    }
    assert_eq!(checked, 424 + 14);
    assert!(check_leaves(&program, &w));
}

#[test]
fn bit_and_transpose_match_their_columns() {
    let w = leaves(&program());
    let mut bit = Bench::new(w.bit);
    for word in WORDS {
        for pos in [0, 1, 31, 62, 63, 64, 65, u64::MAX] {
            let value = if pos < 64 { digit(word, pos as usize) as u64 } else { 0 };
            assert_eq!(bit.call(&[word, pos]), (value, 7, 13));
        }
    }
    let mut swap = Bench::new(w.swap);
    for word in WORDS {
        // The three calls of the selector exchange rows and columns.
        let mut x = word;
        for (distance, mask) in [(7, 47851476196393130), (14, 225176545447116), (28, 4042322160)] {
            let (value, steps, ticks) = swap.call(&[x, distance, mask]);
            assert_eq!((steps, ticks), (17, 36));
            x = value;
        }
        for i in 0..64 { assert_eq!(digit(x, i), digit(word, i % 8 * 8 + i / 8)); }
        // A distance of 64 or more moves nothing. Only the masked bits go.
        assert_eq!(swap.call(&[word, 64, 255]), (word ^ (word & 255), 17, 36));
    }
}

#[test]
fn slot_pairs_match_a_count_over_the_columns() {
    let w = leaves(&program());
    for (id, apart) in [(w.factor, 8), (w.trial, 2)] {
        let mut bench = Bench::new(id);
        let mut most = 0;
        for mask in WORDS {
            for y in WORDS {
                for slot in [0u64, 13, 55, 61, 62, 63, 64, u64::MAX] {
                    let mut value = 1 << 40;
                    let mut seen = [false; 2];
                    for j in 0..64 {
                        if digit(mask, j) == 1 {
                            let one = digit(y, j);
                            seen[one] = true;
                            let at = slot.wrapping_add(one as u64 * apart);
                            if at < 64 { value |= 1 << at; }
                        }
                    }
                    let [low, high] = seen.map(usize::from);
                    let ticks = 24 + 17 * high + 12 * low;
                    most = most.max(ticks);
                    assert_eq!(bench.call(&[1 << 40, mask, y, slot]), (value, 13 + 9 * high + 7 * low, ticks));
                }
            }
        }
        assert_eq!(most, 53);
    }
}

#[test]
fn division_columns_match_a_count_over_the_columns() {
    let mut bench = Bench::new(leaves(&program()).used);
    let mut most = 0;
    let all = [0xf0, 0xcc, 0xf0 ^ 0xcc ^ 0xaa];
    let triples = WORDS.iter().flat_map(|&a| WORDS.iter().map(move |&b| [a, b, a.wrapping_sub(b)]));
    for [a, b, result] in triples.chain([all]) {
        let mut mask = 0u64;
        // The third digit is the borrow or the carry into the column.
        for j in 0..64 {
            let (x, y) = (digit(a, j), digit(b, j));
            mask |= 1 << (4 * x + 2 * y + (x ^ y ^ digit(result, j)));
        }
        let first = digit(mask, 1);
        let others = mask.count_ones() as usize - first;
        let ticks = 139 + 2 * first + 7 * others;
        most = most.max(ticks);
        for offset in [0u64, 8, 63, 64] {
            let value = 3 | if offset < 64 { mask << offset } else { 0 };
            assert_eq!(bench.call(&[3, a, b, result, offset]), (value, 73 + 3 * first + 5 * others, ticks));
        }
    }
    assert_eq!(most, 190);
}

#[test]
fn clock_masks_match_their_columns() {
    let w = leaves(&program());
    let mut rise = Bench::new(w.rise);
    for (count, value, taken) in [(0, 1, 0), (1, 5, 1), (2, 71, 2), (3, 87, 3), (4, 119, 4), (u64::MAX, 119, 4)] {
        assert_eq!(rise.call(&[0, count]), (value, 21 + 5 * taken, 33 + 7 * taken));
        assert_eq!(rise.call(&[1 << 63, count]).0, 1 << 63 | value);
    }
    let mut ones = Bench::new(w.ones);
    let mut tail = Bench::new(w.tail);
    let mut most = (0, 0);
    for x in WORDS {
        for y in WORDS {
            for z in WORDS {
                let any = |test: &dyn Fn(usize) -> bool| usize::from((0..64).any(test));
                let low = any(&|j| digit(y, j) == 1 && digit(x, j) == 0);
                let kept = any(&|j| digit(y, j) == 1 && digit(x, j) == 1);
                let changed = any(&|j| digit(z, j) == 1 && digit(x, j) == 0);
                let taken = low + kept + changed;
                let value = (low << 12 | kept << 15 | changed << 13 | 5) as u64;
                assert_eq!(ones.call(&[5, x, y, z]), (value, 19 + 5 * taken, 33 + 7 * taken));
                most.0 = most.0.max(33 + 7 * taken);

                let positive = usize::from(z != 0);
                let clear = 1 - digit(x, 63);
                let several = usize::from(z.count_ones() > 1);
                let gap = positive * usize::from(z.count_ones() != z.trailing_ones());
                // Two adjacent zeros in the low 63 columns, or a set top bit.
                let zeros = (0..63).any(|j| digit(z, j) + digit(z, j + 1) == 0);
                let apart = usize::from(digit(y, 63) == 0 || zeros || digit(z, 63) == 1);
                let value = (1 << 10 | clear << 11 | positive * 16640 | several << 12 | gap << 13 | apart << 9) as u64;
                let taken = clear + several + gap + apart;
                let ticks = 69 + 31 * positive + 7 * taken;
                assert_eq!(tail.call(&[0, x, y, z]), (value, 40 + 17 * positive + 5 * taken, ticks), "{x:x} {y:x} {z:x}");
                most.1 = most.1.max(ticks);
            }
        }
    }
    assert_eq!(most, (54, 128));
}

#[test]
fn column_kinds_cover_every_operation() {
    let mut bench = Bench::new(leaves(&program()).kind);
    for op in (0..40).chain([64, u64::MAX]) {
        let expected = match op {
            7 => (0, 7, 9),
            9 | 10 | 33 => (0, 34, 56),
            4 | 11 | 14 | 17 | 22 | 23 | 30 => (0, 77, 143),
            6 | 12 | 13 | 24 | 31 | 32 => (8, 116, 220),
            26 => (24, 120, 227),
            5 | 16 | 18 | 27 => (32, 136, 264),
            _ => (16, 136, 264),
        };
        assert_eq!(bench.call(&[op]), expected, "operation {op}");
    }
}
