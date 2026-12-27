//! Four selector functions that write a buffer or run a loop. Each one runs
//! in the production program through the proved driver. The expected
//! contents come from text formatting and from counts over the columns, not
//! from the proof. The steps and ticks are the exact numbers in
//! front_guard/leaf_buffers.rs.

use super::leaf_scalars::{altered, program, Count, WORDS};
use crate::{meter::COMPILER, source};
use omega64lang_core::control::Local;
use omega64lang_core::front_guard::{check_buffers, drive_replay, Buffers, DriveFault};
use omega64lang_core::procedure::{begin_replay, FinishFault, Function, Instruction, Kind};

pub(super) const FUEL: usize = 100_000;

fn buffers(program: &[Function]) -> Buffers {
    let id = |name: &str| program.iter()
        .position(|f| source::function_name(COMPILER.as_bytes(), f).unwrap() == name).unwrap();
    Buffers { word: id("append_word"), bit: id("sel_bit"), pair: id("sel_pair"), digits: id("sel_digits"),
        part: id("sel_no11_part") }
}

pub(super) struct End { value: u64, steps: usize, ticks: usize, cells: usize, heap: Vec<Vec<u64>> }

/// The production functions up to id and a main that first makes buffers
/// with the given contents. Their handles count from 4, and 4 and 5 are the
/// streams.
pub(super) struct Bench { pub(super) program: Vec<Function>, id: usize }

impl Bench {
    pub(super) fn new(id: usize) -> Self {
        let mut program = program();
        program.truncate(id + 1);
        Bench { program, id }
    }

    fn run(&mut self, heap: &[Vec<u64>], tail: &[Kind]) -> Result<End, ()> {
        let mut code = Vec::new();
        let mut depth = 0;
        let mut add = |kind: Kind, after: usize| {
            code.push(Instruction { pos: 0, depth, kind });
            depth = after;
        };
        for (i, words) in heap.iter().enumerate() {
            add(Kind::Op(12), 1);
            add(Kind::Op(22), 0);
            for &word in words {
                add(Kind::Local(Local::Push(i as u64 + 4)), 1);
                add(Kind::Local(Local::Push(word)), 2);
                add(Kind::Op(16), 0);
            }
        }
        for (i, &kind) in tail.iter().enumerate() {
            add(kind, if matches!(kind, Kind::Call(_)) { 1 } else { i + 1 });
        }
        add(Kind::Finish, 1);
        self.program.truncate(self.id + 1);
        self.program.push(Function { pos: 0, args: 0, slots: 0, code });
        let mut root = begin_replay(&self.program, b"text", FUEL).unwrap();
        let mut count = Count::default();
        match drive_replay(&self.program, b"text", FUEL, &mut root, &mut count) {
            // The driver reports a result other than zero after the run.
            Ok(_) | Err(DriveFault::Finish(FinishFault::Nonzero(_))) => {}
            Err(_) => return Err(()),
        }
        assert_eq!(root.stack.len(), 1);
        Ok(End { value: root.stack[0].value, steps: count.steps, ticks: FUEL - root.fuel,
            cells: root.heap.counters().2, heap: root.heap.buffers()[4..].to_vec() })
    }

    /// The call alone: the same main without it is taken off.
    pub(super) fn call(&mut self, heap: &[Vec<u64>], args: &[u64]) -> Result<End, ()> {
        let bare = self.run(heap, &[Kind::Local(Local::Push(0))]).unwrap();
        assert_eq!(bare.heap, heap);
        let mut tail: Vec<_> = args.iter().map(|&v| Kind::Local(Local::Push(v))).collect();
        tail.push(Kind::Call(self.id));
        let end = self.run(heap, &tail)?;
        Ok(End { steps: end.steps + 1 - bare.steps - args.len(), ticks: end.ticks + 1 - bare.ticks - args.len(),
            cells: end.cells - bare.cells, ..end })
    }
}

pub(super) fn text(s: &str) -> Vec<u64> { s.bytes().map(u64::from).collect() }

pub(super) fn check(end: End, value: u64, steps: usize, ticks: usize, cells: usize, heap: &[Vec<u64>]) {
    assert_eq!((end.value, end.steps, end.ticks, end.cells), (value, steps, ticks, cells));
    assert_eq!(end.heap, heap);
}

#[test]
fn the_production_program_has_the_four_proved_functions() {
    let mut program = program();
    let w = buffers(&program);
    assert!(check_buffers(&program, &w));
    let mut checked = 0;
    for id in [w.word, w.bit, w.pair, w.digits, w.part] {
        for pc in 0..program[id].code.len() {
            let kind = program[id].code[pc].kind;
            program[id].code[pc].kind = altered(kind);
            assert!(!check_buffers(&program, &w), "function {id} instruction {pc}");
            program[id].code[pc].kind = kind;
            checked += 1;
        }
        program[id].slots += 1;
        assert!(!check_buffers(&program, &w), "function {id} slots");
        program[id].slots -= 1;
    }
    assert_eq!(checked, 8 + 6 + 12 + 21 + 30);
    assert!(check_buffers(&program, &w));
}

#[test]
fn a_word_is_appended_after_a_blank() {
    let mut bench = Bench::new(buffers(&program()).word);
    let heap = [text("ab"), vec![], vec![7, 1 << 40]];
    for n in WORDS {
        for b in 0..3 {
            let mut after = heap.clone();
            let more = text(&format!(" {n}"));
            after[b].extend(&more);
            check(bench.call(&heap, &[b as u64 + 4, n]).unwrap(), 0, 9, 13, more.len(), &after);
        }
    }
    assert!(bench.call(&heap, &[7, 1]).is_err());
    assert!(bench.call(&heap, &[0, 1]).is_err());
}

#[test]
fn a_pair_is_chosen_by_the_flag() {
    let mut bench = Bench::new(buffers(&program()).pair);
    let heap = [text("ab"), vec![], text(" zero"), text("(one)x"), vec![]];
    for (one, y) in [(0, 6), (1, 7), (1 << 63, 7), (0, 8)] {
        // Only the chosen source must exist, and it may be the target.
        for (dest, y) in [(4, y), (5, y), (8, y), (y, y)] {
            let mut after = heap.clone();
            let source = heap[y as usize - 4].clone();
            after[dest as usize - 4].extend(&source);
            let args = if one == 0 { [dest, one, y, 99] } else { [dest, one, 99, y] };
            check(bench.call(&heap, &args).unwrap(), 0, 9, 12, source.len(), &after);
        }
    }
    assert!(bench.call(&heap, &[4, 1, 6, 99]).is_err());
}

#[test]
fn digits_are_the_low_columns_of_the_value() {
    let mut bench = Bench::new(buffers(&program()).digits);
    let heap = [text("ab"), vec![], vec![1 << 40]];
    for value in WORDS {
        for width in [0usize, 1, 5, 63, 64, 70] {
            for dest in 0..3 {
                let mut after = heap.clone();
                // A width above 64 puts zeros in front.
                let full = format!("{value:070b}");
                after[dest].extend(text(&full[70 - width..]));
                check(bench.call(&heap, &[dest as u64 + 4, value, width as u64]).unwrap(), 0,
                    9 + 23 * width, 12 + 39 * width, width, &after);
            }
        }
    }
}

#[test]
fn neighbours_are_marked_in_every_range() {
    let mut bench = Bench::new(buffers(&program()).part);
    let heap = [vec![], vec![], WORDS.to_vec()];
    let table = &heap[2];
    for start in 1..=table.len() {
        for stop in start..=table.len() {
            let mut value = 0u64;
            for column in 0..64 {
                if (start..stop).all(|j| table[j] >> column & 1 == 0 || table[j - 1] >> column & 1 == 0) {
                    value |= 1 << column;
                }
            }
            let n = stop - start;
            let end = bench.call(&heap, &[6, start as u64, stop as u64]).unwrap();
            check(end, value, 13 + 22 * n, 19 + 42 * n, 0, &heap);
        }
    }
    // An empty range asks nothing of the table. Every other call outside
    // the stated condition is refused.
    check(bench.call(&heap, &[99, 0, 0]).unwrap(), u64::MAX, 13, 19, 0, &heap);
    for args in [[6, 0, 1], [6, 11, 13], [99, 1, 2], [6, 3, 2]] { assert!(bench.call(&heap, &args).is_err()); }
}
