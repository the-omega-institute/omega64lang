//! Seven functions that create buffers, use text constants or drop a word.
//! Each one runs in the production program and on the production source
//! through the proved driver. The expected contents are written out here.
//! The steps and ticks are the exact numbers in front_guard/leaf_text.rs.

use super::leaf_scalars::{altered, program, Count, WORDS};
use crate::{meter::COMPILER, source};
use omega64lang_core::control::Local;
use omega64lang_core::front_guard::{check_texts, drive_replay, DriveFault, Texts};
use omega64lang_core::procedure::{begin_replay, FinishFault, Function, Instruction, Kind};

pub(super) const FUEL: usize = 100_000;

fn texts(program: &[Function]) -> Texts {
    let id = |name: &str| program.iter()
        .position(|f| source::function_name(COMPILER.as_bytes(), f).unwrap() == name).unwrap();
    Texts { word: id("append_word"), line: id("nl"), names: id("view_names"), tag: id("sel_tag"),
        statement: id("sel_statement"), board: id("sel_ok_board"), axes: id("sel_address_axes"),
        step: id("transition") }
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
        let bytes = COMPILER.as_bytes();
        let mut root = begin_replay(&self.program, bytes, FUEL).unwrap();
        let mut count = Count::default();
        match drive_replay(&self.program, bytes, FUEL, &mut root, &mut count) {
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

/// Two streams and some more buffers.
fn start() -> Vec<Vec<u64>> {
    vec![text("ab"), vec![], text("name"), text("$ hyp $"), text("$ goal $"), vec![7, 1 << 40]]
}

#[test]
fn the_production_program_has_the_seven_proved_functions() {
    let mut program = program();
    let bytes = COMPILER.as_bytes();
    let w = texts(&program);
    assert!(check_texts(&program, bytes, &w));
    let (mut checked, mut ranges) = (0, 0);
    for id in [w.word, w.line, w.names, w.tag, w.statement, w.board, w.axes, w.step] {
        for pc in 0..program[id].code.len() {
            let kind = program[id].code[pc].kind;
            let mut others = vec![altered(kind)];
            if let Kind::Text { start, end } = kind {
                // The next range of the same length, a shorter and a longer
                // one, and ranges outside the source.
                let n = bytes.len();
                others.extend([(start + 1, end + 1), (start, end - 1), (start, end + 1), (end, start),
                    (n, n + end - start), (n + 1, n + 1), (start, usize::MAX)]
                    .map(|(start, end)| Kind::Text { start, end }));
                ranges += 1;
            }
            for other in others {
                program[id].code[pc].kind = other;
                assert!(!check_texts(&program, bytes, &w), "function {id} instruction {pc} {other:?}");
            }
            program[id].code[pc].kind = kind;
            checked += 1;
        }
        program[id].slots += 1;
        assert!(!check_texts(&program, bytes, &w), "function {id} slots");
        program[id].slots -= 1;
    }
    assert_eq!((checked, ranges), (8 + 5 + 28 + 14 + 47 + 24 + 22 + 19, 8 + 7 + 3));
    assert!(check_texts(&program, bytes, &w));
    // The same program with another source or a shorter one.
    let mut other = bytes.to_vec();
    let Kind::Text { start, .. } = program[w.names].code[3].kind else { panic!("a text constant") };
    other[start] ^= 1;
    assert!(!check_texts(&program, &other, &w));
    assert!(!check_texts(&program, &bytes[..start], &w));
}

#[test]
fn a_line_ends_with_one_byte() {
    let mut bench = Bench::new(texts(&program()).line);
    let heap = start();
    for b in 0..heap.len() {
        let mut after = heap.clone();
        after[b].push(10);
        check(bench.call(&heap, &[b as u64 + 4]).unwrap(), 0, 6, 7, 1, &after);
    }
    for b in [0, 10, u64::MAX] { assert!(bench.call(&heap, &[b]).is_err()); }
}

#[test]
fn names_are_a_new_list_of_new_buffers() {
    let mut bench = Bench::new(texts(&program()).names);
    let heap = start();
    let names = ["word64", "matrix64", "board64", "cell6", "prime64", "bool1", "signed64", "slots64"];
    let mut after = heap.clone();
    after.push((11..19).collect());
    after.extend(names.map(text));
    check(bench.call(&heap, &[]).unwrap(), 10, 29, 44, 61, &after);
}

#[test]
fn axes_are_the_columns_of_the_address_bits() {
    let mut bench = Bench::new(texts(&program()).axes);
    let heap = start();
    let mut after = heap.clone();
    after.push((0..6).map(|bit| (0..64).filter(|i| i >> bit & 1 == 1).map(|i| 1u64 << i).sum()).collect());
    check(bench.call(&heap, &[]).unwrap(), 10, 23, 34, 6, &after);
}

#[test]
fn the_board_hypothesis_has_64_cells() {
    let mut bench = Bench::new(texts(&program()).board);
    let heap = start();
    let mut after = heap.clone();
    after.extend([text(&format!("$ board{} $", " ok".repeat(64))), text(" ok"), text(" $")]);
    check(bench.call(&heap, &[]).unwrap(), 10, 848, 1298, 206, &after);
}

#[test]
fn a_tag_names_a_row_and_an_index() {
    let mut bench = Bench::new(texts(&program()).tag);
    let heap = start();
    for (row, index) in WORDS.into_iter().zip(WORDS.into_iter().rev()) {
        // Both streams, a text buffer and a word buffer with other words.
        for (dest, prefix, field) in [(4, 6, 7), (5, 4, 6), (6, 7, 8), (9, 6, 6), (6, 9, 9)] {
            let of = |h: u64| heap[h as usize - 4].clone();
            let more = [of(prefix), text(&row.to_string()), of(field), text(&index.to_string())].concat();
            let mut after = heap.clone();
            after[dest as usize - 4].extend(&more);
            check(bench.call(&heap, &[dest, prefix, row, field, index]).unwrap(), 0, 15, 26, more.len(), &after);
        }
    }
    assert!(bench.call(&heap, &[6, 7, 1, 10, 1]).is_err());
}

#[test]
fn a_transition_is_one_line() {
    let mut bench = Bench::new(texts(&program()).step);
    let heap = start();
    for (a, d) in WORDS.into_iter().zip(WORDS.into_iter().rev()) {
        for (src, op, operand) in [(4, 6, 7), (5, 4, 6), (6, 7, 8), (9, 6, 6)] {
            let of = |h: u64| heap[h as usize - 4].clone();
            let more = [of(op), of(operand), text(&format!(" {a} {d}\n"))].concat();
            let mut after = heap.clone();
            after[src as usize - 4].extend(&more);
            check(bench.call(&heap, &[src, op, operand, a, d]).unwrap(), 0, 41, 60, more.len(), &after);
        }
    }
    assert!(bench.call(&heap, &[6, 10, 7, 1, 1]).is_err());
}

#[test]
fn a_statement_is_written_to_both_targets() {
    let mut bench = Bench::new(texts(&program()).statement);
    let heap = start();
    for (spec, proof) in [(4, 5), (5, 4), (9, 5), (4, 9)] {
        let mut after = heap.clone();
        after[spec as usize - 4].extend(text("theorem name: $ hyp $ > $ goal $;\n"));
        after[proof as usize - 4].extend(text("pub theorem name (h: $ hyp $): $ goal $ = "));
        after.extend(["theorem ", ": ", " > ", "pub theorem ", " (h: ", "): ", " = "].map(text));
        check(bench.call(&heap, &[spec, proof, 6, 7, 8]).unwrap(), 0, 48, 81, 74 + 2 * (4 + 7 + 8), &after);
    }
    assert!(bench.call(&heap, &[4, 5, 6, 99, 8]).is_err());
}
