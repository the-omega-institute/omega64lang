//! table and sel_column_tables run in the production program and on the
//! production source through the proved driver. The expected contents come
//! from plain sums and differences, not from the bit formulas of the proof.
//! The numbers are the exact ones in front_guard/leaf_build.rs. Live cells
//! are compared too, since sel_column_tables cuts a buffer.

use super::leaf_scalars::{altered, program, Count};
use crate::{meter::COMPILER, source};
use omega64lang_core::control::Local;
use omega64lang_core::front_guard::{check_builds, drive_replay, Builds, DriveFault};
use omega64lang_core::procedure::{begin_replay, FinishFault, Function, Instruction, Kind};

const FUEL: usize = 100_000;

fn builds(program: &[Function]) -> Builds {
    let id = |name: &str| program.iter()
        .position(|f| source::function_name(COMPILER.as_bytes(), f).unwrap() == name).unwrap();
    Builds { bit: id("sel_bit"), digits: id("sel_digits"), pair: id("sel_pair"),
        columns: id("sel_column_tables"), table: id("table") }
}

#[derive(Debug, PartialEq)]
struct Cost { value: u64, steps: usize, ticks: usize, used: usize, live: isize }

/// The production functions up to id and a main that first makes buffers
/// with the given contents. Their handles count from 4, and 4 and 5 are the
/// streams.
struct Bench { program: Vec<Function>, id: usize }

impl Bench {
    fn new(id: usize) -> Self {
        let mut program = program();
        program.truncate(id + 1);
        Bench { program, id }
    }

    fn run(&mut self, heap: &[Vec<u64>], tail: &[Kind]) -> Result<(Cost, Vec<Vec<u64>>), ()> {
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
        let (live, _, used) = root.heap.counters();
        let heap = root.heap.buffers()[4..].to_vec();
        // The live count of the heap is the number of cells in it.
        assert_eq!(live, root.heap.buffers().iter().map(Vec::len).sum::<usize>());
        Ok((Cost { value: root.stack[0].value, steps: count.steps, ticks: FUEL - root.fuel, used,
            live: live as isize }, heap))
    }

    /// The call alone: the same main without it is taken off.
    fn call(&mut self, heap: &[Vec<u64>], args: &[u64]) -> Result<(Cost, Vec<Vec<u64>>), ()> {
        let (bare, same) = self.run(heap, &[Kind::Local(Local::Push(0))]).unwrap();
        assert_eq!(same, heap);
        let mut tail: Vec<_> = args.iter().map(|&v| Kind::Local(Local::Push(v))).collect();
        tail.push(Kind::Call(self.id));
        let (end, after) = self.run(heap, &tail)?;
        Ok((Cost { value: end.value, steps: end.steps + 1 - bare.steps - args.len(),
            ticks: end.ticks + 1 - bare.ticks - args.len(), used: end.used - bare.used, live: end.live - bare.live },
            after))
    }
}

fn text(s: &str) -> Vec<u64> { s.bytes().map(u64::from).collect() }

const LISTS: [&str; 4] = [" ok bad bad bad )", " bad ok bad bad )", " bad bad ok bad )", " bad bad bad ok )"];

/// The buffers that both functions make first. n is the first new handle.
fn first(n: u64) -> Vec<Vec<u64>> {
    let mut made = vec![(n + 1..n + 5).collect()];
    made.extend(LISTS.map(text));
    made
}

/// Two streams and more buffers, in two sizes.
fn starts() -> [Vec<Vec<u64>>; 2] {
    let small = vec![text("ab"), vec![], vec![7], vec![], vec![1 << 40, 9]];
    let mut large = small.clone();
    large.extend([text("name"), vec![u64::MAX; 5], vec![], vec![3]]);
    [small, large]
}

#[test]
fn the_production_program_has_both_proved_functions() {
    let mut program = program();
    let bytes = COMPILER.as_bytes();
    let w = builds(&program);
    assert!(check_builds(&program, bytes, &w));
    let (mut checked, mut ranges) = (0, 0);
    for id in [w.bit, w.digits, w.pair, w.columns, w.table] {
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
                assert!(!check_builds(&program, bytes, &w), "function {id} instruction {pc} {other:?}");
            }
            program[id].code[pc].kind = kind;
            checked += 1;
        }
        program[id].slots += 1;
        assert!(!check_builds(&program, bytes, &w), "function {id} slots");
        program[id].slots -= 1;
    }
    assert_eq!((checked, ranges), (6 + 21 + 12 + 126 + 133, 9 + 9));
    assert!(check_builds(&program, bytes, &w));
    // The same program with another source or a shorter one.
    let mut other = bytes.to_vec();
    let Kind::Text { start, .. } = program[w.table].code[64].kind else { panic!("a text constant") };
    other[start] ^= 1;
    assert!(!check_builds(&program, &other, &w));
    assert!(!check_builds(&program, &bytes[..start], &w));
}

#[test]
fn the_table_has_16_rows_and_the_spare_cells() {
    let mut bench = Bench::new(builds(&program()).table);
    for heap in starts() {
        let n = heap.len() as u64 + 4;
        let mut after = heap.clone();
        after.extend(first(n));
        after.push((0..17).map(|i| n + 6 + 4 * i).chain([n + 71]).collect());
        for i in 0..16 {
            let (x, y, a, c) = (i / 8, i / 4 % 2, i / 2 % 2, i % 2);
            let sum = x * y + a + c;
            let list = LISTS[sum % 2 * 2 + sum / 2];
            after.extend([&*format!(" ( meet{x}{y} ( add{a}0{c}{list} ( add{a}1{c}{list} )"), " ( add", " ( add", " )"]
                .map(text));
        }
        after.extend([text(" ok"), text(&" ok".repeat(48))]);
        let (cost, end) = bench.call(&heap, &[]).unwrap();
        assert_eq!(cost, Cost { value: n + 5, steps: 2265, ticks: 4030, used: 1469, live: 1469 });
        assert_eq!(end, after);
    }
}

#[test]
fn the_column_tables_gain_16_words_each() {
    let mut bench = Bench::new(builds(&program()).columns);
    for heap in starts() {
        let n = heap.len() as u64 + 4;
        for (sums, pairs, flags) in [(6, 7, 8), (8, 6, 7), (7, 8, 4), (6, 8, 5), (n - 1, 6, 7)] {
            let mut after = heap.clone();
            after.extend(first(n));
            after.push(text("111"));
            for i in 0..16u64 {
                let (a, b, c) = ((i / 4 % 2) as i64, (i / 2 % 2) as i64, (i % 2) as i64);
                let (op, all) = if i < 8 { ("add", a + b + c) } else { ("sub", a - b - c) };
                let bit = all.rem_euclid(2) as u64;
                // A carry above one or a borrow below zero.
                let next = u64::from(!(0..2).contains(&all));
                let digits = format!("{:03b}", i % 8);
                let sum = [" ok bad )", " bad ok )"][bit as usize];
                after[sums as usize - 4].push(n + 7 + 4 * i);
                after[pairs as usize - 4].push(n + 6 + 4 * i);
                after[flags as usize - 4].push(2 * bit + next);
                after.extend([&*format!(" ( {op}{digits}{}", LISTS[(2 * bit + next) as usize]),
                    &format!(" ( sum{digits}{sum}"), " ok bad )", " bad ok )"].map(text));
            }
            let (cost, end) = bench.call(&heap, &[sums, pairs, flags]).unwrap();
            assert_eq!(cost, Cost { value: 0, steps: 3065, ticks: 5078, used: 1160, live: 1115 });
            assert_eq!(end, after);
        }
        // Every list must exist.
        for args in [[n + 80, 6, 7], [6, 0, 7], [6, 7, u64::MAX]] { assert!(bench.call(&heap, &args).is_err()); }
    }
}
