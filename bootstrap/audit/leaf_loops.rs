//! Five selector functions around a counted loop. Each one runs in the
//! production program through the proved driver. The expected contents and
//! values come from a direct computation here, not from the proof. The
//! steps and ticks are the exact numbers in front_guard/leaf_loops.rs.
//! Entries that the condition does not mention are filled with a handle
//! that does not exist, so a run that read one of them would stop.

use super::leaf_buffers::{check, text, Bench, FUEL};
use super::leaf_scalars::{altered, program, Count, WORDS};
use crate::{meter::COMPILER, source};
use omega64lang_core::front_guard::{check_loops, drive_replay, Loops};
use omega64lang_core::procedure::{begin_replay, Function};

/// No buffer has this handle.
const NONE: u64 = 99;

fn loops(program: &[Function]) -> Loops {
    let id = |name: &str| program.iter()
        .position(|f| source::function_name(COMPILER.as_bytes(), f).unwrap() == name).unwrap();
    Loops { neg: id("not"), bit: id("sel_bit"), plane: id("sel_plane_part"), group: id("write_group"),
        digits: id("sum_digits"), word: id("sum_word"), board: id("div_board") }
}

fn set(word: u64, j: u64) -> bool { j < 64 && word >> j & 1 == 1 }

/// Append the buffers behind the handles in order. Handles count from 4.
fn pour(heap: &mut [Vec<u64>], target: u64, handles: &[u64]) -> usize {
    let mut cells = 0;
    for &handle in handles {
        let source = heap[handle as usize - 4].clone();
        cells += source.len();
        heap[target as usize - 4].extend(source);
    }
    cells
}

/// Two streams, a table with these entries and five sources of different
/// lengths. The sources have the handles 7 to 11.
fn bench_heap(size: usize, entries: &[u64]) -> Vec<Vec<u64>> {
    let mut table = vec![NONE; size];
    for (k, &slot) in entries.iter().enumerate() { table[slot as usize] = 7 + (k as u64 * 3 + slot) % 5; }
    let mut heap = vec![text("ab"), vec![], table];
    for word in ["", "x", "(yz)", " seven c", "0 1 1 2 3 5"] { heap.push(text(word)); }
    heap
}

/// One call against the direct computation from the entries at slots.
fn compare(bench: &mut Bench, heap: &[Vec<u64>], target: u64, slots: &[u64], args: &[u64], steps: usize, ticks: usize) {
    let handles: Vec<_> = slots.iter().map(|&slot| heap[2][slot as usize]).collect();
    let mut after = heap.to_vec();
    let cells = pour(&mut after, target, &handles);
    check(bench.call(heap, args).unwrap(), 0, steps, ticks, cells, &after);
}

/// Whether the last call of the bench stops only because its budget is
/// used up. A budget twice as large is used up as well.
fn exhausted(bench: &Bench) -> bool {
    [FUEL, 2 * FUEL].into_iter().all(|fuel| {
        let mut root = begin_replay(&bench.program, b"text", fuel).unwrap();
        drive_replay(&bench.program, b"text", fuel, &mut root, &mut Count::default()).is_err() && root.fuel < 8
    })
}

/// Every single missing entry and every single bad handle among those that
/// the condition names stops the run at an instruction.
fn needs_every_entry(bench: &mut Bench, heap: &[Vec<u64>], slots: &[u64], args: &[u64]) {
    let last = *slots.iter().max().unwrap() as usize;
    let mut short = heap.to_vec();
    short[2].truncate(last);
    assert!(bench.call(&short, args).is_err() && !exhausted(bench));
    for &slot in slots {
        for bad in [0, NONE] {
            let mut wrong = heap.to_vec();
            wrong[2][slot as usize] = bad;
            assert!(bench.call(&wrong, args).is_err() && !exhausted(bench), "entry {slot}");
        }
    }
}

#[test]
fn the_production_program_has_the_five_proved_functions() {
    let mut program = program();
    let w = loops(&program);
    assert!(check_loops(&program, &w));
    let mut checked = 0;
    for id in [w.neg, w.bit, w.plane, w.group, w.digits, w.word, w.board] {
        for pc in 0..program[id].code.len() {
            let kind = program[id].code[pc].kind;
            program[id].code[pc].kind = altered(kind);
            assert!(!check_loops(&program, &w), "function {id} instruction {pc}");
            program[id].code[pc].kind = kind;
            checked += 1;
        }
        program[id].slots += 1;
        assert!(!check_loops(&program, &w), "function {id} slots");
        program[id].slots -= 1;
        program[id].args += 1;
        assert!(!check_loops(&program, &w), "function {id} arguments");
        program[id].args -= 1;
    }
    assert_eq!(checked, 4 + 6 + 41 + 35 + 41 + 8 + 52);
    assert!(check_loops(&program, &w));
    // The two callees of sel_plane_part are told apart.
    let swapped = Loops { neg: w.bit, bit: w.neg, ..loops(&program) };
    assert!(!check_loops(&program, &swapped));
}

#[test]
fn a_plane_part_meets_the_selected_entries() {
    let mut bench = Bench::new(loops(&program()).plane);
    let table = WORDS.to_vec();
    for x in [0, 1, 0b10110, 0xfff, u64::MAX] {
        for y in [0, 5, 0b11001, u64::MAX] {
            for (start, stop) in [(0, 0), (0, 3), (3, 6), (0, 12), (11, 12), (7, 7)] {
                let mut heap = vec![vec![], vec![], table.clone()];
                let (mut steps, mut ticks) = (13, 18);
                for j in 0..12 {
                    if !(start..stop).contains(&j) || !set(x, j) { heap[2][j as usize] = 0; }
                }
                for j in start..stop {
                    let (n, t) = match (set(x, j), set(y, j)) { (false, _) => (20, 31), (_, true) => (44, 68), _ => (49, 75) };
                    steps += n;
                    ticks += t;
                }
                let value = (0..64).filter(|&column| (start..stop).filter(|&j| set(x, j))
                    .all(|j| set(table[j as usize], column) == set(y, j))).map(|column| 1u64 << column).sum();
                check(bench.call(&heap, &[x, y, 6, start, stop]).unwrap(), value, steps, ticks, 0, &heap);
            }
        }
    }
    let heap = [vec![], vec![], table];
    // Positions past the table and past the word are not read while their
    // bit is clear. Then the table need not exist either.
    check(bench.call(&heap, &[7, 7, 6, 10, 80]).unwrap(), u64::MAX, 13 + 70 * 20, 18 + 70 * 31, 0, &heap);
    check(bench.call(&heap, &[0, 0, NONE, 0, 9]).unwrap(), u64::MAX, 13 + 9 * 20, 18 + 9 * 31, 0, &heap);
    // A set bit outside the table or without a table stops the run.
    for args in [[1 << 12, 0, 6, 12, 13], [1, 0, NONE, 0, 1], [1, 0, 0, 0, 1]] {
        assert!(bench.call(&heap, &args).is_err() && !exhausted(&bench));
    }
    // From a start past the stop the counter would have to wrap around.
    assert!(bench.call(&heap, &[0, 0, 6, 4, 3]).is_err() && exhausted(&bench));
}

#[test]
fn a_group_appends_an_entry_for_each_column() {
    let mut bench = Bench::new(loops(&program()).group);
    for sel in [0, 1, 0x8000, 0xffff, 0x5a5a, u64::MAX, 0xffff_0000] {
        let mut slots: Vec<u64> = (0..16).map(|j| if set(sel, j) { j } else { 16 }).collect();
        slots.push(17);
        let heap = bench_heap(18, &slots);
        for target in [4, 5, 7, 9] { compare(&mut bench, &heap, target, &slots, &[target, sel, 6], 430, 678); }
        // The target may be the table that is read.
        compare(&mut bench, &heap, 6, &slots, &[6, sel, 6], 430, 678);
        needs_every_entry(&mut bench, &heap, &slots, &[4, sel, 6]);
        for args in [[NONE, sel, 6], [0, sel, 6], [4, sel, NONE], [4, sel, 0]] {
            assert!(bench.call(&heap, &args).is_err() && !exhausted(&bench));
        }
    }
}

/// The entry for the two bits of each word at column 2 k.
fn sum_slots(a: u64, b: u64, c: u64, width: u64) -> Vec<u64> {
    let two = |word: u64, i: u64| set(word, i) as u64 + 2 * set(word, i + 1) as u64;
    (0..width / 2).map(|k| 48 + 16 * two(a, 2 * k) + 4 * two(b, 2 * k) + two(c, 2 * k)).collect()
}

#[test]
fn sum_digits_appends_an_entry_for_every_second_column() {
    let w = loops(&program());
    let mut bench = Bench::new(w.digits);
    for (k, a) in WORDS.into_iter().enumerate() {
        let (b, c) = (WORDS[(k + 5) % 12], WORDS[(k * 7 + 3) % 12]);
        for width in [0, 2, 8, 64, 70] {
            let slots = sum_slots(a, b, c, width);
            let heap = bench_heap(112, &slots);
            let n = width as usize / 2;
            for target in if width > 8 { [4, 5, 6] } else { [4, 9, 6] } {
                compare(&mut bench, &heap, target, &slots, &[target, 6, a, b, c, width], 9 + 37 * n, 15 + 80 * n);
            }
        }
    }
    let (a, b, c) = (WORDS[10], WORDS[7], WORDS[9]);
    let slots = sum_slots(a, b, c, 64);
    needs_every_entry(&mut bench, &bench_heap(112, &slots), &slots, &[4, 6, a, b, c, 64]);
    // Width zero reads nothing, so nothing has to exist.
    let heap = bench_heap(112, &slots);
    check(bench.call(&heap, &[NONE, NONE, a, b, c, 0]).unwrap(), 0, 9, 15, 0, &heap);
}

/// Every entry exists, so no instruction can fail. The counter passes an
/// odd width and the run goes on until its budget is used up.
#[test]
fn sum_digits_never_returns_for_an_odd_width() {
    let mut bench = Bench::new(loops(&program()).digits);
    let all: Vec<u64> = (48..112).collect();
    let heap = bench_heap(112, &all);
    let (a, b, c) = (WORDS[10], WORDS[7], WORDS[9]);
    for width in [1, 3, 7, 63, u64::MAX] {
        assert!(bench.call(&heap, &[4, 6, a, b, c, width]).is_err() && exhausted(&bench), "width {width}");
    }
    for width in [2, 4, 8, 62, 64] { assert!(bench.call(&heap, &[4, 6, a, b, c, width]).is_ok()); }
}

#[test]
fn sum_word_covers_all_columns() {
    let mut bench = Bench::new(loops(&program()).word);
    for (k, a) in WORDS.into_iter().enumerate() {
        let (b, c) = (WORDS[(k + 4) % 12], WORDS[(k * 5 + 1) % 12]);
        let slots = sum_slots(a, b, c, 64);
        let heap = bench_heap(112, &slots);
        for target in [4, 5, 6] { compare(&mut bench, &heap, target, &slots, &[target, 6, a, b, c], 1201, 2586); }
        needs_every_entry(&mut bench, &heap, &slots, &[4, 6, a, b, c]);
    }
}

#[test]
fn a_board_appends_an_entry_for_each_of_twenty_columns() {
    let mut bench = Bench::new(loops(&program()).board);
    for sel in [0, 1, 0xffff, 0xf_0000, 0xf_ffff, 0x5_5a5a, 0xa_0000, u64::MAX] {
        let mut slots: Vec<u64> = (0..20).map(|j| match j {
            _ if !set(sel, j) => 40, 16 => 24, 17 => 26, 18 => 28, 19 => 30, _ => j,
        }).collect();
        slots.push(41);
        let low = (sel & 0xffff).count_ones() as usize;
        let high = (sel >> 16 & 15).count_ones() as usize;
        let clear = 20 - low - high;
        let steps = 14 + 26 * clear + 31 * low + 37 * high;
        let ticks = 22 + 41 * clear + 48 * low + 63 * high;
        let heap = bench_heap(42, &slots);
        for target in [4, 5, 10, 6] { compare(&mut bench, &heap, target, &slots, &[target, sel, 6], steps, ticks); }
        needs_every_entry(&mut bench, &heap, &slots, &[4, sel, 6]);
        for args in [[NONE, sel, 6], [4, sel, NONE]] {
            assert!(bench.call(&heap, &args).is_err() && !exhausted(&bench));
        }
    }
}
