//! Three functions that write one row of the business table as text, and
//! the line writer output_line. Each one runs in the production program and
//! on the production source through the proved driver. The expected text
//! comes from text formatting here. The steps and ticks are the exact
//! numbers in front_guard/leaf_rows.rs. The last tests show what a call
//! does when one of the entry conditions does not hold.

use super::leaf_scalars::{altered, program, Count, WORDS};
use super::leaf_text::{check, text, Bench, FUEL};
use crate::{meter::COMPILER, source};
use omega64lang_core::control::literal;
use omega64lang_core::front_guard::{check_rows, drive_replay, DriveFault, RowWriters};
use omega64lang_core::mode_heap::{launch_heap, ModeFault};
use omega64lang_core::procedure::{begin_replay, Function, Kind};

/// No buffer has this handle.
const NONE: u64 = 99;

fn writers(program: &[Function]) -> RowWriters {
    let id = |name: &str| program.iter()
        .position(|f| source::function_name(COMPILER.as_bytes(), f).unwrap() == name).unwrap();
    RowWriters { line: id("nl"), word: id("append_word"), output: id("output_line"), argument: id("argument"),
        rust: id("rust_row"), fields: id("node_fields") }
}

/// The instruction that refuses the call, as its function and position.
fn refused(bench: &mut Bench, heap: &[Vec<u64>], args: &[u64]) -> (usize, usize) {
    assert!(bench.call(heap, args).is_err(), "{args:?}");
    let bytes = COMPILER.as_bytes();
    let mut root = begin_replay(&bench.program, bytes, FUEL).unwrap();
    match drive_replay(&bench.program, bytes, FUEL, &mut root, &mut Count::default()) {
        Err(DriveFault::Data(id, pos, _)) => {
            // The fault names the place in the source.
            (id, bench.program[id].code.iter().position(|ins| ins.pos == pos).unwrap())
        }
        _ => panic!("a data instruction must refuse {args:?}"),
    }
}

/// Two streams, some text, a word buffer and an empty buffer. The handles
/// are 4 to 9.
fn start() -> Vec<Vec<u64>> {
    vec![text("ab"), vec![], text("name"), text("other"), vec![7, 1 << 40], vec![]]
}

fn at(handle: u64) -> usize { handle as usize - 4 }

#[test]
fn the_production_program_has_the_four_proved_functions() {
    let mut program = program();
    let bytes = COMPILER.as_bytes();
    let w = writers(&program);
    assert!(check_rows(&program, bytes, &w));
    let (mut checked, mut ranges) = (0, 0);
    for id in [w.line, w.word, w.output, w.argument, w.rust, w.fields] {
        for pc in 0..program[id].code.len() {
            let kind = program[id].code[pc].kind;
            let mut others = vec![altered(kind)];
            if let Kind::Text { start, end } = kind {
                let n = bytes.len();
                others.extend([(start + 1, end + 1), (start, end - 1), (start, end + 1), (end, start),
                    (n, n + end - start), (n + 1, n + 1), (start, usize::MAX)]
                    .map(|(start, end)| Kind::Text { start, end }));
                ranges += 1;
            }
            for other in others {
                program[id].code[pc].kind = other;
                assert!(!check_rows(&program, bytes, &w), "function {id} instruction {pc} {other:?}");
            }
            program[id].code[pc].kind = kind;
            checked += 1;
        }
        program[id].slots += 1;
        assert!(!check_rows(&program, bytes, &w), "function {id} slots");
        program[id].slots -= 1;
        program[id].args += 1;
        assert!(!check_rows(&program, bytes, &w), "function {id} arguments");
        program[id].args -= 1;
        let last = program[id].code.pop().unwrap();
        assert!(!check_rows(&program, bytes, &w), "function {id} without its end");
        program[id].code.push(last);
    }
    assert_eq!((checked, ranges), (5 + 8 + 8 + 22 + 65 + 59, 5));
    assert!(check_rows(&program, bytes, &w));
    // Each callee has its own place.
    let swapped = RowWriters { argument: w.output, output: w.argument, ..writers(&program) };
    assert!(!check_rows(&program, bytes, &swapped));
    let swapped = RowWriters { word: w.line, line: w.word, ..writers(&program) };
    assert!(!check_rows(&program, bytes, &swapped));
    // The same program with another source or a shorter one.
    let mut other = bytes.to_vec();
    let Kind::Text { start, .. } = program[w.rust].code[60].kind else { panic!("a text constant") };
    other[start] ^= 1;
    assert!(!check_rows(&program, &other, &w));
    assert!(!check_rows(&program, &bytes[..start], &w));
}

#[test]
fn an_output_line_goes_to_every_target() {
    let w = writers(&program());
    let mut bench = Bench::new(w.output);
    let heap = start();
    // A target may be its own source, and one stream may feed the other.
    for (dst, from) in [(4, 6), (5, 7), (4, 5), (5, 4), (4, 4), (6, 7), (6, 6), (8, 6), (6, 8), (8, 8), (9, 9),
        (4, 9)] {
        let mut after = heap.clone();
        after[at(dst)].extend(&heap[at(from)]);
        after[at(dst)].push(10);
        check(bench.call(&heap, &[dst, from]).unwrap(), 0, 14, 18, heap[at(from)].len() + 1, &after);
    }
    // Missing handles.
    for args in [[NONE, 6], [0, 6], [6, NONE], [6, 0]] {
        assert_eq!(refused(&mut bench, &heap, &args), (w.output, 2), "{args:?}");
    }
}

/// An operand as text, and whether it needs the constant u64.
fn operand(refs: u64, slot: u64, n: u64) -> (String, bool) {
    if slot < 64 && refs >> slot & 1 == 1 { (format!("v{n}"), false) } else { (format!("{n}u64"), true) }
}

#[test]
fn an_argument_is_a_row_or_a_number() {
    let w = writers(&program());
    let mut bench = Bench::new(w.argument);
    let heap = start();
    for (k, n) in WORDS.into_iter().enumerate() {
        for refs in [0, 1, 2, 4, 5, 1 << 63, u64::MAX, WORDS[(k + 5) % 12]] {
            for slot in [0, 1, 2, 63, 64, u64::MAX] {
                let (more, plain) = operand(refs, slot, n);
                for dst in [4, 5, 6, 8] {
                    let mut after = heap.clone();
                    after[at(dst)].extend(text(&more));
                    if plain { after.push(text("u64")); }
                    let cells = more.len() + if plain { 3 } else { 0 };
                    check(bench.call(&heap, &[dst, refs, slot, n]).unwrap(), 0, 16, 27, cells, &after);
                }
            }
        }
    }
    for dst in [0, NONE] {
        assert_eq!(refused(&mut bench, &heap, &[dst, 1, 0, 5]), (w.argument, 8));
        assert_eq!(refused(&mut bench, &heap, &[dst, 1, 1, 5]), (w.argument, 15));
    }
}

/// A table with n cells of a row from position from on. Its handle is 10.
fn table(from: usize, row: &[u64]) -> Vec<Vec<u64>> {
    let mut heap = start();
    heap.push([vec![NONE; from], row.to_vec()].concat());
    heap
}

fn rust_line(i: u64, name: &str, row: &[u64]) -> (String, usize) {
    let mut line = format!("let v{i}=m_row(\"{name}\",{i},{}", row[0]);
    let mut plain = 0;
    for slot in 0..3 {
        let (more, number) = operand(row[1], slot, row[2 + slot as usize]);
        line += &format!(",{more}");
        plain += number as usize;
    }
    (line + ");\n", plain)
}

#[test]
fn a_rust_row_is_one_line() {
    let mut bench = Bench::new(writers(&program()).rust);
    for (k, i) in WORDS.into_iter().enumerate() {
        for refs in [0, 1, 2, 3, 4, 5, 6, 7, 8, u64::MAX] {
            // The row ends where the table ends.
            let from = k % 4;
            let row = [WORDS[(k + 1) % 12], refs, WORDS[(k + 3) % 12], WORDS[(k + 6) % 12], WORDS[(k + 10) % 12]];
            let heap = table(from, &row);
            // Both streams, text, words, an empty buffer and the table.
            for (rust, name, word) in [(4, 6, "name"), (5, 7, "other"), (4, 9, ""), (7, 6, "name"), (8, 6, "name"),
                (9, 7, "other"), (10, 6, "name")] {
                let (line, plain) = rust_line(i, word, &row);
                let mut after = heap.clone();
                after[at(rust)].extend(text(&line));
                after.extend(["let v", "=m_row(\"", "\","].map(text));
                after.extend(vec![text("u64"); plain]);
                after.push(text(");"));
                check(bench.call(&heap, &[rust, i, name, 10, from as u64]).unwrap(), 0, 178, 297,
                    line.len() + 17 + 3 * plain, &after);
            }
        }
    }
}

/// The name has handle 6 and the view has handle 7. The lists are 11 and 12.
fn node_heap(from: usize, row: &[u64], names: &[u64], views: &[u64]) -> Vec<Vec<u64>> {
    let mut heap = table(from, row);
    heap.extend([names.to_vec(), views.to_vec()]);
    heap
}

#[test]
fn the_fields_of_a_node_are_twelve_words() {
    let mut bench = Bench::new(writers(&program()).fields);
    for (k, number) in WORDS.into_iter().enumerate() {
        for (first, view) in [(1, 0), (3, 2), (2, 1)] {
            let from = k % 4;
            let mut row: Vec<u64> = (0..11).map(|j| WORDS[(k + 5 * j) % 12]).collect();
            (row[0], row[9]) = (first, view);
            let mut names = vec![NONE; 3];
            let mut views = vec![NONE; view as usize + 1];
            names[first as usize - 1] = 6;
            views[view as usize] = 7;
            let heap = node_heap(from, &row, &names, &views);
            let words: String = row[1..9].iter().map(|v| format!(" {v}")).collect();
            let more = format!("{number} {} name other{words}", row[10]);
            // Both streams, words, an empty buffer and each of the tables.
            for nodes in [4, 5, 8, 9, 10, 11, 12] {
                let mut after = heap.clone();
                after[at(nodes)].extend(text(&more));
                check(bench.call(&heap, &[nodes, 11, 12, 10, number, from as u64]).unwrap(), 0, 262, 435,
                    more.len(), &after);
            }
        }
    }
}

// Calls outside the entry conditions.

#[test]
fn a_rust_row_outside_the_table_is_refused() {
    let w = writers(&program());
    let mut bench = Bench::new(w.rust);
    let row = [9, 5, 1, 2, 3];
    let heap = table(2, &row);
    let good = [7, 3, 6, 10, 2];
    assert!(bench.call(&heap, &good).is_ok());
    // One missing cell each: the last operands, and the kinds of the operands.
    for (cells, pc) in [(4, 51), (3, 51), (2, 51), (1, 4), (0, 4)] {
        assert_eq!(refused(&mut bench, &table(2, &row[..cells]), &good), (w.rust, pc), "{cells} cells");
    }
    // The position wraps around for cell 1 only. Cell 0 is then missing.
    assert_eq!(refused(&mut bench, &table(0, &row), &[7, 3, 6, 10, u64::MAX]), (w.rust, 30));
    for bad in [0, NONE] {
        assert_eq!(refused(&mut bench, &heap, &[7, 3, 6, bad, 2]), (w.rust, 4));
        assert_eq!(refused(&mut bench, &heap, &[bad, 3, 6, 10, 2]), (w.rust, 8));
        assert_eq!(refused(&mut bench, &heap, &[7, 3, bad, 10, 2]), (w.rust, 17));
    }
}

/// The rule about streams is a rule of the runtime heap, which holds the
/// streams as bytes. The replay holds words, so the call still returns
/// there. The theorems cover both, so their conditions name the rule.
#[test]
fn only_the_runtime_refuses_a_bad_stream() {
    let w = writers(&program());
    let heap = start();
    // Words into a stream, and a stream into words.
    for (dst, from, fault) in [(4, 8, ModeFault::Byte), (6, 4, ModeFault::Source)] {
        let mut after = heap.clone();
        after[at(dst)].extend(&heap[at(from)]);
        after[at(dst)].push(10);
        check(Bench::new(w.output).call(&heap, &[dst, from]).unwrap(), 0, 14, 18, heap[at(from)].len() + 1, &after);

        let mut runtime = launch_heap(1);
        for (i, words) in heap.iter().enumerate() {
            let handle = literal(i as u64 + 4);
            if i > 1 { assert_eq!(runtime.apply(Kind::Op(12), b"", &[]).unwrap(), Some(handle)); }
            for &word in words { runtime.apply(Kind::Op(16), b"", &[handle, literal(word)]).unwrap(); }
        }
        assert_eq!(runtime.apply(Kind::Op(17), b"", &[literal(dst), literal(from)]), Err(fault));
        assert_eq!(runtime.apply(Kind::Op(17), b"", &[literal(4), literal(6)]), Ok(None));
    }
}

#[test]
fn node_fields_need_a_whole_row_and_two_handles() {
    let w = writers(&program());
    let mut bench = Bench::new(w.fields);
    let row = [2, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10];
    let (names, views) = ([NONE, 6, NONE], [NONE, 7]);
    let heap = node_heap(2, &row, &names, &views);
    let good = [9, 11, 12, 10, 5, 2];
    assert!(bench.call(&heap, &good).is_ok());
    // Cell 10 is read first, so every shorter row stops there.
    for cells in 0..11 {
        assert_eq!(refused(&mut bench, &node_heap(2, &row[..cells], &names, &views), &good), (w.fields, 8));
    }
    // Cell 0 counts from 1. Zero wraps around to the largest position.
    for first in [0, 4, u64::MAX] {
        let mut row = row;
        row[0] = first;
        assert_eq!(refused(&mut bench, &node_heap(2, &row, &names, &views), &good), (w.fields, 21));
    }
    for view in [2, u64::MAX] {
        let mut row = row;
        row[9] = view;
        assert_eq!(refused(&mut bench, &node_heap(2, &row, &names, &views), &good), (w.fields, 33));
    }
    for bad in [0, NONE] {
        assert_eq!(refused(&mut bench, &node_heap(2, &row, &[7, bad, 7], &views), &good), (w.fields, 22));
        assert_eq!(refused(&mut bench, &node_heap(2, &row, &names, &[7, bad]), &good), (w.fields, 34));
    }
    for (i, pc) in [(0, 2), (1, 21), (2, 33), (3, 8)] {
        for bad in [0, NONE] {
            let mut args = good;
            args[i] = bad;
            assert_eq!(refused(&mut bench, &heap, &args), (w.fields, pc), "argument {i}");
        }
    }
}

/// If the name is also the target, the call still returns. The text is then
/// what the target holds at that moment, so the theorems leave it out.
#[test]
fn a_name_that_is_the_target_is_copied_as_it_is_then() {
    let w = writers(&program());
    let mut bench = Bench::new(w.rust);
    let heap = table(0, &[9, 7, 1, 2, 3]);
    let mut after = heap.clone();
    after[at(7)] = text("otherlet v3=m_row(\"otherlet v3=m_row(\"\",3,9,v1,v2,v3);\n");
    after.extend(["let v", "=m_row(\"", "\",", ");"].map(text));
    let cells = after[at(7)].len() - 5 + 17;
    check(bench.call(&heap, &[7, 3, 7, 10, 0]).unwrap(), 0, 178, 297, cells, &after);
}
