//! Check the receiver against independent word operations and explicit syntax cases.

#[path = "../../crates/omega64lang-core/src/execute.rs"]
mod oracle_execution;
use oracle_execution::execute as eval;

#[test]
fn scalar_closure_matches_word_oracle_and_reports_the_first_fault() {
    use omega64lang_core::business_graph::{Observation, RawNode};
    use omega64lang_core::scalar_closure::{check, trace_row, Failure};

    let choices = [0, 1, 2, 31, 63, 64, 65, 1 << 63, u64::MAX - 1, u64::MAX];
    for op in 21..=32 {
        for x in choices {
            for y in choices {
                for z in [0, 1] {
                    let y = if op == 32 { 0 } else { y };
                    let node = RawNode { op, refs: 0, x, y, z };
                    let value = eval(op, x, y, z);
                    for out in [value.unwrap_or(0), value.unwrap_or(0) ^ 1] {
                        let result = check(&[node], &[Observation { op, x, y, z, out }]);
                        let want = if value == Some(out) { Ok(()) } else { Err(Failure::Rule(0)) };
                        assert_eq!(result, want, "{op} {x} {y} {z} -> {out}");
                    }
                }
            }
        }
    }

    let (first, a) = trace_row(5, 22, (1, None), (2, None), (0, None), 3);
    let (second, b) = trace_row(5, 22, (3, Some((5, 0))), (3, Some((4, 0))), (0, None), 6);
    assert_eq!((second.refs, second.x, second.y), (1, 0, 3));
    assert_eq!(check(&[first, second], &[a, b]), Ok(()));
    assert_eq!(check(&[], &[]), Err(Failure::Shape));
    assert_eq!(check(&[first], &[]), Err(Failure::Shape));
    assert_eq!(check(&vec![first; 4097], &[]), Err(Failure::Limit));
    assert_eq!(check(&[first, second], &[Observation { out: 4, ..a }, b]), Err(Failure::Rule(0)));
    assert_eq!(check(&[first, second], &[a, Observation { op: 24, x: 9, ..b }]), Err(Failure::Graph(1)));
    assert_eq!(check(&[first, second], &[a, Observation { x: 4, out: 7, ..b }]), Err(Failure::Premise(1)));
    assert_eq!(check(&[first, RawNode { x: 1, ..second }], &[a, b]), Err(Failure::Premise(1)));
    let (with_third_ref, c) = trace_row(5, 22, (1, None), (2, None), (0, Some((5, 0))), 3);
    let zero = Observation { x: 0, y: 0, out: 0, ..a };
    let zero_node = RawNode { x: 0, y: 0, ..first };
    assert_eq!(with_third_ref.refs, 4);
    assert_eq!(check(&[zero_node, with_third_ref], &[zero, c]), Err(Failure::Rule(1)));
}

#[test]
fn all_rule_closure_agrees_with_word_oracle_on_words_and_faults() {
    use omega64lang_core::business_graph::{Observation, RawNode};
    use omega64lang_core::scalar_closure::{check_all, Failure};

    fn agree(op: u64, refs: u64, x: u64, y: u64, z: u64, out: u64) -> bool {
        let node = RawNode { op, refs, x, y, z };
        let observation = Observation { op, x, y, z, out };
        let actual = check_all(&[node], &[observation]);
        // A one-row graph has no earlier target for any of the three reference slots.
        let expected = if refs & 7 != 0 {
            Err(Failure::Premise(0))
        } else if refs != 0 || eval(op, x, y, z) != Some(out) {
            Err(Failure::Rule(0))
        } else {
            Ok(())
        };
        assert_eq!(actual, expected, "{op} {refs} {x} {y} {z} -> {out}");
        actual.is_ok()
    }

    let inputs = [
        (u64::MAX, 0, 0), (u64::MAX, 0, 0), (128, 0, 0), (u64::MAX, 0, 0),
        (u64::MAX, 63, 0), (0x3018555555555555, 0, 0),
        (0x5000000000000402, 0x4000000100000, 0x401),
        (0x5000000000000402, 0x4000000100000, 0x401),
        (0x8000800080008000, 0x8000800080008000, 0),
        (0x00020001fffe0003, 0x000000010002ffff, 3),
        (u64::MAX, u64::MAX, 0), (u64::MAX, u64::MAX, 0), (2, 3, 4),
        (12200160415121876738, 7540113804746346429, 0),
        (63, 42, 0), (2, 7, 0), (63, 0, 0), (42, 0, 0), (0, 0, 0),
        (u64::MAX, 0, 0), (1, u64::MAX, 0), (u64::MAX, 1, 0), (u64::MAX, u64::MAX, 0),
        (0, 1, 0), (u64::MAX, 1, 0), (0, u64::MAX, 0), (u64::MAX, 1, 0),
        (1, 63, 0), (u64::MAX, 63, 0), (u64::MAX, 1, 0),
        (u64::MAX, u64::MAX, 0), (1 << 63, 0, 0),
        (0x8000800080008000, 0x8000800080008000, 3),
    ];

    let edges = [0, 1, 2, 3, 7, 8, 31, 32, 63, 64, 511, 512, 1 << 59, u64::MAX];
    for (i, &(x, y, z)) in inputs.iter().enumerate() {
        let op = i as u64 + 1;
        let out = eval(op, x, y, z).unwrap();
        let replay = omega64lang_core::business_graph::replay_value;
        assert_eq!(replay(op, x, y, z).map(|v| v.0), Some(out));
        assert!(agree(op, 0, x, y, z, out));
        for bit in 0..64 {
            assert!(!agree(op, 0, x, y, z, out ^ (1 << bit)));
        }
        for refs in [1, 2, 4, 8, u64::MAX] {
            assert!(!agree(op, refs, x, y, z, out));
        }
        for a in edges {
            for b in edges {
                for (x, y, z) in [(a, b, z), (x, a, b), (a, y, b)] {
                    let expected = eval(op, x, y, z);
                    assert_eq!(replay(op, x, y, z).map(|v| v.0), expected, "{op} {x} {y} {z}");
                    let out = expected.unwrap_or(0);
                    agree(op, 0, x, y, z, out);
                    agree(op, 0, x, y, z, out ^ 1);
                }
            }
        }
    }
    assert!(!agree(0, 0, 0, 0, 0, 0));
    assert!(!agree(34, 0, 0, 0, 0, 0));
}

#[test]
fn compare_receiver_rows_and_faults() {
    use omega64lang_core::business_input::{read_inputs, InputError, NAMES};

    const OPS: [&str; 33] = [
        "pinch", "coherence", "transpose", "count", "zoom", "eyes", "step", "hit",
        "dot", "spin", "quot", "rem", "crt", "tick", "plane", "cell", "shell",
        "conj", "no11", "shadow", "meet", "plus", "times", "minus", "and", "or",
        "xor", "shl", "shr", "div", "mod", "neg", "mulq",
    ];
    assert_eq!(NAMES, OPS);
    let table = NAMES.map(str::as_bytes);
    for (i, op) in OPS.into_iter().chain(["invalid", ""]).enumerate() {
        let code = i as u64 + 1;
        // Source slots allow references and hex. Goals only allow unsigned decimal.
        for (literal, operand, output) in [
            ("0", Some((0, 0)), Some(0)),
            ("1", Some((0, 1)), Some(1)),
            ("0xff", Some((0, 255)), None),
            ("0X0", None, None),
            ("$0", Some((1, 0)), None),
            ("$1", Some((1, 1)), None),
            ("+1", None, Some(1)),
            ("0x10000000000000000", None, None),
            ("18446744073709551615", Some((0, u64::MAX)), Some(u64::MAX)),
            ("18446744073709551616", None, None),
            ("\u{000b}", None, None),
            ("", None, None),
        ] {
            for tail in ["", "\r\n", "# tail", " 1", "\n\n"] {
                let s = format!("# comment\n {op}\t{literal} 0 1{tail}");
                let g = format!("{op} 1 0 1 {literal}{tail}");
                // With the empty literal, the extra token fills the last slot.
                let fills = literal.is_empty() && tail == " 1";
                let source = if i >= OPS.len() {
                    None
                } else if fills {
                    Some((code, 0, 0, 1, 1))
                } else if tail == " 1" {
                    None
                } else {
                    operand.map(|(refs, x)| (code, refs, x, 0, 1))
                };
                let actual = read_inputs(s.as_bytes(), b"", &table).map(|(rows, goals)| {
                    assert_eq!((rows.len(), goals.len()), (1, 0));
                    let n = rows[0];
                    (n.op, n.refs, n.x, n.y, n.z)
                });
                assert_eq!(actual, source.ok_or((false, InputError::Syntax(2))), "{s:?}");

                let goal = if i >= OPS.len() || tail == "# tail" {
                    None
                } else if fills {
                    Some(1)
                } else if tail == " 1" {
                    None
                } else {
                    output
                };
                let expected = match goal {
                    None => Err((true, InputError::Syntax(1))),
                    Some(_) if tail == "\n\n" => Err((true, InputError::Syntax(2))),
                    Some(out) => Ok((code, 1, 0, 1, out)),
                };
                let actual = read_inputs(b"", g.as_bytes(), &table).map(|(rows, goals)| {
                    assert_eq!((rows.len(), goals.len()), (0, 1));
                    let n = goals[0];
                    (n.op, n.x, n.y, n.z, n.out)
                });
                assert_eq!(actual, expected, "{g:?}");
            }
        }
    }
}

#[test]
fn six_state_controller_matches_the_reference_instruction_words() {
    use omega64lang_core::business_graph::check_observations;
    use omega64lang_core::business_input::{read_inputs, NAMES};

    // WordNetwork/Simulation.lean and Tape.lean at TrureTuring 97f650907fa0162a9dc1b63fa9c98b0c7eeb052c.
    // One row per state, in scanned-symbol order: blank, zero, one, separator.
    let instructions = [
        [(0, 7), (0, 6), (0, 5), (1, 8)],
        [(4, 10), (1, 10), (0, 10), (1, 8)],
        [(2, 7), (4, 5), (2, 5), (4, 7)],
        [(4, 8), (3, 10), (1, 9), (3, 8)],
        [(2, 5), (5, 10), (5, 5), (4, 11)],
        [(0, 13), (4, 10), (3, 5), (0, 10)],
    ];
    let (nodes, goals) = read_inputs(
        include_bytes!("../six-state-controller.o64"),
        include_bytes!("../six-state-controller.goal"),
        &NAMES.map(str::as_bytes),
    )
    .unwrap();

    assert_eq!(nodes.len(), 6 * 4 * 28);
    assert_eq!(check_observations(&nodes, &goals), Ok(()));
    for (state, row) in instructions.into_iter().enumerate() {
        for (symbol, (next, opcode)) in row.into_iter().enumerate() {
            let first = 28 * (4 * state + symbol);
            assert_eq!((nodes[first].refs, nodes[first].x), (0, state as u64));
            assert_eq!((nodes[first + 1].refs, nodes[first + 1].x), (0, symbol as u64));
            assert_eq!(
                (goals[first + 21].out, goals[first + 27].out),
                (next, opcode),
                "state {state}, symbol {symbol}"
            );
        }
    }
}
