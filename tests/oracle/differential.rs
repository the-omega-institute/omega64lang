//! Historical comparison only. Production bootstrap has no dependency on this workspace.

#[test]
fn scalar_closure_matches_frozen_word_relations_and_reports_the_first_fault() {
    use omega64lang_core::business_graph::{Observation, RawNode};
    use omega64lang_core::scalar_closure::{check, trace_row, Failure};
    use omega64mm0_core::{check_closed, eval, Goal, Node, CLOSED};

    let choices = [0, 1, 2, 31, 63, 64, 65, 1 << 63, u64::MAX - 1, u64::MAX];
    for op in 21..=32 {
        for x in choices {
            for y in choices {
                for z in [0, 1] {
                    let y = if op == 32 { 0 } else { y };
                    let node = RawNode { op, refs: 0, x, y, z };
                    let frozen = Node { op, refs: 0, x, y, z };
                    let value = eval(op, x, y, z);
                    for out in [value.unwrap_or(0), value.unwrap_or(0) ^ 1] {
                        let witness = [CLOSED, 1, op, 0, x, y, z, x ^ out];
                        let result = check(&[node], &[Observation { op, x, y, z, out }]);
                        let want = check_closed(&[frozen], &[Goal { op, x, y, z, out }], &witness);
                        assert_eq!(result.is_ok(), want.is_ok(), "{op} {x} {y} {z} -> {out}");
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
fn all_rule_closure_agrees_with_frozen_checker_on_words_and_faults() {
    use omega64lang_core::business_graph::{Observation, RawNode};
    use omega64lang_core::scalar_closure::check_all;
    use omega64mm0_core::{check_closed, eval, Goal, Node, CLOSED};

    fn agree(op: u64, refs: u64, x: u64, y: u64, z: u64, out: u64) -> bool {
        let node = RawNode { op, refs, x, y, z };
        let observation = Observation { op, x, y, z, out };
        let frozen_node = Node { op, refs, x, y, z };
        let frozen_goal = Goal { op, x, y, z, out };
        let proof = [CLOSED, 1, op, refs, x, y, z, x ^ out];
        let actual = check_all(&[node], &[observation]);
        let expected = check_closed(&[frozen_node], &[frozen_goal], &proof);
        assert_eq!(format!("{actual:?}"), format!("{expected:?}"), "{op} {refs} {x} {y} {z} -> {out}");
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
    use omega64mm0_core::{input, OPS};

    assert_eq!(NAMES, OPS);
    let table = NAMES.map(str::as_bytes);
    let convert = |error| match error {
        input::Error::Syntax(line) => InputError::Syntax(line),
        input::Error::Limit => InputError::Limit,
    };
    for op in OPS.into_iter().chain(["invalid", ""]) {
        for literal in ["0", "1", "0xff", "0X0", "$0", "$1", "+1", "0x10000000000000000",
                        "18446744073709551615", "18446744073709551616", "\u{000b}", ""] {
            for tail in ["", "\r\n", "# tail", " 1", "\n\n"] {
                let s = format!("# comment\n {op}\t{literal} 0 1{tail}");
                let g = format!("{op} 1 0 1 {literal}{tail}");
                for (source, goals) in [(s.as_bytes(), &b""[..]), (&b""[..], g.as_bytes())] {
                    let expected = input::program(source).map_err(|e| (false, convert(e)))
                        .and_then(|a| input::goals(goals).map(|b| (a, b)).map_err(|e| (true, convert(e))));
                    let actual = read_inputs(source, goals, &table);
                    match (expected, actual) {
                        (Err(a), Err(b)) => assert_eq!(a, b),
                        (Ok((a, b)), Ok((x, y))) => {
                            assert_eq!((a.len(), b.len()), (x.len(), y.len()));
                            for (n,m) in a.iter().zip(x) {
                                assert_eq!((n.op,n.refs,n.x,n.y,n.z), (m.op,m.refs,m.x,m.y,m.z));
                            }
                            for (n,m) in b.iter().zip(y) {
                                assert_eq!((n.op,n.x,n.y,n.z,n.out), (m.op,m.x,m.y,m.z,m.out));
                            }
                        }
                        _ => panic!("disagreement on {source:?} and {goals:?}"),
                    }
                }
            }
        }
    }
}
