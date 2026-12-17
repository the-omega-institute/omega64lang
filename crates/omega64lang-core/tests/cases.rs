use omega64lang_core::{changes, number};
#[test]
fn limits() {
    assert_eq!(number(b"18446744073709551615", 10), Some(u64::MAX));
    assert_eq!(number(b"18446744073709551616", 10), None);
    assert_eq!(number(b"fffFFFFFFFFFFFFF", 16), Some(u64::MAX));
    assert_eq!(number(b"10000000000000000", 16), None);
    for t in ["", "-1", "+1", " 1", "A", "_"] {
        assert_eq!(number(t.as_bytes(), 10), None);
    }
}
#[test]
fn columns() {
    for x in [0, 1, !0, 1 << 63] {
        for y in [0, 1, !0, 1 << 63] {
            assert_eq!(changes(x, y) ^ x, y);
        }
    }
}

#[test]
fn division_conventions_and_word_boundaries() {
    use omega64lang_core::division_proof::eval_division;

    for (x, y, quot, rem, div, modulus) in [
        (1, 1, 0, 1, 1, 0),
        (3, 8, 0, 3, 0, 3),
        (64, 8, 7, 8, 8, 0),
        (65, 8, 8, 1, 8, 1),
        (u64::MAX, 1, u64::MAX - 1, 1, u64::MAX, 0),
        (u64::MAX, u64::MAX, 0, u64::MAX, 1, 0),
        (u64::MAX - 1, u64::MAX, 0, u64::MAX - 1, 0, u64::MAX - 1),
    ] {
        for (opcode, expected) in [(11, quot), (12, rem), (30, div), (31, modulus)] {
            assert_eq!(eval_division(opcode, x, y, 0), Some(expected));
        }
        assert_eq!(quot as u128 * y as u128 + rem as u128, x as u128);
        assert_eq!(div as u128 * y as u128 + modulus as u128, x as u128);
    }
}

#[test]
fn division_rejects_invalid_domains_and_accepts_ordinary_zero() {
    use omega64lang_core::division_proof::eval_division;

    for op in [11, 12, 30, 31] {
        assert_eq!(eval_division(op, u64::MAX, 0, 0), None);
        assert_eq!(eval_division(op, 1, 1, 1), None);
        assert_eq!(eval_division(op, 1, 1, u64::MAX), None);
    }
    for op in [11, 12] {
        assert_eq!(eval_division(op, 0, 1, 0), None);
    }
    for op in [30, 31] {
        assert_eq!(eval_division(op, 0, 1, 0), Some(0));
        assert_eq!(eval_division(op, 0, u64::MAX, 0), Some(0));
    }
    for op in [0, 10, 13, 29, 32, 33, u64::MAX] {
        assert_eq!(eval_division(op, 64, 8, 0), None);
    }
}

#[test]
fn business_label_is_a_single_mnemonic() {
    use omega64lang_core::business_graph::RawNode;
    use omega64lang_core::business_render::check_program;
    let reference = b"// head\nfn main(){\n}\n";
    let node = RawNode { op: 1, refs: 0, x: 0, y: 0, z: 0 };
    for (label, valid) in [
        ("no11", true), ("pinch", true), ("", false), ("pin\"ch", false),
        ("pin\nch", false), ("pin\\ch", false),
    ] {
        let rust = format!("// head\nfn main(){{\nlet v0=m_row(\"{label}\",0,1,0u64,0u64,0u64);\n}}\n");
        assert_eq!(
            check_program(rust.as_bytes(), reference, &[node], &[label.as_bytes()]).is_ok(),
            valid, "{label:?}"
        );
    }
}

#[test]
fn layout_preserves_board_families_and_reports_slots_in_frontend_order() {
    use omega64lang_core::{layout, Layout::*};

    for (op, x, y, z, expected) in [
        (7, Some(Word), Some(Word), Some(Word), Err(3)),
        (7, Some(Word), Some(Word), Some(Prime), Err(1)),
        (7, Some(Prime), Some(Word), Some(Prime), Err(2)),
        (7, None, Some(Prime), None, Ok(Prime)),
        (21, Some(Board), Some(Matrix), None, Err(2)),
        (21, None, None, None, Ok(Board)),
        (21, None, Some(Matrix), None, Ok(Matrix)),
        (25, None, Some(Board), None, Ok(Board)),
        (26, Some(Matrix), None, None, Ok(Matrix)),
        (27, Some(Cell), Some(Cell), None, Ok(Word)),
        (27, Some(Word), Some(Bool), None, Err(2)),
        (28, Some(Board), Some(Word), None, Ok(Board)),
        (29, None, Some(Board), None, Err(2)),
        (22, Some(Bool), Some(Signed), None, Ok(Word)),
        (32, Some(Signed), None, None, Ok(Word)),
        (32, Some(Signed), Some(Signed), None, Err(2)),
    ] {
        assert_eq!(layout(op, x, y, z), expected, "{op} {x:?} {y:?} {z:?}");
    }
}

#[test]
fn graph_views_resolve_only_reference_slots_and_keep_the_first_failed_row() {
    use omega64lang_core::business_graph::{graph_views, RawNode, ViewError, ViewProblem};
    use omega64lang_core::Layout::*;

    let graph = [
        RawNode { op: 3, refs: 0, x: 0, y: 0, z: 0 },
        RawNode { op: 25, refs: 2, x: 0, y: 0, z: 0 },
        RawNode { op: 28, refs: 1, x: 1, y: 0, z: 0 },
        RawNode { op: 4, refs: 1, x: 2, y: 0, z: 0 },
        RawNode { op: 19, refs: 0, x: 0, y: 0, z: 0 },
    ];
    assert_eq!(graph_views(&[]), Ok(vec![]));
    assert_eq!(graph_views(&graph), Ok(vec![Matrix, Matrix, Matrix, Word, Board]));

    let mut bad = graph;
    bad[2].y = 0;
    bad[2].refs = 3;
    bad[3].x = u64::MAX;
    assert_eq!(
        graph_views(&bad),
        Err(ViewError { row: 2, problem: ViewProblem::Layout(2) })
    );
    bad[2].refs = 1;
    assert_eq!(
        graph_views(&bad),
        Err(ViewError { row: 3, problem: ViewProblem::Reference(1) })
    );
    bad[3].x = 3;
    assert_eq!(
        graph_views(&bad),
        Err(ViewError { row: 3, problem: ViewProblem::Reference(1) })
    );
}

#[test]
fn observation_rows_check_prior_values_and_unused_reference_bits() {
    use omega64lang_core::business_graph::{check_observations, Observation, ObservationError::Row, RawNode};
    let zero = RawNode { op: 22, refs: 0, x: u64::MAX, y: 1, z: 0 };
    let sum = RawNode { op: 22, refs: 1, x: 0, y: 2, z: 0 };
    let crt = RawNode { op: 13, refs: 7, x: 1, y: 1, z: 1 };
    let nodes = [zero, sum, crt];
    let goals = [
        Observation { op: 22, x: u64::MAX, y: 1, z: 0, out: 0 },
        Observation { op: 22, x: 0, y: 2, z: 0, out: 2 },
        Observation { op: 13, x: 2, y: 2, z: 2, out: 2 },
    ];
    assert_eq!(check_observations(&nodes, &goals), Ok(()));
    for refs in [5, 8, u64::MAX] {
        let extra = RawNode { refs, ..sum };
        assert_eq!(check_observations(&[zero, extra, crt], &goals), Err(Row(1)));
    }
    for changed in [
        RawNode { x: 1, ..sum }, RawNode { x: u64::MAX, ..sum }, RawNode { op: 26, ..sum },
    ] {
        assert_eq!(check_observations(&[zero, changed, crt], &goals), Err(Row(1)));
    }
    for refs in [3, 5, 6] {
        let wrong = RawNode { refs, ..crt };
        assert_eq!(check_observations(&[zero, sum, wrong], &goals), Err(Row(2)));
    }
    let mut wrong = goals;
    wrong[1].out = 3;
    wrong[2].out = 3;
    assert_eq!(check_observations(&nodes, &wrong), Err(Row(1)));
}

#[test]
fn observation_shape_and_domain_precede_evaluation() {
    use omega64lang_core::business_graph::{check_observations, Observation, ObservationError::*, RawNode};
    let node = RawNode { op: 30, refs: 0, x: 0, y: 1, z: 0 };
    let goal = Observation { op: 30, x: 0, y: 1, z: 0, out: 0 };
    assert_eq!(check_observations(&[], &[]), Err(Shape));
    assert_eq!(check_observations(&[node], &[]), Err(Shape));
    assert_eq!(check_observations(&[], &[goal]), Err(Shape));
    assert_eq!(check_observations(&vec![node; 4096], &vec![goal; 4096]), Ok(()));
    assert_eq!(check_observations(&vec![node; 4097], &vec![goal; 4097]), Err(Shape));
    for (op, y) in [(30, 0), (11, 1), (28, 64), (29, u64::MAX), (34, 1)] {
        let invalid = RawNode { op, y, ..node };
        let invalid_goal = Observation { op, y, ..goal };
        assert_eq!(check_observations(&[invalid], &[invalid_goal]), Err(Row(0)));
    }
}

#[test]
fn bind_source_and_goal_bytes_without_losing_edges_or_padding() {
    use omega64lang_core::business_graph::{Observation, RawNode};
    use omega64lang_core::business_input::bind_inputs;
    let names: [&[u8]; 2] = [b"first", b"second"];
    let nodes = [
        RawNode { op: 1, refs: 0, x: 0, y: 0, z: 0 },
        RawNode { op: 2, refs: 5, x: 0, y: u64::MAX, z: 0 },
    ];
    let expected = [
        Observation { op: 1, x: 0, y: 0, z: 0, out: 0 },
        Observation { op: 2, x: 0, y: u64::MAX, z: 0, out: 42 },
    ];
    let source = b"# skipped\nfirst\t0 00 0x0# next\r\n\nsecond $00\x0c0xfFfFfFfFfFfFfFfF $0";
    let goals = b"first +0 0 00 +0\r\nsecond 0 18446744073709551615 +0 +0042\n";
    let check = |s: &[u8], g: &[u8]| bind_inputs(s, g, &nodes, &expected, &names);
    assert!(check(source, goals));
    for bad in [
        "first 0 0 0\nsecond 0 18446744073709551615 $0",
        "first 0 0 0\nsecond $0 18446744073709551615 0",
        "first 0 0 0\nsecond $1 18446744073709551615 $0",
        "first 0 0 0\nsecond $0 18446744073709551616 $0",
        "first 0 0 0\nsecond $0 18446744073709551615 $0 0",
        "first +0 0 0\nsecond $0 18446744073709551615 $0",
        "first 0 0 0\nfirst $0 18446744073709551615 $0",
        "first 0 0 0",
    ] {
        assert!(!check(bad.as_bytes(), goals), "{bad}");
    }
    for bad in [
        "first 0 0 0 0\nsecond 0 18446744073709551615 0 43",
        "first 0 0 0 0\nsecond 0 18446744073709551615 0 0x2a",
        "first 0 0 0 0\nsecond 0 18446744073709551615 $0 42",
        "first 0 0 0 0\nsecond 0 18446744073709551615 0 42#",
        "first 0 0 0 0\nsecond 0 18446744073709551615 0 42\n\n",
        "first 0 0 0 0\nsecond 0 18446744073709551615 0 42 0",
    ] {
        assert!(!check(source, bad.as_bytes()), "{bad}");
    }
    // The frozen parser selects the first matching mnemonic, even for a
    // caller-supplied table with duplicate entries.
    let duplicate: [&[u8]; 2] = [b"first", b"first"];
    let one = b"first 0 0 0";
    let observation = b"first 0 0 0 0";
    let later_node = RawNode { op: 2, ..nodes[0] };
    let later_goal = Observation { op: 2, ..expected[0] };
    assert!(bind_inputs(one, observation, &nodes[..1], &expected[..1], &duplicate));
    assert!(!bind_inputs(one, observation, &[later_node], &expected[..1], &duplicate));
    assert!(!bind_inputs(one, observation, &nodes[..1], &[later_goal], &duplicate));
    let mut wrong = nodes;
    wrong[1].refs |= 8;
    assert!(!bind_inputs(source, goals, &wrong, &expected, &names));
    assert!(!bind_inputs(source, goals, &nodes[..1], &expected, &names));
    assert!(!bind_inputs(b"", b"", &[], &[], &names));
    let mut limit = source.to_vec();
    limit.resize(524288, b' ');
    assert!(check(&limit, goals));
    limit.push(b' ');
    assert!(!check(&limit, goals));
}
