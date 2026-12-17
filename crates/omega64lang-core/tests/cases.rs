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
