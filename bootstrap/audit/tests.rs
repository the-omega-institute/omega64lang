use super::{audit, compare, source};

const SELF: &[u8] = br#"fn main | : `program.rs` 1 save `program.nodes` 1 save 0 ;
"#;

#[test]
fn positions_and_argument_wiring_follow_original_bytes() {
    let source =
        b"# initial comment\r\nfn pair x y | a :\r x >a y a minus ;\nfn main | : 4 7 pair ;\n";
    let program = source::parse(source).unwrap();
    let (rust, nodes) = source::render(&program, source, 4096).unwrap();
    assert_eq!(rust, b"// o64 user functions\nfn f0(h:&mut H){\nlet mut r=[0u64;3];\nr[1]=h.take();\nr[0]=h.take();\nh.p(r[0]);\nr[2]=h.take();\nh.p(r[1]);\nh.p(r[2]);\nh.op(1);\n}\nfn f1(h:&mut H){\nlet mut r=[0u64;0];\nh.p(4);\nh.p(7);\nf0(h);\n}\nfn main(){run(f1);}\n");
    assert_eq!(nodes, b"19 fn 0 2 3\n38 get 0\n40 set 2\n43 get 1\n45 get 2\n47 op 1\n53 ;\n55 fn 1 0 0\n67 push 4\n69 push 7\n71 call 0\n76 ;\n");
}

#[test]
fn rejects_bad_control_and_slot_wiring() {
    for invalid in [
        "fn main | : 1 2 if end ;",
        "fn main | : if 0 end 0 ;",
        "fn main | : 0 break ;",
        "fn main | : 0 >absent 0 ;",
        "fn main | : main ;",
        "fn main | len : 0 ;",
        "fn main | : `unclosed ;",
        "fn main | : 18446744073709551616 ;",
    ] {
        assert!(source::parse(invalid.as_bytes()).is_err(), "{invalid}");
    }
}

#[test]
fn unreachable_control_keeps_nodes_and_elides_rust_statements() {
    let input = b"fn main | : loop 1 if 0 return else 0 return end break end 9 ;";
    let funcs = source::parse(input).unwrap();
    let (rust, nodes) = source::render(&funcs, input, 4096).unwrap();
    let rust = String::from_utf8(rust).unwrap();
    let nodes = String::from_utf8(nodes).unwrap();
    assert_eq!(rust.matches("return;").count(), 2);
    assert!(!rust.contains("break;"));
    assert!(!rust.contains("h.p(9)"));
    assert!(nodes.lines().any(|line| line.ends_with(" break")));
    assert!(nodes.lines().any(|line| line.ends_with(" push 9")));
    assert!(source::parse(b"fn main | : 0 return 1 plus ;").is_err());
}

#[test]
fn control_precedes_stack_fault_and_elides_unchosen_edges() {
    use omega64lang_core::control::{call_frame, control_meter, next_pc, Control, Fault};

    assert_eq!(control_meter(Control::If, 0, 0), (0, Some(Fault::Fuel)));
    assert_eq!(control_meter(Control::If, 1, 0), (1, Some(Fault::Stack)));
    assert_eq!(control_meter(Control::Return, 0, 1), (0, None));
    assert_eq!(next_pc(2, 7, Some(5), false, false), Some(3));
    assert_eq!(next_pc(2, 7, Some(5), true, false), Some(5));
    assert_eq!(next_pc(5, 7, Some(2), true, true), Some(2));
    assert_eq!(next_pc(2, 7, Some(7), false, false), None);
    assert_eq!(next_pc(5, 7, Some(2), true, false), None);
    assert_eq!(call_frame(2, 1, 2, 127, 0, 3), Some((1, 1)));
    assert_eq!(call_frame(2, 1, 2, 128, 0, 3), None);
    assert_eq!(call_frame(2, 2, 2, 1, 0, 3), None);
}

#[test]
fn replay_requires_self_outputs_and_zero_return() {
    for (input, expected) in [
        (SELF, "replay -> program.rs"),
        (b"fn main | : 7 ;".as_slice(), "main returned 7"),
        (
            b"fn main | : 0 ;".as_slice(),
            "replay did not save program.rs",
        ),
    ] {
        let program = source::parse(input).unwrap();
        let (user_rust, nodes) = source::render(&program, input, 4096).unwrap();
        let rust = [b"// runtime\n".as_slice(), &user_rust].concat();
        assert!(audit(input, &rust, &nodes)
            .err()
            .unwrap()
            .contains(expected));
    }
}

#[test]
fn mismatch_reports_first_byte_even_with_identical_lengths() {
    assert!(compare("nodes", b"get 0", b"get 1")
        .unwrap_err()
        .contains("byte 4"));
}

#[test]
fn byte_comparison_reports_the_end_of_either_prefix() {
    assert!(compare("nodes", b"same\n", b"same\n").is_ok());
    let shorter = compare("nodes", b"same\nrest", b"same\n").unwrap_err();
    assert!(shorter.contains("line 2, byte 5: expected 0x72, got EOF"));
    let longer = compare("nodes", b"same\n", b"same\nrest").unwrap_err();
    assert!(longer.contains("line 2, byte 5: expected EOF, got 0x72"));
}

#[test]
fn stack_quota_and_segment_bounds_reject_overflow() {
    use omega64lang_core::audit_rules::{charge_used, segment_fits, stack_after, K5_ROWS};

    assert_eq!(stack_after(128, 2, 2, 128), Some(128));
    assert_eq!(stack_after(128, 2, 3, 128), None);
    assert_eq!(stack_after(0, 1, 1, 128), None);
    assert_eq!(stack_after(usize::MAX, 0, 1, usize::MAX), None);
    assert_eq!(charge_used(32, 24, 8), Some(32));
    assert_eq!(charge_used(32, 24, 9), None);
    assert_eq!(charge_used(usize::MAX, usize::MAX, 1), None);
    assert!(segment_fits(K5_ROWS - 8, 8));
    assert!(!segment_fits(K5_ROWS - 7, 8));
    assert!(!segment_fits(usize::MAX, 1));
}

#[test]
fn artifact_read_preserves_bytes_and_enforces_exact_limit() {
    use std::io::Write as _;

    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!("omega64-audit-{}-{stamp}", std::process::id()));
    let raw = b"a\r\n\0\xff";
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    file.write_all(raw).unwrap();
    drop(file);
    let at_limit = super::read(&path, raw.len());
    let over_limit = super::read(&path, raw.len() - 1);
    std::fs::remove_file(&path).unwrap();

    assert_eq!(at_limit.unwrap(), raw);
    assert!(over_limit.unwrap_err().ends_with("exceeds 4 bytes"));
}

#[test]
fn literal_encoding_keeps_source_offsets_and_matches_exact_limit() {
    let input = b"fn main | : `a #` drop 0 ;\n";
    let program = source::parse(input).unwrap();
    let (rust, nodes) = source::render(&program, input, 4096).unwrap();
    assert_eq!(nodes, b"0 fn 0 0 0\n12 text 3\n18 op 22\n23 push 0\n25 ;\n");
    assert!(rust
        .windows(b"h.text(&[97,32,35,]);\n".len())
        .any(|line| line == b"h.text(&[97,32,35,]);\n"));
    assert_eq!(
        source::render(&program, input, rust.len()).unwrap(),
        (rust.clone(), nodes)
    );
    assert!(source::render(&program, input, rust.len() - 1).is_err());
}

#[test]
fn arithmetic_replay_matches_unsigned_boundaries() {
    use super::k5::{Trace, Word};

    let mut trace = Trace::new();
    for (x, y) in [
        (0u64, 0u64),
        (u64::MAX, 1),
        (1, u64::MAX),
        (1 << 63, 63),
        (1, 64),
    ] {
        for (op, expected) in [
            (0, x.wrapping_add(y)),
            (1, x.wrapping_sub(y)),
            (2, x.wrapping_mul(y)),
            (5, if y < 64 { x << y } else { 0 }),
            (6, if y < 64 { x >> y } else { 0 }),
            (10, u64::from(x == y)),
            (11, u64::from(x < y)),
        ] {
            assert_eq!(
                trace
                    .numeric(op, Word::from(x), Word::from(y))
                    .unwrap()
                    .value,
                expected
            );
        }
    }
    let mut word = Word::from(0);
    for _ in 0..4100 {
        word = trace.numeric(0, word, Word::from(1)).unwrap();
    }
    assert_eq!(word.value, 4100);
    let stats = trace.finish().unwrap();
    assert_eq!(stats.segments, 2);
    assert_eq!(stats.scalar_segments, 2);
    assert_eq!(stats.scalar_rows, stats.rows);
    assert_eq!(stats.peak_rows, 4096);
    assert!(stats.edges > 4096);
}

#[test]
fn k5_rejects_a_false_result_and_bad_reference() {
    use super::k5::Trace;

    let mut trace = Trace::new();
    trace.row(22, [1.into(), 2.into(), 0.into()], 4);
    assert!(trace.finish().unwrap_err().contains("Rule(0)"));

    let mut trace = Trace::new();
    let first = trace.row(22, [1.into(), 2.into(), 0.into()], 3);
    let mut wrong = first;
    wrong.value = 4;
    trace.row(22, [wrong, 1.into(), 0.into()], 5);
    assert!(trace.finish().unwrap_err().contains("Premise(1)"));
}

#[test]
fn replay_value_distinguishes_invalid_calls_and_preserves_reserved_slots() {
    use omega64lang_core::business_graph::replay_value;

    assert_eq!(replay_value(22, u64::MAX, 1, 0), Some((0, 2)));
    assert_eq!(replay_value(22, u64::MAX, 1, 1), None);
    assert_eq!(replay_value(19, 0, 0, 0).unwrap().1, 0);
    assert_eq!(replay_value(19, 1, 0, 0), None);
    assert_eq!(replay_value(32, 0, 0, 0), Some((0, 1)));
    assert_eq!(replay_value(32, 0, 1, 0), None);
    assert_eq!(replay_value(13, 2, 3, 4), Some((59, 3)));
    assert_eq!(replay_value(13, 2, 3, 5), None);
    assert_eq!(replay_value(0, 0, 0, 0), None);
    assert_eq!(replay_value(u64::MAX, 0, 0, 0), None);
}

#[test]
fn raw_replay_keeps_zero_edges_only_in_used_slots() {
    use super::k5::Trace;

    let mut trace = Trace::new();
    let zero = trace.numeric(0, 0.into(), 0.into()).unwrap();
    let value = trace.raw(false, 32, zero, zero, zero).unwrap();
    assert_eq!(value.value, 0);
    let valid = trace.raw(true, 13, zero, value, zero).unwrap();
    assert_eq!(valid.value, 1);
    let bad = trace.raw(false, 22, zero, zero, valid).unwrap();
    assert_eq!(bad.value, 0);
    assert_eq!(trace.raw(true, 19, valid, zero, zero).unwrap().value, 0);
    trace.raw(true, 19, zero, zero, zero).unwrap();
    trace.raw(false, 22, bad, valid, zero).unwrap();
    let stats = trace.finish().unwrap();
    assert_eq!((stats.rows, stats.edges, stats.raw_invalid), (5, 4, 2));
}

#[test]
fn mixed_closure_checks_original_rows_in_order() {
    use super::k5::Trace;

    let mut trace = Trace::new();
    let first = trace.row(22, [1.into(), 2.into(), 0.into()], 3);
    let population = trace.raw(false, 4, first, 0.into(), 0.into()).unwrap();
    let last = trace.numeric(0, population, first).unwrap();
    assert_eq!(last.value, 5);
    let stats = trace.finish().unwrap();
    assert_eq!((stats.rows, stats.edges, stats.segments), (3, 3, 1));
    assert_eq!((stats.scalar_rows, stats.scalar_segments), (0, 0));

    let mut trace = Trace::new();
    trace.row(4, [3.into(), 0.into(), 0.into()], 2);
    trace.row(22, [1.into(), 2.into(), 0.into()], 4);
    assert!(trace.finish().unwrap_err().contains("Rule(1)"));

    let mut trace = Trace::new();
    let word = trace.raw(false, 22, 1.into(), 2.into(), 0.into()).unwrap();
    assert_eq!(word.value, 3);
    let stats = trace.finish().unwrap();
    assert_eq!((stats.rows, stats.scalar_rows), (1, 0));
}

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
fn replay_follows_nested_flow_and_buffer_effects() {
    use super::replay::replay;

    let input = br#"
fn sub x y | : x y minus ;
fn main | index data copy :
    mode 3 eq 2 len 3 len plus 0 eq meet if
        `a #` >data
    else `incorrect mode or inputs` fail end
    loop
        loop break end
        index 3 eq if break end
        data index 65 plus push
        index 1 plus >index
    end
    data 3 3 slice >copy
    copy copy cat
    copy 5 cut
    copy 1 97 put
    copy 9 4 sub num
    22 1 2 0 eval 3 eq if
        `program.rs` copy save
    else `bad eval` fail end
    30 1 0 0 valid if `invalid div accepted` fail end
    `program.nodes` 1 save
    0 return 1
;
"#;
    let functions = source::parse(input).unwrap();
    let result = replay(&functions, input, 500_000_000).unwrap();
    assert_eq!(result.files["program.rs"], b"AaCAB5");
    assert_eq!(result.files["program.nodes"], input);
    assert!(result.k5.rows > 20);
    assert!(result.k5.edges > 10);
    assert_eq!(result.k5.raw_invalid, 1);
}

#[test]
fn replay_bounds_a_loop_and_rejects_bad_buffer_access() {
    use super::replay::replay;

    let looping = b"fn main | : loop end 0 ;";
    let functions = source::parse(looping).unwrap();
    assert!(replay(&functions, looping, 100)
        .err()
        .unwrap()
        .contains("tick limit"));
    let invalid = b"fn main | : 2 0 get ;";
    let functions = source::parse(invalid).unwrap();
    assert!(replay(&functions, invalid, 100)
        .err()
        .unwrap()
        .contains("offset"));
}

#[test]
fn rejects_coordinated_generated_edits_against_the_original() {
    let input = b"fn main | v : 37 >v v ;\n";
    let rust = b"// runtime\n// o64 user functions\nfn f0(h:&mut H){\nlet mut r=[0u64;1];\nh.p(37);\nr[0]=h.take();\nh.p(r[0]);\n}\nfn main(){run(f0);}\n";
    let nodes = b"0 fn 0 0 1\n14 push 37\n17 set 0\n20 get 0\n22 ;\n";
    let functions = source::parse(input).unwrap();
    super::check_binding(&functions, input, rust, nodes).unwrap();
    let rewired = String::from_utf8_lossy(nodes).replace("get 0", "get 1");
    let altered_rust = String::from_utf8_lossy(rust).replace("h.p(r[0]);", "h.p(r[1]);");
    assert!(super::check_binding(
        &functions,
        input,
        altered_rust.as_bytes(),
        rewired.as_bytes()
    )
    .unwrap_err()
    .contains("program.nodes"));
    assert!(
        super::check_binding(&functions, input, altered_rust.as_bytes(), nodes)
            .unwrap_err()
            .contains("program.rs")
    );
    let changed = b"fn main | v : 38 >v v ;\n";
    let changed_functions = source::parse(changed).unwrap();
    assert!(super::check_binding(&changed_functions, changed, rust, nodes).is_err());
}

#[test]
fn rejects_v1_and_requires_a_standalone_user_function_marker() {
    let input = b"fn main | : 0 ;\n";
    let program = source::parse(input).unwrap();
    let nodes = b"0 fn 0 0 0\n12 push 0\n14 ;\n";
    let body = b"fn f0(h:&mut H){\nlet mut r=[0u64;0];\nh.p(0);\n}\nfn main(){run(f0);}\n";
    let valid = [b"// runtime\n// o64 user functions\n".as_slice(), body].concat();
    super::check_binding(&program, input, &valid, nodes).unwrap();
    let legacy = b"use omega_host::H;\nfn f0(h:&mut H){\nlet mut r=[0u64;0];\nh.p(0);\n}\nfn main(){omega_host::run(f0);}\n";
    assert!(audit(input, legacy, nodes)
        .err()
        .unwrap()
        .contains("legacy"));
    for prefix in [
        b"// runtime // o64 user functions\n".as_slice(),
        b"// o64 user functions\n",
        b"// runtime\n// o64 user functions extra\n",
        b"use omega_host::H;\n// o64 user functions\n",
    ] {
        assert!(super::check_binding(&program, input, &[prefix, body].concat(), nodes).is_err());
    }
}

#[test]
fn replay_catches_runtime_prefix_tampering_at_first_byte() {
    let input = b"fn main | r : buf >r r 65 push r 10 push `program.rs` r save `program.nodes` 1 save 0 ;\n";
    let program = source::parse(input).unwrap();
    let (user_rust, nodes) = source::render(&program, input, 4096).unwrap();
    let rust = [b"B\n".as_slice(), &user_rust].concat();
    super::check_binding(&program, input, &rust, &nodes).unwrap();
    let error = audit(input, &rust, &nodes).err().unwrap();
    assert!(
        error.contains("replay -> program.rs: line 1, byte 0: expected 0x41, got 0x42"),
        "{error}"
    );
}

#[test]
fn multiline_text_uses_exact_payload_bytes_and_source_offsets() {
    let input = b"fn main | : @x\r\n\t#`{}@ drop @@ drop 0 ;\n";
    let program = source::parse(input).unwrap();
    let (rust, nodes) = source::render(&program, input, 4096).unwrap();
    assert_eq!(
        nodes,
        b"0 fn 0 0 0\n12 text 8\n23 op 22\n28 text 0\n31 op 22\n36 push 0\n38 ;\n"
    );
    assert_eq!(rust, b"// o64 user functions\nfn f0(h:&mut H){\nlet mut r=[0u64;0];\nh.text(&[120,13,10,9,35,96,123,125,]);\nh.op(22);\nh.text(&[]);\nh.op(22);\nh.p(0);\n}\nfn main(){run(f0);}\n");
    for invalid in [
        b"fn main | : @open ;".as_slice(),
        b"fn main | : @a@drop 0 ;",
        b"fn main | : @a@b@ drop 0 ;",
        b"fn main | : @\x0ba@ drop 0 ;",
        b"fn main | : @\x7fa@ drop 0 ;",
        b"fn main | : @\xc3\xa9@ drop 0 ;",
        b"fn main | : `a\nb` drop 0 ;",
    ] {
        assert!(source::parse(invalid).is_err(), "{invalid:?}");
    }
}

#[test]
fn rejects_invalid_utf8_even_when_it_occurs_in_a_comment() {
    assert!(source::parse(b"# \xff\nfn main | : 0 ;").is_err());
}

#[test]
fn call_depth_bound_also_applies_to_unreachable_calls() {
    use std::fmt::Write as _;

    let mut input = String::from("fn f0 | : 0 ;\n");
    for id in 1..127 {
        writeln!(input, "fn f{id} | : f{} ;", id - 1).unwrap();
    }
    let main = "fn main | : 0 return f126 ;\n";
    assert!(source::parse(format!("{input}{main}").as_bytes()).is_ok());
    assert!(source::parse(
        format!("{input}fn f127 | : f126 ;\nfn main | : 0 return f127 ;\n").as_bytes()
    )
    .err()
    .unwrap()
    .contains("call depth"));
}

// A small, test-only trusted artifact leaves each structural branch observable.
const BUSINESS_TRUSTED: &[u8] = b"// independently selected prefix\nfn main(){\n}\n";
const BUSINESS_SOURCE: &[u8] =
    b"# source with a hexadecimal literal\nplus 0x29 1 0\nplus 42 0 0\nminus $0 42 0\ncrt 1 3 $2\n";
const BUSINESS_GOALS: &[u8] = b"plus 41 1 0 42\nplus 42 0 0 42\nminus 42 42 0 0\ncrt 1 3 0 55\n";
const BUSINESS_RUST: &str = concat!(
    "// independently selected prefix\n",
    "fn main(){\n",
    "let v0=m_row(\"plus\",0,22,41u64,1u64,0u64);\n",
    "let v1=m_row(\"plus\",1,22,42u64,0u64,0u64);\n",
    "let v2=m_row(\"minus\",2,24,v0,42u64,0u64);\n",
    "let v3=m_row(\"crt\",3,13,1u64,3u64,v2);\n",
    "}\n",
);

fn check_example(rust: &[u8]) -> Result<(), String> {
    super::business::check_business(BUSINESS_SOURCE, BUSINESS_GOALS, rust, BUSINESS_TRUSTED).map(|_| ())
}

#[test]
fn business_accepts_canonical_rows_with_all_three_slots() {
    check_example(BUSINESS_RUST.as_bytes()).unwrap();
}

#[test]
fn business_reports_first_byte_and_node_for_rewired_or_modified_rows() {
    for (from, to, row, offset_in_field) in [
        ("v0,42u64", "v1,42u64", 2, 1),
        ("v0,42u64", "42u64,v0", 2, 0),
        ("v0,42u64", "v0,41u64", 2, 4),
        ("3u64,v2", "3u64,v1", 3, 6),
        ("minus\",2,24", "minus\",2,22", 2, 10),
        ("let v2=m_row", "let v2=42;//", 2, 7),
        ("let v2=m_row", "let v9=m_row", 2, 5),
        ("minus\",2,24", "times\",2,24", 2, 0),
        ("minus\",2,24", "minus\",7,24", 2, 7),
    ] {
        let mutant = BUSINESS_RUST.replacen(from, to, 1);
        let offset = BUSINESS_RUST.find(from).unwrap() + offset_in_field;
        let error = check_example(mutant.as_bytes()).unwrap_err();
        assert!(
            error.contains(&format!("row {row}: line {}, byte {offset}:", row + 3)),
            "{error}"
        );
    }
}

#[test]
fn business_prefix_diagnostics_only_disclose_the_position() {
    let changed = BUSINESS_RUST.replace("selected prefix", "altered prefix");
    assert_eq!(
        check_example(changed.as_bytes()).unwrap_err(),
        "trusted business prefix: line 1, byte 17: mismatch"
    );
}

#[test]
fn business_rejects_prefix_entry_and_tail_changes() {
    let rust = BUSINESS_RUST.as_bytes();
    for (candidate, expected) in [
        (
            BUSINESS_RUST.replace("selected prefix", "altered prefix"),
            "trusted business prefix: line 1, byte 17",
        ),
        (
            BUSINESS_RUST.replace("fn main(){", "fn other(){"),
            "business entry: line 2",
        ),
        (
            BUSINESS_RUST.replace("let v1=", "let _ = 7;\nlet v1="),
            "business Rust row 1",
        ),
        (
            BUSINESS_RUST.replace("let v1=", "// extra\nlet v1="),
            "business Rust row 1",
        ),
        (
            BUSINESS_RUST.replace("let v0=", "let v0 ="),
            "business Rust row 0",
        ),
        (BUSINESS_RUST.to_owned() + "// trailing\n", "expected EOF"),
    ] {
        let error = check_example(candidate.as_bytes()).unwrap_err();
        assert!(error.contains(expected), "{error}");
    }
    for end in [0, 17, 52, rust.len() - 1] {
        let error = check_example(&rust[..end]).unwrap_err();
        assert!(error.contains("got EOF"), "{error}");
    }
    for trusted in [
        b"fn main(){\n}\n".as_slice(),
        b"// no entry\n",
        b"a\nfn main(){\n}\nfn main(){\n}\n",
    ] {
        let error = super::business::check_business(BUSINESS_SOURCE, BUSINESS_GOALS, rust, trusted)
            .unwrap_err();
        assert!(error.contains("trusted business program"), "{error}");
    }
}

#[test]
fn business_rejects_bad_sources_and_goals_even_when_rust_is_unchanged() {
    let check = |src, goals| {
        super::business::check_business(src, goals, BUSINESS_RUST.as_bytes(), BUSINESS_TRUSTED)
            .unwrap_err()
    };
    assert!(check(b"unknown 0 0 0\n", BUSINESS_GOALS).contains("source syntax at line 1"));
    assert!(check(b"# comment\xff\nplus 1 2 0\n", BUSINESS_GOALS).contains("invalid UTF-8"));
    assert!(check(BUSINESS_SOURCE, b"plus 41 1 0 42\n").contains("row 1"));
    let extra = [BUSINESS_GOALS, b"plus 41 1 0 42\n"].concat();
    assert!(check(BUSINESS_SOURCE, &extra).contains("row 4"));
    let wrong = std::str::from_utf8(BUSINESS_GOALS).unwrap().replacen(
        "plus 41 1 0 42",
        "plus 41 1 0 43",
        1,
    );
    assert!(check(BUSINESS_SOURCE, wrong.as_bytes()).contains("Rule(0)"));
}

#[test]
fn business_requires_prior_references_and_language_layout() {
    let rust = BUSINESS_RUST.replace("3u64,v2", "3u64,v3");
    let source = std::str::from_utf8(BUSINESS_SOURCE)
        .unwrap()
        .replace("crt 1 3 $2", "crt 1 3 $3");
    let error = super::business::check_business(
        source.as_bytes(),
        BUSINESS_GOALS,
        rust.as_bytes(),
        BUSINESS_TRUSTED,
    )
    .unwrap_err();
    assert!(error.contains("Premise(3)"), "{error}");

    let rust = concat!(
        "// independently selected prefix\nfn main(){\n",
        "let v0=m_row(\"plus\",0,22,0u64,0u64,0u64);\n",
        "let v1=m_row(\"count\",1,4,v0,0u64,0u64);\n}\n",
    );
    let error = super::business::check_business(
        b"plus 0 0 0\ncount $0 0 0\n",
        b"plus 0 0 0 0\ncount 0 0 0 0\n",
        rust.as_bytes(),
        BUSINESS_TRUSTED,
    )
    .unwrap_err();
    assert!(
        error.contains("source row 1: incompatible layout at operand 1"),
        "{error}"
    );
}

#[test]
fn business_checks_k5_before_the_first_view_error() {
    let rust = concat!(
        "// independently selected prefix\nfn main(){\n",
        "let v0=m_row(\"plus\",0,22,0u64,0u64,0u64);\n",
        "let v1=m_row(\"count\",1,4,v0,0u64,0u64);\n",
        "let v2=m_row(\"div\",2,30,8u64,2u64,0u64);\n}\n",
    );
    let source = b"plus 0 0 0\ncount $0 0 0\ndiv 8 2 0\n";
    let valid_goals = b"plus 0 0 0 0\ncount 0 0 0 0\ndiv 8 2 0 4\n";
    let invalid_goals = b"plus 0 0 0 0\ncount 0 0 0 0\ndiv 8 2 0 5\n";
    let check = |goals| {
        super::business::check_business(source, goals, rust.as_bytes(), BUSINESS_TRUSTED)
            .unwrap_err()
    };
    assert_eq!(
        check(valid_goals),
        "business source row 1: incompatible layout at operand 1"
    );
    assert_eq!(check(invalid_goals), "business goal row 2: K5 Rule(2)");
}

#[test]
fn business_reports_the_earliest_rust_mismatch() {
    let rust = BUSINESS_RUST
        .replace("v0,42u64", "v1,42u64")
        .replace("3u64,v2", "3u64,v1");
    assert!(check_example(rust.as_bytes())
        .unwrap_err()
        .contains("business Rust row 2"));
}

#[test]
fn annotation_extent_rejects_hidden_or_early_delimiters() {
    use omega64lang_core::audit_rules::single_annotation;
    for text in ["{}", "{ if p { x } else { y } }"] {
        assert!(single_annotation(text.as_bytes(), b'{', b'}'));
    }
    for text in ["", "{", "}{", "{}{}", "{}}", "{ { }", "{ // }", "{ /* }", "{ \"}\" }", "{ '\\n' }"] {
        assert!(!single_annotation(text.as_bytes(), b'{', b'}'), "{text}");
    }
    assert!(single_annotation(b"[outer[inner]]", b'[', b']'));
    assert!(!single_annotation(b"[one][two]", b'[', b']'));
}

#[test]
fn rejects_a_shared_runtime_error_even_when_both_programs_match() {
    let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
    super::business::bind_runtime(prefix.as_bytes()).unwrap();
    for (old, new) in [
        ("let s0=a%b;", "let s0=a/b;"),
        ("assert!(a!=0,", "assert!(true,"),
        ("let s0=m_valid(s0,s1,s2,s3,);", "let s0=1u64;"),
        ("if b<64 {a<<(b as u32)}", "if b<=64 {a<<(b as u32)}"),
    ] {
        let changed = prefix.replace(old, new);
        assert_ne!(prefix, changed);
        assert!(super::business::bind_runtime(changed.as_bytes()).is_err());
    }
}

#[test]
fn a_nested_return_occupies_exactly_one_caller_slot() {
    use omega64lang_core::audit_rules::call_prefix;
    assert_eq!(call_prefix(1, 0, 128, 1), Some(127));
    assert_eq!(call_prefix(1, 0, 128, 0), None);
    assert_eq!(call_prefix(127, 126 * 127, 128, 1), Some(127 * 127));
    assert_eq!(call_prefix(128, 0, 1, 1), None);
    assert_eq!(call_prefix(1, 0, 1, 2), None);
    assert_eq!(call_prefix(2, 128, 2, 1), None);
    assert_eq!(call_prefix(usize::MAX, usize::MAX, 0, 0), None);

    let src = b"fn sub x y | : x y minus ; fn wrap z | : 5 9 z sub plus ; fn main | : 11 3 wrap minus ;";
    let run = super::replay::replay(&source::parse(src).unwrap(), src, 100).unwrap();
    assert_eq!(run.stats.peak_calls, 3);
    assert_eq!(run.stats.peak_combined, 4);
}

#[test]
fn machine_validation_checks_operand_order_and_row_wrapper() {
    let predicates = include_bytes!("../predicates.o64");
    let machine = include_str!("../machine.o64");
    let native = include_str!("../native.o64");
    let target = omega64lang_core::business_runtime::proved_prefix().unwrap();
    let check = |machine: &str, native: &str, target: &str| {
        super::machine::validate(predicates, machine.as_bytes(), native.as_bytes(), target.as_bytes())
    };
    check(machine, native, &target).unwrap();

    let rewired = machine.replace("x 1 minus y div return", "y 1 minus x div return");
    assert_ne!(rewired, machine);
    assert!(check(&rewired, native, &target)
        .unwrap_err()
        .contains("machine source -> native Rust prefix"));

    let swapped = native.replace("`div` 2 1 `a/b`", "`div` 2 1 `b/a`");
    assert_ne!(swapped, native);
    assert!(check(machine, &swapped, &target)
        .unwrap_err()
        .contains("native template differs for div"));

    let bypass = native.replace("op x y z m_valid index require_row", "1 index require_row");
    assert_ne!(bypass, native);
    assert!(check(machine, &bypass, &target)
        .unwrap_err()
        .contains("machine source -> native Rust prefix"));

    let altered = target.replace("let a=s0;let b=s1;let s0=a/b;", "let a=s0;let b=s1;let s0=b/a;");
    assert_ne!(altered, target);
    assert!(check(machine, native, &altered)
        .unwrap_err()
        .contains("machine source -> native Rust prefix"));
}

#[test]
fn all_rule_closure_checks_the_third_reference_before_its_rule() {
    use omega64lang_core::business_graph::{Observation, RawNode};
    use omega64lang_core::scalar_closure::{check_all, Failure};

    let nodes = [
        RawNode { op: 22, refs: 0, x: 1, y: 0, z: 0 },
        RawNode { op: 13, refs: 4, x: 0, y: 0, z: 0 },
    ];
    let goals = [
        Observation { op: 22, x: 1, y: 0, z: 0, out: 1 },
        Observation { op: 13, x: 0, y: 0, z: 1, out: 36 },
    ];
    assert_eq!(check_all(&nodes, &goals), Ok(()));
    let mut bad = goals;
    bad[1].z = 2;
    bad[1].out = 0;
    assert_eq!(check_all(&nodes, &bad), Err(Failure::Premise(1)));
    bad[1].z = 1;
    assert_eq!(check_all(&nodes, &bad), Err(Failure::Rule(1)));
    bad[1].op = 12;
    bad[1].z = 2;
    assert_eq!(check_all(&nodes, &bad), Err(Failure::Graph(1)));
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
