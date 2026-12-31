use omega64lang_core::control::literal;
use super::{audit, compare, source};

const PUBLISH: &str = "fn publish(&mut self,)->u64{\n";
const IO_CHECK: &str = "fn io_check(&mut self,mut r0:u64,)->u64{\n";

fn project_run_text(source: &str) -> Result<String, String> {
    Ok(String::from_utf8(super::project_run(source)?).unwrap())
}

fn runtime_tail() -> String {
    let source = include_str!("../../crates/omega64lang-core/src/procedure_render/buffers.rs");
    let binary = include_str!("../../crates/omega64lang-core/src/procedure_render/binary.rs");
    super::project_publish(source).unwrap() + &super::project_launch(source).unwrap()
        + &project_run_text(binary).unwrap()
}

const SELF: &[u8] = br#"fn main | : `program.rs` 1 save `program.nodes` 1 save 0 ;
"#;

#[test]
fn compiler_source_requires_entry_and_unique_column_call() {
    use super::{check_compiler_entry, meter::COMPILER};
    check_compiler_entry(COMPILER.as_bytes()).unwrap();
    let call = "rows spec proof nodes names sel_column_proofs drop";
    for (from, to, expected) in [
        ("1 `program`", "2 `program`", "invalid main or ordered"),
        ("1 op_names buf ordered", "2 op_names buf ordered", "invalid main or ordered"),
        ("src names parse >rows", "prefix names parse >rows", "invalid parse"),
        (call, "0 drop", "render must call"),
        (call, "rows spec proof nodes names sel_column_proofs drop rows spec proof nodes names sel_column_proofs drop", "invalid parse"),
    ] {
        let changed = COMPILER.replacen(from, to, 1);
        let error = check_compiler_entry(changed.as_bytes()).unwrap_err();
        assert!(error.contains(expected), "{to} gave {error}");
    }
    assert_eq!(check_compiler_entry(SELF).unwrap_err(), "compiler source: missing function render");
}

#[test]
fn compiler_source_requires_the_proved_parser() {
    use super::{check_compiler_entry, check_proved_parser, meter::COMPILER};
    check_proved_parser(COMPILER.as_bytes()).unwrap();
    // The other checks accept each of these compilers.
    for (from, to) in [
        ("op x y z valid not if", "op x y 0 valid not if"),
        ("op x y z valid not if", "op x z y valid not if"),
        ("`row limit`", "`row_limit`"),
        ("`empty program`", "`empty_program`"),
    ] {
        assert_eq!(COMPILER.matches(from).count(), 1, "{from}");
        let changed = COMPILER.replacen(from, to, 1);
        check_compiler_entry(changed.as_bytes()).unwrap();
        assert_eq!(check_proved_parser(changed.as_bytes()).unwrap_err(),
            "compiler source: parser instructions differ from the proved parser", "{to}");
    }
}

#[test]
fn ordered_and_its_callees_leave_the_names_table_alone() {
    use super::meter::COMPILER;
    use omega64lang_core::front_guard::check_names_fence;
    let fenced = |code: &str| {
        let program = source::parse(code.as_bytes()).unwrap();
        let ordered = program.iter().position(|f|
            source::function_name(code.as_bytes(), f).unwrap() == "ordered").unwrap();
        check_names_fence(&program, ordered)
    };
    assert!(fenced(COMPILER));
    // Each change keeps the number of instructions, so only the write or the
    // assignment itself can decide. The first one is allowed.
    for (from, to, allowed) in [
        ("    parts src push\n", "    index src push\n", true),
        ("    parts src push\n", "    names src push\n", false),
        ("    parts src push\n", "    names start cut\n", false),
        ("operand total first minus num", "names 0 get total num", false),
        ("err rule 2 div num", "names rule 2 div num", false),
        ("rules_of >rules buf >index buf >parts", "rules_of >rules buf >index buf >names", false),
    ] {
        assert_eq!(COMPILER.matches(from).count(), 1, "{from}");
        assert_eq!(fenced(&COMPILER.replacen(from, to, 1)), allowed, "{to}");
    }
}

#[test]
fn same_depth_branch_must_match_the_structured_block() {
    let bytes = b"fn main | : 0 if 7 drop end 0 ;";
    let mut program = source::parse(bytes).unwrap();
    let original = source::render(&program, bytes, 4096).unwrap();
    super::replay::replay(&program, bytes, 100).unwrap();
    let code = &mut program[0].code;
    assert!(matches!(code[1].kind, source::Kind::If(5)));
    assert_eq!(code[2].depth, code[5].depth);
    code[1].kind = source::Kind::If(2);
    assert_eq!(source::render(&program, bytes, 4096).unwrap(), original);
    let error = super::replay::replay(&program, bytes, 100).err().expect("wrong block accepted");
    assert!(error.contains("invalid control graph"), "{error}");
}

#[test]
fn structured_edges_reject_wrong_loop_else_and_inactive_targets() {
    use source::Kind;
    let bytes = b"fn unused | : loop loop 1 if break else break end end break end 0 ; fn main | : 0 ;";
    let check = |functions: &[source::Function]| {
        omega64lang_core::procedure::check_program(functions, &source::PRIMITIVES)
    };
    let mut functions = source::parse(bytes).unwrap();
    assert_eq!(check(&functions), Ok(()));
    for (pc, expected, wrong) in [
        (3, Kind::If(6), Kind::If(8)),
        (4, Kind::Break(9), Kind::Break(11)),
        (5, Kind::Else(8), Kind::Else(9)),
        (6, Kind::Break(9), Kind::Break(11)),
        (8, Kind::End(Some(1)), Kind::End(Some(0))),
        (9, Kind::Break(11), Kind::Break(10)),
        (10, Kind::End(Some(0)), Kind::End(Some(1))),
    ] {
        assert_eq!(functions[0].code[pc].kind, expected);
        functions[0].code[pc].kind = wrong;
        assert!(check(&functions).is_err(), "pc {pc}");
        let error = super::replay::replay(&functions, bytes, 100).err().unwrap();
        assert!(error.contains("fn 0, instruction") && error.contains("invalid control graph"));
        functions[0].code[pc].kind = expected;
    }
    super::replay::replay(&functions, bytes, 100).unwrap();
}

#[test]
fn structured_edges_check_declared_effects_before_replay() {
    use source::Kind;
    use omega64lang_core::{control::Local, procedure::check_program};
    let bytes = b"fn f x | : x ; fn main | : 0 return 2 f ;";
    let mut fs = source::parse(bytes).unwrap();
    assert_eq!(check_program(&fs, &source::PRIMITIVES), Ok(()));
    for (id, pc, wrong) in [
        (0, 0, Kind::Local(Local::Get(1))),
        (1, 0, Kind::Local(Local::Set(0))),
        (1, 1, Kind::Finish),
        (1, 3, Kind::Call(1)),
        (1, 3, Kind::Call(usize::MAX)),
        (1, 3, Kind::Op(usize::MAX)),
        (1, 4, Kind::Return),
    ] {
        let old = fs[id].code[pc].kind;
        fs[id].code[pc].kind = wrong;
        assert!(check_program(&fs, &source::PRIMITIVES).is_err(), "fn {id}, pc {pc}");
        fs[id].code[pc].kind = old;
    }
    fs[1].code[3].depth = 0;
    assert!(check_program(&fs, &source::PRIMITIVES).is_err());
    fs[1].code[3].depth = 1;
    fs[0].args = 0;
    assert!(check_program(&fs, &source::PRIMITIVES).is_err());
    assert!(check_program(&[], &source::PRIMITIVES).is_err());
}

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
fn binding_preserves_inner_loop_exits_and_reports_the_first_node_before_rust() {
    let input = b"fn choose x y | : loop loop x if break break else y return 8 return end end y return 9 drop end 0 ;\n\
                  fn main | : 4 7 choose ;\n";
    let program = source::parse(input).unwrap();
    let rust = "// runtime\n\
                // o64 user functions\n\
                fn f0(h:&mut H){\n\
                let mut r=[0u64;2];\n\
                r[1]=h.take();\n\
                r[0]=h.take();\n\
                loop{h.tick();\n\
                loop{h.tick();\n\
                h.p(r[0]);\n\
                if h.take()!=0{\n\
                break;\n\
                }else{\n\
                h.p(r[1]);\n\
                return;\n\
                }\n\
                }\n\
                h.p(r[1]);\n\
                return;\n\
                }\n\
                }\n\
                fn f1(h:&mut H){\n\
                let mut r=[0u64;0];\n\
                h.p(4);\n\
                h.p(7);\n\
                f0(h);\n\
                }\n\
                fn main(){run(f1);}\n";
    let nodes = "0 fn 0 2 2\n18 loop\n23 loop\n28 get 0\n30 if\n33 break\n39 break\n\
                 45 else\n50 get 1\n52 return\n59 push 8\n61 return\n68 end\n72 end\n\
                 76 get 1\n78 return\n85 push 9\n87 op 22\n92 end\n96 push 0\n98 ;\n\
                 100 fn 1 0 0\n112 push 4\n114 push 7\n116 call 0\n123 ;\n";
    let bind = |rust: &str, nodes: &str| {
        super::check_binding(&program, input, rust.as_bytes(), nodes.as_bytes())
    };
    bind(rust, nodes).unwrap();

    let swapped = rust.replace(
        "r[1]=h.take();\nr[0]=h.take();",
        "r[0]=h.take();\nr[1]=h.take();",
    );
    assert_eq!(
        bind(&swapped, nodes).unwrap_err(),
        "source -> program.rs user functions: line 4, byte 61: expected 0x31, got 0x30"
    );

    let changed = rust.replace("break;", "return;");
    assert_eq!(
        bind(&changed, nodes).unwrap_err(),
        "source -> program.rs user functions: line 10, byte 146: expected 0x62, got 0x72"
    );
    let missing = nodes.replace("39 break\n", "").replace("61 return\n", "");
    assert_eq!(
        bind(&changed, &missing).unwrap_err(),
        "source -> program.nodes: line 7, byte 51: expected 0x33, got 0x34"
    );
}

#[test]
fn render_rejects_truncated_text_payload() {
    let input = b"fn main | : @AB@ ;";
    let program = source::parse(input).unwrap();
    source::render(&program, input, 4096).unwrap();
    assert!(source::render(&program, b"fn main | : @A", 4096).is_err());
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
fn binding_and_replay_cover_live_branches_and_loop_revisits() {
    let input = b"fn choose flag | i : flag if 7 return 91 fail else \
                  0 >i loop i 2 eq if break end i 1 plus >i end i return end 0 ;\n\
                  fn main | : 1 choose 7 minus 0 choose 2 minus or ;\n";
    let rust = "// runtime\n\
                // o64 user functions\n\
                fn f0(h:&mut H){\n\
                let mut r=[0u64;2];\n\
                r[0]=h.take();\n\
                h.p(r[0]);\n\
                if h.take()!=0{\n\
                h.p(7);\n\
                return;\n\
                }else{\n\
                h.p(0);\n\
                r[1]=h.take();\n\
                loop{h.tick();\n\
                h.p(r[1]);\n\
                h.p(2);\n\
                h.op(10);\n\
                if h.take()!=0{\n\
                break;\n\
                }\n\
                h.p(r[1]);\n\
                h.p(1);\n\
                h.op(0);\n\
                r[1]=h.take();\n\
                }\n\
                h.p(r[1]);\n\
                return;\n\
                }\n\
                }\n\
                fn f1(h:&mut H){\n\
                let mut r=[0u64;0];\n\
                h.p(1);\n\
                f0(h);\n\
                h.p(7);\n\
                h.op(1);\n\
                h.p(0);\n\
                f0(h);\n\
                h.p(2);\n\
                h.op(1);\n\
                h.op(8);\n\
                }\n\
                fn main(){run(f1);}\n";
    let program = source::parse(input).unwrap();
    let (_, nodes) = source::render(&program, input, 4096).unwrap();
    let node_text = std::str::from_utf8(&nodes).unwrap();
    assert!(node_text.lines().any(|line| line.ends_with(" push 91")));

    super::check_binding(&program, input, rust.as_bytes(), &nodes).unwrap();
    // Taking the dead path would fail the run. A zero result requires both
    // calls to return their expected values. The loop is entered at 0, 1 and 2.
    let run = super::replay::replay(&program, input, 128).unwrap();
    let head = input.windows(5).position(|bytes| bytes == b"loop ").unwrap();
    assert_eq!(run.stats.loop_visits, [(head, 3)].into());
    assert_eq!(
        audit(input, rust.as_bytes(), &nodes).err().as_deref(),
        Some("replay did not save program.rs")
    );

    for (from, to, mismatch) in [
        (
            "h.p(1);\nh.op(0);\n",
            "h.op(0);\n",
            "line 20, byte 229: expected 0x70, got 0x6f",
        ),
        (
            "return;\n}else{\n",
            "return;\nh.p(91);\n}else{\n",
            "line 9, byte 117: expected 0x7d, got 0x68",
        ),
        (
            "h.p(2);\nh.op(10);\n",
            "h.p(3);\nh.op(10);\n",
            "line 14, byte 177: expected 0x32, got 0x33",
        ),
    ] {
        assert_eq!(rust.matches(from).count(), 1);
        let changed = rust.replacen(from, to, 1);
        let error = audit(input, changed.as_bytes(), &nodes)
            .err()
            .expect("accepted changed Rust");
        assert_eq!(error, format!("source -> program.rs user functions: {mismatch}"));
    }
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
        (b"fn main | : `program.nodes` 1 save 0 ;", "replay did not save program.rs"),
        (b"fn main | : `program.rs` buf save 0 ;",
            "replay -> program.rs: line 1, byte 0: expected EOF, got 0x2f"),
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
fn audit_checks_nodes_after_a_matching_rust_output() {
    // Render the same runtime from the source and the fixture, including
    // the wrong operator case. Replay alone would accept both versions.
    let compiler = concat!(
        include_str!("../predicates.o64"),
        include_str!("../words.o64"),
        include_str!("../self.o64"),
        include_str!("../compile.o64"),
    );
    let [stack, charge, fresh, text, io, read, handle, cells, append, formatting, packing, saving, method, arm] = super::runtime_methods().unwrap();
    let changed = method.replacen("a^b", "a|b", 1);
    let numbers = bootstrap_numbers();
    let save = "`program.nodes` nodes save";
    for (body, replacement, expected, tail_change) in [
        (&method, save, None, None),
        (&method, "", Some("replay did not save program.nodes"), None),
        (&method, "`program.nodes` buf save", Some("replay -> program.nodes: line 1, byte 0: expected EOF,"), None),
        (&changed, save, Some("program.rs H::binary: line "), None),
        (&method, save, Some("program.rs H::run: line "),
            Some(("files: Default::default(),", "files: Default::default();"))),
        (&method, save, Some("program.rs H::launch: line "), Some(("entry(self);", "entry(&self)"))),
    ] {
        let state = super::STATE;
        let mut prefix = format!("{numbers}{state}impl H{{\n{stack}{charge}{fresh}{text}{io}{read}{handle}{cells}{append}{formatting}{packing}{saving}{body}{arm}");
        let tail = runtime_tail();
        let mismatch = tail_change.map(|(from, to)| {
            let offset = tail.find(from).unwrap();
            let first = super::first_difference(from.as_bytes(), to.as_bytes()).unwrap();
            assert_eq!(from.len(), to.len());
            (prefix.len() + offset + first, from.as_bytes()[first], to.as_bytes()[first])
        });
        if let Some((from, to)) = tail_change {
            prefix.push_str(&tail.replacen(from, to, 1));
        } else {
            prefix.push_str(&tail);
        }
        let compiler = compiler.replacen("rust runtime drop", &format!("rust @{prefix}@ cat"), 1);
        let text = format!("{}fn main | : 1 compile_self ;\n", compiler.replacen(save, replacement, 1));
        let input = text.as_bytes();
        let program = source::parse(input).unwrap();
        let (user, nodes) = source::render(&program, input, super::ARTIFACT_LIMIT).unwrap();
        let rust = [prefix.as_bytes(), &user].concat();
        let result = audit(input, &rust, &nodes);
        if body == &changed || mismatch.is_some() {
            let mut bad_nodes = nodes.clone();
            bad_nodes[0] = b'9';
            let error = audit(input, &rust, &bad_nodes).err().unwrap();
            assert_eq!(error, "source -> program.nodes: line 1, byte 0: expected 0x30, got 0x39");
        }

        if body == &changed {
            // Core replay must reject the same runtime-prefix mutation before
            // its result can be consumed as an H-state witness.
            let replay_error = super::replay::audit(&program, input, &rust, prefix.len(), &nodes)
                .err().expect("runtime prefix mutation must fail the replay bridge");
            assert!(replay_error.starts_with("program.rs H::binary: line "), "{replay_error}");
        }
        if let Some(subject) = expected {
            let err = result.err().unwrap();
            assert!(err.starts_with(subject), "{err}");
            if let Some((byte, old, new)) = mismatch {
                let line = prefix.as_bytes()[..byte].iter().filter(|&&b| b == b'\n').count() + 1;
                assert_eq!(err, format!("{subject}{line}, byte {byte}: expected 0x{old:02x}, got 0x{new:02x}"));
            }
        } else {
            let run = result.unwrap();
            assert_eq!(run.files.nodes, Some(nodes));
            assert_eq!(run.files.rust, Some(rust));
        }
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
fn local_equal_values_still_bind_live_slots_and_dead_nodes() {
    let input = b"fn main | x y : 42 >x 42 >y x return y ;";
    let program = source::parse(input).unwrap();
    let (body, nodes) = source::render(&program, input, 4096).unwrap();
    let rust = [b"// prefix\n".as_slice(), body.as_slice()].concat();
    let text = std::str::from_utf8(&rust).unwrap();
    let table = std::str::from_utf8(&nodes).unwrap();
    assert!(text.contains("r[0]=h.take();\nh.p(42);\nr[1]=h.take();\nh.p(r[0]);\nreturn;\n}"));
    assert!(table.contains("get 1\n"));
    super::check_binding(&program, input, &rust, &nodes).unwrap();
    for (from, to) in [("h.p(r[0]);", "h.p(r[1]);"), ("r[1]=", "r[0]="), ("h.p(42);", "h.p(r[0]);")] {
        let changed = text.replacen(from, to, 1);
        let error = super::check_binding(&program, input, changed.as_bytes(), &nodes).unwrap_err();
        assert!(error.contains("program.rs user functions"));
    }
    let changed = table.replace("get 1\n", "get 0\n");
    let error = super::check_binding(&program, input, &rust, changed.as_bytes()).unwrap_err();
    assert!(error.contains("program.nodes"));
}

#[test]
fn nested_set_cannot_use_the_callers_only_word() {
    let input = "fn leaf | saved : >saved 0 ;\nfn main | : 17 leaf drop ;";
    let set = input.find(">saved").unwrap();
    let error = format!("source byte {set}: stack underflow");
    assert_eq!(source::parse(input.as_bytes()).err().as_deref(), Some(error.as_str()));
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
    use super::k5::Trace;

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
                    .numeric(op, literal(x), literal(y))
                    .unwrap()
                    .value,
                expected
            );
        }
    }
    let mut word = literal(0);
    for _ in 0..4100 {
        word = trace.numeric(0, word, literal(1)).unwrap();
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
fn scalar_expansions_stay_together_at_the_segment_boundary() {
    use super::k5::Trace;

    for (op, width, distance, expected) in [
        (0, 1, 2, 3), (5, 2, 64, 0), (6, 2, u64::MAX, 0),
        (10, 5, 1, 1), (11, 8, 2, 1),
    ] {
        for extra in 0..=1 {
            let mut trace = Trace::new();
            let prefix = 4096 - width + extra;
            let mut x = literal(0);
            let mut y = literal(0);
            for i in 0..prefix {
                let v = if i == 0 { 1 } else { distance };
                let word = trace.numeric(0, literal(v), literal(0)).unwrap();
                if i == 0 { x = word; } else { y = word; }
            }
            let out = trace.numeric(op, x, y).unwrap();
            assert_eq!(out.value, expected);
            assert_eq!(out.origin, Some((extra, if extra == 0 { 4095 } else { width as u64 - 1 })));
            let stats = trace.finish().unwrap();
            assert_eq!(stats.rows, 4096 + extra as u64);
            assert_eq!(stats.segments, 1 + extra);
            // A cross-segment operand is a literal. Only internal edges survive.
            let (internal, external) = match op {
                0 => (0, 2),
                5 | 6 => (0, 3),
                10 => (5, 2),
                11 => (7, 6),
                _ => unreachable!(),
            };
            assert_eq!(stats.edges, internal + if extra == 0 { external } else { 0 });
        }
    }
}

#[test]
fn scalar_seal_failure_precedes_domain_error_and_never_splits_a_condition() {
    use super::k5::Trace;

    for (op, reason) in [(3, "division by zero"), (4, "remainder by zero")] {
        let mut trace = Trace::new();
        for _ in 0..4094 {
            trace.numeric(0, literal(0), literal(0)).unwrap();
        }
        trace.condition(literal(u64::MAX)).unwrap();
        for _ in 3..4096 {
            trace.numeric(0, literal(0), literal(0)).unwrap();
        }
        assert_eq!(trace.numeric(op, literal(9), literal(0)).unwrap_err(), reason);
        let out = trace.numeric(0, literal(1), literal(2)).unwrap();
        assert_eq!(out.origin, Some((2, 0)));
        let stats = trace.finish().unwrap();
        assert_eq!((stats.segments, stats.rows, stats.edges), (3, 8191, 2));

        let mut trace = Trace::new();
        trace.row(22, [literal(0); 3], 1);
        for _ in 1..4096 {
            trace.numeric(0, literal(0), literal(0)).unwrap();
        }
        let fault = "scalar segment 1: Rule(0)";
        assert_eq!(trace.numeric(op, literal(9), literal(0)).unwrap_err(), fault);
        assert_eq!(trace.condition(literal(1)).unwrap_err(), fault);
        assert_eq!(trace.finish().unwrap_err(), fault);
    }
}

#[test]
fn k5_rejects_a_false_result_and_bad_reference() {
    use super::k5::Trace;

    let mut trace = Trace::new();
    trace.row(22, [literal(1), literal(2), literal(0)], 4);
    assert!(trace.finish().unwrap_err().contains("Rule(0)"));

    let mut trace = Trace::new();
    let first = trace.row(22, [literal(1), literal(2), literal(0)], 3);
    let mut wrong = first;
    wrong.value = 4;
    trace.row(22, [wrong, literal(1), literal(0)], 5);
    assert!(trace.finish().unwrap_err().contains("Premise(1)"));
}

#[test]
fn finish_main_checks_the_stack_before_sealing() {
    use super::k5::Trace;

    let zero = literal(0);
    let seven = literal(7);
    for (stack, expected) in [
        (&[][..], "invalid main return stack"),
        (&[zero, seven][..], "invalid main return stack"),
        (&[seven][..], "main returned 7, expected 0"),
        (&[zero][..], "scalar segment 1: Rule(0)"),
    ] {
        let mut trace = Trace::new();
        trace.row(22, [literal(1), literal(2), zero], 4);
        assert_eq!(trace.finish_main(stack).unwrap_err(), expected, "{stack:?}");
    }
}

#[test]
fn finish_main_accounts_for_empty_and_full_segments() {
    use super::k5::Trace;
    use omega64lang_core::audit_rules::K5_ROWS;

    let zero = literal(0);
    let stats = Trace::new().finish_main(&[zero]).unwrap();
    assert_eq!((stats.rows, stats.segments, stats.peak_rows), (0, 0, 0));
    assert_eq!((stats.edges, stats.raw_invalid), (0, 0));
    assert_eq!((stats.scalar_rows, stats.scalar_segments), (0, 0));
    assert!(stats.elapsed.is_zero());

    let mut trace = Trace::new();
    let mut last = trace.numeric(0, zero, zero).unwrap();
    for _ in 1..K5_ROWS {
        last = trace.numeric(0, last, zero).unwrap();
    }
    assert_eq!(last.origin, Some((0, K5_ROWS as u64 - 1)));
    let stats = trace.finish_main(&[last]).unwrap();
    assert_eq!((stats.rows, stats.segments, stats.peak_rows), (K5_ROWS as u64, 1, K5_ROWS));
    assert_eq!((stats.edges, stats.raw_invalid), (K5_ROWS as u64 - 1, 0));
    assert_eq!((stats.scalar_rows, stats.scalar_segments), (K5_ROWS as u64, 1));
}

#[test]
fn finish_main_preserves_rollover_stats_and_checks_the_last_segment() {
    use super::k5::Trace;
    use omega64lang_core::audit_rules::K5_ROWS;

    let zero = literal(0);
    // A three-row condition seals the preceding 4094 rows before it writes.
    let previous_rows = K5_ROWS - 2;
    for bad_last in [false, true] {
        let mut trace = Trace::new();
        for _ in 0..previous_rows {
            trace.numeric(0, zero, zero).unwrap();
        }
        trace.condition(literal(1)).unwrap();
        assert_eq!(raw(&mut trace, false, 0, zero, zero, zero), zero);
        let last = trace.row(22, [zero; 3], u64::from(bad_last));
        assert_eq!(last.origin, Some((1, 3)));
        if bad_last {
            trace.row(22, [zero; 3], 2);
            assert_eq!(trace.finish_main(&[zero]).unwrap_err(), "scalar segment 2: Rule(3)");
        } else {
            let stats = trace.finish_main(&[last]).unwrap();
            let rows = previous_rows as u64 + 4;
            assert_eq!((stats.rows, stats.segments, stats.peak_rows), (rows, 2, previous_rows));
            assert_eq!((stats.edges, stats.raw_invalid), (2, 1));
            assert_eq!((stats.scalar_rows, stats.scalar_segments), (rows, 2));
        }
    }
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

fn raw(trace: &mut super::k5::Trace, valid: bool, op: u64, x: super::k5::Word,
    y: super::k5::Word, z: super::k5::Word) -> super::k5::Word
{
    let mut stack = vec![literal(op), x, y, z];
    let mut fuel = 6;
    let kind = source::Kind::Op(if valid { 26 } else { 25 });
    trace.explicit(kind, &mut stack, 0, &mut fuel).unwrap().unwrap();
    assert_eq!((stack.len(), fuel), (1, 0));
    stack[0]
}

#[test]
fn raw_replay_keeps_zero_edges_only_in_used_slots() {
    use super::k5::Trace;

    let mut trace = Trace::new();
    let zero = trace.numeric(0, literal(0), literal(0)).unwrap();
    let value = raw(&mut trace, false, 32, zero, zero, zero);
    assert_eq!(value.value, 0);
    let valid = raw(&mut trace, true, 13, zero, value, zero);
    assert_eq!(valid.value, 1);
    let bad = raw(&mut trace, false, 22, zero, zero, valid);
    assert_eq!(bad.value, 0);
    assert_eq!(raw(&mut trace, true, 19, valid, zero, zero).value, 0);
    raw(&mut trace, true, 19, zero, zero, zero);
    raw(&mut trace, false, 22, bad, valid, zero);
    let stats = trace.finish().unwrap();
    assert_eq!((stats.rows, stats.edges, stats.raw_invalid), (5, 4, 2));
}

#[test]
fn raw_dispatch_distinguishes_equal_values_by_their_control_edges() {
    use super::replay::replay;

    for (op, branch_pos, edges) in [("eval", 33, 5), ("valid", 34, 3)] {
        let input = format!("fn main | : 22 0 1 0 plus 0 {op} if 0 return end 9 ;");
        let bytes = input.as_bytes();
        let functions = source::parse(bytes).unwrap();

        // Both operations return 1 and record the same row, with a reference
        // in its second operand. Only eval gives if a word with that row's origin.
        // Budget 17 misses the raw output tick; budget 18 reaches if.
        for (ticks, pos) in [(17, 28), (18, branch_pos)] {
            let error = replay(&functions, bytes, ticks).err().unwrap();
            assert_eq!(error, format!("fn 0, source byte {pos}: tick limit exceeded"), "{op}");
        }

        let run = replay(&functions, bytes, 20).unwrap_or_else(|e| panic!("{op}: {e}"));
        assert_eq!((run.stats.ticks, run.stats.instructions), (20, 10), "{op}");
        assert_eq!((run.k5.rows, run.k5.edges, run.k5.raw_invalid), (5, edges, 0), "{op}");
    }
}

#[test]
fn raw_dispatch_keeps_the_reference_receipt_on_output_failure() {
    use super::k5::Trace;
    use omega64lang_core::buffer_rules::empty_replay_heap;
    use omega64lang_core::control::Fault;
    use omega64lang_core::procedure::{DataFault, Operation, ReplayOutputs, REPLAY_MODE};
    use omega64lang_core::scalar_closure::RawEvent;

    let zero = literal(0);
    let one = literal(1);
    let caller = literal(99);
    let mut heap = empty_replay_heap();
    let mut trace = Trace::new();
    let sourced = trace.row(22, [one, zero, zero], 1);
    let mut files = ReplayOutputs { rust: None, nodes: None };
    let mut stack = vec![caller, literal(22), zero, sourced, zero];
    let mut fuel = 5;
    let Operation::Raw((result, receipt)) = trace.operation(
        source::Kind::Op(25), REPLAY_MODE, &[], &mut heap, &mut files,
        &mut stack, &mut [], 1, &mut fuel,
    ) else {
        panic!("eval must select the raw operation even when its output tick fails");
    };
    assert_eq!(result, Err(DataFault::Output(Fault::Fuel)));
    assert_eq!(receipt, Some(RawEvent::Recorded { sealed: None, refs: 0b010 }));
    assert_eq!((stack, fuel), (vec![caller], 0));
    let stats = trace.finish().unwrap();
    assert_eq!((stats.rows, stats.edges, stats.raw_invalid), (2, 1, 0));
}

#[test]
fn mixed_closure_checks_original_rows_in_order() {
    use super::k5::Trace;

    let mut trace = Trace::new();
    let first = trace.row(22, [literal(1), literal(2), literal(0)], 3);
    let population = raw(&mut trace, false, 4, first, literal(0), literal(0));
    let last = trace.numeric(0, population, first).unwrap();
    assert_eq!(last.value, 5);
    let stats = trace.finish().unwrap();
    assert_eq!((stats.rows, stats.edges, stats.segments), (3, 3, 1));
    assert_eq!((stats.scalar_rows, stats.scalar_segments), (0, 0));

    let mut trace = Trace::new();
    trace.row(4, [literal(3), literal(0), literal(0)], 2);
    trace.row(22, [literal(1), literal(2), literal(0)], 4);
    assert!(trace.finish().unwrap_err().contains("Rule(1)"));

    let mut trace = Trace::new();
    let word = raw(&mut trace, false, 22, literal(1), literal(2), literal(0));
    assert_eq!(word.value, 3);
    let stats = trace.finish().unwrap();
    assert_eq!((stats.rows, stats.scalar_rows), (1, 0));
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
    assert_eq!(result.files.rust.as_deref(), Some(b"AaCAB5".as_slice()));
    assert_eq!(result.files.nodes.as_deref(), Some(input.as_slice()));
    assert!(result.k5.rows > 20);
    assert!(result.k5.edges > 10);
    assert_eq!(result.k5.raw_invalid, 1);
}

#[test]
fn guarded_operands_preserve_the_first_fault_and_exact_caller_prefix() {
    use omega64lang_core::control::{Fault, ReplayWord};
    use omega64lang_core::procedure::{data_step, DataFault, Kind};
    let caller = ReplayWord { value: 1, origin: Some((4, 19)) };
    for op in [17, 20, 24] {
        for (right, budget, left, fault) in [
            (0, 1, 0, DataFault::Take(Fault::Fuel)),
            (0, 3, 1, DataFault::Handle(0)),
            (2, 2, 0, DataFault::Handle(2)),
            (1, 2, 0, DataFault::Take(Fault::Fuel)),
            (1, 4, 1, DataFault::Take(Fault::Stack)),
        ] {
            let mut stack = vec![caller, literal(right)];
            let mut fuel = budget;
            let mut slots = [caller];
            let out = data_step::<(), _>(Kind::Op(op), &source::PRIMITIVES, 2,
                &mut stack, &mut slots, 1, &mut fuel, |_, _| panic!("unexpected callback"));
            assert_eq!(out, Err(fault));
            assert_eq!(fuel, left);
            assert_eq!(slots, [caller]);
            if budget == 1 {
                assert_eq!(stack, [caller, literal(right)]);
            } else {
                assert_eq!(stack, [caller]);
            }
        }
    }
}

#[test]
fn host_and_output_failures_charge_only_attempted_work() {
    use omega64lang_core::control::Fault;
    use omega64lang_core::procedure::{data_step, DataFault, Kind};
    let mut stack = vec![literal(7), literal(9), literal(1)];
    let mut fuel = 3;
    let out = data_step(Kind::Op(17), &source::PRIMITIVES, 2, &mut stack,
        &mut [], 1, &mut fuel, |args, n| {
            assert_eq!(args[..n], [literal(9), literal(1)]);
            Err(77)
        });
    assert_eq!(out, Err(DataFault::Host(77)));
    assert_eq!(stack, [literal(7)]);
    assert_eq!(fuel, 0);

    let full = vec![literal(7); 16384];
    for (budget, left, fault) in [(0, 0, Fault::Fuel), (2, 1, Fault::Stack)] {
        let mut stack = full.clone();
        let mut fuel = budget;
        let out = data_step(Kind::Text { start: 0, end: 0 }, &source::PRIMITIVES, 2,
            &mut stack, &mut [], 0, &mut fuel, |_, _| Ok::<_, ()>(Some(literal(1))));
        assert_eq!(out, Err(DataFault::Output(fault)));
        assert_eq!(stack, full);
        assert_eq!(fuel, left);
    }
}

#[test]
fn numeric_callbacks_cannot_publish_incorrect_results() {
    use omega64lang_core::procedure::{data_step, Kind};
    for (op, b, forged) in [(1, 5, 123), (3, 0, 1), (4, 0, 0), (5, 64, 19), (11, 5, 1)] {
        let mut stack = vec![literal(7), literal(19), literal(b)];
        let mut fuel = 4;
        let result = data_step(Kind::Op(op), &source::PRIMITIVES, 1, &mut stack, &mut [], 1,
            &mut fuel, |_, _| Ok::<_, ()>(Some(literal(forged))));
        assert!(result.is_err(), "accepted op {op} with result {forged}");
        assert_eq!(stack, [literal(7)]);
        assert_eq!(fuel, 1);
    }
}

#[test]
fn primitive_results_must_match_the_declared_arity_even_in_release() {
    use omega64lang_core::control::ReplayWord;
    use omega64lang_core::procedure::{data_step, DataFault, Kind};
    for (op, &(_, take, give)) in source::PRIMITIVES.iter().enumerate() {
        let words: Vec<_> = (0..take).map(|i| ReplayWord {
            value: 1, origin: Some((2, i as u64)),
        }).collect();
        for count in [0, 1] {
            let mut stack = vec![literal(7)];
            stack.extend_from_slice(&words);
            let mut fuel = 6;
            let mut invoked = false;
            let value = [2, 0, 1, 1, 0, 2, 0, 1, 1, 0, 1, 0].get(op).copied().unwrap_or(9);
            let out = data_step(Kind::Op(op), &source::PRIMITIVES, 2,
                &mut stack, &mut [], 1, &mut fuel, |args, n| {
                    invoked = true;
                    assert_eq!(&args[..n], words);
                    Ok::<_, ()>((count == 1).then_some(literal(value)))
                });
            assert!(invoked);
            if count != give {
                assert_eq!(out, Err(DataFault::Arity));
                assert_eq!(fuel, 5 - take);
                assert_eq!(stack, [literal(7)]);
            } else {
                assert_eq!(out, Ok(()));
                assert_eq!(fuel, 5 - take - give);
                assert_eq!(stack[0], literal(7));
                assert_eq!(stack.len(), 1 + give);
                if give == 1 { assert_eq!(stack[1], literal(value)); }
            }
        }
    }
}

#[test]
fn advancing_numeric_data_preserves_the_rollover_receipt_on_each_outcome() {
    use omega64lang_core::audit_rules::K5_ROWS;
    use omega64lang_core::buffer_rules::empty_replay_heap;
    use omega64lang_core::control::{Fault, ReplayFrame, ReplayProgress, ReplayWord};
    use omega64lang_core::front_guard::advance_operation;
    use omega64lang_core::procedure::{DataFault, Kind, Operation, ReplayOutputs, REPLAY_MODE};
    use omega64lang_core::scalar_closure::{empty_segment, Seal};

    let initial = ReplayFrame { pc: 2, base: 1, depth: 2 };
    let caller = literal(17);
    let pushed = [caller, ReplayWord { value: 1, origin: Some((1, 4)) }];
    let unpushed = [caller];
    let push_fault = Err(DataFault::Output(Fault::Fuel));
    let prefix_rows = K5_ROWS - 4;
    let seal = Seal { rows: prefix_rows, scalar: true };

    // One tick for eq, two for the operands, and one for the result.
    // Changing len alone makes the same paid operation's successor invalid.
    for (case, len, budget, status, progress, pc, words) in [
        ("moves", 4, 4, Ok(()), Some(ReplayProgress::Moved), 3, &pushed[..]),
        ("rejects successor", 3, 4, Ok(()), Some(ReplayProgress::InvalidTarget), 2, &pushed[..]),
        ("push fuel exhausted", 4, 3, push_fault, None, 2, &unpushed[..]),
        ("push fault precedes successor rejection", 3, 3,
            Err(DataFault::Output(Fault::Fuel)), None, 2, &unpushed[..]),
    ] {
        let mut segment = empty_segment();
        let (lhs, _) = segment.record(22, [literal(9), literal(0), literal(0)], 9).unwrap();
        for _ in 1..prefix_rows {
            segment.record(22, [literal(0); 3], 0).unwrap();
        }
        let mut heap = empty_replay_heap();
        let mut files = ReplayOutputs { rust: None, nodes: None };
        let mut stack = vec![caller, lhs, literal(9)];
        let mut frame = initial;
        let mut fuel = budget;
        let (operation, control) = advance_operation(
            Kind::Op(10), REPLAY_MODE, &[], &mut heap, &mut segment, &mut files,
            &mut stack, &mut [], &mut frame, len, &mut fuel,
        );
        let Operation::Numeric(actual) = operation else { panic!("{case}: expected eq operation"); };
        // All five references are internal after the old segment is sealed.
        assert_eq!(actual, (status, Some((Some(seal), 5))), "{case}");
        assert!(control == progress.map(|p| (Ok(p), None)), "{case}: wrong dispatch status");
        assert_eq!(frame, ReplayFrame { pc, ..initial }, "{case}");
        assert_eq!(fuel, 0, "{case}");
        assert_eq!(stack, words, "{case}");
        assert_eq!((segment.ordinal(), segment.rows()), (1, 5), "{case}");
        assert_eq!(segment.seal(), Ok(Seal { rows: 5, scalar: true }), "{case}");
    }
}

#[test]
fn advancing_text_and_locals_uses_the_active_frame_base() {
    use omega64lang_core::buffer_rules::empty_replay_heap;
    use omega64lang_core::control::{Local, LocalFault, ReplayFrame, ReplayProgress};
    use omega64lang_core::front_guard::advance_operation;
    use omega64lang_core::procedure::{DataFault, Kind, Operation, ReplayOutputs, REPLAY_MODE};
    use omega64lang_core::scalar_closure::empty_segment;

    let initial = ReplayFrame { pc: 2, base: 1, depth: 2 };
    let caller = literal(17);
    let mut frame = initial;
    let mut stack = vec![caller];
    let mut slots = [literal(99)];
    let mut heap = empty_replay_heap();
    let mut segment = empty_segment();
    let mut files = ReplayOutputs { rust: None, nodes: None };
    let mut fuel = 4;
    let bytes = b"`abc`";

    let (operation, control) = advance_operation(
        Kind::Text { start: 1, end: 4 }, REPLAY_MODE, bytes, &mut heap, &mut segment, &mut files,
        &mut stack, &mut slots, &mut frame, 6, &mut fuel,
    );
    assert!(matches!(operation, Operation::Buffer(Ok(()))));
    assert!(matches!(control, Some((Ok(ReplayProgress::Moved), None))));
    assert_eq!(frame, ReplayFrame { pc: 3, ..initial });
    assert_eq!((fuel, stack.as_slice(), slots), (3, &[caller, literal(1)][..], [literal(99)]));
    assert_eq!(heap.buffers(), &[vec![], vec![97, 98, 99]]);
    assert_eq!(heap.counters(), (3, 3, 3));

    let (operation, control) = advance_operation(
        Kind::Local(Local::Set(0)), REPLAY_MODE, bytes, &mut heap, &mut segment, &mut files,
        &mut stack, &mut slots, &mut frame, 6, &mut fuel,
    );
    assert!(matches!(operation, Operation::Intrinsic(Ok(()))));
    assert!(matches!(control, Some((Ok(ReplayProgress::Moved), None))));
    assert_eq!(frame, ReplayFrame { pc: 4, ..initial });
    assert_eq!((fuel, stack.as_slice(), slots), (2, &[caller][..], [literal(1)]));

    let (operation, control) = advance_operation(
        Kind::Local(Local::Set(0)), REPLAY_MODE, bytes, &mut heap, &mut segment, &mut files,
        &mut stack, &mut slots, &mut frame, 6, &mut fuel,
    );
    assert!(matches!(operation, Operation::Intrinsic(Err(DataFault::Local(LocalFault::Underflow)))));
    assert!(control.is_none());
    assert_eq!(frame, ReplayFrame { pc: 4, ..initial });
    assert_eq!((fuel, stack.as_slice(), slots), (1, &[caller][..], [literal(1)]));

    // The last tick can still pay for a data write. Invalid fallthrough
    // must neither wrap the PC nor undo the write, even at usize::MAX.
    frame.pc = usize::MAX;
    let (operation, control) = advance_operation(
        Kind::Local(Local::Get(0)), REPLAY_MODE, bytes, &mut heap, &mut segment, &mut files,
        &mut stack, &mut slots, &mut frame, usize::MAX, &mut fuel,
    );
    assert!(matches!(operation, Operation::Intrinsic(Ok(()))));
    assert!(matches!(control, Some((Ok(ReplayProgress::InvalidTarget), None))));
    assert_eq!(frame, ReplayFrame { pc: usize::MAX, ..initial });
    assert_eq!((fuel, stack.as_slice(), slots), (0, &[caller, literal(1)][..], [literal(1)]));
}

#[test]
fn condition_records_the_exact_popped_word_before_committing_the_edge() {
    use omega64lang_core::audit_rules::K5_ROWS;
    use omega64lang_core::control::{ReplayFrame, ReplayProgress};
    use omega64lang_core::procedure::{dispatch, Kind};
    use omega64lang_core::scalar_closure::{empty_segment, Failure, Seal, SealFault};

    let frame = ReplayFrame { pc: 2, base: 1, depth: 2 };
    let caller = literal(17);
    for value in [0, 1, 1 << 63, u64::MAX] {
        for target in [5, 6, 2] {
            for sourced in [false, true] {
                let mut segment = empty_segment();
                let word = if sourced {
                    segment.record(22, [literal(value), literal(0), literal(0)], value).unwrap().0
                } else {
                    literal(value)
                };
                let mut stack = vec![caller, literal(9), word];
                let mut current = frame;
                let mut left = 2;
                let (out, receipt) = dispatch(
                    &mut stack, &mut current, 6, &mut left, Kind::If(target), &mut segment,
                );
                let mut expected = frame;
                if target == 5 {
                    expected.pc = if value == 0 { 5 } else { 3 };
                    assert!(matches!(out, Ok(ReplayProgress::Moved)));
                } else {
                    assert!(matches!(out, Ok(ReplayProgress::InvalidTarget)));
                }
                assert_eq!(current, expected);
                assert_eq!(stack, [caller, literal(9)]);
                assert_eq!(left, 1);
                let (sealed, (condition, edges)) = receipt.unwrap();
                assert_eq!(sealed, None);
                assert_eq!(condition.value, u64::from(value != 0));
                let rows = 3 + usize::from(sourced);
                assert_eq!(condition.origin, Some((0, rows as u64 - 1)));
                assert_eq!(edges, if sourced { 4 } else { 2 });
                assert_eq!((segment.ordinal(), segment.rows()), (0, rows));
                // Check that the prefix and result still resolve to the original values.
                let (_, refs) = segment.record(
                    22, [word, condition, literal(0)], value.wrapping_add(condition.value),
                ).unwrap();
                assert_eq!(refs, if sourced { 3 } else { 2 });
                assert_eq!(segment.seal().unwrap(), Seal { rows: rows + 1, scalar: true });
            }
        }
    }

    for rows in K5_ROWS - 3..=K5_ROWS {
        let mut segment = empty_segment();
        for _ in 1..rows {
            segment.record(22, [literal(0); 3], 0).unwrap();
        }
        let word = segment.record(22, [literal(1), literal(0), literal(0)], 1).unwrap().0;
        let mut stack = vec![caller, word];
        let mut current = frame;
        let mut left = 1;
        let (out, receipt) = dispatch(
            &mut stack, &mut current, 6, &mut left, Kind::If(5), &mut segment,
        );
        assert!(matches!(out, Ok(ReplayProgress::Moved)));
        assert_eq!(current, ReplayFrame { pc: 3, ..frame });
        assert_eq!(stack, [caller]);
        assert_eq!(left, 0);
        let (sealed, (condition, edges)) = receipt.unwrap();
        let rollover = rows > K5_ROWS - 3;
        let ordinal = usize::from(rollover);
        let count = if rollover { 3 } else { K5_ROWS };
        assert_eq!(sealed, rollover.then_some(Seal { rows, scalar: true }));
        assert_eq!((segment.ordinal(), segment.rows()), (ordinal, count));
        assert_eq!(condition.value, 1);
        assert_eq!(condition.origin, Some((ordinal, count as u64 - 1)));
        assert_eq!(edges, if rollover { 2 } else { 4 });
        assert_eq!(segment.seal().unwrap(), Seal { rows: count, scalar: true });
    }

    // The host must count the receipt even when the target is rejected.
    let mut segment = empty_segment();
    for _ in 0..K5_ROWS {
        segment.record(22, [literal(0); 3], 0).unwrap();
    }
    let mut trace = super::k5::Trace::from_segment(segment);
    let mut stack = vec![caller, literal(0)];
    let mut current = frame;
    let mut left = 1;
    let out = trace.dispatch(&mut stack, &mut current, 6, &mut left, Kind::If(6));
    assert!(matches!(out, Ok(ReplayProgress::InvalidTarget)));
    assert_eq!((stack, current, left), (vec![caller], frame, 0));
    let stats = trace.finish().unwrap();
    assert_eq!((stats.segments, stats.rows, stats.edges), (2, K5_ROWS as u64 + 3, 2));

    // A bad full segment distinguishes a skipped write from an attempted seal.
    for (ticks, has_word, target) in [
        (0, true, 5), (0, false, 6), (2, false, 6), (2, true, 5), (2, true, 6),
    ] {
        let mut segment = empty_segment();
        segment.record(22, [literal(0); 3], 1).unwrap();
        for _ in 1..K5_ROWS {
            segment.record(22, [literal(0); 3], 0).unwrap();
        }
        let fault = SealFault::Rejected(true, Failure::Rule(0));
        let mut stack = vec![caller];
        if has_word {
            stack.push(literal(0));
        }
        let mut current = frame;
        let mut left = ticks;
        let (out, receipt) = dispatch(
            &mut stack, &mut current, 6, &mut left, Kind::If(target), &mut segment,
        );
        if ticks == 0 {
            assert!(matches!(out, Ok(ReplayProgress::Fuel)));
        } else if !has_word {
            assert!(matches!(out, Ok(ReplayProgress::EmptyFrame)));
        } else {
            assert_eq!(out.err(), Some(fault));
        }
        assert_eq!(current, frame);
        assert_eq!(left, ticks.saturating_sub(1));
        if ticks == 0 && has_word {
            assert_eq!(stack, [caller, literal(0)]);
        } else {
            assert_eq!(stack, [caller]);
        }
        assert_eq!(receipt, None);
        assert_eq!((segment.ordinal(), segment.rows()), (0, K5_ROWS));
        assert_eq!(segment.seal(), Err(fault));
    }
}

const CHILD_CONDITION: &[u8] = b"fn leaf | : 0 0 plus ; fn main | : leaf if 9 return end 0 ;";

#[test]
fn call_boundary_keeps_the_child_return_origin_for_the_parent_condition() {
    use omega64lang_core::control::{ReplayFrame, ReplayProgress, ReplayWord};
    use omega64lang_core::front_guard::{advance_control, advance_operation, enter_call};
    use omega64lang_core::procedure::{begin_replay, fetch_instruction, Kind, REPLAY_MODE};
    use omega64lang_core::scalar_closure::Seal;

    let bytes = CHILD_CONDITION;
    let functions = source::parse(bytes).unwrap();
    let mut root = begin_replay(&functions, bytes, 11).unwrap();
    let parent_code = &functions[root.id].code;
    let child_code = &functions[0].code;
    let (call, _) = fetch_instruction(parent_code, root.frame, root.stack.len()).unwrap();
    assert_eq!(call.kind, Kind::Call(0));
    let mut child_slots = [literal(0); 64];
    let mut child = enter_call(
        &functions, root.id, 0, root.frame, &mut root.stack, &mut child_slots, &mut root.fuel,
    ).unwrap().unwrap();
    assert_eq!((child, root.fuel), (ReplayFrame { pc: 0, base: 0, depth: 2 }, 8));

    for _ in 0..3 {
        let (data, _) = fetch_instruction(child_code, child, root.stack.len()).unwrap();
        let (_, step) = advance_operation(
            data.kind, REPLAY_MODE, bytes, &mut root.heap, &mut root.segment, &mut root.files,
            &mut root.stack, &mut child_slots[..functions[0].slots], &mut child, child_code.len(),
            &mut root.fuel,
        );
        assert!(matches!(step, Some((Ok(ReplayProgress::Moved), None))));
    }
    let (finish, _) = fetch_instruction(child_code, child, root.stack.len()).unwrap();
    let result = advance_control(
        &mut root.stack, &mut child, child_code.len(), &mut root.fuel, finish.kind,
        &mut root.segment,
    );
    assert!(matches!(result, (Ok(ReplayProgress::Returned), None)));
    let returned = ReplayWord { value: 0, origin: Some((0, 0)) };
    assert_eq!(root.stack, [returned]);
    assert_eq!((child, root.fuel), (ReplayFrame { pc: 3, base: 0, depth: 2 }, 2));

    let result = advance_control(
        &mut root.stack, &mut root.frame, parent_code.len(), &mut root.fuel, call.kind,
        &mut root.segment,
    );
    assert!(matches!(result, (Ok(ReplayProgress::Moved), None)));
    assert_eq!((root.frame, root.fuel), (ReplayFrame { pc: 1, base: 0, depth: 1 }, 2));
    let resumed_word = root.stack[0];

    let (condition, _) = fetch_instruction(parent_code, root.frame, root.stack.len()).unwrap();
    let (progress, receipt) = advance_control(
        &mut root.stack, &mut root.frame, parent_code.len(), &mut root.fuel, condition.kind,
        &mut root.segment,
    );
    assert!(matches!(progress, Ok(ReplayProgress::Moved)));
    assert_eq!((root.frame, root.fuel), (ReplayFrame { pc: 5, base: 0, depth: 1 }, 1));
    assert!(root.stack.is_empty());
    assert_eq!(receipt, Some((None, (ReplayWord { value: 0, origin: Some((0, 3)) }, 4))));
    assert_eq!(resumed_word, returned);
    assert_eq!(root.segment.ordinal(), 0);
    assert_eq!(root.segment.seal(), Ok(Seal { rows: 4, scalar: true }));
}

#[test]
fn call_boundary_keeps_the_stack_prefix_and_copies_complete_arguments() {
    use omega64lang_core::control::{Fault, ReplayFrame};
    use omega64lang_core::front_guard::enter_call;
    use omega64lang_core::scalar_closure::empty_segment;

    let bytes = b"fn leaf left right | saved : left ; \
        fn caller | : 17 0 0 leaf plus ; fn main | : caller ;";
    let functions = source::parse(bytes).unwrap();
    let mut segment = empty_segment();
    let sourced_zero = segment.record(22, [literal(0); 3], 0).unwrap().0;
    let other_zero = segment.record(22, [literal(0); 3], 0).unwrap().0;
    let parent = ReplayFrame { pc: 3, base: 1, depth: 2 };
    let words = [sourced_zero, literal(17), sourced_zero, other_zero];

    // The right argument is paid first. One tick leaves the whole left word.
    let (mut stack, mut fuel) = (words.to_vec(), 1);
    let mut slots = [literal(91); 64];
    assert_eq!(
        enter_call(&functions, 1, 0, parent, &mut stack, &mut slots, &mut fuel),
        Some(Err(Fault::Fuel)),
    );
    assert_eq!((stack.as_slice(), fuel), (&words[..3], 0));

    let (mut stack, mut fuel) = (words.to_vec(), 2);
    let mut slots = [literal(91); 64];
    assert_eq!(
        enter_call(&functions, 1, 0, parent, &mut stack, &mut slots, &mut fuel),
        Some(Ok(ReplayFrame { pc: 0, base: 2, depth: 3 })),
    );
    assert_eq!((stack.as_slice(), fuel), (&words[..2], 0));
    assert_eq!(&slots[..3], &[sourced_zero, other_zero, literal(0)]);
}

#[test]
fn call_boundary_preserves_the_parent_slot_and_stack_prefix_in_replay() {
    let bytes = b"fn leaf | keep : 0 >keep keep ; \
        fn main | keep : 0 0 plus >keep 0 0 plus leaf drop if 7 return end keep if 8 return end 0 ;";
    let functions = source::parse(bytes).unwrap();
    let run = super::replay::replay(&functions, bytes, 25).unwrap();
    // The child writes slot 0 of its own frame. Each parent condition consumes
    // the sourced zero it received from its own stack or local slot.
    assert_eq!((run.stats.ticks, run.stats.instructions, run.stats.peak_calls), (25, 18, 2));
    assert_eq!((run.k5.segments, run.k5.rows, run.k5.edges), (1, 8, 8));
}

#[test]
fn call_boundary_replay_reports_the_first_fuel_error_on_either_side_of_resume() {
    let bytes = CHILD_CONDITION;
    let functions = source::parse(bytes).unwrap();
    for (fuel, error) in [
        (8, "fn 0, source byte 16: tick limit exceeded"),
        (9, "fn 1, source byte 40: tick limit exceeded"),
        (10, "fn 1, source byte 56: tick limit exceeded"),
    ] {
        assert_eq!(super::replay::replay(&functions, bytes, fuel).err().as_deref(), Some(error));
    }
    let run = super::replay::replay(&functions, bytes, 11).unwrap();
    assert_eq!((run.stats.ticks, run.stats.instructions), (11, 8));
    assert_eq!((run.k5.segments, run.k5.rows, run.k5.edges), (1, 4, 4));
}

#[test]
fn replay_startup_checks_graph_then_source_quota_before_fuel() {
    use super::replay::replay;

    let oversized = vec![0; 32_000_001];
    let mut functions = source::parse(b"fn spare | : 7 ; fn main | : 0 ;").unwrap();
    assert_eq!(
        replay(&[], &oversized, 0).err().as_deref(),
        Some("fn 0, instruction 0: invalid control graph"),
    );
    assert_eq!(
        replay(&functions, &oversized, 0).err().as_deref(),
        Some("buffer cell limit exceeded"),
    );
    functions[1].code[1].kind = source::Kind::Loop;
    assert_eq!(
        replay(&functions, &oversized, 0).err().as_deref(),
        Some("fn 1, instruction 1: invalid control graph"),
    );
}

#[test]
fn replay_startup_reaches_only_the_last_function_after_three_ticks() {
    use super::replay::replay;

    let bytes = b"fn spare | : 7 ; fn main | : 0 ;";
    let functions = source::parse(bytes).unwrap();
    for fuel in 0..3 {
        assert_eq!(
            replay(&functions, bytes, fuel).err().as_deref(),
            Some("tick limit exceeded"),
            "fuel {fuel}",
        );
    }
    assert_eq!(
        replay(&functions, bytes, 3).err().as_deref(),
        Some("fn 1, source byte 29: tick limit exceeded"),
    );
    let run = replay(&functions, bytes, 4).unwrap();
    assert_eq!((run.stats.ticks, run.stats.instructions), (4, 2));
    assert_eq!(run.stats.buffers, 3);
    assert_eq!((run.stats.peak_cells, run.stats.charged_cells), (32, 32));
}

#[test]
fn replay_charges_each_loop_header_and_uses_the_full_condition_word() {
    for (value, yes, no) in [(0, 7, 0), (1u64 << 63, 0, 7), (u64::MAX, 0, 7)] {
        let input = format!("fn main | : loop {value} if {yes} return else {no} return end end 9 ;");
        let bytes = input.as_bytes();
        let functions = source::parse(bytes).unwrap();
        let run = super::replay::replay(&functions, bytes, 7).unwrap();
        assert_eq!((run.stats.ticks, run.stats.instructions, run.k5.rows), (7, 5, 3));
        for ticks in 3..7 {
            let err = super::replay::replay(&functions, bytes, ticks).err().unwrap();
            assert!(err.ends_with("tick limit exceeded"), "{err}");
        }
    }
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

#[test]
fn business_verdict_checks_actual_bytes_before_closed_goals() {
    use omega64lang_core::business_verdict::{check, Error};
    use omega64lang_core::business_render::{BodyError, Part, ProgramError};
    let run = |src, goals, rust| check(src, goals, rust, BUSINESS_TRUSTED);
    let rust = BUSINESS_RUST.as_bytes();
    let prefix = run(BUSINESS_SOURCE, BUSINESS_GOALS, rust).unwrap();
    assert_eq!(prefix, b"// independently selected prefix\n");
    assert!(matches!(run(b"", b"", b""), Err(Error::Empty)));
    assert!(matches!(run(b"", b"bad", b""), Err(Error::Input(true, _))));
    assert!(matches!(run(BUSINESS_SOURCE, b"", b""), Err(Error::Length(4, 0))));
    let wrong = BUSINESS_RUST.replace("24,v0,", "24,v1,");
    let bad_goals = std::str::from_utf8(BUSINESS_GOALS).unwrap().replace("41 1 0 42", "41 1 0 41");
    for goals in [BUSINESS_GOALS, bad_goals.as_bytes()] {
        let err = run(BUSINESS_SOURCE, goals, wrong.as_bytes()).unwrap_err();
        match err {
            Error::Program(4, ProgramError::Body(_, BodyError::Bytes(diff))) =>
                assert!(matches!(diff.part, Part::Row(2))),
            other => panic!("unexpected verdict {other:?}"),
        }
    }
    assert!(matches!(run(BUSINESS_SOURCE, bad_goals.as_bytes(), rust), Err(Error::Closure(_))));
}

fn check_example(rust: &[u8]) -> Result<(), String> {
    super::business::check_business(BUSINESS_SOURCE, BUSINESS_GOALS, rust, BUSINESS_TRUSTED).map(|_| ())
}

#[test]
fn business_input_decodes_both_files_and_preserves_raw_edges() {
    use omega64lang_core::business_input::{read_inputs, NAMES};

    let table = NAMES.map(str::as_bytes);
    let (nodes, goals) = read_inputs(
        b"# blank\n\x0c\r\nplus\t0xFFFFFFFFFFFFFFFF 01 0# comment\ncrt $0 0 $0",
        b"plus +18446744073709551615 +01 0 +0\r\ncrt 0 0 0 0",
        &table,
    ).unwrap();
    assert_eq!((nodes.len(), goals.len()), (2, 2));
    let a = nodes[0];
    let b = nodes[1];
    assert_eq!((a.op, a.refs, a.x, a.y, a.z), (22, 0, u64::MAX, 1, 0));
    assert_eq!((b.op, b.refs, b.x, b.y, b.z), (13, 5, 0, 0, 0));
    let g = goals[0];
    assert_eq!((g.op, g.x, g.y, g.z, g.out), (22, u64::MAX, 1, 0, 0));
    assert_eq!(goals[1].op, 13);
    let (nodes, _) = read_inputs(b"x 1 0 0", b"", &[b"x", b"x"]).unwrap();
    assert_eq!(nodes[0].op, 1);
}

#[test]
fn business_input_reports_physical_lines_and_first_limit() {
    use omega64lang_core::business_input::{read_inputs, InputError::*, NAMES};

    let table = NAMES.map(str::as_bytes);
    let err = |s: &[u8], g: &[u8]| read_inputs(s, g, &table).err().unwrap();
    for bad in ["+", "$", "0x", "+1", "0Xf", "0x10000000000000000", "18446744073709551616"] {
        let input = format!("\n # row\nplus 0 0 {bad}\n");
        assert_eq!(err(input.as_bytes(), b"bad"), (false, Syntax(3)));
    }
    for bad in ["", "#", "0x0", "$0", "+", "18446744073709551616", "0 #"] {
        let input = format!("plus 0 0 0 0\nplus 0 0 0 {bad}");
        assert_eq!(err(b"", input.as_bytes()), (true, Syntax(2)));
    }
    assert_eq!(err(b"", b"\n"), (true, Syntax(1)));
    assert_eq!(err(&vec![b' '; 524289], b""), (false, Limit));
    assert_eq!(err(&vec![b' '; 524288], &vec![b' '; 524289]), (true, Limit));
    let src = "plus 0 1 0\n".repeat(4096);
    let goal = "plus 0 1 0 1\n".repeat(4096);
    assert!(read_inputs(format!("{src}# ok\n").as_bytes(), goal.as_bytes(), &table).is_ok());
    assert_eq!(err(format!("{src}bad").as_bytes(), b""), (false, Limit));
    assert_eq!(err(b"", format!("{goal}bad").as_bytes()), (true, Syntax(4097)));
    assert_eq!(err(b"", format!("{goal}plus 0 1 0 1").as_bytes()), (true, Limit));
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
fn machine_local_instruction_uses_the_selected_slots_and_decimal_bytes() {
    use omega64lang_core::audit_rules::append_machine_local;
    use omega64lang_core::control::Local;

    let mut bytes = b"prefix\n".to_vec();
    assert_eq!(append_machine_local(&mut bytes, Local::Push(u64::MAX), 0, 128), Some(1));
    assert_eq!(append_machine_local(&mut bytes, Local::Get(12), 1, 128), Some(2));
    assert_eq!(append_machine_local(&mut bytes, Local::Set(34), 2, 128), Some(1));
    assert_eq!(&bytes, b"prefix\nlet s0=18446744073709551615u64;\nlet s1=r12;\nr34=s1;\n");
    let before = bytes.clone();
    for (local, depth, limit) in [
        (Local::Get(0), 128, 128),
        (Local::Push(0), usize::MAX, usize::MAX),
        (Local::Set(0), 0, 128),
        (Local::Set(0), 129, 128),
    ] {
        assert_eq!(append_machine_local(&mut bytes, local, depth, limit), None);
        assert_eq!(bytes, before);
    }
}

#[test]
fn machine_call_uses_the_resolved_name_and_consecutive_stack_slots() {
    use omega64lang_core::audit_rules::append_machine_call;

    let mut bytes = b"prefix\n".to_vec();
    assert_eq!(append_machine_call(&mut bytes, b"zero", 3, 0, 128), Some(4));
    assert_eq!(append_machine_call(&mut bytes, b"choose", 13, 3, 128), Some(11));
    assert_eq!(&bytes, b"prefix\nlet s3=zero();\nlet s10=choose(s10,s11,s12,);\n");

    assert_eq!(append_machine_call(&mut bytes, b"one", 128, 1, 128), Some(128));
    assert!(bytes.ends_with(b"let s127=one(s127,);\n"));
    let before = bytes.clone();
    for (depth, args, limit) in [(1, 2, 128), (128, 0, 128), (129, 2, 128), (usize::MAX, 0, usize::MAX)] {
        assert_eq!(append_machine_call(&mut bytes, b"call", depth, args, limit), None);
        assert_eq!(bytes, before);
    }
}

#[test]
fn machine_instructions_carry_their_linear_stack_depth() {
    use omega64lang_core::control::Local;
    use source::{Kind, PRIMITIVES, REQUIRE_ROW, SHOW_ROW, VALUE_LIMIT};

    let machine = [
        include_bytes!("../predicates.o64").as_slice(),
        b"\n",
        include_bytes!("../machine.o64").as_slice(),
        b"\n",
        source::machine_row(include_bytes!("../native.o64")).unwrap(),
    ]
    .concat();
    let functions = source::parse_machine(&machine).unwrap();
    assert_eq!(functions.last().unwrap().args, 5);
    let mut counts = [0; 10];
    for (id, function) in functions.iter().enumerate() {
        let mut depth = 0;
        for instruction in &function.code {
            assert_eq!(instruction.depth, depth, "source byte {}", instruction.pos);
            let (group, take, give) = match instruction.kind {
                Kind::Local(Local::Push(_) | Local::Get(_)) => (0, 0, 1),
                Kind::Local(Local::Set(_)) => (1, 1, 0),
                Kind::Call(callee) => {
                    assert!(callee < id);
                    (2, functions[callee].args, 1)
                }
                Kind::Op(REQUIRE_ROW) => (3, 2, 0),
                Kind::Op(SHOW_ROW) => (4, 4, 0),
                Kind::Op(op) => {
                    let (_, take, give) = PRIMITIVES[op];
                    (5, take, give)
                }
                Kind::If(_) => {
                    assert_eq!(depth, 1);
                    (6, 1, 0)
                }
                Kind::Else(_) | Kind::End(_) | Kind::Loop | Kind::Break(_) => {
                    assert_eq!(depth, 0);
                    (7, 0, 0)
                }
                Kind::Return | Kind::Finish => {
                    assert_eq!(depth, 1);
                    (if matches!(instruction.kind, Kind::Finish) { 9 } else { 8 }, 1, 0)
                }
                Kind::Text { .. } => panic!("text at source byte {}", instruction.pos),
            };
            counts[group] += 1;
            depth = depth.checked_sub(take).unwrap() + give;
            assert!(depth <= VALUE_LIMIT);
        }
        assert!(matches!(function.code.last().unwrap().kind, Kind::Finish));
        assert_eq!(depth, 0);
    }
    assert!(counts.iter().all(|count| *count > 0), "{counts:?}");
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

    for (old, new) in [
        ("let s0=r1;", "let s0=r2;"),
        ("let s0=0u64;", "let s0=1u64;"),
        ("=m_valid(s0,s1,s2,s3,);", "=m_vxlid(s0,s1,s2,s3,);"),
        ("=m_valid(s0,s1,s2,s3,);", "=m_valid(s1,s0,s2,s3,);"),
    ] {
        let changed = target.replacen(old, new, 1);
        assert_ne!(target, changed);
        let reference = target.as_bytes().iter().zip(changed.as_bytes())
            .position(|(expected, actual)| expected != actual).unwrap();
        let error = check(machine, native, &changed).unwrap_err();
        assert!(error.contains(&format!("byte {reference}:")), "{error}");
    }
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
fn replay_driver_counts_finish_in_each_nested_frame() {
    let bytes = b"fn leaf | : 0 ; fn relay | : leaf ; fn wrap | : relay ; fn main | : wrap ;";
    let functions = source::parse(bytes).unwrap();

    // Three startup ticks and one literal. Three calls, the literal, and
    // four finishes all count as instructions, including the free finishes.
    let run = super::replay::replay(&functions, bytes, 4).unwrap();
    assert_eq!(run.stats.instructions, 8);
    assert_eq!((run.stats.ticks, run.stats.peak_calls), (4, 4));
}

const NESTED_REPLAY_OUTPUT: &str = "\
fn leaf | : `program.rs` `replayed` save 0 0 plus ;
fn relay | carry : leaf >carry carry ;
fn choose | carry : relay >carry
    loop carry if carry return end break end
    carry
;
fn main | result : choose >result `program.nodes` 1 save result 0 plus ;
";

#[test]
fn replay_driver_preserves_nested_origin_through_root_finish() {
    let bytes = NESTED_REPLAY_OUTPUT.as_bytes();
    let functions = source::parse(bytes).unwrap();
    let run = super::replay::replay(&functions, bytes, 33).unwrap();

    // The leaf's plus contributes one row. The condition contributes three
    // more rows with four edges, including the edge to that plus. Main's plus
    // adds a row that also references the word returned through the loop.
    assert_eq!((run.k5.segments, run.k5.rows, run.k5.edges), (1, 5, 5));
    // Leaf, relay, choose, and main execute 7 + 4 + 8 + 9 instructions.
    assert_eq!((run.stats.ticks, run.stats.instructions, run.stats.peak_calls), (33, 28, 4));
    assert_eq!(run.files.rust.as_deref(), Some(b"replayed".as_slice()));
    assert_eq!(run.files.nodes.as_deref(), Some(bytes));
}

#[test]
fn replay_driver_reports_first_fuel_fault_across_nested_frames() {
    let bytes = NESTED_REPLAY_OUTPUT.as_bytes();
    let functions = source::parse(bytes).unwrap();

    // Startup costs 3, then leaf costs 11, relay 2, choose 5, and main 12.
    // At 13 ticks the leaf has entered plus and cannot pay its output tick.
    // Free child finishes expose the following parent slots at 14 and 16.
    for (fuel, id, pos) in [(13, 0, 45), (14, 1, 76), (16, 2, 117), (19, 2, 139), (27, 3, 238), (32, 3, 247)] {
        assert_eq!(
            super::replay::replay(&functions, bytes, fuel).err(),
            Some(format!("fn {id}, source byte {pos}: tick limit exceeded")),
            "fuel {fuel}",
        );
    }
}

#[test]
fn replay_driver_rejects_a_nonzero_nested_result_after_saves() {
    let input = NESTED_REPLAY_OUTPUT.replace("0 0 plus", "0 1 plus");
    let bytes = input.as_bytes();
    let functions = source::parse(bytes).unwrap();

    // The same budget completes both saves. The true branch relays the
    // leaf's nonzero word via explicit return, then main rejects it.
    assert_eq!(
        super::replay::replay(&functions, bytes, 33).err().as_deref(),
        Some("main returned 1, expected 0"),
    );
}

mod replay_fault_stop {
    use super::source;
    use omega64lang_core::control::{literal, Fault, LocalFault, ReplayProgress, ReplayWord};
    use omega64lang_core::front_guard::{drive_replay, DriveFault, ReplayObserver};
    use omega64lang_core::procedure::{
        begin_replay, DataFault, DispatchStatus, FinishFault, Instruction, Kind, Operation,
        ReplayStart, StartFault,
    };
    use omega64lang_core::procedure_render::{self, AuditError};
    use omega64lang_core::scalar_closure::Seal;

    const INPUT: &str = "fn leaf left right | : left right plus ;
fn relay | : 0 0 plus 0 leaf ;
fn main | : `program.rs` `saved` save `program.nodes` 1 save 0 0 plus relay plus ;
";

    #[derive(Debug, PartialEq, Eq)]
    enum ControlEvent {
        Call { callee: usize, depth: usize },
        Finish { depth: usize },
        Moved,
        Returned,
        Other,
        Finishing,
    }

    #[derive(Default)]
    struct StopObserver {
        control: Vec<ControlEvent>,
        last_fetch: Option<(usize, usize, usize)>,
        numeric_push_fault: Option<(usize, Option<(Option<Seal>, u64)>)>,
    }

    impl ReplayObserver for StopObserver {
        fn instruction(&mut self, ins: &Instruction, depth: usize, rows: usize) {
            self.last_fetch = Some((ins.pos, depth, rows));
            match ins.kind {
                Kind::Call(callee) => self.control.push(ControlEvent::Call { callee, depth }),
                Kind::Finish => self.control.push(ControlEvent::Finish { depth }),
                _ => {}
            }
        }

        fn data(&mut self, op: &Operation, ordinal: usize) {
            if let Operation::Numeric((Err(DataFault::Output(Fault::Fuel)), receipt)) = op {
                self.numeric_push_fault = Some((ordinal, *receipt));
            }
        }

        fn control(&mut self, status: &DispatchStatus, _: usize) {
            self.control.push(match status.0 {
                Ok(ReplayProgress::Moved) => ControlEvent::Moved,
                Ok(ReplayProgress::Returned) => ControlEvent::Returned,
                _ => ControlEvent::Other,
            });
        }

        fn moved(&mut self, _: usize, _: usize) {}

        fn finishing(&mut self) {
            self.control.push(ControlEvent::Finishing);
        }
    }

    const CALLS: [ControlEvent; 2] = [
        ControlEvent::Call {
            callee: 1,
            depth: 1,
        },
        ControlEvent::Call {
            callee: 0,
            depth: 2,
        },
    ];
    const FIRST_WORD: ReplayWord = ReplayWord {
        value: 0,
        origin: Some((0, 0)),
    };
    const LEFT_ARGUMENT: ReplayWord = ReplayWord {
        value: 0,
        origin: Some((0, 1)),
    };

    fn run(
        input: &str,
        fuel: usize,
    ) -> (ReplayStart, StopObserver, Result<Option<Seal>, DriveFault>) {
        let bytes = input.as_bytes();
        let functions = source::parse(bytes).unwrap();
        let mut root = begin_replay(&functions, bytes, fuel).unwrap();
        let mut observer = StopObserver::default();
        let result = drive_replay(&functions, bytes, fuel, &mut root, &mut observer);
        (root, observer, result)
    }

    fn assert_saved_prefix(root: &ReplayStart, input: &str) {
        assert_eq!(root.files.rust.as_deref(), Some(b"saved".as_slice()));
        assert_eq!(root.files.nodes.as_deref(), Some(input.as_bytes()));
        assert_saved_heap(&root.heap, input);
    }

    fn assert_saved_heap(heap: &omega64lang_core::buffer_rules::ReplayHeap, input: &str) {
        let cells = input.len() + b"program.rssavedprogram.nodes".len();
        assert_eq!(heap.counters(), (cells, cells, cells));
    }

    fn audit_run(
        input: &str,
        budget: usize,
    ) -> (StopObserver, Result<(ReplayStart, Option<Seal>), AuditError>) {
        let bytes = input.as_bytes();
        let functions = source::parse(bytes).unwrap();
        let limit = super::super::ARTIFACT_LIMIT;
        let (user, nodes) = source::render(&functions, bytes, limit).unwrap();
        let prelude = b"// runtime\n";
        let rust = [prelude.as_slice(), &user].concat();
        let mut observer = StopObserver::default();
        let result = procedure_render::audit(
            &functions, bytes, limit, &rust, prelude.len(), &nodes, budget, &mut observer,
        );
        (observer, result)
    }

    #[test]
    fn joint_audit_rejects_a_run_receipt_from_another_record() {
        use omega64lang_core::procedure_render::{RuntimeAuditError, RuntimeRun};

        let compiler = concat!(
            include_str!("../predicates.o64"),
            include_str!("../words.o64"),
            include_str!("../self.o64"),
            include_str!("../compile.o64"),
        );
        let binary = include_str!("../../crates/omega64lang-core/src/procedure_render/binary.rs");
        let canonical = super::project_run_text(binary).unwrap();
        let changed_model = binary.replacen("\nmode: 0,\n", "\nmode: 1,\n", 1);
        let alternate = super::project_run_text(&changed_model).unwrap();
        let first = canonical.find("\nmode: 0,\n").unwrap() + "\nmode: ".len();
        assert_eq!(alternate, canonical.replacen("\nmode: 0,\n", "\nmode: 1,\n", 1));
        assert_eq!(canonical.len(), alternate.len());

        // This test supplies the tail at the joint auditor's host boundary.
        // The production include and full runtime are covered by the host tests.
        let prelude = "impl H{\n";
        let tails = [canonical.as_bytes(), alternate.as_bytes()];
        let limit = super::super::ARTIFACT_LIMIT;
        let budget = super::super::replay::TICK_LIMIT;
        assert!(compiler.contains("rust runtime drop"));
        for (record, tail) in [canonical.as_str(), alternate.as_str()].into_iter().enumerate() {
            let prefix = format!("{prelude}{tail}");
            let compiler = compiler.replacen("rust runtime drop", &format!("rust @{prefix}@ cat"), 1);
            let input = format!("{compiler}fn main | : 1 compile_self ;\n");
            let input = input.as_bytes();
            let functions = source::parse(input).unwrap();
            let (user, nodes) = source::render(&functions, input, limit).unwrap();
            let rust = [prefix.as_bytes(), user.as_slice()].concat();
            let split = prefix.len();

            for (receipt, tail) in tails.into_iter().enumerate() {
                let result = procedure_render::audit_with_runtime(
                    &functions, input, limit, &rust, split, &nodes, budget,
                    &mut StopObserver::default(),
                    |actual_prefix| {
                        assert_eq!(actual_prefix, prefix.as_bytes());
                        Ok::<_, ()>(RuntimeRun { line: 2, start: prelude.len(), bytes: tail.to_vec() })
                    },
                );
                match result {
                    Ok((root, _)) if record == receipt => {
                        assert_eq!(root.files.rust.as_deref(), Some(rust.as_slice()));
                        assert_eq!(root.files.nodes.as_deref(), Some(nodes.as_slice()));
                    }
                    Err(RuntimeAuditError::Run(run, offset)) if record != receipt => {
                        assert_eq!(run.start, prelude.len());
                        assert_eq!(run.bytes.as_slice(), tail);
                        assert_eq!(offset, first);
                    }
                    _ => panic!("unexpected joint audit result for record {record}, receipt {receipt}"),
                }
            }

            let mut foreign_rust = rust.clone();
            foreign_rust[prelude.len() + first] = tails[1 - record][first];
            let result = procedure_render::audit_with_runtime(
                &functions, input, limit, &foreign_rust, split, &nodes, budget,
                &mut StopObserver::default(),
                |_| -> Result<RuntimeRun, ()> { panic!("host callback ran before core rejection") },
            );
            let Err(RuntimeAuditError::Core(AuditError::Files(saved))) = result else {
                panic!("expected saved-file rejection for record {record}");
            };
            assert_eq!(saved.rust.as_deref(), Some(rust.as_slice()));
            assert_eq!(saved.nodes.as_deref(), Some(nodes.as_slice()));
        }
    }

    #[test]
    fn save_failure_preserves_the_paid_prefix() {
        use omega64lang_core::procedure::SaveFault::{Duplicate, Name, NonByte};
        use DataFault::{Handle, Host, Take};

        // Startup and the first save spend 8 ticks. Building [256] spends 8
        // more. The prefix word and both operands bring the total to 19.
        for (args, fuel, fault, left, keeps_name) in [
            ("bad `program.nodes`", 23, Host(NonByte), 1, false),
            ("`program.nodes` bad", 23, Host(NonByte), 1, false),
            ("`other` bad", 23, Host(Name), 1, false),
            ("`program.rs` bad", 23, Host(Duplicate(false)), 1, false),
            ("bad `program.nodes`", 21, Take(Fault::Fuel), 0, true),
            // The right handle fails before the unpaid left pop.
            ("bad 0", 21, Handle(0), 0, true),
            ("bad 0", 23, Handle(0), 2, true),
            ("0 bad", 23, Handle(0), 1, false),
        ] {
            let input = format!(
                "fn main | bad : `program.rs` `kept` save buf >bad bad 256 push 99 {args} save ;"
            );
            let (root, observer, result) = run(&input, fuel);
            let Err(DriveFault::Data(0, pos, Operation::Save(status))) = result else {
                panic!("expected second save to fail for {args} with {fuel} ticks");
            };
            assert_eq!(pos, input.rfind("save").unwrap());
            assert_eq!(observer.last_fetch, Some((pos, 1, 0)));
            assert_eq!(status, Err(fault), "{args} with {fuel} ticks");
            assert_eq!(root.fuel, left);
            let bad = root.slots[0];
            assert_eq!(root.heap.buffers()[bad.value as usize], [256]);
            if keeps_name {
                assert_eq!(root.stack, [literal(99), bad]);
            } else {
                assert_eq!(root.stack, [literal(99)]);
            }
            assert_eq!(root.files.rust.as_deref(), Some(b"kept".as_slice()));
            assert!(root.files.nodes.is_none());
        }
    }

    #[test]
    fn audit_boundary_preserves_the_childs_first_fault() {
        // The saved bytes already differ from the rendered files, but the
        // leaf's paid plus fails before replay can reach the file checks.
        let (observer, result) = audit_run(INPUT, 33);
        let plus = INPUT.find("plus").unwrap();
        let Err(AuditError::Drive(DriveFault::Data(0, pos, Operation::Numeric(status)), heap, ordinal, before)) =
            result
        else {
            panic!("audit must report the leaf's numeric fault at source byte {plus}");
        };
        assert_eq!(pos, plus);
        assert_eq!(status, (Err(DataFault::Output(Fault::Fuel)), Some((None, 1))));
        assert_eq!(before, Some(3));
        assert_eq!(ordinal, 0);
        assert_saved_heap(&heap, INPUT);
        assert_eq!(observer.last_fetch, Some((plus, 3, 2)));
        assert_eq!(observer.numeric_push_fault, Some((ordinal, Some((None, 1)))));
        assert_eq!(observer.control, CALLS);
    }

    #[test]
    fn audit_records_the_paid_fault_after_a_zero_price_return() {
        let input = "fn leaf | : 7 ;\nfn main | : leaf fail 0 ;";
        let (observer, result) = audit_run(input, 11);
        let pos = input.find("fail").unwrap();
        match result {
            Err(AuditError::Drive(
                DriveFault::Data(1, reported, Operation::Fail(DataFault::Host(word))),
                _, 0, Some(before),
            )) => {
                assert_eq!(reported, pos);
                assert_eq!(before, 7);
                assert_eq!(word.value, 7);
            },
            _ => panic!("expected the paid fault after the child return"),
        }
        assert_eq!(observer.last_fetch, Some((pos, 1, 0)));
        assert!(observer.control.contains(&ControlEvent::Finish { depth: 2 }));
    }

    #[test]
    fn zero_argument_call_at_depth_limit_keeps_the_fetch_balance() {
        use omega64lang_core::control::Local;
        use omega64lang_core::front_guard::drive_replay_with_fault_fuel;
        use omega64lang_core::procedure::Function;

        // The source reader enforces the depth statically. The checked
        // driver also serves callers supplying a graph directly.
        let functions: Vec<Function> = (0..=128)
            .map(|id| Function {
                pos: id,
                args: 0,
                slots: 0,
                code: vec![
                    Instruction {
                        pos: id,
                        depth: 0,
                        kind: if id == 0 {
                            Kind::Local(Local::Push(0))
                        } else {
                            Kind::Call(id - 1)
                        },
                    },
                    Instruction {
                        pos: id,
                        depth: 1,
                        kind: Kind::Finish,
                    },
                ],
            })
            .collect();
        let mut root = begin_replay(&functions, b"", 7).unwrap();
        let mut observer = StopObserver::default();
        let outcome = drive_replay_with_fault_fuel(&functions, b"", 7, &mut root, &mut observer);
        assert!(matches!(outcome, Err((DriveFault::Enter(1, 1, Some(Fault::Stack)), Some(4)))));
        assert_eq!(observer.last_fetch, Some((1, 128, 0)));
        assert_eq!(root.fuel, 4);
        assert!(root.stack.is_empty());
    }

    #[test]
    fn audit_boundary_preserves_nonzero_closure() {
        let input = INPUT.replace("0 0 plus relay", "0 1 plus relay");
        let (observer, result) = audit_run(&input, 41);
        let Err(AuditError::Drive(DriveFault::Finish(FinishFault::Nonzero(1)), heap, ordinal, before)) =
            result
        else {
            panic!("audit must report the nonzero root closure");
        };
        assert_eq!(ordinal, 0);
        assert_eq!(before, None);
        assert_saved_heap(&heap, &input);
        assert_eq!(observer.last_fetch, Some((input.rfind(';').unwrap(), 1, 4)));
        assert_eq!(observer.control.last(), Some(&ControlEvent::Finishing));
    }

    #[test]
    fn audit_boundary_distinguishes_startup_budget_from_execution() {
        let input = "fn main | : 0 ;";
        let (observer, result) = audit_run(input, 2);
        assert!(matches!(result, Err(AuditError::Start(StartFault::Fuel))));
        assert_eq!(observer.last_fetch, None);

        // Exactly three ticks allow startup and expose the first instruction.
        let (observer, result) = audit_run(input, 3);
        let first = input.find('0').unwrap();
        assert_eq!(observer.last_fetch, Some((first, 1, 0)));
        assert!(
            matches!(result, Err(AuditError::Drive(
                DriveFault::Data(0, pos, Operation::Intrinsic(Err(DataFault::Local(LocalFault::Fuel)))),
                _, 0, Some(0),
            )) if pos == first),
            "audit must report execution fuel exhaustion after startup",
        );
    }

    #[test]
    fn nested_local_get_uses_the_declared_slot_at_the_fuel_boundary() {
        let input = "fn leaf arg | saved : saved ;\nfn main | : 9 leaf ;";
        let load = input.find(": saved").unwrap() + 2;

        // Startup, the caller's push, and the argument pop spend all five ticks.
        let (root, observer, result) = run(input, 5);
        assert!(matches!(
            result,
            Err(DriveFault::Data(0, pos, Operation::Intrinsic(Err(DataFault::Local(LocalFault::Fuel)))))
                if pos == load
        ));
        assert_eq!(observer.last_fetch, Some((load, 2, 0)));
        assert_eq!(observer.control, [ControlEvent::Call { callee: 0, depth: 1 }]);
        assert_eq!(root.fuel, 0);
        assert!(root.stack.is_empty());

        // Slot 1 starts at zero. Reading slot 0 would return the argument 9.
        let (root, observer, result) = run(input, 6);
        assert_eq!(root.stack, [literal(0)]);
        assert_eq!(root.fuel, 0);
        assert!(matches!(result, Ok(None)));
        assert_eq!(observer.control.last(), Some(&ControlEvent::Finishing));
    }

    #[test]
    fn nested_entry_fuel_keeps_the_paid_pop_and_stops_both_callers() {
        // Startup and main spend 3 + 16 ticks. Relay spends 7 preparing the
        // arguments. The final tick pops the right argument at the leaf call.
        let (root, observer, result) = run(INPUT, 27);
        let call = INPUT.find("leaf ;").unwrap();
        assert_eq!(root.fuel, 0);
        assert_eq!(root.stack, [FIRST_WORD, LEFT_ARGUMENT]);
        assert!(
            matches!(
                result,
                Err(DriveFault::Enter(1, pos, Some(Fault::Fuel))) if pos == call
            ),
            "expected the relay's original entry fuel fault at byte {call}"
        );
        assert_eq!(observer.last_fetch, Some((call, 2, 2)));
        assert_eq!(observer.control, CALLS);
        assert_eq!((root.segment.ordinal(), root.segment.rows()), (0, 2));
        assert_saved_prefix(&root, INPUT);
    }

    #[test]
    fn nested_numeric_push_fuel_keeps_the_committed_row_and_receipt() {
        // Two paid entry pops, two local loads, and three ticks for plus
        // advance from 26 to 33. Pushing the result would require tick 34.
        let (root, observer, result) = run(INPUT, 33);
        let plus = INPUT.find("plus").unwrap();
        let receipt = (Err(DataFault::Output(Fault::Fuel)), Some((None, 1)));
        let Err(DriveFault::Data(0, pos, Operation::Numeric(status))) = result else {
            panic!("expected the leaf's original numeric fault at byte {plus}");
        };
        assert_eq!(pos, plus);
        assert_eq!(status, receipt);
        assert_eq!(observer.numeric_push_fault, Some((0, Some((None, 1)))));
        assert_eq!(observer.last_fetch, Some((plus, 3, 2)));
        assert_eq!(observer.control, CALLS);
        assert_eq!((root.fuel, root.stack.as_slice()), (0, &[FIRST_WORD][..]));
        assert_eq!((root.segment.ordinal(), root.segment.rows()), (0, 3));
        assert_saved_prefix(&root, INPUT);
    }

    #[test]
    fn root_nonzero_preserves_the_unsealed_segment() {
        let input = INPUT.replace("0 0 plus relay", "0 1 plus relay");
        let (mut root, _, result) = run(&input, 41);
        assert!(matches!(
            result,
            Err(DriveFault::Finish(FinishFault::Nonzero(1)))
        ));
        assert_eq!(root.fuel, 3);
        assert_eq!(
            root.stack,
            [ReplayWord {
                value: 1,
                origin: Some((0, 3))
            }]
        );
        assert_eq!((root.segment.ordinal(), root.segment.rows()), (0, 4));
        assert_saved_prefix(&root, &input);
        assert_eq!(
            root.segment.seal(),
            Ok(Seal {
                rows: 4,
                scalar: true
            })
        );
    }

    #[test]
    fn successful_returns_resume_each_call_before_root_sealing() {
        use ControlEvent::{Finish, Finishing, Moved, Returned};

        let (root, observer, result) = run(INPUT, 41);
        let Ok(seal) = result else {
            panic!("expected replay success");
        };
        assert_eq!(
            seal,
            Some(Seal {
                rows: 4,
                scalar: true
            })
        );
        assert_eq!(observer.control[..2], CALLS);
        assert_eq!(
            observer.control[2..],
            [
                Finish { depth: 3 },
                Returned,
                Moved,
                Finish { depth: 2 },
                Returned,
                Moved,
                Finish { depth: 1 },
                Returned,
                Finishing,
            ]
        );
        assert_eq!(root.fuel, 3);
        assert_eq!(
            root.stack,
            [ReplayWord {
                value: 0,
                origin: Some((0, 3))
            }]
        );
        assert_eq!((root.segment.ordinal(), root.segment.rows()), (1, 0));
        assert_saved_prefix(&root, INPUT);
    }
}

#[test]
fn runtime_method_checks_the_complete_numeric_segment_before_dispatch() {
    let numbers = bootstrap_numbers();
    let [stack, charge, fresh, text, io, read, handle, cells, append, formatting, packing, saving, method, arm] = super::runtime_methods().unwrap();
    let state = super::STATE;
    let tail = runtime_tail();
    let suffix = format!("{state}impl H{{\n{stack}{charge}{fresh}{text}{io}{read}{handle}{cells}{append}{formatting}{packing}{saving}{method}{arm}{tail}");
    let normal = format!("{numbers}{suffix}");
    super::check_runtime(normal.as_bytes()).unwrap();
    let changed = normal.replacen("fn m_valid(", "fn m_eval(", 1);
    assert_eq!(super::check_runtime(changed.as_bytes()).unwrap_err(),
        "program.rs numeric: line 361, byte 6861: expected 0x76, got 0x65");
    assert_eq!(super::check_runtime(&numbers.as_bytes()[..numbers.len()-1]).unwrap_err(),
        "program.rs numeric: line 839, byte 15912: expected 0x0a, got EOF");
}

fn bootstrap_numbers() -> String {
    let proved = omega64lang_core::business_runtime::proved_prefix().unwrap();
    let numbers: String = proved.split_inclusive('\n').take(839).collect();
    assert_eq!(numbers.len(), 15913);
    assert!(proved[numbers.len()..].starts_with("fn m_row("));
    numbers
}

#[test]
fn runtime_method_detects_wrong_operator_and_wrong_stop_at_file_offset() {
    let [stack, charge, fresh, text, io, read, handle, cells, append, formatting, packing, saving, method, arm] = super::runtime_methods().unwrap();
    let numbers = bootstrap_numbers();
    let state = super::STATE;
    let tail = runtime_tail();
    let methods = format!("{state}impl H{{\n{stack}{charge}{fresh}{text}{io}{read}{handle}{cells}{append}{formatting}{packing}{saving}{method}{arm}{tail}");
    let prefix = format!("{numbers}{methods}");
    super::check_runtime(prefix.as_bytes()).unwrap();
    for (from, to, subject) in [
        ("let s1=128u64;", "let s1=127u64;", "save"),
        ("let s2=46u64;", "let s2=47u64;", "save"),
        ("self.name=self.heap[a as usize]", "self.name=self.heap[0]", "save"),
        ("self.filename(s0,)", "self.filename(r0,)", "save"),
        ("self.files.len() as u64", "0u64", "save"),
        ("let s1=4096u64;", "let s1=4097u64;", "save"),
        ("let s2=16777216u64;", "let s2=16777215u64;", "save"),
        ("self.files.contains_key(&self.name)", "false", "save"),
        ("self.budget=a;", "self.budget=0;", "save"),
        ("self.files.insert(self.name.clone(),std::mem::take(&mut self.pending));", "", "save"),
        ("let s0=self.handle();\nlet s0=self.save_file(s0,);", "let s0=self.take();\nlet s0=self.save_file(s0,);", "op"),
        ("let s0=self.save_file(s0,);", "let s0=self.save_file(0,);", "op"),
        ("a^b", "a|b", "binary"),
        ("let s1=r3;\nlet s0=self.append(", "let s1=0u64;\nlet s0=self.append(", "op"),
        ("self.handle();\nr2=s0;\nlet s0=self.handle();", "self.take();\nr2=s0;\nlet s0=self.handle();", "op"),
        ("self.handle();\nr1=s0;\nlet s0=r2;", "self.take();\nr1=s0;\nlet s0=r2;", "op"),
        ("let s3=self.size(s3,);\nlet s0=self.copy", "let s3=0u64;\nlet s0=self.copy", "op"),
        ("let s1=r3;\nlet s0=self.shorten", "let s1=0u64;\nlet s0=self.shorten", "op"),
        ("let s2=r4;\nlet s0=self.valid_range", "let s2=r3;\nlet s0=self.valid_range", "op"),
        ("let s3=r4;\nlet s0=self.copy", "let s3=0u64;\nlet s0=self.copy", "op"),
        ("let s1=r2;\nlet s0=self.equal(", "let s1=1u64;\nlet s0=self.equal(", "op"),
        ("let s1=r3;\nlet s0=self.decimal(", "let s1=0u64;\nlet s0=self.decimal(", "op"),
        ("let s0=self.take();\nlet a=s0;let _=a;\nlet s0=0u64;\nreturn s0;",
         "let s0=self.tick();\nlet a=s0;let _=a;\nlet s0=0u64;\nreturn s0;", "op"),
        ("let s0=self.handle();\nlet s0=self.pack(", "let s0=self.take();\nlet s0=self.pack(", "op"),
        ("from_utf8(&self.pending).is_ok()", "from_utf8(&self.pending).is_err()", "op"),
        ("100,32,116,101,120,116,", "100,32,116,101,115,116,", "op"),
        ("let s0=r1;\nlet s0=self.p(s0,);", "let s0=r2;\nlet s0=self.p(s0,);", "op"),
        ("98,121,116,101,32,115,116,114,101,97,109", "98,121,116,101,32,115,116,114,101,97,110", "op"),
        ("let s1=self.table;", "let s1=0u64;", "handle"),
        ("self.read_into(s0,s1,)", "self.read_into(s1,s0,)", "handle"),
        ("105,110,118,97,108,105,100,32,98", "73,110,118,97,108,105,100,32,98", "handle"),
        ("self.handle();\nlet s0=self.size(s0,);", "self.take();\nlet s0=self.size(s0,);", "op"),
        ("r6=s0;\nlet s0=self.handle();", "r6=s0;\nlet s0=self.take();", "op"),
        ("let s1=r6;\nlet s0=self.raw", "let s1=0u64;\nlet s0=self.raw", "op"),
        ("let s1=r6;\nlet s2=r3;\nlet s0=self.replace", "let s1=0u64;\nlet s2=r3;\nlet s0=self.replace", "op"),
        ("32,111,102,102,115,101,116", "32,111,102,102,115,101,117", "op"),
        ("self.pending.clear();", "", "pack"),
        ("self.pending.push(a as u8);", "self.pending.push(0u8);", "pack"),
        ("let s0=2000000u64;", "let s0=1999999u64;", "fresh"),
        ("let s0=l.len() as u64;\nlet s1=8u64;", "let s0=l.len() as u64;\nlet s1=7u64;", "text"),
        ("let s0=self.fresh();\nr0=s0;", "let s0=self.tick();\nr0=s0;", "text"),
        ("self.heap[a as usize].extend(l.iter().copied().map(u64::from));", "", "text"),
        ("self.heap[a as usize].extend(l.iter()", "self.heap[0].extend(l.iter()", "text"),
        ("let s0=r0;\nlet s0=self.p(s0,);", "let s0=r0;\nlet s0=self.p(0,);", "text"),
        ("s0}\nfn io_check", "1u64}\nfn io_check", "text"),
        ("s0}\nfn io_check", "s0}\nconst EXTRA:u64=0;\nfn io_check", "text"),
        ("u64::from(self.io.is_err())", "0u64", "io_check"),
        ("let s0=r0;\nif s0!=0{\ndrop(std::fs", "let s0=0u64;\nif s0!=0{\ndrop(std::fs", "io_check"),
        ("self.io.as_ref().unwrap_err()", "0", "io_check"),
        ("s0}\nfn read_into", "1u64}\nfn read_into", "io_check"),
        ("self.input.clear();", "", "read_into"),
        ("let s1=524289u64;", "let s1=524288u64;", "read_into"),
        ("f.take(b)", "f.take(a)", "read_into"),
        ("let s0=self.io_check(s0,);", "let s0=self.io_check(1,);", "read_into"),
        ("let s0=524288u64;", "let s0=524287u64;", "read_into"),
        ("self.input.len() as u64;\nlet s1=8u64;", "self.input.len() as u64;\nlet s1=7u64;", "read_into"),
        ("self.heap[a as usize].extend(self.input", "self.heap[0].extend(self.input", "read_into"),
        ("s0}\nfn handle", "1u64}\nfn handle", "read_into"),
        ("self.heap.push(Vec::new());\nlet s0=r0;", "self.heap.push(Vec::new());\nlet s0=0u64;", "fresh"),
        ("98,117,102,102,101,114", "66,117,102,102,101,114", "fresh"),
        ("let s0=self.fresh();\nlet s0=self.p(s0,);", "let s0=self.fresh();\nlet s0=self.p(0,);", "op"),
        ("let s0=self.fresh();\nlet s0=self.p(s0,);", "let s0=self.tick();\nlet s0=self.p(s0,);", "op"),
        ("let s1=12u64;\nlet a=s0;let b=s1;let s0=if a==b", "let s1=13u64;\nlet a=s0;let b=s1;let s0=if a==b", "op"),
        ("let s0=0u64;\nreturn s0;\n}\nlet s0=r0;\nlet s1=r1;\nlet s0=self.stream_slot", "let s0=r2;\nreturn s0;\n}\nlet s0=r0;\nlet s1=r1;\nlet s0=self.stream_slot", "cut/decimal"),
        ("let s2=48u64;", "let s2=49u64;", "cut/decimal"),
        ("self.bytes[a as usize].shrink_to_fit()", "self.bytes[a as usize].clear()", "cut/decimal"),
        ("self.heap[a as usize].shrink_to_fit()", "self.heap[a as usize].clear()", "cut/decimal"),
        ("let s0=self.cut_data(s0,s1,);", "let s0=self.cut_data(s1,s0,);", "cut/decimal"),
        ("let s2=self.decimal_scale(s2,);", "let s2=self.decimal_scale(s1,);", "cut/decimal"),
        ("let s0=self.memory;", "let s0=0u64;", "charge"),
        ("let s0=8u64;\nlet s0=self.charge(", "let s0=7u64;\nlet s0=self.charge(", "append/copy"),
        ("let s0=1u64;\nlet s0=self.charge(", "let s0=0u64;\nlet s0=self.charge(", "append/copy"),
        ("let s1=self.raw(s1,s2,);\nlet s0=self.append(", "let s1=self.raw(s1,s0,);\nlet s0=self.append(", "append/copy"),
        ("let s0=255u64;\nlet s1=r1;", "let s0=256u64;\nlet s1=r1;", "append/copy"),
        ("let s0=255u64;", "let s0=256u64;", "buffers"),
        ("let s1=3u64;", "let s1=2u64;", "buffers"),
        ("self.heap[a as usize]==self.heap[b", "self.heap[a as usize]!=self.heap[b", "buffers"),
        ("105,110,118,97,108,105,100,32,98,121", "105,110,118,97,108,105,101,32,98,121", "buffers"),
        ("100,105,118", "100,105,119", "binary"),
        ("b<64", "b<63", "binary"),
        ("s0}\nfn op", "fn op", "binary"),
        ("exit(1)", "exit(0)", "tick/p/take"),
        ("self.stack.push(a)", "self.stack.push(0)", "tick/p/take"),
        ("self.stack.pop()", "self.stack.last()", "tick/p/take"),
        ("115,116,97,99,107,32,117", "115,116,97,99,107,32,118", "tick/p/take"),
        ("let s1=r3;\nlet s2=r4;", "let s1=r4;\nlet s2=r3;", "op"),
        ("let mut r7=0u64;\nlet s0=self.tick();", "let mut r7=0u64;\nlet s0=0u64;", "op"),
        ("self.binary(s0,s1,s2,);\nlet s0=self.p(s0,);", "self.binary(s0,s1,s2,);\nlet s0=self.p(0,);", "op"),
        ("let s2=26u64;", "let s2=25u64;", "op"),
        ("r5=s0;\nlet s0=self.take();\nr4=s0;", "r4=s0;\nlet s0=self.take();\nr5=s0;", "op"),
        ("m_eval(a,b,c,d)", "m_valid(a,b,c,d)", "op"),
        ("m_valid(a,b,c,d)", "m_eval(a,b,c,d)", "op"),
        ("let s0=r7;\nlet s0=self.p(s0,);", "let s0=r6;\nlet s0=self.p(s0,);", "op"),
        ("let s1=27u64;", "let s1=28u64;", "op"),
        ("let s0=self.mode;\nlet s0=self.p(s0,);", "let s0=3u64;\nlet s0=self.p(s0,);", "op"),
        ("let s0=27u64;\nlet s1=r0;", "let s0=28u64;\nlet s1=r0;", "op"),
        ("117,110,107,110,111,119,110,32,111,112", "117,110,107,110,111,119,110,32,111,113", "op"),
        ("exit(1);\n}\nlet s0=0u64;\ns0}\nfn publish", "exit(0);\n}\nlet s0=0u64;\ns0}\nfn publish", "op"),
        ("s0}\nfn publish", "1u64}\nfn publish", "op"),
        ("s0}\nfn publish", "s0}\nconst EXTRA:u64=0;\nfn publish", "op"),
    ] {
        let changed = format!("{numbers}{}", methods.replacen(from, to, 1));
        let first = prefix.bytes().zip(changed.bytes()).position(|(a,b)| a != b).unwrap();
        let line = prefix[..first].bytes().filter(|&b| b == b'\n').count() + 1;
        let err = super::check_runtime(changed.as_bytes()).unwrap_err();
        assert!(err.starts_with(&format!("program.rs H::{subject}: line {line}, byte {first}:")), "{err}");
    }
    let short = format!("{numbers}{state}impl H{{\n{stack}{charge}{fresh}{text}{io}{read}{handle}{cells}{append}{formatting}{packing}{saving}{method}{}", arm.trim_end());
    assert!(super::check_runtime(short.as_bytes()).unwrap_err().ends_with("got EOF"));
    super::check_runtime(prefix.as_bytes()).unwrap();
}

#[test]
fn runtime_method_requires_ordered_unique_boundaries_before_user_functions() {
    let [stack, charge, fresh, text, io, read, handle, cells, append, formatting, packing, saving, method, arm] = super::runtime_methods().unwrap();
    let owner = "impl H{\n";
    let state = super::STATE;
    let next = format!("{charge}{fresh}{text}{io}{read}{handle}");
    let append = format!("{append}{formatting}{packing}{saving}");
    let start = format!("{owner}{stack}{next}{cells}{append}");
    let no_handle = start.replacen("fn handle(", "fn wrong(", 1);
    let no_text = start.replacen("fn text(", "fn other(", 1);
    let no_io = start.replacen("fn io_check(", "fn missing(", 1);
    let no_read = start.replacen("fn read_into(", "fn missing(", 1);
    let no_pack = start.replacen("fn pack(", "fn missing(", 1);
    let no_name = start.replacen("fn filename(", "fn missing(", 1);
    let no_save = start.replacen("fn save_file(", "fn missing(", 1);
    let numbers = bootstrap_numbers();
    let invalid = |prefix: &str| {
        let file = format!("{numbers}{state}{prefix}// o64 user functions\n{start}{method}{arm}{PUBLISH}");
        let rust = file.as_bytes();
        let err = super::check_runtime(&rust[..super::user_offset(rust).unwrap()]).unwrap_err();
        assert!(err.starts_with("program.rs: byte "), "{err}");
    };
    for prefix in [
        format!("{stack}{next}{method}{arm}"), format!("{start}{arm}"), format!("{start}{method}"),
        format!("{owner}{start}{method}{arm}"), format!("{start}{method}{arm}{method}"),
        format!("{start}{method}{arm}{arm}"), format!("{start}{arm}{method}"),
        format!("{method}{start}{arm}"), format!("{owner}{stack}{method}{arm}"),
        format!("{start}{next}{method}{arm}"), format!("{owner}{method}{arm}"),
        format!("{no_handle}{method}{arm}"), format!("{start}{handle}{method}{arm}"),
        format!("{no_text}{method}{arm}"), format!("{start}fn text(\n{method}{arm}"),
        format!("{no_io}{method}{arm}"), format!("{no_read}{method}{arm}"),
        format!("{start}{IO_CHECK}{method}{arm}"),
        format!("{no_pack}{method}{arm}"), format!("{start}{packing}{method}{arm}"),
        format!("{start}fn filename(\n{method}{arm}"),
        format!("{no_name}{method}{arm}"), format!("{no_save}{method}{arm}"),
        format!("{start}fn save_file(\n{method}{arm}"),
        format!("{start}{fresh}{method}{arm}"),
        format!("{owner}// gap\n{stack}{next}{cells}{append}{method}{arm}"),
        format!("{owner}{stack}{stack}{next}{cells}{append}{method}{arm}"),
        format!("{owner}{stack}{next}{append}{method}{arm}"),
        format!("{owner}{stack}{next}{cells}{method}{arm}"),
        format!("{owner}{stack}{next}{cells}{cells}{append}{method}{arm}"),
        format!("{owner}{stack}{next}{cells}{append}{append}{method}{arm}"),
        format!("{owner}{stack}{cells}{append}{method}{arm}"),
        format!("{start}{method}{PUBLISH}{arm}"),
        format!("{start}{method}{arm}{PUBLISH}0}}\n"),
    ] {
        invalid(&format!("{prefix}{PUBLISH}0}}\n"));
    }
    for boundary in ["", "fn publish(&self,)->u64{\n", "fn publish(&mut self,)->u64{0}\n"] {
        invalid(&format!("{start}{method}{arm}{boundary}"));
    }
}

#[test]
fn runtime_method_projects_save_calls_once_in_order() {
    let source = include_str!("../../crates/omega64lang-core/src/procedure_render/save.rs");
    let body = source.rsplit_once("\nimpl H {\n").unwrap().1.strip_suffix("}\n").unwrap();
    let save = super::project_save(body).unwrap();
    assert!(save.contains("self.files.insert(self.name.clone(),std::mem::take(&mut self.pending));"));
    for line in ["self.prepare_name(s0);", "pub(super)", "let s0=self.count();",
                 "let s0=self.has_key();", "self.enqueue();"] {
        for replacement in [String::new(), format!("{line}\n{line}"), format!("{line}return 0;")] {
            assert!(super::project_save(&body.replacen(line, &replacement, 1)).is_err());
        }
    }
    let swapped = body.replace("self.count()", "TEMP").replace("self.has_key()", "self.count()")
        .replace("TEMP", "self.has_key()");
    assert!(super::project_save(&swapped).is_err());
    assert!(super::project_save(&body.replace("pub(super)\n", "pub(super)\n\n")).is_err());
}

#[test]
fn runtime_method_requires_the_same_shrink_target_and_no_extra_statements() {
    let line = "let a=s0;#[cfg(verus_keep_ghost)] {let _b=&self.bytes[a as usize];} #[cfg(not(verus_keep_ghost))] self.bytes[a as usize].shrink_to_fit();";
    let project = |body: &str| super::project_methods(body, &[], (0, 0, 0), &["bytes"]);
    assert_eq!(project(line).unwrap(), "let a=s0;self.bytes[a as usize].shrink_to_fit();\n");
    for changed in [
        line.replacen("bytes", "heap", 1),
        line.replace("shrink_to_fit", "clear"),
        line.replace("a as usize", "0"),
        line.replace("not(verus_keep_ghost)", "verus_keep_ghost"),
        format!("{line}\n{line}"),
        format!("{line}self.memory=0;"),
        "let a=s0;self.bytes[a as usize].shrink_to_fit();".to_owned(),
    ] {
        assert!(project(&changed).is_err());
    }
}

mod leaf_scalars;
mod leaf_loops;
mod leaf_buffers;
mod leaf_rows;
mod leaf_text;
mod leaf_build;

#[test]
fn runtime_method_rejects_incomplete_input_before_handle() {
    let [stack, charge, fresh, text, _, _, handle, cells, append, formatting, packing, saving, method, arm] = super::runtime_methods().unwrap();
    let numbers = bootstrap_numbers();
    let state = super::STATE;
    let tail = runtime_tail();
    let incomplete = format!("{numbers}{state}impl H{{\n{stack}{charge}{fresh}{text}{IO_CHECK}0}}\n{handle}{cells}{append}{formatting}{packing}{saving}{method}{arm}{tail}");
    assert!(super::check_runtime(incomplete.as_bytes()).is_err());
}

#[test]
fn runtime_method_projects_input_only_with_the_same_host_calls_and_stops() {
    let src = include_str!("../../crates/omega64lang-core/src/procedure_render/buffers.rs");
    let (io, read) = super::project_input(src).unwrap();
    assert!(io.contains("eprintln!(\"{}\",self.io.as_ref().unwrap_err());\nstd::process::exit(1);"));
    assert!(read.contains("f.take(b).read_to_string(&mut self.input)"));
    assert!(read.contains("self.heap[a as usize].extend(self.input.bytes().map(u64::from));"));
    let start = src.find("\n// Begin input methods\n").unwrap();
    let body = &src[start..];
    for line in ["*cleanup=true;", "{self.fault=15;return 0;}", "let a=s0;let b=s1;input=bytes;",
        "let s0=self.io_check(s0,failed,cleanup,);", "let s0=self.charge(s0,);",
        "if self.fault!=0 {return 0;}", "let s0=input.len() as u64;"] {
        for replacement in [String::new(), format!("{line}\n{line}"), format!("{line}return 0;")] {
            let changed = body.replacen(line, &replacement, 1);
            assert_ne!(body, changed);
            assert!(super::project_input(&changed).is_err(), "{line} -> {replacement}");
        }
    }
    let swapped = body.replace("let s0=input.len()", "TEMP").replace("let s1=input.len()", "let s0=input.len()")
        .replace("TEMP", "let s1=input.len()");
    assert!(super::project_input(&swapped).is_err());
}

#[test]
fn runtime_method_requires_a_body_after_publish_and_the_startup_wrapper() {
    let [stack, charge, fresh, text, io, read, handle, cells, append, formatting, packing, saving, method, arm] = super::runtime_methods().unwrap();
    let numbers = bootstrap_numbers();
    let header = super::STATE;
    let start = format!("{numbers}{header}impl H{{\n{stack}{charge}{fresh}{text}{io}{read}{handle}{cells}{append}{formatting}{packing}{saving}{method}{arm}");
    let partial = format!("{start}{PUBLISH}0}}\n}}\n");
    assert!(super::check_runtime(partial.as_bytes()).is_err(), "missing startup accepted");
    let tail = runtime_tail();
    let file = format!("{start}{tail}");
    super::check_runtime(file.as_bytes()).unwrap();

    // A genuine run receipt only covers the suffix. These same-length edits
    // leave that suffix untouched and must fail in production preparation.
    let run = super::prepare_runtime(file.as_bytes()).unwrap();
    for (segment, body, from, to) in [
        ("tick/p/take", stack.as_str(), "exit(1)", "exit(0)"),
        ("binary", method.as_str(), "b<64", "b<63"),
        ("op", arm.as_str(), "let s1=27u64;", "let s1=28u64;"),
        ("launch", tail.as_str(), "entry(self);", "entry(&self)"),
    ] {
        let from_at = file.find(body).unwrap() + body.find(from).unwrap();
        let mut changed = file.clone();
        changed.replace_range(from_at..from_at + from.len(), to);
        assert_eq!(file.len(), changed.len());
        assert_eq!(&file[run.start..], &changed[run.start..]);
        omega64lang_core::procedure_render::compare_runtime_run(changed.as_bytes(), &run).unwrap();
        let first = super::first_difference(from.as_bytes(), to.as_bytes()).unwrap() + from_at;
        let line = 1 + file[..first].bytes().filter(|&byte| byte == b'\n').count();
        assert_eq!(super::prepare_runtime(changed.as_bytes()).err().unwrap(),
            format!("program.rs H::{segment}: line {line}, byte {first}: expected 0x{:02x}, got 0x{:02x}",
                file.as_bytes()[first], changed.as_bytes()[first]));
    }

    // Compare against matching projections so that only the entry contract
    // distinguishes the altered projections from the original runtime.
    let model = include_str!("../../crates/omega64lang-core/src/procedure_render/buffers.rs");
    let publication = super::project_publish(model).unwrap();
    let canonical_launch = super::project_launch(model).unwrap();
    let canonical_run = std::str::from_utf8(&run.bytes).unwrap();
    for (launch, run) in [
        (canonical_launch.replacen("entry(self);", "// entry(self);", 1), canonical_run.to_owned()),
        (canonical_launch.replacen("entry(self);", "entry(self);\nentry(self);", 1), canonical_run.to_owned()),
        (canonical_launch.replacen("entry:fn", "other:fn", 1), canonical_run.to_owned()),
        (canonical_launch.clone(), canonical_run.replacen("entry:fn", "other:fn", 1)),
        (canonical_launch.clone(), canonical_run.replacen("h.launch(entry);", "h.launch(other);", 1)),
        (canonical_launch.clone(), canonical_run.replacen("h.launch(entry);", "h.launch(entry);\nh.launch(entry);", 1)),
    ] {
        let candidate = format!("{start}{publication}{launch}{run}");
        let result = super::procedure_render::prepare_runtime(
            candidate.as_bytes(), super::read_runtime_reference, super::approve_runtime_methods,
            || Ok((publication.clone(), launch)), |line, _, _| Ok((line, run.into_bytes())),
        );
        let error = result.err().expect("accepted invalid entry projection");
        assert_eq!(super::runtime_preparation_error(candidate.as_bytes(), error),
            "invalid runtime entry projection");
    }

    let invalid_run = canonical_run.replacen("h.launch(entry);", "h.launch(other);", 1);
    let error = super::procedure_render::prepare_runtime(
        file.as_bytes(), super::read_runtime_reference, super::approve_runtime_methods,
        || Ok((publication, canonical_launch)), |line, _, _| Ok((line, invalid_run.into_bytes())),
    ).err().expect("accepted a conflicting run projection");
    let super::RuntimePreparationFault::Sections(
        super::RuntimeSectionFault::Run(rejected, first), _, _,
    ) = error else { panic!("lost the original run mismatch"); };
    assert_eq!(rejected.start, run.start);
    assert_eq!(first, canonical_run.find("h.launch(entry);").unwrap() + "h.launch(".len());

    for (from, to, subject) in [
        ("fuel:u64,", "fuel:u32,", "state"),
        ("}\nimpl H{", "}\n// extra\nimpl H{", "state"),
        ("self.args[a as usize]);", "self.args[1]);", "publish"),
        ("self.stage==self.dest", "false", "publish"),
        ("let s0=r1;\nlet s1=1u64;", "let s0=r1;\nlet s1=2u64;", "publish"),
        ("self.keys[a as usize].clone()", "self.keys[0].clone()", "publish"),
        ("self.files[&self.name]", "self.pending", "publish"),
        ("std::io::Error::last_os_error()", "other()", "publish"),
        ("let s0=500000000u64;\nlet s1=3u64;", "let s0=500000000u64;\nlet s1=4u64;", "launch"),
        ("self.args[1]==\"--selectors\"", "self.args[1]==\"--ordered\"", "launch"),
        ("self.table=a;", "self.table=0;", "launch"),
        ("self.read_into(s0,s1,)", "self.read_into(s1,s0,)", "launch"),
        ("entry(self);", "entry(self);\nentry(self);", "launch"),
        ("entry(self);", "", "launch"),
        ("self.stack.len() as u64", "1u64", "launch"),
        ("self.stack.pop().unwrap()", "0u64", "launch"),
        ("let s0=self.publish();", "let s0=0u64;", "launch"),
        ("mode: 0,", "mode: 1,", "run"),
        ("heap: vec![vec![]]", "heap: vec![]", "run"),
        ("h.launch(entry);", "", "run"),
        ("h.launch(entry);\n}\n", "h.launch(entry);\n}\n// extra\n", "run"),
    ] {
        let changed = if subject == "state" {
            file.replacen(from, to, 1)
        } else {
            format!("{start}{}", tail.replacen(from, to, 1))
        };
        assert_ne!(changed, file, "{from}");
        let first = super::first_difference(file.as_bytes(), changed.as_bytes()).unwrap();
        let line = 1 + file[..first].bytes().filter(|&b| b == b'\n').count();
        let err = super::check_runtime(changed.as_bytes()).unwrap_err();
        assert!(err.starts_with(&format!("program.rs H::{subject}: line {line}, byte {first}:")), "{err} for {from}");
    }
    for end in [tail.find("fn launch(").unwrap(), tail.find("fn run(").unwrap(), tail.len()-1] {
        assert!(super::check_runtime(&file.as_bytes()[..start.len()+end]).unwrap_err().ends_with("got EOF"));
    }
}

#[test]
fn runtime_method_requires_order_and_immediate_stops_in_the_model() {
    let buffers = include_str!("../../crates/omega64lang-core/src/procedure_render/buffers.rs");
    let binary = include_str!("../../crates/omega64lang-core/src/procedure_render/binary.rs");
    let launch = &buffers[buffers.find("\n// Begin launch methods\n").unwrap()..];
    let publish = &buffers[buffers.find("\n// Begin publish methods\n").unwrap()..];
    let run = &binary[binary.find("\n// Begin run constructor\n").unwrap()..];
    for (source, check, line) in [
        (launch, super::project_launch as fn(&str) -> Result<String, String>, "let s1=count;"),
        (launch, super::project_launch, "let s0={*publish=true;0u64};"),
        (publish, super::project_publish, "let a=s0;req.writes.push(a);"),
        (publish, super::project_publish, "let rename_error=true;"),
        (run, project_run_text, "heap.push(Vec::new());"),
        (run, project_run_text, "name: Vec::new(),"),
    ] {
        check(source).unwrap();
        for changed in [String::new(),format!("{line}\n{line}"),format!("{line}extra")] {
            let input = source.replacen(line,&changed,1);
            assert_ne!(source, input);
            assert!(check(&input).is_err(), "{line} to {changed}");
        }
    }
    let stop = "if self.fault!=0 {return 0;}";
    for (source,check) in [
        (launch, super::project_launch as fn(&str) -> Result<String, String>),
        (publish, super::project_publish),
    ] {
        let moved = source.replacen(stop, &format!("let s0=1;\n{stop}"), 1);
        assert_eq!(check(&moved).unwrap_err(), "misplaced runtime stop");
    }
}

#[test]
fn source_binding_checks_run_against_canonical_constructor() {
    let binary = include_str!("../../crates/omega64lang-core/src/procedure_render/binary.rs");
    let canonical_run = project_run_text(binary).unwrap();
    let edited = binary.replacen("\nmode: 0,\n", "\nmode: 1,\n", 1);
    assert_ne!(edited, binary);
    let alternate_run = project_run_text(&edited).unwrap();
    assert_eq!(alternate_run, canonical_run.replacen("\nmode: 0,\n", "\nmode: 1,\n", 1));
    assert_ne!(alternate_run, canonical_run);

    let numbers = bootstrap_numbers();
    let state = super::STATE;
    let [stack, charge, fresh, text, io, read, handle, cells, append, formatting, packing, saving, method, arm] =
        super::runtime_methods().unwrap();
    let tail = runtime_tail();
    let accepted = format!("{numbers}{state}impl H{{\n{stack}{charge}{fresh}{text}{io}{read}{handle}{cells}{append}{formatting}{packing}{saving}{method}{arm}{tail}");
    super::check_runtime(accepted.as_bytes()).unwrap();
    let start = accepted.len() - canonical_run.len();
    assert_eq!(&accepted[start..], canonical_run);

    let mut substituted = accepted[..start].to_owned();
    substituted.push_str(&alternate_run);
    let first = super::first_difference(accepted.as_bytes(), substituted.as_bytes()).unwrap();
    let line = 1 + accepted.as_bytes()[..first].iter().filter(|&&byte| byte == b'\n').count();
    let error = super::check_runtime(substituted.as_bytes()).unwrap_err();
    assert_eq!(error, format!("program.rs H::run: line {line}, byte {first}: expected 0x30, got 0x31"));
    println!("{error}");
}

#[test]
fn run_constructor_preserves_marker_order_and_line_endings() {
    let source = include_str!("../../crates/omega64lang-core/src/procedure_render/binary.rs");
    let begin = "\n// Begin run constructor\n";
    let end = "// End run constructor\n";
    let (_, rest) = source.split_once(begin).unwrap();
    let (model, _) = rest.split_once(end).unwrap();
    let canonical = format!("{begin}{model}{end}");
    let expected = project_run_text(&canonical).unwrap();

    for accepted in [
        format!("{end}{canonical}{end}"),
        format!("{begin}{}{end}", model.replace('\n', "\r\n")),
    ] {
        assert_eq!(super::project_run(&accepted).unwrap().as_slice(), expected.as_bytes());
    }
    let changed_model = model.replace("mode: 0,", "mode: 0, // λ");
    let with_unicode = format!("{begin}{}{end}", changed_model.replace('\n', "\r\n"));
    let expected_unicode = expected.replace("mode: 0,", "mode: 0, // λ");
    assert_eq!(super::project_run(&with_unicode).unwrap().as_slice(), expected_unicode.as_bytes());

    for rejected in [
        canonical[1..].to_owned(),
        format!("{begin}{model}"),
        format!("{canonical}tail // Begin run constructor"),
        format!("{}{model}{end}", begin.replace('\n', "\r\n")),
        format!("{begin}{model}{}", end.replace('\n', "\r\n")),
    ] {
        assert_eq!(super::project_run(&rejected).unwrap_err(), "invalid run constructor");
    }

    let first_end = format!("{begin}malformed\n{end}{model}{end}");
    assert_eq!(super::project_run(&first_end).unwrap_err(), "invalid runtime proof projection");

    let wrong_shell = canonical.replace("heap.push(Vec::new());", "heap.push(Vec::with_capacity(1));");
    assert_eq!(super::project_run(&wrong_shell).unwrap_err(), "invalid run constructor");
    let wrong_order = canonical.replace(
        "stack: Vec::new(),\nheap: heap,",
        "heap: heap,\nstack: Vec::new(),",
    );
    assert_eq!(super::project_run(&wrong_order).unwrap_err(), "invalid runtime host call projection");

    let pending = "pending: Vec::new(),\n";
    for replacement in [
        "",
        "pending: Vec::new(),\npending: Vec::new(),\n",
        "pending: Vec::new(), // extra\n",
        "pending: Vec::new(),name: Vec::new(),\n",
    ] {
        let changed = canonical.replacen(pending, replacement, 1);
        assert_eq!(super::project_run(&changed).unwrap_err(), "invalid runtime host call projection");
    }
}

#[test]
fn run_files_projection_distinguishes_source_alignment_from_field_rejection() {
    use omega64lang_core::business_runtime::{
        project_run_from_source, run_constructor_span, RUN_CONSTRUCTOR_HEAD, RUN_CONSTRUCTOR_TAIL,
    };

    fn project(source: &str, body: &str) -> Option<Result<Vec<u8>, &'static str>> {
        let source = source.as_bytes();
        let (begin, end) = run_constructor_span(source).unwrap();
        project_run_from_source(source, begin, end, body.as_bytes())
    }

    let source = include_str!("../../crates/omega64lang-core/src/procedure_render/binary.rs");
    let (begin, end) = run_constructor_span(source.as_bytes()).unwrap();
    let (_, contents) = source[begin..end].split_once(RUN_CONSTRUCTOR_HEAD).unwrap();
    let body = contents.strip_suffix(RUN_CONSTRUCTOR_TAIL).unwrap();
    let files = "files: ReplayOutputs{rust:None,nodes:None},";
    let replacement = b"files: Default::default(),\ndest: Default::default(),\nstage: Default::default(),\nio: Ok(()),\n";
    let run = project(source, body).unwrap().unwrap();
    assert_eq!(run, super::project_run(source).unwrap());
    assert!(run.windows(replacement.len()).any(|window| window == replacement));

    let changed_line = files.replace("nodes:None", "nodes:0000");
    let changed_source = source.replacen(files, &changed_line, 1);
    assert_eq!(source.len(), changed_source.len());
    assert!(project(&changed_source, body).is_none());

    let error = "invalid runtime host call projection";
    let extra_line = format!("{files} // extra");
    for malformed in [changed_line.as_str(), extra_line.as_str()] {
        let changed_source = source.replacen(files, malformed, 1);
        let changed_body = body.replacen(files, malformed, 1);
        assert_eq!(project(&changed_source, &changed_body), Some(Err(error)));
        assert_eq!(super::project_run(&changed_source).unwrap_err(), error);
    }

    let crlf = format!("{}{}{}", &source[..begin], source[begin..end].replace('\n', "\r\n"), &source[end..]);
    assert!(project(&crlf, body).is_none());
    assert_eq!(super::project_run(&crlf).unwrap(), run);
}
