use super::*;

#[test]
fn self_program_reads_its_source_and_writes_both_artifacts() {
    let source = b"fn id x | : x ;
        fn main | b :
          mode 3 eq if 2 len 3 len or if `bad inputs` fail end else `bad mode` fail end
          `program.rs` 1 save
          `#); panic!()` >b b 18446744073709551615 id num
          `program.nodes` b save 0 ;";
    let (rust, nodes) = compile(source).unwrap();
    assert_eq!(rust, source);
    assert_eq!(nodes, b"#); panic!()18446744073709551615");
}

#[test]
fn multiline_literals_preserve_whitespace_and_backticks() {
    let (rust, nodes) =
        compile(b"fn main | : `program.rs` @# `~\r\n\t @ save `program.nodes` @@ save 0 ;")
            .unwrap();
    assert_eq!(rust, b"# `~\r\n\t ");
    assert_eq!(nodes, b"");
}

#[test]
fn loops_calls_branches_and_buffer_aliases_use_stack_order() {
    let source = b"fn sub x y | : x y minus return 0 ;
        fn main | i b :
          buf >b loop i 1 plus >i
            loop i 2 lt if b 97 push else b 98 push end break end
            i 2 eq if break end
          end
          b b cat b 0 65 put b 3 cut
          `program.rs` b save
          b 1 2 slice `ba` same if b 5 2 sub num else `bad slice` fail end
          b b 0 get num `program.nodes` b save 0 ;";
    let (rust, nodes) = compile(source).unwrap();
    assert_eq!(rust, b"Aba");
    assert_eq!(nodes, b"Aba365");
}

#[test]
fn arithmetic_wraps_words_and_zeroes_oversized_shifts() {
    let source = b"fn main | :
        2 18446744073709551615 1 plus num
        2 9223372036854775808 2 times num
        2 1 64 shl num 2 8 4294967296 shr num
        2 19 4 div num 2 19 4 rem num
        2 3 2 shl 1 shr 7 meet 3 xor num
        3 0 1 minus num
        `program.rs` 2 save `program.nodes` 3 save 0 ;";
    let (rust, nodes) = compile(source).unwrap();
    assert_eq!(rust, b"0000435");
    assert_eq!(nodes, b"18446744073709551615");
}

#[test]
fn refuses_incomplete_or_invalid_artifacts() {
    for body in [
        "0",
        "`program.rs` 1 save 0",
        "`program.rs` 1 save `program.nodes` 2 save 1",
        "`program.rs` 1 save `program.nodes` 2 save `program.rs` 2 save 0",
        "`program.rs` 1 save `program.nodes` 2 save `other` 2 save 0",
        "2 256 push `program.rs` 2 save `program.nodes` 1 save 0",
    ] {
        assert!(
            compile(format!("fn main | : {body} ;").as_bytes()).is_err(),
            "{body}"
        );
    }
}

#[test]
fn runtime_errors_abort_before_publication() {
    for body in [
        "0 0 0 0 eval drop",
        "0 0 0 0 valid drop",
        "1 0 div drop",
        "0 len drop",
        "4 len drop",
        "2 0 get drop",
        "3 0 1 put",
        "2 1 cut",
        "1 1 18446744073709551615 slice drop",
        "`stop` fail",
    ] {
        let source = format!("fn main | : {body} `program.rs` 1 save `program.nodes` 2 save 0 ;");
        assert!(compile(source.as_bytes()).is_err(), "{body}");
    }
}

#[test]
fn reject_invalid_phases() {
    assert!(parse(b"fn main | : 0 ; #\xff").is_err());
    for body in [
        "0 if 5 end 0",
        "0 if else else end 1",
        "loop 1 break end 0",
        "break 0",
        "18446744073709551616",
        "future",
        "main",
        "1 2",
        "1 >missing 0",
        "1 plus",
        "0 if 0",
        "0 else 0",
        "1 2 return 0",
        "`oops",
        "`a\nb`",
        "@oops",
        "@a@b@",
        "@a\x0bb@",
        "@a\x7fb@",
        "@a\u{e9}@",
        "12z",
    ] {
        assert!(
            parse(format!("fn main | : {body} ;").as_bytes()).is_err(),
            "{body}"
        );
    }
    for input in [
        "",
        "fn a | : 1 ;",
        "fn main x | : x ;",
        "fn main | a a : 0 ;",
        "fn 9a | : 1 ; fn main | : 0 ;",
        "fn main | : 0 ; trailing",
    ] {
        assert!(parse(input.as_bytes()).is_err(), "{input}");
    }
}

#[test]
fn source_and_slot_limits() {
    let mut src = b"fn main | : `program.rs` 2 save `program.nodes` 3 save 0 ; ".to_vec();
    src.resize(524288, 32);
    assert!(compile(&src).is_ok());
    src.push(32);
    assert!(compile(&src).is_err());
    for n in [64usize, 65] {
        let names = (0..n).map(|i| format!("v{i} ")).collect::<String>();
        assert_eq!(
            compile(
                format!("fn main | {names}: `program.rs` 2 save `program.nodes` 3 save 0 ;")
                    .as_bytes()
            )
            .is_ok(),
            n == 64
        );
    }
}

fn compile_procedure(source: &str) -> Result<(Vec<u8>, Vec<u8>), String> {
    // Run the production parser and emitter in the seed. Only the runtime
    // prefix is omitted so the test can inspect the generated calls directly.
    let program = format!(
        "{}{}{}fn runtime rust | : 0 ;\n{}fn main | : @{source}@ compile_self ;",
        include_str!("predicates.o64"),
        include_str!("words.o64"),
        include_str!("self.o64"),
        include_str!("compile.o64"),
    );
    compile(program.as_bytes())
}

#[test]
fn seed_compiles_calls_to_the_last_visible_function_within_fuel() {
    let mut src = (0..1022)
        .map(|i| format!("fn f{i} | : 0 ;\n"))
        .collect::<String>();
    src.push_str("fn a x | : x ;\nfn main | : 0 ");
    src.push_str(&"a ".repeat(20_000));
    src.push(';');
    let (rust, nodes) = compile_procedure(&src).unwrap();
    let calls = "f1022(h);\n".repeat(20_000) + "}\nfn main(){run(f1023);}\n";
    assert!(rust.ends_with(calls.as_bytes()));
    let nodes = String::from_utf8(nodes).unwrap();
    assert_eq!(nodes.matches(" call 1022\n").count(), 20_000);
}

#[test]
fn seed_preserves_shadowing_prefixes_and_declaration_order() {
    let src = "fn a | : 1 ; fn aa a | : a ; fn a1 | a : 2 >a a ; fn main | : a aa a1 plus ;";
    let (_, nodes) = compile_procedure(src).unwrap();
    let nodes = String::from_utf8(nodes).unwrap();
    let actions: Vec<_> = nodes
        .lines()
        .map(|s| s.split_once(' ').unwrap().1)
        .collect();
    assert_eq!(
        actions,
        [
            "fn 0 0 0", "push 1", ";", "fn 1 1 1", "get 0", ";", "fn 2 0 1", "push 2", "set 0",
            "get 0", ";", "fn 3 0 0", "call 0", "call 1", "call 2", "op 0", ";",
        ]
    );
    for bad in [
        "fn a | : 1 ; fn a | : 2 ; fn main | : a ;",
        "fn main | a a : 0 ;",
        "fn a | : a ; fn main | : a ;",
        "fn a | : aa ; fn aa | : 1 ; fn main | : a ;",
        "fn a | x : x ; fn main | : x ;",
        "fn a | : 1 ; fn main | : 1 >a a ;",
    ] {
        assert!(
            compile_procedure(bad)
                .unwrap_err()
                .contains("invalid source"),
            "{bad}"
        );
    }
}
