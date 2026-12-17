use super::*;

#[test]
fn literals_are_data_and_calls_use_source_ordinals() {
    let (rust, nodes) =
        compile(b"fn id x | : x ;\nfn main | : `#); panic!()` drop 18446744073709551615 id ;")
            .unwrap();
    assert!(nodes.starts_with("0 fn 0 1 1\n12 get 0\n14 ;\n16 fn 1 0 0\n"));
    assert!(nodes.contains("push 18446744073709551615\n"));
    assert!(rust.contains("h.text(&[35,41,59,"));
    assert!(!rust.contains("panic!"));
    assert!(rust.ends_with("f0(h);\n}\nfn main(){omega_host::run(f1);}\n"));
}

#[test]
fn reject_invalid_phases() {
    assert!(compile(b"fn main | : 0 ; #\xff").is_err());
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
        "12z",
    ] {
        assert!(
            compile(format!("fn main | : {body} ;").as_bytes()).is_err(),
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
        assert!(compile(input.as_bytes()).is_err(), "{input}");
    }
}

#[test]
fn source_and_slot_limits() {
    let mut src = b"fn main | : 0 ; ".to_vec();
    src.resize(524288, 32);
    assert!(compile(&src).is_ok());
    src.push(32);
    assert!(compile(&src).is_err());
    for n in [64usize, 65] {
        let names = (0..n).map(|i| format!("v{i} ")).collect::<String>();
        assert_eq!(
            compile(format!("fn main | {names}: 0 ;").as_bytes()).is_ok(),
            n == 64
        );
    }
}
