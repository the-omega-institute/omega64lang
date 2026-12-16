//! Produce the MM0 and MM1 texts from the very same nodes as program.rs.
use super::Row;
use std::fmt::Write;

// verus-boundary 8a8f441750af22065dbbbc3f5a60f58e14ead090e5df1b85aa61bb1577c58d7d Serializes the four MM0 table applications selected by two wire names.
fn table(name: &str, a: &str, b: &str) -> String {
    let pair = |i| format!("( {b} ( {name}{i}0 f t ) ( {name}{i}1 f t ) )");
    format!("{a} {} {}", pair(0), pair(1))
}

// verus-boundary a96039abeaf4462133a69615a0cbf3ee970871ff93068deb6a20ac0a52b6be72 Writes a named selector definition to the generated specification.
fn define(buf: &mut String, name: String, expr: &str) -> String {
    writeln!(buf, "def {name} (f t: bit): bit = $ {expr} $;").unwrap();
    name
}

// verus-boundary c47c69b79384716873e55a25d06eb897df023407777671970c5617a555a9169c Renders a literal bit or a reference to an earlier selector.
fn wire(word: u64, position: usize, edge: bool) -> String {
    if edge {
        format!("r{word}w{position}")
    } else {
        ["low", "high"][((word >> position) & 1) as usize].into()
    }
}

// After reading j bits, n plus the remaining length must reach 2^w
// to affect the bit. A crossing exchanges the selector arguments.
// verus-boundary d96ab3107d7f1a92c255ee3ce0743234ec7299414037f706b74c706d57faff17 Serializes counter states in declaration order for the independent verifier.
fn counter(buf: &mut String, i: usize, inputs: Vec<String>) -> Vec<String> {
    let mut totals = vec![];
    let mut serial = 0usize;
    while (1usize << totals.len()) <= inputs.len() {
        let w = totals.len();
        let span = 1usize << w;
        let mut base = 0;
        for (j, x) in inputs.iter().enumerate().rev() {
            let next = |count: usize| {
                let n = count % span;
                let start = span.saturating_sub(inputs.len() - j - 1);
                let name = if n < start {
                    "low".into()
                } else {
                    format!("ct{i}n{}", base + (n - start))
                };
                if count < span {
                    format!("( {name} f t )")
                } else {
                    format!("( {name} t f )")
                }
            };
            let first = serial;
            for n in 0..=j.min(span - 1) {
                if n + inputs.len() - j >= span {
                    define(
                        buf,
                        format!("ct{i}n{serial}"),
                        &format!("{x} {} {}", next(n), next(n + 1)),
                    );
                    serial += 1;
                }
            }
            base = first;
        }
        totals.push(format!("ct{i}n{base}"));
    }
    totals
}

// verus-boundary 479bd3d22bae8b9670f727e4f1386a98f56d4c3673391ef927ba2e0161b6330b Writes MM0 borrow, carry and guarded lane definitions from the same parsed node as the Rust emitter.
fn lanes(buf: &mut String, i: usize, r: &Row) {
    let n = r.node;
    let arg = |v, mask, w| wire(v, w, n.refs & mask != 0);
    let mut failed = String::from("low");
    let mut updated = vec![];
    for lane in 0..6 {
        let zero = |v: u64, flag| n.refs & flag == 0 && (v >> (lane * 10)) & 511u64 == 0;
        let subtract = !zero(n.z, 4);
        let plus = !zero(n.y, 2);
        let mut borrow = String::from("low");
        let mut carry = String::from("low");
        for w in 10 * lane..10 * lane + 9 {
            let x = arg(n.x, 1, w);
            let d = arg(n.z, 4, w);
            let mut cell = |symbol: &str, op: &str, a: &str, b: &str, c: &str| {
                let lo = table(&format!("{op}0"), b, c);
                let hi = table(&format!("{op}1"), b, c);
                define(
                    buf,
                    format!("{symbol}{i}w{w}"),
                    &format!("{a} ( {lo} ) ( {hi} )"),
                )
            };
            if n.op == 7 {
                let add = arg(n.y, 2, w);
                let diff = if subtract {
                    cell("d", "sum", &x, &d, &borrow)
                } else {
                    x.clone()
                };
                updated.push(if plus {
                    cell("s", "sum", &diff, &add, &carry)
                } else {
                    diff.clone()
                });
                if plus && w % 10 != 8 {
                    carry = cell("c", "carry", &diff, &add, &carry);
                }
            }
            if subtract {
                borrow = if n.refs & 4 != 0 {
                    cell("b", "borrow", &x, &d, &borrow)
                } else {
                    let rhs = if n.z >> w & 1 == 0 {
                        format!("{borrow} ( borrow000 f t ) ( {x} ( borrow001 f t ) ( borrow101 f t ) )")
                    } else {
                        format!("{borrow} ( {x} ( borrow010 f t ) ( borrow110 f t ) ) ( borrow111 f t )")
                    };
                    define(buf, format!("b{i}w{w}"), &rhs)
                };
            }
        }
        if !subtract {
            continue;
        }
        failed = define(
            buf,
            format!("m{i}l{lane}"),
            &table("union", &failed, &borrow),
        );
    }
    for w in 0..64 {
        let x = arg(n.x, 1, w);
        let expr = if n.op == 8 {
            if w == 0 {
                format!("{failed} t f")
            } else {
                "low f t".to_string()
            }
        } else if w < 60 && w % 10 < 9 {
            let value = &updated[w - w / 10];
            if value == &x {
                format!("{x} f t")
            } else {
                format!("{failed} ( {value} f t ) ( {x} f t )")
            }
        } else {
            format!("{x} f t")
        };
        define(buf, format!("r{i}w{w}"), &expr);
    }
}

// verus-boundary 46254c28d687d4e3d35e224737d7a06c89c80be4046eb878e8c82947c8dbf0e2 Lowers a typed node to MM0 wire definitions. The external checker reconstructs this mapping separately.
fn emit(i: usize, r: &Row, buf: &mut String) -> Result<(), String> {
    let n = r.node;
    let bad = || format!("unsupported selector operands on line {}", r.line);
    if matches!(n.op, 7 | 8) {
        lanes(buf, i, r);
        return Ok(());
    }
    if (n.op == 15 && n.refs != 0) || (matches!(n.op, 28 | 29) && n.refs & 2 != 0) {
        return Err(bad());
    }
    let input = |j| wire(n.x, j, n.refs & 1 != 0);
    let mut carry = String::from(if matches!(n.op, 24 | 32) {
        "high"
    } else {
        "low"
    });
    let totals = match n.op {
        4 => counter(buf, i, (0..64).map(input).collect()),
        6 => {
            let digits = (0..30)
                .map(|j| {
                    let any = define(
                        buf,
                        format!("nz{i}d{j}"),
                        &table("union", &input(2 * j), &input(2 * j + 1)),
                    );
                    define(buf, format!("zero{i}d{j}"), &format!("{any} t f"))
                })
                .collect();
            counter(buf, i, digits)
        }
        17 => counter(buf, i, vec![input(3), input(4), input(5)]),
        _ => Vec::new(),
    };
    for w in 0..64 {
        let x = input(w);
        let y = wire(n.y, w, n.refs & 2 != 0);
        let body = match n.op {
            3 => {
                let bits = (0..64)
                    .map(|k| format!("( {} f t )", input(k)))
                    .collect::<Vec<_>>();
                format!("transpose{w} {}", bits.join(" "))
            }
            1 | 2 | 28 | 29 => {
                let index = match n.op {
                    1 => (w % 9 == 0).then_some(w),
                    2 => (w % 9 != 0).then_some(w),
                    28 => w.checked_sub(n.y as usize),
                    _ => Some(w + n.y as usize).filter(|&j| j < 64),
                };
                let a = index.map(input).unwrap_or_else(|| "low".into());
                format!("{a} f t")
            }
            4 | 6 | 17 => format!("{} f t", totals.get(w).map_or("low", String::as_str)),
            5 if w < 6 => format!("{y} f t"),
            5 if w < 60 => format!("{} f t", input(w - 6)),
            5 if w == 63 => format!("{x} t f"),
            5 => format!("{x} f t"),
            16 if w < 3 => format!("{x} f t"),
            16 if w < 6 => table("xor", &input(w % 3), &wire(n.y, w % 3, n.refs & 2 != 0)),
            18 if w < 3 => table("xor", &x, &input(w + 3)),
            18 if w < 6 => format!("{x} f t"),
            20 if (0x0e38e38e38e38e38u64 >> w) & 1 == 1 => format!("{x} f t"),
            16 | 18 | 20 => "low f t".into(),
            15 | 19 => {
                let mut all = String::from("high");
                let mask = if n.op == 19 { 31 } else { n.x };
                for j in (0..6).filter(|&j| mask & (1u64 << j) != 0) {
                    let a = wire(w as u64, j, false);
                    let test = if n.op == 19 {
                        table("noPair", &a, &wire(w as u64, j + 1, false))
                    } else {
                        table("same", &a, &wire(n.y, j, false))
                    };
                    let b = define(buf, format!("test{i}w{w}b{j}"), &test);
                    all = define(buf, format!("all{i}w{w}b{j}"), &table("meet", &all, &b));
                }
                format!("{all} f t")
            }
            21 | 25 => table("meet", &x, &y),
            26 => table("union", &x, &y),
            27 => table("xor", &x, &y),
            22 | 24 | 32 => {
                let (x, y) = if n.op == 32 {
                    (String::from("low"), x)
                } else {
                    (x, y)
                };
                let b = if n.op != 22 {
                    define(buf, format!("inv{i}w{w}"), &format!("{y} t f"))
                } else {
                    y
                };
                let p = define(buf, format!("par{i}w{w}"), &table("xor", &x, &b));
                let value = table("xor", &p, &carry);
                if w != 63 {
                    let next = format!("{p} ( {x} f t ) ( {carry} f t )");
                    carry = define(buf, format!("carry{i}w{w}"), &next);
                }
                value
            }
            _ => return Err(bad()),
        };
        define(buf, format!("r{i}w{w}"), &body);
    }
    Ok(())
}

// A direct conversion for two dependent ripple chains expands the first
// chain inside every carry of the second. Split only the proof. Each have
// converts the preceding board, starting at h and ending at the original goal.
// verus-boundary d78bb376973c29605d63c684b1dcc7baa39e83ffc95833ff50146025235579db Writes intermediate MM1 conversions for dependent arithmetic. The MMB checkers must verify every hint against the unchanged MM0 statement.
fn ripple(proof: &mut String, i: usize, r: &Row) {
    let [x, y, _] = r.values;
    let sub = r.node.op == 24;
    let y = if sub { !y } else { y };
    let src = r.node.x;
    let bit = |word: u64, j: usize| (word >> j) & 1;
    let mut carry = [0u64; 64];
    carry[0] = u64::from(sub);
    for j in 0..63 {
        carry[j + 1] = (bit(x, j) + bit(y, j) + carry[j]) >> 1;
    }
    let mut prev = String::from("h");
    proof.push_str("(focus\n");
    for k in (0..64).rev() {
        // Expose the referenced bit with both possible outcomes, then
        // restore the original propagate selector by congruence.
        for stage in ['a', 'b'] {
            let expose = stage == 'a';
            write!(proof, "  (have '{stage}{k} $ board").unwrap();
            for w in 0..64 {
                let atom = |value| if value == bit(r.out, w) { "ok" } else { "bad" };
                if expose && w == k {
                    let base = bit(y, k) ^ carry[k];
                    write!(proof, " ( r{src}w{k} {} {} )", atom(base), atom(base ^ 1)).unwrap();
                    continue;
                }
                write!(proof, " ( par{i}w{w}").unwrap();
                let lo = w.min(k);
                for parity in 0..=1 {
                    for j in (lo..w).rev() {
                        if expose && j == k {
                            let next = |b: u64| {
                                let c = if b == bit(y, k) { bit(x, k) } else { carry[k] };
                                atom(parity ^ c)
                            };
                            write!(proof, " ( r{src}w{k} {} {}", next(0), next(1)).unwrap();
                        } else {
                            write!(proof, " ( par{i}w{j} {}", atom(parity ^ bit(x, j))).unwrap();
                        }
                    }
                    if !expose || w <= k {
                        write!(proof, " {}", atom(parity ^ carry[lo])).unwrap();
                    }
                    for _ in lo..w {
                        proof.push_str(" )");
                    }
                }
                proof.push_str(" )");
            }
            writeln!(proof, " $ '{prev})").unwrap();
            prev = format!("{stage}{k}");
        }
    }
    write!(proof, "  '{prev})").unwrap();
}

// verus-boundary 31df57e87db16918b9da574cac7493ce1fdf18eb4edaf7c4fea2a37f209bd9af Serializes the pair of MM0 and MM1 texts, bounding their final byte counts.
pub(super) fn write(rows: &[Row], spec: &mut String, proof: &mut String) -> Result<(), String> {
    const LIMIT: usize = 16 * 1024 * 1024;
    for (i, r) in rows.iter().enumerate() {
        emit(i, r, spec)?;
        if spec.len() > LIMIT {
            return Err(format!("selector definition limit on line {}", r.line));
        }
    }
    proof.clone_from(spec);
    let hyp = format!("$ board{} $", " ok".repeat(64));
    for (i, r) in rows.iter().enumerate() {
        let n = r.node;
        let name = format!("row{i}op{}ref{}x{}y{}z{}", n.op, n.refs, n.x, n.y, n.z);
        let mut goal = String::from("$ board");
        for w in 0..64 {
            let pair = ["ok bad", "bad ok"][((r.out >> w) & 1) as usize];
            write!(goal, " ( r{i}w{w} {pair} )").unwrap();
        }
        goal.push_str(" $");
        writeln!(spec, "theorem {name}: {hyp} > {goal};").unwrap();
        write!(proof, "pub theorem {name} (h: {hyp}): {goal} = ").unwrap();
        if matches!(n.op, 22 | 24) && n.refs == 1 && matches!(rows[n.x as usize].node.op, 22 | 24) {
            ripple(proof, i, r);
        } else {
            proof.push_str("'h");
        }
        proof.push_str(";\n");
        if spec.len() > LIMIT || proof.len() > LIMIT {
            return Err(format!("selector output limit on line {}", r.line));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::{compile, parse, render};
    #[test]
    fn same_nodes_for_rust_and_mm0() {
        let src = "plane 1 0 0\nplane 2 2 0\nmeet $0 $1 0\nno11 0 0 0\nor $2 $3 0";
        let a = compile(src, "").unwrap();
        let b = render(&parse(src).unwrap(), "", true).unwrap();
        assert_eq!((a.rust, a.words, a.nodes), (b.rust, b.words, b.nodes));
        assert!(b.spec.contains("row2op21ref3x0y1z0:"));
        assert!(b
            .spec
            .contains("def r2w63 (f t: bit): bit = $ r0w63 ( r1w63"));
        assert!(b.spec.contains("noPair11"));
        assert!(b.proof.contains("union01"));
        assert_eq!(b.proof.matches(" = 'h;").count(), 5);
        assert_eq!(b.spec.matches("theorem ").count(), 5);
    }
    #[test]
    fn guarded_lane_selection() {
        let mut rows = parse("step 1026 1 1025\nhit $0 0 1024\nstep $0 0 1024\nhit 511 1 1024\nstep 511 1 1024\nhit 1 0 1").unwrap();
        assert_eq!(
            rows.iter().map(|r| r.out).collect::<Vec<_>>(),
            [2, 0, 2, 0, 511, 1]
        );
        let a = render(&rows, "", true).unwrap();
        rows[1].out = 1;
        let b = render(&rows, "", true).unwrap();
        assert_eq!(
            a.spec.split_once("theorem ").unwrap().0,
            b.spec.split_once("theorem ").unwrap().0
        );
        assert_ne!(a.spec, b.spec);
        assert!(parse("hit 511 1 0").is_err());
        assert!(parse("step 0 512 1").is_err());
    }
    #[test]
    fn word_and_address_edges() {
        let src = "count 18446744073709551615 0 0\neyes 0 0 0\nzoom 0 63 0\ncell 2 7 0\nconj $3 0 0\nshell $3 0 0\nshadow 13 0 0\nneg 1 0 0";
        let mut rows = parse(src).unwrap();
        assert_eq!(
            rows.iter().map(|r| r.out).collect::<Vec<_>>(),
            [64, 30, (1 << 63) + 63, 42, 47, 2, 8, u64::MAX]
        );
        let a = render(&rows, "", true).unwrap();
        rows[0].out ^= 64;
        let b = render(&rows, "", true).unwrap();
        assert_eq!(
            a.spec.split_once("theorem ").unwrap().0,
            b.spec.split_once("theorem ").unwrap().0
        );
        assert_ne!(a.spec, b.spec);
    }
    #[test]
    fn composed_carries_preserve_source_and_proof_budget() {
        let src = "plus 18446744073709551615 1 0\nminus $0 1 0";
        let a = compile(src, "").unwrap();
        let rows = parse(src).unwrap();
        assert_eq!((rows[0].out, rows[1].out), (0, u64::MAX));
        let b = render(&rows, "", true).unwrap();
        assert_eq!((a.rust, a.words, a.nodes), (b.rust, b.words, b.nodes));
        assert!(b.spec.contains("row1op24ref1x0y1z0:"));
        assert!(!b.spec.contains("have "));
        assert!(b.proof.contains("(have 'a63"));
        assert!(b.proof.contains(" ( r0w0 ok bad )"));
        let many = format!("{src}{}", "\nminus $0 1 0".repeat(6));
        assert!(render(&parse(&many).unwrap(), "", true).is_err());
    }
    #[test]
    fn corrupt_output_does_not_rewire_computation() {
        let mut rows = parse("plus 0 0 0").unwrap();
        let ok = render(&rows, "", true).unwrap();
        rows[0].out = 1;
        let wrong = render(&rows, "", true).unwrap();
        let (lhs, rhs) = ok.spec.split_once(" > ").unwrap();
        let (bad_lhs, bad_rhs) = wrong.spec.split_once(" > ").unwrap();
        assert_eq!(lhs, bad_lhs);
        assert_ne!(rhs, bad_rhs);
        assert!(rhs.contains("( r0w0 ok bad )"));
        assert!(bad_rhs.contains("( r0w0 bad ok )"));
        assert!(render(&parse("plus 0 1 0\nshl 1 $0 0").unwrap(), "", true).is_err());
        assert!(render(&parse("times 6 7 0").unwrap(), "", true).is_err());
    }
}
