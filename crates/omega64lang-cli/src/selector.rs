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

// verus-boundary fe9c66f6857700368e5ec379161572c0a589d7eb08145196c3a7c1e66fa78e48 Lowers a typed node to MM0 wire definitions. The external checker reconstructs this mapping separately.
fn emit(i: usize, r: &Row, buf: &mut String) -> Result<(), String> {
    let n = r.node;
    let bad = || format!("unsupported selector operands on line {}", r.line);
    if (n.op == 15 && n.refs != 0) || (matches!(n.op, 28 | 29) && n.refs & 2 != 0) {
        return Err(bad());
    }
    let input = |j| wire(n.x, j, n.refs & 1 != 0);
    let mut carry = String::from(if n.op == 24 { "high" } else { "low" });
    for w in 0..64 {
        let x = input(w);
        let y = wire(n.y, w, n.refs & 2 != 0);
        let body = match n.op {
            1 | 2 | 3 | 28 | 29 => {
                let index = match n.op {
                    1 => (w % 9 == 0).then_some(w),
                    2 => (w % 9 != 0).then_some(w),
                    3 => Some((w >> 3) | ((w & 7) << 3)),
                    28 => w.checked_sub(n.y as usize),
                    _ => Some(w + n.y as usize).filter(|&j| j < 64),
                };
                let a = index.map(input).unwrap_or_else(|| "low".into());
                format!("{a} f t")
            }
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
            22 | 24 => {
                let b = if n.op == 24 {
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
