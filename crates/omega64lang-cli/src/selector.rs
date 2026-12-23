//! Produce the MM0 and MM1 texts from the very same nodes as program.rs.
use super::Row;
use std::fmt::Write;

// Emit arithmetic witnesses using native wrapping operations. The receiver
// recomputes columns and the order of steps from the original operands.
#[derive(Default)]
struct Work(Vec<(u64, u64, bool, u64, bool)>);

impl Work {
    // verus-boundary ff1d45493423751f902d8502059ed03f28a8a9faff1eafcbf61fa34f955cd073 Records a wrapping operation and its flag for the arithmetic witness.
    fn op(&mut self, x: u64, y: u64, minus: bool) -> usize {
        let (answer, high) = if minus {
            x.overflowing_sub(y)
        } else {
            x.overflowing_add(y)
        };
        self.0.push((x, y, minus, answer, high));
        self.0.len() - 1
    }
    // verus-boundary cdea06180f0b729f541b383b6b470f14b3f1ba93b578419005402386d4c1d591 Collects shift and restore witnesses for independent reconstruction.
    fn division(&mut self, num: u64, den: u64) -> (usize, usize) {
        let mut pos = num.checked_ilog2().unwrap_or(0).saturating_sub(den.ilog2());
        let (mut dividend, mut quotient) = (num, 0);
        loop {
            let trial = den << pos;
            let mut rem = self.op(dividend, trial, true);
            let digit = if dividend < trial {
                rem = self.op(self.0[rem].3, trial, false);
                0
            } else {
                1 << pos
            };
            dividend = self.0[rem].3;
            let q = self.op(quotient, digit, false);
            quotient |= digit;
            if pos == 0 {
                return (q, rem);
            }
            pos -= 1;
        }
    }
    // verus-boundary 2aafc0b130da6480691db3ec762243ce6a623e81c963add580f7f52cb98052e0 Collects signed or unsigned shifted terms in source order.
    fn multiply(&mut self, mut total: u64, x: u64, y: u64, width: u32, minus: bool) -> usize {
        let first = self.0.len();
        for w in 0..width {
            if y >> w & 1 != 0 {
                let k = self.op(total, x << w, minus ^ (width == 16 && w == 15));
                total = self.0[k].3;
            }
        }
        if first == self.0.len() {
            self.op(total, 0, minus)
        } else {
            self.0.len() - 1
        }
    }
    // verus-boundary 49c13044d934f1f790c9e43a569d59d8b7684fbeeba07f1d42b4fea019d7c715 Collects arithmetic witnesses from the typed node before formatting its output claim.
    fn generate(&mut self, op: u64, [x, y, z]: [u64; 3]) -> usize {
        match op {
            23 => self.multiply(0, x, y, 64, false),
            9 | 10 | 33 => {
                // Right-hand lane and Hamilton sign for each left-hand lane.
                let pairs = [
                    [(0, false), (1, true), (2, true), (3, true)],
                    [(1, false), (0, false), (3, false), (2, true)],
                    [(2, false), (3, true), (0, false), (1, false)],
                    [(3, false), (2, false), (1, true), (0, false)],
                ];
                let lane = |n: u64, k: usize| {
                    i16::from_be_bytes([n.to_be_bytes()[k * 2], n.to_be_bytes()[k * 2 + 1]]) as u64
                };
                let mut acc = 0;
                for (i, (j, neg)) in pairs[z as usize].into_iter().enumerate() {
                    let t =
                        self.multiply(acc, lane(x, i), lane(y, j), 16, neg ^ (op != 33 && i != 0));
                    acc = self.0[t].3;
                }
                self.0.len() - 1
            }
            11 | 12 | 30 | 31 => {
                let num = if op <= 12 {
                    self.op(x, 1, true);
                    x - 1
                } else {
                    x
                };
                let (q, r) = self.division(num, y);
                match op {
                    11 | 30 => q,
                    12 => self.op(self.0[r].3, 1, false),
                    _ => r,
                }
            }
            13 => {
                let mut acc = 0;
                for (residue, weight) in [(x, 40), (y, 45), (z, 36)] {
                    let j = self.multiply(acc, residue, weight, 64, false);
                    acc = self.0[j].3;
                }
                self.division(acc, 60).1
            }
            14 => {
                let (mut a, mut b, mut steps) = (x, y, 0);
                while b > 0 {
                    self.division(a, b);
                    self.op(steps, 1, false);
                    (a, b) = (b, a % b);
                    steps += 1;
                }
                self.0.len() - 1
            }
            _ => unreachable!(),
        }
    }
}

// verus-boundary a10664d01118e554f1532869a772ea7b8ef10dded3c7c20f8513276d2310ab8b Serializes the row bindings, MM0 column witnesses and output projection.
fn arithmetic(
    buf: &mut String,
    i: usize,
    r: &Row,
    claims: &mut Vec<(String, String)>,
    bytes: &mut usize,
) -> Result<(), String> {
    let n = r.node;
    for (s, v) in r.values.iter().enumerate() {
        if n.refs & (1 << s) == 0 {
            continue;
        }
        let from = [n.x, n.y, n.z][s];
        let mut goal = String::from("$ board");
        for j in 0..64 {
            let pair = if v >> j & 1 == 1 { "bad ok" } else { "ok bad" };
            write!(goal, " ( r{from}w{j} {pair} )").unwrap();
        }
        goal.push_str(" $");
        *bytes += goal.len();
        claims.push((format!("link{i}s{s}r{from}"), goal));
    }
    if matches!(n.op, 7 | 8 | 15 | 28 | 29) {
        return Ok(());
    }
    let mut work = Work::default();
    let result = work.generate(n.op, r.values);
    for (k, (a, b, sub, value, high)) in work.0.into_iter().enumerate() {
        let carries = a ^ b ^ value;
        let kind = if sub { "sub" } else { "add" };
        let mut goal = String::from("$ board");
        for w in 0..64 {
            let suffix = ((a >> w & 1) << 2) | ((b >> w & 1) << 1) | (carries >> w & 1);
            let flag = if w == 63 {
                high
            } else {
                carries >> (w + 1) & 1 != 0
            };
            let args = match (value >> w & 1, flag) {
                (0, false) => "ok bad bad bad",
                (0, true) => "bad ok bad bad",
                (_, false) => "bad bad ok bad",
                (_, true) => "bad bad bad ok",
            };
            write!(goal, " ( {kind}{suffix:03b} {args} )").unwrap();
            if k == result {
                define(
                    buf,
                    format!("r{i}w{w}"),
                    &format!("{kind}{suffix:03b} f f t t"),
                );
            }
        }
        goal.push_str(" $");
        *bytes += goal.len();
        if *bytes + buf.len() > 16 * 1024 * 1024 {
            return Err(format!("selector arithmetic limit on line {}", r.line));
        }
        claims.push((format!("calc{i}n{k}{kind}x{a}y{b}v{value}"), goal));
    }
    Ok(())
}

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

// verus-boundary fd760524ca0149539db69ad30808750c3da743caa141a701686fea7e6ac73375 Writes MM0 borrow, carry and guarded lane definitions from the same parsed node as the Rust emitter.
fn lanes(buf: &mut String, i: usize, r: &Row) {
    let n = r.node;
    let [base, addend, debit] = r.values;
    let mut failed = String::from("low");
    let mut updated = vec![];
    for lane in 0..6 {
        let active = |v: u64| (v >> (lane * 10)) & 511u64 != 0;
        let subtract = active(debit);
        let plus = active(addend);
        let mut borrow = String::from("low");
        let mut carry = String::from("low");
        for w in 10 * lane..10 * lane + 9 {
            let x = wire(base, w, false);
            let d = wire(debit, w, false);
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
                let add = wire(addend, w, false);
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
                let rhs = if debit >> w & 1 == 0 {
                    format!(
                        "{borrow} ( borrow000 f t ) ( {x} ( borrow001 f t ) ( borrow101 f t ) )"
                    )
                } else {
                    format!(
                        "{borrow} ( {x} ( borrow010 f t ) ( borrow110 f t ) ) ( borrow111 f t )"
                    )
                };
                borrow = define(buf, format!("b{i}w{w}"), &rhs);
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
        let x = wire(base, w, false);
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

// verus-boundary ec1b90c6c7feb42d0709decb25669806dc99c988aaf38e8eeaad9a4059daf10f Lowers a typed node to MM0 wire definitions. The external checker reconstructs this mapping separately.
fn emit(i: usize, r: &Row, buf: &mut String) -> Result<(), String> {
    let n = r.node;
    let bad = || format!("unsupported selector operands on line {}", r.line);
    if matches!(n.op, 7 | 8) {
        lanes(buf, i, r);
        return Ok(());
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
                    28 => w.checked_sub(r.values[1] as usize),
                    _ => Some(w + r.values[1] as usize).filter(|&j| j < 64),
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
                let mut all = String::from("high f t");
                let mask = if n.op == 19 { 31 } else { r.values[0] };
                for j in (0..6).filter(|&j| mask & (1u64 << j) != 0) {
                    let x = (w as u64 >> j) & 1;
                    let gate = if n.op == 19 {
                        format!("noPair{x}{}", (w as u64 >> (j + 1)) & 1)
                    } else {
                        format!("same{x}{}", r.values[1] >> j & 1)
                    };
                    all = format!("{gate} f ( {all} )");
                }
                all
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

// verus-boundary 6b1f6facb72500b839214a98841181cfb873b6c43dfac5afb788fcea3991472e Serializes MM0 and MM1 texts with explicit bounds on definitions and conversion bytes.
pub(super) fn write(rows: &[Row], spec: &mut String, proof: &mut String) -> Result<(), String> {
    const LIMIT: usize = 16 * 1024 * 1024;
    let mut claims = Vec::new();
    let mut bytes = 0;
    let mut inline = vec![None; rows.len()];
    let mut live = vec![false; rows.len()];
    for r in rows {
        let n = r.node;
        for (slot, source) in [n.x, n.y, n.z].into_iter().enumerate() {
            if n.refs & (1 << slot) != 0 {
                live[source as usize] = true;
            }
        }
    }
    for (i, r) in rows.iter().enumerate() {
        if !live[i] && r.node.refs == 0 {
            inline[i] = match r.node.op {
                21 | 25 => Some("meet"),
                26 => Some("union"),
                27 => Some("xor"),
                _ => None,
            };
            if inline[i].is_some() {
                continue;
            }
        }
        if matches!(r.node.op, 9..=14 | 23 | 30 | 31 | 33) {
            arithmetic(spec, i, r, &mut claims, &mut bytes)?;
        } else {
            if (matches!(r.node.op, 7 | 8 | 15) && r.node.refs != 0)
                || (matches!(r.node.op, 28 | 29) && r.node.refs & 2 != 0)
            {
                arithmetic(spec, i, r, &mut claims, &mut bytes)?;
            }
            emit(i, r, spec)?;
        }
        if spec.len() > LIMIT {
            return Err(format!("selector definition limit on line {}", r.line));
        }
    }
    proof.clone_from(spec);
    let hyp = format!("$ board{} $", " ok".repeat(64));
    for (name, goal) in claims {
        writeln!(spec, "theorem {name}: {hyp} > {goal};").unwrap();
        writeln!(proof, "pub theorem {name} (h: {hyp}): {goal} = 'h;").unwrap();
        if spec.len() > LIMIT || proof.len() > LIMIT {
            return Err("selector arithmetic output limit".into());
        }
    }
    for (i, r) in rows.iter().enumerate() {
        let n = r.node;
        let name = format!("row{i}op{}ref{}x{}y{}z{}", n.op, n.refs, n.x, n.y, n.z);
        let mut goal = String::from("$ board");
        for w in 0..64 {
            let pair = ["ok bad", "bad ok"][((r.out >> w) & 1) as usize];
            if let Some(symbol) = inline[i] {
                let index = 2 * ((n.x >> w) & 1) + ((n.y >> w) & 1);
                write!(goal, " ( {symbol}{index:02b} {pair} )").unwrap();
            } else {
                write!(goal, " ( r{i}w{w} {pair} )").unwrap();
            }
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
    use crate::{parse, render};
    #[test]
    fn same_nodes_for_rust_and_mm0() {
        let src = "plane 1 0 0\nplane 2 2 0\nmeet $0 $1 0\nno11 0 0 0\nor $2 $3 0";
        let b = render(&parse(src).unwrap(), "").unwrap();
        assert_eq!(b.words[2][..5], [21, 3, 0, 1, 0]);
        assert!(b.rust.contains("execute(21,v0,v1,0u64)"));
        assert!(b.nodes.lines().nth(2).unwrap().starts_with("2 3 meet board64 3 0 1 0 "));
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
    fn literal_pairs_fit_at_capacity_and_edges_stay_bound() {
        let full = parse(&"meet 1 2 0\n".repeat(4096)).unwrap();
        let f = render(&full, "").unwrap();
        assert_eq!(f.spec.matches("theorem ").count(), 4096);
        assert_eq!(
            f.proof
                .matches("( meet10 ok bad ) ( meet01 ok bad )")
                .count(),
            4096
        );
        let edges =
            parse("step 2 0 0\nstep $0 0 1\nhit $1 $0 $1\nmeet 3 6 0\nmeet $3 2 0").unwrap();
        let b = render(&edges, "").unwrap();
        for edge in ["link1s0r0", "link2s0r1", "link2s1r0", "link2s2r1"] {
            assert!(b.spec.contains(edge));
        }
        assert_eq!(b.proof.matches(" = 'h;").count(), 9);
        assert!(b.spec.contains("def r3w63 "));
    }

    #[test]
    fn guarded_lane_selection() {
        let mut rows = parse("step 1026 1 1025\nhit $0 0 1024\nstep $0 0 1024\nhit 511 1 1024\nstep 511 1 1024\nhit 1 0 1").unwrap();
        assert_eq!(
            rows.iter().map(|r| r.out).collect::<Vec<_>>(),
            [2, 0, 2, 0, 511, 1]
        );
        let a = render(&rows, "").unwrap();
        rows[1].out = 1;
        let b = render(&rows, "").unwrap();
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
        let a = render(&rows, "").unwrap();
        rows[0].out ^= 64;
        let b = render(&rows, "").unwrap();
        assert_eq!(
            a.spec.split_once("theorem ").unwrap().0,
            b.spec.split_once("theorem ").unwrap().0
        );
        assert_ne!(a.spec, b.spec);
    }
    #[test]
    fn composed_carries_preserve_source_and_proof_budget() {
        let src = "plus 18446744073709551615 1 0\nminus $0 1 0";
        let rows = parse(src).unwrap();
        assert_eq!((rows[0].out, rows[1].out), (0, u64::MAX));
        let b = render(&rows, "").unwrap();
        assert_eq!(b.words[1][..5], [24, 1, 0, 1, 0]);
        assert!(b.rust.contains("execute(24,v0,1u64,0u64)"));
        assert!(b.spec.contains("row1op24ref1x0y1z0:"));
        assert!(!b.spec.contains("have "));
        assert!(b.proof.contains("(have 'a63"));
        assert!(b.proof.contains(" ( r0w0 ok bad )"));
        let many = format!("{src}{}", "\nminus $0 1 0".repeat(6));
        assert!(render(&parse(&many).unwrap(), "").is_err());
    }
    #[test]
    fn corrupt_output_does_not_rewire_computation() {
        let mut rows = parse("plus 0 0 0").unwrap();
        let ok = render(&rows, "").unwrap();
        rows[0].out = 1;
        let wrong = render(&rows, "").unwrap();
        let (lhs, rhs) = ok.spec.split_once(" > ").unwrap();
        let (bad_lhs, bad_rhs) = wrong.spec.split_once(" > ").unwrap();
        assert_eq!(lhs, bad_lhs);
        assert_ne!(rhs, bad_rhs);
        assert!(rhs.contains("( r0w0 ok bad )"));
        assert!(bad_rhs.contains("( r0w0 bad ok )"));
        let refs = parse("plus 0 1 0\nshl 1 $0 0\nplane $1 $1 0\nshr $2 $0 0").unwrap();
        let linked = render(&refs, "").unwrap();
        assert!(linked.spec.contains("link1s1r0"));
        assert!(linked.spec.contains("link2s0r1"));
        assert!(linked.spec.contains("link3s1r0"));
        assert!(parse("plus 63 1 0\nshl 1 $0 0").is_err());
        assert!(parse("times 6 7 1").is_err());
    }
    #[test]
    fn arithmetic_preserves_earlier_results() {
        let src = "quot 64 8 0\nrem 64 8 0\ntimes $0 8 0\nplus $2 $1 0\ncrt 1 3 0\ntick $4 34 0";
        let rows = parse(src).unwrap();
        assert_eq!(
            rows.iter().map(|r| r.out).collect::<Vec<_>>(),
            [7, 8, 56, 64, 55, 8]
        );
        let a = render(&rows, "").unwrap();
        assert!(a.rust.contains("execute(23,v0,8u64,0u64)"));
        assert!(a.spec.contains("row2op23ref1x0y8z0"));
        assert!(a.spec.matches("theorem ").count() > rows.len());
        assert!(a.spec.contains("sub001"));
    }
}
