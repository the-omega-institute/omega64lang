#![forbid(unsafe_code)]
mod selector;
use omega64lang_core::{
    admissible, bind, changes, charge, decide, layout, number, Decision, Layout,
};
use omega64mm0_core::{eval, Node, CLOSED, OPS};
use std::{env, fs, io::Read, path::Path};

struct Row {
    line: usize,
    view: Layout,
    node: Node,
    values: [u64; 3],
    out: u64,
}

// verus-boundary d78de952f520b8c08075a8420f3d2daed257437ef36dbb1773b8f8a1e8754d41 Converts UTF-8 lines to nodes via checked digits, prefix lookup, slot validation and the pinned evaluator. The source map and forwarding of typed references remain external.
fn parse(src: &str) -> Result<Vec<Row>, String> {
    if src.len() > 524288 {
        return Err("input exceeds 512 KiB".into());
    }
    let mut rows = Vec::<Row>::new();
    let mut outputs = Vec::new();
    for (offset, raw) in src.lines().enumerate() {
        let mut tokens = raw.split('#').next().unwrap().split_ascii_whitespace();
        let Some(name) = tokens.next() else { continue };
        let line = offset + 1;
        if rows.len() >= 4096 {
            return Err(format!("row limit on line {line}"));
        }
        let op = OPS
            .iter()
            .position(|n| *n == name)
            .ok_or_else(|| format!("unknown operation on line {line}"))? as u64
            + 1;
        let mut views = [None; 3];
        let mut slots = [0; 3];
        let mut values = [0; 3];
        let mut refs = 0u64;
        for k in 0..3 {
            let bad = || format!("invalid operand {} on line {line}", k + 1);
            let tok = tokens.next().ok_or_else(bad)?;
            let (digits, base, edge) = if let Some(s) = tok.strip_prefix('$') {
                (s, 10, true)
            } else if let Some(s) = tok.strip_prefix("0x") {
                (s, 16, false)
            } else {
                (tok, 10, false)
            };
            let raw = number(digits.as_bytes(), base).ok_or_else(bad)?;
            let value = bind(&outputs, line, raw, edge).ok_or_else(bad)?;
            if !admissible(op, k as u64, value, edge) {
                return Err(bad());
            }
            if edge {
                refs |= 1 << k;
                views[k] = Some(rows[raw as usize].view);
            }
            slots[k] = raw;
            values[k] = value;
        }
        if tokens.next().is_some() {
            return Err(format!("extra operand 4 on line {line}"));
        }
        let view = layout(op, views[0], views[1], views[2])
            .map_err(|k| format!("incompatible layout at operand {k} on line {line}"))?;
        let [x, y, z] = slots;
        let out = eval(op, values[0], values[1], values[2])
            .ok_or_else(|| format!("invalid {name} operands 1..3 on line {line}"))?;
        outputs.push(out);
        rows.push(Row {
            line,
            view,
            node: Node { op, refs, x, y, z },
            values,
            out,
        });
    }
    if rows.is_empty() {
        return Err("empty program".into());
    }
    Ok(rows)
}

// verus-boundary b91ca60ee51f640a0eea945bbcf73582c0aa9e329c2042b7c2af8b5a2458cad4 Renders the standard MM0 term syntax for the external reference checker.
fn term(v: u64, d: Option<u64>) -> String {
    let mut t = String::from("nil");
    for i in (0..64).rev() {
        let bit = (v >> i) & 1;
        let head = match d {
            Some(m) => format!("d{bit}{}", (m >> i) & 1),
            None => {
                if bit == 0 {
                    "lo".into()
                } else {
                    "hi".into()
                }
            }
        };
        t = format!("{head} ( {t} )");
    }
    format!("( {t} )")
}

struct Files {
    spec: String,
    proof: String,
    nodes: String,
    words: Vec<u64>,
    rust: String,
}

// verus-boundary 6982a460b88f8ebd3d6e24332dcdd8798adca47c7fcbb4cc24af553973831d75 Parses source and serializes the original conditional profile.
fn compile(src: &str, genesis: &str) -> Result<Files, String> {
    render(&parse(src)?, genesis, false)
}

// verus-boundary 65bd35a6822475b2d3bab5659eaa79261d7877514a2d92ec507dae392f505848 Renders source maps, Rust, native witnesses and the requested MM0 profile.
fn render(rows: &[Row], genesis: &str, selectors: bool) -> Result<Files, String> {
    let mut f = Files {
        spec: genesis.into(),
        proof: genesis.into(),
        nodes: String::new(),
        words: vec![CLOSED, rows.len() as u64],
        rust: String::from(include_str!("../../omega64lang-core/src/execute.rs"))
            + "\nfn main(){\n",
    };
    for (i, row) in rows.iter().enumerate() {
        let n = row.node;
        let op = n.op;
        let name = OPS[(op - 1) as usize];
        let [x, y, z] = row.values;
        let out = row.out;
        let mask = changes(x, out);
        let [a, b, c] = [(1, n.x), (2, n.y), (4, n.z)].map(|(tag, u)| {
            if n.refs & tag != 0 {
                format!("v{u}")
            } else {
                format!("{u}u64")
            }
        });
        f.words.extend([op, n.refs, n.x, n.y, n.z, mask]);
        let view = match row.view {
            Layout::Matrix => "matrix64",
            Layout::Board => "board64",
            Layout::Cell => "cell6",
            Layout::Prime => "prime64",
            Layout::Bool => "bool1",
            Layout::Signed => "signed64",
            Layout::Slots => "slots64",
            Layout::Word => "word64",
        };
        f.nodes += &format!(
            "{i} {} {name} {view} {} {} {} {} {x} {y} {z} {out}\n",
            row.line, n.refs, n.x, n.y, n.z
        );
        if !selectors {
            let obs = format!(
                "observe {} {} {} {}",
                term(op, None),
                term(x, None),
                term(y, None),
                term(z, None)
            );
            let hyp = format!("$ {obs} {} $", term(out, None));
            let goal = format!("$ {obs} {} $", term(x, Some(mask)));
            f.spec += &format!("theorem row{i}: {hyp} > {goal};\n");
            f.proof += &format!("pub theorem row{i} (h: {hyp}): {goal} = 'h;\n");
        }
        f.rust+=&format!("let v{i}=execute({op},{a},{b},{c}).expect(\"row {i} {name}\");\nprintln!(\"{name} {{}} {{}} {{}} {{}}\",{a},{b},{c},v{i});\n");
    }
    f.rust += "}\n";
    if selectors {
        selector::write(rows, &mut f.spec, &mut f.proof)?;
    }
    Ok(f)
}

// verus-boundary b77f5b2c2f605ca7946f6f2e9288be2fdc30939e67a179c66b4f64a6ce112603 Reads a size limited OS file as UTF-8.
fn read(path: &str) -> Result<String, String> {
    let mut s = String::new();
    fs::File::open(path)
        .and_then(|f| f.take(524289).read_to_string(&mut s))
        .map_err(|e| e.to_string())?;
    if s.len() > 524288 {
        return Err("input exceeds 512 KiB".into());
    }
    Ok(s)
}
type Package = Vec<(String, Vec<u8>)>;
const MAX_BYTES: usize = 48 * 1024 * 1024;

struct Segment {
    source: String,
    start: u64,
    end: u64,
    first_row: usize,
    rows: usize,
    first_step: usize,
    steps: usize,
    halted: bool,
}

// verus-boundary 653eadd68ac04ba10dc3efaf7ee7e377df8418ab91b4eda62a6f20b3463a225a Expands decimal packed rules through the fixed native hit and step evaluator, using the verified guard decision. Row serialization, cursor threading, state and source correspondence require independent replay.
fn expand(input: &str) -> Result<Vec<Segment>, String> {
    let mut lines = input.lines();
    let mut state =
        number(lines.next().unwrap_or("").as_bytes(), 10).ok_or("invalid initial state")?;
    let mut rules = Vec::new();
    for (i, line) in lines.enumerate() {
        let mut fields = line.split_ascii_whitespace();
        let mut word = || {
            fields
                .next()
                .and_then(|t| number(t.as_bytes(), 10))
                .ok_or_else(|| format!("invalid rule {i}"))
        };
        let (a, d) = (word()?, word()?);
        if fields.next().is_some() || i >= 4096 {
            return Err(format!("invalid rule {i}"));
        }
        rules.push((a, d));
    }
    if rules.is_empty() {
        return Err("empty rules".into());
    }
    let mut segments = Vec::new();
    let (mut total, mut steps) = (0usize, 0usize);
    loop {
        let (start, first_row, first_step) = (state, total, steps);
        let mut source = String::new();
        let mut operand = state.to_string();
        let mut rule = 0;
        let halted = loop {
            let (a, d) = rules[rule];
            let error = || format!("invalid transition at step {steps} rule {rule}");
            let hit = eval(8, state, a, d).ok_or_else(error)?;
            if total >= 4096 {
                return Err("row limit before halt".into());
            }
            source += &format!("hit {operand} {a} {d}\n");
            total += 1;
            match decide(rule, rules.len(), hit).ok_or_else(error)? {
                Decision::Halt => break true,
                Decision::Next(index) => rule = index,
                Decision::Apply => {
                    if total >= 4096 {
                        return Err("row limit before halt".into());
                    }
                    state = eval(7, state, a, d).ok_or_else(error)?;
                    source += &format!("step {operand} {a} {d}\n");
                    operand = format!("${}", total - first_row);
                    total += 1;
                    steps += 1;
                    if steps - first_step == 128 {
                        break false;
                    }
                    rule = 0;
                }
            }
        };
        segments.push(Segment {
            source,
            start,
            end: state,
            first_row,
            rows: total - first_row,
            first_step,
            steps: steps - first_step,
            halted,
        });
        if halted {
            return Ok(segments);
        }
    }
}

// verus-boundary 3dc9f5079a244e84e55eb59b3392367eedf8abaeb94eceb4c6b37297182f6978 Flattens native little-endian words and the four textual products under a literal prefix.
fn serialize(name: &str, f: Files, result: &mut Package) {
    result.extend([
        (
            format!("{name}.o64p"),
            f.words.into_iter().flat_map(u64::to_le_bytes).collect(),
        ),
        (format!("{name}.nodes"), f.nodes.into_bytes()),
        (format!("{name}.rs"), f.rust.into_bytes()),
        (format!("{name}.mm0"), f.spec.into_bytes()),
        (format!("{name}.mm1"), f.proof.into_bytes()),
    ]);
}

// verus-boundary 958a563be11890607d14b6bf60a5488d31e2e487ff97e28e45a97e86206d3839 Collects the serialized programs and index and charges file lengths. Byte accounting at the file boundary, allocation and publication remain external.
fn bundle(input: &str, genesis: &str, ordered: bool) -> Result<Package, String> {
    let mut result = Package::new();
    if ordered {
        let mut index = String::new();
        for (i, seg) in expand(input)?.into_iter().enumerate() {
            let prefix = format!("part{i}");
            let status = if seg.halted { "halt" } else { "continue" };
            index += &format!(
                "{i} {} {} {} {} {} {} {status}\n",
                seg.first_row, seg.rows, seg.first_step, seg.steps, seg.start, seg.end
            );
            serialize(&prefix, compile(&seg.source, genesis)?, &mut result);
            result.push((format!("{prefix}.o64"), seg.source.into_bytes()));
        }
        result.push(("trajectory".into(), index.into_bytes()));
    } else {
        serialize("program", compile(input, genesis)?, &mut result);
    }
    Ok(result)
}

// verus-boundary e6388905261a530dc169c4577b1affbef9fa77c09ff4249074742c8f1faf6869 Stages the generated files in a fresh sibling and invokes the filesystem rename operation after all writes succeed.
fn publish(
    dir: &Path,
    files: Package,
    mut write: impl FnMut(&Path, &[u8]) -> std::io::Result<()>,
) -> std::io::Result<()> {
    files
        .iter()
        .try_fold(MAX_BYTES, |left, (_, bytes)| charge(left, bytes.len()))
        .ok_or_else(|| {
            std::io::Error::new(std::io::ErrorKind::InvalidInput, "output exceeds 48 MiB")
        })?;
    if dir.try_exists()? || dir.file_name().is_none() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "output must be a fresh path",
        ));
    }
    let stage = dir.with_file_name(format!(".omega64lang-{}.tmp", std::process::id()));
    if stage == dir {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "reserved temporary path",
        ));
    }
    fs::create_dir(&stage)?;
    let attempt = (|| {
        for (name, data) in files {
            write(&stage.join(name), &data)?;
        }
        fs::rename(&stage, dir)
    })();
    if attempt.is_err() {
        let _ = fs::remove_dir_all(&stage);
    }
    attempt
}

// verus-boundary 439ce0f0970e17b889beeeb7baed3129a6c87d4545899a99f3b03e0381f24b30 Decodes the requested output format and publishes the files.
fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    if let [_, mode, src, tables, out] = args.as_slice() {
        if mode == "--selectors" {
            let mut files = Package::new();
            serialize(
                "program",
                render(&parse(&read(src)?)?, &read(tables)?, true)?,
                &mut files,
            );
            return publish(Path::new(out), files, |p, b| fs::write(p, b))
                .map_err(|e| e.to_string());
        }
    }
    let (ordered, source, genesis, out) = match &args[..] {
        [_, source, genesis, out] => (false, source, genesis, out),
        [_, mode, source, genesis, out] if mode == "--ordered" => (true, source, genesis, out),
        _ => return Err("usage: omega64lang-cli [--ordered] INPUT genesis.mm0 NEW_DIR | --selectors INPUT selectors.mm0 NEW_DIR".into()),
    };
    let files = bundle(&read(source)?, &read(genesis)?, ordered)?;
    publish(Path::new(out), files, |p, b| fs::write(p, b)).map_err(|e| e.to_string())
}
// verus-boundary f58e433f5a8c927f423ec8a9a4d35f524f6b8856ac0a17c669f4baef2a6687e2 Reports errors to stderr and sets process status.
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use omega64lang_core::execute::execute;

    #[test]
    fn differential() {
        const HIGH: u64 = 1 << 63;
        const MAX: u64 = u64::MAX;
        let wide = [
            0,
            1,
            2,
            3,
            6,
            7,
            8,
            21,
            34,
            42,
            55,
            63,
            64,
            511,
            512,
            65535,
            HIGH - 1,
            HIGH,
            HIGH + 1,
            MAX - 1,
            MAX,
            0xaaaa_5555_8421_1248,
            0x8000_8000_8000_8000,
            0x7fff_ffff_0001_8000,
            0x0001_0000_0000,
            0x0001_0000,
        ];
        assert_eq!(OPS.len(), 33);
        for (index, name) in OPS.iter().enumerate() {
            let op = index as u64 + 1;
            let mut counts = [0; 2];
            let mut check = |x, y, z| {
                let expected = eval(op, x, y, z);
                let actual = execute(op, x, y, z);
                assert_eq!(actual, expected, "{name} {x} {y} {z}");
                let src = format!("{name} {x} {y} {z}");
                match (parse(&src), actual) {
                    (Ok(rows), Some(v)) => {
                        assert_eq!(rows.len(), 1);
                        let r = &rows[0];
                        assert_eq!(
                            (r.node.op, r.node.refs, r.values, r.out),
                            (op, 0, [x, y, z], v),
                            "{src}"
                        );
                    }
                    (Err(err), None) => assert!(err.contains("line 1"), "{src} {err}"),
                    _ => panic!("typed source and execution disagree for {src}"),
                }
                counts[expected.is_none() as usize] += 1;
            };
            check(0, 0, 0);
            check(1, 1, 1);
            check(0, 1, 0);
            check(0, 0, 1);
            check(MAX, MAX, MAX);
            match op {
                1..=4 | 6 | 20 | 32 => {
                    for x in wide.into_iter().chain((0..64).map(|b| 1 << b)) {
                        check(x, 0, 0);
                    }
                }
                5 | 28 | 29 => {
                    for x in wide {
                        for y in 0..=65 {
                            check(x, y, 0);
                        }
                    }
                }
                7 | 8 => {
                    for j in 0..6 {
                        let s = 10 * j;
                        for digit in 0..=1023 {
                            let d = digit << s;
                            check(d, 0, 0);
                            check(0, d, 0);
                            check(0, 0, d);
                            check(511 << s, d, 511 << s);
                            check((15 << 60) | d, 1 << s, 0);
                        }
                    }
                    for (x, y, z) in [
                        (511, 1, 1024),
                        (511 << 50, 1 << 50, 1),
                        (0, 1 << 60, 1),
                        (0, 0, 1 << 60),
                        (0, 512 << 50, 1),
                        (0, 0, 512 << 50 | 1),
                        (511, 1, 0),
                        (5 << 60, 0, 0),
                    ] {
                        check(x, y, z);
                    }
                }
                13 => {
                    for x in 0..=3 {
                        for y in 0..=4 {
                            for z in 0..=5 {
                                check(x, y, z);
                            }
                        }
                    }
                }
                15 | 16 | 17 | 18 | 19 => {
                    let max = if op == 16 { 8 } else { 64 };
                    for x in 0..=max {
                        for y in 0..=if op <= 16 { max } else { 0 } {
                            check(x, y, 0);
                        }
                    }
                }
                _ => {
                    for x in wide {
                        for y in wide {
                            for z in 0..=if op == 10 || op == 33 { 4 } else { 0 } {
                                check(x, y, z);
                            }
                        }
                    }
                }
            }
            assert!(counts[0] > 0 && counts[1] > 0);
            println!("op={name} valid={} rejected={}", counts[0], counts[1]);
        }
        for bad in [0, 34, MAX] {
            assert_eq!(execute(bad, 0, 0, 0), None);
        }
    }

    #[test]
    fn layout_errors_survive_bitwise_intermediates() {
        for op in ["xor $0 0", "or 0 $0", "and $0 63", "shr $0 0", "shl $0 0"] {
            for start in ["cell 2 7 0", "times 6 7 0", "dot 6 7 0"] {
                let src = format!("{start}\n{op} 0\ncount $1 0 0");
                assert_eq!(
                    parse(&src).err().as_deref(),
                    Some("incompatible layout at operand 1 on line 3"),
                    "{src}"
                );
            }
        }
        for bad in [
            "cell 2 7 0\nshl 1 $0 0",
            "cell 2 7 0\nplane 63 $0 0",
            "plane 63 0 0\nshell $0 0 0",
            "times 6 7 0\nconj $0 0 0",
            "plane 63 0 0\ncell $0 0 0",
            "plane 63 0 0\nshl 1 $0 0",
            "plane 63 0 0\nplus 0 $0 0",
            "cell 2 7 0\nplane 63 42 0\nor $0 $1 0",
            "cell 2 7 0\nplane 63 42 0\nor $1 $0 0",
            "plane 63 42 0\ntranspose $0 0 0",
            "transpose 42 0 0\nno11 0 0 0\nmeet $0 $1 0",
            "xor 42 0 0\nmeet 0 $0 0",
            "neg 42 0 0\nor $0 0 0\nmeet $1 0 0",
        ] {
            assert!(
                compile(bad, "")
                    .err()
                    .unwrap()
                    .contains("incompatible layout"),
                "{bad}"
            );
        }
    }

    #[test]
    fn coordinate_round_trip() {
        // Each bit position maps to a distinct destination. Emit ordinary
        // masks, shifts and unions so the checker sees the whole permutation.
        fn permute(w: u64, dest: [usize; 6]) -> u64 {
            let mut src = format!("plus {w} 0 0\n");
            for (k, d) in dest.into_iter().enumerate() {
                let i = 1 + 3 * k;
                let mask = 1 << k;
                let shift = if d >= k { "shl" } else { "shr" };
                let prev = if k == 0 {
                    "0".into()
                } else {
                    format!("${}", i - 1)
                };
                src += &format!(
                    "and $0 {mask} 0\n{shift} ${i} {} 0\nor ${} {prev} 0\n",
                    k.abs_diff(d),
                    i + 1
                );
            }
            let rows = parse(&src).unwrap();
            assert!(rows.iter().all(|r| r.view == Layout::Word));
            rows.last().unwrap().out
        }
        for block in 0..64u64 {
            let (g, p) = (block / 8, block % 8);
            let m = (0..3)
                .map(|k| (2 * (g >> k & 1) + (p >> k & 1)) * 4u64.pow(k))
                .sum::<u64>();
            assert_eq!(permute(block, [0, 2, 4, 1, 3, 5]), m);
            assert_eq!(permute(m, [0, 3, 1, 4, 2, 5]), block);
            let src = format!(
                "cell {g} {p} 0\nand $0 7 0\nshr $0 3 0\nxor $1 $2 0\nshl $1 3 0\nor $4 $3 0"
            );
            let rows = parse(&src).unwrap();
            assert_eq!(rows[0].out, 8 * (g ^ p) + g);
            assert_eq!(rows[5].out, block);
        }
        assert_eq!(permute(56, [0, 2, 4, 1, 3, 5]), 42);
        assert_eq!(permute(42, [0, 2, 4, 1, 3, 5]), 38);
        assert_eq!(parse("plus 42 0 0").unwrap()[0].out, 42);
        let records=compile("transpose 128 0 0\nand 255 $0 0\nplane 63 42 0\nor $2 0 0\nmeet $3 $2 0\nshr $4 42 0\ncount $5 0 0","").unwrap();
        let layouts: Vec<_> = records
            .nodes
            .lines()
            .map(|r| r.split_whitespace().nth(3).unwrap())
            .collect();
        assert_eq!(
            layouts,
            ["matrix64", "matrix64", "board64", "board64", "board64", "board64", "word64"]
        );
        assert_eq!(
            records.nodes.lines().last().unwrap(),
            "6 7 count word64 1 5 0 0 1 0 0 1"
        );
    }

    #[test]
    fn native_targets_are_independent_of_emission() {
        use omega64mm0_core::{check_closed, Failure, Goal};
        // Columns: operation name, three literal arguments, result.
        // Include every rule and several pairs with equal final values.
        let max = u64::MAX;
        let source = [
            ("pinch", 3, 0, 0, 1),
            ("coherence", 3, 0, 0, 2),
            ("transpose", 128, 0, 0, 1 << 56),
            ("count", max, 0, 0, 64),
            ("zoom", 0, 1, 0, (1 << 63) + 1),
            ("eyes", 1, 0, 0, 29),
            ("step", 0, 0, 1, 0),
            ("hit", 0, 0, 1, 0),
            ("dot", 1, 1, 0, 1),
            ("spin", 1, 1, 0, 1),
            ("quot", 64, 8, 0, 7),
            ("rem", 64, 8, 0, 8),
            ("crt", 1, 3, 0, 55),
            ("tick", 55, 34, 0, 8),
            ("plane", 63, 42, 0, 1 << 42),
            ("cell", 2, 7, 0, 42),
            ("shell", 42, 0, 0, 2),
            ("conj", 42, 0, 0, 47),
            ("no11", 0, 0, 0, 0x73700370737),
            ("shadow", 13, 0, 0, 8),
            ("meet", 3, 6, 0, 2),
            ("plus", max, 1, 0, 0),
            ("times", 1 << 63, 2, 0, 0),
            ("minus", 0, 1, 0, max),
            ("and", 3, 6, 0, 2),
            ("or", 3, 6, 0, 7),
            ("xor", 3, 6, 0, 5),
            ("shl", 1, 63, 0, 1 << 63),
            ("shr", max, 63, 0, 1),
            ("div", 0, 1, 0, 0),
            ("mod", 64, 8, 0, 0),
            ("neg", 1, 0, 0, max),
            ("mulq", 1, 1, 0, max),
        ];
        let mut src = String::new();
        let mut program = Vec::new();
        let mut goals = Vec::new();
        for (i, (name, x, y, z, out)) in source.into_iter().enumerate() {
            let op = i as u64 + 1;
            src += &format!("{name} {x} {y} {z}\n");
            program.push(Node {
                op,
                refs: 0,
                x,
                y,
                z,
            });
            goals.push(Goal { op, x, y, z, out });
        }
        src += "count $14 0 0\n";
        program.push(Node {
            op: 4,
            refs: 1,
            x: 14,
            y: 0,
            z: 0,
        });
        goals.push(Goal {
            op: 4,
            x: 1 << 42,
            y: 0,
            z: 0,
            out: 1,
        });
        let verify = |text: &str| {
            let files = compile(text, "").unwrap();
            check_closed(&program, &goals, &files.words)
        };
        assert_eq!(verify(&src), Ok(()));
        assert_eq!(verify(&src.replace("plane 63 42", "plane 63 0x2a")), Ok(()));
        for (before, after, why) in [
            ("meet 3 6", "and 3 6", Failure::Graph(20)),
            ("or 3 6", "or 6 3", Failure::Graph(25)),
            ("count $14", "count 4398046511104", Failure::Graph(33)),
            ("hit 0 0 1", "hit 0 0 0", Failure::Graph(7)),
        ] {
            assert_eq!(
                verify(&src.replacen(before, after, 1)),
                Err(why),
                "{before}"
            );
        }
        let missing = src.replace("step 0 0 1\n", "");
        assert_eq!(
            parse(&missing).err().as_deref(),
            Some("incompatible layout at operand 1 on line 33")
        );
        assert_eq!(verify(&missing.replace("$14", "$13")), Err(Failure::Shape));
    }

    #[test]
    fn distinguish_mutants() {
        let i = 1 << 32;
        let j = 1 << 16;
        let product = eval(33, i, j, 3);
        assert_eq!(product, Some(1));
        assert_eq!(execute(33, i, j, 3), product);
        let reversed = execute(33, j, i, 3);
        assert_eq!(reversed, Some(u64::MAX));
        assert_ne!(product, reversed);

        let miss = eval(8, 0, 0, 1);
        assert_eq!(miss, Some(0));
        assert_eq!(execute(8, 0, 0, 1), miss);
        let forced_hit = execute(8, 0, 0, 0);
        assert_eq!(forced_hit, Some(1));
        assert_ne!(miss, forced_hit);
        assert_eq!(execute(7, 0, 0, 1), execute(7, 0, 0, 0));
        assert_eq!(execute(8, 511, 1, 1024), Some(0));
        assert_eq!(execute(8, 511, 1, 0), None);
        assert_eq!(execute(7, 0, 512 << 50, 1), None);

        assert_eq!(
            [25, 26, 27].map(|op| execute(op, 3, 6, 0)),
            [Some(2), Some(7), Some(5)]
        );
        assert_eq!(
            [0, 63, 64].map(|s| execute(28, 1, s, 0)),
            [Some(1), Some(1 << 63), None]
        );
        assert_eq!(execute(32, 1, 0, 0), Some(u64::MAX));
        assert_eq!(execute(32, 1 << 63, 0, 0), Some(1 << 63));
        let low = 0x8000_8000_8000_8000;
        assert_eq!(execute(9, low, low, 0), Some(1 << 32));
        assert_eq!(execute(23, 1 << 32, 1 << 32, 0), Some(0));
        assert_eq!(execute(10, 0x8000_0000, 1 << 48, 2), Some(32768));
    }
    #[test]
    fn ordered_binding_and_halt() {
        let result = bundle("1152\n0 1024\n0 1\n0 2\n", "", true).unwrap();
        let get = |name: &str| result.iter().find(|(k, _)| k == name).unwrap().1.as_slice();
        assert_eq!(
            get("trajectory"),
            b"0 0 383 0 128 1152 1 continue\n1 383 6 128 1 1 0 halt\n"
        );
        assert!(get("part0.o64").starts_with(
            b"hit 1152 0 1024\nstep 1152 0 1024\nhit $1 0 1024\nhit $1 0 1\nstep $1 0 1\n"
        ));
        assert_eq!(
            get("part1.o64"),
            b"hit 1 0 1024\nhit 1 0 1\nstep 1 0 1\nhit $2 0 1024\nhit $2 0 1\nhit $2 0 2\n"
        );
        assert_eq!(get("part1.o64p").len(), (2 + 6 * 6) * 8);
        let exact = expand("128\n0 1").unwrap();
        assert_eq!(exact.len(), 2);
        assert_eq!(exact[1].steps, 0);
        assert_eq!(exact[1].source, "hit 0 0 1\n");
        assert!(exact[1].halted);
        let misses = "0 1\n".repeat(4096);
        assert_eq!(expand(&format!("0\n{misses}")).unwrap()[0].rows, 4096);
        assert_eq!(
            expand(&format!("1\n{misses}")).err().unwrap(),
            "row limit before halt"
        );
        assert_eq!(expand("0\n0 0").err().unwrap(), "row limit before halt");
        assert_eq!(
            expand("511\n1 0\n0 1").err().unwrap(),
            "invalid transition at step 0 rule 0"
        );
        for malformed in ["", "0", "1\n1", "10\n1 2 0", "1\nx 2", "512\n0 1"] {
            assert!(expand(malformed).is_err());
        }
    }

    #[test]
    fn failed_publication_keeps_last_success() {
        let root =
            std::env::temp_dir().join(format!("omega64lang-publication-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let old = root.join("old");
        let new = root.join("new");
        let files = || {
            ["a", "b", "c", "d", "e"]
                .map(|k| (String::from(k), vec![7u8]))
                .to_vec()
        };
        publish(&old, files(), |p, b| fs::write(p, b)).unwrap();
        for fail in 0..5 {
            let mut attempts = 0;
            let r = publish(&new, files(), |p, b| {
                if attempts == fail {
                    return Err(std::io::Error::other("injected write error"));
                }
                attempts += 1;
                fs::write(p, b)
            });
            assert!(r.is_err());
            assert!(!new.exists());
            assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
        }
        let too_big = vec![
            ("one".into(), vec![0u8; MAX_BYTES]),
            ("two".into(), vec![1]),
        ];
        assert_eq!(
            publish(&new, too_big, |_, _| panic!()).unwrap_err().kind(),
            std::io::ErrorKind::InvalidInput
        );
        assert_eq!(charge(MAX_BYTES, MAX_BYTES), Some(0));
        let segments = bundle("128\n0 1", "", true).unwrap();
        assert!(publish(&new, segments, |p, b| {
            fs::write(p, b)?;
            if p.ends_with("trajectory") {
                return Err(std::io::Error::other("short index"));
            }
            Ok(())
        })
        .is_err());
        assert!(!new.exists());
        assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
        assert!(publish(&old, files(), |_, _| panic!()).is_err());
        for (name, data) in files() {
            assert_eq!(fs::read(old.join(name)).unwrap(), data);
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn identity_and_limits() {
        let a = compile("transpose 128 0 0\ntranspose $0 0 0", "").unwrap();
        let b = compile("# heading\n transpose 0x80 0 0 # eq\ntranspose $0 0 0", "").unwrap();
        let c = compile("transpose 128 0 0\ntranspose 72057594037927936 0 0", "").unwrap();
        assert_eq!(a.words, b.words);
        assert_ne!(a.nodes, b.nodes);
        assert_eq!(a.spec, c.spec);
        assert_ne!(a.words, c.words);
        assert_ne!(a.rust, c.rust);
        assert!(parse("").is_err());
        let one = "no11 0 0 0\n";
        assert_eq!(parse(&one.repeat(4096)).unwrap().len(), 4096);
        assert!(parse(&one.repeat(4097)).is_err());
        let mut big = one.to_owned() + &"#".repeat(524288 - one.len());
        assert_eq!(parse(&big).unwrap().len(), 1);
        big.push(' ');
        assert!(parse(&big).is_err());
        for (src, msg) in [
            ("#\nplus 2 $1 0", "operand 2 on line 2"),
            ("plus 18446744073709551616 1 0", "operand 1"),
            ("plus 1 2", "operand 3"),
            ("plus 1 2 0 0", "operand 4"),
            ("plus 0 0 0\nno11 $0 0 0", "operand 1 on line 2"),
            ("cell 2 7 0\nmeet $0 1 0", "incompatible layout"),
            ("div 1 0 0", "operand 2"),
            ("quot 0 1 0", "operand 1"),
            ("plane 64 0 0", "operand 1"),
            ("cell 8 0 0", "operand 1"),
        ] {
            assert!(parse(src).err().unwrap().contains(msg), "{src}");
        }
    }

    #[test]
    fn bound_program() {
        let f = compile(include_str!("../../../tests/example.o64"), "").unwrap();
        assert_eq!(
            f.words,
            vec![
                CLOSED,
                2,
                3,
                0,
                128,
                0,
                0,
                128 ^ (1 << 56),
                3,
                1,
                0,
                0,
                0,
                128 ^ (1 << 56)
            ]
        );
        for (i, line) in include_str!("../../../tests/example.goal")
            .lines()
            .enumerate()
        {
            let fields: Vec<u64> = line
                .split_whitespace()
                .skip(1)
                .map(|s| s.parse().unwrap())
                .collect();
            assert_eq!(fields[0] ^ f.words[7 + 6 * i], fields[3]);
        }
        for bad in [
            "",
            "transpose $0 0 0",
            "oops 1 2 3",
            "div 1 0 0",
            "count 1 0 0 0",
            "step 512 0 0",
            "neg 0x 0 0",
        ] {
            assert!(compile(bad, "").is_err());
        }
    }
}
