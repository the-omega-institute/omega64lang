#![forbid(unsafe_code)]
use omega64lang_core::{changes, number};
use omega64mm0_core::{eval, MAGIC, OPS};
use std::{env, fs, io::Read, path::Path};

// verus-boundary 5bc75bc54e16ec8e0adabc1354d8bc692dd5720df505e946769b11f2f4c6091e Decodes operand references using the verified digit parser and local value table.
fn operand(s: &str, values: &[u64]) -> Option<(u64, String)> {
    if let Some(raw) = s.strip_prefix('$') {
        let i = usize::try_from(number(raw.as_bytes(), 10)?).ok()?;
        return Some((*values.get(i)?, format!("v{i}")));
    }
    let n = match s.strip_prefix("0x") {
        Some(t) => number(t.as_bytes(), 16)?,
        None => number(s.as_bytes(), 10)?,
    };
    Some((n, format!("{n}u64")))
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
    words: Vec<u64>,
    rust: String,
}
// verus-boundary a86cce0705560f4c690523f4bc04937a0e37cd8405ad2ef43caed2e3722c0b38 Assembles Rust and proof text and invokes pinned native evaluation.
fn compile(src: &str, genesis: &str) -> Result<Files, String> {
    let mut f = Files {
        spec: genesis.into(),
        proof: genesis.into(),
        words: vec![MAGIC, 0],
        rust: "use omega64mm0_core::eval;\nfn main(){\n".into(),
    };
    let mut values = Vec::new();
    for (line, raw) in src.lines().enumerate() {
        let mut fields = raw.split('#').next().unwrap().split_ascii_whitespace();
        let Some(name) = fields.next() else { continue };
        let i = values.len();
        let bad = || format!("invalid instruction or operand on line {}", line + 1);
        if i == 4096 {
            return Err(bad());
        }
        let op = OPS.iter().position(|v| *v == name).ok_or_else(bad)? as u64 + 1;
        let mut arg = || {
            fields
                .next()
                .and_then(|s| operand(s, &values))
                .ok_or_else(bad)
        };
        let (x, a) = arg()?;
        let (y, b) = arg()?;
        let (z, c) = arg()?;
        if fields.next().is_some() {
            return Err(bad());
        }
        let out = eval(op, x, y, z).ok_or_else(bad)?;
        values.push(out);
        let mask = changes(x, out);
        f.words.extend([op, x, y, z, mask]);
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
        f.rust+=&format!("let v{i}=eval({op},{a},{b},{c}).unwrap();\nprintln!(\"{name} {{}} {{}} {{}} {{}}\",{a},{b},{c},v{i});\n");
    }
    if values.is_empty() {
        return Err("empty program".into());
    }
    f.words[1] = values.len() as u64;
    f.rust += "}\n";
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
// verus-boundary b933eda3bf17d7ff17111c6e2d40f4bac69fb659f22a3b70d1dca74056c091d0 Parses OS arguments and writes the requested output files.
fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    let [_, source, genesis, out] = &args[..] else {
        return Err("usage: omega64lang-cli PROGRAM.o64 genesis.mm0 NEW_DIR".into());
    };
    let f = compile(&read(source)?, &read(genesis)?)?;
    let dir = Path::new(out);
    fs::create_dir(dir).map_err(|e| e.to_string())?;
    let bytes: Vec<_> = f.words.into_iter().flat_map(u64::to_le_bytes).collect();
    for (name, data) in [
        ("program.o64p", bytes),
        ("program.rs", f.rust.into_bytes()),
        ("program.mm0", f.spec.into_bytes()),
        ("program.mm1", f.proof.into_bytes()),
    ] {
        fs::write(dir.join(name), data).map_err(|e| e.to_string())?;
    }
    Ok(())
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
    #[test]
    fn bound_program() {
        let f = compile(include_str!("../../../tests/example.o64"), "").unwrap();
        assert_eq!(
            f.words,
            vec![
                MAGIC,
                2,
                3,
                128,
                0,
                0,
                128 ^ (1 << 56),
                3,
                1 << 56,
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
            assert_eq!(fields[0] ^ f.words[6 + 5 * i], fields[3]);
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
