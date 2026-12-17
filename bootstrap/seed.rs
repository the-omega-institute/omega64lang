#![forbid(unsafe_code)]
#[cfg(test)]
#[path = "seed_tests.rs"]
mod tests;
use std::collections::HashMap;
use std::fmt::Write;
const OPS: &[&str] = &[
    "plus", "minus", "times", "div", "rem", "shl", "shr", "meet", "or", "xor", "eq", "lt", "buf",
    "len", "get", "put", "push", "cat", "cut", "slice", "same", "num", "drop", "fail", "save",
    "eval", "valid", "mode",
];
// verus-boundary dfe6d2af787ddec0a5fd11d59d5f15c2de3f76d7673674ee46321e6416e77784 Decode the identifier class and reserved spellings of the seed source grammar.
fn ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_lowercase())
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        && !OPS.contains(&s)
        && !matches!(
            s,
            "fn" | "if" | "else" | "end" | "loop" | "break" | "return"
        )
}
// verus-boundary 1892dfffe703633295d704e90a0a2908129dfccafe3e2dd63fab74f09247059b Translate bounded UTF-8 input to source spans. The independent reader checks offsets against original bytes.
fn tokens(src: &[u8]) -> Result<Vec<(usize, &str)>, String> {
    if src.len() > 524288 {
        return Err("source exceeds 512 KiB".into());
    }
    std::str::from_utf8(src).map_err(|_| "invalid UTF-8")?;
    let mut out = Vec::new();
    let mut i = 0;
    let space = |b: u8| matches!(b, 9 | 10 | 13 | 32);
    while i < src.len() {
        let start = i;
        match src[i] {
            b'#' => {
                while i < src.len() && src[i] != 10 {
                    i += 1
                }
                continue;
            }
            b if space(b) => {
                i += 1;
                continue;
            }
            96 => {
                i += 1;
                while i < src.len() && src[i] != 96 && (32..=126).contains(&src[i]) {
                    i += 1
                }
                if src.get(i) != Some(&96) {
                    return Err(format!("invalid string at byte {start}"));
                }
                i += 1;
            }
            _ => {
                while i < src.len() && src[i].is_ascii_graphic() {
                    i += 1
                }
            }
        }
        if i < src.len() && !space(src[i]) {
            return Err(format!("invalid byte {i}"));
        }
        out.push((start, std::str::from_utf8(&src[start..i]).unwrap()));
    }
    Ok(out)
}

// verus-boundary b909e8249fcb593639370fe9f3d7b9f28cfaa170ea67f7bdfed543434c665009 Translate function declarations and stack instructions to Rust and node records. The independent audit reconstructs both and replays the source.
fn compile(src: &[u8]) -> Result<(String, String), String> {
    let mut ts = tokens(src)?.into_iter();
    let mut functions = HashMap::<&str, (usize, usize, usize)>::new();
    let mut rs = String::from("use omega_host::H;\n");
    let mut nodes = String::new();
    let mut last = "";
    while let Some((pos, keyword)) = ts.next() {
        let error = || format!("invalid function at byte {pos}");
        let id = functions.len();
        if id >= 1024 || keyword != "fn" || last == "main" {
            return Err(error());
        }
        let (_, name) = ts.next().ok_or_else(error)?;
        if !ident(name) || functions.contains_key(name) {
            return Err(error());
        }
        let mut slots = Vec::new();
        let mut argc = 0;
        for marker in ["|", ":"] {
            loop {
                let (_, key) = ts.next().ok_or_else(error)?;
                if key == marker {
                    break;
                }
                if slots.len() >= 64 || !ident(key) || slots.contains(&key) {
                    return Err(error());
                }
                slots.push(key);
            }
            if marker == "|" {
                argc = slots.len()
            }
        }
        if name == "main" && argc != 0 {
            return Err(error());
        }
        let count = slots.len();
        writeln!(nodes, "{pos} fn {id} {argc} {count}").unwrap();
        writeln!(rs, "fn f{id}(h:&mut H){{\nlet mut r=[0u64;{count}];").unwrap();
        for i in (0..argc).rev() {
            writeln!(rs, "r[{i}]=h.take();").unwrap();
        }
        let mut control = Vec::new();
        let mut depth = 0usize;
        let mut height = 1usize;
        loop {
            let (p, t) = ts.next().ok_or_else(error)?;
            let bad = || format!("invalid {t} at byte {p}");
            let mut put = |kind: &str, code: &str| {
                writeln!(nodes, "{p} {kind}").unwrap();
                writeln!(rs, "{code}").unwrap();
            };
            if ["if", "loop", "else", "end", "return", "break", ";"].contains(&t) {
                if depth != usize::from(matches!(t, "if" | "return" | ";")) {
                    return Err(bad());
                }
                depth = 0;
                match t {
                    ";" if control.is_empty() => {
                        put(t, "}");
                        break;
                    }
                    "if" => {
                        control.push(t);
                        put(t, "if h.take()!=0{");
                    }
                    "loop" => {
                        control.push(t);
                        put(t, "loop{h.tick();");
                    }
                    "else" if control.last() == Some(&"if") => {
                        *control.last_mut().unwrap() = t;
                        put(t, "}else{");
                    }
                    "end" if control.pop().is_some() => put(t, "}"),
                    "return" => put(t, "return;"),
                    "break" if control.contains(&"loop") => put(t, "break;"),
                    _ => return Err(bad()),
                }
                if control.len() > 64 {
                    return Err(bad());
                }
                continue;
            }
            let (needed, produced) = if t.starts_with('`') {
                let lit = &t.as_bytes()[1..t.len() - 1];
                let mut code = String::from("h.text(&[");
                for b in lit {
                    write!(code, "{b},").unwrap()
                }
                code.push_str("]);");
                put(&format!("text {}", lit.len()), &code);
                (0, 1)
            } else if t.bytes().all(|b| b.is_ascii_digit()) {
                let n = t.parse::<u64>().map_err(|_| bad())?;
                put(&format!("push {n}"), &format!("h.p({n});"));
                (0, 1)
            } else if let Some(i) = slots
                .iter()
                .position(|&s| s == t.strip_prefix('>').unwrap_or(t))
            {
                if t.starts_with('>') {
                    put(&format!("set {i}"), &format!("r[{i}]=h.take();"));
                    (1, 0)
                } else {
                    put(&format!("get {i}"), &format!("h.p(r[{i}]);"));
                    (0, 1)
                }
            } else if let Some(i) = OPS.iter().position(|&s| s == t) {
                put(&format!("op {i}"), &format!("h.op({i});"));
                match i {
                    0..=11 | 14 | 20 => (2, 1),
                    12 | 27 => (0, 1),
                    13 => (1, 1),
                    15 => (3, 0),
                    19 => (3, 1),
                    22 | 23 => (1, 0),
                    25 | 26 => (4, 1),
                    _ => (2, 0),
                }
            } else if let Some(&(i, n, level)) = functions.get(t) {
                height = height.max(level + 1);
                put(&format!("call {i}"), &format!("f{i}(h);"));
                (n, 1)
            } else {
                return Err(bad());
            };
            depth = depth.checked_sub(needed).ok_or_else(bad)? + produced;
            if depth > 128 || height > 128 {
                return Err(bad());
            }
        }
        functions.insert(name, (id, argc, height));
        last = name;
    }
    if last != "main" {
        return Err("missing main".to_owned());
    }
    writeln!(
        rs,
        "fn main(){{omega_host::run(f{});}}",
        functions.len() - 1
    )
    .unwrap();
    if rs.len().max(nodes.len()) > 16 * 1024 * 1024 {
        return Err("output limit".into());
    }
    Ok((rs, nodes))
}
// verus-boundary 2bb117e8083cff1316fdf6fb164069b059fd06a072aeb074fb8a890411f3e756 Report a seed failure to stderr and set the process status.
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
// verus-boundary 680a3227271c4ef60228a524ccd6721a6b5d595b318f477b2c2cee8507dc6831 Load the source file and publish the initial two artifacts under a fresh directory.
fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::{env, fs, io::Read, path::Path};
    let a = env::args().collect::<Vec<_>>();
    let [_, mode, input, dir] = a.as_slice() else {
        return Err("usage: seed --self SOURCE NEW_DIR".into());
    };
    if mode != "--self" {
        return Err("expected --self".into());
    }
    let mut bytes = Vec::new();
    fs::File::open(input)?
        .take(524289)
        .read_to_end(&mut bytes)?;
    let (rs, nodes) = compile(&bytes)?;
    let out = Path::new(dir);
    fs::create_dir(out)?;
    if let Err(e) = fs::write(out.join("program.rs"), rs)
        .and_then(|_| fs::write(out.join("program.nodes"), nodes))
    {
        for path in ["program.nodes", "program.rs"] {
            let _ = fs::remove_file(out.join(path));
        }
        let _ = fs::remove_dir(out);
        return Err(e.into());
    }
    Ok(())
}
