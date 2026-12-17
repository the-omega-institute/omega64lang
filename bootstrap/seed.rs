#![forbid(unsafe_code)]
#[cfg(test)]
#[path = "seed_tests.rs"]
mod tests;
use std::collections::HashMap;
const INPUT_LIMIT: usize = 512 * 1024;
const ARTIFACT_LIMIT: usize = 16 * 1024 * 1024;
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
// verus-boundary db8e30b2eb59e6a022c452afaa2fe334b04577f7c47673cd2de984afa2014152 Translate bounded UTF-8 source into byte spans, including backtick and multiline literals.
fn tokens(src: &[u8]) -> Result<Vec<(usize, &str)>, String> {
    if src.len() > INPUT_LIMIT {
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
            quote @ (b'`' | b'@') => {
                i += 1;
                while i < src.len()
                    && src[i] != quote
                    && ((32..=126).contains(&src[i]) || (quote == b'@' && space(src[i])))
                {
                    i += 1
                }
                if src.get(i) != Some(&quote) {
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

#[derive(Clone, Copy)]
enum Instruction<'a> {
    Constant(u64),
    Text(&'a [u8]),
    Get(usize),
    Set(usize),
    Op(usize),
    Call(usize, usize),
    If(usize),
    Jump(usize),
    Loop,
    Return,
}

enum Block {
    If(usize),
    Else(usize),
    Loop { start: usize, exits: Vec<usize> },
}

// verus-boundary 5f469104c2e6afc261c59322a2c3ba24e22f6a07d54cda460420406b2514ebc7 Translate source tokens into seed instructions. Resolve calls and control targets while checking stack and nesting limits.
fn parse(src: &[u8]) -> Result<(Vec<Instruction<'_>>, usize), String> {
    use Instruction::*;
    let mut ts = tokens(src)?.into_iter();
    let mut functions = HashMap::<&str, (usize, usize, usize)>::new();
    let mut code = Vec::new();
    let mut last = "";
    while let Some((pos, keyword)) = ts.next() {
        let error = || format!("invalid function at byte {pos}");
        let entry = code.len();
        if functions.len() >= 1024 || keyword != "fn" || last == "main" {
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
        let mut control = Vec::new();
        let mut depth = 0usize;
        let mut height = 1usize;
        loop {
            let (p, t) = ts.next().ok_or_else(error)?;
            let bad = || format!("invalid {t} at byte {p}");
            let here = code.len();
            if ["if", "loop", "else", "end", "return", "break", ";"].contains(&t) {
                if depth != usize::from(matches!(t, "if" | "return" | ";")) {
                    return Err(bad());
                }
                depth = 0;
                match t {
                    ";" if control.is_empty() => {
                        code.push(Return);
                        break;
                    }
                    "if" => {
                        control.push(Block::If(here));
                        code.push(If(0));
                    }
                    "loop" => {
                        control.push(Block::Loop {
                            start: here,
                            exits: Vec::new(),
                        });
                        code.push(Loop);
                    }
                    "else" => {
                        let Some(Block::If(start)) = control.pop() else {
                            return Err(bad());
                        };
                        code[start] = If(here + 1);
                        control.push(Block::Else(here));
                        code.push(Jump(0));
                    }
                    "end" => match control.pop().ok_or_else(bad)? {
                        Block::If(start) => code[start] = If(here),
                        Block::Else(start) => code[start] = Jump(here),
                        Block::Loop { start, exits } => {
                            code.push(Jump(start));
                            for exit in exits {
                                code[exit] = Jump(here + 1);
                            }
                        }
                    },
                    "return" => code.push(Return),
                    "break" => {
                        let exits = control
                            .iter_mut()
                            .rev()
                            .find_map(|block| match block {
                                Block::Loop { exits, .. } => Some(exits),
                                _ => None,
                            })
                            .ok_or_else(bad)?;
                        exits.push(here);
                        code.push(Jump(0));
                    }
                    _ => return Err(bad()),
                }
                if control.len() > 64 {
                    return Err(bad());
                }
                continue;
            }
            let (needed, produced) = if t.starts_with(['`', '@']) {
                code.push(Text(&t.as_bytes()[1..t.len() - 1]));
                (0, 1)
            } else if t.bytes().all(|b| b.is_ascii_digit()) {
                let n = t.parse::<u64>().map_err(|_| bad())?;
                code.push(Constant(n));
                (0, 1)
            } else if let Some(i) = slots
                .iter()
                .position(|&s| s == t.strip_prefix('>').unwrap_or(t))
            {
                if t.starts_with('>') {
                    code.push(Set(i));
                    (1, 0)
                } else {
                    code.push(Get(i));
                    (0, 1)
                }
            } else if let Some(i) = OPS.iter().position(|&s| s == t) {
                code.push(Op(i));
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
                code.push(Call(i, n));
                (n, 1)
            } else {
                return Err(bad());
            };
            depth = depth.checked_sub(needed).ok_or_else(bad)? + produced;
            if depth > 128 || height > 128 {
                return Err(bad());
            }
        }
        functions.insert(name, (entry, argc, height));
        last = name;
    }
    if last != "main" {
        return Err("missing main".to_owned());
    }
    Ok((code, functions["main"].0))
}

struct Seed {
    stack: Vec<u64>,
    heap: Vec<Vec<u64>>,
    ticks: usize,
    cells: usize,
    rust: Option<Vec<u8>>,
    nodes: Option<Vec<u8>>,
}

impl Seed {
    // verus-boundary 1a20a838baec575f7665cd62d47b2c9bba19c681bb2c37bfd92c585e35ff08e2 Count one stack transfer, primitive dispatch or loop entry against the seed execution budget.
    fn tick(&mut self) -> Result<(), String> {
        self.ticks = self.ticks.checked_sub(1).ok_or("step limit")?;
        Ok(())
    }

    // verus-boundary a04af49b63b730c88b6deaf5f25aa6d67b251c024aed48e471e5310d13da27c5 Read a metered operand from the seed stack, rejecting an empty stack.
    fn take(&mut self) -> Result<u64, String> {
        self.tick()?;
        self.stack.pop().ok_or_else(|| "stack underflow".into())
    }

    // verus-boundary b126eb2ff2dd5821b0942f0d056d515fa9a6263a1773e7f61fe6e6f4b7e5a032 Account for cumulative word allocations in the seed heap, including cells later truncated.
    fn charge(&mut self, size: usize) -> Result<(), String> {
        self.cells = self.cells.checked_sub(size).ok_or("memory limit")?;
        Ok(())
    }

    // verus-boundary 62d5649e1fa36b9a9276e6688fd28bf31ea9f1cbfa7ea2abe83e24a626585dbb Translate allocation requests into nonzero heap indices after checking handle and cell budgets. Rust owns allocation.
    fn allocate(&mut self, size: usize) -> Result<usize, String> {
        let handle = self.heap.len();
        if handle > 2_000_000 {
            return Err("buffer limit".into());
        }
        self.charge(size)?;
        self.heap.push(Vec::with_capacity(size));
        Ok(handle)
    }

    // verus-boundary 757cacfc188200f9fe486e580e41bdb6493faf5fb7a5e1dcf6b9f359c87fe2cc Convert a stack word into a host index without truncation.
    fn index(&mut self) -> Result<usize, String> {
        usize::try_from(self.take()?).map_err(|_| "invalid offset".into())
    }

    // verus-boundary 5dc50375116d3d0e8555aa154c6b05168be885870c34655b928fdc49b2a3d420 Resolve a stack word to a live, nonzero heap index.
    fn handle(&mut self) -> Result<usize, String> {
        let h = self.index()?;
        if h == 0 || h >= self.heap.len() {
            return Err("invalid buffer".into());
        }
        Ok(h)
    }

    // verus-boundary 76a56914395eb98a17ef3e039702f7e9e05121d99cb2420473227f8ce20dfcc0 Translate a word buffer to output bytes after enforcing the size limit and byte range.
    fn bytes(&mut self, limit: usize) -> Result<Vec<u8>, String> {
        let h = self.handle()?;
        if self.heap[h].len() > limit {
            return Err("output limit".into());
        }
        self.heap[h]
            .iter()
            .map(|&w| u8::try_from(w).map_err(|_| "invalid byte".into()))
            .collect()
    }

    // verus-boundary 2a2a28451d77d6d5217a5334ea601a4012a96f45aa934c2f6600080635a6c174 Interpret the self-mode stack protocol using Rust word arithmetic, checked buffer operations and two staged artifacts. No business evaluator is linked.
    fn operation(&mut self, op: usize) -> Result<Option<u64>, String> {
        self.tick()?;
        let word = match op {
            0..=11 => {
                let y = self.take()?;
                let x = self.take()?;
                match op {
                    0 => x.wrapping_add(y),
                    1 => x.wrapping_sub(y),
                    2 => x.wrapping_mul(y),
                    3 => x.checked_div(y).ok_or("division by zero")?,
                    4 => x.checked_rem(y).ok_or("division by zero")?,
                    5 if y < 64 => x << y,
                    6 if y < 64 => x >> y,
                    5 | 6 => 0,
                    7 => x & y,
                    8 => x | y,
                    9 => x ^ y,
                    10 => u64::from(x == y),
                    _ => u64::from(x < y),
                }
            }
            12 => self.allocate(0)? as u64,
            13 => {
                let h = self.handle()?;
                self.heap[h].len() as u64
            }
            14 | 15 => {
                let value = if op == 15 { Some(self.take()?) } else { None };
                let i = self.index()?;
                let h = self.handle()?;
                let cell = self.heap[h].get_mut(i).ok_or("invalid offset")?;
                if let Some(v) = value {
                    *cell = v;
                    return Ok(None);
                }
                *cell
            }
            16 => {
                let value = self.take()?;
                let h = self.handle()?;
                self.charge(1)?;
                self.heap[h].push(value);
                return Ok(None);
            }
            17 => {
                let from = self.handle()?;
                let to = self.handle()?;
                self.charge(self.heap[from].len())?;
                if from == to {
                    self.heap[to].extend_from_within(..);
                } else {
                    let [dst, src] = self
                        .heap
                        .get_disjoint_mut([to, from])
                        .map_err(|_| "invalid buffer")?;
                    dst.extend_from_slice(src);
                }
                return Ok(None);
            }
            18 => {
                let len = self.index()?;
                let h = self.handle()?;
                if len > self.heap[h].len() {
                    return Err("invalid cut".into());
                }
                self.heap[h].truncate(len);
                return Ok(None);
            }
            19 => {
                let n = self.index()?;
                let start = self.index()?;
                let from = self.handle()?;
                let end = start.checked_add(n).ok_or("invalid range")?;
                if end > self.heap[from].len() {
                    return Err("invalid range".into());
                }
                let to = self.allocate(n)?;
                let (src, dst) = self.heap.split_at_mut(to);
                dst[0].extend_from_slice(&src[from][start..end]);
                to as u64
            }
            20 => {
                let b = self.handle()?;
                let a = self.handle()?;
                u64::from(self.heap[a] == self.heap[b])
            }
            21 => {
                let decimal = self.take()?.to_string();
                let h = self.handle()?;
                self.charge(decimal.len())?;
                self.heap[h].extend(decimal.bytes().map(u64::from));
                return Ok(None);
            }
            22 => {
                self.take()?;
                return Ok(None);
            }
            23 => {
                return Err(
                    String::from_utf8(self.bytes(ARTIFACT_LIMIT)?).map_err(|_| "invalid text")?
                )
            }
            24 => {
                let data = self.bytes(ARTIFACT_LIMIT)?;
                let out = match self.bytes(128)?.as_slice() {
                    b"program.rs" => &mut self.rust,
                    b"program.nodes" => &mut self.nodes,
                    _ => return Err("unexpected output".into()),
                };
                if out.is_some() {
                    return Err("duplicate output".into());
                }
                *out = Some(data);
                return Ok(None);
            }
            25 | 26 => return Err("business evaluation unavailable in seed".into()),
            27 => 3,
            _ => return Err("unknown operation".into()),
        };
        Ok(Some(word))
    }

    // verus-boundary 734858612f2860e761af6a29efee6a2bc13d70cf7180c8af7ae115336948ae26 Interpret resolved branches and function calls with metered stack transfers. The parser bounds frame and operand depths.
    fn execute(&mut self, code: &[Instruction<'_>], mut pc: usize) -> Result<(), String> {
        use Instruction::*;
        let mut slots = [0u64; 64];
        let mut calls = Vec::new();
        loop {
            let instruction = code[pc];
            pc += 1;
            let word = match instruction {
                Constant(x) => Some(x),
                Text(s) => {
                    let h = self.allocate(s.len())?;
                    self.heap[h].extend(s.iter().copied().map(u64::from));
                    Some(h as u64)
                }
                Get(i) => Some(slots[i]),
                Set(i) => {
                    slots[i] = self.take()?;
                    None
                }
                Op(i) => self.operation(i)?,
                If(to) => {
                    if self.take()? == 0 {
                        pc = to;
                    }
                    None
                }
                Jump(to) => {
                    pc = to;
                    None
                }
                Loop => {
                    self.tick()?;
                    None
                }
                Call(to, argc) => {
                    calls.push((pc, slots));
                    pc = to;
                    slots = [0; 64];
                    for arg in slots[..argc].iter_mut().rev() {
                        *arg = self.take()?;
                    }
                    None
                }
                Return => {
                    let Some(caller) = calls.pop() else {
                        return Ok(());
                    };
                    (pc, slots) = caller;
                    None
                }
            };
            if let Some(value) = word {
                self.tick()?;
                self.stack.push(value);
            }
        }
    }
}

// verus-boundary 0e3c2c631dfeea91e3e6d6882e08bda35a832e50cabbfa8af83475c3fbba9327 Load the source into handle one, charge the three initial handles and accept only a zero result with both artifacts.
fn compile(src: &[u8]) -> Result<(Vec<u8>, Vec<u8>), String> {
    let (code, entry) = parse(src)?;
    let mut seed = Seed {
        stack: Vec::new(),
        heap: vec![
            vec![],
            src.iter().copied().map(u64::from).collect(),
            vec![],
            vec![],
        ],
        ticks: 500_000_000 - 3,
        cells: 32_000_000 - src.len(),
        rust: None,
        nodes: None,
    };
    seed.execute(&code, entry)?;
    if seed.stack != [0] {
        return Err("invalid program result".into());
    }
    Ok((
        seed.rust.ok_or("missing program.rs")?,
        seed.nodes.ok_or("missing program.nodes")?,
    ))
}
// verus-boundary 2bb117e8083cff1316fdf6fb164069b059fd06a072aeb074fb8a890411f3e756 Report a seed failure to stderr and set the process status.
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
// verus-boundary 4a81e1f512834f6d2c2c57c0beaa2c1c11a4d65e51b8ce6c61cb2bea250df5f7 Load the source file and publish the two interpreted artifacts under a fresh directory.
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
        .take(INPUT_LIMIT as u64 + 1)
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
