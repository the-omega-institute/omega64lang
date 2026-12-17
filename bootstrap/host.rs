#![forbid(unsafe_code)]
#[path = "../crates/omega64lang-core/src/execute.rs"]
mod machine;
use std::{collections::BTreeMap, fs, io::Read, path::Path};
const LIMIT: usize = 524288;
const CELLS: usize = 32_000_000;
const OUT: usize = 48 * 1024 * 1024;
fn reject(s: &str) -> ! {
    eprintln!("{s}");
    std::process::exit(1)
}
fn read(path: &str) -> Vec<u8> {
    let mut data = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(LIMIT as u64 + 1).read_to_end(&mut data))
        .unwrap_or_else(|e| reject(&e.to_string()));
    if data.len() > LIMIT {
        reject("input exceeds 512 KiB")
    }
    if std::str::from_utf8(&data).is_err() {
        reject("invalid UTF-8")
    }
    data
}
pub struct H {
    stack: Vec<u64>,
    heap: Vec<Vec<u64>>,
    mode: u64,
    cells: usize,
    ticks: usize,
    files: BTreeMap<String, Vec<u8>>,
    left: usize,
}
impl H {
    pub fn tick(&mut self) {
        if self.ticks == 0 {
            reject("step limit")
        }
        self.ticks -= 1
    }
    pub fn p(&mut self, x: u64) {
        self.tick();
        if self.stack.len() >= 16384 {
            reject("stack limit")
        }
        self.stack.push(x)
    }
    pub fn take(&mut self) -> u64 {
        self.tick();
        self.stack
            .pop()
            .unwrap_or_else(|| reject("stack underflow"))
    }
    fn charge(&mut self, n: usize) {
        if n > CELLS - self.cells {
            reject("memory limit")
        }
        self.cells += n
    }
    fn alloc(&mut self, v: Vec<u64>) -> u64 {
        if self.heap.len() > 2_000_000 {
            reject("buffer limit")
        }
        self.charge(v.len());
        self.heap.push(v);
        (self.heap.len() - 1) as u64
    }
    pub fn text(&mut self, s: &[u8]) {
        let i = self.alloc(s.iter().map(|&v| v as u64).collect());
        self.p(i)
    }
    fn handle(&mut self) -> usize {
        let b = self.take() as usize;
        if b == 0 || b >= self.heap.len() {
            reject("invalid buffer")
        }
        b
    }
    fn bytes(&mut self) -> Vec<u8> {
        let i = self.handle();
        self.heap[i]
            .iter()
            .map(|&x| u8::try_from(x).unwrap_or_else(|_| reject("invalid byte")))
            .collect()
    }
    fn string(&mut self) -> String {
        String::from_utf8(self.bytes()).unwrap_or_else(|_| reject("invalid text"))
    }
    pub fn op(&mut self, n: u8) {
        self.tick();
        let x = match n {
            0..=11 => {
                let y = self.take();
                let x = self.take();
                match n {
                    0 => x.wrapping_add(y),
                    1 => x.wrapping_sub(y),
                    2 => x.wrapping_mul(y),
                    3 => x
                        .checked_div(y)
                        .unwrap_or_else(|| reject("division by zero")),
                    4 => x
                        .checked_rem(y)
                        .unwrap_or_else(|| reject("division by zero")),
                    5 => {
                        if y < 64 {
                            x << y
                        } else {
                            0
                        }
                    }
                    6 => {
                        if y < 64 {
                            x >> y
                        } else {
                            0
                        }
                    }
                    7 => x & y,
                    8 => x | y,
                    9 => x ^ y,
                    10 => u64::from(x == y),
                    _ => u64::from(x < y),
                }
            }
            12 => self.alloc(Vec::new()),
            13 => {
                let i = self.handle();
                self.heap[i].len() as u64
            }
            14 | 15 => {
                let word = if n == 15 { Some(self.take()) } else { None };
                let i = self.take() as usize;
                let b = self.handle();
                let slot = self.heap[b]
                    .get_mut(i)
                    .unwrap_or_else(|| reject("invalid offset"));
                if let Some(v) = word {
                    *slot = v;
                    return;
                }
                *slot
            }
            16 => {
                let v = self.take();
                let b = self.handle();
                self.charge(1);
                self.heap[b].push(v);
                return;
            }
            17 => {
                let b = self.handle();
                let a = self.handle();
                self.charge(self.heap[b].len());
                if a == b {
                    self.heap[a].extend_from_within(..)
                } else if a < b {
                    let (l, r) = self.heap.split_at_mut(b);
                    l[a].extend_from_slice(&r[0]);
                } else {
                    let (l, r) = self.heap.split_at_mut(a);
                    r[0].extend_from_slice(&l[b]);
                }
                return;
            }
            18 => {
                let new = self.take() as usize;
                let b = self.handle();
                if new > self.heap[b].len() {
                    reject("invalid cut")
                }
                let removed = self.heap[b].len() - new;
                self.heap[b].truncate(new);
                // Self replay counts cumulative allocations. Ordinary rendering
                // releases each staged file before constructing the next one.
                if self.mode != 3 && removed != 0 {
                    self.heap[b].shrink_to_fit();
                    self.cells -= removed;
                }
                return;
            }
            19 => {
                let n = self.take() as usize;
                let i = self.take() as usize;
                let b = self.handle();
                let v = self.heap[b]
                    .get(i..i.saturating_add(n))
                    .unwrap_or_else(|| reject("invalid range"))
                    .to_vec();
                self.alloc(v)
            }
            20 => {
                let b = self.handle();
                let a = self.handle();
                u64::from(self.heap[a] == self.heap[b])
            }
            21 => {
                let s = self.take().to_string();
                let b = self.handle();
                self.charge(s.len());
                self.heap[b].extend(s.bytes().map(u64::from));
                return;
            }
            22 => {
                self.take();
                return;
            }
            23 => reject(&self.string()),
            24 => {
                let data = self.bytes();
                let name = self.string();
                if name.len() > 128
                    || name.is_empty()
                    || name.starts_with('.')
                    || !name
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
                {
                    reject("invalid output name")
                }
                if self.files.len() >= 4096
                    || self.left < data.len()
                    || (self.mode == 3 && data.len() > 16 * 1024 * 1024)
                {
                    reject("output exceeds limit")
                }
                self.left -= data.len();
                if self.files.insert(name, data).is_some() {
                    reject("duplicate output")
                }
                return;
            }
            25 | 26 => {
                let z = self.take();
                let y = self.take();
                let x = self.take();
                let op = self.take();
                let result = machine::execute(op, x, y, z);
                if n == 25 {
                    result.unwrap_or(0)
                } else {
                    u64::from(result.is_some())
                }
            }
            27 => self.mode,
            _ => reject("unknown operation"),
        };
        self.p(x)
    }
}
pub fn run(entry: fn(&mut H)) {
    let args: Vec<_> = std::env::args().collect();
    let (mode, src, spec, dir) = match args.as_slice() {
        [_, m, src, dir] if m == "--self" => (3, src, None, dir),
        [_, src, spec, dir] if !src.starts_with("--") => (0, src, Some(spec), dir),
        [_, m, src, spec, dir] if m == "--selectors" => (1, src, Some(spec), dir),
        [_, m, src, spec, dir] if m == "--ordered" => (2, src, Some(spec), dir),
        _ => reject("invalid arguments"),
    };
    let mut h = H {
        stack: vec![],
        heap: vec![vec![]],
        mode,
        cells: 0,
        ticks: 500_000_000,
        files: BTreeMap::new(),
        left: OUT,
    };
    h.text(&read(src));
    h.text(&spec.map(|p| read(p)).unwrap_or_default());
    h.text(if mode == 3 {
        b""
    } else {
        include_bytes!("../crates/omega64lang-core/src/execute.rs")
    });
    h.stack.clear();
    entry(&mut h);
    if h.stack != [0] || h.files.is_empty() {
        reject("invalid program result")
    }
    let dest = Path::new(dir);
    if dest.file_name().is_none() || dest.symlink_metadata().is_ok() {
        reject("output must be a fresh path")
    }
    let stage = dest.with_file_name(format!(".omega64lang-{}.tmp", std::process::id()));
    if stage == dest {
        reject("output must be a fresh path")
    }
    fs::create_dir(&stage).unwrap_or_else(|e| reject(&e.to_string()));
    let publish = || -> std::io::Result<()> {
        for (name, data) in &h.files {
            fs::write(stage.join(name), data)?
        }
        fs::rename(&stage, dest)
    };
    if let Err(e) = publish() {
        let _ = fs::remove_dir_all(&stage);
        reject(&e.to_string())
    }
}
