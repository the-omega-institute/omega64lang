#![forbid(unsafe_code)]
#[path = "../crates/omega64lang-core/src/bounds.rs"]
mod bounds;
#[path = "../crates/omega64lang-core/src/execute.rs"]
mod machine;
use std::{collections::BTreeMap, fs, io::Read, path::Path};
const LIMIT: usize = 524288;
const CELLS: usize = 32_000_000;
const OUT: usize = 48 * 1024 * 1024;
// verus-boundary 66150085a22a31dd2e9400396f7619fe13fdab9994232fdc3ce1c1a81dadb4ef Publish a diagnostic and the process failure status.
fn reject(s: &str) -> ! {
    eprintln!("{s}");
    std::process::exit(1)
}
// verus-boundary 16baa43052cca1aef941c6e2d88290566d2c4322018ab9e72c1833629c7522a4 Read the external source or specification as size-limited UTF-8 bytes.
fn read(path: &str) -> Vec<u8> {
    let mut data = String::new();
    fs::File::open(path)
        .and_then(|f| f.take(LIMIT as u64 + 1).read_to_string(&mut data))
        .unwrap_or_else(|e| reject(&e.to_string()));
    if data.len() > LIMIT {
        reject("input exceeds 512 KiB")
    }
    data.into_bytes()
}
pub struct H {
    stack: Vec<u64>,
    heap: Vec<Vec<u64>>,
    mode: u64,
    remaining: usize,
    // Ordinary programs have two append-only byte streams, handles 4 and 5.
    // Self mode has only the word heap, as in the independent interpreter.
    streams: [Vec<u8>; 2],
    table: Option<String>,
    ticks: usize,
    files: BTreeMap<String, Vec<u8>>,
    left: usize,
}
impl H {
    // verus-boundary 45adfe8b9c8d51edd60d2a1bd2c30ce74ad7f99e51fff8c06b40c688303442a2 Meter one host call and exit on exhausted execution fuel.
    pub fn tick(&mut self) {
        if self.ticks == 0 {
            reject("step limit")
        }
        self.ticks -= 1
    }
    // verus-boundary 8d049f46c15a8e22207f9e248bb177e0d37fadc58b816f8105aa4b84e7ebcb60 Transfer one machine word from generated Rust to the bounded operand stack.
    pub fn p(&mut self, x: u64) {
        self.tick();
        if self.stack.len() >= 16384 {
            reject("stack limit")
        }
        self.stack.push(x)
    }
    // verus-boundary fe079e141578d41dffddac7d721b6b4039811e1bf0fd4e2e03553ad180edd1dc Transfer a stack operand to generated Rust or report underflow.
    pub fn take(&mut self) -> u64 {
        self.tick();
        self.stack
            .pop()
            .unwrap_or_else(|| reject("stack underflow"))
    }
    // verus-boundary 25cace9deb9f29442592b80909d71720d8ff67fc1d15f73ab5babccbe788ff93 Translate host word allocation to bytes for bounds::charge. The allocator is external.
    fn charge(&mut self, n: usize) {
        self.remaining =
            bounds::charge(self.remaining, n * 8).unwrap_or_else(|| reject("memory limit"))
    }
    // verus-boundary d43d7d29a88aa12ac2dc00b0745dd4c96bd4819fd4ead6f5e7d821cf4977d006 Assign an index to a host vector and account for its elements before publishing the handle.
    fn alloc(&mut self, v: Vec<u64>) -> u64 {
        if self.heap.len() > 2_000_000 {
            reject("buffer limit")
        }
        self.charge(v.len());
        self.heap.push(v);
        (self.heap.len() - 1) as u64
    }
    // verus-boundary 0081941a165000698b18c2216f5805356a30ee872944be7c9c2568b3c6d1edee Decode a literal byte array in the Rust calling convention into a fresh heap handle.
    pub fn text(&mut self, s: &[u8]) {
        let i = self.alloc(s.iter().map(|&v| v as u64).collect());
        self.p(i)
    }
    // verus-boundary 5df93a8a1dac8e5a886db7dcf037ecf6dea06e79bfa8ed1fe9b10996b26f7379 Resolve a stack handle to the heap and read a deferred selector table on first access.
    fn handle(&mut self) -> usize {
        let b = self.take() as usize;
        if b == 0 || b >= self.heap.len() {
            reject("invalid buffer")
        }
        if b == 2 {
            if let Some(path) = self.table.take() {
                let table = read(&path);
                self.charge(table.len());
                self.heap[b] = table.into_iter().map(u64::from).collect();
            }
        }
        b
    }
    // verus-boundary 40b982bd9e4d0d66ebc3fdada84db0c50cc5f0c6ad09488540b40e99c963db02 Distinguish the two ordinary byte output handles from the self-mode word heap.
    fn stream(&self, b: usize) -> bool {
        self.mode != 3 && (4..=5).contains(&b)
    }
    // verus-boundary e5b77a5085dad40d24f0f3aaca103d40e5e9b6afd268507470ca2d318a41e22f Write to an output stream after charging the serialized byte length.
    fn append(&mut self, b: usize, bytes: &[u8]) {
        self.remaining =
            bounds::charge(self.remaining, bytes.len()).unwrap_or_else(|| reject("memory limit"));
        self.streams[b - 4].extend_from_slice(bytes);
    }
    // verus-boundary 2660864198b92af72dd6de09a52df4e2f886581568a65f4397b948a29f539bed Materialize external bytes from a stream or a sequence of checked word values.
    fn bytes(&mut self) -> Vec<u8> {
        let i = self.handle();
        if self.stream(i) {
            return self.streams[i - 4].clone();
        }
        self.heap[i]
            .iter()
            .map(|&x| u8::try_from(x).unwrap_or_else(|_| reject("invalid byte")))
            .collect()
    }
    // verus-boundary 3896be1a0535107d0c384f57e8029a7ebd1f0b1ef8a587c26c6aa239325d6e62 Decode a byte sequence for a filename or process diagnostic.
    fn string(&mut self) -> String {
        String::from_utf8(self.bytes()).unwrap_or_else(|_| reject("invalid text"))
    }
    // verus-boundary 4dce01fa2566eb495f8188a5fbf47c0e70e84facfc0fdee02db941f16ffeb334 Dispatch the generated Rust stack protocol to host buffers, arithmetic and execute.rs. The separate interpreter checks self compilation through K5.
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
                if self.stream(i) {
                    self.streams[i - 4].len() as u64
                } else {
                    self.heap[i].len() as u64
                }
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
                if self.stream(b) {
                    self.append(
                        b,
                        &[u8::try_from(v).unwrap_or_else(|_| reject("invalid byte"))],
                    );
                } else {
                    self.charge(1);
                    self.heap[b].push(v);
                }
                return;
            }
            17 => {
                let b = self.handle();
                let a = self.handle();
                if self.stream(a) {
                    if self.stream(b) {
                        self.append(a, &self.streams[b - 4].clone());
                    } else {
                        self.remaining = bounds::charge(self.remaining, self.heap[b].len())
                            .unwrap_or_else(|| reject("memory limit"));
                        self.streams[a - 4].extend(
                            self.heap[b].iter().map(|&x| {
                                u8::try_from(x).unwrap_or_else(|_| reject("invalid byte"))
                            }),
                        );
                    }
                    return;
                }
                if self.stream(b) {
                    reject("byte stream requires a byte destination")
                }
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
                if self.stream(b) {
                    let bytes = &mut self.streams[b - 4];
                    if new > bytes.len() {
                        reject("invalid cut")
                    }
                    self.remaining += bytes.len() - new;
                    bytes.truncate(new);
                    bytes.shrink_to_fit();
                    return;
                }
                if new > self.heap[b].len() {
                    reject("invalid cut")
                }
                let removed = self.heap[b].len() - new;
                self.heap[b].truncate(new);
                // Self replay counts cumulative allocations. Ordinary rendering
                // releases each staged file before constructing the next one.
                if self.mode != 3 && removed != 0 {
                    self.heap[b].shrink_to_fit();
                    self.remaining += 8 * removed;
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
                if self.stream(b) {
                    self.append(b, s.as_bytes());
                    return;
                }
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
                if self.files.len() >= 4096 || (self.mode == 3 && data.len() > 16 * 1024 * 1024) {
                    reject("output exceeds limit")
                }
                self.left = bounds::charge(self.left, data.len())
                    .unwrap_or_else(|| reject("output exceeds 48 MiB"));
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
// verus-boundary 39da65cfa84952d8a52542ce563eb72b424695db7fcabdc3f73a511e757e33e1 Read the process arguments and input buffers, invoke the generated entry and publish the staged files by rename.
pub fn run(entry: fn(&mut H)) {
    let args: Vec<_> = std::env::args().collect();
    let (mode, src, spec, dir) = match args.as_slice() {
        [_, m, src, dir] if m == "--self" => (3, src, None, dir),
        [_, src, spec, dir] => (0, src, Some(spec), dir),
        [_, m, src, spec, dir] if m == "--selectors" => (1, src, Some(spec), dir),
        [_, m, src, spec, dir] if m == "--ordered" => (2, src, Some(spec), dir),
        _ => reject("usage: omega64lang-cli [--ordered] INPUT genesis.mm0 NEW_DIR | --selectors INPUT selectors.mm0 NEW_DIR"),
    };
    let mut h = H {
        stack: vec![],
        heap: vec![vec![]],
        mode,
        remaining: CELLS * 8,
        streams: [vec![], vec![]],
        table: spec.cloned().filter(|_| mode == 1),
        ticks: 500_000_000,
        files: BTreeMap::new(),
        left: OUT,
    };
    h.text(&read(src));
    h.text(
        &spec
            .filter(|_| mode != 1)
            .map(|p| read(p))
            .unwrap_or_default(),
    );
    h.text(if mode == 3 {
        b""
    } else {
        include_bytes!("../crates/omega64lang-core/src/execute.rs")
    });
    if mode != 3 {
        h.alloc(vec![]);
        h.alloc(vec![]);
    }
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
