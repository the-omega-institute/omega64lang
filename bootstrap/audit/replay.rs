use super::k5::{self, Trace, Word};
use super::source::{Function, Kind, PRIMITIVES, VALUE_LIMIT};
use super::ARTIFACT_LIMIT;
use std::collections::BTreeMap;

pub const TICK_LIMIT: u64 = 500_000_000;
const CELL_LIMIT: usize = 32_000_000;
const HANDLE_LIMIT: usize = 2_000_000;

type Result<T> = std::result::Result<T, String>;

#[derive(Default)]
pub struct Stats {
    pub instructions: u64,
    pub ticks: u64,
    pub peak_stack: usize,
    pub peak_calls: usize,
    pub peak_cells: usize,
    pub buffers: usize,
    pub charged_cells: usize,
}

pub struct Run {
    pub files: BTreeMap<String, Vec<u8>>,
    pub stats: Stats,
    pub k5: k5::Stats,
}

struct Interpreter<'a> {
    functions: &'a [Function],
    bytes: &'a [u8],
    heap: Vec<Vec<u64>>,
    files: BTreeMap<String, Vec<u8>>,
    live_cells: usize,
    fuel: u64,
    trace: Trace,
    stats: Stats,
}

pub fn replay(functions: &[Function], bytes: &[u8], fuel: u64) -> Result<Run> {
    let mut machine = Interpreter {
        functions,
        bytes,
        heap: vec![Vec::new()],
        files: BTreeMap::new(),
        live_cells: 0,
        fuel,
        trace: Trace::new(),
        stats: Stats::default(),
    };
    machine.allocate(bytes.iter().copied().map(u64::from))?;
    machine.allocate(std::iter::empty())?;
    machine.allocate(std::iter::empty())?;
    machine.tick(3)?;
    let result = machine.function(functions.len() - 1, &[], 1)?;
    if result.value != 0 {
        return Err(format!("main returned {}, expected 0", result.value));
    }
    Ok(Run {
        files: machine.files,
        stats: machine.stats,
        k5: machine.trace.finish()?,
    })
}

impl Interpreter<'_> {
    fn tick(&mut self, count: u64) -> Result<()> {
        self.fuel = self.fuel.checked_sub(count).ok_or("tick limit exceeded")?;
        self.stats.ticks += count;
        Ok(())
    }

    fn charge(&mut self, cells: usize) -> Result<()> {
        let charged = self.stats.charged_cells + cells;
        if charged > CELL_LIMIT {
            return Err("buffer cell limit exceeded".into());
        }
        self.stats.charged_cells = charged;
        self.live_cells += cells;
        self.stats.peak_cells = self.stats.peak_cells.max(self.live_cells);
        Ok(())
    }

    fn allocate(&mut self, cells: impl ExactSizeIterator<Item = u64>) -> Result<Word> {
        self.reserve_buffer(cells.len())?;
        self.heap.push(cells.collect());
        Ok((self.heap.len() as u64 - 1).into())
    }

    fn reserve_buffer(&mut self, cells: usize) -> Result<()> {
        if self.heap.len() > HANDLE_LIMIT {
            return Err("buffer handle limit exceeded".into());
        }
        self.charge(cells)?;
        self.stats.buffers += 1;
        Ok(())
    }

    fn handle(&self, word: u64) -> Result<usize> {
        let index = index(word)?;
        if index == 0 || index >= self.heap.len() {
            return Err(format!("invalid buffer handle {word}"));
        }
        Ok(index)
    }

    fn bytes(&self, handle: u64) -> Result<Vec<u8>> {
        self.heap[self.handle(handle)?]
            .iter()
            .map(|&word| u8::try_from(word).map_err(|_| "non-byte cell in text buffer".into()))
            .collect()
    }

    fn function(&mut self, id: usize, args: &[Word], depth: usize) -> Result<Word> {
        if depth > 128 {
            return Err("call depth exceeds 128".into());
        }
        self.stats.peak_calls = self.stats.peak_calls.max(depth);
        let function = &self.functions[id];
        let mut slots = [Word::default(); 64];
        slots[..args.len()].copy_from_slice(args);
        let mut stack = Vec::new();
        self.tick(args.len() as u64)?;

        let mut pc = 0;
        loop {
            let instruction = &function.code[pc];
            let next = pc + 1;
            self.stats.instructions += 1;
            let position =
                |reason: String| format!("fn {id}, source byte {}: {reason}", instruction.pos);
            pc = match instruction.kind {
                Kind::If(destination) => {
                    self.tick(1).map_err(position)?;
                    if self.trace.condition(pop(&mut stack)?).map_err(position)? {
                        next
                    } else {
                        destination
                    }
                }
                Kind::Break(destination)
                | Kind::Else(destination)
                | Kind::End(Some(destination)) => destination,
                Kind::End(None) => next,
                Kind::Loop => {
                    self.tick(1).map_err(position)?;
                    next
                }
                Kind::Return | Kind::Finish => {
                    if stack.len() != 1 {
                        return Err(position(format!("return stack has {} words", stack.len())));
                    }
                    return pop(&mut stack);
                }
                kind => {
                    self.step(kind, depth, &mut slots, &mut stack)
                        .map_err(position)?;
                    next
                }
            };
            self.stats.peak_stack = self.stats.peak_stack.max(stack.len());
            if stack.len() > VALUE_LIMIT {
                return Err(position("value stack limit exceeded".into()));
            }
        }
    }

    fn step(
        &mut self,
        kind: Kind,
        depth: usize,
        slots: &mut [Word],
        stack: &mut Vec<Word>,
    ) -> Result<()> {
        let output = match kind {
            Kind::Push(word) => Some(word.into()),
            Kind::Get(slot) => Some(slots[slot]),
            Kind::Set(slot) => {
                self.tick(1)?;
                slots[slot] = pop(stack)?;
                None
            }
            Kind::Text { start, end } => {
                Some(self.allocate(self.bytes[start..end].iter().copied().map(u64::from))?)
            }
            Kind::Call(callee) => {
                let count = self.functions[callee].args;
                let base = stack
                    .len()
                    .checked_sub(count)
                    .ok_or("argument stack underflow")?;
                let result = self.function(callee, &stack[base..], depth + 1)?;
                stack.truncate(base);
                stack.push(result);
                None
            }
            Kind::Op(op) => {
                let (_, take, give) = PRIMITIVES[op];
                self.tick(1 + take as u64)?;
                let base = stack
                    .len()
                    .checked_sub(take)
                    .ok_or("operand stack underflow")?;
                let result = self.operation(op, &stack[base..])?;
                stack.truncate(base);
                debug_assert_eq!(usize::from(result.is_some()), give);
                result
            }
            _ => unreachable!("control instructions handled in function"),
        };
        if let Some(word) = output {
            self.tick(1)?;
            stack.push(word);
        }
        Ok(())
    }

    fn operation(&mut self, op: usize, args: &[Word]) -> Result<Option<Word>> {
        let word = |slot: usize| args[slot].value;
        let out = match op {
            0..=11 => self.trace.numeric(op, args[0], args[1])?,
            12 => self.allocate(std::iter::empty())?,
            13 => (self.heap[self.handle(word(0))?].len() as u64).into(),
            14 => (*self.heap[self.handle(word(0))?]
                .get(index(word(1))?)
                .ok_or("invalid get offset")?)
            .into(),
            15 => {
                let buffer = self.handle(word(0))?;
                let cell = self.heap[buffer]
                    .get_mut(index(word(1))?)
                    .ok_or("invalid put offset")?;
                *cell = word(2);
                return Ok(None);
            }
            16 => {
                let buffer = self.handle(word(0))?;
                self.charge(1)?;
                self.heap[buffer].push(word(1));
                return Ok(None);
            }
            17 => {
                let target = self.handle(word(0))?;
                let source = self.handle(word(1))?;
                self.charge(self.heap[source].len())?;
                match target.cmp(&source) {
                    std::cmp::Ordering::Equal => self.heap[target].extend_from_within(..),
                    std::cmp::Ordering::Less => {
                        let (left, right) = self.heap.split_at_mut(source);
                        left[target].extend_from_slice(&right[0]);
                    }
                    std::cmp::Ordering::Greater => {
                        let (left, right) = self.heap.split_at_mut(target);
                        right[0].extend_from_slice(&left[source]);
                    }
                }
                return Ok(None);
            }
            18 => {
                let buffer = self.handle(word(0))?;
                let new = index(word(1))?;
                let old = self.heap[buffer].len();
                if new > old {
                    return Err("cut extends buffer".into());
                }
                self.heap[buffer].truncate(new);
                self.live_cells -= old - new;
                return Ok(None);
            }
            19 => {
                let buffer = self.handle(word(0))?;
                let start = index(word(1))?;
                let count = index(word(2))?;
                let end = start.checked_add(count).ok_or("slice offset overflow")?;
                if end > self.heap[buffer].len() {
                    return Err("slice exceeds buffer".into());
                }
                self.reserve_buffer(count)?;
                let cells = self.heap[buffer][start..end].to_vec();
                self.heap.push(cells);
                (self.heap.len() as u64 - 1).into()
            }
            20 => u64::from(self.heap[self.handle(word(0))?] == self.heap[self.handle(word(1))?])
                .into(),
            21 => {
                let buffer = self.handle(word(0))?;
                let decimal = word(1).to_string();
                self.charge(decimal.len())?;
                self.heap[buffer].extend(decimal.bytes().map(u64::from));
                return Ok(None);
            }
            22 => return Ok(None),
            23 => {
                return Err(format!(
                    "fail: {}",
                    String::from_utf8(self.bytes(word(0))?).map_err(|_| "invalid fail text")?
                ))
            }
            24 => {
                self.save(word(0), word(1))?;
                return Ok(None);
            }
            25 | 26 => self
                .trace
                .raw(op == 26, word(0), args[1], args[2], args[3])?,
            27 => 3.into(),
            _ => return Err(format!("unknown primitive {op}")),
        };
        Ok(Some(out))
    }

    fn save(&mut self, name_handle: u64, data_handle: u64) -> Result<()> {
        let name = match self.bytes(name_handle)?.as_slice() {
            b"program.rs" => "program.rs",
            b"program.nodes" => "program.nodes",
            _ => return Err("unexpected self output name".into()),
        };
        if self.files.contains_key(name) {
            return Err(format!("duplicate self output {name}"));
        }
        let data = self.handle(data_handle)?;
        if self.heap[data].len() > ARTIFACT_LIMIT {
            return Err(format!("{name} exceeds artifact size limit"));
        }
        self.files.insert(name.into(), self.bytes(data_handle)?);
        Ok(())
    }
}

fn index(word: u64) -> Result<usize> {
    usize::try_from(word).map_err(|_| "offset does not fit host index".into())
}

fn pop(stack: &mut Vec<Word>) -> Result<Word> {
    stack.pop().ok_or_else(|| "value stack underflow".into())
}
