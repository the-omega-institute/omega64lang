use super::k5::{self, Trace, Word};
use super::source::{Function, Kind, PRIMITIVES, VALUE_LIMIT};
use super::ARTIFACT_LIMIT;
use omega64lang_core::audit_rules::{call_prefix, charge_used, stack_matches, valid_handle};
use omega64lang_core::charge;
use std::collections::BTreeMap;

pub const TICK_LIMIT: usize = 500_000_000;
const CELL_LIMIT: usize = 32_000_000;
const HANDLE_LIMIT: usize = 2_000_000;

type Result<T> = std::result::Result<T, String>;

#[derive(Default)]
pub struct Stats {
    pub instructions: u64,
    pub ticks: usize,
    pub peak_stack: usize,
    pub peak_combined: usize,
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
    fuel: usize,
    trace: Trace,
    stats: Stats,
}

// verus-boundary f3c1e55c7f225bdbe92c0da4e27748aab1da2d9f1d0625bd91553192adc590fd 将源码字节装入 VM 缓冲区 1，将缓冲区 2 和 3 置空，以 mode=3 解释源码函数图。主函数须返回零且末段核验成功才能交出内存产物与统计。
pub fn replay(functions: &[Function], bytes: &[u8], fuel: usize) -> Result<Run> {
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
    let result = machine.function(functions.len() - 1, &[], 1, 0)?;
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
    // verus-boundary d9a4fdea58bf72a03c9a5b69412b04de32e211d5b9b3f3d012d5ef76f0da1c06 用 Verus 核验的 charge 扣减 VM 剩余 tick 配额，成功后把扣减量写入统计，预算不足时提前返回。
    fn tick(&mut self, count: usize) -> Result<()> {
        self.fuel = charge(self.fuel, count).ok_or("tick limit exceeded")?;
        self.stats.ticks += count;
        Ok(())
    }

    // verus-boundary d3ff62287026146b74e72f4950336c963bd69afbb98e30de93cbc0976aed4208 调用 Verus 核验的累计计费规则执行单元上限，再更新活跃单元和峰值。Rust 负责缓冲区状态和 cut 的活跃减量。
    fn charge(&mut self, cells: usize) -> Result<()> {
        self.stats.charged_cells = charge_used(CELL_LIMIT, self.stats.charged_cells, cells)
            .ok_or("buffer cell limit exceeded")?;
        self.live_cells += cells;
        self.stats.peak_cells = self.stats.peak_cells.max(self.live_cells);
        Ok(())
    }

    // verus-boundary 022043ed33ff4549c4f59db8dfc97310d3c4e78a8dc7e77beee320c8db737453 在句柄与单元配额检查成功后，将确定长度的 VM 单元序列复制到新堆槽并返回其句柄，索引零保留。
    fn allocate(&mut self, cells: impl ExactSizeIterator<Item = u64>) -> Result<Word> {
        self.reserve_buffer(cells.len())?;
        self.heap.push(cells.collect());
        Ok((self.heap.len() as u64 - 1).into())
    }

    // verus-boundary 6fd458e00263b43512b8e2642532edfa3ad75ce177eeb0bd5290b0b0d73087a7 以堆槽数检查下一个缓冲区句柄，调用配额规则计入单元并增加缓冲区计数。
    fn reserve_buffer(&mut self, cells: usize) -> Result<()> {
        if charge(HANDLE_LIMIT, self.heap.len()).is_none() {
            return Err("buffer handle limit exceeded".into());
        }
        self.charge(cells)?;
        self.stats.buffers += 1;
        Ok(())
    }

    // verus-boundary 27a2d3a4228e9a0fa623dfb23400e41d22e835542de64b18a2e599571f780bbe 把 VM 字转换成宿主索引，调用 Verus 核验的句柄规则拒绝零和堆边界以外的索引。
    fn handle(&self, word: u64) -> Result<usize> {
        let index = index(word)?;
        if !valid_handle(index, self.heap.len()) {
            return Err(format!("invalid buffer handle {word}"));
        }
        Ok(index)
    }

    // verus-boundary 7dfc3a6a03075e142d53b591a4b1dfabaa77066052efad22717b68049fd0b59d 将有效 VM 缓冲区的 u64 单元按次序转换成宿主字节，任何超过 255 的单元都会导致转换失败。
    fn bytes(&self, handle: u64) -> Result<Vec<u8>> {
        self.heap[self.handle(handle)?]
            .iter()
            .map(|&word| u8::try_from(word).map_err(|_| "non-byte cell in text buffer".into()))
            .collect()
    }

    // verus-boundary 0b3a9e5db75dec082bcf1bad841cb320b310694e698d8a46b8a5df4ea5390145 按解析所得的指令位置解释函数帧。Rust 负责参数槽、循环回边、break 和返回时的栈状态，字层分支值由 K5 证书对应。
    fn function(&mut self, id: usize, args: &[Word], depth: usize, prefix: usize) -> Result<Word> {
        if depth > 128 {
            return Err("call depth exceeds 128".into());
        }
        self.stats.peak_calls = self.stats.peak_calls.max(depth);
        let function = &self.functions[id];
        let mut slots = [Word::default(); 64];
        slots[..args.len()].copy_from_slice(args);
        let mut stack = Vec::new();
        self.tick(args.len())?;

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
                    if !stack_matches(stack.len(), 1) {
                        return Err(position(format!("return stack has {} words", stack.len())));
                    }
                    return pop(&mut stack);
                }
                kind => {
                    self.step(kind, depth, prefix, &mut slots, &mut stack)
                        .map_err(position)?;
                    next
                }
            };
            self.stats.peak_stack = self.stats.peak_stack.max(stack.len());
            self.stats.peak_combined = self.stats.peak_combined.max(prefix + stack.len());
            if stack.len() > VALUE_LIMIT {
                return Err(position("value stack limit exceeded".into()));
            }
        }
    }

    // verus-boundary 05b8bf98113c917a6c9d30b8703223678c082d97f0653b730959de529994e20d 把取值、赋值、调用、字面量和原语指令分派到解释器状态。用 charge 检查实参或操作数数量，Rust 更新槽位、栈和调用帧。
    fn step(
        &mut self,
        kind: Kind,
        depth: usize,
        prefix: usize,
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
                let child = call_prefix(depth, prefix, stack.len(), count)
                    .ok_or("argument stack or call limit exceeded")?;
                let base = child - prefix;
                let result = self.function(callee, &stack[base..], depth + 1, child)?;
                stack.truncate(base);
                stack.push(result);
                None
            }
            Kind::Op(op) => {
                let (_, take, give) = PRIMITIVES[op];
                self.tick(1 + take)?;
                let base = charge(stack.len(), take).ok_or("operand stack underflow")?;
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

    // verus-boundary d1f983311879c0b7332800793d56280107e64e24f55d045a8084bfff83e3d9e7 按 VM 协议分派栈操作数。K5 路径核验字运算和域内原生调用，Rust 实现缓冲区读写、截断、切片、输出暂存与运行模式。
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

    // verus-boundary eb46a62fda952d66ce2509f1c3ea3eadab433dfe94ed2d646b1cd07ddf5f2f93 将 VM 的文件名和数据缓冲区转换成内存产物。只接收 program.rs 和 program.nodes，每名仅一次，每个最多 16 MiB，数据必须由字节组成。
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

// verus-boundary c797383511da588e644303f2ae47e3802f648c42f67d280c5462b9e59d8bd298 将 VM 的 u64 偏移转换为宿主 usize，超出平台索引宽度时返回错误。
fn index(word: u64) -> Result<usize> {
    usize::try_from(word).map_err(|_| "offset does not fit host index".into())
}

// verus-boundary 1b317e7989486f25138bbacc9eda116176924d78f218c24983e15a96e60dcb0f 从宿主 Vec 取出 VM 顶栈字，将空栈转换为解释器栈下溢错误。
fn pop(stack: &mut Vec<Word>) -> Result<Word> {
    stack.pop().ok_or_else(|| "value stack underflow".into())
}
