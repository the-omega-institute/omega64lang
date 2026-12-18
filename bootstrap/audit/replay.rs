use super::k5::{self, Trace, Word};
use super::source::{Function, Kind, PRIMITIVES, VALUE_LIMIT};
use super::ARTIFACT_LIMIT;
use omega64lang_core::audit_rules::{charge_used, stack_matches, valid_handle};
use omega64lang_core::buffer_rules::{
    append_prefix, cut_cells, room_for_handle, slice_end, MEMORY_BYTES, WORD_BYTES,
};
use omega64lang_core::charge;
use omega64lang_core::control::{
    advance_replay_pc, commit_output, debit_replay_ticks, enter_replay_child,
    has_first_handle_guard, literal, replay_control_step, replay_local, return_word, take_operands,
    Fault, LocalFault, PcMove, ReplayControl, ReplayFrame, ReplayProgress,
};
use std::collections::BTreeMap;

pub const TICK_LIMIT: usize = 500_000_000;
const CELL_LIMIT: usize = MEMORY_BYTES / WORD_BYTES;
const ROOT_FRAME: ReplayFrame = ReplayFrame { pc: 0, depth: 1, base: 0 };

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
    #[cfg(test)]
    pub loop_visits: BTreeMap<usize, usize>,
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

// verus-boundary 98c125fc69f9a3c925d9362726579c69d5a3d885e914ce51923b959c648929f2 将源码字节装入 VM 缓冲区 1，将缓冲区 2 和 3 置空，以 mode=3 解释源码函数图。主函数须返回零且末段核验成功才能交出内存产物与统计。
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
    let mut stack = Vec::new();
    machine.function(functions.len() - 1, &mut [Word::default(); 64], ROOT_FRAME, &mut stack)?;
    let result = return_word(&stack, 0).ok_or("invalid main return stack")?;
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
    // verus-boundary c0fa96291770fc2a9000bc3e04d1efcbd9642e6826889e91e285f66442effb50 将已证燃料扣减结果转换为失败诊断或更新统计。
    fn tick(&mut self, count: usize) -> Result<()> {
        if !debit_replay_ticks(&mut self.fuel, count) {
            return Err("tick limit exceeded".into());
        }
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

    // verus-boundary 4bb889eb3823a746ebb26b0ddeac222aa032c51093a310615570304e6216670b 在句柄与单元配额检查成功后，将确定长度的 VM 单元序列复制到新堆槽并返回其句柄，索引零保留。
    fn allocate(&mut self, cells: impl ExactSizeIterator<Item = u64>) -> Result<Word> {
        self.reserve_buffer(cells.len())?;
        self.heap.push(cells.collect());
        Ok(literal(self.heap.len() as u64 - 1))
    }

    // verus-boundary b3b04fbdabb92b521829f7deda3f37ce66adaf32800026c0b45fe79f6d8ff26c 将宿主堆槽数交给已证句柄上限规则，成功后写入重放单元计费和缓冲区统计。
    fn reserve_buffer(&mut self, cells: usize) -> Result<()> {
        if !room_for_handle(self.heap.len()) {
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

    // verus-boundary dc53ba2a3dd9f216a0a3e6885474f88d2488e222100646d03b67c9fda5fd9b2f 解码已解析的指令，把 K5 跟踪返回的布尔值和宿主效果接到已证的 PC、栈与燃料更新。
    fn function(
        &mut self, id: usize, slots: &mut [Word; 64], mut frame: ReplayFrame,
        stack: &mut Vec<Word>,
    ) -> Result<()> {
        if frame.depth > 128 {
            return Err("call depth exceeds 128".into());
        }
        self.stats.peak_calls = self.stats.peak_calls.max(frame.depth);
        let function = self.functions.get(id).ok_or("invalid function index")?;
        let slots = slots.get_mut(..function.slots).ok_or("invalid local slot")?;
        loop {
            let instruction = function.code.get(frame.pc).ok_or("invalid instruction index")?;
            let local = charge(stack.len(), frame.base).ok_or("invalid active stack frame")?;
            self.stats.instructions += 1;
            let position =
                |reason: String| format!("fn {id}, source byte {}: {reason}", instruction.pos);
            if !stack_matches(local, instruction.depth) {
                return Err(position(format!("expected stack depth {}, got {local}", instruction.depth)));
            }
            let (control, invalid) = match instruction.kind {
                Kind::If(destination) => (ReplayControl::If(destination), "invalid control target"),
                Kind::Break(destination) | Kind::Else(destination) => {
                    (ReplayControl::Move(PcMove::Forward(destination)), "invalid control target")
                }
                Kind::End(Some(destination)) => (
                    ReplayControl::Move(PcMove::Backward(destination)), "invalid control target",
                ),
                Kind::End(None) => (ReplayControl::Move(PcMove::Next), "invalid control target"),
                Kind::Loop => {
                    #[cfg(test)]
                    {
                        *self.stats.loop_visits.entry(instruction.pos).or_default() += 1;
                    }
                    (ReplayControl::Loop, "invalid control target")
                }
                Kind::Return | Kind::Finish => {
                    (ReplayControl::Return, "invalid control target")
                }
                Kind::Call(callee) => {
                    self.call(id, callee, frame, stack, position)?;
                    (ReplayControl::Move(PcMove::Next), "invalid instruction index")
                }
                kind => {
                    self.step(kind, frame.base, slots, stack)
                        .map_err(position)?;
                    (ReplayControl::Move(PcMove::Next), "invalid instruction index")
                }
            };
            let before = self.fuel;
            let result = replay_control_step(stack, &mut frame, function.code.len(), &mut self.fuel, control);
            self.stats.ticks += before - self.fuel;
            match result {
                ReplayProgress::Moved => {}
                ReplayProgress::Condition { target, word } => {
                    let truth = self.trace.condition(word).map_err(position)?;
                    let edge = PcMove::IfFalse { target, truth };
                    if !advance_replay_pc(&mut frame, function.code.len(), edge) {
                        return Err(position(invalid.into()));
                    }
                }
                ReplayProgress::Returned => return Ok(()),
                ReplayProgress::Fuel => return Err(position("tick limit exceeded".into())),
                ReplayProgress::EmptyFrame => return Err(position("operand stack underflow".into())),
                ReplayProgress::InvalidTarget => return Err(position(invalid.into())),
                ReplayProgress::InvalidReturn => {
                    return Err(position(format!("return stack has {local} words")));
                }
            }
            let local = charge(stack.len(), frame.base).ok_or("invalid active stack frame")?;
            self.stats.peak_stack = self.stats.peak_stack.max(local);
            self.stats.peak_combined = self.stats.peak_combined.max(stack.len());
            if local > VALUE_LIMIT {
                return Err(position("value stack limit exceeded".into()));
            }
        }
    }

    // verus-boundary f62cde912f1eaf6d792ac218157ee2c56db9514dbc49c54b5aedc576c82e43d6 将已证子帧进入接到 Rust 调用和错误传播，统计已提交的扣费。
    fn call(
        &mut self, caller: usize, callee: usize, parent: ReplayFrame,
        stack: &mut Vec<Word>, position: impl Fn(String) -> String,
    ) -> Result<()> {
        let count = self.functions.get(callee).ok_or_else(|| position("invalid callee".into()))?.args;
        let mut slots = [Word::default(); 64];
        let before = self.fuel;
        let entry = enter_replay_child(stack, &mut slots, caller, callee, count, parent, &mut self.fuel);
        self.stats.ticks += before - self.fuel;
        let child = entry.map_err(|fault| {
            position(match fault {
                Fault::Fuel => "tick limit exceeded while entering function".into(),
                Fault::Stack => "argument stack or call limit exceeded".into(),
            })
        })?;
        self.function(callee, &mut slots, child, stack)
    }

    // verus-boundary 44e00d6813b12df120016feb3d03517f1e3467ebfa6b7abc49dedcd4fa895eec 按实际顺序分派指令，在两组取参之间检查右句柄。已证规则提交栈与扣费，Rust 和 K5 执行原语。
    fn step(
        &mut self,
        kind: Kind,
        prefix: usize,
        slots: &mut [Word],
        stack: &mut Vec<Word>,
    ) -> Result<()> {
        let output = match kind {
            Kind::Local(op) => {
                let before = self.fuel;
                let status = replay_local(op, stack, slots, prefix, &mut self.fuel);
                self.stats.ticks += before - self.fuel;
                return status.map_err(|fault| match fault {
                    LocalFault::Slot => "invalid local slot",
                    LocalFault::Frame => "invalid active stack frame",
                    LocalFault::Fuel => "tick limit exceeded",
                    LocalFault::Underflow => "value stack underflow",
                    LocalFault::Overflow => "value stack limit exceeded",
                }.into());
            }
            Kind::Text { start, end } => {
                Some(self.allocate(self.bytes[start..end].iter().copied().map(u64::from))?)
            }
            Kind::Op(op) => {
                let &(_, take, give) = PRIMITIVES.get(op).ok_or("unknown primitive")?;
                let mut args = [Word::default(); 4];
                if has_first_handle_guard(op) {
                    self.operands(stack, &mut args, prefix, 1, true)?;
                    let right = args[0];
                    self.handle(right.value)?;
                    self.operands(stack, &mut args, prefix, 1, false)?;
                    args[1] = right;
                } else {
                    self.operands(stack, &mut args, prefix, take, true)?;
                }
                let result = self.operation(op, &args[..take])?;
                debug_assert_eq!(usize::from(result.is_some()), give);
                result
            }
            _ => unreachable!("control instructions handled in function"),
        };
        if output.is_some() {
            let (spent, status) = commit_output(stack, prefix, output, self.fuel);
            self.tick(spent)?;
            status.map_err(|fault| match fault {
                Fault::Fuel => "tick limit exceeded",
                Fault::Stack => "value stack limit exceeded",
            })?;
        }
        Ok(())
    }

    // verus-boundary 926716ff4d41f1d838ab180a45032af8e56be390a2ebe9824727aae4b5ba78b2 用已证取参函数推进共享栈，并把实际扣费和失败原因交给重放统计与诊断。
    fn operands(
        &mut self, stack: &mut Vec<Word>, args: &mut [Word; 4], prefix: usize,
        take: usize, dispatch: bool,
    ) -> Result<()> {
        if prefix > stack.len() {
            return Err("invalid active stack frame".into());
        }
        let (spent, result) =
            take_operands(stack, args, prefix, take, self.fuel, dispatch);
        self.tick(spent)?;
        result.map_err(|fault| match fault {
            Fault::Fuel => "tick limit exceeded".into(),
            Fault::Stack => "operand stack underflow".into(),
        })
    }

    // verus-boundary 0a6ae13ccac55253468cb9fcd5e4da1dfb735ecdc3930c43239feff2db71e1fe 将缓冲原语交给已证句柄、范围、前缀与退款规则。宿主 Vec 完成搬运和存储，K5 核验字运算，输出在宿主内存暂存。
    fn operation(&mut self, op: usize, args: &[Word]) -> Result<Option<Word>> {
        let word = |slot: usize| args[slot].value;
        let out = match op {
            0..=11 => self.trace.numeric(op, args[0], args[1])?,
            12 => self.allocate(std::iter::empty())?,
            13 => literal(self.heap[self.handle(word(0))?].len() as u64),
            14 => literal(*self.heap[self.handle(word(0))?]
                .get(index(word(1))?)
                .ok_or("invalid get offset")?),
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
                let source = self.handle(word(1))?;
                let target = self.handle(word(0))?;
                let requested = self.heap[source].len();
                let copied = append_prefix(CELL_LIMIT - self.stats.charged_cells, requested);
                self.charge(copied)?;
                match target.cmp(&source) {
                    std::cmp::Ordering::Equal => self.heap[target].extend_from_within(..copied),
                    std::cmp::Ordering::Less => {
                        let (left, right) = self.heap.split_at_mut(source);
                        left[target].extend_from_slice(&right[0][..copied]);
                    }
                    std::cmp::Ordering::Greater => {
                        let (left, right) = self.heap.split_at_mut(target);
                        right[0].extend_from_slice(&left[source][..copied]);
                    }
                }
                if copied < requested {
                    return Err("buffer cell limit exceeded".into());
                }
                return Ok(None);
            }
            18 => {
                let buffer = self.handle(word(0))?;
                let new = index(word(1))?;
                let old = self.heap[buffer].len();
                let (removed, _) =
                    cut_cells(3, word(0), old, new).ok_or("cut extends buffer")?;
                self.heap[buffer].truncate(new);
                self.live_cells -= removed;
                return Ok(None);
            }
            19 => {
                let buffer = self.handle(word(0))?;
                let end = slice_end(self.heap[buffer].len(), word(1), word(2))
                    .ok_or("slice exceeds buffer")?;
                let start = word(1) as usize;
                let count = end - start;
                self.reserve_buffer(0)?;
                let copied = append_prefix(CELL_LIMIT - self.stats.charged_cells, count);
                self.charge(copied)?;
                let cells = self.heap[buffer][start..start + copied].to_vec();
                self.heap.push(cells);
                if copied < count {
                    return Err("buffer cell limit exceeded".into());
                }
                literal(self.heap.len() as u64 - 1)
            }
            20 => {
                let right = self.handle(word(1))?;
                let left = self.handle(word(0))?;
                literal(u64::from(self.heap[left] == self.heap[right]))
            }
            21 => {
                let buffer = self.handle(word(0))?;
                let decimal = word(1).to_string();
                let copied = append_prefix(CELL_LIMIT - self.stats.charged_cells, decimal.len());
                self.charge(copied)?;
                self.heap[buffer].extend(decimal.bytes().take(copied).map(u64::from));
                if copied < decimal.len() {
                    return Err("buffer cell limit exceeded".into());
                }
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
            27 => literal(3),
            _ => return Err(format!("unknown primitive {op}")),
        };
        Ok(Some(out))
    }

    // verus-boundary b0ccf559dc42ccc6676b336b09a84702075a1f42c142adf499b551027bf5b934 按数据句柄、文件名、大小及重复名先后核对 self 的两份内存产物，再检查数据字节。
    fn save(&mut self, name_handle: u64, data_handle: u64) -> Result<()> {
        let data = self.handle(data_handle)?;
        let name = match self.bytes(name_handle)?.as_slice() {
            b"program.rs" => "program.rs",
            b"program.nodes" => "program.nodes",
            _ => return Err("unexpected self output name".into()),
        };
        if self.heap[data].len() > ARTIFACT_LIMIT {
            return Err(format!("{name} exceeds artifact size limit"));
        }
        if self.files.contains_key(name) {
            return Err(format!("duplicate self output {name}"));
        }
        self.files.insert(name.into(), self.bytes(data_handle)?);
        Ok(())
    }
}

// verus-boundary c797383511da588e644303f2ae47e3802f648c42f67d280c5462b9e59d8bd298 将 VM 的 u64 偏移转换为宿主 usize，超出平台索引宽度时返回错误。
fn index(word: u64) -> Result<usize> {
    usize::try_from(word).map_err(|_| "offset does not fit host index".into())
}

#[cfg(test)]
mod buffer_regressions {
    use super::*;
    use omega64lang_core::control::Local;

    fn machine(fuel: usize, free: usize) -> Interpreter<'static> {
        let heap = vec![vec![], vec![65, 66], vec![90]];
        Interpreter {
            functions: &[],
            bytes: &[],
            heap,
            files: BTreeMap::new(),
            live_cells: 3,
            fuel,
            trace: Trace::new(),
            stats: Stats {
                buffers: 2,
                peak_cells: 3,
                charged_cells: CELL_LIMIT - free,
                ..Stats::default()
            },
        }
    }

    #[test]
    fn local_load_and_store_preserve_the_exact_k5_word() {
        let mut vm = machine(3, 5);
        let a = Word { value: u64::MAX, origin: Some((1, 7)) };
        let b = Word { value: u64::MAX, origin: Some((1, 8)) };
        let mut slots = [a; 64];
        let mut stack = vec![a, b];
        for op in [Local::Set(63), Local::Get(63), Local::Push(u64::MAX)] {
            vm.step(Kind::Local(op), 1, &mut slots, &mut stack).unwrap();
        }
        assert_eq!((vm.fuel, vm.stats.ticks), (0, 3));
        assert_eq!(&slots[..63], &[a; 63]);
        assert_eq!(slots[63], b);
        assert_eq!(stack, [a, b, literal(u64::MAX)]);
    }

    #[test]
    fn local_full_stack_checks_fuel_before_capacity() {
        for op in [Local::Get(0), Local::Push(7)] {
            for (fuel, reason) in [(0, "tick limit exceeded"), (1, "value stack limit exceeded")] {
                let mut vm = machine(fuel, 5);
                let mut stack = vec![literal(99); 16384];
                let mut slots = [literal(7)];
                assert_eq!(vm.step(Kind::Local(op), 0, &mut slots, &mut stack).unwrap_err(), reason);
                assert_eq!((vm.fuel, vm.stats.ticks, slots[0].value), (0, fuel, 7));
                assert_eq!(stack, vec![literal(99); 16384]);
            }
        }
    }

    #[test]
    fn invalid_local_slots_never_debit_or_touch_the_frame() {
        for op in [Kind::Local(Local::Get(1)), Kind::Local(Local::Set(1)), Kind::Local(Local::Get(usize::MAX)), Kind::Local(Local::Set(usize::MAX))] {
            let mut vm = machine(1, 5);
            let mut slots = [literal(7)];
            let mut stack = vec![literal(99), literal(8)];
            assert_eq!(vm.step(op, 1, &mut slots, &mut stack).unwrap_err(), "invalid local slot");
            assert_eq!((vm.fuel, vm.stats.ticks, slots[0].value), (1, 0, 7));
            assert_eq!(stack.iter().map(|w| w.value).collect::<Vec<_>>(), [99, 8]);
        }
    }

    #[test]
    fn local_write_never_borrows_a_suspended_word() {
        for (fuel, reason) in [(0, "tick limit exceeded"), (1, "value stack underflow")] {
            let mut vm = machine(fuel, 5);
            let mut stack = vec![literal(99)];
            let mut slots = [literal(7)];
            assert_eq!(vm.step(Kind::Local(Local::Set(0)), 1, &mut slots, &mut stack).unwrap_err(), reason);
            assert_eq!((vm.fuel, vm.stats.ticks, slots[0].value), (0, fuel, 7));
            assert_eq!((stack.len(), stack[0].value), (1, 99));
        }
    }

    #[test]
    fn right_handle_fault_precedes_the_next_pop_and_its_fuel() {
        for op in [17, 20, 24] {
            let mut vm = machine(2, 5);
            let mut stack = vec![literal(99), literal(1), literal(0)];
            let error = vm.step(Kind::Op(op), 1, &mut [], &mut stack).unwrap_err();
            assert_eq!(error, "invalid buffer handle 0", "op {op}");
            assert_eq!(vm.fuel, 0, "op {op}");
            assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [99, 1]);
        }
    }

    #[test]
    fn valid_right_handle_allows_a_later_fuel_fault() {
        for op in [17, 20, 24] {
            let mut vm = machine(2, 5);
            let mut stack = vec![literal(99), literal(0), literal(1)];
            let error = vm.step(Kind::Op(op), 1, &mut [], &mut stack).unwrap_err();
            assert_eq!(error, "tick limit exceeded", "op {op}");
            assert_eq!(vm.fuel, 0, "op {op}");
            assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [99, 0]);
        }
    }

    #[test]
    fn raw_operand_fuel_fault_commits_both_paid_pops() {
        for op in [25, 26] {
            let mut vm = machine(3, 5);
            let mut stack = vec![literal(99), literal(1), literal(2), literal(3), literal(4)];
            let error = vm.step(Kind::Op(op), 1, &mut [], &mut stack).unwrap_err();
            assert_eq!(error, "tick limit exceeded", "op {op}");
            assert_eq!(vm.fuel, 0, "op {op}");
            assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [99, 1, 2]);
        }
    }
    #[test]
    fn buffer_replay_commits_the_native_quota_prefix() {
        let mut cat = machine(10, 1);
        assert!(cat.operation(17, &[literal(1), literal(1)]).is_err());
        assert_eq!(cat.heap[1], [65, 66, 65]);
        assert_eq!(cat.heap[2], [90]);
        assert_eq!(cat.live_cells, 4);
        assert_eq!(cat.stats.charged_cells, CELL_LIMIT);

        let mut slice = machine(10, 1);
        assert!(slice.operation(19, &[literal(1), literal(0), literal(2)]).is_err());
        assert_eq!(slice.heap, [vec![], vec![65, 66], vec![90], vec![65]]);
        assert_eq!(slice.stats.buffers, 3);

        let mut num = machine(10, 1);
        assert!(num.operation(21, &[literal(2), literal(123)]).is_err());
        assert_eq!(num.heap[2], [90, 49]);
    }

    #[test]
    fn buffer_replay_reports_right_handle_first_and_fuel_in_pop_order() {
        let mut vm = machine(2, 1);
        for op in [17, 20] {
            assert_eq!(
                vm.operation(op, &[literal(90), literal(91)]).err().unwrap(),
                "invalid buffer handle 91"
            );
        }
        let mut stack = vec![literal(1)];
        let err = vm.step(Kind::Op(17), 0, &mut [], &mut stack).unwrap_err();
        assert_eq!(err, "tick limit exceeded");
        assert_eq!(vm.fuel, 0);
        assert!(stack.is_empty());

        let mut vm = machine(3, 1);
        let mut stack = vec![literal(1)];
        let err = vm.step(Kind::Op(17), 0, &mut [], &mut stack).unwrap_err();
        assert_eq!(err, "operand stack underflow");
        assert_eq!(vm.fuel, 0);
        assert!(stack.is_empty());
    }

    #[test]
    fn buffer_replay_range_and_return_tick_fail_in_order() {
        let mut vm = machine(4, 1);
        let mut stack = vec![literal(1), literal(1), literal(1)];
        let err = vm.step(Kind::Op(19), 0, &mut [], &mut stack).unwrap_err();
        assert_eq!(err, "tick limit exceeded");
        assert!(stack.is_empty());
        assert_eq!(vm.heap[3], [66]);
        let error = vm.operation(19, &[literal(1), literal(u64::MAX), literal(2)]).err().unwrap();
        assert_eq!(error, "slice exceeds buffer");
        assert_eq!(vm.heap.len(), 4);
    }
}

#[cfg(test)]
mod call_regressions {
    use super::*;
    use crate::source::{self, Function};

    fn interpreter(functions: &[Function], fuel: usize) -> Interpreter<'_> {
        Interpreter {
            functions,
            bytes: b"",
            heap: vec![vec![]],
            files: BTreeMap::new(),
            live_cells: 0,
            fuel,
            trace: Trace::new(),
            stats: Stats::default(),
        }
    }

    #[test]
    fn call_failure_keeps_the_effect_of_arguments_already_popped() {
        let src = b"fn child left right | : left ; fn main | : 0 ;";
        let functions = source::parse(src).unwrap();
        let mut vm = interpreter(&functions, 1);
        let mut stack = vec![literal(99), literal(41), literal(42)];
        let fail = vm.call(1, 0, ROOT_FRAME, &mut stack, |reason| reason);
        assert!(fail.unwrap_err().contains("tick limit"));
        assert_eq!(vm.fuel, 0);
        assert_eq!(stack.iter().map(|value| value.value).collect::<Vec<_>>(), [99, 41]);
    }

    #[test]
    fn callee_failure_never_synthesizes_a_return_word() {
        let src = b"fn child arg | : 1 0 div ; fn main | : 0 ;";
        let functions = source::parse(src).unwrap();
        let mut vm = interpreter(&functions, 50);
        let mut stack = vec![literal(99), literal(42)];
        let fail = vm.call(1, 0, ROOT_FRAME, &mut stack, |reason| reason);
        assert!(fail.unwrap_err().contains("division by zero"));
        assert_eq!(stack.iter().map(|value| value.value).collect::<Vec<_>>(), [99]);
    }

    #[test]
    fn call_preserves_the_caller_prefix_and_returns_the_second_argument() {
        let src = b"fn child left right | : right return left ; fn main | : 0 ;";
        let functions = source::parse(src).unwrap();
        let mut vm = interpreter(&functions, 3);
        let mut stack = vec![literal(99), literal(41), literal(42)];
        vm.call(1, 0, ROOT_FRAME, &mut stack, |reason| reason).unwrap();
        assert_eq!(vm.fuel, 0);
        assert_eq!(stack.iter().map(|value| value.value).collect::<Vec<_>>(), [99, 42]);

        let mut vm = interpreter(&functions, 3);
        let mut stack = vec![literal(41)];
        let fail = vm.call(1, 0, ROOT_FRAME, &mut stack, |reason| reason);
        assert!(fail.unwrap_err().contains("argument stack or call limit"));
        assert_eq!(vm.fuel, 3);
        assert_eq!(stack.len(), 1);
        assert_eq!(stack[0].value, 41);
    }

    #[test]
    fn nested_failure_keeps_the_original_instruction_error() {
        let src = b"fn leaf | : 66 1 0 div plus ; fn middle | : 77 leaf plus ; fn main | : 55 middle plus ;";
        let functions = source::parse(src).unwrap();
        let mut vm = interpreter(&functions, 150);
        let mut stack = Vec::new();
        let failure = vm.function(2, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(failure, format!("fn 0, source byte {}: division by zero",
            src.windows(3).position(|w| w == b"div").unwrap()));
        assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [55, 77, 66]);
        assert_eq!(replay(&functions, src, 150).err().unwrap(), failure);
    }

    #[test]
    fn nested_returns_merge_at_the_maximum_call_depth() {
        use std::fmt::Write;

        let mut src = String::from("fn f0 | : 1 ;\n");
        for id in 1..127 {
            writeln!(src, "fn f{id} | : 1 f{} plus ;", id - 1).unwrap();
        }
        src.push_str("fn main | : 1 f126 plus ;");
        let functions = source::parse(src.as_bytes()).unwrap();
        let mut vm = interpreter(&functions, 10_000);
        let mut stack = Vec::new();
        vm.function(127, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap();
        assert_eq!(stack.len(), 1);
        assert_eq!(stack[0].value, 128);
        assert_eq!(vm.stats.peak_calls, 128);
        assert_eq!(vm.stats.peak_combined, 128);
    }

    #[test]
    fn nested_numeric_fuel_failure_keeps_the_paid_operand_pop() {
        let src = b"fn leaf | : 66 1 0 div plus ; fn middle | : 77 leaf plus ; fn main | : 55 middle plus ;";
        let functions = source::parse(src).unwrap();
        let mut vm = interpreter(&functions, 7);
        let mut stack = Vec::new();
        let failure = vm.function(2, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(failure, "fn 0, source byte 19: tick limit exceeded");
        assert_eq!(vm.fuel, 0);
        assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [55, 77, 66, 1]);
    }

    #[test]
    fn local_slot_is_bounded_by_declaration_not_physical_storage() {
        use omega64lang_core::control::Local;
        let mut functions = source::parse(b"fn main | x : x ;").unwrap();
        assert_eq!(functions[0].slots, 1);
        functions[0].code[0].kind = Kind::Local(Local::Get(1));
        let mut vm = interpreter(&functions, 1);
        let mut stack = Vec::new();
        let error = vm.function(0, &mut [literal(42); 64], ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(error, "fn 0, source byte 14: invalid local slot");
        assert_eq!((vm.fuel, vm.stats.ticks, stack.len()), (1, 0, 0));
    }

    #[test]
    fn invalid_fallthrough_is_reported_at_the_step_that_owns_it() {
        let mut functions = source::parse(b"fn main | : 42 ;").unwrap();
        let function = &mut functions[0];
        function.code.pop();
        let pos = function.code[0].pos;
        let mut vm = interpreter(&functions, 1);
        let mut stack = Vec::new();
        let error = vm.function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(error, format!("fn 0, source byte {pos}: invalid instruction index"));
        assert_eq!(vm.fuel, 0);
        assert_eq!(stack.len(), 1);
        assert_eq!(stack[0].value, 42);
    }

    #[test]
    fn in_range_branch_cannot_skip_a_local_operand() {
        let mut functions = source::parse(b"fn main | x : 0 if 42 >x end 0 ;").unwrap();
        let code = &mut functions[0].code;
        code[1].kind = Kind::If(3);
        let pos = code[3].pos;
        let mut vm = interpreter(&functions, 3);
        let mut stack = vec![literal(99)];
        let frame = ReplayFrame { pc: 0, depth: 2, base: 1 };
        let error = vm.function(0, &mut [Word::default(); 64], frame, &mut stack).unwrap_err();
        assert_eq!(error, format!("fn 0, source byte {pos}: expected stack depth 1, got 0"));
        assert_eq!((vm.fuel, vm.stats.ticks), (1, 2));
        assert_eq!(stack, [literal(99)]);
    }

    #[test]
    fn a_forged_branch_keeps_the_paid_pop_and_ancestor_prefix() {
        let mut functions = source::parse(b"fn main | : 1 if end 0 ;").unwrap();
        let branch = &mut functions[0].code[1];
        let pos = branch.pos;
        branch.kind = Kind::If(usize::MAX);
        let mut vm = interpreter(&functions, 2);
        let mut stack = vec![literal(99)];
        let frame = ReplayFrame { pc: 0, depth: 2, base: 1 };
        let error = vm.function(0, &mut [Word::default(); 64], frame, &mut stack).unwrap_err();
        assert_eq!(error, format!("fn 0, source byte {pos}: invalid control target"));
        assert_eq!(vm.fuel, 0);
        assert_eq!(vm.stats.ticks, 2);
        assert_eq!(vm.stats.instructions, 2);
        assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [99]);
    }
}
