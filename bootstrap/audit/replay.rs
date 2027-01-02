use super::k5::{self, TraceMeter, Word};
#[cfg(test)]
use super::k5::Trace;
use super::source::{Function, Instruction, Kind};
#[cfg(test)]
use super::source::{PRIMITIVES, VALUE_LIMIT};
use omega64lang_core::audit_rules::valid_handle;
#[cfg(test)]
use omega64lang_core::audit_rules::stack_matches;
use omega64lang_core::buffer_rules::{HeapFault, ReplayHeap};
#[cfg(test)]
use omega64lang_core::buffer_rules::empty_replay_heap;
#[cfg(test)]
use omega64lang_core::charge;
#[cfg(test)]
use omega64lang_core::control::{literal, ReplayFrame};
use omega64lang_core::control::{Fault, LocalFault, ReplayProgress};
use omega64lang_core::front_guard::{DriveFault, ReplayObserver};
#[cfg(test)]
use omega64lang_core::front_guard::drive_replay;
#[cfg(test)]
use omega64lang_core::procedure::{begin_replay, data_step, enter_function, fetch_instruction, REPLAY_MODE};
#[cfg(test)]
use omega64lang_core::front_guard::enter_call;
#[cfg(test)]
use omega64lang_core::procedure::ReplayOutputs;
use omega64lang_core::procedure::{
    BufferFault, DataFault, DispatchStatus, FetchFault, Operation, SaveFault, StartFault,
};
#[cfg(test)]
use std::collections::BTreeMap;

pub const TICK_LIMIT: usize = 500_000_000;
#[cfg(test)]
const ROOT_FRAME: ReplayFrame = ReplayFrame { pc: 0, depth: 1, base: 0 };

type Result<T> = std::result::Result<T, String>;

#[cfg(test)]
struct ParseArgs {
    table: u64,
    line: u64,
    words: usize,
    edits: usize,
    depth: usize,
}

#[cfg(test)]
struct ParseVisit {
    depth: usize,
    pc: usize,
    height: usize,
    edits: usize,
    slots: [u64;24],
}

#[cfg(test)]
struct ParseStacks {
    row: usize,
    number: usize,
    digit: usize,
    digits: Vec<(usize, u64)>,
    inputs: Vec<(usize, Vec<u8>, [u64; 3])>,
    accumulator: Vec<(usize, [u64; 3], Vec<u64>)>,
    records: Vec<(usize, Vec<Word>)>,
    operands: Vec<(usize, Word)>,
}

#[cfg(test)]
struct RustRowVisit {
    step: usize,
    slots: [Word; 7],
    stack: Vec<Word>,
    body: Vec<u8>,
}

#[cfg(test)]
struct SelectorTrace {
    parent: usize,
    parent_frame_start: usize,
    cuts: Vec<usize>,
    steps: Vec<SelectorStep>,
}

#[cfg(test)]
struct SelectorStep {
    id: usize,
    frame_start: usize,
    frame: ReplayFrame,
    ticks: usize,
    stack_len: usize,
    cut: Option<SelectorCut>,
    after: Option<SelectorAfter>,
}

#[cfg(test)]
struct SelectorCut {
    table: Word,
    at: Word,
    row: Word,
    op: Word,
    stack: Vec<Word>,
}

#[cfg(test)]
#[derive(Clone, Copy)]
struct SelectorAfter {
    next: Option<usize>,
    ticks: usize,
    end: usize,
}

#[cfg(test)]
impl SelectorTrace {
    fn start(
        &mut self, id: usize, frame_start: usize, frame: ReplayFrame, ticks: usize,
        slots: &[Word], stack: &[Word],
    ) -> usize {
        let cut = (frame_start == self.parent_frame_start && id == self.parent && self.cuts.contains(&frame.pc))
            .then(|| SelectorCut {
                table: slots[0], at: slots[5], row: slots[6], op: slots[7], stack: stack.to_vec(),
            });
        let index = self.steps.len();
        self.steps.push(SelectorStep {
            id, frame_start, frame, ticks, stack_len: stack.len(), cut, after: None,
        });
        index
    }

    fn complete(&mut self, step: usize, next: Option<usize>, ticks: usize) {
        self.steps[step].after = Some(SelectorAfter { next, ticks, end: self.steps.len() });
    }
}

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
    #[cfg(test)]
    watch_row: Option<usize>,
    #[cfg(test)]
    watch_parse: Option<usize>,
    #[cfg(test)]
    host_mode: Option<u64>,
    #[cfg(test)]
    parse_start: Option<(usize, Word, Word)>,
    #[cfg(test)]
    physical: Vec<(usize,u64,u64,Option<usize>)>,
    #[cfg(test)]
    parse_args: Vec<ParseArgs>,
    #[cfg(test)]
    fields: Option<(u64, usize)>,
    #[cfg(test)]
    columns: Option<(u64, usize)>,
    #[cfg(test)]
    column_pushes: Vec<u64>,
    #[cfg(test)]
    parse_table: Option<u64>,
    #[cfg(test)]
    parse_edits: Vec<omega64lang_core::front_guard::RowEdit>,
    #[cfg(test)]
    parse_visits: Vec<ParseVisit>,
    #[cfg(test)]
    parse_stacks: Option<ParseStacks>,
    #[cfg(test)]
    watched_rows: usize,
    #[cfg(test)]
    selector: Option<SelectorTrace>,
    #[cfg(test)]
    watch_rust_row: Option<(usize, usize)>,
    #[cfg(test)]
    rust_row_visits: Vec<RustRowVisit>,
}

pub struct Run {
    #[cfg(test)]
    pub files: ReplayOutputs,
    pub stats: Stats,
    pub k5: k5::Stats,
}

#[derive(Default)]
struct RunObserver {
    stats: Stats,
    trace: TraceMeter,
}

impl ReplayObserver for RunObserver {
    // verus-boundary 35c48708d19662639319c6b0cbae80fd95c4dea2d8df803b3bace43b69427516 将成功取指通知转成宿主指令统计和封段计时。
    #[inline]
    fn instruction(&mut self, ins: &Instruction, depth: usize, rows: usize) {
        self.stats.instruction(ins, depth);
        self.trace.instruction(ins.kind, rows);
    }

    // verus-boundary 9bf186b756f66b2adece18abd24b8c9a503b609dc6bedcf894b8859a88bba625 将 core 数据收据与实际段号转交宿主计量。
    #[inline]
    fn data(&mut self, op: &Operation, ordinal: usize) {
        self.trace.data(op, ordinal);
    }

    // verus-boundary 04e73a8df5bf2cb1bb77f4c3629ccabbc79c688fbd30ec2799e266a09017190a 将 core 控制收据与实际段号转交宿主计量。
    #[inline]
    fn control(&mut self, status: &DispatchStatus, ordinal: usize) {
        self.trace.control(status, ordinal);
    }

    // verus-boundary 228caee488bc95db09bdc835e53e974be22cf4ac2b460c88573819aa151d7bf0 将已发生的步进所报告的栈高计入宿主峰值。
    #[inline]
    fn moved(&mut self, local: usize, combined: usize) {
        self.stats.moved(local, combined);
    }

    // verus-boundary 6592ce3760b71ba0bd5fdbeed77e606119981176ed2bf18df505f6541dcff049 将 core 的收尾通知转成宿主末段计时。
    fn finishing(&mut self) {
        self.trace.finishing();
    }
}

impl Stats {
    // verus-boundary 1d0c0ad1be1d2611c11b31ac2eb1a1e7fd4dbe8d2c881f847aa5aed9e4dcfc95 统计取指次数与调用深度峰值。测试计量按所取循环指令的实际源码位置记次。
    #[inline]
    fn instruction(&mut self, _ins: &Instruction, depth: usize) {
        #[cfg(test)]
        if let Kind::Loop = _ins.kind {
            *self.loop_visits.entry(_ins.pos).or_default() += 1;
        }
        self.instructions += 1;
        self.peak_calls = self.peak_calls.max(depth);
    }

    // verus-boundary 61d2c62897613b7cc1ba8b64cfb3fce9145f8af5d96a04b4820dc63f83324fa3 累计审计报告中的本帧与物理栈高峰值。
    #[inline]
    fn moved(&mut self, local: usize, combined: usize) {
        self.peak_stack = self.peak_stack.max(local);
        self.peak_combined = self.peak_combined.max(combined);
    }

    // verus-boundary 280823aea05caf78f820973c58232b8a4653efd5f6d9af8a079037ff5197666d 翻译取指原始错误并计入已经到达的深度错误。
    fn fetch_error(&mut self, id: usize, fault: FetchFault) -> String {
        match fault {
            FetchFault::Index => "invalid instruction index".into(),
            FetchFault::Frame => "invalid active stack frame".into(),
            FetchFault::Depth { pos, expected, actual } => {
                self.instructions += 1;
                at_instruction(id, pos, format!("expected stack depth {expected}, got {actual}"))
            }
        }
    }
}

#[cfg(test)]
struct Interpreter<'a> {
    functions: &'a [Function],
    bytes: &'a [u8],
    heap: ReplayHeap,
    files: ReplayOutputs,
    fuel: usize,
    trace: Trace,
    stats: Stats,
}

// verus-boundary 2cb935b8f000917670d08841540850cb011ca8a674ad49703e838b7f64b47ceb 格式化控制图、初始堆和启动燃料诊断。
fn start_error(e: StartFault) -> String {
    match e {
        StartFault::Control(id, pc) => format!("fn {id}, instruction {pc}: invalid control graph"),
        StartFault::Heap(fault) => heap_error(fault),
        StartFault::Fuel => "tick limit exceeded".into(),
    }
}

#[cfg(test)]
pub fn replay(functions: &[Function], bytes: &[u8], fuel: usize) -> Result<Run> {
    let mut root = begin_replay(functions, bytes, fuel).map_err(start_error)?;
    let mut observe = RunObserver::default();
    let seal = drive_replay(functions, bytes, fuel, &mut root, &mut observe)
        .map_err(|fault| drive_error(fault, &root.heap, root.segment.ordinal(), &mut observe.stats))?;
    Ok(report(root, seal, fuel, observe))
}

// verus-boundary 090bc2af83fbd563ab39e265228a63b9f9c78c8a4e9b2141dd088ba410b46a1f 传入原宿主投影并消费同次联合审计，按原优先次序报告核心、宿主和 run 末段拒绝。
pub(super) fn audit(functions: &[Function], bytes: &[u8], rust: &[u8], split: usize, nodes: &[u8])
    -> Result<Run>
{
    use omega64lang_core::procedure_render::{self, AuditError, RuntimeAuditError};
    let mut observe = RunObserver::default();
    let error = match procedure_render::audit_with_runtime_projections(
        functions, bytes, super::ARTIFACT_LIMIT, rust, split, nodes, TICK_LIMIT, &mut observe,
        super::read_runtime_reference, super::approve_runtime_methods,
        super::project_startup, super::project_runtime_run,
    ) {
        Ok((root, seal)) => return Ok(report(root, seal, TICK_LIMIT, observe)),
        Err(RuntimeAuditError::Runtime(e)) => {
            return Err(super::runtime_preparation_error(&rust[..split], e));
        },
        Err(RuntimeAuditError::Run(run, first)) => {
            return Err(super::runtime_run_error(&rust[..split], &run, first));
        },
        Err(RuntimeAuditError::Core(e)) => e,
    };
    match error {
        AuditError::Marker => Err("program.rs: invalid user function offset".into()),
        AuditError::Binding(e) => Err(super::binding_error(e, &rust[split..], nodes)),
        AuditError::Start(e) => Err(start_error(e)),
        AuditError::Drive(fault, heap, ordinal, _) =>
            Err(drive_error(fault, &heap, ordinal, &mut observe.stats)),
        AuditError::Files(files) => {
            for (name, actual, saved) in [
                ("program.rs", rust, &files.rust),
                ("program.nodes", nodes, &files.nodes),
            ] {
                let replayed = saved.as_deref().ok_or_else(|| format!("replay did not save {name}"))?;
                super::compare(&format!("replay -> {name}"), replayed, actual)?;
            }
            Err("replay rejected saved files".into())
        }
    }
}

// verus-boundary 737dd28b3d2452760f809abf6036a98c5d443d09944ad426b63308b8d4bcf0a1 从重放的最终段、堆及剩余燃料汇总宿主统计。仅测试返回重放保存的文件。
fn report(root: omega64lang_core::procedure::ReplayStart,
    seal: Option<omega64lang_core::scalar_closure::Seal>, fuel: usize, mut observe: RunObserver) -> Run
{
    let k5 = observe.trace.finish(seal, root.segment.ordinal());
    let (_, peak, charged) = root.heap.counters();
    observe.stats.ticks = fuel - root.fuel;
    observe.stats.peak_cells = peak;
    observe.stats.charged_cells = charged;
    observe.stats.buffers = root.heap.buffers().len() - 1;
    Run {
        #[cfg(test)]
        files: root.files,
        stats: observe.stats,
        k5,
    }
}

// verus-boundary a94f94c1f8e8646c2645fae1c67ed70335dd008181814b53afddff7a89a7fc94 用故障位置、实际堆与段号翻译 core 驱动的首错。
fn drive_error(fault: DriveFault, heap: &ReplayHeap, ordinal: usize, stats: &mut Stats) -> String {
    match fault {
        DriveFault::Fetch(id, fault) => stats.fetch_error(id, fault),
        DriveFault::Enter(id, pos, fault) => at_instruction(id, pos, enter_error(fault)),
        DriveFault::Data(id, pos, op) => {
            let error = operation_status(op, heap, ordinal).unwrap_err();
            at_instruction(id, pos, error)
        }
        DriveFault::Control(id, pos, kind, local, result) => {
            let error = result.map_err(|e| k5::diagnostic(e, ordinal))
                .and_then(|progress| returned(progress, kind, local)).unwrap_err();
            at_instruction(id, pos, error)
        }
        DriveFault::Limit(id, pos) => at_instruction(id, pos, "value stack limit exceeded".into()),
        DriveFault::Finish(fault) => k5::finish_error(fault, ordinal),
    }
}

// verus-boundary 3cf384c0224a0628f4f7168edf84a6c8fe76088f7077c5d4c673f528895edb7c 将函数号、源字节偏移和错误文本拼成宿主诊断。
fn at_instruction(id: usize, pos: usize, reason: String) -> String {
    format!("fn {id}, source byte {pos}: {reason}")
}

// verus-boundary 1c515b7ed0939b030fdcc074a3d8b9172a097469bf39ebe067edf6d9c7478c8f 翻译调用入口的索引、燃料与栈错误。
fn enter_error(fault: Option<Fault>) -> String {
    match fault {
        None => "invalid callee",
        Some(Fault::Fuel) => "tick limit exceeded while entering function",
        Some(Fault::Stack) => "argument stack or call limit exceeded",
    }.into()
}

// verus-boundary b40b6424af49585a85d032aa443212843f00e62cd23e51a6893902a4f153e86c 将 core 的控制进度转换为宿主诊断或返回状态。
fn returned(progress: ReplayProgress<Word>, kind: Kind, local: usize) -> Result<bool> {
    let reason = match progress {
        ReplayProgress::Moved => return Ok(false),
        ReplayProgress::Returned => return Ok(true),
        ReplayProgress::Condition { .. } => "unfinished condition",
        ReplayProgress::Fuel => "tick limit exceeded",
        ReplayProgress::EmptyFrame => "operand stack underflow",
        ReplayProgress::InvalidTarget => match kind {
            Kind::Local(_) | Kind::Text { .. } | Kind::Op(_) | Kind::Call(_) => "invalid instruction index",
            _ => "invalid control target",
        },
        ReplayProgress::InvalidReturn => return Err(format!("return stack has {local} words")),
    };
    Err(reason.into())
}

#[cfg(test)]
impl Interpreter<'_> {
    fn allocate(&mut self, bytes: &[u8]) -> Result<Word> {
        self.heap.allocate(bytes).map(|index| literal(index as u64)).map_err(heap_error)
    }

    fn bytes(&self, handle: u64) -> Result<Vec<u8>> {
        buffer_bytes(&self.heap, handle)
    }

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
        let frame_start = self.stats.selector.as_ref().map(|trace| trace.steps.len());
        let row_body = self.stats.watch_rust_row.filter(|&(row, _)| row == id);
        loop {
            let (instruction, local) = fetch_instruction(&function.code, frame, stack.len())
                .map_err(|fault| self.stats.fetch_error(id, fault))?;
            self.stats.instruction(&instruction, frame.depth);
            let position = |reason| at_instruction(id, instruction.pos, reason);
            let observed = frame_start.zip(self.stats.selector.as_mut()).map(|(start, trace)| {
                trace.start(id, start, frame, self.stats.ticks, slots, stack)
            });
            if let (Some(step), Some(watch)) = (observed, &mut self.stats.parse_stacks) {
                if id == watch.number && frame.pc == 0 {
                    let token = buffer_bytes(&self.heap, slots[0].value).unwrap();
                    watch.inputs.push((step, token, [0, 1, 2].map(|i| slots[i].value)));
                }
                if id == watch.digit && frame.pc == 0 {
                    watch.digits.push((step, slots[0].value));
                }
                if id == watch.number && matches!(frame.pc, 22 | 41) {
                    watch.digits.push((step, slots[5].value));
                }
                if id == watch.number && matches!(frame.pc, 9..=15 | 17..=21 | 41..=53) {
                    let words = stack[frame.base..].iter().map(|w| w.value).collect();
                    watch.accumulator.push((step, [0, 1, 4].map(|i| slots[i].value), words));
                }
                if id == watch.row {
                    match frame.pc {
                        103 => watch.operands.push((step, *stack.last().unwrap())),
                        154 => watch.operands.push((step, slots[16])),
                        231 | 232 | 248 | 249 => watch.records.push((step, stack.to_vec())),
                        _ => {}
                    }
                }
            }
            if let (Some((_, start)), Some(step)) = (row_body, observed) {
                if matches!(frame.pc, 0 | 4..=6 | 32 | 52 | 53 | 59 | 61 | 62 | 64) {
                    // Copy only the row text after the shared runtime and entry point.
                    let suffix = &self.heap.buffers()[slots[0].value as usize][start..];
                    self.stats.rust_row_visits.push(RustRowVisit {
                        step, slots: slots.try_into().unwrap(), stack: stack.to_vec(),
                        body: suffix.iter().map(|&b| u8::try_from(b).unwrap()).collect(),
                    });
                }
            }
            if self.stats.watch_parse == Some(id) && frame.pc == 0 {
                self.stats.parse_start = Some((self.stats.ticks, slots[0], slots[1]));
            }
            if self.stats.watch_parse == Some(id) && matches!(frame.pc,4 | 13 | 26 | 30 | 38 | 43) {
                let fields = (frame.pc == 26).then(|| {
                    let table = stack.last().unwrap().value;
                    self.heap.buffers()[table as usize].len()
                });
                self.stats.physical.push((frame.pc,slots[4].value,slots[3].value,fields));
            }
            if self.stats.watch_parse == Some(id) && frame.pc == 30 {
                let table = slots[2].value;
                self.stats.parse_args.push(ParseArgs {
                    table, line: slots[4].value, words: self.heap.buffers()[table as usize].len(),
                    edits: self.stats.parse_edits.len(), depth: frame.depth,
                });
            }
            if self.stats.watch_row == Some(id) && self.stats.parse_table.is_some()
                && matches!(frame.pc,30 | 154 | 228) {
                self.stats.parse_visits.push(ParseVisit {
                    depth: frame.depth, pc: frame.pc, height: local, edits: self.stats.parse_edits.len(),
                    slots: std::array::from_fn(|i| slots[i].value),
                });
            }
            let result = match instruction.kind {
                kind @ (Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)) =>
                    self.advance_data(kind, slots, stack, &mut frame, function.code.len()),
                kind => {
                    if let Kind::Call(callee) = kind {
                        self.call(id, callee, frame, stack, position)?;
                    }
                    let before = self.fuel;
                    let result = self.trace.dispatch(
                        stack, &mut frame, function.code.len(), &mut self.fuel, kind,
                    );
                    self.stats.ticks += before - self.fuel;
                    result
                }
            };
            if result.and_then(|progress| returned(progress, instruction.kind, local)).map_err(position)? {
                if let Some(step) = observed {
                    self.stats.selector.as_mut().unwrap().complete(step, None, self.stats.ticks);
                }
                return Ok(());
            }
            let local = charge(stack.len(), frame.base).ok_or("invalid active stack frame")?;
            self.stats.moved(local, stack.len());
            if local > VALUE_LIMIT {
                return Err(position("value stack limit exceeded".into()));
            }
            if let Some(step) = observed {
                self.stats.selector.as_mut().unwrap().complete(step, Some(frame.pc), self.stats.ticks);
            }
        }
    }

    fn call(
        &mut self, caller: usize, callee: usize, parent: ReplayFrame,
        stack: &mut Vec<Word>, position: impl Fn(String) -> String,
    ) -> Result<()> {
        let mut slots = [Word::default(); 64];
        let before = self.fuel;
        let entry = enter_call(self.functions, caller, callee, parent, stack, &mut slots, &mut self.fuel);
        self.stats.ticks += before - self.fuel;
        let child = entry.transpose().map_err(|fault| position(enter_error(Some(fault))))?
            .ok_or_else(|| position(enter_error(None)))?;
        if self.stats.watch_row == Some(callee) {
            let table = slots[0].value;
            let limit = self.heap.buffers().len();
            assert!(table > 0 && table < limit as u64);
            assert_eq!(table as usize + 1 + self.heap.buffers()[table as usize].len(), limit);
            let previous = self.stats.fields.replace((table, limit));
            self.stats.watched_rows += 1;
            let result = self.function(callee, &mut slots, child, stack);
            self.stats.fields = previous;
            return result;
        }
        self.function(callee, &mut slots, child, stack)
    }

    fn advance_data(
        &mut self,
        kind: Kind,
        slots: &mut [Word],
        stack: &mut Vec<Word>,
        frame: &mut ReplayFrame,
        len: usize,
    ) -> Result<ReplayProgress<Word>> {
        let before = self.fuel;
        let prefix = frame.base;
        if let Some((table, limit)) = self.stats.fields {
            if !omega64lang_core::front_guard::check_destination(kind, stack, prefix, table, limit) {
                return Err(format!("write to fields [{table}, {limit}) by {kind:?}"));
            }
        }
        let edit = self.stats.parse_table.and_then(|t|
            omega64lang_core::front_guard::parse_edit(kind,stack,prefix,t));
        let watch = self.stats.columns;
        let table_push = watch.and_then(|(t,_)| {
            if !matches!(kind,Kind::Op(16)) || stack.len() < prefix+2 { return None; }
            stack[stack.len()-2].value.checked_sub(t).filter(|&i| i < 3)
        });
        let guarded = if let Some((sums, limit)) = watch {
            omega64lang_core::front_guard::column_buffer_step(
                kind, self.bytes, &mut self.heap, stack, prefix, &mut self.fuel, sums, limit,
            ).map_err(|()| format!("invalid table extension by {kind:?}"))?
        } else {
            None
        };
        let mode = self.stats.host_mode.unwrap_or(REPLAY_MODE);
        let (operation, progress) = match guarded {
            Some(out) => {
                let progress = out.is_ok().then(||
                    self.trace.dispatch(stack, frame, len, &mut self.fuel, kind));
                (Operation::Buffer(out), progress)
            }
            None => self.trace.advance(kind, mode, self.bytes, &mut self.heap, &mut self.files,
                stack, slots, frame, len, &mut self.fuel),
        };
        if matches!(operation, Operation::Buffer(Ok(()))) {
            if let Some(e) = edit {
                self.stats.parse_edits.push(e);
            }
            if let Some(i) = table_push {
                self.stats.column_pushes.push(i);
            }
        }
        self.stats.ticks += before - self.fuel;
        operation_status(operation, &self.heap, self.trace.ordinal())?;
        progress.expect("successful data operation must dispatch")
    }

    fn step(
        &mut self, kind: Kind, base: usize, slots: &mut [Word], stack: &mut Vec<Word>,
    ) -> Result<()> {
        let mut frame = ReplayFrame { base, ..ROOT_FRAME };
        self.advance_data(kind, slots, stack, &mut frame, 2).map(|_| ())
    }
}

// verus-boundary cc2355e47458751ec9028aef944cc6fb6599c6d8f378081b1da190fa3b1ed668 翻译数据操作结果，用实际缓冲区解码 fail 消息。
fn operation_status(operation: Operation, heap: &ReplayHeap, ordinal: usize) -> Result<()> {
    match operation {
        Operation::Buffer(out) => out.map_err(|e| data_error(e, buffer_error)),
        Operation::Numeric((out, _)) => out.map_err(|e| data_error(e, |f| k5::numeric_error(f, ordinal))),
        Operation::Raw((out, _)) => out.map_err(|e| data_error(e, |f| k5::diagnostic(f, ordinal))),
        Operation::Save(out) => out.map_err(|e| data_error(e, save_error)),
        Operation::Fail(fault) => Err(data_error(fault, |word| match buffer_bytes(heap, word.value) {
            Err(message) => message,
            Ok(bytes) => match String::from_utf8(bytes) {
                Err(_) => "invalid fail text".into(),
                Ok(text) => format!("fail: {text}"),
            },
        })),
        Operation::Intrinsic(out) =>
            out.map_err(|e| data_error(e, |()| unreachable!("intrinsics have no host errors"))),
    }
}

// verus-boundary cf03c7c4690ede2b1a41b1a5932deacf3c8b35b33467538f1c210bbdd2cbeb88 核对实际缓冲区句柄后将其单元转换为宿主诊断字节。
fn buffer_bytes(heap: &ReplayHeap, word: u64) -> Result<Vec<u8>> {
    let handle = index(word)?;
    let buffers = heap.buffers();
    if !valid_handle(handle, buffers.len()) {
        return Err(format!("invalid buffer handle {word}"));
    }
    omega64lang_core::procedure::replay_bytes(&buffers[handle])
        .ok_or_else(|| "non-byte cell in text buffer".into())
}

// verus-boundary 27511b7495dfd0e4d72023467ac3e01bf9169b58712357787871d743d79d6f96 将已核验的保存操作返回的首错翻译成宿主诊断。
fn save_error(fault: SaveFault) -> String {
    let name = |nodes| if nodes { "program.nodes" } else { "program.rs" };
    match fault {
        SaveFault::Name => "unexpected self output name".into(),
        SaveFault::NonByte => "non-byte cell in text buffer".into(),
        SaveFault::TooLarge(n) => format!("{} exceeds artifact size limit", name(n)),
        SaveFault::Duplicate(n) => format!("duplicate self output {}", name(n)),
    }
}

// verus-boundary 3bc1c42374050e048950d6a6508e90747a43b1e1eb5bf06c4e8fc16bbf4be3be 将栈和参数错误转成宿主诊断，执行错误由所属步骤翻译。
pub(super) fn data_error<E>(fault: DataFault<E>, describe: impl FnOnce(E) -> String) -> String {
    match fault {
        DataFault::Local(LocalFault::Slot) => "invalid local slot".into(),
        DataFault::Local(LocalFault::Frame) | DataFault::Frame => "invalid active stack frame".into(),
        DataFault::Local(LocalFault::Underflow) => "value stack underflow".into(),
        DataFault::Local(LocalFault::Overflow) | DataFault::Output(Fault::Stack) =>
            "value stack limit exceeded".into(),
        DataFault::Take(Fault::Stack) => "operand stack underflow".into(),
        DataFault::Local(LocalFault::Fuel) | DataFault::Take(Fault::Fuel)
        | DataFault::Output(Fault::Fuel) => "tick limit exceeded".into(),
        DataFault::Unknown => "unknown primitive".into(),
        DataFault::Arity => "invalid primitive arity".into(),
        DataFault::Numeric => "incorrect numeric result".into(),
        DataFault::Index => "offset does not fit host index".into(),
        DataFault::Handle(word) => format!("invalid buffer handle {word}"),
        DataFault::Host(error) => describe(error),
    }
}

// verus-boundary 0c8c38f3efae13ac47814ccabd5fe720c0d38fbee8658da10d6f88a12f0edbf8 将缓冲区操作错误按操作种类和原始句柄翻译为重放诊断。
fn buffer_error(fault: BufferFault) -> String {
    match fault {
        BufferFault::Heap(e) => heap_error(e),
        BufferFault::Text => "invalid text range".into(),
        BufferFault::Get => "invalid get offset".into(),
        BufferFault::Put => "invalid put offset".into(),
        BufferFault::Cut => "cut extends buffer".into(),
        BufferFault::Index => "offset does not fit host index".into(),
        BufferFault::Handle(word) => format!("invalid buffer handle {word}"),
    }
}

// verus-boundary bfeeb5d9daf62f7349ca6bbd057404936123ad2683b3f44fe80784f2dd4484a5 按堆操作返回的错误类别选择宿主诊断。
fn heap_error(fault: HeapFault) -> String {
    match fault {
        HeapFault::Handles => "buffer handle limit exceeded",
        HeapFault::Cells => "buffer cell limit exceeded",
        HeapFault::Range => "slice exceeds buffer",
    }.into()
}

// verus-boundary c797383511da588e644303f2ae47e3802f648c42f67d280c5462b9e59d8bd298 将 VM 的 u64 偏移转换为宿主 usize，超出平台索引宽度时返回错误。
fn index(word: u64) -> Result<usize> {
    usize::try_from(word).map_err(|_| "offset does not fit host index".into())
}

#[cfg(test)]
mod mode_heap;

#[cfg(test)]
mod buffer_regressions {
    use super::*;
    use omega64lang_core::control::Local;

    use omega64lang_core::buffer_rules::{MEMORY_BYTES, WORD_BYTES};
    const CELL_LIMIT: usize = MEMORY_BYTES / WORD_BYTES;

    fn machine(fuel: usize) -> Interpreter<'static> {
        let mut heap = empty_replay_heap();
        heap.allocate(b"AB").unwrap();
        heap.allocate(b"Z").unwrap();
        Interpreter {
            functions: &[],
            bytes: &[],
            heap,
            files: ReplayOutputs { rust: None, nodes: None },
            fuel,
            trace: Trace::new(),
            stats: Stats::default(),
        }
    }

    fn run(vm: &mut Interpreter<'_>, op: usize, words: &[Word]) -> Result<()> {
        vm.step(Kind::Op(op), 0, &mut [], &mut words.to_vec())
    }

    // Reach the quota through ordinary self-mode writes and cuts. Keep
    // the scratch buffer small even when historical charges are large.
    fn near_limit(fuel: usize, free: usize) -> Interpreter<'static> {
        let mut vm = machine(fuel);
        let heap = &mut vm.heap;
        while heap.buffers()[1].len() < 8192 {
            assert!(heap.cat(1, 1));
        }
        let target = CELL_LIMIT - free;
        let mut left = target - heap.counters().2;
        while left > 0 {
            let n = left.min(8192);
            assert!(heap.cut(1, n));
            assert!(heap.cat(1, 1));
            left -= n;
        }
        assert!(heap.cut(1, 2));
        assert!(heap.put(1, 1, 66));
        assert_eq!(heap.counters(), (3, 16385, target));
        vm
    }

    #[test]
    fn local_load_and_store_preserve_the_exact_k5_word() {
        let mut vm = machine(3);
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
                let mut vm = machine(fuel);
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
            let mut vm = machine(1);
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
            let mut vm = machine(fuel);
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
            let mut vm = machine(2);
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
            let mut vm = machine(2);
            let mut stack = vec![literal(99), literal(0), literal(1)];
            let error = vm.step(Kind::Op(op), 1, &mut [], &mut stack).unwrap_err();
            assert_eq!(error, "tick limit exceeded", "op {op}");
            assert_eq!(vm.fuel, 0, "op {op}");
            assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [99, 0]);
        }
    }

    #[test]
    fn numeric_stack_keeps_the_last_row_and_caller_across_rollover() {
        let caller = Word { value: 1, origin: Some((0, 0)) };
        for (prior, segment, row, edges) in [(4088, 0, 4095, 13), (4089, 1, 7, 7)] {
            let mut vm = machine(4);
            let mut stack = vec![caller];
            for i in 0..prior {
                let v = u64::from(i == 0);
                let w = vm.trace.row(22, [literal(v), literal(0), literal(0)], v);
                if i == 1 { stack.push(w); }
            }
            stack.push(caller);
            let mut slots = [caller];
            vm.step(Kind::Op(11), 1, &mut slots, &mut stack).unwrap();
            assert_eq!(stack, [caller, Word { value: 1, origin: Some((segment, row)) }]);
            assert_eq!(slots, [caller]);
            assert_eq!((vm.fuel, vm.stats.ticks), (0, 4));
            let stats = vm.trace.finish().unwrap();
            assert_eq!((stats.rows, stats.segments, stats.edges), (prior + 8, segment + 1, edges));
        }
    }

    #[test]
    fn numeric_output_fault_preserves_rows_and_arithmetic_fault_precedes_push() {
        for (op, divisor, budget, rows, error) in [
            (10, 0, 3, 5, "tick limit exceeded"),
            (3, 0, 3, 0, "division by zero"),
            (4, 0, 3, 0, "remainder by zero"),
            (3, 1, 4, 1, "value stack limit exceeded"),
        ] {
            let mut vm = machine(budget);
            let mut stack = vec![literal(42); 16384];
            stack.extend([literal(0), literal(divisor)]);
            let out = vm.step(Kind::Op(op), 16384, &mut [], &mut stack);
            assert_eq!(out.unwrap_err(), error);
            assert_eq!(stack, vec![literal(42); 16384]);
            assert_eq!((vm.fuel, vm.stats.ticks), (0, budget));
            assert_eq!(vm.trace.finish().unwrap().rows, rows);
        }
    }

    #[test]
    fn raw_calls_commit_the_record_before_paying_the_output_tick() {
        for op in [25, 26] {
            for (z, rows, invalid) in [(0, 1, 0), (1, 0, 1)] {
                let mut vm = machine(5);
                let caller = Word { value: 0, origin: Some((3, 2)) };
                let mut stack = vec![caller, literal(22), literal(u64::MAX), literal(1), literal(z)];
                let mut slots = [caller];
                let out = vm.step(Kind::Op(op), 1, &mut slots, &mut stack);
                assert_eq!(out, Err("tick limit exceeded".into()));
                assert_eq!((vm.fuel, vm.stats.ticks), (0, 5));
                assert_eq!(stack, [caller]);
                assert_eq!(slots, [caller]);
                let stats = vm.trace.finish().unwrap();
                assert_eq!((stats.rows, stats.raw_invalid, stats.edges), (rows, invalid, 0));
            }
        }
    }

    #[test]
    fn invalid_raw_does_not_flush_a_full_faulty_segment() {
        let mut vm = machine(12);
        for i in 0..4096 {
            vm.trace.row(22, [literal(2), literal(3), literal(0)], if i == 42 { 0 } else { 5 });
        }
        let mut stack = vec![literal(22), literal(1), literal(2), literal(3)];
        vm.step(Kind::Op(26), 0, &mut [], &mut stack).unwrap();
        assert_eq!(stack, [literal(0)]);
        stack.extend([literal(22), literal(1), literal(2), literal(0)]);
        let out = vm.step(Kind::Op(25), 1, &mut [], &mut stack);
        assert_eq!(out, Err("scalar segment 1: Rule(42)".into()));
        assert_eq!((vm.fuel, vm.stats.ticks), (1, 11));
        assert_eq!(stack, [literal(0)]);
        assert_eq!(vm.trace.finish().unwrap_err(), "scalar segment 1: Rule(42)");
    }

    #[test]
    fn raw_rollover_rebases_values_and_only_eval_returns_an_edge() {
        let mut vm = machine(18);
        let mut old = literal(0);
        for _ in 0..4096 {
            old = vm.trace.row(22, [literal(0); 3], 0);
        }
        let mut stack = vec![literal(22), old, old, old];
        vm.step(Kind::Op(25), 0, &mut [], &mut stack).unwrap();
        let first = Word { value: 0, origin: Some((1, 0)) };
        assert_eq!(stack, [first]);
        stack.extend([literal(32), first, first, first]);
        vm.step(Kind::Op(26), 1, &mut [], &mut stack).unwrap();
        assert_eq!(stack, [first, literal(1)]);
        stack.extend([literal(13), first, old, first]);
        vm.step(Kind::Op(25), 2, &mut [], &mut stack).unwrap();
        assert_eq!(stack[2].origin, Some((1, 2)));
        let stats = vm.trace.finish().unwrap();
        assert_eq!((stats.rows, stats.segments, stats.scalar_rows, stats.edges), (4099, 2, 4096, 3));
    }

    #[test]
    fn raw_operand_fuel_fault_commits_both_paid_pops() {
        for op in [25, 26] {
            let mut vm = machine(3);
            let mut stack = vec![literal(99), literal(1), literal(2), literal(3), literal(4)];
            let error = vm.step(Kind::Op(op), 1, &mut [], &mut stack).unwrap_err();
            assert_eq!(error, "tick limit exceeded", "op {op}");
            assert_eq!(vm.fuel, 0, "op {op}");
            assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [99, 1, 2]);
        }
    }
    #[test]
    fn buffer_reads_return_literals_and_preserve_the_caller() {
        let tag = |value| Word { value, origin: Some((7, 42)) };
        let mut vm = machine(50);
        run(&mut vm, 15, &[tag(1), tag(1), tag(u64::MAX)]).unwrap();
        run(&mut vm, 19, &[tag(1), tag(0), tag(2)]).unwrap();
        for (op, args, ticks, value) in [
            (13, vec![tag(1)], 3, 2),
            (14, vec![tag(1), tag(1)], 4, u64::MAX),
            (20, vec![tag(1), tag(3)], 4, 1),
            (20, vec![tag(1), tag(2)], 4, 0),
        ] {
            let mut stack = vec![tag(42)];
            stack.extend_from_slice(&args);
            let before = vm.fuel;
            vm.step(Kind::Op(op), 1, &mut [], &mut stack).unwrap();
            assert_eq!(stack, [tag(42), literal(value)]);
            assert_eq!(vm.fuel + ticks, before);
        }
        run(&mut vm, 15, &[tag(3), tag(1), tag(0)]).unwrap();
        let mut stack = vec![tag(1), tag(3)];
        vm.step(Kind::Op(20), 0, &mut [], &mut stack).unwrap();
        assert_eq!(stack, [literal(0)]);
        assert_eq!(run(&mut vm, 14, &[tag(3), tag(2)]), Err("invalid get offset".into()));
        assert_eq!(vm.heap.counters(), (5, 5, 5));
    }

    #[test]
    fn text_allocation_precedes_output_fuel_and_stack_checks() {
        let text = Kind::Text { start: 1, end: 3 };
        for (fuel, left, reason) in [(0, 0, "tick limit exceeded"), (2, 1, "value stack limit exceeded")] {
            let mut vm = machine(fuel);
            vm.bytes = &[7, 0, 255, 1];
            let mut stack = vec![literal(99); 16384];
            let out = vm.step(text, 16384, &mut [], &mut stack);
            assert_eq!(out, Err(reason.into()));
            assert_eq!(stack, vec![literal(99); 16384]);
            assert_eq!((vm.fuel, vm.stats.ticks), (left, fuel - left));
            assert_eq!(vm.heap.counters(), (5, 5, 5));
            assert_eq!(vm.heap.buffers()[3], [0, 255]);
        }
    }

    #[test]
    fn bad_text_range_is_rejected_before_allocation_or_output() {
        let mut vm = machine(0);
        vm.bytes = b"x";
        let mut stack = vec![literal(7)];
        for (start, end) in [(0, 2), (1, 0), (usize::MAX, usize::MAX)] {
            let out = vm.step(Kind::Text { start, end }, 1, &mut [], &mut stack);
            assert_eq!(out, Err("invalid text range".into()));
            assert_eq!(vm.heap.counters(), (3, 3, 3));
            assert_eq!(vm.heap.buffers().len(), 3);
            assert_eq!(stack, [literal(7)]);
            assert_eq!((vm.fuel, vm.stats.ticks), (0, 0));
        }
    }

    #[test]
    fn text_debits_before_fresh_and_slice_checks_range_before_fresh() {
        use omega64lang_core::buffer_rules::HANDLE_LIMIT;
        for free in [0, 1] {
            let mut vm = near_limit(20, free);
            vm.bytes = b"x";
            assert_eq!(vm.allocate(b"xx"), Err("buffer cell limit exceeded".into()));
            assert_eq!(vm.heap.counters(), (3, 16385, CELL_LIMIT - free));
            assert_eq!(vm.heap.buffers().len(), 3);
            while vm.heap.buffers().len() <= HANDLE_LIMIT {
                vm.allocate(&[]).unwrap();
            }
            let mut stack = vec![];
            let text = Kind::Text { start: 0, end: 1 };
            if free == 1 {
                assert_eq!(vm.step(text, 0, &mut [], &mut stack), Err("buffer handle limit exceeded".into()));
            }
            assert_eq!(vm.heap.counters(), (3, 16385, CELL_LIMIT));
            let err = vm.step(text, 0, &mut [], &mut stack);
            assert_eq!(err, Err("buffer cell limit exceeded".into()));
            assert!(stack.is_empty());
            assert_eq!(vm.allocate(&[]), Err("buffer handle limit exceeded".into()));
            assert_eq!(run(&mut vm, 19, &[literal(1), literal(2), literal(1)]),
                Err("slice exceeds buffer".into()));
            assert_eq!(run(&mut vm, 19, &[literal(1), literal(0), literal(1)]),
                Err("buffer handle limit exceeded".into()));
            assert_eq!(vm.heap.buffers().len(), HANDLE_LIMIT + 1);
            assert_eq!(vm.heap.counters(), (3, 16385, CELL_LIMIT));
        }
    }

    #[test]
    fn all_writers_preserve_live_cells_and_the_historical_peak() {
        let mut vm = machine(50);
        let calls: &[(usize, &[u64], (usize, usize, usize))] = &[
            (15, &[1, 1, u64::MAX], (3, 3, 3)),
            (16, &[2, 0], (4, 4, 4)),
            (17, &[1, 1], (6, 6, 6)),
            (19, &[1, 1, 3], (9, 9, 9)),
            (18, &[1, 0], (5, 9, 9)),
            (21, &[1, 0], (6, 9, 10)),
            (12, &[], (6, 9, 10)),
            (21, &[4, u64::MAX], (26, 26, 30)),
        ];
        for &(op, args, expected) in calls {
            let args = args.iter().copied().map(literal).collect::<Vec<_>>();
            run(&mut vm, op, &args).unwrap();
            assert_eq!(vm.heap.counters(), expected);
            assert_eq!(vm.heap.buffers().iter().map(Vec::len).sum::<usize>(), expected.0);
        }
        assert_eq!(vm.heap.buffers()[0], []);
        assert_eq!(vm.heap.buffers()[1], [48]);
        assert_eq!(vm.heap.buffers()[3], [u64::MAX, 65, u64::MAX]);
        assert_eq!(vm.bytes(4).unwrap(), b"18446744073709551615");
        let before = vm.heap.buffers().to_vec();
        for (op, args, error) in [
            (15, vec![3, 3, 0], "invalid put offset"),
            (18, vec![1, 2], "cut extends buffer"),
            (19, vec![1, 1, u64::MAX], "slice exceeds buffer"),
        ] {
            let args = args.into_iter().map(literal).collect::<Vec<_>>();
            assert_eq!(run(&mut vm, op, &args), Err(error.into()));
            assert_eq!(vm.heap.buffers(), before);
            assert_eq!(vm.heap.counters(), (26, 26, 30));
        }
    }

    #[test]
    fn cat_commits_only_the_paid_prefix_of_the_original_source() {
        for (dst, src) in [(1, 1), (1, 2), (2, 1)] {
            for free in 0..=3 {
                let mut vm = near_limit(3, free);
                let mut expected = vm.heap.buffers().to_vec();
                let source = expected[src].clone();
                let copied = free.min(source.len());
                expected[dst].extend_from_slice(&source[..copied]);
                let mut stack = vec![literal(88), literal(dst as u64), literal(src as u64)];
                let result = vm.step(Kind::Op(17), 1, &mut [], &mut stack);
                assert_eq!(result, if free < source.len() {
                    Err("buffer cell limit exceeded".into())
                } else { Ok(()) });
                assert_eq!(stack, [literal(88)]);
                assert_eq!((vm.fuel, vm.stats.ticks), (0, 3));
                assert_eq!(vm.heap.buffers(), expected);
                assert_eq!(vm.heap.counters().2, CELL_LIMIT - free + copied);
                assert_eq!((vm.heap.counters().0, vm.heap.counters().1), (3 + copied, 16385));
            }
        }
    }

    #[test]
    fn buffer_replay_commits_the_native_quota_prefix() {
        let mut cat = near_limit(10, 1);
        assert!(run(&mut cat, 17, &[literal(1), literal(1)]).is_err());
        assert_eq!(cat.heap.buffers()[1], [65, 66, 65]);
        assert_eq!(cat.heap.buffers()[2], [90]);
        assert_eq!(cat.heap.counters().0, 4);
        assert_eq!(cat.heap.counters().2, CELL_LIMIT);

        let mut slice = near_limit(10, 1);
        assert!(run(&mut slice, 19, &[literal(1), literal(0), literal(2)]).is_err());
        assert_eq!(slice.heap.buffers(), [vec![], vec![65, 66], vec![90], vec![65]]);
        assert_eq!(slice.heap.buffers().len(), 4);

        let mut num = near_limit(10, 1);
        assert!(run(&mut num, 21, &[literal(2), literal(123)]).is_err());
        assert_eq!(num.heap.buffers()[2], [90, 49]);
    }

    #[test]
    fn fail_preserves_the_caller_and_reports_the_first_fault() {
        let caller = Word { value: 1, origin: Some((1, 7)) };
        for (base, operand, fuel, spent, popped, message) in [
            (3, Some(1), 3, 0, false, "invalid active stack frame"),
            (1, Some(0), 0, 0, false, "tick limit exceeded"),
            (1, Some(0), 1, 1, false, "tick limit exceeded"),
            (1, None, 1, 1, false, "tick limit exceeded"),
            (1, None, 2, 2, false, "operand stack underflow"),
            (1, Some(0), 2, 2, true, "invalid buffer handle 0"),
            (1, Some(3), 3, 2, true, "invalid fail text"),
            (1, Some(4), 3, 2, true, "non-byte cell in text buffer"),
            (1, Some(1), 3, 2, true, "fail: AB"),
        ] {
            let mut vm = machine(fuel);
            vm.heap.allocate(&[255]).unwrap();
            vm.heap.allocate(&[]).unwrap();
            assert!(vm.heap.push(4, 256));
            let before = vm.heap.buffers().to_vec();
            let mut stack = vec![caller];
            stack.extend(operand.map(literal));
            let mut expected = stack.clone();
            if popped { expected.pop(); }
            let err = vm.step(Kind::Op(23), base, &mut [], &mut stack).unwrap_err();
            assert_eq!(err, message);
            assert_eq!((vm.fuel, vm.stats.ticks), (fuel - spent, spent));
            assert_eq!(stack, expected);
            assert_eq!(vm.heap.buffers(), before);
        }
    }

    #[test]
    fn buffer_replay_reports_right_handle_first_and_fuel_in_pop_order() {
        let mut vm = machine(6);
        for op in [17, 20] {
            assert_eq!(
                run(&mut vm, op, &[literal(90), literal(91)]).err().unwrap(),
                "invalid buffer handle 91"
            );
        }
        let mut stack = vec![literal(1)];
        let err = vm.step(Kind::Op(17), 0, &mut [], &mut stack).unwrap_err();
        assert_eq!(err, "tick limit exceeded");
        assert_eq!(vm.fuel, 0);
        assert!(stack.is_empty());

        let mut vm = machine(3);
        let mut stack = vec![literal(1)];
        let err = vm.step(Kind::Op(17), 0, &mut [], &mut stack).unwrap_err();
        assert_eq!(err, "operand stack underflow");
        assert_eq!(vm.fuel, 0);
        assert!(stack.is_empty());
    }

    #[test]
    fn save_step_charges_only_the_completed_operand_prefix() {
        let caller = Word { value: 99, origin: Some((0, 7)) };
        let mut vm = machine(0);
        let name = vm.allocate(b"program.rs").unwrap();
        let data = literal(1);
        let invalid_left = literal(90);
        let invalid_right = literal(91);
        for original in [
            ReplayOutputs { rust: None, nodes: None },
            ReplayOutputs { rust: Some(b"AB".to_vec()), nodes: Some(vec![]) },
        ] {
            vm.files = ReplayOutputs {
                rust: original.rust.clone(),
                nodes: original.nodes.clone(),
            };
            for (fuel, operands, spent, remaining, message) in [
                (0, &[name, data][..], 0, 2, "tick limit exceeded"),
                (1, &[name, data][..], 1, 2, "tick limit exceeded"),
                (2, &[invalid_left, data][..], 2, 1, "tick limit exceeded"),
                (2, &[invalid_left, invalid_right][..], 2, 1, "invalid buffer handle 91"),
                (5, &[invalid_left, invalid_right][..], 2, 1, "invalid buffer handle 91"),
                (5, &[data][..], 3, 0, "operand stack underflow"),
                (5, &[invalid_left, data][..], 3, 0, "invalid buffer handle 90"),
            ] {
                vm.fuel = fuel;
                vm.stats.ticks = 0;
                let mut stack = vec![caller];
                stack.extend_from_slice(operands);
                let expected_stack = stack[..1 + remaining].to_vec();
                let mut slots = [caller];
                let error = vm.step(Kind::Op(24), 1, &mut slots, &mut stack).unwrap_err();
                assert_eq!(error, message, "fuel {fuel}, operands {operands:?}");
                assert_eq!((vm.stats.ticks, vm.fuel), (spent, fuel - spent));
                assert_eq!(stack, expected_stack);
                assert_eq!(slots, [caller]);
                assert_eq!(vm.files, original);
            }
        }
    }

    #[test]
    fn save_step_snapshots_both_names_in_either_order() {
        let caller = Word { value: 99, origin: Some((0, 7)) };
        let rust_data: &[u8] = &[0, 255, b'A'];
        let nodes_label: &[u8] = b"program.nodes";
        for (nodes_first, rust_bytes, nodes_bytes) in [
            (false, rust_data, nodes_label),
            (true, rust_data, nodes_label),
            (false, &[], nodes_label),
            (true, &[], nodes_label),
            (false, rust_data, &[]),
            (true, rust_data, &[]),
        ] {
            let mut vm = machine(6);
            let rust = vm.allocate(b"program.rs").unwrap();
            let nodes = vm.allocate(nodes_label).unwrap();
            let data = vm.allocate(rust_bytes).unwrap();
            let nodes_data = if nodes_bytes.is_empty() { vm.allocate(b"").unwrap() } else { nodes };
            let rust_save = (rust, data);
            let nodes_save = (nodes, nodes_data);
            let saves = if nodes_first { [nodes_save, rust_save] } else { [rust_save, nodes_save] };
            let mut expected = ReplayOutputs { rust: None, nodes: None };
            for ((name, content), spent) in saves.into_iter().zip([3, 6]) {
                let heap_before = vm.heap.buffers().to_vec();
                let mut stack = vec![caller, name, content];
                let mut slots = [caller];
                vm.step(Kind::Op(24), 1, &mut slots, &mut stack).unwrap();
                assert_eq!((vm.stats.ticks, vm.fuel), (spent, 6 - spent));
                assert_eq!(stack, [caller]);
                assert_eq!(slots, [caller]);
                assert_eq!(vm.heap.buffers(), heap_before);

                let snapshot = if name == rust {
                    expected.rust = Some(rust_bytes.to_vec());
                    rust_bytes
                } else {
                    expected.nodes = Some(nodes_bytes.to_vec());
                    nodes_bytes
                };
                assert_eq!(vm.files, expected);
                if snapshot.is_empty() {
                    assert!(vm.heap.push(content.value as usize, 1));
                    assert_eq!(vm.bytes(content.value).unwrap(), [1]);
                } else {
                    assert!(vm.heap.cut(content.value as usize, 0));
                    assert!(vm.bytes(content.value).unwrap().is_empty());
                }
                assert_eq!(vm.files, expected);
            }
        }
    }

    #[test]
    fn save_step_preserves_original_files_across_host_errors() {
        let caller = Word { value: 99, origin: Some((0, 7)) };
        let mut vm = machine(3);
        let rust = vm.allocate(b"program.rs").unwrap();
        let nodes = vm.allocate(b"program.nodes").unwrap();
        let unexpected = vm.allocate(b"program.rs\0").unwrap();
        let bad_name = vm.allocate(b"program.rs").unwrap();
        let bad_data = vm.allocate(b"abc").unwrap();
        let empty = vm.allocate(b"").unwrap();
        assert!(vm.heap.push(bad_name.value as usize, 256));
        assert!(vm.heap.put(bad_data.value as usize, 1, 256));
        run(&mut vm, 24, &[rust, literal(1)]).unwrap();
        let original = ReplayOutputs { rust: Some(b"AB".to_vec()), nodes: None };
        assert_eq!(vm.files, original);
        vm.fuel = 3;
        assert_eq!(
            run(&mut vm, 24, &[nodes, bad_data]).unwrap_err(),
            "non-byte cell in text buffer",
        );
        assert_eq!((vm.stats.ticks, vm.fuel), (6, 0));
        assert_eq!(vm.files, original);
        vm.fuel = 3;
        run(&mut vm, 24, &[nodes, empty]).unwrap();
        let original = ReplayOutputs { rust: Some(b"AB".to_vec()), nodes: Some(vec![]) };
        assert_eq!(vm.files, original);
        for (name, data, message) in [
            (bad_name, literal(2), "non-byte cell in text buffer"),
            (unexpected, bad_data, "unexpected self output name"),
            (rust, bad_data, "duplicate self output program.rs"),
            (rust, literal(2), "duplicate self output program.rs"),
            (nodes, bad_data, "duplicate self output program.nodes"),
            (nodes, literal(2), "duplicate self output program.nodes"),
        ] {
            vm.fuel = 5;
            vm.stats.ticks = 0;
            let mut stack = vec![caller, name, data];
            let mut slots = [caller];
            let error = vm.step(Kind::Op(24), 1, &mut slots, &mut stack).unwrap_err();
            assert_eq!(error, message, "name {name:?}, data {data:?}");
            assert_eq!((vm.stats.ticks, vm.fuel), (3, 2));
            assert_eq!(stack, [caller]);
            assert_eq!(slots, [caller]);
            assert_eq!(vm.files, original);
        }
    }

    #[test]
    fn save_step_host_failure_stops_before_the_next_instruction() {
        let bad = b"fn main | : `program.xx` `x` save 0 ;";
        let good = b"fn main | : `program.rs` `x` save 0 ;";
        let bad_functions = crate::source::parse(bad).unwrap();
        let good_functions = crate::source::parse(good).unwrap();
        assert_eq!(
            replay(&bad_functions, bad, 8).err().unwrap(),
            "fn 0, source byte 29: unexpected self output name"
        );
        assert_eq!(
            replay(&good_functions, good, 8).err().unwrap(),
            "fn 0, source byte 34: tick limit exceeded"
        );
        let run = replay(&good_functions, good, 9).unwrap();
        assert_eq!(run.stats.ticks, 9);
        assert_eq!(
            run.files,
            ReplayOutputs { rust: Some(b"x".to_vec()), nodes: None },
        );
    }

    #[test]
    fn save_step_checks_size_before_duplicate_and_content_bytes() {
        use omega64lang_core::procedure::{save_step, SaveFault};

        let caller = Word { value: 99, origin: Some((0, 7)) };
        let mut vm = machine(0);
        let rust = vm.allocate(b"program.rs").unwrap();
        let nodes = vm.allocate(b"program.nodes").unwrap();
        let unexpected = vm.allocate(b"program.xx").unwrap();
        let data = vm.allocate(&[0, 255]).unwrap();
        let bad_data = vm.allocate(&[0, 0]).unwrap();
        assert!(vm.heap.put(bad_data.value as usize, 1, 256));
        let empty = vm.allocate(b"").unwrap();
        let heap_before = vm.heap.buffers().to_vec();
        for (name, is_nodes) in [(rust, false), (nodes, true)] {
            let outputs = |target: Option<&[u8]>| {
                let target = target.map(<[u8]>::to_vec);
                let other = Some(b"AB".to_vec());
                if is_nodes {
                    ReplayOutputs { rust: other, nodes: target }
                } else {
                    ReplayOutputs { rust: target, nodes: other }
                }
            };
            let occupied = Some(&[][..]);
            for (name, data, limit, before, expected) in [
                (unexpected, bad_data, 1, occupied, Err(SaveFault::Name)),
                (name, bad_data, 1, occupied, Err(SaveFault::TooLarge(is_nodes))),
                (name, bad_data, 2, occupied, Err(SaveFault::Duplicate(is_nodes))),
                (name, empty, 0, occupied, Err(SaveFault::Duplicate(is_nodes))),
                (name, data, 2, Some(&b"old"[..]), Err(SaveFault::Duplicate(is_nodes))),
                (name, bad_data, 2, None, Err(SaveFault::NonByte)),
                (name, data, 2, None, Ok(&[0, 255][..])),
                (name, empty, 0, None, Ok(&[][..])),
            ] {
                let mut stack = vec![caller, name, data];
                let mut fuel = 4;
                vm.files = outputs(before);
                let expected_files = outputs(expected.as_ref().ok().copied().or(before));
                let result = save_step(&vm.heap, &mut stack, 1, &mut fuel, limit, &mut vm.files);
                assert_eq!(result, expected.map(|_| ()).map_err(DataFault::Host),
                    "name {name:?}, data {data:?}, limit {limit}, before {before:?}");
                assert_eq!(vm.files, expected_files);
                assert_eq!(stack, [caller]);
                assert_eq!(fuel, 1);
                assert_eq!(vm.heap.buffers(), heap_before);
            }
        }
    }

    #[test]
    fn ordered_publish_preserves_a_partial_extension_on_the_first_error() {
        use crate::meter::COMPILER;
        let fs = crate::source::parse(COMPILER.as_bytes()).unwrap();
        let id = fs.iter().position(|f|COMPILER[f.pos..].starts_with("fn publish ")).unwrap();
        // The replay host accepts program.rs, but rejects part0.o64 at
        // save. A short append must fail earlier, while copying the suffix.
        for (prefix,ext) in [(b"part0".as_slice(),b".o64".as_slice()),(b"program",b".rs")] {
            for free in 0..=ext.len() {
                let mut vm = Interpreter {
                    functions:&fs, bytes:COMPILER.as_bytes(),
                    ..near_limit(TICK_LIMIT,2*prefix.len()+ext.len()+free)
                };
                let pre = vm.allocate(prefix).unwrap();
                let suffix = vm.allocate(ext).unwrap();
                let name = vm.heap.buffers().len() as u64;
                vm.stats.fields = Some((2,3));
                let mut stack = vec![pre,suffix,literal(1)];
                let result = vm.call(fs.len()-1,id,ROOT_FRAME,&mut stack,|e|e);
                let full = free == ext.len();
                if full && ext == b".rs" {
                    result.unwrap();
                    assert_eq!(vm.files.rust.as_deref().unwrap(),b"AB");
                    assert_eq!(stack,[literal(0)]);
                    assert!(vm.bytes(1).unwrap().is_empty());
                } else {
                    let (pc,reason) = if full { (10,"unexpected self output name") }
                        else { (7,"buffer cell limit exceeded") };
                    assert_eq!(result.unwrap_err(),format!("fn {id}, source byte {}: {reason}",fs[id].code[pc].pos));
                    assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
                    assert_eq!(vm.bytes(1).unwrap(),b"AB");
                }
                assert_eq!(vm.bytes(name).unwrap(),[prefix,&ext[..free]].concat());
                assert_eq!(vm.bytes(pre.value).unwrap(),prefix);
                assert_eq!(vm.bytes(suffix.value).unwrap(),ext);
                assert_eq!(vm.bytes(2).unwrap(),b"Z");
                assert_eq!(vm.heap.counters().2,CELL_LIMIT);
            }
        }
    }

    #[test]
    fn buffer_replay_range_and_return_tick_fail_in_order() {
        let mut vm = near_limit(4, 1);
        let mut stack = vec![literal(1), literal(1), literal(1)];
        let err = vm.step(Kind::Op(19), 0, &mut [], &mut stack).unwrap_err();
        assert_eq!(err, "tick limit exceeded");
        assert!(stack.is_empty());
        assert_eq!(vm.heap.buffers()[3], [66]);
        assert_eq!(vm.fuel, 0);
        vm.fuel = 4;
        let error = run(&mut vm, 19, &[literal(1), literal(u64::MAX), literal(2)]).err().unwrap();
        assert_eq!(error, "slice exceeds buffer");
        assert_eq!(vm.heap.buffers().len(), 4);
    }
}

#[cfg(test)]
pub(super) use call_regressions::native_vocabulary;

#[cfg(test)]
mod call_regressions {
    use super::*;
    use crate::source::{self, Function};

    #[test]
    fn call_boundary_accounts_for_a_child_seal_and_the_parent_condition() {
        use omega64lang_core::audit_rules::K5_ROWS;

        let prefix = "0 0 plus drop ".repeat(K5_ROWS);
        let src = format!(
            "fn leaf | : {prefix}0 0 plus ; fn main | keep : 9 leaf >keep drop keep if 7 return end 0 ;"
        );
        let bytes = src.as_bytes();
        let functions = source::parse(bytes).unwrap();
        // The child fills one segment, then seals it when producing its
        // return word. The parent's condition consumes that word in segment 2.
        let budget = 3 + 8 * K5_ROWS + 6 + 7;
        let run = replay(&functions, bytes, budget).unwrap();
        assert_eq!(run.stats.ticks, budget);
        assert_eq!(run.stats.instructions, (4 * K5_ROWS + 12) as u64);
        assert_eq!((run.stats.peak_stack, run.stats.peak_combined, run.stats.peak_calls), (2, 3, 2));
        assert_eq!((run.k5.rows, run.k5.segments, run.k5.peak_rows), (K5_ROWS as u64 + 4, 2, K5_ROWS));
        assert_eq!((run.k5.scalar_rows, run.k5.scalar_segments, run.k5.edges), (run.k5.rows, 2, 4));
    }

    #[test]
    fn replay_start_uses_the_last_function_and_the_actual_input() {
        use omega64lang_core::procedure::{begin_replay, StartFault};
        let fs = source::parse(b"fn helper | : 9 ; fn main | : 0 ;").unwrap();
        let bytes = [0, 255, 42];
        assert!(matches!(begin_replay(&fs, &bytes, 2), Err(StartFault::Fuel)));
        for fuel in [3, 5, usize::MAX] {
            let root = begin_replay(&fs, &bytes, fuel).unwrap();
            assert_eq!(root.files, ReplayOutputs { rust: None, nodes: None });
            assert_eq!(root.id, 1);
            assert_eq!(root.frame, ROOT_FRAME);
            assert!(root.stack.is_empty());
            assert_eq!(root.slots, [Word::default(); 64]);
            assert_eq!(root.fuel, fuel - 3);
            assert_eq!(root.heap.buffers(), &[vec![], vec![0, 255, 42], vec![], vec![]]);
            assert_eq!(root.heap.counters(), (3, 3, 3));
            assert_eq!((root.segment.ordinal(), root.segment.rows()), (0, 0));
        }
    }

    fn interpreter(functions: &[Function], fuel: usize) -> Interpreter<'_> {
        Interpreter {
            functions,
            bytes: b"",
            heap: empty_replay_heap(),
            files: ReplayOutputs { rust: None, nodes: None },
            fuel,
            trace: Trace::new(),
            stats: Stats::default(),
        }
    }

    fn traced_interpreter(functions: &[Function], fuel: usize) -> Interpreter<'_> {
        let mut vm = interpreter(functions, fuel);
        vm.stats.selector = Some(SelectorTrace {
            parent: functions.len() - 1, parent_frame_start: 0, cuts: Vec::new(), steps: Vec::new(),
        });
        vm
    }

    use crate::meter::COMPILER;

    pub(crate) fn native_vocabulary(
        compiler: &str, fs: &[Function], runtime: usize, native: usize,
    ) -> Result<Vec<(Vec<u8>, u64, u64, Vec<u8>)>> {
        let mut vm = interpreter(fs, TICK_LIMIT);
        let calls = vm.allocate(&[])?.value;
        let names = vm.allocate(&[])?.value;
        let rules = vm.allocate(&[])?.value;
        // Keep machine lowering intact. At native method entry, snapshot the
        // ordered tables before lowering can reject an incomplete vocabulary.
        let body = fs[native].code[0].pos;
        let probe = format!(
            "{}method if {calls} 1 push {names} ins cat {rules} rules cat 0 return end\n{}",
            &compiler[..body], &compiler[body..],
        );
        let functions = source::parse(probe.as_bytes())?;
        vm.functions = &functions;
        vm.bytes = probe.as_bytes();
        let mut slots = [Word::default(); 64];
        slots[0] = vm.allocate(&[])?;
        let mut stack = Vec::new();
        vm.function(runtime, &mut slots, ROOT_FRAME, &mut stack)?;
        assert_eq!(stack, [literal(0)]);
        if vm.heap.buffers()[calls as usize] != [1] {
            return Err("runtime must pass exactly one method vocabulary to native".into());
        }
        let names = &vm.heap.buffers()[names as usize];
        let rules = &vm.heap.buffers()[rules as usize];
        if rules.len() != 3 * names.len() {
            return Err("native names and rules do not align".into());
        }
        names.iter().zip(rules.chunks_exact(3)).map(|(&name, row)| {
            Ok((vm.bytes(name)?, row[0], row[1], vm.bytes(row[2])?))
        }).collect()
    }

    #[derive(Default)]
    struct Publication {
        no_leaf: bool,
        occupied: bool,
        same: Option<u8>,
        collisions: u8,
        create_error: bool,
        write_error: Option<u8>,
        rename_error: bool,
        cleanup_error: bool,
    }

    impl Publication {
        // Replay the native control flow. Only host words are replaced.
        // Buffer 1 holds fuel, attempt, last I/O error, selected key and
        // stage ownership. Buffer 2 records destination (D), stage (S),
        // create (C), keys (K), write (W), rename (R), capture (E),
        // remove (X) and report (P). Errors 3..6 are message handles,
        // independent of the result of cleanup.
        fn check(&self, fuel: u8, left: u8, effects: &str, error: Option<&str>, retained: bool) {
            let tokens = source::runtime_words(include_bytes!("../runtime.o64"));
            let mut program = String::from("
                fn set_fuel x | : 1 0 x put 0 ;
                fn destination x | : 2 `D` cat 2 x num 0 ;
                fn stage_path x | : 1 1 x put 2 `S` cat 2 x num 0 ;
                fn select_key x | : 1 3 x put 0 ;
            ");
            for body in tokens.split_inclusive(|w| *w == ";") {
                if !matches!(body, ["fn", "tick" | "io_check" | "publish", ..]) {
                    continue;
                }
                for &word in body {
                    let replacement = match word {
                        "fuel" => "1 0 get",
                        "argc" => "4",
                        "set_fuel" | "destination" | "stage_path" | "select_key" => {
                            program.push_str(word);
                            " drop"
                        }
                        "no_leaf" => if self.no_leaf { "1" } else { "0" },
                        "occupied" => if self.occupied { "1" } else { "0" },
                        "same_path" => &format!("1 1 get {} eq", self.same.unwrap_or(255)),
                        "make_dir" => &format!(
                            "2 `C` cat 1 1 get {} lt if 1 2 3 put else {} end",
                            self.collisions, if self.create_error { "1 2 4 put" }
                            else { "1 2 0 put 1 4 1 put" }),
                        "io_exists" => "1 2 get 3 eq",
                        "file_keys" => "2 `K` cat",
                        "files" => "4",
                        "write_file" => &format!(
                            "2 `W` cat 2 1 3 get num 1 2 1 3 get {} eq 5 times put",
                            self.write_error.unwrap_or(255)),
                        "rename_failed" => if self.rename_error { "2 `R` cat 1" }
                            else { "2 `R` cat 1 4 0 put 0" },
                        "capture_error" => "2 `E` cat 1 2 6 put",
                        "remove_stage" => if self.cleanup_error { "2 `X` cat" }
                            else { "2 `X` cat 1 4 0 put" },
                        "io_failed" => "0 1 2 get lt",
                        "report_io" => "2 `P` cat 1 2 get",
                        "exit_error" => "fail",
                        _ => word,
                    };
                    program.push_str(replacement);
                    program.push(' ');
                }
            }
            program.push_str("fn main | : publish ;");
            let fs = source::parse(program.as_bytes()).unwrap();
            let mut vm = interpreter(&fs, 10_000);
            vm.bytes = program.as_bytes();
            for bytes in [&[fuel, 0, 0, 0, 0][..], b"", b"exists", b"create", b"write", b"rename"] {
                vm.allocate(bytes).unwrap();
            }
            let mut stack = Vec::new();
            let result = vm.function(fs.len() - 1, &mut [Word::default(); 64], ROOT_FRAME, &mut stack);
            if let Some(msg) = error {
                let reason = result.unwrap_err();
                assert!(reason.ends_with(&format!(": fail: {msg}")), "{reason}");
            } else {
                result.unwrap();
                assert_eq!(stack, [literal(0)]);
            }
            assert_eq!(String::from_utf8(vm.bytes(2).unwrap()).unwrap(), effects);
            assert_eq!(vm.heap.buffers()[1][0], u64::from(left));
            assert_eq!(vm.heap.buffers()[1][4], u64::from(retained));
        }
    }

    #[test]
    fn publication_claims_only_a_fresh_stage_and_charges_each_retry() {
        for no_leaf in [false, true] {
            Publication { no_leaf, occupied: !no_leaf, ..Default::default() }
                .check(1, 1, "D3", Some("output must be a fresh path"), false);
        }
        Publication { create_error: true, ..Default::default() }
            .check(1, 1, "D3S0CP", Some("create"), false);
        let retry = Publication { same: Some(0), collisions: 2, ..Default::default() };
        retry.check(0, 0, "D3S0", Some("step limit"), false);
        retry.check(1, 0, "D3S0S1C", Some("step limit"), false);
        retry.check(2, 0, "D3S0S1CS2CKW0W1W2W3R", None, false);
        Publication { collisions: 2, ..Default::default() }
            .check(1, 0, "D3S0CS1C", Some("step limit"), false);
        Publication { collisions: 1, create_error: true, ..Default::default() }
            .check(3, 2, "D3S0CS1CP", Some("create"), false);
        Publication::default().check(0, 0, "D3S0CKW0W1W2W3R", None, false);
    }

    #[test]
    fn publication_stops_at_first_failure_and_preserves_it_across_cleanup() {
        for cleanup_error in [false, true] {
            let mut written = String::from("D3S0CK");
            for i in 0..4 {
                written.push_str(&format!("W{i}"));
                Publication { write_error: Some(i), cleanup_error, ..Default::default() }
                    .check(0, 0, &format!("{written}XP"), Some("write"), cleanup_error);
            }
            Publication { rename_error: true, cleanup_error, ..Default::default() }
                .check(0, 0, &format!("{written}REXP"), Some("rename"), cleanup_error);
        }
    }

    fn front_id(functions: &[Function], prefix: &str) -> usize {
        functions.iter().position(|f| COMPILER[f.pos..].starts_with(prefix)).unwrap()
    }

    #[test]
    fn column_call_preserves_table_roles_and_argument_order() {
        use omega64lang_core::{control::Local, front_guard::*};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let tables = front_id(&fs, "fn sel_column_tables ");
        let accepted = |fs: &[Function]| check_column_call(fs,parent,tables,COMPILER.as_bytes());
        let run = |fs: &[Function]| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default(); 64];
            for word in &mut slots[..5] { *word = vm.allocate(&[]).unwrap(); }
            let mut stack = vec![literal(42)];
            vm.function(parent,&mut slots,ReplayFrame { pc: 6, base: 1, depth: 2 },&mut stack).unwrap();
            assert_eq!(stack,[literal(42),literal(0)]);
            let first = |slot: usize| {
                let table = &vm.heap.buffers()[slots[slot].value as usize];
                vm.bytes(table[0]).unwrap()
            };
            (first(25), first(26), slots[4])
        };
        let sum = b" ( sum000 ok bad )".to_vec();
        let add = b" ( add000 ok bad bad bad )".to_vec();
        assert_eq!(run(&fs),(sum.clone(),add.clone(),literal(5)));
        assert!(accepted(&fs));
        for pc in [3,6,9,12] {
            let Kind::Text { start, end } = fs[tables].code[pc].kind else { panic!() };
            assert!(!check_column_call(&fs,parent,tables,&COMPILER.as_bytes()[..end-1]));
            let mut bytes = COMPILER.as_bytes().to_vec();
            bytes[start+1] ^= 1;
            assert!(!check_column_call(&fs,parent,tables,&bytes));
        }
        let swap = |fs: &mut [Function], id: usize, a: usize, b: usize| {
            let x = fs[id].code[a].kind;
            fs[id].code[a].kind = fs[id].code[b].kind;
            fs[id].code[b].kind = x;
        };
        swap(&mut fs,parent,18,19);
        assert_eq!(run(&fs),(add.clone(),sum.clone(),literal(5)));
        let roles = accepted(&fs);
        swap(&mut fs,parent,18,19);
        swap(&mut fs,tables,3,6);
        assert_eq!(run(&fs),(sum.clone(),b" ( add000 bad ok bad bad )".to_vec(),literal(5)));
        let arguments = accepted(&fs);
        swap(&mut fs,tables,3,6);
        fs[parent].code[22].kind = Kind::Local(Local::Set(4));
        assert_eq!(run(&fs),(sum,add,literal(0)));
        assert_eq!((roles,arguments,accepted(&fs)),(false,false,false));
    }

    #[test]
    fn column_table_cost_and_fresh_strings() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let tables = front_id(&fs, "fn sel_column_tables ");
        // Three arguments, setup, sixteen visits and the final break and return.
        let ticks = 3 + 26 + 8*(310+320) + 9;
        for budget in [ticks-1,ticks] {
            let mut vm = interpreter(&fs,budget);
            vm.bytes = COMPILER.as_bytes();
            let guard = vm.allocate(b"keep").unwrap();
            let mut stack = vec![vm.allocate(&[]).unwrap(), vm.allocate(&[]).unwrap(),
                                 vm.allocate(&[]).unwrap()];
            let handles = stack.clone();
            let initial = vm.heap.buffers().len();
            let result = vm.call(parent,tables,ROOT_FRAME,&mut stack,|e| e);
            assert_eq!((vm.stats.ticks,vm.fuel),(budget,0));
            assert_eq!(vm.bytes(guard.value).unwrap(),b"keep");
            if budget < ticks {
                assert!(result.unwrap_err().contains("tick limit exceeded"));
                continue;
            }
            result.unwrap();
            assert_eq!(stack,[literal(0)]);
            let buffers = vm.heap.buffers();
            assert_eq!(buffers.len(),initial+6+16*4);
            for i in 0..16 {
                let op = initial+6+4*i;
                assert_eq!(buffers[handles[0].value as usize][i],(op+1) as u64);
                assert_eq!(buffers[handles[1].value as usize][i],op as u64);
                assert_eq!(buffers[op+1].len(),18);
                assert_eq!(buffers[op].len(),26);
            }
            // Each refresh after the first releases three cells, still charged.
            let charged = 4+72+16*68;
            let live = charged-15*3;
            assert_eq!(vm.heap.counters(),(live,live,charged));
        }
    }

    #[test]
    fn expanded_tables_keep_columns_and_feed_sum_digits() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let mut vm = interpreter(&fs,TICK_LIMIT);
        vm.bytes = COMPILER.as_bytes();
        let goal = vm.allocate(b"G").unwrap();
        let tables = [vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap()];
        let mut first = Vec::new();
        for (name,lengths) in [("fn sel_column_tables ",[16,16,16]),
                               ("fn sel_logic_tables ",[40,40,40]),
                               ("fn extra_tables ",[113,42,40])] {
            let mut stack = tables.to_vec();
            vm.call(parent,front_id(&fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
            assert_eq!(stack,[literal(0)]);
            let heap = vm.heap.buffers();
            let [sums,pairs,flags] = tables.map(|h| &heap[h.value as usize]);
            assert_eq!([sums.len(),pairs.len(),flags.len()],lengths);
            let before = (0..16).map(|i| {
                (sums[i],pairs[i],flags[i],vm.bytes(sums[i]).unwrap(),vm.bytes(pairs[i]).unwrap())
            }).collect::<Vec<_>>();
            if first.is_empty() { first = before; } else { assert_eq!(first,before,"{name}"); }
            assert_eq!(vm.bytes(goal.value).unwrap(),b"G");
            if name == "fn sel_column_tables " {
                vm.stats.columns = Some((tables[0].value,heap.len()));
            }
        }
        vm.stats.columns = None;

        // Build the literal for one digit directly from the three input bits.
        let digit = |a:u64,b:u64,c:u64,i:u32| {
            let (x,y,z) = ((a>>i)&1,(b>>i)&1,(c>>i)&1);
            let args = if (x+y+z)%2 == 0 { "ok bad" } else { "bad ok" };
            format!(" ( sum{x}{y}{z} {args} )")
        };
        let sums = tables[0];
        let read = |i:usize| vm.bytes(vm.heap.buffers()[sums.value as usize][i]).unwrap();
        for key in 0..64u64 {
            let (a,b,c) = (key>>4,(key>>2)&3,key&3);
            let want = digit(a,b,c,0)+&digit(a,b,c,1);
            assert_eq!(read(48+key as usize),want.as_bytes(),"pair {key}");
        }
        assert_eq!(read(112),digit(0,0,0,0).repeat(56).as_bytes());
        // Vary the neighbouring pairs. Every position sees all 64 keys.
        let packed = (0..64u64).map(|seed| {
            let (mut a,mut b,mut c) = (0,0,0);
            for j in 0..32 {
                let key = (seed + 13*j) % 64;
                a |= (key >> 4) << (2*j);
                b |= ((key >> 2) & 3) << (2*j);
                c |= (key & 3) << (2*j);
            }
            ("fn sum_word ",a,b,c,64u32)
        });
        for (caller,a,b,c,width) in [("fn clock_board ",91,1,91^1^92,8u32),
                                     ("fn sum_word ",1u64<<63,u64::MAX,0x5555_aaaa_5555_aaaa,64)]
            .into_iter().chain(packed) {
            let mut stack = vec![goal,sums,literal(a),literal(b),literal(c),literal(width as u64)];
            let before = vm.stats.ticks;
            vm.call(front_id(&fs,caller),front_id(&fs,"fn sum_digits "),ROOT_FRAME,&mut stack,|e| e).unwrap();
            assert_eq!(vm.stats.ticks-before,40*width as usize+15);
            assert_eq!(stack,[literal(0)]);
            let mut want = String::from("G");
            for i in 0..width { want.push_str(&digit(a,b,c,i)); }
            assert_eq!(vm.bytes(goal.value).unwrap(),want.as_bytes());
            assert!(vm.heap.cut(goal.value as usize,1));
        }
    }

    #[test]
    fn sum_digits_reads_even_widths_and_charges_the_last_guard() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs, "fn sum_digits ");
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let checked = |fs:&[Function]| omega64lang_core::front_guard::check_digit_code(fs,id);
        assert!(checked(&fs));
        let run = |fs:&[Function],width:usize,budget:usize,complete:bool| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let dst = vm.allocate(b"G").unwrap();
            let tab = [vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap()];
            for name in ["fn sel_column_tables ","fn sel_logic_tables ","fn extra_tables "] {
                let mut stack = tab.to_vec();
                vm.call(parent,front_id(fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
            }
            let mut slots = [Word::default();64];
            slots[..6].copy_from_slice(&[dst,tab[0],literal(1),literal(2),literal(4),literal(width as u64)]);
            let mut stack = vec![literal(42)];
            let before = vm.heap.counters();
            let start = vm.stats.ticks;
            vm.fuel = budget;
            let result = vm.function(id,&mut slots,ReplayFrame { pc:0, depth:2, base:1 },&mut stack);
            if complete {
                result.unwrap();
                assert_eq!(stack,[literal(42),literal(0)]);
            } else {
                assert!(result.unwrap_err().contains("tick limit exceeded"));
            }
            assert_eq!(vm.stats.ticks-start,budget);
            let word = vm.bytes(dst.value).unwrap();
            let produced = word.len()-1;
            assert_eq!(word[0],b'G');
            let (live,_,charged) = vm.heap.counters();
            assert_eq!((live-before.0,charged-before.2),(produced,produced));
            (word,slots[6].value)
        };
        for n in 0..=32 {
            let cost = 80*n+9;
            let (text,end) = run(&fs,2*n,cost,true);
            assert_eq!(end,2*n as u64);
            assert_eq!(text.len(),1+36*n);
            assert_eq!(run(&fs,2*n,cost-1,false),(text,end));
        }
        // The last cat has not yet committed. A short budget must
        // leave just three pairs for clock_board and 31 for sum_word.
        for n in [4,32] {
            let old = run(&fs,2*n-2,80*(n-1)+9,true);
            assert_eq!(run(&fs,2*n,80*n-8,false),old);
        }
        let (good,_) = run(&fs,8,329,true);
        for (pc,op) in [(9,Local::Get(3)),(16,Local::Get(2)),(24,Local::Get(3)),
                        (30,Local::Push(49))] {
            let save = fs[id].code[pc].kind;
            fs[id].code[pc].kind = Kind::Local(op);
            assert!(!checked(&fs));
            let (wrong,end) = run(&fs,8,329,true);
            assert_eq!((end,wrong.len()),(8,good.len()));
            assert_ne!(wrong,good);
            fs[id].code[pc].kind = save;
        }
        // Read overlapping pairs. A stride change that still
        // terminates must be rejected even if the resulting text is valid.
        fs[id].code[35].kind = Kind::Local(Local::Push(1));
        assert!(!checked(&fs));
        let (overlap,end) = run(&fs,8,649,true);
        assert_eq!((end,overlap.len()),(8,1+16*18));
    }

    #[test]
    fn logic_tables_distinguish_loop_bounds_and_equal_size_routes() {
        use omega64lang_core::control::Local;
        use omega64lang_core::front_guard::check_logic_code;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let id = front_id(&fs,"fn sel_logic_tables ");
        let run = |fs:&[Function],families:usize,pairs:usize,watch:bool| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let tables = [vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap()];
            let mut stack = tables.to_vec();
            vm.call(parent,front_id(fs,"fn sel_column_tables "),ROOT_FRAME,&mut stack,|e| e).unwrap();
            assert_eq!(stack,[literal(0)]);
            if watch { vm.stats.columns = Some((tables[0].value,vm.heap.buffers().len())); }
            let mut stack = tables.to_vec();
            vm.call(parent,id,ROOT_FRAME,&mut stack,|e| e).unwrap();
            assert_eq!(stack,[literal(0)]);
            assert_eq!(vm.stats.loop_visits[&fs[id].code[2].pos],families+1);
            assert_eq!(vm.stats.loop_visits[&fs[id].code[29].pos],families*(pairs+1));
            let heap = vm.heap.buffers();
            for h in tables { assert_eq!(heap[h.value as usize].len(),16+2*families*pairs); }
            let forms = heap[tables[0].value as usize].iter().skip(16)
                .map(|&h| vm.bytes(h).unwrap()).collect::<Vec<_>>();
            (forms,heap.to_vec(),vm.stats.column_pushes)
        };
        assert!(check_logic_code(&fs,parent,id));
        let (forms,heap,route) = run(&fs,3,4,true);
        assert_eq!(route,[0,0,1,1,2,2].repeat(12));
        for (pc,limit,families,pairs) in [(4,2,2,4),(31,3,3,3),(27,1,3,3)] {
            let saved = fs[id].code[pc].kind;
            fs[id].code[pc].kind = Kind::Local(Local::Push(limit));
            assert!(!check_logic_code(&fs,parent,id));
            run(&fs,families,pairs,false);
            fs[id].code[pc].kind = saved;
        }
        // Both writes use the identical handle. Even the full heap agrees.
        fs[id].code[90].kind = Kind::Local(Local::Get(1));
        fs[id].code[96].kind = Kind::Local(Local::Get(0));
        assert!(!check_logic_code(&fs,parent,id));
        let (_,same,other) = run(&fs,3,4,true);
        assert_eq!(same,heap);
        assert_eq!(other,[1,0,0,1,2,2].repeat(12));
        fs[id].code[90].kind = Kind::Local(Local::Get(0));
        fs[id].code[96].kind = Kind::Local(Local::Get(1));
        // Observe the raw VM before the independent publication guard.
        fs[id].code[4].kind = Kind::Local(Local::Push(4));
        fs[id].code[31].kind = Kind::Local(Local::Push(3));
        assert!(!check_logic_code(&fs,parent,id));
        let (wrong,_,_) = run(&fs,4,3,false);
        assert_eq!(wrong.len(),forms.len());
        assert_eq!(wrong.iter().zip(&forms).position(|(a,b)| a != b),Some(6));
    }

    #[test]
    fn borrow_entries_follow_the_guard_and_reach_the_sum_table() {
        use omega64lang_core::control::Local;
        use omega64lang_core::front_guard::check_borrow_code;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let id = front_id(&fs,"fn extra_tables ");
        let run = |fs:&[Function],count:usize,dest:u64| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let tables = [vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap()];
            for name in ["fn sel_column_tables ","fn sel_logic_tables "] {
                let mut stack = tables.to_vec();
                vm.call(parent,front_id(fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
                assert_eq!(stack,[literal(0)]);
            }
            let sizes = |vm:&Interpreter<'_>| tables.map(|w| vm.heap.buffers()[w.value as usize].len());
            assert_eq!(sizes(&vm),[40,40,40]);
            vm.stats.columns = Some((tables[0].value,vm.heap.buffers().len()));
            let mut stack = tables.to_vec();
            vm.call(parent,id,ROOT_FRAME,&mut stack,|e| e).unwrap();
            assert_eq!(stack,[literal(0)]);
            assert_eq!(vm.stats.loop_visits[&fs[id].code[22].pos],count+1);
            let mut route = vec![1,1];
            route.extend(vec![dest;count]);
            route.extend([0;65]);
            assert_eq!(vm.stats.column_pushes,route);
            let mut expected = [105,42,40];
            expected[dest as usize] += count;
            assert_eq!(sizes(&vm),expected);
        };
        assert!(check_borrow_code(&fs,id,COMPILER.as_bytes()));
        run(&fs,8,0);

        // Observe the raw VM at the first borrow guard. An independent
        // budget distinguishes the final append from the following push.
        let observe = |fs:&[Function],bytes:&[u8],budget:usize,pc:usize| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = bytes;
            let mut slots = [Word::default();64];
            for h in &mut slots[..3] { *h = vm.allocate(&[]).unwrap(); }
            for name in ["fn sel_column_tables ","fn sel_logic_tables "] {
                let mut stack = slots[..3].to_vec();
                vm.call(parent,front_id(fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
                assert_eq!(stack,[literal(0)]);
            }
            let input = slots;
            let n = vm.heap.buffers().len();
            let mut stack = vec![literal(42)];
            let frame = ReplayFrame { pc:0,depth:2,base:1 };
            let start = vm.stats.instructions;
            let before = vm.stats.ticks;
            vm.fuel = budget;
            let err = vm.function(id,&mut slots,frame,&mut stack).unwrap_err();
            let reason = if pc == 16 { "invalid get offset" } else { "tick limit exceeded" };
            assert_eq!(err,format!("fn {id}, source byte {}: {reason}",fs[id].code[pc].pos));
            assert_eq!(slots[..4],input[..4]);
            let pairs = &vm.heap.buffers()[slots[1].value as usize];
            if pc == 48 {
                assert_eq!(vm.stats.ticks-before,budget);
                assert_eq!(slots[4],literal((n+2) as u64));
                assert_eq!(stack,[literal(42)]);
                let sums = &vm.heap.buffers()[slots[0].value as usize];
                let digits_in_sums = fs[id].code[31].kind == Kind::Local(Local::Get(0));
                let suffix_in_pairs = fs[id].code[36].kind == Kind::Local(Local::Get(1));
                assert_eq!(&sums[40..],if digits_in_sums { &[48u64;3][..] } else { &[] });
                assert_eq!(&pairs[42..],if suffix_in_pairs {
                    b" ok bad )".map(u64::from).to_vec()
                } else { vec![] });
                assert_eq!(vm.heap.buffers()[slots[2].value as usize].len(),40);
                return vm.bytes(slots[4].value).unwrap();
            }
            assert_eq!(slots[4],literal((n+1) as u64));
            assert_eq!(pairs[40],n as u64);
            if pc == 22 {
                assert_eq!(pairs[41],(n+1) as u64);
                assert_eq!(stack,[literal(42)]);
                assert_eq!(vm.stats.ticks-before,budget);
                if budget == 948 { assert_eq!(vm.stats.instructions-start,543+1); }
            } else { assert_eq!(pairs.len(),41); }
            vm.bytes(slots[4].value).unwrap()
        };
        let bytes = COMPILER.as_bytes();
        assert_eq!(observe(&fs,bytes,947,21),b" ok".repeat(44));
        assert_eq!(observe(&fs,bytes,948,22),b" ok".repeat(44));
        // Stop before either load of the first publication. The VM runs
        // without the column guard so misdirected writes remain visible.
        let at_load = 948+8+5+129+2+17+2+12+2;
        assert_eq!(observe(&fs,bytes,at_load,48),b" ( borrow000 ok bad )");
        for (pc,op,wrong) in [
            (31,Local::Get(0),&b" ( borrow ok bad )"[..]),
            (36,Local::Get(1),b" ( borrow000"),
            (39,Local::Push(9),b" ( borrow000 bad ok )"),
        ] {
            let saved = fs[id].code[pc].kind;
            fs[id].code[pc].kind = Kind::Local(op);
            assert!(!check_borrow_code(&fs,id,bytes));
            assert_eq!(observe(&fs,bytes,at_load,48),wrong);
            fs[id].code[pc].kind = saved;
        }
        let Kind::Text { start, .. } = fs[id].code[1].kind else { panic!() };
        let mut changed = bytes.to_vec();
        changed[start+2] = b'x';
        assert!(!check_borrow_code(&fs,id,&changed));
        assert_eq!(observe(&fs,&changed,948,22),b" ox".repeat(44));
        for (size,reps) in [(129,43),(135,45)] {
            fs[id].code[8].kind = Kind::Local(Local::Push(size));
            assert!(!check_borrow_code(&fs,id,bytes));
            assert_eq!(observe(&fs,bytes,24+21*reps,22),b" ok".repeat(reps));
        }
        fs[id].code[8].kind = Kind::Local(Local::Push(132));
        fs[id].code[15].kind = Kind::Local(Local::Push(41));
        assert!(!check_borrow_code(&fs,id,bytes));
        assert!(observe(&fs,bytes,948,16).is_empty());
        fs[id].code[15].kind = Kind::Local(Local::Push(40));
        for (pc,op,count,dest) in [(24,Local::Push(7),7,0),(24,Local::Push(9),9,0),
                                    (48,Local::Get(1),8,1)] {
            let saved = fs[id].code[pc].kind;
            fs[id].code[pc].kind = Kind::Local(op);
            assert!(!check_borrow_code(&fs,id,COMPILER.as_bytes()));
            run(&fs,count,dest);
            fs[id].code[pc].kind = saved;
        }
    }

    #[test]
    fn extra_tables_builds_pairs_then_clock_padding() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn extra_tables ");
        let accepted = |fs:&[Function]| omega64lang_core::front_guard::check_sum_code(fs,id);
        assert!(accepted(&fs));
        let ticks = 2 + 64*122 + 8 + 5 + 28*25 + 8 + 5 + 1;
        let run = |fs:&[Function], budget| {
            let mut vm = interpreter(fs,budget);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(&[]).unwrap();
            slots[3] = literal(8);
            let mut stack = vec![literal(42)];
            for i in 0..48u8 {
                stack.push(slots[0]);
                stack.push(vm.allocate(&[b'A'+i]).unwrap());
                vm.step(Kind::Op(16),1,&mut [],&mut stack).unwrap();
            }
            let before = vm.heap.buffers().len();
            let at = vm.stats.ticks;
            vm.fuel = budget;
            let result = vm.function(id,&mut slots,ReplayFrame { pc:56, depth:2, base:1 },&mut stack);
            assert_eq!(vm.stats.ticks-at,budget);
            if budget < ticks {
                assert!(result.unwrap_err().contains("tick limit exceeded"));
            } else {
                result.unwrap();
                assert_eq!(stack,[literal(42),literal(0)]);
            }
            assert_eq!(vm.stats.loop_visits[&fs[id].code[58].pos],65);
            assert_eq!(vm.stats.loop_visits[&fs[id].code[123].pos],29);
            let table = &vm.heap.buffers()[slots[0].value as usize];
            assert_eq!(vm.heap.buffers().len(),before+65);
            for (i,h) in table.iter().skip(48).enumerate() {
                assert_eq!(*h as usize,before+i);
            }
            table.iter().map(|&h| vm.bytes(h).unwrap()).collect::<Vec<_>>()
        };
        let good = run(&fs,ticks);
        assert_eq!(good.len(),113);
        for k in 0..64 {
            for j in 0..2 {
                let select = |n| ((k >> n) % 2usize) as u8;
                let digit = 4*select(4+j)+2*select(2+j)+select(j);
                assert_eq!(good[48+k][j],b'A'+digit);
            }
        }
        assert_eq!(good[112],vec![b'A';56]);
        assert_eq!(run(&fs,ticks-2),good[..112]);
        for (pc,op,bad) in [(103,Local::Get(6),49),(108,Local::Get(5),49),(132,Local::Push(49),112)] {
            let saved = fs[id].code[pc].kind;
            fs[id].code[pc].kind = Kind::Local(op);
            assert!(!accepted(&fs));
            let wrong = run(&fs,ticks);
            assert_eq!(wrong.len(),113);
            assert_eq!(wrong.iter().zip(&good).position(|(x,y)| x != y),Some(bad));
            fs[id].code[pc].kind = saved;
        }
    }

    #[test]
    fn guarded_buffer_dispatch_distinguishes_rejection_delegation_and_output_fault() {
        use omega64lang_core::front_guard::column_buffer_step;
        let mut vm = interpreter(&[],TICK_LIMIT);
        let t = vm.allocate(&[]).unwrap();
        let u = vm.allocate(&[]).unwrap();
        vm.allocate(&[]).unwrap();
        let limit = vm.heap.buffers().len();
        let mut stack = vec![literal(42),u,t];
        let mut fuel = 3;
        let before = vm.heap.buffers().to_vec();
        let dispatch = |kind,vm:&mut Interpreter<'_>,stack:&mut Vec<Word>,fuel:&mut usize|
            column_buffer_step(kind,b"xy",&mut vm.heap,stack,1,fuel,t.value,limit);
        assert_eq!(dispatch(Kind::Op(16),&mut vm,&mut stack,&mut fuel),Err(()));
        assert_eq!(dispatch(Kind::Op(0),&mut vm,&mut stack,&mut fuel),Ok(None));
        assert_eq!(vm.heap.buffers(),before);
        assert_eq!(stack,[literal(42),u,t]);
        assert_eq!(fuel,3);
        stack.truncate(1);
        let text = Kind::Text { start:0,end:2 };
        assert_eq!(dispatch(text,&mut vm,&mut stack,&mut fuel),Ok(Some(Ok(()))));
        assert_eq!(stack,[literal(42),literal(limit as u64)]);
        assert_eq!(fuel,2);
        let mut exhausted = 0;
        assert_eq!(dispatch(text,&mut vm,&mut stack,&mut exhausted),
                   Ok(Some(Err(DataFault::Output(Fault::Fuel)))));
        assert_eq!(&vm.heap.buffers()[limit..],&[vec![120,121],vec![120,121]]);
        assert_eq!(stack,[literal(42),literal(limit as u64)]);
        assert_eq!(exhausted,0);
    }

    #[test]
    fn expansion_reaches_sum_suffix_through_real_parent_and_nested_calls() {
        use omega64lang_core::control::Local;
        use omega64lang_core::front_guard::{check_board_suffix,check_extra_call,check_logic_code};
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let extra = front_id(&fs,"fn extra_tables ");
        let frame = ReplayFrame {pc:6,base:1,depth:2};
        fn setup(fs:&[Function]) -> (Interpreter<'_>,[Word;64],Vec<Word>) {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            for word in &mut slots[..5] { *word = vm.allocate(&[]).unwrap(); }
            (vm,slots,vec![literal(42)])
        }
        // Independently measure the two helpers, excluding the verified
        // 8537 ticks from the first reset through the end of extra_tables.
        let (mut parts,mut args,mut stack) = setup(&fs);
        for w in &mut args[22..28] { *w = parts.allocate(&[]).unwrap(); }
        let logic = front_id(&fs,"fn sel_logic_tables ");
        let mut logic_cost = 0;
        let mut spent = 0;
        for name in ["fn sel_column_tables ","fn sel_logic_tables ","fn extra_tables "] {
            stack.extend_from_slice(&args[25..28]);
            let before = parts.stats.ticks;
            parts.call(parent,front_id(&fs,name),frame,&mut stack,|e| e).unwrap();
            assert_eq!(stack.pop(),Some(literal(0)));
            if name == "fn sel_logic_tables " { logic_cost = parts.stats.ticks-before; }
            if name != "fn sel_column_tables " { spent += parts.stats.ticks-before; }
        }
        // PC 6..23 costs 5101. Two triples of local reads and one drop
        // remain in the parent. Each call already accounts for its arguments.
        let cost = 5101 + 6 + 2 + spent - 8537;
        let pause = |fs:&[Function],after:usize,id:usize,pc:usize,expected:&[Word]| {
            let (mut vm,mut slots,mut stack) = setup(fs);
            let budget = 5101+3+logic_cost+after;
            vm.fuel = budget;
            let err = vm.function(parent,&mut slots,frame,&mut stack).unwrap_err();
            let why = if pc == 31 { "tick limit exceeded while entering function" }
                      else { "tick limit exceeded" };
            assert_eq!(err,format!("fn {id}, source byte {}: {why}",fs[id].code[pc].pos));
            assert_eq!((vm.fuel,vm.stats.ticks),(0,budget));
            assert_eq!(stack,expected);
            assert_eq!(slots[25..28],args[25..28]);
            for h in &args[25..28] { assert_eq!(vm.heap.buffers()[h.value as usize].len(),40); }
        };
        assert!(check_extra_call(&fs,parent,extra));
        pause(&fs,0,parent,27,&[literal(42),literal(0)]);
        pause(&fs,2,parent,28,&[literal(42)]);
        pause(&fs,5,parent,31,&[literal(42),args[25],args[26],args[27]]);
        pause(&fs,8,extra,0,&[literal(42)]);
        let run = |fs:&[Function],split:bool| {
            let (mut vm,mut slots,mut stack) = setup(fs);
            let mut start = frame;
            vm.fuel = cost;
            if split {
                vm.fuel = 5101;
                let err = vm.function(parent,&mut slots,start,&mut stack).unwrap_err();
                assert!(err.ends_with(&format!("source byte {}: tick limit exceeded",
                    fs[parent].code[23].pos)),"{err}");
                assert_eq!(stack,[literal(42)]);
                assert_eq!(vm.stats.ticks,5101);
                assert_eq!(slots[25..28],args[25..28]);
                vm.fuel = cost-5101;
                vm.stats.columns = Some((slots[25].value,vm.heap.buffers().len()));
                start.pc = 23;
            }
            let err = vm.function(parent,&mut slots,start,&mut stack).unwrap_err();
            assert!(err.ends_with(&format!("source byte {}: tick limit exceeded",
                fs[extra].code[56].pos)),"{err}");
            assert_eq!((vm.fuel,vm.stats.ticks),(0,cost));
            assert_eq!(stack,[literal(42)]);
            assert_eq!(slots[25..28].iter().map(|w| vm.heap.buffers()[w.value as usize].len())
                .collect::<Vec<_>>(),[48,42,40]);
            assert!(check_board_suffix(&vm.heap,slots[26].value));
            ((vm.heap.buffers().to_vec(),vm.heap.counters(),slots,stack),vm.stats.column_pushes)
        };
        let (state,route) = run(&fs,true);
        assert_eq!(state,run(&fs,false).0);
        let mut want = [0,0,1,1,2,2].repeat(12);
        want.extend([1,1]);
        want.extend([0;8]);
        assert_eq!(route,want);

        // The parent drops this word, so the final heap cannot detect it.
        let mut altered = source::parse(COMPILER.as_bytes()).unwrap();
        altered[logic].code[122].kind = Kind::Local(Local::Push(1));
        assert!(!check_logic_code(&altered,parent,logic));
        pause(&altered,0,parent,27,&[literal(42),literal(1)]);
        assert_eq!(state,run(&altered,false).0);
        altered[logic].code[122].kind = Kind::Local(Local::Push(0));
        altered[parent].code[28].kind = Kind::Local(Local::Get(26));
        assert!(!check_extra_call(&altered,parent,extra));
        pause(&altered,5,parent,31,&[literal(42),args[26],args[26],args[27]]);

        // sel_logic_tables pushes the same word twice into both tables.
        // Swapping its arguments changes the route but neither table.
        let mut swapped = source::parse(COMPILER.as_bytes()).unwrap();
        let code = &mut swapped[parent].code;
        let first = code[23].kind;
        code[23].kind = code[24].kind;
        code[24].kind = first;
        let (same,other) = run(&swapped,true);
        assert_eq!(state,same);
        assert_eq!(&other[..6],&[1,1,0,0,2,2]);
        assert_eq!(&other[72..],&route[72..]);
        assert_ne!(route,other);
    }

    #[test]
    fn parent_runs_both_table_extensions_under_one_watch() {
        use omega64lang_core::front_guard::check_board_suffix;
        let run = |src:&str,watch:bool,fault:bool| {
            let fs = source::parse(src.as_bytes()).unwrap();
            let find = |name:&str| fs.iter().position(|f| src[f.pos..].starts_with(name)).unwrap();
            let parent = find("fn sel_column_proofs ");
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = src.as_bytes();
            let mut slots = [Word::default();64];
            for word in &mut slots[..5] { *word = vm.allocate(&[]).unwrap(); }
            for word in &mut slots[22..28] { *word = vm.allocate(&[]).unwrap(); }
            let mut stack = vec![literal(42)];
            stack.extend_from_slice(&slots[25..28]);
            let frame = ReplayFrame { pc:21,base:1,depth:2 };
            vm.call(parent,find("fn sel_column_tables "),frame,&mut stack,|e| e).unwrap();
            assert_eq!(stack.pop(),Some(literal(0)));
            let u = slots[26].value;
            if watch { vm.stats.columns = Some((slots[25].value,vm.heap.buffers().len())); }
            let result = vm.function(parent,&mut slots,ReplayFrame { pc:23,..frame },&mut stack);
            if fault {
                let err = result.unwrap_err();
                assert!(err.ends_with("invalid table extension by Op(15)"),"{err}");
                assert_eq!(vm.heap.buffers()[u as usize].len(),40);
            } else {
                result.unwrap();
                assert_eq!(stack,[literal(42),literal(0)]);
                assert_eq!(slots[25..28].iter().map(|w| vm.heap.buffers()[w.value as usize].len())
                    .collect::<Vec<_>>(),[113,42,40]);
                assert!(check_board_suffix(&vm.heap,u));
            }
            (vm.heap.buffers().to_vec(),vm.heap.counters(),vm.stats.ticks,vm.fuel,stack,slots)
        };
        assert_eq!(run(COMPILER,true,false),run(COMPILER,false,false));
        let bad = COMPILER.replacen("pairs ` ok` push buf >term",
            "pairs 26 get 8 49 put pairs ` ok` push buf >term",1);
        run(&bad,true,true);
    }

    #[test]
    fn table_publication_checks_content_and_protects_the_referenced_bytes() {
        use omega64lang_core::front_guard::{check_board_suffix,check_column_extension};
        let build = |src:&str, watch:bool, stop:Option<(u64,usize)>| {
            let fs = source::parse(src.as_bytes()).unwrap();
            let find = |name:&str| fs.iter().position(|f| src[f.pos..].starts_with(name)).unwrap();
            let parent = find("fn sel_column_proofs ");
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = src.as_bytes();
            let args = vec![literal(42),vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap(),
                                vm.allocate(&[]).unwrap()];
            let root = ReplayFrame { base: 1, depth: 2, ..ROOT_FRAME };
            let t = args[1].value;
            let u = args[2].value;
            let mut stack = args.clone();
            vm.call(parent,find("fn sel_column_tables "),root,&mut stack,|e| e).unwrap();
            let limit = vm.heap.buffers().len();
            if watch { vm.stats.columns = Some((t,limit)); }
            for name in ["fn sel_logic_tables ","fn extra_tables "] {
                stack.clone_from(&args);
                let r = vm.call(parent,find(name),root,&mut stack,|e| e);
                if let Err(msg) = r {
                    let (op,len) = stop.expect(&msg);
                    assert!(msg.ends_with(&format!("invalid table extension by Op({op})")),"{msg}");
                    let a = &vm.heap.buffers()[u as usize];
                    assert_eq!(a.len(),len);
                    if op == 15 {
                        assert_eq!(vm.bytes(a[26]).unwrap(),b" ( union01 bad ok )");
                    }
                    return;
                }
                assert_eq!(stack,[literal(42),literal(0)]);
            }
            assert!(stop.is_none());
            assert_eq!(check_board_suffix(&vm.heap,u),watch);
            if watch {
                let a = &vm.heap.buffers()[u as usize];
                for k in [24,26,28,30,40,41] {
                    let src = literal(a[k]);
                    for op in [15,16,17,18,21] {
                        let mut write = vec![literal(42),src,literal(0)];
                        if op == 15 { write.push(literal(0)); }
                        let check = |base| check_column_extension(Kind::Op(op),&write,base,t,limit,&vm.heap);
                        assert!(!check(1));
                        assert!(check(2)); // Caller owns the destination word. No store can run.
                    }
                    assert!(check_column_extension(Kind::Op(14),&[src,literal(0)],0,t,limit,&vm.heap));
                }
                assert!(!check_column_extension(Kind::Op(16),&args,0,u64::MAX,limit,&vm.heap));
            }
        };
        build(COMPILER,true,None);
        for (old,new,op,len) in [
            ("form name cat form digits cat",
             "form name cat family 1 eq i 1 eq meet if form `10` cat else form digits cat end",16,26),
            ("pairs ` ok` push buf >term","pairs ` ox` push buf >term",16,40),
            ("term pairs 40 get cat end","term ` ox` cat end",16,41),
            ("pairs ` ok` push buf >term","pairs 26 get 8 49 put pairs ` ok` push buf >term",15,40),
        ] {
            let src = COMPILER.replacen(old,new,1);
            assert_ne!(src,COMPILER);
            build(&src,false,None);
            build(&src,true,Some((op,len)));
        }
    }

    #[test]
    fn table_extension_checks_writes_before_they_reach_the_heap() {
        let anchor = "pairs ` ok` push buf >term";
        for (write,op) in [
            ("sums 0 sums 0 get put",15),
            ("pairs 0 get 0 pairs 0 get 0 get put",15),
            ("flags flags len cut",18),
            ("sums sums 0 get push",16),
            ("pairs sums push",16),
            ("flags 4 push",16),
        ] {
            let src = COMPILER.replacen(anchor,&format!("{write} {anchor}"),1);
            let fs = source::parse(src.as_bytes()).unwrap();
            let find = |name:&str| fs.iter().position(|f| src[f.pos..].starts_with(name)).unwrap();
            let parent = find("fn sel_column_proofs ");
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = src.as_bytes();
            // Keep a suspended caller word below every operand in the extensions.
            let mut stack = vec![literal(42),vm.allocate(&[]).unwrap(),vm.allocate(&[]).unwrap(),
                                 vm.allocate(&[]).unwrap()];
            let root = ReplayFrame { base: 1, depth: 2, ..ROOT_FRAME };
            let args = stack.clone();
            vm.call(parent,find("fn sel_column_tables "),root,&mut stack,|e| e).unwrap();
            vm.stats.columns = Some((args[1].value,vm.heap.buffers().len()));
            stack = args.clone();
            vm.call(parent,find("fn sel_logic_tables "),root,&mut stack,|e| e).unwrap();
            let saved = vm.heap.buffers().to_vec();
            stack = args.clone();
            let err = vm.call(parent,find("fn extra_tables "),root,&mut stack,|e| e).unwrap_err();
            assert!(err.ends_with(&format!("invalid table extension by Op({op})")),"{err}");
            assert_eq!(vm.heap.buffers(),saved);
            if op != 16 {
                vm.stats.columns = None;
                stack = args;
                vm.call(parent,find("fn extra_tables "),root,&mut stack,|e| e).unwrap();
                for t in 1..=3 { assert_eq!(vm.heap.buffers()[t][..40],saved[t]); }
            }
        }
    }

    #[test]
    fn column_call_checks_emitted_digits_operator_and_result() {
        use omega64lang_core::{control::Local, front_guard::check_column_call};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let tables = front_id(&fs, "fn sel_column_tables ");
        let pair = front_id(&fs, "fn sel_pair ");
        let run = |fs: &[Function]| {
            let mut vm = interpreter(fs, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let mut stack = vec![vm.allocate(&[]).unwrap(), vm.allocate(&[]).unwrap(),
                                 vm.allocate(&[]).unwrap()];
            let handles = stack.clone();
            vm.call(parent,tables,ROOT_FRAME,&mut stack,|e| e).unwrap();
            let read = |table: usize, i: usize| {
                let h = vm.heap.buffers()[handles[table].value as usize][i];
                String::from_utf8(vm.bytes(h).unwrap()).unwrap()
            };
            (0..16).map(|i| (read(0,i),read(1,i))).collect::<Vec<_>>()
        };
        let accepted = |fs: &[Function]| check_column_call(fs,parent,tables,COMPILER.as_bytes());
        let original = run(&fs);
        for (i,(witness,sound)) in original.iter().enumerate() {
            let (a,b,c) = (((i>>2)&1) as i32, ((i>>1)&1) as i32, (i&1) as i32);
            let (name,n) = if i < 8 { ("add",a+b+c) } else { ("sub",a-b-c) };
            let bit = n.rem_euclid(2) as usize;
            let mut args = ["bad";4];
            args[2*bit + usize::from(!(0..2).contains(&n))] = "ok";
            let digits = i%8;
            assert_eq!(witness, &format!(" ( sum{digits:03b} {} )",["ok bad","bad ok"][bit]));
            assert_eq!(sound, &format!(" ( {name}{digits:03b} {} )",args.join(" ")));
        }
        assert!(accepted(&fs));
        let mut missed = Vec::new();
        for (id,pc,kind,row) in [
            (tables,80,Kind::Local(Local::Push(2)),0),
            (tables,75,Kind::Local(Local::Get(13)),1),
            (tables,61,fs[tables].code[72].kind,8),
            (tables,90,fs[tables].code[91].kind,0),
            (tables,95,Kind::Local(Local::Get(12)),0),
            (pair,7,Kind::Local(Local::Get(3)),0),
        ] {
            let old = std::mem::replace(&mut fs[id].code[pc].kind,kind);
            let changed = run(&fs);
            assert_ne!(changed[row],original[row],"unchanged row {row} at {id}/{pc}");
            if accepted(&fs) { missed.push((id,pc,changed[row].clone())); }
            fs[id].code[pc].kind = old;
        }
        assert!(missed.is_empty(),"accepted changed strings {missed:?}");
    }

    #[test]
    fn column_loop_checks_count_order_and_return() {
        use omega64lang_core::{control::Local, front_guard::check_column_math};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let tables = front_id(&fs, "fn sel_column_tables ");
        let run = |fs: &[Function], indices: std::ops::Range<usize>, stride, returned| {
            let mut vm = interpreter(fs, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let mut stack = vec![vm.allocate(&[]).unwrap(), vm.allocate(&[]).unwrap(),
                                 vm.allocate(&[]).unwrap()];
            let handles = stack.clone();
            vm.call(parent,tables,ROOT_FRAME,&mut stack,|e| e).unwrap();
            assert_eq!(stack, [literal(returned)]);
            let expected: Vec<_> = indices.step_by(stride).map(|i| {
                let (a,b,c) = (((i >> 2) & 1) as i32, ((i >> 1) & 1) as i32, (i & 1) as i32);
                let value = if i < 8 { a+b+c } else { a-b-c };
                (2*value.rem_euclid(2) + i32::from(!(0..2).contains(&value))) as u64
            }).collect();
            for h in &handles[..2] {
                assert_eq!(vm.heap.buffers()[h.value as usize].len(),expected.len());
            }
            assert_eq!(vm.heap.buffers()[handles[2].value as usize],expected);
        };
        run(&fs,0..16,1,0);
        assert!(check_column_math(&fs,tables));
        for (pc,val,limit,stride,returned) in [(18,15,15,1,0),(120,2,16,2,0),(124,1,16,1,1)] {
            let old = std::mem::replace(&mut fs[tables].code[pc].kind,Kind::Local(Local::Push(val)));
            run(&fs,0..limit,stride,returned);
            assert!(!check_column_math(&fs,tables),"accepted changed loop at PC {pc}");
            fs[tables].code[pc].kind = old;
        }
    }

    // Use the independent restoring divider for flags. Only the nested
    // trial and guard calls are measured separately from the parent.
    fn clock_expected(fs:&[Function],x:u64,y:u64) -> (usize,usize,Vec<u8>,Vec<String>) {
        let clock = front_id(fs,"fn clock_board ");
        let trial = front_id(fs,"fn clock_trials ");
        let guard = front_id(fs,"fn guard_set ");
        let (mut a,mut b,mut n,mut odd) = (x,y,0,1);
        let mut text = String::from("N");
        let mut guards = 0;
        while b != 0 {
            if n < 2 {
                let mut vm = interpreter(fs,TICK_LIMIT);
                let mut stack = vec![literal(0),literal(b)];
                vm.call(clock,guard,ROOT_FRAME,&mut stack,|e| e).unwrap();
                guards += vm.stats.ticks;
            }
            odd &= b;
            (a,b) = (b,a%b);
            text.push_str(&format!(" {b}"));
            n += 1;
        }
        let first = if n < 28 {
            let mut vm = interpreter(fs,TICK_LIMIT);
            let mut stack = vec![literal(x),literal(y),literal(n as u64)];
            vm.call(clock,trial,ROOT_FRAME,&mut stack,|e| e).unwrap();
            11 + vm.stats.ticks
        } else { 9 };
        let last = if n < 3 { 19 + guards + 3*(n-1) } else { 23 + 7*(odd==0) as usize };
        let (_,columns) = crate::meter::tick_columns(x,y,n as u64);
        (n,first+last,text.into_bytes(),columns)
    }

    fn scalar_final(a:u64,b:u64,short:bool) -> (u64,u64,usize) {
        // Independent restoring division up to (but excluding) the final subtraction.
        let mut n=0;
        for i in (0..64).rev() {
            n=(n<<1)|((a>>i)&1);
            if i>0 && n>=b {n-=b;}
        }
        let mut borrow=0;
        let mut flags=0u64;
        for j in 0..64 {
            let x=(n>>j)&1;
            let y=(b>>j)&1;
            let slot=8+4*x+2*y+borrow;
            if short || matches!(slot,12|13|15) {flags|=1<<slot;}
            borrow=u64::from(x<y+borrow);
        }
        let cost=36+7*flags.count_ones() as usize
            + if short {6+139-5*((flags>>9)&1) as usize} else {37};
        (n,flags,cost)
    }

    #[test]
    fn final_trial_matches_scalar_borrows_and_exact_cost() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let trial = front_id(&fs,"fn clock_trials ");
        let used = front_id(&fs,"fn div_used ");
        let checked = |fs:&[Function]| omega64lang_core::front_guard::check_clock_final(fs,trial,used);
        assert!(checked(&fs),"{:?}",&fs[trial].code[52..116]);
        let run = |fs:&[Function],a:u64,b:u64,short:bool,sel:u64| {
            let (n,flags,cost)=scalar_final(a,b,short);
            let mut vm=interpreter(fs,cost);
            let mut slots=[Word::default();64];
            slots[3]=literal(a);
            slots[4]=literal(b);
            slots[8]=literal(sel);
            slots[10]=literal(u64::from(short));
            let mut stack=vec![literal(42)];
            let err=vm.function(trial,&mut slots,ReplayFrame{pc:52,depth:2,base:1},&mut stack)
                .unwrap_err();
            let pos=fs[trial].code[116].pos;
            assert!(err.contains(&format!("fn {trial}, source byte {pos}: tick limit exceeded")),
                "{a}/{b}, short={short}, flags={flags:x}, cost={cost}: {err}");
            assert_eq!(vm.stats.ticks,cost);
            assert_eq!(stack,[literal(42)]);
            assert_eq!((slots[3].value,slots[4].value),(a,b));
            assert_eq!((slots[6].value,slots[7].value),(n,n.wrapping_sub(b)));
            (slots[8].value,sel|flags)
        };
        for (a,b) in (0..64).flat_map(|a|(1..32).map(move |b|(a,b))).chain([
            (u64::MAX,1),(u64::MAX,1<<63),(1<<63,u64::MAX),(0,u64::MAX),
            (13835058055282163714,9223372036854775809),(914,265),(203,895),
        ]) {
            for short in [false,true] {
                for sel in [0,0xf700_0000_0000_4f03] {
                    let (got,want)=run(&fs,a,b,short,sel);
                    assert_eq!(got,want,"{a}/{b}, short={short}");
                }
            }
        }
        // Clearing a flag literal changes the output without changing the charge.
        for (pc,a,b) in [(93,7,59),(102,2,5),(111,2,3)] {
            let old=std::mem::replace(&mut fs[trial].code[pc].kind,Kind::Local(Local::Push(0)));
            let (got,want)=run(&fs,a,b,false,0);
            assert_ne!(got,want,"PC {pc}");
            assert!(!checked(&fs));
            fs[trial].code[pc].kind=old;
        }
    }

    #[test]
    fn three_paths_include_only_actual_proper_prefixes() {
        use omega64lang_core::control::Local;
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let checked=|fs:&[Function]| omega64lang_core::front_guard::check_slots_run(fs,id,neg);
        assert!(checked(&fs),"{:?}",&fs[id].code[..103]);
        let run=|fs:&[Function],a:u64,seed:u64| {
            let p=a>>1;
            let count=(64-p.leading_zeros()) as usize;
            let sparse=(p & !(p>>1)).count_ones()>=2;
            let low=p & p.wrapping_neg();
            let middle=if sparse { 44*count+10 } else {
                // Three tests (including the not call), then zero or more stores.
                23 + 7*usize::from(p!=0) + 7*usize::from(p!=low)
                    + if low<=1 {0} else if p%6==0 {14} else {21+7*usize::from(low>2)}
            };
            let ticks=38+middle+15+7*usize::from(a>>63==0);
            let mut want=seed;
            for j in 1..64 {want|=scalar_final(a>>j,3,true).1;}
            let mut got=0;
            for budget in [ticks,ticks-1] {
                let mut vm=interpreter(fs,budget);
                let mut slots=[Word::default();64];
                slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(3),literal(0)]);
                let mut stack=vec![literal(42)];
                let res=vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
                if budget==ticks {
                    res.unwrap();
                    assert_eq!((stack.len(),stack[0]),(2,literal(42)));
                    got=stack[1].value;
                } else {
                    let pos=fs[id].code[100].pos;
                    let err=res.unwrap_err();
                    assert!(err.contains(&format!("fn {id}, source byte {pos}: tick limit exceeded")),
                        "{a} at {budget}: {err}");
                    assert_eq!(stack,[literal(42)]);
                }
                assert_eq!(vm.stats.ticks,budget);
                assert_eq!(vm.stats.loop_visits.get(&fs[id].code[20].pos).copied(),sparse.then_some(count+1));
                assert_eq!(slots[13].value,if sparse {0} else {p});
            }
            (got,want)
        };
        let mut residues=0;
        for a in (0..512u64).chain([1<<63|2,1<<63|10,u64::MAX-4,0xaaaa_aaaa_aaaa_aaaa]) {
            let p=a>>1;
            if (p & !(p>>1)).count_ones() < 2 {continue;}
            residues|=1<<(p%6);
            for seed in [0,0x8000_0000_0000_8107] {
                let (got,want)=run(&fs,a,seed);
                assert_eq!(got,want,"{a} with seed {seed:#x}");
            }
        }
        assert_eq!(residues,63);
        // p is zero or one of the 63*64/2 contiguous runs in a>>1.
        let runs=(1..=63).flat_map(|n| (0..=63-n).map(move |lo| ((1u64<<n)-1)<<lo));
        for p in std::iter::once(0).chain(runs) {
            for a in [p<<1,(p<<1)|1] {
                for seed in [0,0x8000_0000_0000_8107] {
                    let (got,want)=run(&fs,a,seed);
                    assert_eq!(got,want,"run {a} with seed {seed:#x}");
                }
            }
        }
        for (pc,a) in [(47,2),(57,6),(70,4),(78,8),(84,12),(84,3u64<<62)] {
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(0)));
            assert!(!checked(&fs));
            let (got,want)=run(&fs,a,0);
            // For 12 the zero-prefix epilogue masks the loss at PC 84.
            if a==12 {assert_eq!(got,want);} else {assert_ne!(got,want,"pc {pc}");}
            fs[id].code[pc].kind=old;
        }
        for (pc,kind) in [(5,Kind::Local(Local::Push(4))),(21,Kind::Local(Local::Get(1))),
            (27,Kind::Local(Local::Push(0))),(29,Kind::Local(Local::Push(5))),
            (39,Kind::Local(Local::Push(2))),(91,Kind::Local(Local::Push(62))),
            (96,Kind::Local(Local::Push(0))),(100,Kind::Local(Local::Get(1)))] {
            let old=std::mem::replace(&mut fs[id].code[pc].kind,kind);
            assert!(!checked(&fs));
            if pc==27 || pc==96 {
                let (got,want)=run(&fs,10,0);
                assert_ne!(got,want);
            }
            fs[id].code[pc].kind=old;
        }
    }

    #[test]
    fn single_bit_divisors_reuse_the_final_trial() {
        use omega64lang_core::control::Local;
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let check=|fs:&[Function]| omega64lang_core::front_guard::check_slots_power(fs,id,neg);
        assert!(check(&fs),"{:?}",&fs[id].code[103..186]);
        let run=|fs:&[Function],a:u64,b:u64,seed:u64| {
            let p=a>>1;
            let ticks=41 + 7*usize::from(p!=0) + if b==1 {
                16 + 7*usize::from(a!=u64::MAX)
            } else {
                68 + 7*usize::from(b!=2 || a!=u64::MAX)
                    + 7*usize::from(p>=b) + 7*usize::from(b>>63==0)
            };
            let mut got=0;
            for budget in [ticks,ticks-1] {
                let mut vm=interpreter(fs,budget);
                let mut slots=[Word::default();64];
                slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(0)]);
                let mut stack=vec![literal(42)];
                let res=vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
                if budget==ticks {
                    res.unwrap();
                    assert_eq!((stack.len(),stack[0]),(2,literal(42)));
                    got=stack[1].value;
                } else {
                    let pos=fs[id].code[182].pos;
                    let err=res.unwrap_err();
                    assert!(err.contains(&format!("fn {id}, source byte {pos}: tick limit exceeded")),
                        "{a}/{b} at {budget}: {err}");
                    assert_eq!(stack,[literal(42)]);
                }
                assert_eq!(slots[4].value,b);
                assert_eq!(vm.stats.ticks,budget);
            }
            got
        };
        for i in 0..64 {
            let b=1u64<<i;
            let twice=b.wrapping_mul(2);
            for a in [0,1,2,b-1,b,b+1,twice.wrapping_sub(1),twice,twice+1,
                1<<63,u64::MAX-1,u64::MAX,0xaaaa_aaaa_aaaa_aaaa,0x5555_5555_5555_5555] {
                let last=scalar_final(a,b,true).1;
                let all=(1..64).fold(last,|w,k| w|scalar_final(a>>k,b,true).1);
                for extra in [0,0x8000_0000_0000_8107] {
                    assert_eq!(run(&fs,a,b,last|extra),all|extra,"{a}/{b}");
                }
            }
        }
        for (pc,a,b) in [(120,2,1),(130,1,1),(136,2,2),(142,2,2),
            (157,2,2),(157,1,2),(167,4,2),(177,2,2)] {
            let seed=scalar_final(a,b,true).1;
            let good=run(&fs,a,b,seed);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(0)));
            assert!(!check(&fs));
            let changed=run(&fs,a,b,seed);
            if pc==157 && a==2 {assert_eq!(changed,good);} else {assert_ne!(changed,good,"pc {pc}");}
            fs[id].code[pc].kind=old;
        }
    }

    #[test]
    fn nonempty_low_run_uses_unreduced_endpoints_and_intermediate_zeroes() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs));
        let run=|fs:&[Function],a:u64,b:u64,seed:u64,pos:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(pos)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        // Observe the branch before either path can change the result.
        let mut probe=source::parse(COMPILER.as_bytes()).unwrap();
        for (i,v) in [(347,1),(392,0)] {
            probe[id].code[i].kind=Kind::Local(Local::Push(v));
            probe[id].code[i+1].kind=Kind::Return;
        }
        assert!(!check(&probe));
        for n in 1..=63 {
            let p=(1u64<<n)-1;
            for b in [5u64,6,p/2,p/2+2,p,(1<<63)+1,u64::MAX] {
                if b==0 || b==3 || b.is_power_of_two() {continue;}
                for a in [2*p,2*p+1,2*(p-1)] {
                    let prefix=a/2;
                    let taken=prefix>0 && (prefix+1).is_power_of_two() && prefix/2<b;
                    let last=scalar_final(a,b,true).1;
                    let all=(1..64).fold(last,|mask,k| mask|scalar_final(a>>k,b,true).1);
                    for pos in 0..=2 {
                        let extra=if pos==2 {0x4f00 | if b%2==0 {4096} else {0}} else {0};
                        assert_eq!(run(&probe,a,b,0,pos),u64::from(taken),"{a}/{b} pos={pos}");
                        assert_eq!(run(&fs,a,b,last|extra,pos),all|extra,"{a}/{b} pos={pos}");
                    }
                }
            }
        }
        // Both intermediate-zero writes must be checked, even with div_used intact.
        for (pc,mask) in [(374,1024),(385,256)] {
            let (a,b)=(14,6);
            let seed=scalar_final(a,b,true).1;
            let before=run(&fs,a,b,seed,0);
            assert_eq!(before&32768,0);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(mask|32768)));
            assert!(!check(&fs));
            assert_eq!(run(&fs,a,b,seed,0),before|32768);
            fs[id].code[pc].kind=old;
        }
        let before=run(&fs,0,6,0,0);
        fs[id].code[346].kind=Kind::If(347);
        assert!(!check(&fs));
        assert_ne!(run(&fs,0,6,0,0),before);
    }

    #[test]
    fn shifted_runs_preserve_real_borrows_or_continue_scanning() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs),"{:?}",&fs[id].code[392..501]);
        let run=|fs:&[Function],a:u64,b:u64,seed:u64,pos:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(pos)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        let mut probe=source::parse(COMPILER.as_bytes()).unwrap();
        for pc in [443,496,501] {
            probe[id].code[pc].kind=Kind::Local(Local::Push(pc as u64));
            probe[id].code[pc+1].kind=Kind::Return;
        }
        // Exercise both returns, the missing 100 guard, a split run,
        // the reduction boundary, saturated doubling and a wrapped gap.
        for (a,b,sel,path) in [(12u64,10u64,0x4f00,443),(12,12,0x4f00,443),
            (12,u64::MAX-1,0x4f00,443),(0,5,0x4f00,443),(4,5,0x5f00,496),
            (8,5,0x5f00,496),(8,5,0x4f00,501),(20,9,0x5f00,501),
            (24,6,0x5f00,501),(1<<63,u64::MAX,0x5f00,496)] {
            assert_eq!(run(&probe,a,b,sel,0),path,"{a}/{b}");
        }
        for h in 1..=62 {
            let one=1u64<<h;
            for p in [one,one+one/2,one+2,2*one-2] {
                for b in [5u64,6,one+1,one+one/2,one/2+1,u64::MAX-1,u64::MAX] {
                    if b==3 || b.is_power_of_two() {continue;}
                    for a in [p<<1,(p<<1)|1] {
                        let last=scalar_final(a,b,true).1;
                        let all=(1..64).fold(last,|w,k| w|scalar_final(a>>k,b,true).1);
                        for pos in 0..=2 {
                            for seed in [0x4f00,0x5f00] {
                                let extra=if pos==2 && b%2==0 {seed|4096} else {seed};
                                assert_eq!(run(&fs,a,b,last|extra,pos),all|extra,"{a}/{b} pos={pos}");
                            }
                        }
                    }
                }
            }
        }
        for (pc,a,flag) in [(481,8,32768),(492,4,8192)] {
            let seed=scalar_final(a,5,true).1|0x5f00;
            let good=run(&fs,a,5,seed,0);
            assert_eq!(good&flag,flag);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(0)));
            assert_eq!(run(&fs,a,5,seed,0),good^flag);
            assert!(!check(&fs));
            fs[id].code[pc].kind=old;
        }
    }

    #[test]
    fn two_bit_odd_divisors_dispatch_only_below_the_high_bit() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let tail=front_id(&fs,"fn clock_tail ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs),"{:?} {:?}",&fs[id].code[501..540],fs[tail].code);
        let run=|fs:&[Function],a:u64,b:u64,seed:u64,pos:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(pos)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        // Check the values carried into the scan as well as early exits.
        let mut probe=source::parse(COMPILER.as_bytes()).unwrap();
        probe[id].code[529].kind=Kind::Local(Local::Push(529));
        probe[id].code[530].kind=Kind::Return;
        probe[id].code[541].kind=Kind::Return;
        for (a,b,stop,top) in [(10,9,529,529),(12,9,529,529),(16,9,8,8),(18,9,8,8),
            (34,17,16,16),(10,7,1,0),(10,12,4,0),(10,13,1,0),(10,(1u64<<63)+1,529,529)] {
            for (i,want) in [(17,stop),(14,top)] {
                probe[id].code[540].kind=Kind::Local(Local::Get(i));
                assert_eq!(run(&probe,a,b,0x4f00,0),want,"{a}/{b} slot {i}");
            }
        }
        for h in 2..64 {
            let top=1u64<<h;
            let b=top+1;
            for a in [0,1,2,10,21,2*(top-1),2*(top-1)+1,top.wrapping_mul(2),
                top.wrapping_mul(2)+1,u64::MAX,0xaaaaaaaaaaaaaaaa,0x8000000000000001] {
                let last=scalar_final(a,b,true).1;
                let all=(1..64).fold(last,|w,k| w|scalar_final(a>>k,b,true).1);
                for pos in 0..=2 {
                    for seed in [0x4f00,0x5f00] {
                        assert_eq!(run(&fs,a,b,last|seed,pos),all|seed,"{a}/{b} pos={pos}");
                    }
                }
            }
        }
        for (a,b,flag) in [(10,9,4096),(21,17,8192)] {
            let seed=scalar_final(a,b,true).1|0x4f00;
            let good=run(&fs,a,b,seed,0);
            assert_eq!(good&flag,flag);
            for (callee,pc) in [(id,532),(tail,if flag==4096 {27} else {38})] {
                let old=std::mem::replace(&mut fs[callee].code[pc].kind,Kind::Local(Local::Push(0)));
                assert_eq!(run(&fs,a,b,seed,0),good^flag,"{a}/{b} pc {pc}");
                assert!(!check(&fs),"{a}/{b} pc {pc}");
                fs[callee].code[pc].kind=old;
            }
        }
    }

    #[test]
    fn divisor_runs_preserve_all_restored_columns() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs),"{:?}",&fs[id].code[540..644]);
        let run=|fs:&[Function],a:u64,b:u64,seed:u64,pos:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(pos)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        let mut probe=source::parse(COMPILER.as_bytes()).unwrap();
        for pc in [389,443,600,609,638,644] {
            probe[id].code[pc].kind=Kind::Local(Local::Push(pc as u64));
            probe[id].code[pc+1].kind=Kind::Return;
        }
        for (a,b,s,pc) in [(11,7,0x4f00,600),(10,14,0x4f00,600),(18,7,0xef00,609),
            (30,7,0x4f00,638),(28,14,0x4f00,443),(18,7,0x4f00,644),(10,13,0x4f00,644),
            (u64::MAX,u64::MAX-1,0x4f00,389)] {
            assert_eq!(run(&probe,a,b,s,0),pc,"{a}/{b} seed={s:#x}");
        }
        // Two or more consecutive ones with both wrapped and non-wrapped ends.
        for lo in 0..=62 {
            for width in [2,3,31,64-lo] {
                if lo+width>64 {continue;}
                let b=(u64::MAX>>(64-width))<<lo;
                if b==3 {continue;}
                for a in [0,1,11,18,30,b,b.wrapping_mul(2).wrapping_sub(1),b.wrapping_mul(2),
                    b.wrapping_mul(4),0xaaaaaaaaaaaaaaaa,u64::MAX-1,u64::MAX] {
                    let last=scalar_final(a,b,true).1;
                    let all=(1..64).fold(last,|w,k| w|scalar_final(a>>k,b,true).1);
                    for pos in 0..=2 {
                        let extra=if pos==2 {0x4f00|if b%2==0 {4096} else {0}} else {0};
                        for seed in [extra,0xef00] {
                            let expected=all|seed|extra;
                            assert_eq!(run(&fs,a,b,last|seed,pos),expected,"{a}/{b} pos={pos}");
                        }
                    }
                }
            }
        }
        for (a,pc,new,missing) in [(11,573,0,0x8000),(18,604,20224,0x2000)] {
            let seed=scalar_final(a,7,true).1|0x4f00;
            let good=run(&fs,a,7,seed,0);
            assert_eq!(good&missing,missing);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(new)));
            let old_eq=fs[id].code[606].kind;
            if pc==604 {fs[id].code[606].kind=Kind::Local(Local::Push(new));}
            assert_eq!(run(&fs,a,7,seed,0),good^missing,"{a}/7 pc {pc}");
            assert!(!check(&fs),"{a}/7 pc {pc}");
            fs[id].code[pc].kind=old;
            fs[id].code[606].kind=old_eq;
        }
    }

    #[test]
    fn widest_prefix_pruning_preserves_reachable_columns() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs),"{:?}",&fs[id].code[644..805]);
        let run=|fs:&[Function],a:u64,b:u64,seed:u64,pos:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(pos)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        for b in [7u64,9,13,18,19,25,73,129,(1<<63)+5,u64::MAX-2,u64::MAX] {
            for a in [0,1,10,18,22,23,37,52,63,b,b.wrapping_mul(2),b.wrapping_mul(4),
                0xaaaaaaaaaaaaaaaa,u64::MAX-1,u64::MAX] {
                let last=scalar_final(a,b,true).1;
                let all=(1..64).fold(last,|w,k| w|scalar_final(a>>k,b,true).1);
                for pos in 0..=2 {
                    let extra=if pos==2 {0x4f00|if b%2==0 {4096} else {0}} else {0};
                    for seed in [extra,0x4f00,0x7f00,0xef00] {
                        assert_eq!(run(&fs,a,b,last|seed,pos),all|seed|extra,"{a}/{b} pos={pos} seed={seed:#x}");
                    }
                }
            }
        }
        // Zeroing either threshold discards a real witness and returns too early.
        for (a,pc,seed,missing) in [(22,735,0xef00,4096),(18,764,0x7f00,32768)] {
            let seed=seed|scalar_final(a,13,true).1;
            let expected=(1..64).fold(seed,|w,k| w|scalar_final(a>>k,13,true).1);
            assert_eq!(expected,0xff00,"{a}/13");
            assert_eq!(run(&fs,a,13,seed,0),expected);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(0)));
            assert_eq!(run(&fs,a,13,seed,0),0xff00^missing,"{a}/13 pc {pc}");
            assert!(!check(&fs),"{a}/13 pc {pc}");
            fs[id].code[pc].kind=old;
        }
    }

    #[test]
    fn single_slot_scans_match_the_restoring_subtraction() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs),"{:?}",&fs[id].code[805..909]);
        let run=|fs:&[Function],a:u64,b:u64,seed:u64,pos:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(pos)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        // Preload all but one column, including the actual final subtraction.
        for b in [5u64,7,13,18,25,73,129,(1<<63)+1,(1<<63)+7,u64::MAX-2] {
            for a in [0,1,10,18,22,52,57,114,b.wrapping_mul(4),u64::MAX-1,u64::MAX] {
                let last=scalar_final(a,b,true).1;
                let all=(1..64).fold(last,|w,k| w|scalar_final(a>>k,b,true).1);
                for bit in 8..16 {
                    let seed=(0xff00^(1<<bit))|last;
                    assert_eq!(run(&fs,a,b,seed,0),seed|all,"{a}/{b} slot={bit}");
                }
            }
        }
        // Both loops must use the divisor mask. 52/13 needs a later prefix.
        let mut missed=Vec::new();
        for (a,pc,slot) in [(22,856,12),(18,856,15),(52,888,13)] {
            let seed=0xff00^(1<<slot);
            assert_eq!(seed|scalar_final(a,13,true).1,seed);
            assert_eq!(run(&fs,a,13,seed,0),0xff00);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(0)));
            assert_eq!(run(&fs,a,13,seed,0),seed,"{a}/13 pc {pc}");
            if check(&fs) {missed.push((a,pc));}
            fs[id].code[pc].kind=old;
        }
        assert!(missed.is_empty(),"accepted changed masks {missed:?}");
    }

    #[test]
    fn mixed_scan_partitions_trial_and_difference_columns() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let mixed=front_id(&fs,"fn clock_mixed ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs));
        let run=|fs:&[Function],a:u64,b:u64,seed:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(0)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        for b in [5u64,7,9,11,13,14,18,33,65,129,257,(1<<62)+1,
            (1<<63)+1,(1<<63)+5,(1<<63)+7,(1<<63)+9,u64::MAX-2,u64::MAX] {
            for a in (0..128).chain([b,b.wrapping_mul(2),b.wrapping_mul(3),1<<63,
                (1<<63)+7,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,u64::MAX-1,u64::MAX]) {
                let last=scalar_final(a,b,true).1;
                let want=(1..64).fold(last,|m,k| m|scalar_final(a>>k,b,true).1);
                assert_eq!(run(&fs,a,b,last),want,"{a}/{b} seed={last:x}");
            }
        }
        for (f,pc,a,b,bad) in [(id,926,10,5,0x4e00),(id,929,10,5,0x4f00),
            (mixed,23,(1<<63)+7,u64::MAX-2,0xfd00),(mixed,45,u64::MAX-1,5,0xdf00),
            (mixed,56,13,5,0x5f00),(mixed,62,32,5,0x6f00),(mixed,139,10,5,0x4f00)] {
            let seed=scalar_final(a,b,true).1;
            let want=(1..64).fold(seed,|m,k| m|scalar_final(a>>k,b,true).1);
            assert_ne!(want,bad);
            assert_eq!(run(&fs,a,b,seed),want);
            let old=std::mem::replace(&mut fs[f].code[pc].kind,Kind::Local(Local::Push(0)));
            assert_eq!(run(&fs,a,b,seed),bad,"pc {pc}");
            assert!(!check(&fs),"pc {pc}");
            fs[f].code[pc].kind=old;
        }
    }

    fn assert_accumulation_returns_first(fs: &[Function], id: usize, a: u64, seed: u64, write: usize) {
        let trial = front_id(fs, "fn clock_trials ");
        let parent = ReplayFrame { pc: 146, ..ROOT_FRAME };
        assert_eq!(fs[trial].code[parent.pc].kind, Kind::Call(id));
        let prefix = [Word { value: 42, origin: Some((1, 7)) }];
        let frame = ReplayFrame { pc: 0, depth: parent.depth + 1, base: prefix.len() };
        let run = |fuel| {
            let mut vm = traced_interpreter(fs, fuel);
            let trace = vm.stats.selector.as_mut().unwrap();
            trace.parent = id;
            trace.cuts.extend([909, 933]);
            let mut stack = prefix.to_vec();
            stack.extend([seed, a, 5, 0].map(literal));
            let result = vm.call(trial, id, parent, &mut stack, |reason| reason);
            (vm, stack, result)
        };

        let (vm, _, result) = run(29240);
        result.unwrap();
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let (end, budget) = checked_selector_frame(fs, steps, 0, id, frame, fs[id].args).unwrap();
        assert_eq!(end, steps.len());
        let at_pc = |pc| steps.iter().position(|s| s.id == id && s.frame_start == 0 && s.frame.pc == pc)
            .unwrap_or_else(|| panic!("{a}/5: clock_slots did not reach PC{pc}"));
        let (gate, branch, accum, write) = (at_pc(909), at_pc(915), at_pc(933), at_pc(write));
        assert!(gate < branch && branch < accum && accum < write && write < end - 1);
        assert_eq!(steps[branch].after.unwrap().next, Some(933));
        assert_eq!(steps[accum].ticks - steps[gate].ticks, 19);
        for i in [gate, accum] {
            assert_eq!(steps[i].cut.as_ref().unwrap().stack, prefix);
        }
        assert_eq!(steps[gate].cut.as_ref().unwrap().table.value & 20224, 20224);
        assert!(steps[gate..end].iter().all(|s| s.frame.depth > frame.depth
            || (s.frame.depth == frame.depth && s.id == id && s.frame_start == 0 && s.frame.base == frame.base)));
        let ret = &steps[end - 1];
        assert_eq!((ret.id, ret.frame.pc, fs[id].code[ret.frame.pc].kind), (id, 981, Kind::Return));
        assert_eq!(ret.after.unwrap().next, None);

        let want = (0..64).fold(seed, |mask, shift| mask | scalar_final(a >> shift, 5, true).1);
        let (exact, stack, result) = run(budget);
        result.unwrap();
        assert_eq!((exact.stats.ticks, exact.fuel), (budget, 0));
        assert_eq!(stack.len(), prefix.len() + 1);
        assert_eq!(stack[..prefix.len()], prefix);
        assert_eq!(stack[prefix.len()].value, want);

        // Return and Finish are free. The short run must stop at the last
        // charged instruction in the successful trace, before the return.
        let last_paid = steps.iter().rposition(|s| s.after.unwrap().ticks > s.ticks).unwrap();
        let paid = &steps[last_paid];
        let (short, stack, result) = run(budget - 1);
        let short_steps = &short.stats.selector.as_ref().unwrap().steps;
        assert_eq!(short_steps.len(), last_paid + 1);
        let stopped = &short_steps[last_paid];
        assert_eq!((stopped.id, stopped.frame_start, stopped.frame, stopped.ticks),
            (paid.id, paid.frame_start, paid.frame, paid.ticks));
        assert!(stopped.after.is_none());
        assert_eq!(result.unwrap_err(),
            at_instruction(paid.id, fs[paid.id].code[paid.frame.pc].pos, "tick limit exceeded".into()));
        assert_eq!((short.stats.ticks, short.fuel), (budget - 1, 0));
        assert_eq!(stack, prefix);
        println!("{a}/5: PC909 -> PC933, write PC{}, first return PC{}, mask {want:#06x}, \
            {budget} ticks ({} from PC909), short at fn {} PC{}",
            steps[write].frame.pc, ret.frame.pc, budget - steps[gate].ticks, paid.id, paid.frame.pc);
    }

    #[test]
    fn accumulated_trials_and_tail_use_the_actual_remaining_prefix() {
        use omega64lang_core::{control::Local,front_guard::check_slots_ones};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let check=|fs:&[Function]| check_slots_ones(fs,id,neg,used);
        assert!(check(&fs));
        let run=|fs:&[Function],a:u64,b:u64,seed:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(0)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        for b in [5u64,9,13,17,18,25,33,73,129,257,(1<<62)+1,(1<<63)+1] {
            for a in (0..128).chain([b.wrapping_mul(2),b.wrapping_mul(3),1<<63,u64::MAX-1,u64::MAX]) {
                let last=scalar_final(a,b,true).1;
                let all=(1..64).fold(last,|m,k| m|scalar_final(a>>k,b,true).1);
                for extra in [0x4f00,0x6f00,0x7f00,0xaf00,0xcf00,0xdf00,0xef00,0xf700] {
                    let seed=last|extra;
                    let want=all|extra;
                    assert_eq!(run(&fs,a,b,seed),want,"{a}/{b} seed={seed:x}");
                }
            }
        }
        for (pc,a,seed,want,bad) in [(969,8,0x6f00,0xef00,0x6f00),
            (970,24,0xcf00,0xff00,0xdf00),(977,u64::MAX-1,0xf700,0xf700,0xff00),
            (979,10,0x4f00,0x6f00,0x4f00)] {
            if matches!(pc, 969 | 970) {
                assert_accumulation_returns_first(&fs, id, a, seed, pc);
            }
            assert_eq!(run(&fs,a,5,seed),want);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(0)));
            assert_eq!(run(&fs,a,5,seed),bad,"pc {pc}");
            assert!(!check(&fs),"pc {pc}");
            fs[id].code[pc].kind=old;
        }
    }

    #[test]
    fn early_pair_preset_is_a_subset_of_real_trial_columns() {
        use omega64lang_core::control::Local;
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let used=front_id(&fs,"fn div_used ");
        let check=|fs:&[Function]| omega64lang_core::front_guard::check_slots_early(fs,id,neg,used);
        assert!(check(&fs));
        let run=|fs:&[Function],a:u64,b:u64,seed:u64,pos:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(pos)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            assert_eq!(slots[4].value,b & b.wrapping_neg());
            assert_eq!(slots[5].value,b.saturating_mul(2));
            stack[1].value
        };
        // Observe sel before the saturation test, after its original Get(0).
        let mut prefix=source::parse(COMPILER.as_bytes()).unwrap();
        prefix[id].code[323].kind=Kind::Return;
        assert!(!check(&prefix));
        let top=1u64<<63;
        for b in [5u64,6,7,9,10,12,24,33,255,257,top-1,top+1,top+2,top+4,u64::MAX-1,u64::MAX] {
            let low=b & b.wrapping_neg();
            for a in [0,1,2,low*2-1,low*2,b-1,b,b.wrapping_add(1),top-1,top,top+1,
                u64::MAX-2,u64::MAX-1,u64::MAX] {
                let last=scalar_final(a,b,true).1;
                let all=(1..64).fold(last,|mask,k| mask|scalar_final(a>>k,b,true).1);
                for pos in 0..2 {
                    for extra in [0,0x4f00,0xfe00] {
                        let seed=last|extra;
                        let first=run(&prefix,a,b,seed,pos);
                        assert_eq!(first & seed,seed);
                        assert_eq!(first & !(all|extra),0,"{a}/{b} pos={pos}");
                        assert_eq!(run(&fs,a,b,seed,pos),all|extra,"{a}/{b} pos={pos}");
                    }
                }
            }
        }
        for (pc,a,b,mask) in [(224,1,6,4096),(234,1,6,256),(245,7,6,16384),
            (260,1,6,1024),(264,1,6,2048),(277,1,6,512),(297,1,12,256)] {
            let seed=scalar_final(a,b,true).1;
            let before=run(&fs,a,b,seed,0);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(mask|32768)));
            assert!(!check(&fs));
            assert_eq!(before&32768,0);
            assert_eq!(run(&fs,a,b,seed,0),before|32768,"pc {pc}");
            fs[id].code[pc].kind=old;
        }
    }

    #[test]
    fn last_short_pair_uses_the_whole_chain_for_the_preset() {
        use omega64lang_core::control::Local;
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_slots ");
        let neg=front_id(&fs,"fn not ");
        let check=|fs:&[Function]| omega64lang_core::front_guard::check_slots_late(fs,id,neg);
        assert!(check(&fs));
        let pair=|a:u64,b:u64| (0..64).fold(0,|mask,k| mask|scalar_final(a>>k,b,true).1);
        let run=|fs:&[Function],a:u64,b:u64,seed:u64| {
            let mut vm=interpreter(fs,29240);
            let mut slots=[Word::default();64];
            slots[..4].copy_from_slice(&[literal(seed),literal(a),literal(b),literal(2)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            assert_eq!(slots[5].value,2*b);
            stack[1].value
        };
        // With x < y = x + b the three pairs are (x,y), (y,x), (x,b).
        let x=u64::MAX-40;
        assert_eq!(x%5,0);
        assert_eq!(pair(x,5)&2048,0);
        assert_ne!(pair(x,x+5)&2048,0);
        for b in [5u64,6,7,9,10,14,17,33,257,65537,1<<60|1,(1<<61)-2] {
            let max_q=(u64::MAX-b)/b;
            for q in [2,3,max_q] {
                let a=q*b;
                let y=a+b;
                let all=pair(a,y)|pair(y,a)|pair(a,b);
                let seed=pair(a,y)|pair(y,a)|scalar_final(a,b,true).1;
                assert_eq!(run(&fs,a,b,seed),all,"{a}/{b}");
                assert_eq!(run(&fs,a,b,0xff00),0xff00);
            }
        }
        // A wrong bit in either preset can fabricate a witness.
        for (pc,b,mask) in [(202,5,20224|32768),(211,6,4096|32768)] {
            let seed=scalar_final(2*b,b,true).1;
            let before=run(&fs,2*b,b,seed);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(mask)));
            assert!(!check(&fs));
            assert_eq!(before&32768,0);
            assert_eq!(run(&fs,2*b,b,seed),before|32768);
            fs[id].code[pc].kind=old;
        }
    }

    fn measure_hard_slot(fs:&[Function],hard:usize,seed:u64,a:u64,b:u64) -> (u64,usize,usize) {
        let mut vm=interpreter(fs,29240);
        let mut slots=[Word::default();64];
        slots[..3].copy_from_slice(&[literal(seed),literal(a),literal(b)]);
        let mut stack=vec![literal(42)];
        vm.function(hard,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
        assert_eq!((stack.len(),stack[0]),(2,literal(42)));
        let visits=vm.stats.loop_visits.get(&fs[hard].code[74].pos).copied().unwrap_or(0);
        (stack[1].value,vm.stats.ticks,visits)
    }

    fn run_hard_slot(fs:&[Function],hard:usize,seed:u64,a:u64,b:u64) -> u64 {
        measure_hard_slot(fs,hard,seed,a,b).0
    }

    fn run_last_slot(fs:&[Function],hard:usize,a:u64,b:u64) -> u64 {
        run_hard_slot(fs,hard,0x7f00,a,b)
    }

    #[test]
    fn only_100_checks_the_selected_function_reduction_and_all_four_fields() {
        use omega64lang_core::{control::Local::Push,front_guard::check_trial_dispatch};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let small=front_id(&fs,"fn clock_slots ");
        let hard=front_id(&fs,"fn clock_hard ");
        let one=front_id(&fs,"fn clock_100 ");
        let last=front_id(&fs,"fn clock_last ");
        let check=|fs:&[Function]| check_trial_dispatch(fs,trial,small,hard);
        let run=|fs:&[Function],a,b| run_hard_slot(fs,hard,0xef00,a,b);
        let want=|a:u64,b:u64| (1..64).fold(0xef00,|s,k| s|scalar_final(a>>k,b,true).1);
        assert!(check(&fs));
        for b in [1u64,2,3,5,7,9,11,127,128,129,247,32767,32768,32769,65535,65537,
            (1<<62)-1,1<<62,(1<<63)-1,1<<63,(1<<63)+1,u64::MAX] {
            let limit=b.wrapping_mul(4);
            for a in (0..128).chain([b,limit.wrapping_sub(1),limit,limit.wrapping_add(1),
                480,65534,65535,65536,65537,1<<63,u64::MAX]) {
                assert_eq!(run(&fs,a,b),want(a,b),"{a}/{b}");
            }
        }
        for (a,b,body,visits) in [
            (255,127,31,[0,0,0]),
            (127,129,134,[1,0,1]),
            (32,9,181,[1,0,3]),
            (480,247,166,[1,0,2]),
            (16381,4,93,[1,0,0]),
            (64,5,227,[3,0,2]),
            (68,5,132,[2,0,0]),
            // A single set bit above a low divisor one keeps borrowing
            // down to the empty check. All three non-shift bounds are tight.
            (32768,16385,245,[1,0,5]),
            (1<<31,(1<<31)+1,619,[1,5,5]),
            (1<<63,(1<<63)+1,1235,[1,13,5]),
            (65534,16385,134,[1,0,1]),
            (65536,16385,356,[1,2,4]),
            (65536,(1<<41)-1-(1<<39),140,[1,1,0]),
            (u64::MAX,1<<63,197,[1,1,0]),
            (u64::MAX,u64::MAX,31,[0,0,0]),
        ].into_iter().chain((0..4).map(|shift| {
            let b=(1u64<<63)-1-(1<<55);
            let a=2*((1u64<<62)|(((1u64<<56)-1)<<shift));
            (a,b,195,[1,1,0])
        })) {
            let a_width=(u64::BITS-a.leading_zeros()) as usize;
            let b_width=(u64::BITS-b.leading_zeros()) as usize;
            let shifts=a_width.saturating_sub(b_width+1);
            let tail=(a_width-1).min(b_width+1);
            for budget in [body,body-1] {
                let mut vm=interpreter(&fs,budget);
                let mut slots=[Word::default();64];
                slots[..3].copy_from_slice(&[literal(61184),literal(a),literal(b)]);
                let mut stack=vec![literal(42)];
                let res=vm.function(hard,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
                assert_eq!(vm.stats.ticks,budget,"{a}/{b}");
                let observed=[34,97,167].map(|pc| vm.stats.loop_visits.get(&fs[one].code[pc].pos)
                    .copied().unwrap_or(0));
                assert_eq!(observed,visits,"{a}/{b}");
                if budget==body {
                    res.unwrap();
                    assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),want(a,b)));
                    let hit=stack[1].value==0xff00;
                    let reduction_hit=hit && observed[1]==0 && observed[2]==0;
                    let wide_hit=hit && observed[1]!=0 && observed[2]==0;
                    // A terminating guard is a visit but does not process a word.
                    let reductions=observed[0].saturating_sub(usize::from(!reduction_hit));
                    let groups=observed[1].saturating_sub(usize::from(!wide_hit));
                    assert!(reductions<=shifts && groups<=tail.saturating_sub(15).div_ceil(4),
                        "{a}/{b}");
                    assert!(vm.stats.ticks<=40*shifts+zero_tail_cost(tail),"{a}/{b}");
                } else {
                    let pc=fs[hard].code[8].pos;
                    assert_eq!(res.unwrap_err(),format!("fn {hard}, source byte {pc}: tick limit exceeded"));
                }
            }
        }
        for (a,b,base) in [
            (65535,32769,245),(65536,32769,619),
            (131074,16384,245),(131074,16385,619),
            ((1<<32)-1,(1<<31)+1,619),(1<<32,(1<<31)+1,1235),
            ((1<<32)+2,(1<<30)-2,619),((1<<32)+2,(1<<30)-1,31),
            ((1<<32)+2,1<<30,619),
            ((1<<32)+2,(1<<30)+1,1235),
        ] {
            assert_eq!(zero_body(a,b),base,"{a}/{b}");
            let (value,body,_)=measure_hard_slot(&fs,hard,0xef00,a,b);
            let drops=(b.leading_zeros() as usize).saturating_sub(a.leading_zeros() as usize+1);
            assert_eq!(value,want(a,b),"{a}/{b}");
            assert!(body<=base+40*drops,"{a}/{b}: {body}");
        }
        let mut missed=Vec::new();
        let divisor=(1u64<<63)-1-(1<<55);
        let wide=[107,112,118,124].into_iter().enumerate().map(|(j,pc)| {
            let a=2*((1u64<<62)|(((1u64<<56)-1)<<j));
            (one,pc,a,divisor,Kind::Local(Push(0)))
        });
        for (f,pc,a,b,op) in wide.chain([
            (hard,7,2,2,Kind::Call(last)),
            (one,9,2,1,Kind::Local(Push(4096))),
            (one,41,22,5,Kind::Local(Push(3))),
            (one,147,2,2,Kind::Local(Push(1))),
            (one,176,2,2,Kind::Local(Push(0))),
            (one,187,32,9,Kind::Local(Push(u64::MAX))),
            (one,184,480,247,Kind::Local(Push(0))),
        ]) {
            let before=want(a,b);
            assert_eq!(run(&fs,a,b),before);
            let old=std::mem::replace(&mut fs[f].code[pc].kind,op);
            let bad=run(&fs,a,b);
            assert_ne!(bad,before,"{f} pc {pc} {a}/{b}");
            if check(&fs) {missed.push((f,pc,a,b,before,bad));}
            fs[f].code[pc].kind=old;
        }
        assert!(missed.is_empty(),"undetected {missed:?}");
    }

    #[test]
    fn general_prefix_rejects_wrong_guards_reduced_flags_and_gap_routes() {
        use omega64lang_core::{control::Local::Push,front_guard::check_trial_dispatch};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let small=front_id(&fs,"fn clock_slots ");
        let hard=front_id(&fs,"fn clock_hard ");
        let check=|fs:&[Function]| check_trial_dispatch(fs,trial,small,hard);
        assert!(check(&fs));
        // Direct dispatcher witness. The complete chain starts with 101
        // already present, so it cannot witness this first-scan transition.
        let (a,b,seed,out,body)=(4,3,24320,57088,220);
        let bits=(1..64).fold(seed,|m,k| m|scalar_final(a>>k,b,false).1);
        assert_eq!(bits,out);
        assert_eq!(measure_hard_slot(&fs,hard,seed,a,b),(out,body,1));
        for budget in [body,body-1] {
            let mut vm=interpreter(&fs,budget);
            let mut slots=[Word::default();64];
            slots[..3].copy_from_slice(&[literal(seed),literal(a),literal(b)]);
            let mut stack=vec![literal(42)];
            let res=vm.function(hard,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
            assert_eq!(vm.stats.ticks,budget);
            if budget==body {
                res.unwrap();
                assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),out));
            } else {
                assert!(res.unwrap_err().contains("tick limit exceeded"));
            }
        }
        let mut cases=Vec::new();
        for b in [1u64,2,3,4,5,6,7,8,9,10,11,12,13,15,16,19,23,31,32,33,
            255,256,257,32768,1<<62,(1<<63)-1,1<<63,(1<<63)+1,u64::MAX] {
            for a in (1..=128).chain([b,b.saturating_mul(4),1<<63,u64::MAX]) {
                let flags=(1..64).fold(0,|m,k| m|scalar_final(a>>k,b,false).1);
                for seed in [0x4f00,0x5f00,0x6f00,0xcf00,0xdf00] {
                    // For a=1 the only prefix equal to one is the final trial.
                    // It has already been recorded when clock_hard is called.
                    let seed=if a==1 {seed|scalar_final(a,b,false).1} else {seed};
                    let good=seed|flags;
                    let (mask,ticks,visits)=measure_hard_slot(&fs,hard,seed,a,b);
                    assert_eq!(mask,good,"{seed:x} {a}/{b}");
                    // Direct clock_hard calls omit the caller's three argument ticks.
                    if seed==0xdf00 {
                        let shifts=a.ilog2().saturating_sub(b.ilog2()+1) as usize;
                        assert!(visits<=1+shifts,"{a}/{b} visits={visits}");
                        assert!(ticks<=248+58*shifts,"{a}/{b} mask={mask} ticks={ticks}");
                        match (a,b) {
                            (2,u64::MAX) => assert_eq!((mask,ticks,visits),(57088,88,0)),
                            (4,1) => assert_eq!((mask,ticks,visits),(57088,271,2)),
                            (9223372036854775808,1) => assert_eq!(visits,63),
                            (19,7) => assert_eq!(mask,65280), // prefix 9 supplies 8192
                            _ => {}
                        }
                    }
                    cases.push((seed,a,b,good));
                }
            }
        }
        let mut missed=Vec::new();
        // Reduction, first gap, both early exits, saturated result, and 111-only call.
        for pc in [45,49,58,62,81,90,96,112,122,125,131,140,150,164,173,181,197,202] {
            let old=std::mem::replace(&mut fs[hard].code[pc].kind,Kind::Local(Push(0)));
            let witness=cases.iter().find_map(|&(seed,a,b,good)| {
                let bad=run_hard_slot(&fs,hard,seed,a,b);
                (bad!=good).then_some((pc,seed,a,b,good,bad))
            }).unwrap_or_else(|| panic!("no distinguishing input for {pc}"));
            if check(&fs) {missed.push(witness);}
            fs[hard].code[pc].kind=old;
        }
        assert!(missed.is_empty(),"undetected {missed:?}");
    }

    #[test]
    fn grouped_trials_keep_each_lane_and_stop_borrows_at_field_boundaries() {
        use omega64lang_core::{control::Local::Push,front_guard::check_trial_dispatch};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let small=front_id(&fs,"fn clock_slots ");
        let hard=front_id(&fs,"fn clock_hard ");
        let check=|fs:&[Function]| check_trial_dispatch(fs,trial,small,hard);
        assert!(check(&fs));
        let mut missed=Vec::new();
        // These are direct helper inputs. Keep b high enough to avoid
        // reduction. The only 111 comes from the lane where the shifted prefix equals 2^j.
        let mut probe=|pc:usize,seed:u64,p:u64,b:u64| {
            let a=p<<1;
            let good=(1..64).fold(seed,|m,k| m|scalar_final(a>>k,b,false).1);
            assert_eq!(run_hard_slot(&fs,hard,seed,a,b),good,"original at {pc}");
            let old=std::mem::replace(&mut fs[hard].code[pc].kind,Kind::Local(Push(0)));
            let bad=run_hard_slot(&fs,hard,seed,a,b);
            assert_ne!(bad,good,"no distinguishing input at {pc} for {a}/{b}");
            if check(&fs) {missed.push((pc,seed,a,b,good,bad));}
            fs[hard].code[pc].kind=old;
        };
        for (pc,j,lane) in [(228,31,0),(233,31,1),(233,61,1),
            (307,15,0),(310,15,1),(310,29,1),(371,6,0),(372,6,1),(365,6,2),(365,6,3)] {
            let high = if lane >= 2 {16 << j} else {0};
            probe(pc,0x6f00,1<<(j+lane),high+(1<<j)+1);
        }
        // Removing the guard lets the preceding lane borrow from
        // an otherwise equal low part of the next subtraction.
        for (pc,j) in [(293,18),(351,6)] {
            probe(pc,0x6f00,2*((1<<j)+1),(5<<j)+1);
        }
        // A leading mismatch can finish immediately after either
        // two-prefix loop. Retain the 011 gap of the seed on return.
        for (pc,j) in [(251,30),(320,14)] {
            probe(pc,0xc700,2<<j,5<<j);
        }
        assert!(missed.is_empty(),"undetected {missed:?}");
    }

    fn grouped_visits(fs:&[Function],hard:usize,stats:&Stats) -> [usize;3] {
        [217,278,336].map(|pc| stats.loop_visits.get(&fs[hard].code[pc].pos)
            .copied().unwrap_or(0))
    }

    fn group_base(a:u64,b:u64) -> usize {
        if a<32 || b<=8 {407}
        else if a<65536 || b<=16384 {554}
        else if a<4294967296 || b<=1073741824 {1134}
        else {1924}
    }

    fn width_credit_rates(y:u64) -> (usize,usize) {
        if y<=16384 {(525,378)}
        else if y<=1073741824 {(1105,525)}
        else {(1895,525)}
    }

    fn group_body_limit(a:u64,b:u64) -> usize {
        let drops=(b.leading_zeros() as usize).saturating_sub(a.leading_zeros() as usize+1);
        group_base(a,b)+58*drops
    }

    #[test]
    fn grouped_trials_charge_the_reached_loops_at_width_boundaries() {
        let fs=source::parse(COMPILER.as_bytes()).unwrap();
        let hard=front_id(&fs,"fn clock_hard ");
        let ones=front_id(&fs,"fn clock_ones ");
        // The loop visits include the final guard. With the exceptional
        // seed, the all-one prefix can reach the groups without a gap test.
        for (seed,a,b,expected) in [
            (0xf700,31,9,[1,0,2]),
            (0xf700,32,9,[1,0,3]),
            (0xf700,65534,32769,[1,0,5]),
            (0x6f00,65536,32769,[1,2,5]),
            (0x6f00,65538,32769,[1,2,5]),
            (0xf700,(1<<32)-2,(1<<31)+1,[1,9,5]),
            (0x6f00,1<<32,(1<<31)+1,[2,9,5]),
            (0x6f00,(1<<32)+2,(1<<31)+1,[2,9,5]),
            (0x6f00,1<<63,(1<<63)+1,[17,9,5]),
            (0xf700,u64::MAX,(1<<63)+1,[17,9,5]),
            // Even divisors supply 100 at entry. The first and second
            // group exits here skip all subsequent group checks.
            (0xc700,4<<30,5<<30,[2,0,0]),
            (0xc700,4<<14,5<<14,[1,2,0]),
        ] {
            let want=(1..64).fold(seed,|mask,k| mask|scalar_final(a>>k,b,false).1);
            let (value,body,_)=measure_hard_slot(&fs,hard,seed,a,b);
            assert_eq!(value,want,"{seed:x} {a}/{b}");
            assert!(body<=group_body_limit(a,b),"{a}/{b}: {body}");
            for budget in [body,body-1] {
                let mut vm=interpreter(&fs,budget);
                let mut slots=[Word::default();64];
                slots[..3].copy_from_slice(&[literal(seed),literal(a),literal(b)]);
                let mut stack=vec![literal(42)];
                let res=vm.function(hard,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
                assert_eq!(vm.stats.ticks,budget,"{a}/{b}");
                assert_eq!(grouped_visits(&fs,hard,&vm.stats),expected,"{a}/{b}");
                assert_eq!(stack[0],literal(42));
                if budget==body {
                    res.unwrap();
                    assert_eq!((stack.len(),stack[1].value),(2,want),"{a}/{b}");
                } else {
                    let pc=fs[ones].code[fs[ones].code.len()-2].pos;
                    assert_eq!(res.unwrap_err(),format!("fn {ones}, source byte {pc}: tick limit exceeded"));
                    assert_eq!(stack,[literal(42)]);
                }
            }
        }
        for (a,b,base) in [
            (31,9,407),(32,9,554),(33,9,554),
            (65536,7,407),(65536,8,407),(65536,9,554),
            (65535,32769,554),(65536,32769,1134),(65537,32769,1134),
            (131074,16383,554),(131074,16384,554),(131074,16385,1134),
            ((1<<32)-1,(1<<31)+1,1134),(1<<32,(1<<31)+1,1924),
            ((1<<32)+1,(1<<31)+1,1924),
            ((1<<32)+2,(1<<30)-1,1134),((1<<32)+2,1<<30,1134),
            ((1<<32)+2,(1<<30)+1,1924),
        ] {
            assert_eq!(group_base(a,b),base,"{a}/{b}");
            let seed=0xf700;
            let want=(1..64).fold(seed,|mask,k| mask|scalar_final(a>>k,b,false).1);
            let (value,body,_)=measure_hard_slot(&fs,hard,seed,a,b);
            assert_eq!(value,want,"{a}/{b}");
            assert!(body<=group_body_limit(a,b),"{a}/{b}: {body}");
        }
    }

    fn scalar_last_slot(a:u64,b:u64) -> u64 {
        (1..64).fold(0x7f00,|s,k| s|scalar_final(a>>k,b,true).1)
    }

    #[test]
    fn wide_last_slot_pairs_zero_runs_and_limits_the_divisor_height() {
        use omega64lang_core::{control::Local::Push,front_guard::check_trial_dispatch};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let small=front_id(&fs,"fn clock_slots ");
        let hard=front_id(&fs,"fn clock_hard ");
        let tail=front_id(&fs,"fn clock_111 ");
        let check=|fs:&[Function]| check_trial_dispatch(fs,trial,small,hard);
        assert!(check(&fs));
        // All accessible long endpoints, with and without a lower trial one.
        // An upper divisor one above the endpoint cannot participate.
        for t in 15..=62 {
            let hi=1u64<<t;
            for gap in 7..=t {
                let lo=hi>>gap;
                for p in [hi,hi|lo,hi|(lo>>1)] {
                    for b in [hi|lo,hi|(lo>>1),(hi<<1)|lo] {
                        assert_eq!(run_last_slot(&fs,hard,2*p,b),scalar_last_slot(2*p,b),"p={p} b={b}");
                    }
                }
            }
        }
        for p in [0x0080_8080_8080_8080,0x4040_4040_4040_4000] {
            for b in [p,p|1,p|(p>>1)] {
                assert_eq!(run_last_slot(&fs,hard,2*p,b),scalar_last_slot(2*p,b));
            }
        }
        let mut missed=Vec::new();
        for (pc,p,b,kind) in [
            (189,32768,32768,Kind::Local(Push(0))),
            (194,32768,32769,Kind::Local(Push(0))),
            (207,0x8080,0x8100,Kind::Local(Push(0))),
            (218,32768,65538,Kind::Local(Push(u64::MAX))),
            (223,32769,32769,Kind::Local(Push(1))),
            (225,32768,32769,Kind::Op(7)),
            (231,32768,32769,Kind::Local(Push(0))),
            (235,0x8080,0x8080,Kind::Local(Push(0))),
            (239,32768,32768,Kind::Local(Push(32768))),
        ] {
            let want=scalar_last_slot(2*p,b);
            assert_eq!(run_last_slot(&fs,hard,2*p,b),want);
            let old=std::mem::replace(&mut fs[tail].code[pc].kind,kind);
            let bad=run_last_slot(&fs,hard,2*p,b);
            assert_ne!(bad,want,"pc {pc}, p={p} b={b}");
            if check(&fs) {missed.push((pc,p,b,want,bad));}
            fs[tail].code[pc].kind=old;
        }
        assert!(missed.is_empty(),"undetected {missed:?}");
    }

    #[test]
    fn wide_last_slot_detects_every_near_distance_and_the_long_boundary() {
        use omega64lang_core::{control::Local,front_guard::check_trial_dispatch};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let small=front_id(&fs,"fn clock_slots ");
        let hard=front_id(&fs,"fn clock_hard ");
        let tail=front_id(&fs,"fn clock_111 ");
        let check=|fs:&[Function]| check_trial_dispatch(fs,trial,small,hard);
        assert!(check(&fs));
        // At bit j, the divisor has two ones d places apart. A lower
        // trial one just outside the gap excludes longer runs ending at j.
        for j in [15,16,31,32,47,48,61,62] {
            for d in 1..=7 {
                let x=1u64<<j;
                let b=x|(x>>d);
                for p in [x,x|(x>>(d+1)),x|(x>>d),2*x-1] {
                    assert_eq!(run_last_slot(&fs,hard,2*p,b),scalar_last_slot(2*p,b),"p={p} b={b}");
                }
            }
        }
        let mut missed=Vec::new();
        for (pc,a,b,v) in (1..=6).map(|d| (27+23*(d-1),65536+(32768>>d),32768+(32768>>d),0))
            .chain([(154,65536,33024,0),(164,131070,32768,32768)]) {
            let f=tail;
            let want=scalar_last_slot(a,b);
            assert_eq!(run_last_slot(&fs,hard,a,b),want);
            let old=std::mem::replace(&mut fs[f].code[pc].kind,Kind::Local(Local::Push(v)));
            let bad=run_last_slot(&fs,hard,a,b);
            assert_ne!(bad,want,"{f} pc {pc}, {a}/{b}");
            if check(&fs) {missed.push((pc,a,b,want,bad));}
            fs[f].code[pc].kind=old;
        }
        assert!(missed.is_empty(),"undetected {missed:?}");
    }

    #[test]
    fn last_slot_uses_reduced_prefixes_before_packed_fields() {
        use omega64lang_core::{control::Local,front_guard::check_trial_dispatch};
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let small=front_id(&fs,"fn clock_slots ");
        let hard=front_id(&fs,"fn clock_hard ");
        let last=front_id(&fs,"fn clock_last ");
        let tail=front_id(&fs,"fn clock_111 ");
        let packed=front_id(&fs,"fn clock_111_small ");
        let check=|fs:&[Function]| check_trial_dispatch(fs,trial,small,hard);
        assert!(check(&fs));
        for b in [1u64,3,5,7,11,63,65,127,128,129,257,1033,16385,32767,32768,
            32769,65535,65537,(1<<62)+1,(1<<63)+1,u64::MAX] {
            for a in (0..128).chain([b,b.wrapping_mul(4).wrapping_sub(1),b.wrapping_mul(4),
                255,256,510,512,3010,65534,65535,65536,65537,1<<63,u64::MAX]) {
                assert_eq!(run_last_slot(&fs,hard,a,b),scalar_last_slot(a,b),"{a}/{b}");
            }
        }
        let mut missed=Vec::new();
        for (f,pc,a,b,v) in [(hard,16,29,5,0),(last,30,29,5,0),(last,42,56,5,2),
            (last,10,8,5,0),(last,46,32,5,0),(tail,4,8,5,0),
            (packed,21,8,5,0),(packed,35,256,129,0),(packed,68,262,131,0)] {
            let want=scalar_last_slot(a,b);
            assert_eq!(run_last_slot(&fs,hard,a,b),want);
            let old=std::mem::replace(&mut fs[f].code[pc].kind,Kind::Local(Local::Push(v)));
            let bad=run_last_slot(&fs,hard,a,b);
            assert_ne!(bad,want,"{f} pc {pc}, {a}/{b}");
            if check(&fs) {missed.push((pc,a,b,want,bad));}
            fs[f].code[pc].kind=old;
        }
        assert!(missed.is_empty(),"undetected {missed:?}");
    }

    #[test]
    fn three_dispatch_preserves_last_trial_and_rejects_filled_seed() {
        use omega64lang_core::control::Local;
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let small=front_id(&fs,"fn clock_slots ");
        let hard=front_id(&fs,"fn clock_hard ");
        let check=|fs:&[Function]| omega64lang_core::front_guard::check_trial_dispatch(fs,trial,small,hard);
        let run=|fs:&[Function],a:u64,count:u64| {
            let mut vm=interpreter(fs,TICK_LIMIT);
            let mut slots=[Word::default();64];
            slots[..3].copy_from_slice(&[literal(a),literal(3),literal(count)]);
            let mut stack=vec![literal(42)];
            vm.function(trial,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            (stack[1].value,slots[9].value)
        };
        assert!(check(&fs));
        let final_flags=scalar_final(3,3,true).1;
        let prefixes=(1..64).fold(0,|w,k| w|scalar_final(3u64>>k,3,true).1);
        assert_eq!((final_flags & !prefixes,prefixes),(0x0100,0x4e00));
        assert_eq!(run(&fs,3,1),(0x4f00,1));
        // The first proper-prefix call saturates 5/3 before the other two.
        assert_eq!(run(&fs,5,3),(0xff00,1));
        for (seed,first,second) in [(0,(0x4e00,1),(0x4700,3)),(0xff00,(0xff00,1),(0xff00,1))] {
            fs[trial].code[142].kind=Kind::Local(Local::Push(seed));
            assert!(!check(&fs));
            assert_eq!(run(&fs,3,1),first);
            assert_eq!(run(&fs,5,3),second);
        }
    }

    #[test]
    fn fourth_division_presets_need_the_exception_and_the_threshold() {
        use omega64lang_core::control::Local;
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let id=front_id(&fs,"fn clock_trials ");
        let neg=front_id(&fs,"fn not ");
        let check=|fs:&[Function]| omega64lang_core::front_guard::check_trial_start(fs,id,neg);
        let run=|fs:&[Function],x:u64,y:u64,count:u64| {
            let mut vm=interpreter(fs,TICK_LIMIT);
            let mut words=[Word::default();64];
            words[..3].copy_from_slice(&[literal(x),literal(y),literal(count)]);
            let mut stack=vec![literal(42)];
            vm.function(id,&mut words,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0]),(2,literal(42)));
            stack[1].value
        };
        let x=13835058055282163714u64;
        let y=9223372036854775809u64;
        let r=4611686018427387905u64;
        assert!(check(&fs));
        // Prepending a smaller dividend inverts the first pair. The
        // exceptional four-pair suffix persists, but 011 is now present.
        for (a,b,count) in [(x,y,4),(y,r,3),(y,x,5),(8,5,4),(5,8,5)] {
            let (mut u,mut v,mut expected,mut steps)=(a,b,0,0);
            while v!=0 {
                let pair=(0..64).fold(0,|w,k| w|scalar_final(u>>k,v,true).1);
                if steps==3 { assert_eq!(pair&0x4700,0x4700); }
                expected|=pair;
                (u,v)=(v,u%v);
                steps+=1;
            }
            assert_eq!(steps,count);
            assert_eq!(expected&0x0800!=0,(a,b)!=(x,y) && (a,b)!=(y,r));
            assert_eq!(run(&fs,a,b,count),expected);
        }
        // Removing the exception and starting one round too early each
        // invent the same absent column on an actual division chain.
        for (pc,val,a,b,count) in [(37,0x4f00,x,y,4),(1,3,y,r,3)] {
            let good=run(&fs,a,b,count);
            let old=std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(val)));
            assert!(!check(&fs));
            assert_eq!(run(&fs,a,b,count)^good,0x0800);
            fs[id].code[pc].kind=old;
        }
    }

    fn trial_preset(x:u64,y:u64,count:u64) -> (u64,usize) {
        match count {
            0..=3 => (0,20),
            4 if (x,y)==(13835058055282163714,9223372036854775809) => (0x4700,67),
            4 => (0x4f00,65),
            5..=18 => (0x4f00,43),
            19..=21 => (0x5f00,45),
            _ => (0xdf00,47),
        }
    }

    // Each chain finishes its first scan with exactly 111 missing.
    // x, y, rounds, first-scan ticks, trial ticks (without arguments),
    // board ticks, second-scan visits (including zero check), mask, child bodies.
    const LAST_SCAN_CASES: &[(u64,u64,u64,usize,usize,usize,usize,u64,usize)] = &[
        (3,5,4,500,801,2565,2,65280,222),
        (3,17,4,500,772,2536,2,65280,193),
        (3,23,4,493,848,2612,2,65280,276),
        (5,12,4,500,1128,2885,5,32512,444),
        (65536,32769,4,500,983,2747,1,65280,446),
        (32769,65540,4,507,2118,3875,5,32512,1427),
        (65634,65568,4,493,1471,3235,2,65280,899),
        (5,8,5,586,887,2703,2,65280,222),
        (8,21,6,694,842,2710,1,65280,111),
        (13,21,7,802,1103,3023,2,65280,222),
        (21,34,8,917,1218,3190,2,65280,222),
        (34,89,9,1025,1173,3197,1,65280,111),
        (55,199,10,1126,1274,3350,1,65280,111),
        (32809,65554,11,1241,1458,3586,1,65280,180),
        (33033,65554,12,1349,1502,3682,1,65280,116),
        (8586,16384,12,1363,1785,3965,2,65280,343),
        (2841,16385,12,1377,1733,3913,2,65280,277),
        (131074,65801,13,1450,1673,3905,1,65280,186),
        (65801,131074,14,1565,2286,4570,2,65280,642),
        (8589934613,4294971405,15,1708,1849,4185,1,65280,104),
        (17179869200,8589942793,16,1774,1997,4385,1,65280,186),
        (8589942793,17179869200,17,1889,2682,5122,2,65280,714),
        (21451,205609,18,2011,2164,4656,1,65280,116),
        (36133,275459,19,2142,2295,4839,1,65280,116),
        (203193,1458484,20,2257,2398,4994,1,65280,104),
        (291529,2222356,21,2400,2541,5189,1,65280,104),
        (249,201,4,500,1215,2979,4,65280,552),
        (36133<<44,275459<<44,19,2142,2283,4827,1,65280,104),
        (203193<<42,1458484<<42,20,2257,2398,4994,1,65280,104),
        (74631424,568923136,21,2400,2541,5189,1,65280,104),
        (19105644544,145644322816,21,2400,2541,5189,1,65280,104),
        (4891045003264,37284946640896,21,2400,2541,5189,1,65280,104),
        (1252107520835584,9544946340069376,21,2400,2541,5189,1,65280,104),
        (320539525333909504,2443506263057760256,21,2400,2541,5189,1,65280,104),
    ];

    fn zero_body(a:u64,b:u64) -> usize {
        if b & b.wrapping_add(1)==0 {31}
        else if a<65536 || b<=16384 {245}
        else if a<4294967296 || b<=1073741824 {619}
        else {1235}
    }

    fn hard_last_base(b:u64) -> usize {
        if b<=16384 { return 242; }
        // At the tail, p >> 1 < b, and the initial shift has already
        // removed the 64th bit. Each sparse endpoint takes eight bits.
        let width=(u64::BITS-(b-1).leading_zeros()+1).min(63);
        399+72*(width as usize/8)
    }

    #[test]
    fn final_scan_last_prices_the_reached_sparse_endpoints() {
        let fs=source::parse(COMPILER.as_bytes()).unwrap();
        let hard=front_id(&fs,"fn clock_hard ");
        let last=front_id(&fs,"fn clock_last ");
        let tail=front_id(&fs,"fn clock_111 ");
        let packed=front_id(&fs,"fn clock_111_small ");
        let check=|a:u64,b:u64,p:u64,restored:bool,hit:bool,body:usize,packed_visits:usize| {
            assert!(p>>1<b,"{a}/{b}: unreduced tail {p}");
            let width=u64::BITS-p.leading_zeros();
            let groups=(width/8) as usize;
            let expected=if hit {0xff00} else {0x7f00};
            assert_eq!(scalar_last_slot(a,b),expected,"{a}/{b}");
            let old_base=if a<65536 || b<=16384 {242} else {975};
            let shift_fee=40*usize::from(restored);
            assert!(body<=old_base+shift_fee);
            assert!(body<=hard_last_base(b)+shift_fee,"{a}/{b}: {body}");
            if b<=64 {
                assert!(p<128 && body<=126+shift_fee,"{a}/{b}: p={p}, ticks={body}");
            }
            if p>=32768 {
                assert!(body<=399+72*groups+shift_fee,"{a}/{b}: {body}");
            }
            // Stop before the callee consumes its arguments to read the
            // prefix passed by each of the two real clock_last call sites.
            let (entry_budget,call_pc)=if restored {(94,48)} else {(40,12)};
            for budget in [body,body-1,entry_budget] {
                let mut vm=interpreter(&fs,budget);
                let mut slots=[Word::default();64];
                slots[..3].copy_from_slice(&[literal(0x7f00),literal(a),literal(b)]);
                let mut stack=vec![literal(42)];
                let result=vm.function(hard,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
                assert_eq!(vm.stats.ticks,budget,"{a}/{b}");
                if budget==body {
                    result.unwrap_or_else(|err| panic!("{a}/{b} at {body}: {err}"));
                    let visits=|id:usize,pc:usize| vm.stats.loop_visits
                        .get(&fs[id].code[pc].pos).copied().unwrap_or(0);
                    assert_eq!(visits(last,19),2*usize::from(restored),"{a}/{b}");
                    assert_eq!(visits(packed,48),packed_visits,"{a}/{b}");
                    // The successful last group returns from inside the
                    // loop. A miss pays for one final empty-edges check.
                    let sparse=if p<32768 {0} else {groups+usize::from(!hit)};
                    assert_eq!(visits(tail,193),sparse,"{a}/{b}, p={p:#x}");
                    assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),expected));
                } else if budget==entry_budget {
                    let pos=fs[last].code[call_pc].pos;
                    assert_eq!(result.unwrap_err(),format!(
                        "fn {last}, source byte {pos}: tick limit exceeded while entering function"));
                    assert_eq!((stack.len(),stack[0],stack[2].value,stack[3].value),
                        (4,literal(42),p,b),"{a}/{b}");
                } else {
                    let pos=fs[hard].code[19].pos;
                    assert_eq!(result.unwrap_err(),format!("fn {hard}, source byte {pos}: tick limit exceeded"),
                        "{a}/{b}");
                    assert_eq!(stack,[literal(42)],"{a}/{b}");
                }
            }
        };

        check(65534,16384,32767,false,false,227,5);
        check(65534,16385,32767,false,false,227,5);
        // The seven-bit byte path has a tighter bound than the old 242.
        // The first restored prefix at 256/64 is 128; the actual tail is 64.
        check(0,64,0,false,false,111,0);
        check(254,64,127,false,false,111,0);
        check(256,64,64,true,false,165,0);
        check(254,65,127,false,false,111,0);
        check(256,65,128,false,true,116,1);
        // 29/5 has no 111 at shift zero, but its very first reduced
        // proper prefix (shift one) hits. A terminal test alone misses it.
        assert_eq!(scalar_final(29,5,true).1 & 0x8000,0);
        assert_eq!(scalar_final(29>>1,5,true).1 & 0x8000,0x8000);
        let (r,mask)=restoring_pair(29,5);
        assert_eq!((r,mask&0x8000),(4,0x8000));
        assert_eq!(r.leading_zeros(),5u64.leading_zeros());
        for budget in [82,81] {
            let mut vm=interpreter(&fs,budget);
            let mut slots=[Word::default();64];
            slots[..3].copy_from_slice(&[literal(0x7f00),literal(29),literal(5)]);
            let mut stack=vec![literal(42)];
            let res=vm.function(hard,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
            assert_eq!(vm.stats.ticks,budget);
            assert_eq!(vm.stats.loop_visits.get(&fs[last].code[19].pos),Some(&1));
            assert!(!vm.stats.loop_visits.contains_key(&fs[packed].code[48].pos));
            if budget==82 {
                res.unwrap();
                assert!(vm.stats.ticks<=126+40);
                assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),0xff00));
            } else {
                let pos=fs[hard].code[19].pos;
                assert_eq!(res.unwrap_err(),format!("fn {hard}, source byte {pos}: tick limit exceeded"));
                assert_eq!(stack,[literal(42)]);
            }
        }
        for width in [16,23,24,31,32,39,40,47,48,55,56,62,63] {
            let groups=width/8;
            // Ones eight bits apart saturate floor(width / 8).
            let p=(0x8080_8080_8080_8080u64>>(64-8*groups))<<(width%8);
            let top=1u64<<(width-1);
            check(2*p,top,p,false,false,384+72*groups,0);
            check(2*p,top|(top>>7),p,false,true,374+72*groups,0);
        }
        let p=0x8080_8080;
        check(4*p,1<<31,p,true,false,438+72*4,0);
        check(4*p,(1<<30)|(1<<23),p,true,true,428+72*4,0);

        // The divisor class changes only after each inclusive cutoff.
        for (cutoff,at,next) in [(1<<14,242,543),(1<<22,543,615),
            (1<<30,615,687),(1<<38,687,759),(1<<46,759,831),(1<<54,831,903)] {
            for (b,base) in [(cutoff-1,at),(cutoff,at),(cutoff+1,next)] {
                let a=2*cutoff;
                let (mask,body,_)=measure_hard_slot(&fs,hard,0x7f00,a,b);
                assert_eq!(mask,scalar_last_slot(a,b),"{a}/{b}");
                assert_eq!(hard_last_base(b),base,"{a}/{b}");
                assert!(body<=base,"{a}/{b}: {body} > {base}");
            }
        }
        for b in [1<<63,(1<<63)+1,u64::MAX] {
            let (mask,body,_)=measure_hard_slot(&fs,hard,0x7f00,u64::MAX,b);
            assert_eq!(mask,scalar_last_slot(u64::MAX,b),"b={b}");
            assert!(body<=903 && hard_last_base(b)==903,"b={b}: {body}");
        }
    }

    // Original Euclidean pairs reached before the missing column is found.
    fn single_prefix_cost(mut a:u64,mut b:u64,mask:u64) -> (usize,usize,bool) {
        let missing=65280^mask;
        let (mut calls,mut cost)=(0,0);
        while b!=0 {
            calls+=1;
            cost+=match mask {
                32512 => hard_last_base(b)-20,
                61184 => zero_body(a,b)-20,
                _ => unreachable!(),
            };
            if (1..64).any(|k| scalar_final(a>>k,b,true).1 & missing != 0) {
                return (calls,cost,true);
            }
            (a,b)=(b,a%b);
        }
        (calls,cost,false)
    }

    // Nonterminal calls in the already-visited no-111 history.
    fn last_history_rate(i:usize) -> usize {
        match i {
            0..=7 => 903,
            8..=10 => 831,
            11..=13 => 759,
            14..=16 => 687,
            17..=19 => 615,
            _ => unreachable!(),
        }
    }

    fn last_history_body_limit(calls:usize) -> usize {
        assert!((1..=21).contains(&calls));
        40*(64-calls)+126+(0..calls-1).map(last_history_rate).sum::<usize>()
    }

    fn last_history_drop(n:i32) -> i32 {
        // Use only the inequality consumed by last_history. Stronger
        // estimates could hide an underpriced visit in the proof.
        (5*n-15).max(0)
    }

    #[test]
    fn last_history_prices_are_bounded_by_normalized_width_loss() {
        // Convert the allowed sum of widths into a worst-case price
        // at each position, including the first possibly inverted pair.
        let mut a=64;
        for i in 0..20 {
            let b=if i==0 {64} else {(a-1).min((126-last_history_drop(i as i32-1))/2)};
            let w=(a-1).min(b+1);
            assert!(399+72*(w as usize/8)<=last_history_rate(i),"visit {i}, width {w}");
            a=b;
        }
        // A last call at zero-based divisor height hb spends at most
        // 126+40*hb before paying shifts. Credit for hb is spent once.
        for hb in 0..64 {
            let width=(hb+2).min(63);
            let price=if hb<6 {126} else if hb<=13 {242} else {399+72*(width/8)};
            assert!(price<=126+40*hb,"height {hb}");
        }
        let mut previous=0;
        for calls in 1..=21 {
            let body=last_history_body_limit(calls);
            assert!(body>previous);
            if calls>=4 {
                let start=if calls==4 {67} else if calls<19 {43} else {45};
                assert!(1596+start+209*calls+body<=23776);
            }
            previous=body;
        }
        assert_eq!((0..20).map(last_history_rate).sum::<usize>(),15900);
        assert_eq!(last_history_body_limit(21),17746);
        assert_eq!(1596+45+209*21+last_history_body_limit(21),23776);
        assert_eq!(4156+45+(209+883)*21,27133);
        assert!(23776<23933 && 23933<27133);
    }

    #[test]
    fn mixed_price_covers_each_transition_height() {
        // Sum prices directly from two bounds on the ordered suffix.
        // This calculation uses no offset into the 111 price schedule.
        let mut peak=(0,0,0);
        for calls in 1..=21i32 {
            // End in the general scan or continue with only 101 missing.
            assert!(248*calls+58*63+914+219*(21-calls)+29*128<=18050);
            if calls==21 {continue;}
            for shifts in 0..=63-calls {
                let height=64-calls-shifts;
                let mut cost=248*calls+58*shifts+914+126+40*(height-1);
                for visit in calls..20 {
                    // Start either at the first ordered pair or at the
                    // transition. The proper prefix always fits in 63 bits.
                    let prior=125-last_history_drop(visit-1);
                    let tail=2*height-1-last_history_drop(visit-calls);
                    let hb=(prior.min(tail)-1)/2;
                    let price=(399+72*((hb+2).min(63)/8)).max(615);
                    cost+=price-40;
                }
                peak=peak.max((cost,calls,shifts));
            }
        }
        assert_eq!(peak,(18005,1,0));
        assert_eq!(1596+45+202*21+18050,23933);
        assert_eq!(6222+45+202*21+219+883*20,28388);
    }

    // Minimum total floor(log2(q)) over d completed ordered edges.
    const ZERO_WIDTH_LOSS: [usize; 17] = [0,1,2,3,5,7,9,12,15,18,21,25,29,33,37,41,45];

    fn zero_visit_width(visit:usize) -> usize {
        64-ZERO_WIDTH_LOSS[visit.saturating_sub(2)]
    }

    fn zero_tail_cost(width:usize) -> usize {
        if width<=15 {245} else {311+77*(width-15).div_ceil(4)}
    }

    fn zero_continue_cost(visit:usize) -> usize {
        zero_tail_cost((zero_visit_width(visit)-1).min(zero_visit_width(visit+1)+1))
    }

    fn zero_history_body_limit(calls:usize) -> usize {
        // Charge the remaining divisor width once, on the last visit.
        let last=if calls==1 {205} else {125};
        40*(64-calls.saturating_sub(2)) + last
            + (1..calls).map(zero_continue_cost).sum::<usize>()
    }

    #[test]
    fn only_100_ordered_history_bounds_the_clock_call() {
        // Start at any odd pair. Enumerate the incoming residue edges
        // by reconstructing a=q*b+c for each possible successor (b,c).
        let mut weights=[[0usize;8];8];
        for &minimum in &ZERO_WIDTH_LOSS[1..] {
            let mut next=[[usize::MAX;8];8];
            for b in (1usize..16).step_by(2) {
                for c in (1usize..16).step_by(2) {
                    let mut borrow=0;
                    let missing=(0..4).all(|bit| {
                        let x=(c>>bit)&1;
                        let y=(b>>bit)&1;
                        let seen=(x,y,borrow)==(1,0,0);
                        borrow=usize::from(x<y+borrow);
                        !seen
                    });
                    if !missing {continue;}
                    for q in (2usize..=16).step_by(2) {
                        let a=(q*b+c)&15;
                        let prior=weights[a/2][b/2];
                        let cost=prior.saturating_add(q.ilog2() as usize);
                        next[b/2][c/2]=next[b/2][c/2].min(cost);
                    }
                }
            }
            assert_eq!(next.iter().flatten().copied().min(),Some(minimum));
            weights=next;
        }
        for width in 1..=64 {
            let cost=zero_tail_cost((width+1).min(63));
            assert!(cost<=40*width+205);
            // Once ordered, the one- and two-bit odd divisors are repunits.
            let ordered=if width<=2 {31} else {cost};
            assert!(ordered<=40*width+125);
        }
        for (rounds,expected) in (14..=18).zip([20823,21688,22476,23187,23821]) {
            let peak=(1..=rounds).map(|calls| 1639+209*rounds+zero_history_body_limit(calls))
                .max().unwrap();
            assert_eq!(peak,expected,"{rounds} rounds");
            assert_eq!(peak,1639+209*rounds+zero_history_body_limit(rounds));
            assert!(peak<=23933);
        }
        assert_eq!(1639+209*14+(1235-20)*14+20*128,24135);
    }

    // Each first scan exhausts the chain while leaving only 100 absent.
    const ZERO_SCAN_CASES: [(u64,u64,u64); 11] = [
        (38,27,4),
        (21,47,4),
        (38,31,4),
        (75,335,4),
        (653,303,5),
        (1993,895,6),
        (15769,7031,7),
        (291685,142327,8),
        (90404389,40443511,9),
        (5236247653,2597902071,10),
        (4989716410237,2489838451071,11),
    ];

    struct ShortClockChild {
        args: (u64, u64, u64),
        mask: u64,
        single_visits: usize,
        mixed_visits: usize,
    }

    // x, y, rounds, first-scan ticks, trial ticks (without arguments),
    // board ticks (including trial arguments), and each reached child's mask and body ticks.
    const MIX_SCAN_CASES: [(u64,u64,u64,usize,usize,usize,&[(u64,usize)]);8] = [
        (5,17,4,500,951,2715,&[(0x7f00,261),(0xff00,111)]),
        (7,17,4,486,1037,2772,&[(0x5f00,194),(0xff00,278)]),
        (7516192768,18253611008,4,486,1044,2808,&[(0x5f00,201),(0xff00,278)]),
        (5368709120,18253611008,4,500,1337,3101,&[(0x7f00,613),(0xff00,145)]),
        // Longer inverted inputs include a direct hit and a 111 suffix.
        (984754597920768,11852185792937984,9,990,1288,3312,&[(0xff00,261)]),
        (3846697648128,46297600753664,9,990,1288,3312,&[(0xff00,261)]),
        (197903511453696,10292081679400960,8,903,1201,3173,&[(0xff00,261)]),
        (898789015552,43155898499072,7,795,1762,3682,&[(0x7f00,613),(0xff00,275)]),
    ];

    struct GroupClockCase {
        x:u64,
        y:u64,
        remainders:&'static [u64],
        first:(u64,usize),
        // Returned mask, exact body ticks, and the three
        // group loop visits including any terminating check.
        children:&'static [(u64,usize,[usize;3])],
        trial_ticks:usize,
    }

    const GROUP_SCAN_CASES: &[GroupClockCase] = &[
        GroupClockCase {x:11,y:27,remainders:&[11,5,1,0],first:(0x6f00,486),
            children:&[(0xef00,369,[1,0,2]),(0xef00,149,[0,0,0]),
                (0xef00,149,[0,0,0]),(0xef00,31,[0,0,0])],trial_ticks:1368},
        GroupClockCase {x:7,y:31,remainders:&[7,3,1,0],first:(0x4f00,479),
            children:&[(0x4f00,93,[0,0,0]);4],trial_ticks:1035},
        GroupClockCase {x:4294967489,y:2147483739,remainders:&[11,5,1,0],first:(0x6f00,486),
            children:&[(0xef00,1022,[2,9,5]),(0xef00,1195,[0,0,0]),
                (0xef00,149,[0,0,0]),(0xef00,31,[0,0,0])],trial_ticks:3067},
        GroupClockCase {x:22,y:54,remainders:&[22,10,2,0],first:(0x6f00,486),
            children:&[(0xff00,211,[0,0,0])],trial_ticks:734},
        GroupClockCase {x:13835058055282163714,y:9223372036854775809,
            remainders:&[4611686018427387905,4611686018427387904,1,0],first:(0x7700,509),
            children:&[(0x7700,544,[0,0,0]),(0xf700,539,[0,0,0]),
                (0xf700,100,[0,0,0]),(0xf700,3860,[1,0,2])],trial_ticks:5736},
    ];

    struct FirstMaskCase {
        x: u64,
        y: u64,
        remainders: &'static [u64],
        first: (u64, usize),
        returns: &'static [u64],
    }

    const NINE_ROUND_REPUNIT: (u64, u64) = ((1 << 34) - 1, (1 << 55) - 1);

    const FIRST_MASK_CASES: &[FirstMaskCase] = &[
        // Both 100 and 111 stay absent in the first proper scan.
        // Only the second call fills the mask, before two unused pairs.
        FirstMaskCase { x: 19173961, y: 2300875337, remainders: &[19173961, 17, 1, 0],
            first: (0x6f00, 486), returns: &[0x6f00, 0xff00] },
        // The first conversion can lead to either single-column scan.
        FirstMaskCase { x: 19, y: 47, remainders: &[19, 9, 1, 0],
            first: (0x6f00, 493), returns: &[0xef00, 0xff00] },
        FirstMaskCase { x: 362, y: 341, remainders: &[21, 5, 1, 0],
            first: (0x6f00, 486), returns: &[0x7f00; 4] },
        // A 64-bit even divisor fills both missing columns in one call.
        FirstMaskCase { x: 11 << 59, y: 27 << 59, remainders: &[11 << 59, 5 << 59, 1 << 59, 0],
            first: (0x6f00, 486), returns: &[0xff00] },
        // The first pair stays at cf00. The second adds 100; 101 never appears.
        FirstMaskCase { x: 61, y: 127, remainders: &[61, 5, 1, 0], first: (0xcf00, 486),
            returns: &[0xcf00, 0xdf00, 0xdf00, 0xdf00] },
        // Ordered from the start. The next pair uses clock_100, then exhausts the chain.
        FirstMaskCase { x: 329, y: 155, remainders: &[19, 3, 1, 0], first: (0xcf00, 486),
            returns: &[0xef00, 0xef00, 0xef00, 0xef00] },
        // A delayed switch to clock_100, with a full mask before the terminal pair.
        FirstMaskCase { x: 191, y: 6143, remainders: &[191, 31, 5, 1, 0], first: (0xcf00, 572),
            returns: &[0xcf00, 0xef00, 0xef00, 0xff00] },
        // Doubling the ordered case keeps the first mask, but the even divisor
        // lets the first child supply 100 and finish immediately.
        FirstMaskCase { x: 658, y: 310, remainders: &[38, 6, 2, 0], first: (0xcf00, 486),
            returns: &[0xff00] },
        // A full-width initial divisor, still with both slots missing on the first return.
        FirstMaskCase { x: 31, y: u64::MAX - 320, remainders: &[31, 5, 1, 0], first: (0xcf00, 486),
            returns: &[0xcf00, 0xef00, 0xff00] },
        // The least maximum operand for a proper 100 hit is 62.
        FirstMaskCase { x: 14, y: 62, remainders: &[14, 6, 2, 0], first: (0x4f00, 479),
            returns: &[0x5f00; 4] },
        // The least maximum operand for a proper 111 hit is 69. The same
        // child supplies 101 and the remaining children use clock_100.
        FirstMaskCase { x: 69, y: 31, remainders: &[7, 3, 1, 0], first: (0x4f00, 479),
            returns: &[0xef00; 4] },
        // Doubling 69/31 adds 100 in the first child and stops the proper scan.
        FirstMaskCase { x: 138, y: 62, remainders: &[14, 6, 2, 0], first: (0x4f00, 479),
            returns: &[0xff00] },
        FirstMaskCase { x: NINE_ROUND_REPUNIT.0, y: NINE_ROUND_REPUNIT.1,
            remainders: &[17179869183, 2097151, 8191, 255, 31, 7, 3, 1, 0],
            first: (0x4f00, 962), returns: &[0x4f00; 9] },
        // The largest power-of-two scale that fits gives a 64-bit divisor.
        // It preserves the nine final trials' mask but exposes proper 100.
        FirstMaskCase { x: NINE_ROUND_REPUNIT.0 << 9, y: NINE_ROUND_REPUNIT.1 << 9,
            remainders: &[8796093021696, 1073741312, 4193792, 130560, 15872, 3584, 1536, 512, 0],
            first: (0x4f00, 962), returns: &[0x5f00; 9] },
    ];

    // For the #127 controls, pin the subtraction mask over all original pairs.
    const GROUP_MEDIUM_CASES: &[(u64,u64,u64,Option<u64>)] = &[
        (169,420,6,None),(u64::MAX-32,27,6,None),(5275648,27557888,6,None),
        (255,8191,6,Some(0x4f00)),(2097151,8191,6,Some(0x4f00)),
        (7936,7681,6,Some(0xff00)),
        // (2^p-1) % (2^q-1) = 2^(p%q)-1.
        (8191,2097151,7,Some(0x4f00)),((1<<34)-1,2097151,7,Some(0x4f00)),
        (2097151,(1<<34)-1,8,Some(0x4f00)),((1<<55)-1,(1<<34)-1,8,Some(0x4f00)),
        ((1<<39)-1,u64::MAX,8,Some(0x4f00)),
    ];

    // Original #128 overestimates and adjacent round counts, plus both
    // divisor thresholds. Pin the independent full-chain and credit bounds.
    // x, y, division count, group limit, width-credit limit.
    const WIDTH_CREDIT_CASES: &[(u64,u64,u64,usize,usize)] = &[
        (17590038560768,547608330240,5,15906,14536),
        (547608330240,17590038560768,6,18017,16647),
        (17590038560768,18137646891008,7,20128,18758),
        (3604480,2228224,8,15919,15339),
        (2228224,3604480,9,17240,16660),
        (3604480,5832704,10,18561,17981),
        (1597,987,15,15584,16319),
        (2584,1597,16,16325,17060),
        (4181,2584,17,17066,17801),
        (805586358,1073741823,9,15933,16660),
        (264060911,1073741824,9,14773,16660),
        (1061690695,1073741825,9,16080,22980),
        (11809,16383,16,16472,17060),
        (11823,16384,16,16325,17060),
        (12098,16385,16,16619,25907),
        // Same quotients at adjacent round counts. Price the entire
        // chain as well as the initial divisor class, even on early exits.
        (73014444032,118111600640,9,24350,22980),
        (118111600640,191126044672,10,26461,25091),
        (395313152,639631360,14,23845,23265),
        (639631360,1034944512,15,25166,24586),
        (6765,10946,20,19291,20026),
        (10946,17711,21,20032,32514),
        (17711,28657,22,20775,33837),
    ];

    const DOUBLE_ABSENCE_SLOTS: u64 = (1<<12) | (1<<15);

    fn restoring_pair(a:u64,b:u64) -> (u64,u64) {
        // Observe each trial before restoring it, including trials that borrow.
        let (mut remainder,mut mask)=(0,0);
        for i in (0..64).rev() {
            let trial=(remainder<<1)|((a>>i)&1);
            let (mut difference,mut borrow)=(0,0);
            for j in 0..64 {
                let x=(trial>>j)&1;
                let y=(b>>j)&1;
                mask|=1<<(8+4*x+2*y+borrow);
                difference|=(x^y^borrow)<<j;
                borrow=u64::from(x<y+borrow);
            }
            remainder=if borrow==0 {difference} else {trial};
        }
        (remainder,mask)
    }

    fn mixed_prefix_cost(mut a:u64,mut b:u64) -> usize {
        let mut cost=0;
        while b!=0 {
            cost+=219;
            let seen=(1..64).fold(0,|mask,k| mask|scalar_final(a>>k,b,false).1);
            (a,b)=(b,a%b);
            match (seen&8192!=0,seen&32768!=0) {
                (true,true) => break,
                (true,false) => return cost+single_prefix_cost(a,b,32512).1,
                (false,true) => {
                    while b!=0 {
                        cost+=219;
                        (a,b)=(b,a%b);
                    }
                    break;
                }
                (false,false) => {}
            }
        }
        cost
    }

    #[test]
    fn final_scan_stops_at_return_or_prefix_loop() {
        use omega64lang_core::control::Local;
        let mut fs=source::parse(COMPILER.as_bytes()).unwrap();
        let trial=front_id(&fs,"fn clock_trials ");
        let used=front_id(&fs,"fn div_used ");
        let neg=front_id(&fs,"fn not ");
        let small=front_id(&fs,"fn clock_slots ");
        let mixed=front_id(&fs,"fn clock_mixed ");
        let hard=front_id(&fs,"fn clock_hard ");
        let one=front_id(&fs,"fn clock_100 ");
        let last=front_id(&fs,"fn clock_last ");
        let tail=front_id(&fs,"fn clock_111 ");
        let packed=front_id(&fs,"fn clock_111_small ");
        let checked=|fs:&[Function]| omega64lang_core::front_guard::check_final_scan(fs,trial,neg,used)
            && omega64lang_core::front_guard::check_trial_start(fs,trial,neg)
            && omega64lang_core::front_guard::check_proper_scan(fs,trial,neg)
            && omega64lang_core::front_guard::check_trial_dispatch(fs,trial,small,hard);
        assert!(checked(&fs),"{:?}",&fs[trial].code[132..]);
        let mut paths=0;
        let mut run=|fs:&[Function],x:u64,y:u64,count:u64| {
            let original_mask=GROUP_MEDIUM_CASES.iter()
                .find(|case| (case.0,case.1)==(x,y)).and_then(|case| case.3);
            let group_case=GROUP_SCAN_CASES.iter().find(|case| (case.x,case.y)==(x,y));
            let first_mask_case=FIRST_MASK_CASES.iter().find(|case| (case.x,case.y)==(x,y));
            let width_case=WIDTH_CREDIT_CASES.iter().any(|case| (case.0,case.1)==(x,y));
            let (short_first, short_children): (_, &[ShortClockChild]) = match (x,y) {
                (0,5) => ((0x0e00,255), &[
                    ShortClockChild { args: (0,5,0x0e00), mask: 0x0e00, single_visits: 0, mixed_visits: 0 },
                ]),
                (5,5) => ((0x4100,253), &[
                    ShortClockChild { args: (5,5,0x4100), mask: 0x6f00, single_visits: 0, mixed_visits: 0 },
                ]),
                (10,5) => ((0x0e00,255), &[
                    ShortClockChild { args: (10,5,0x0e00), mask: 0x6f00, single_visits: 0, mixed_visits: 2 },
                ]),
                (10,15) => ((0xdf00,717), &[
                    ShortClockChild { args: (10,15,0xdf00), mask: 0xdf00, single_visits: 0, mixed_visits: 0 },
                    ShortClockChild { args: (15,10,0xdf00), mask: 0xdf00, single_visits: 0, mixed_visits: 0 },
                    ShortClockChild { args: (10,5,0xdf00), mask: 0xff00, single_visits: 2, mixed_visits: 0 },
                ]),
                (0,9223372036854775809) => ((0x0e00,255), &[
                    ShortClockChild { args: (0,9223372036854775809,0x0e00), mask: 0x0e00, single_visits: 0, mixed_visits: 0 },
                ]),
                _ => ((0,0), &[]),
            };
            let loop_visits = |stats: &Stats, id: usize, pc: usize| {
                stats.loop_visits.get(&fs[id].code[pc].pos).copied().unwrap_or(0)
            };
            let (mut sel,mut ticks)=trial_preset(x,y,count);
            let (mut a,mut b)=(x,y);
            let trial_start=ticks;
            let mut first_visits=0;
            loop {
                first_visits+=1;
                ticks+=10;
                if b==0 {break;}
                let (word,flags,cost)=scalar_final(a,b,count<4);
                if let Some(case)=first_mask_case {
                    let r=a%b;
                    let absent=0xb000 & !case.first.0;
                    assert_eq!(flags&absent,0,"{x}/{y}: final trial at {a}/{b}");
                    assert_eq!(r,case.remainders[first_visits-1],"{x}/{y}");
                    if case.first.0==0x6f00 {
                        assert_eq!(word&word.wrapping_sub(b),0,"{x}/{y} at {a}/{b}");
                    } else {
                        assert_eq!(r&b,r,"{x}/{y}: remainder subset at {a}/{b}");
                        assert_eq!(b.trailing_zeros(),y.trailing_zeros(),"{x}/{y} at {a}/{b}");
                    }
                    if case.first.0==0x4f00 && r!=0 {
                        assert!(r < 1u64 << (b-r).trailing_zeros(),"{x}/{y} at {a}/{b}");
                        if first_visits>1 {
                            let width=|w:u64| u64::BITS-w.leading_zeros()-y.trailing_zeros();
                            assert!(width(a)>=width(b)+width(r),"{x}/{y} at {a}/{b}");
                        }
                    }
                }
                sel|=flags;
                ticks+=cost;
                if sel==65280 {ticks+=8;break;}
                ticks+=18;
                (a,b)=(b,a%b);
            }
            if !short_children.is_empty() {
                assert_eq!((sel,ticks,b),(short_first.0,short_first.1,0),"{x}/{y} first scan");
            }
            if let Some(case)=group_case {
                assert_eq!((sel,ticks,b),(case.first.0,case.first.1,0),"{x}/{y} first scan");
            }
            if let Some(case)=first_mask_case {
                assert_eq!((sel,ticks,b),(case.first.0,case.first.1,0),"{x}/{y} first scan");
            }
            if let Some(mask)=original_mask {
                let first=if mask & DOUBLE_ABSENCE_SLOTS==0 {0x4f00} else {0x6f00};
                let fee=53+101*count as usize+7*usize::from(first==0x6f00);
                assert_eq!((sel,ticks,b),(first,fee,0),"{x}/{y} first scan");
            }
            let rate=if count<4 {260} else {101+7*(sel & 0xb000).count_ones() as usize};
            let scan_limit=trial_start+10+rate*count as usize;
            assert!(ticks <= scan_limit,"final scan {x}/{y} at {ticks}");
            if count>=4 {
                match sel {
                    24320 => assert_eq!(rate,108),
                    32512|57088|61184 => assert_eq!(rate,115),
                    65280 => assert_eq!(rate,122),
                    _ => assert!(rate<=if sel & 0xb000 == 0xb000 {122} else {115}),
                }
                if (x,y)==(3,5) { assert_eq!((scan_limit,trial_start+10+122*count as usize),(535,563)); }
                if (x,y)==(21451<<40,205609<<40) {
                    assert_eq!((count,sel,ticks,scan_limit),(18,32512,2011,2123));
                }
            }
            let mut vm=interpreter(fs,ticks);
            let mut slots=[Word::default();64];
            for (j,v) in [(0,x),(1,y),(2,count)] {
                slots[j]=literal(v);
            }
            let mut stack=vec![literal(42)];
            let res=vm.function(trial,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
            if b==0 {
                let pos=fs[trial].code[132].pos;
                let err=res.unwrap_err();
                assert!(err.contains(&format!("fn {trial}, source byte {pos}: tick limit exceeded")),
                    "{x}/{y} cost {ticks}: {err}");
                assert_eq!(stack,[literal(42)]);
                assert_eq!(first_visits,count as usize+1);
                if !short_children.is_empty() || group_case.is_some() || first_mask_case.is_some()
                    || original_mask.is_some() || width_case
                    || (count>=4 && matches!(sel,24320|32512|61184)) {
                    let mut short=interpreter(fs,ticks-1);
                    let mut state=[Word::default();64];
                    state[..3].copy_from_slice(&[literal(x),literal(y),literal(count)]);
                    let mut stack=vec![literal(42)];
                    let err=short.function(trial,&mut state,ReplayFrame{pc:0,depth:2,base:1},&mut stack)
                        .unwrap_err();
                    let pc=fs[trial].code[49].pos;
                    assert_eq!(err,format!("fn {trial}, source byte {pc}: tick limit exceeded"));
                    assert_eq!(short.stats.ticks,ticks-1);
                    assert_eq!(short.stats.loop_visits[&fs[trial].code[46].pos],first_visits);
                    // The final zero test produces a traced word.
                    assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),1));
                    assert!(stack[1].origin.is_some());
                }
            } else {
                res.unwrap();
                assert_eq!(stack.len(),2);
                assert_eq!((stack[0],stack[1].value),(literal(42),65280));
                // Return itself is free. With one fewer tick the Get
                // immediately before it cannot load the completed mask.
                let mut short=interpreter(fs,ticks-1);
                let mut state=[Word::default();64];
                state[..3].copy_from_slice(&[literal(x),literal(y),literal(count)]);
                let mut stack=vec![literal(42)];
                let err=short.function(trial,&mut state,ReplayFrame{pc:0,depth:2,base:1},&mut stack)
                    .unwrap_err();
                let pc=fs[trial].code[120].pos;
                assert_eq!(err,format!("fn {trial}, source byte {pc}: tick limit exceeded"));
                assert_eq!((short.stats.ticks,stack),(ticks-1,vec![literal(42)]));
            }
            assert_eq!(vm.stats.ticks,ticks);
            assert_eq!(vm.stats.loop_visits[&fs[trial].code[46].pos],first_visits);
            assert_eq!((slots[0].value,slots[1].value,slots[2].value),(x,y,count));
            assert_eq!((slots[3].value,slots[4].value,slots[8].value),(a,b,sel));
            // At the same four-round count, 19/7 needs 101 and 3/5 needs
            // 111. Only the first mask qualifies for the 101 body bound.
            match (x,y) {
                (19,7) | (3,8) => assert_eq!((count,b,sel),(4,0,57088)),
                (7,45) | (7,59) | (9,49) | (39,17) => assert_eq!((count,b,sel),(4,0,0x5f00)),
                (3,4611686018427387906) => assert_eq!((count,b,sel),(2,0,0x5f00)),
                (8,13) => assert_eq!((count,sel),(6,65280)),
                (547608330240,17590038560768) | (17590038560768,547608330240) =>
                    assert_eq!((b,sel),(0,0x4f00)),
                (3604480,2228224) => assert_eq!((b,sel),(0,0x7f00)),
                (2228224,3604480) | (2584,1597) => assert_ne!(b,0),
                _ => {}
            }
            let last_case=LAST_SCAN_CASES.iter().find(|c| (c.0,c.1)==(x,y));
            let mix_case=MIX_SCAN_CASES.iter().find(|c| (c.0,c.1)==(x,y));
            if let Some(&(_,_,n,first,_,_,_))=mix_case {
                assert_eq!((count,b,sel,ticks),(n,0,24320,first),"{x}/{y}");
            }
            if let Some(&(_,_,n,first,_,_,_,_,_))=last_case {
                assert_eq!((count,b,sel,ticks),(n,0,32512,first),"{x}/{y}");
            }
            if let Some(&(_,_,n))=ZERO_SCAN_CASES.iter().find(|c| (c.0,c.1)==(x,y)) {
                assert_eq!((count,b,sel),(n,0,61184),"{x}/{y}");
            }
            match (x,y) {
                (38,27) | (75,335) => assert_eq!((count,b,sel,ticks),(4,0,61184,500)),
                (21,47) | (38,31) => assert_eq!((count,b,sel,ticks),(4,0,61184,493)),
                (203,895) => assert_eq!((count,b,sel,ticks),(6,0,61184,694)),
                _ => {}
            }
            // Continue from the original three inputs and check both loop exits.
            if b==0 {
                let needs_101=count>=4 && sel==57088;
                let needs_111=(4..22).contains(&count) && sel==32512;
                let needs_100=(4..19).contains(&count) && sel==61184;
                let needs_both=(4..22).contains(&count) && sel==24320;
                let zero_probe=needs_100 && matches!((x,y),(203,895)|(38,27)|(75,335));
                let check_children=needs_both || group_case.is_some() || original_mask.is_some()
                    || width_case || last_case.is_some() || zero_probe || first_mask_case.is_some();
                let child_visits=|stats:&Stats| {
                    if zero_probe {[34,97,167].map(|pc| loop_visits(stats,one,pc))}
                    else {grouped_visits(fs,hard,stats)}
                };
                let single=(needs_111 || needs_100).then(|| single_prefix_cost(x,y,sel));
                let (mut u,mut v,mut pos,mut visits)=(x,y,0,0);
                let mut body_ticks=0;
                let mut history_shift_caps=0;
                let mut group_total=[0;3];
                let scan_start=ticks;
                loop {
                    visits+=1;
                    ticks+=10;
                    if v==0 {break;}
                    let mut argv=vec![literal(sel),literal(u),literal(v)];
                    let child=if count<4 {
                        argv.push(literal(pos));
                        pos+=1;
                        small
                    } else {hard};
                    let mut sub=interpreter(fs,TICK_LIMIT);
                    let seed=sel;
                    sub.call(trial,child,ROOT_FRAME,&mut argv,|e|e).unwrap();
                    // Count the nested call including its argument charge.
                    ticks+=sub.stats.ticks+if count<4 {19} else {11};
                    let body=sub.stats.ticks-fs[child].args;
                    if count>=4 {
                        assert!(body<=group_body_limit(u,v),"{x}/{y} at {u}/{v}: {body}");
                    }
                    if (count>=4 && seed==32512) || needs_100 {
                        let shifts=(v.leading_zeros() as usize)
                            .saturating_sub(u.leading_zeros() as usize+1);
                        let base=if seed==32512 {
                            hard_last_base(v)
                        } else {
                            zero_body(u,v)
                        };
                        assert!(body<=base+40*shifts,"{x}/{y} at {u}/{v}: {body}");
                        if seed==32512 && u<65536 {
                            assert!(body<=242+40*shifts,"{x}/{y} at {u}/{v}: {body}");
                        }
                        if seed==32512 && v<=64 {
                            assert!(body<=126+40*shifts,"{x}/{y} at {u}/{v}: {body}");
                        }
                    }
                    if needs_100 {
                        let loop_count=|pc:usize| sub.stats.loop_visits
                            .get(&fs[one].code[pc].pos).copied().unwrap_or(0);
                        let expected=match (u,v) {
                            (38,27) | (75,335) | (75,35) | (203,895) => Some((181,1,0,3)),
                            (27,11) | (11,5) | (21,47) => Some((149,1,0,2)),
                            (47,21) => Some((134,1,0,1)),
                            (335,75) => Some((220,2,0,3)),
                            (35,5) => Some((93,1,0,0)),
                            (895,203) => Some((173,2,0,1)),
                            (5,1) | (38,31) | (31,7) | (7,3) | (3,1) => Some((31,0,0,0)),
                            _ => None,
                        };
                        if let Some(expected)=expected {
                            assert_eq!((body,loop_count(34),loop_count(97),loop_count(167)),
                                expected,"{x}/{y} at {u}/{v}");
                        }
                    }
                    if last_case.is_some() {
                        let loop_count=|id:usize,pc:usize| sub.stats.loop_visits
                            .get(&fs[id].code[pc].pos).copied().unwrap_or(0);
                        // Check the reached loops and body fees on actual
                        // dispatches, including the terminating loop check.
                        let observed=(body,loop_count(last,19),loop_count(packed,48),
                            loop_count(tail,193));
                        let expected=match (u,v) {
                            (3,5) | (5,3) => Some((111,0,0,0)),
                            (17,3) => Some((82,1,0,0)),
                            (23,3) => Some((165,2,0,0)),
                            (65536,32769) => Some((446,0,0,1)),
                            (32769,65540) => Some((227,0,5,0)),
                            (65540,32769) => Some((456,0,0,2)),
                            (32769,2) => Some((633,14,0,0)),
                            (65568,66) => Some((443,9,1,0)),
                            (32809,65554) => Some((180,0,3,0)),
                            (131074,65801) => Some((186,0,0,0)),
                            _ => None,
                        };
                        if let Some(expected)=expected {
                            assert_eq!(observed,expected,"{x}/{y} at {u}/{v}");
                        }
                        match (u,v) {
                            (8586,16384) => assert_eq!(body,227),
                            (16384,8586) => assert_eq!(body,116),
                            (2841,16385) => assert_eq!(body,195),
                            (16385,2841) => assert_eq!(body,82),
                            _ => {}
                        }
                    }
                    if count<4 {
                        let position=pos-1;
                        let limit=if position<2 {5690} else {4770};
                        assert!(body<=limit,"{x}/{y} at {u}/{v}, position {position}: {body}");
                        if position==2 {
                            assert_eq!(loop_visits(&sub.stats,mixed,30),0,"{x}/{y} third pair");
                        }
                        if !short_children.is_empty() {
                            let expected=&short_children[position as usize];
                            if (x,y)==(10,15) {
                                // At 15/10 the run of ones in 7 selects the two endpoints.
                                assert_eq!(body,[454,692,559][position as usize]);
                                if position==1 {
                                    for (pc,budget,p) in [(354,319,7u64),(363,492,1)] {
                                        let mut probe=interpreter(fs,budget);
                                        let mut args=vec![literal(sel),literal(u),literal(v),literal(position)];
                                        let err=probe.call(trial,small,ROOT_FRAME,&mut args,|e|e).unwrap_err();
                                        let byte=fs[small].code[pc].pos;
                                        assert_eq!(err,format!("fn {small}, source byte {byte}: tick limit exceeded while entering function"));
                                        assert_eq!(args.iter().map(|w|w.value).collect::<Vec<_>>(),
                                            [sel,p,v,p.wrapping_sub(v),8]);
                                    }
                                }
                            }
                            assert_eq!((u,v,sel),expected.args,"{x}/{y} position {position}");
                            assert_eq!(argv[0].value,expected.mask,"{x}/{y} position {position}");
                            assert_eq!(loop_visits(&sub.stats,small,874),expected.single_visits);
                            assert_eq!(loop_visits(&sub.stats,mixed,30),expected.mixed_visits);
                            for pc in [20,844,933] {
                                assert_eq!(loop_visits(&sub.stats,small,pc),0,"{x}/{y} position {position}");
                            }
                            // Stop the original trial just after the returned mask,
                            // before >sel and the seven ticks that advance position.
                            let budget=ticks-8;
                            let mut actual=interpreter(fs,budget);
                            let mut state=[Word::default();64];
                            state[..3].copy_from_slice(&[literal(x),literal(y),literal(count)]);
                            let mut stack=vec![literal(42)];
                            let err=actual.function(trial,&mut state,ReplayFrame{pc:0,depth:2,base:1},&mut stack)
                                .unwrap_err();
                            let pc=fs[trial].code[147].pos;
                            assert_eq!(err,format!("fn {trial}, source byte {pc}: tick limit exceeded"));
                            assert_eq!(actual.stats.ticks,budget);
                            assert_eq!((state[0].value,state[1].value,state[8].value,state[9].value),
                                (u,v,sel,position));
                            assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),expected.mask));
                            let through=&short_children[..=position as usize];
                            assert_eq!(loop_visits(&actual.stats,small,874),
                                through.iter().map(|step| step.single_visits).sum::<usize>());
                            assert_eq!(loop_visits(&actual.stats,mixed,30),
                                through.iter().map(|step| step.mixed_visits).sum::<usize>());
                        }
                        if v.is_power_of_two() {
                            assert!(body<=137,"{x}/{y} visit {pos}: {body}");
                        } else if v==3 {
                            assert!(body<=2842,"{x}/{y} visit {pos}: {body}");
                            if pos>1 && (y<=4 || u.is_power_of_two()) { assert!(body<=137); }
                        }
                        if x==3 && (y==16 || y==1<<62) && pos==2 {
                            assert_eq!((u,v,body),(y,3,118));
                        }
                        if (x,y)==(3,(1<<62)+2) {
                            assert_eq!((v,body),if pos==1 {(y,678)} else {(3,2798)});
                        }
                    }
                    body_ticks+=body;
                    for k in 1..64 {
                        sel|=scalar_final(u>>k,v,true).1;
                    }
                    assert_eq!(argv.len(),1);
                    assert_eq!(argv[0].value,sel,"{x}/{y} at {u}/{v}");
                    if let Some(case)=first_mask_case {
                        let (r,mask)=restoring_pair(u,v);
                        assert_eq!((r,seed|mask),(case.remainders[visits-1],sel),"{x}/{y} at {u}/{v}");
                        assert_eq!(Some(&sel),case.returns.get(visits-1),"{x}/{y} at {u}/{v}");
                        if case.first.0==0x6f00 {
                            let shifts=(v.leading_zeros() as usize)
                                .saturating_sub(u.leading_zeros() as usize+1);
                            let limit=match seed {
                                0x6f00 => group_base(u,v).min(1870)+58*shifts,
                                0x7f00 => hard_last_base(v)+40*shifts,
                                0xef00 => zero_body(u,v)+40*shifts,
                                _ => panic!("{x}/{y}: unexpected seed {seed:x}"),
                            };
                            assert!(body<=limit,"{u}/{v}: {body} > {limit}");
                            if sel==0x6f00 && r>0 {
                                assert_eq!(v&r&1,1);
                                assert!(r.leading_zeros()>v.leading_zeros());
                            }
                        }
                        if case.first.0==0xcf00 {
                            let shifts=(v.leading_zeros() as usize)
                                .saturating_sub(u.leading_zeros() as usize+1);
                            if sel&0x2000==0 {
                                assert!(body<=248+58*shifts,"{u}/{v}: {body}");
                                assert_eq!(grouped_visits(fs,hard,&sub.stats),[0;3],"{u}/{v}");
                            }
                            if seed==0xef00 {
                                assert!(body<=zero_body(u,v)+40*shifts,"{u}/{v}: {body}");
                                assert_eq!(grouped_visits(fs,hard,&sub.stats),[0;3],"{u}/{v}");
                            }
                        }
                        assert_eq!(loop_visits(&sub.stats,one,34)>0,
                            seed==0xef00 && v&v.wrapping_add(1)!=0,"{u}/{v}");
                    }
                    if (x,y)==NINE_ROUND_REPUNIT { assert_eq!(body,93); }
                    if needs_100 {
                        let width=|word:u64| (u64::BITS-word.leading_zeros()) as usize;
                        let (a_width,b_width)=(width(u),width(v));
                        let shifts=a_width.saturating_sub(b_width+1);
                        let tail=(a_width-1).min(b_width+1);
                        let (r,mask)=restoring_pair(u,v);
                        assert_eq!((r,seed|mask),(u%v,sel),"{x}/{y} at {u}/{v}");
                        let (last_trial,last_mask,_)=scalar_final(u,v,true);
                        assert_eq!(last_mask&0x1000,0,"{x}/{y} at {u}/{v}");
                        assert!(a_width<=zero_visit_width(visits),"{x}/{y} at {u}/{v}");
                        assert!(body<=40*shifts+zero_tail_cost(tail),"{x}/{y} at {u}/{v}");
                        if visits>1 {
                            assert!(u>v && u&v&1==1,"{x}/{y} at {u}/{v}");
                        }
                        if sel==0xef00 && r!=0 {
                            assert_eq!(v&r&1,1,"{x}/{y} at {u}/{v}");
                            if visits>1 {
                                assert_eq!((u/v)&1,0,"{x}/{y} at {u}/{v}");
                                assert_eq!(last_trial,r,"{x}/{y} at {u}/{v}");
                                let q=((u/v-1)&15)+1;
                                assert!(a_width>=b_width+q.ilog2() as usize,"{x}/{y}");
                            }
                            assert!(body<=40*shifts+zero_continue_cost(visits),"{x}/{y}");
                        } else {
                            let last_credit=if visits==1 {205} else {125};
                            assert!(body<=40*(shifts+b_width)+last_credit,"{x}/{y}");
                        }
                    }
                    if needs_111 {
                        // Only a completed miss can justify the next width
                        // restriction. The current pair may supply 111.
                        let width=|word:u64| 64-word.leading_zeros() as usize;
                        let (r,mask)=restoring_pair(u,v);
                        assert_eq!((r,sel),(u%v,seed|mask),"{x}/{y} at {u}/{v}");
                        if visits>1 {
                            assert!(width(u)>width(v),"{x}/{y} at {u}/{v}");
                            let drop=last_history_drop(visits as i32-2) as usize;
                            assert!(width(u)+width(v)+drop<=width(y)+width(x%y),
                                "{x}/{y} at {u}/{v}");
                        }
                        let shifts=width(u).saturating_sub(width(v)+1);
                        history_shift_caps+=shifts;
                        if sel!=65280 && r!=0 {
                            assert_eq!(mask&0x8000,0,"{x}/{y} at {u}/{v}");
                            assert!(width(r)<width(v),"{x}/{y} at {u}/{v}");
                            assert!(body<=last_history_rate(visits-1)+40*shifts,
                                "{x}/{y} at {u}/{v}: {body}");
                        } else {
                            let hb=width(v)-1;
                            assert!(body<=126+40*(hb+shifts),"{x}/{y} at {u}/{v}: {body}");
                            assert!(history_shift_caps+hb+visits<=64,"{x}/{y}");
                            assert!(body_ticks<=last_history_body_limit(visits),"{x}/{y}");
                        }
                    }
                    if needs_both || original_mask.is_some() || width_case {
                        let (remainder,mask)=restoring_pair(u,v);
                        assert_eq!(remainder,u%v,"{x}/{y} at {u}/{v}");
                        assert_eq!(argv[0].value,seed|mask,"{x}/{y} at {u}/{v}");
                        if needs_both {
                            if visits>1 && seed & 0x8000 == 0 {
                                let ha=63-u.leading_zeros() as usize;
                                let hb=63-v.leading_zeros() as usize;
                                assert!(ha>hb && ha+hb+5*(visits-2)<=140,
                                    "{x}/{y} at {u}/{v}");
                            }
                            // For a successor whose 111 is still missing, the
                            // completed pair must miss 111 at every trial.
                            if sel & 0x8000 == 0 && remainder != 0 {
                                assert_eq!(mask & 0x8000,0,"{x}/{y} at {u}/{v}");
                                assert!(remainder.leading_zeros()>v.leading_zeros(),
                                    "{x}/{y} at {u}/{v}");
                            }
                            if matches!(seed,0x5f00|0xdf00) {
                                let shifts=loop_visits(&sub.stats,hard,74).saturating_sub(1);
                                let cap=(v.leading_zeros() as usize)
                                    .saturating_sub(u.leading_zeros() as usize+1);
                                assert!(shifts<=cap,"{x}/{y} at {u}/{v}");
                                assert_eq!(loop_visits(&sub.stats,last,19),0,"{x}/{y} at {u}/{v}");
                                assert_eq!(grouped_visits(fs,hard,&sub.stats),[0;3],"{x}/{y} at {u}/{v}");
                                if (x,y)==(7,45) {
                                    assert_eq!((sel,shifts),[(0x5f00,0),(0xff00,1)][visits-1]);
                                }
                                let conversion=seed==0x5f00 && sel & 0x2000 != 0;
                                assert!(body<=248+58*shifts+914*usize::from(conversion),
                                    "{x}/{y} at {u}/{v}: {body}");
                            } else {
                                assert_eq!(seed,0x7f00,"{x}/{y} at {u}/{v}");
                                assert_eq!(loop_visits(&sub.stats,hard,74),0,"{x}/{y} at {u}/{v}");
                                if (u,v)==(43155898499072,898789015552) {
                                    // Four reductions and the terminating guard.
                                    assert_eq!(loop_visits(&sub.stats,last,19),5);
                                }
                            }
                            match (x,y) {
                                (7,59) => {
                                    assert_eq!(sel,0x5f00);
                                    if remainder==0 {
                                        assert_eq!(loop_visits(&sub.stats,hard,74),0);
                                    }
                                }
                                (9,49) => assert_eq!(sel,0x7f00),
                                (39,17) => assert_eq!(sel,[0x7f00,0xff00][visits-1]),
                                _ => {}
                            }
                        }
                        if (u,v)==(7936,7681) {
                            assert_eq!((remainder,mask & DOUBLE_ABSENCE_SLOTS),(255,0x1000));
                        }
                        if (x,y)==(7936,7681) { assert_eq!(body,[467,82][visits-1]); }
                    }
                    if let Some(case)=group_case {
                        let (mask,fee,groups)=case.children[visits-1];
                        assert_eq!(sel,mask,"{x}/{y} at {u}/{v}");
                        assert_eq!(body,fee,"{u}/{v}");
                        assert_eq!(grouped_visits(fs,hard,&sub.stats),groups,"{u}/{v}");
                    }
                    if check_children {
                        let groups=child_visits(&sub.stats);
                        for j in 0..3 { group_total[j]+=groups[j]; }
                        // The real caller has the result on its stack before >sel.
                        let budget=ticks-1;
                        let mut actual=interpreter(fs,budget);
                        let mut state=[Word::default();64];
                        state[..3].copy_from_slice(&[literal(x),literal(y),literal(count)]);
                        let mut stack=vec![literal(42)];
                        let err=actual.function(trial,&mut state,ReplayFrame{pc:0,depth:2,base:1},&mut stack)
                            .unwrap_err();
                        let pc=fs[trial].code[157].pos;
                        assert_eq!(err,format!("fn {trial}, source byte {pc}: tick limit exceeded"));
                        assert_eq!(actual.stats.ticks,budget);
                        assert_eq!((state[0].value,state[1].value,state[8].value),(u,v,seed));
                        if zero_probe || first_mask_case.is_some() {
                            // The previous ordinary remainder becomes this divisor.
                            assert_eq!(state[5].value,if visits==1 {0} else {v},"{x}/{y}");
                            assert_eq!(loop_visits(&actual.stats,trial,132),visits,"{x}/{y}");
                        }
                        assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),sel));
                        assert_eq!(child_visits(&actual.stats),group_total);
                    }
                    if let Some(case)=mix_case {
                        assert_eq!(Some(&(sel,body)),case.6.get(visits-1),"{x}/{y} at {u}/{v}");
                    }
                    if check_children {
                        for budget in [body,body-1] {
                            let mut exact=interpreter(fs,budget);
                            let mut slots=[Word::default();64];
                            slots[..3].copy_from_slice(&[literal(seed),literal(u),literal(v)]);
                            let mut stack=vec![literal(42)];
                            let res=exact.function(child,&mut slots,
                                ReplayFrame{pc:0,depth:2,base:1},&mut stack);
                            assert_eq!(exact.stats.ticks,budget);
                            if budget==body {
                                res.unwrap();
                                assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),sel));
                            } else {
                                assert!(res.unwrap_err().contains("tick limit exceeded"));
                                assert_eq!(stack[0],literal(42));
                            }
                        }
                    }
                    if sel==65280 {ticks+=7;break;}
                    ticks+=18;
                    (u,v)=(v,u%v);
                }
                if !short_children.is_empty() {
                    assert_eq!(pos as usize,short_children.len(),"{x}/{y} child calls");
                }
                paths |= 1 << (2*usize::from(count<4)+usize::from(v!=0));
                // Only the bodies remain outside the per-round bound.
                let limit=10+(if count<4 {51} else {42})*count as usize;
                assert!(ticks-scan_start <= limit+body_ticks,"prefix scan {x}/{y} at {ticks}");
                if count>=4 {
                    let (rate,tail)=width_credit_rates(y);
                    let limit=29*128+rate*(count as usize-1)+tail;
                    assert!(body_ticks<=limit,"{x}/{y} child bodies: {body_ticks} > {limit}");
                }
                if needs_101 {
                    assert!(body_ticks<=219*count as usize+29*128,"{x}/{y}: {body_ticks}");
                    if (x,y)==(19,7) {assert_eq!((visits,sel),(1,65280));}
                }
                if let Some((calls,cost,hit))=single {
                    assert_eq!((visits,v!=0),(calls+usize::from(!hit),hit),"{x}/{y}");
                    assert!(body_ticks<=cost+20*128,"{x}/{y}: {body_ticks}");
                    if needs_111 {
                        assert!(body_ticks<=last_history_body_limit(calls),"{x}/{y}: {body_ticks}");
                    }
                    if needs_100 {
                        assert!(body_ticks<=zero_history_body_limit(calls),"{x}/{y}: {body_ticks}");
                    }
                }
                if needs_both {
                    let cost=mixed_prefix_cost(x,y);
                    assert!(body_ticks<=cost+29*128+914,"{x}/{y}: {body_ticks}");
                    assert!(body_ticks<=18050,"{x}/{y}: {body_ticks}");
                }
                ticks+=6;
                if let Some(&(_,_,_,_,trial_ticks,_,rounds))=mix_case {
                    assert_eq!((ticks,visits,sel),(trial_ticks,rounds.len(),65280),"{x}/{y}");
                }
                if let Some(&(_,_,_,_,trial_ticks,_,rounds,mask,bodies))=last_case {
                    assert_eq!((ticks,visits,sel,body_ticks),(trial_ticks,rounds,mask,bodies),
                        "{x}/{y}");
                }
                if let Some(case)=group_case {
                    assert_eq!(visits,case.children.len()+usize::from(v==0),"{x}/{y}");
                    assert_eq!(ticks,case.trial_ticks,"{x}/{y}");
                }
                if let Some(case)=first_mask_case {
                    assert_eq!(visits,case.returns.len()+usize::from(v==0),"{x}/{y}");
                    assert_eq!(Some(&sel),case.returns.last(),"{x}/{y}");
                    if case.first.0==0x6f00 {
                        assert!(body_ticks<=18658,"{x}/{y}: {body_ticks}");
                    }
                }
                if (x,y)==NINE_ROUND_REPUNIT { assert_eq!(ticks,2193); }
                if let Some(mask)=original_mask {
                    let expected=if mask & DOUBLE_ABSENCE_SLOTS==0 {
                        (count as usize+1,0,mask)
                    } else {
                        (2,255,mask)
                    };
                    assert_eq!((visits,v,sel),expected,"{x}/{y} proper scan");
                    if (x,y)==(7936,7681) { assert_eq!(ticks,1294); }
                }
                // Exclude the caller's 14 ticks. The body excludes the four arguments.
                match (x,y) {
                    (10,15) => assert_eq!((pos,body_ticks,ticks),(3,1705,2570)),
                    (0,9223372036854775809) => assert_eq!((pos,body_ticks,ticks),(1,398,720)),
                    (4,2) => assert_eq!((pos,body_ticks,ticks),(1,137,459)),
                    (3,16) | (3,4611686018427387904) => assert_eq!((pos,body_ticks),(2,248)),
                    (9223372036854775812,3) => assert_eq!((pos,body_ticks,ticks),(1,2835,3157)),
                    (5,3) => assert_eq!((count,pos,sel),(3,1,65280)),
                    (7,4) => assert_eq!((count,pos,sel),(3,2,65280)),
                    (3,4611686018427387906) =>
                        assert_eq!((pos,body_ticks,ticks,sel),(2,3476,4067,65280)),
                    (38,27) => assert_eq!((visits,body_ticks,ticks,sel),(5,510,1194,61184)),
                    (21,47) => assert_eq!((visits,body_ticks,ticks,sel),(2,283,855,65280)),
                    (38,31) => assert_eq!((visits,body_ticks,ticks,sel),(5,124,801,61184)),
                    (75,335) => {
                        assert_eq!((visits,u,v,u%v,sel),(4,35,5,0,0xff00));
                        assert_eq!((body_ticks,ticks),(675,1338));
                    }
                    (203,895) => {
                        assert_eq!((visits,u,v,u%v,sel),(2,895,203,83,0xff00));
                        assert_eq!((body_ticks,ticks),(354,1127));
                        assert_eq!(scalar_final(203>>4,83,true).1&0x1000,0x1000);
                    }
                    (7,45) => assert_eq!((visits,v,sel),(2,7,0xff00)),
                    (7,59) => assert_eq!((visits,v,sel),(5,0,0x5f00)),
                    (9,49) => assert_eq!((visits,v,sel),(5,0,0x7f00)),
                    (39,17) => assert_eq!((visits,v,sel),(2,5,0xff00)),
                    (547608330240,17590038560768) | (17590038560768,547608330240) =>
                        assert_eq!((visits,v,sel),(count as usize+1,0,0x5f00)),
                    (3604480,2228224) => assert_eq!((visits,v,sel),(2,1376256,0xff00)),
                    _ => {}
                }
                for budget in [ticks,ticks-1] {
                    let mut vm=interpreter(fs,budget);
                    let mut slots=[Word::default();64];
                    slots[..3].copy_from_slice(&[literal(x),literal(y),literal(count)]);
                    let mut stack=vec![literal(42)];
                    let res=vm.function(trial,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack);
                    if budget==ticks {
                        res.unwrap();
                        assert_eq!((stack.len(),stack[0],stack[1].value),(2,literal(42),sel));
                    } else {
                        let err=res.unwrap_err();
                        let pc=fs[trial].code[176].pos;
                        assert!(err.contains(&format!("fn {trial}, source byte {pc}: tick limit exceeded")),
                            "{x}/{y} at {budget}: {err}");
                        assert_eq!(stack,[literal(42)]);
                    }
                    assert_eq!(vm.stats.ticks,budget);
                    assert_eq!(vm.stats.loop_visits[&fs[trial].code[132].pos],visits);
                    if needs_both || group_case.is_some() || original_mask.is_some() || width_case
                        || zero_probe || first_mask_case.is_some() {
                        assert_eq!(child_visits(&vm.stats),group_total,"{x}/{y}");
                    }
                    if zero_probe {
                        assert_eq!(slots[5].value,v,"{x}/{y} final executed remainder update");
                    }
                    if first_mask_case.is_some() {
                        assert_eq!(slots[5].value,if visits==1 {0} else {v},
                            "{x}/{y} final executed remainder update");
                    }
                    if !short_children.is_empty() {
                        let single_total=short_children.iter().map(|step| step.single_visits).sum::<usize>();
                        let mixed_total=short_children.iter().map(|step| step.mixed_visits).sum::<usize>();
                        assert_eq!(loop_visits(&vm.stats,small,874),single_total,"{x}/{y}");
                        assert_eq!(loop_visits(&vm.stats,mixed,30),mixed_total,"{x}/{y}");
                    }
                    assert_eq!((slots[0].value,slots[1].value,slots[9].value),(u,v,pos));
                    assert_eq!((slots[2].value,slots[8].value),(count,sel));
                }
            }
            let (_,columns)=crate::meter::tick_columns(x,y,count);
            let want=(8..16).fold(0,|w,i| w | (u64::from(columns[i]!="ok") << i));
            assert_eq!(sel,want,"{x}/{y} over the entire chain");
            b!=0
        };
        let mut early=0;
        for x in 0..64 {
            for y in 1..64 {
                let (mut a,mut b,mut count)=(x,y,0);
                while b!=0 { (a,b)=(b,a%b);count+=1; }
                let full=run(&fs,x,y,count);
                if matches!((x,y),(4,2)|(5,3)|(7,4)) { assert!(!full); }
                early+=usize::from(full);
            }
        }
        assert!(early>0 && early<64*63);
        assert!(!run(&fs,(1<<63)+4,3,1));
        assert!(!run(&fs,0,(1<<63)+1,1));
        assert!(!run(&fs,3,1<<62,3));
        assert!(!run(&fs,3,(1<<62)+2,2));
        for &(x,y,n,_,_,_,_,_,_) in LAST_SCAN_CASES {
            assert!(!run(&fs,x,y,n));
        }
        assert!(!run(&fs,21451<<40,205609<<40,18));
        for &(x,y,n,_,_,_,_) in &MIX_SCAN_CASES {
            assert!(!run(&fs,x,y,n));
        }
        for &(x,y,n) in &ZERO_SCAN_CASES {
            // The grid has already checked the smaller inputs and their exact boundaries.
            if x>=64 || y>=64 { assert!(!run(&fs,x,y,n)); }
        }
        for (x,y,n) in [(203,895,6),(21,50,7),(u64::MAX,3,1),(0,1<<63,1),
            (1<<62,1<<63,2),(u64::MAX,1<<63,3)] {
            run(&fs,x,y,n);
        }
        for case in GROUP_SCAN_CASES {
            assert!(!run(&fs,case.x,case.y,case.remainders.len() as u64));
        }
        for case in FIRST_MASK_CASES {
            assert!(!run(&fs,case.x,case.y,case.remainders.len() as u64));
        }
        for &(x,y,n,_) in GROUP_MEDIUM_CASES { run(&fs,x,y,n); }
        for &(x,y,n,_,_) in WIDTH_CREDIT_CASES { run(&fs,x,y,n); }
        let (mut x,mut y)=(1,1);
        for count in 1..28 {
            let full=run(&fs,x,y,count);
            if count>=22 {assert!(full,"first scan for {x}/{y}");}
            (x,y)=(y,x+y);
        }
        assert_eq!(paths,15,"both exit paths in both branches");
        for (pc,kind) in [(9,Kind::Local(Local::Push(17))),
            (16,Kind::Local(Local::Push(20))),(37,Kind::Local(Local::Push(0x4f00))),
            (117,Kind::Local(Local::Push(0x7f00))),
            (129,Kind::Local(Local::Get(3))),(131,Kind::End(Some(132))),
            (133,Kind::Local(Local::Get(0))),(136,Kind::Break(175)),
            (145,Kind::Local(Local::Get(8))),(146,Kind::Call(hard)),
            (149,Kind::Local(Local::Push(0))),(156,Kind::Call(small)),
            (163,Kind::Break(175)),(172,Kind::Local(Local::Set(0))),
            (174,Kind::Local(Local::Get(5))),(175,Kind::Local(Local::Push(u64::MAX))),
            (176,Kind::Op(8))] {
            let old=std::mem::replace(&mut fs[trial].code[pc].kind,kind);
            assert!(!checked(&fs));
            fs[trial].code[pc].kind=old;
        }
        // Drive the real return sequence with all 256 subtraction masks.
        // A stray flag on either side must not reach the caller.
        let finish = |fs:&[Function],sel:u64| {
            let mut vm=interpreter(fs,6);
            let mut slots=[Word::default();64];
            slots[8]=literal(sel);
            let mut stack=vec![literal(42)];
            vm.function(trial,&mut slots,ReplayFrame{pc:174,depth:2,base:1},&mut stack).unwrap();
            assert_eq!((stack.len(),stack[0],vm.stats.ticks),(2,literal(42),6));
            stack[1].value
        };
        for byte in 0..256u64 {
            let clean=byte<<8;
            assert_eq!(finish(&fs,clean | !0xff00u64),clean);
        }
        let save=std::mem::replace(&mut fs[trial].code[175].kind,Kind::Local(Local::Push(u64::MAX)));
        assert_eq!(finish(&fs,0x14f80),0x14f80);
        fs[trial].code[175].kind=save;
        assert_eq!(finish(&fs,0x14f80),0x4f00);
    }

    #[test]
    fn clock_selection_matches_every_restoring_and_nonzero_column() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let clock = front_id(&fs,"fn clock_board ");
        let trial = front_id(&fs,"fn clock_trials ");
        let guard = front_id(&fs,"fn guard_set ");
        let neg = front_id(&fs,"fn not ");
        let checked = |fs:&[Function]| omega64lang_core::front_guard::check_clock_select(
            fs,clock,trial,guard,neg);
        assert!(checked(&fs),"{:?}",&fs[clock].code[47..93]);
        let run = |fs:&[Function], x:u64, y:u64, count:usize, delta:usize| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let nodes = vm.allocate(b"N").unwrap();
            let mut slots = [Word::default();64];
            slots[0] = literal(x);
            slots[1] = literal(y);
            slots[6] = literal(count as u64);
            slots[7] = nodes;
            let mut stack = vec![literal(42)];
            let budget = 39 + 52*count + delta;
            vm.fuel = budget;
            let used = vm.stats.ticks;
            let err = vm.function(clock,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack)
                .unwrap_err();
            let pos = fs[clock].code[93].pos;
            assert!(err.contains(&format!("fn {clock}, source byte {pos}: tick limit exceeded")),
                "{x}/{y} with {count} rounds: {err}");
            assert_eq!(vm.stats.ticks-used,budget);
            assert_eq!(stack,[literal(42)]);
            assert_eq!((slots[0].value,slots[1].value,slots[11].value),(x,y,count as u64));
            (slots[8].value,vm.bytes(nodes.value).unwrap())
        };
        let check = |fs:&[Function],x:u64,y:u64| {
            let (n,delta,text,columns) = clock_expected(fs,x,y);
            let want = (8..20).fold(0,|mask,i| mask | (u64::from(columns[i] != "ok") << i));
            assert_eq!(run(fs,x,y,n,delta),(want,text),"{x}/{y}");
            (n,delta)
        };
        let (mut a,mut b) = (1u64,1u64);
        for n in 1..=92 {
            assert_eq!(check(&fs,a,b).0,n);
            if n < 92 { (a,b) = (b,a+b); }
        }
        for (x,y) in [(0,1<<63),(1,u64::MAX),(203,895),(7,5),(3,5),(22,5),
            (13835058055282163714,9223372036854775809)] { check(&fs,x,y); }
        // Both orders at the 27/28 boundary. Removing one of the three
        // hard columns must affect only the full-mask path, never the log.
        for (x,y,count) in [(514229,317811,27),(196418,317811,27),
            (832040,514229,28),(317811,514229,28)] {
            let (n,delta) = check(&fs,x,y);
            assert_eq!(n,count);
            let (good,bytes) = run(&fs,x,y,n,delta);
            assert_eq!(good & 0xff00,0xff00);
            for bit in [0x1000,0x2000,0x8000] {
                let old = std::mem::replace(&mut fs[clock].code[57].kind,
                    Kind::Local(Local::Push(0xff00 ^ bit)));
                assert!(!checked(&fs));
                let (bad,unchanged) = run(&fs,x,y,n,delta);
                assert_eq!(bad ^ good,if n == 28 {bit} else {0});
                assert_eq!(bytes,unchanged);
                fs[clock].code[57].kind = old;
            }
        }
        for (pc,x,y) in [(57,317811,514229),(81,3,5),(88,22,5)] {
            let (n,delta) = check(&fs,x,y);
            let (good,bytes) = run(&fs,x,y,n,delta);
            let old = std::mem::replace(&mut fs[clock].code[pc].kind,Kind::Local(Local::Push(0)));
            assert!(!checked(&fs));
            let (bad,unchanged) = run(&fs,x,y,n,delta);
            assert_ne!(bad,good);
            assert_eq!(bytes,unchanged);
            fs[clock].code[pc].kind = old;
        }
        for (pc,literal) in [(48,27),(61,2)] {
            let old = std::mem::replace(&mut fs[clock].code[pc].kind,Kind::Local(Local::Push(literal)));
            assert!(!checked(&fs));
            fs[clock].code[pc].kind = old;
        }
    }

    #[test]
    fn clock_remainder_prefix_writes_the_exact_euclidean_trace() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let clock = front_id(&fs,"fn clock_board ");
        let word = front_id(&fs,"fn append_word ");
        let neg = front_id(&fs,"fn not ");
        let checked = |fs:&[Function]| omega64lang_core::front_guard::check_clock_prefix(fs,clock,neg,word);
        assert!(checked(&fs));
        let run = |fs:&[Function],x:u64,y:u64,budget:usize,stop:usize| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let nodes = vm.allocate(b"N").unwrap();
            let other = vm.allocate(b"unchanged").unwrap();
            let mut slots = [Word::default();64];
            slots[0] = literal(x);
            slots[1] = literal(y);
            if stop == 47 { slots[6] = literal(((budget-39)/52) as u64); }
            slots[7] = nodes;
            let start = vm.stats.ticks;
            vm.fuel = budget;
            let mut stack = vec![literal(42)];
            let err = vm.function(clock,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack)
                .unwrap_err();
            let (id,pc) = if stop < 8 { (word,stop) } else { (clock,stop) };
            let pos = fs[id].code[pc].pos;
            assert!(err.contains(&format!("fn {id}, source byte {pos}: tick limit exceeded")), "{err}");
            assert_eq!(vm.stats.ticks-start,budget);
            assert_eq!(vm.bytes(other.value).unwrap(),b"unchanged");
            if matches!(stop,39|47) { assert_eq!(stack,[literal(42)]); }
            (vm.bytes(nodes.value).unwrap(),slots[11].value,slots[12].value,slots[13].value,slots[14].value)
        };
        let check = |x:u64,y:u64| {
            let (mut a,mut b,mut odd,mut count) = (x,y,1,0usize);
            let mut text = String::from("N");
            while b != 0 {
                odd &= b;
                (a,b) = (b,a%b);
                count += 1;
                text.push_str(&format!(" {b}"));
            }
            assert!(count <= 92 && text.len()-1 <= 2048);
            let got = run(&fs,x,y,25+52*count,39);
            assert_eq!(run(&fs,x,y,39+52*count,47),got);
            assert_eq!(got,(text.into_bytes(),count as u64,odd,a,0));
        };
        for (a,b) in [(0,1),(8,8),(22,5),(203,895),(u64::MAX-1,u64::MAX),(u64::MAX,3)] {
            check(a,b);
        }
        let (mut x,mut y) = (1u64,1u64);
        for count in 1..=92 {
            check(x,y);
            if count < 92 { (x,y) = (y,x+y); }
        }
        // A depleted call can have written the separator or even the digits.
        for (budget,pc,want) in [(48,3,"N "),(53,6,"N 2")] {
            assert_eq!(run(&fs,22,5,budget,pc).0,want.as_bytes());
        }
        let good = run(&fs,22,5,181,39);
        for (id,pc,op) in [(clock,27,Local::Get(14)),(word,1,Local::Push(33)),
                            (word,4,Local::Push(0))] {
            let old = std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(op));
            assert!(!checked(&fs));
            let wrong = run(&fs,22,5,181,39);
            assert_ne!(wrong.0,good.0);
            assert_eq!(wrong.1,good.1);
            fs[id].code[pc].kind = old;
        }
    }

    #[test]
    fn increment_selector_covers_the_actual_addition_columns() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let clock = front_id(&fs,"fn clock_board ");
        let count = front_id(&fs,"fn count_board ");
        let inc = front_id(&fs,"fn increments ");
        let checked = |fs:&[Function]| omega64lang_core::front_guard::check_increments(fs,inc);
        assert!(checked(&fs));
        let run = |fs:&[Function],caller:usize,sel:u64,n:u64,budget:usize| {
            let mut vm = interpreter(fs,budget);
            let mut stack = vec![literal(42),literal(sel),literal(n)];
            let result = vm.call(caller,inc,ROOT_FRAME,&mut stack,|e| e);
            if result.is_ok() {
                assert_eq!(stack.len(),2);
                assert_eq!(stack[0],literal(42));
            }
            (result,stack.last().unwrap().value,vm.stats.ticks)
        };
        // Derive the accumulated mask from the actual sum digits, including
        // carry into the next column. All-zero padding is always required.
        let mut mask = 1u64;
        for n in 0..=255u64 {
            if n > 0 {
                let mut carry = 0;
                for i in 0..64 {
                    let a = ((n-1)>>i)&1;
                    let b = u64::from(i==0);
                    mask |= 1 << (4*a+2*b+carry);
                    carry = (a+b+carry)/2;
                }
            }
            let cost = 33+7*(n as usize).min(4);
            for sel in [0,16,0xffff_ffff_ffff_ff00,0x5555_5555_5555_5555] {
                let (ok,out,ticks) = run(&fs,if n==0 { count } else { clock },sel,n,cost);
                ok.unwrap();
                assert_eq!((out,ticks),(sel|mask,cost));
            }
            if n <= 4 {
                let (err,_,ticks) = run(&fs,count,0,n,cost-1);
                assert!(err.unwrap_err().contains("tick limit exceeded"));
                assert_eq!(ticks,cost-1);
            }
        }
        for (pc,n) in [(1,0),(7,1),(16,2),(25,3),(34,4)] {
            let old = std::mem::replace(&mut fs[inc].code[pc].kind,Kind::Local(Local::Push(0)));
            assert!(!checked(&fs));
            let (ok,wrong,ticks) = run(&fs,count,0,n,TICK_LIMIT);
            ok.unwrap();
            fs[inc].code[pc].kind = old;
            let (_,good,base) = run(&fs,count,0,n,TICK_LIMIT);
            assert_ne!(wrong,good);
            assert_eq!(ticks,base);
        }
    }

    #[test]
    fn clock_count_appends_all_columns_before_the_board() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let clock = front_id(&fs,"fn clock_board ");
        let reader = front_id(&fs,"fn sum_digits ");
        let board = front_id(&fs,"fn div_board ");
        let trial = front_id(&fs,"fn clock_trials ");
        let inc = front_id(&fs,"fn increments ");
        let checked = |fs:&[Function]| omega64lang_core::front_guard::check_clock_sum(fs,clock,reader,board)
            && omega64lang_core::front_guard::check_clock_increment(fs,clock,inc);
        assert!(checked(&fs));
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let want = |count:u64| {
            let mut text = String::from("G");
            let mut carry = 0;
            for i in 0..64 {
                let a = ((count-1)>>i)&1;
                let b = u64::from(i==0);
                let flag = if (count>>i)&1 == 0 { "ok bad" } else { "bad ok" };
                text.push_str(&format!(" ( sum{a}{b}{carry} {flag} )"));
                carry = (a+b+carry)/2;
            }
            text.into_bytes()
        };
        let run = |fs:&[Function],count:u64,budget:usize,full:Option<(u64,u64)>| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let nodes = vm.allocate(b"N").unwrap();
            let goal = vm.allocate(b"G").unwrap();
            let sound = vm.allocate(b"S").unwrap();
            let sums = vm.allocate(&[]).unwrap();
            let pairs = vm.allocate(&[]).unwrap();
            let flags = vm.allocate(&[]).unwrap();
            for name in ["fn sel_column_tables ", "fn sel_logic_tables ", "fn extra_tables "] {
                let mut stack = vec![sums,pairs,flags];
                vm.call(parent,front_id(fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
            }
            let mut stack = vec![literal(42)];
            let start = vm.stats.ticks;
            vm.fuel = budget;
            let result = if let Some((x,y)) = full {
                stack.extend([literal(x),literal(y),goal,sound,sums,pairs,literal(count),nodes]);
                vm.call(parent,clock,ROOT_FRAME,&mut stack,|e| e)
            } else {
                let mut slots = [Word::default();64];
                slots[2..6].copy_from_slice(&[goal,sound,sums,pairs]);
                slots[8] = literal(1);
                slots[11] = literal(count);
                vm.function(clock,&mut slots,ReplayFrame{pc:97,depth:2,base:1},&mut stack)
            };
            if result.is_ok() {
                assert_eq!(stack,[literal(42),literal(0)]);
                if full.is_some() {
                    let used=vm.stats.ticks-start;
                    let visited=|pc:usize| vm.stats.loop_visits.contains_key(&fs[trial].code[pc].pos);
                    // PC46 starts the first scan. PC132 starts the proper-prefix scan.
                    assert_eq!(visited(46),count<28);
                    if visited(46) && !visited(132) { assert!(used<=6400,"rounds={count}, ticks={used}"); }
                    if (22..28).contains(&count) { assert!(used<=17100,"rounds={count}, ticks={used}"); }
                }
            }
            (vm.bytes(goal.value).unwrap(),vm.bytes(sound.value).unwrap(),vm.bytes(nodes.value).unwrap(),
                vm.stats.ticks-start,result)
        };
        let check_full = |x:u64,y:u64| {
            let (n,delta,node_text,columns) = clock_expected(&fs,x,y);
            let proof = format!("S {}",columns.join(" ")).into_bytes();
            let board_fee:usize = columns[..20].iter().enumerate().map(|(j,c)|
                if c == "ok" {41} else if j < 16 {48} else {63}).sum();
            let increments = 33 + 7*n.min(4);
            let exact = 445 + 52*n + delta + increments + board_fee;
            if let Some(&(_,_,rounds,_,_,cost,_,_,_))=
                LAST_SCAN_CASES.iter().find(|c| (c.0,c.1)==(x,y)) {
                assert_eq!((n as u64,exact),(rounds,cost),"{x}/{y}");
            }
            if let Some(&(_,_,rounds,_,_,cost,_))=
                MIX_SCAN_CASES.iter().find(|c| (c.0,c.1)==(x,y)) {
                assert_eq!((n as u64,exact),(rounds,cost),"{x}/{y}");
            }
            if let Some(case)=FIRST_MASK_CASES.iter().find(|case| (case.x,case.y)==(x,y)) {
                let mut expected_nodes=String::from("N");
                for remainder in case.remainders {
                    expected_nodes.push_str(&format!(" {remainder}"));
                }
                let mask=(8..16).fold(0,|mask,i| mask|(u64::from(columns[i]!="ok")<<i));
                assert_eq!((n,node_text.as_slice(),Some(&mask)),
                    (case.remainders.len(),expected_nodes.as_bytes(),case.returns.last()),"{x}/{y}");
            }
            let (goal,sound,nodes,used,result) = run(&fs,n as u64,exact,Some((x,y)));
            result.unwrap_or_else(|err| panic!("{x}/{y} n={n} exact={exact}: {err}"));
            assert_eq!(used,exact,"{x}/{y} n={n}");
            let covered=omega64lang_core::front_guard::CLOCK_COVERED_FUEL as usize;
            assert!(used<=covered,"{x}/{y} actual call {used}");
            if (x,y)==(10,15) {
                // Counting 0->1->2->3 uses 000, 001, 010, 100 and 110.
                assert_eq!((delta,increments,board_fee,used),(2614,54,999,4268));
            }
            // Long chains skip clock_trials. The 92-step pair in the loop below reaches the bound.
            if n >= 28 { assert!(used <= 6335,"rounds={n}, ticks={used}"); }
            if n < 4 && y <= 4 { assert!(used <= 5814,"{x}/{y}: {used}"); }
            if n < 4 {
                assert!(used<=19055,"{x}/{y}: {used}");
                let (mut a,mut b)=(x,y);
                let mut covered=true;
                let mut has_three=false;
                while b!=0 {
                    covered &= b==3 || b.is_power_of_two();
                    if b==3 { assert!(!has_three); has_three=true; }
                    (a,b)=(b,a%b);
                }
                if covered {
                    let limit=if y==3 {5814} else {3109};
                    assert!(used<=limit,"{x}/{y}: {used}");
                }
                match (x,y) {
                    (0,9223372036854775809) => assert_eq!((n,board_fee,used),(1,921,2305)),
                    (0,8) | (0,9223372036854775808) => assert_eq!((n,covered,has_three),(1,true,false)),
                    (3,16) | (3,4611686018427387904) => assert_eq!((n,covered,has_three),(3,true,true)),
                    (5,16) => assert_eq!((n,covered,has_three),(3,false,false)),
                    (3,4611686018427387906) => {
                        assert_eq!((n,covered,has_three,used),(2,false,true,5886));
                        assert!(used>5814);
                    }
                    _ => {}
                }
            }
            if (4..28).contains(&n) {
                let (mut a,mut b)=(x,y);
                let (mut mask,start)=trial_preset(x,y,n as u64);
                let mut group_fees=0;
                let (mut original_mask,mut bad_width)=(0,None);
                while b!=0 {
                    let (r,pair_mask)=restoring_pair(a,b);
                    assert_eq!(r,a%b,"{x}/{y} at {a}/{b}");
                    original_mask|=pair_mask;
                    if a>b {
                        let width=|word:u64| u64::BITS-word.leading_zeros();
                        if width(a)<width(b)+width(r) || width(a)<=width(b) {
                            bad_width.get_or_insert((a,b,r));
                        }
                    }
                    group_fees+=group_base(a,b)-29;
                    (a,b)=(b,r);
                }
                let group_limit=1596+start+216*n+29*128+group_fees;
                assert!(used<=group_limit,"{x}/{y}: {used} > {group_limit}");
                let board_mask=(8..16).fold(0,|s,i| s|(u64::from(columns[i]!="ok")<<i));
                assert_eq!(original_mask,board_mask,"{x}/{y} original trials");
                if original_mask & DOUBLE_ABSENCE_SLOTS==0 {
                    assert!(n<=9,"{x}/{y}: {n} double-absence rounds");
                    assert_eq!(bad_width,None,"{x}/{y} double-absence widths");
                    assert!(group_limit<=17100,"{x}/{y}: {group_limit}");
                }
                if (x,y)==(7936,7681) {
                    assert_eq!(used,3133);
                    assert_eq!(original_mask & DOUBLE_ABSENCE_SLOTS,DOUBLE_ABSENCE_SLOTS);
                    assert_eq!(bad_width,Some((7936,7681,255)));
                }
                if (x,y)==NINE_ROUND_REPUNIT {
                    assert_eq!((group_limit,used),(14899,4167));
                }
                let (rate,tail)=width_credit_rates(y);
                let credit_limit=1596+start+216*n+29*128+rate*(n-1)+tail;
                assert!(used<=credit_limit,"{x}/{y}: {used} > {credit_limit}");
                if n<=9 || n<=14 && y<=1073741824 || n<=21 && y<=16384 {
                    assert!(credit_limit<=covered,"{x}/{y}: {credit_limit}");
                }
                if n<=6 || n<=9 && y<=1073741824 || n<=16 && y<=16384 {
                    assert!(credit_limit<=17100,"{x}/{y}: {credit_limit}");
                    assert!(used<=17100,"{x}/{y}: {used}");
                }
                if let Some(&(_,_,rounds,group,credit))=
                    WIDTH_CREDIT_CASES.iter().find(|case| (case.0,case.1)==(x,y)) {
                    assert_eq!((n as u64,group_limit,credit_limit),(rounds,group,credit),"{x}/{y}");
                }
                (a,b)=(x,y);
                while b!=0 && mask!=65280 {
                    mask|=scalar_final(a,b,false).1;
                    (a,b)=(b,a%b);
                }
                if (x,y)==(21451<<40,205609<<40) {
                    // The full-width price used to miss the cap even
                    // though this chain visits just one proper prefix.
                    let before=4156+start+(216+hard_last_base(y)-20)*n;
                    let after=before-7*n;
                    assert_eq!((mask,n,before,after),(32512,18,23981,23855));
                    assert!(after<=covered && covered<before);
                }
                if mask==0x6f00 {
                    let limit=1596+start+202*n+18658;
                    assert!(used<=limit && limit<=covered,"{x}/{y}: {used} > {limit}");
                } else if mask==24320 {
                    assert!(n<22);
                    let fees=mixed_prefix_cost(x,y);
                    let limit=6222+start+202*n+fees;
                    let ceiling=6222+start+202*n+219+(hard_last_base(y)-20)*(n-1);
                    let history=1596+start+202*n+18050;
                    assert!(used<=history && history<=covered,"{x}/{y}: {used} > {history}");
                    assert!(limit<=ceiling);
                    assert!(used<=limit,"{x}/{y}: {used}");
                    if n<=16 || y<=1<<30 || y<=1<<54 && n<=18 || y<=1<<46 && n<=19 {
                        assert!(ceiling<=covered);
                    }
                    if n<=9 || y<=16384 { assert!(limit<=17100); }
                    if (x,y)==(5368709120,18253611008) {
                        let old_limit=6222+start+216*n+219+955;
                        assert_eq!((fees,old_limit,limit+14*n,limit,used),(886,8325,8037,7981,3101));
                    }
                } else if mask==57088 {
                    let limit=5308+start+428*n;
                    assert!(used<=limit,"{x}/{y}: {used}");
                    if n<22 { assert!(limit<=14488); }
                } else if mask==32512 {
                    assert!(n<22);
                    let cost=if y<=16384 {438} else {1171};
                    let old_limit=4156+start+cost*n;
                    if n<=16 { assert!(old_limit<=covered); }
                    let (calls,fees,hit)=single_prefix_cost(x,y,mask);
                    let limit=4156+start+209*n+fees;
                    assert!(limit<=old_limit,"{x}/{y}: {limit} > {old_limit}");
                    assert!(used<=limit,"{x}/{y}: {used}");
                    if n<=18 || y<=1<<38 { assert!(limit<=covered); }
                    let history_limit=1596+start+209*n+last_history_body_limit(calls);
                    let full_history_limit=1596+start+209*n+last_history_body_limit(n);
                    assert!(used<=history_limit && history_limit<=full_history_limit
                        && full_history_limit<=23776 && 23776<covered,"{x}/{y}: {used}");
                    if (x,y)==(320539525333909504,2443506263057760256) {
                        let initial_width_limit=4156+start+(209+hard_last_base(y)-20)*n;
                        assert_eq!((calls,n,initial_width_limit,history_limit,full_history_limit,used),
                            (1,21,27133,8676,23776,5189));
                    }
                    if n<=11 || y<=16384 { assert!(old_limit<=17100); }
                    match (x,y) {
                        (8586,16384) => {
                            assert!(n>11 && y<=16384 && old_limit<=17100);
                            assert_eq!((calls,fees,hit,old_limit,limit+7*n,limit,used),(2,444,true,9455,7235,7151,3965));
                        }
                        (2841,16385) => {
                            assert!(n>11 && y>16384 && old_limit>17100);
                            assert_eq!((calls,fees,hit,old_limit,limit+7*n,limit,used),(2,745,true,18251,7536,7452,3913));
                        }
                        (291529,2222356) => {
                            assert_eq!((fees,limit+7*n,limit),(523,9260,9113),"width-priced 111 call");
                            assert_eq!((calls,hit,old_limit,used),(1,true,28792,5189));
                            assert_eq!(4156+start+216*n+955,9692);
                        }
                        _ => {}
                    }
                } else if mask==61184 {
                    assert!(n<=18);
                    let (calls,fees,hit)=single_prefix_cost(x,y,mask);
                    let limit=4156+start+209*n+fees;
                    assert!(used<=limit,"{x}/{y}: {used}");
                    if n<=13 { assert!(limit<=covered); }
                    if y<=16384 || n<=9 { assert!(limit<=17100); }
                    let history=1596+start+209*n+zero_history_body_limit(calls);
                    assert!(used<=history && history<=23821,"{x}/{y}: {used} > {history}");
                    match (x,y) {
                        (38,27) => assert_eq!((calls,fees,hit,limit+7*n,limit),(4,686,false,5771,5743)),
                        (21,47) => assert_eq!((calls,fees,hit,limit+7*n,limit),(2,450,true,5535,5507)),
                        (38,31) => assert_eq!((calls,fees,hit,limit+7*n,limit),(4,44,false,5129,5101)),
                        (75,335) => assert_eq!((calls,hit,used),(4,true,3073)),
                        (203,895) => assert_eq!((calls,hit,used),(2,true,2966)),
                        _ => {}
                    }
                }
            }
            assert_eq!(goal,want(n as u64));
            assert_eq!(sound,proof);
            assert_eq!(nodes,node_text);
            if let Some(case)=GROUP_SCAN_CASES.iter().find(|case| (case.x,case.y)==(x,y)) {
                let mut remainders=String::from("N");
                for remainder in case.remainders { remainders.push_str(&format!(" {remainder}")); }
                assert_eq!(nodes,remainders.as_bytes(),"{x}/{y}");
                let mask=(8..16).fold(0,|s,i| s|(u64::from(columns[i]!="ok")<<i));
                assert_eq!(mask,case.children.last().unwrap().0,"{x}/{y}");
                // For these four-round samples the guard contributes three
                // nonzero columns, plus one when any divisor is even.
                let even=matches!((x,y),(22,54)|(13835058055282163714,9223372036854775809));
                let board_fee=20*41+7*(6+mask.count_ones() as usize)+22*(3+usize::from(even));
                let expected=445+52*n+14+case.trial_ticks+23+7*usize::from(even)+61+board_fee;
                assert_eq!(used,expected,"{x}/{y}");
            }
            // The last instruction pushes zero after all output has been appended.
            let (g,s,r,used,result) = run(&fs,n as u64,exact-1,Some((x,y)));
            let pos = fs[board].code[50].pos;
            assert!(result.unwrap_err().contains(&format!("fn {board}, source byte {pos}: tick limit exceeded")));
            assert_eq!(used,exact-1);
            assert_eq!((g,s,r),(goal,sound,nodes));
            n
        };
        let (mut x,mut y) = (1u64,1u64);
        for n in 1..=92 {
            assert_eq!(check_full(x,y),n);
            if n < 92 { (x,y) = (y,x+y); }
        }
        assert_eq!(check_full(46368,28657),22);
        assert_eq!(check_full(514229,317811),27);
        for &(x,y,n,_,_,_,_,_,_) in LAST_SCAN_CASES {
            assert_eq!(check_full(x,y),n as usize);
        }
        assert_eq!(check_full(21451<<40,205609<<40),18);
        // With both columns missing, the first pair uses the general
        // dispatcher, even when all remaining pairs use the 111 bound.
        for (n,y,expected) in [(18,1u64<<54,23907),(19,1u64<<46,23626)] {
            let start=trial_preset(0,y,n as u64).1;
            let tail=hard_last_base(y)-20;
            let old=6222+start+(216+tail)*n;
            let new=6222+start+202*n+219+tail*(n-1);
            assert_eq!(new,expected);
            assert!(new<=23933 && 23933<old);
        }
        for &(x,y,n,_,_,_,_) in &MIX_SCAN_CASES {
            assert_eq!(check_full(x,y),n as usize);
        }
        for case in FIRST_MASK_CASES {
            assert_eq!(check_full(case.x,case.y),case.remainders.len());
        }
        for (x,y) in [(7,45),(7,59),(9,49),(39,17)] {
            assert_eq!(check_full(x,y),4);
        }
        for &(x,y,n) in &ZERO_SCAN_CASES {
            assert_eq!(check_full(x,y),n as usize);
        }
        assert_eq!(check_full(3,(1<<62)+2),2);
        for (x,y) in [(4,2),(19,7),(3,8),(7,19),(11,30),(27,73),(63,178),((1<<63)+4,3),(5,3),(7,4),
            (0,5),(5,5),(10,5),(10,15),(0,(1<<63)+1),
            (0,8),(3,16),(5,16),(3,1<<62),(1<<62,1<<63),(u64::MAX,1<<63),
            (0,1<<63),(1,u64::MAX),(203,895),(7,5),(22,5)] { check_full(x,y); }
        for case in GROUP_SCAN_CASES {
            assert_eq!(check_full(case.x,case.y),case.remainders.len());
        }
        for &(x,y,n,_) in GROUP_MEDIUM_CASES { assert_eq!(check_full(x,y),n as usize); }
        for &(x,y,n,_,_) in WIDTH_CREDIT_CASES { assert_eq!(check_full(x,y),n as usize); }
        for (a,b,n,why) in [(1,0,0,"zero divisor"),(1,1,2,"tick count")] {
            let (text,sound,_,_,result) = run(&fs,n,TICK_LIMIT,Some((a,b)));
            assert!(result.unwrap_err().contains(why));
            assert_eq!((text,sound),(b"G".to_vec(),b"S".to_vec()));
        }
        let check = |budget:usize,pc:usize,len:usize| {
            let (text,sound,_,ticks,result) = run(&fs,92,budget,None);
            let pos = fs[clock].code[pc].pos;
            assert!(result.unwrap_err().contains(&format!("source byte {pos}: tick limit exceeded")));
            assert_eq!(ticks,budget);
            assert_eq!(text,&want(92)[..len]);
            assert_eq!(sound,b"S");
        };
        check(369,117,1+8*18);
        check(370,118,1+64*18);
        let (good,sound,_,ticks,result) = run(&fs,92,TICK_LIMIT,None);
        result.unwrap();
        assert_eq!(good,want(92));
        for (pc,op) in [(103,Local::Get(11)),(108,Local::Get(10)),(115,Local::Push(111))] {
            let save = fs[clock].code[pc].kind;
            fs[clock].code[pc].kind = Kind::Local(op);
            assert!(!checked(&fs));
            let (wrong,proof,_,cost,result) = run(&fs,92,TICK_LIMIT,None);
            result.unwrap();
            assert_eq!((cost,&proof),(ticks,&sound));
            assert_ne!(wrong,good);
            fs[clock].code[pc].kind = save;
        }
        // A wrong trial slot can change just the proof, with the same
        // count, goal and remainder stream. Check the final table bytes.
        let neg = front_id(&fs,"fn not ");
        let guard = front_id(&fs,"fn guard_set ");
        let x = 13835058055282163714u64;
        let y = 9223372036854775809u64;
        // The last field is the slot that must change, except on the
        // 27-round control input where the edited branch is not taken.
        for (a,b,n,id,pc,wrong,slot) in [
            (y,4611686018427387905,3,trial,1,3,11),
            (x,y,4,trial,37,0x4f00,11),
            (514229,317811,27,clock,57,0x7f00,15),
            (832040,514229,28,clock,57,0x7f00,15),
            (1,1,1,inc,1,0,0),
            (1,1,1,inc,7,0,2),
            (3,2,2,inc,16,64,1),
            (3,2,2,inc,16,2,6),
            (5,3,3,inc,25,0,4),
            (8,5,4,inc,34,0,5),
            (2,2,1,guard,32,0,16),
            (1,1,1,guard,23,0,17),
            (1,1,1,guard,42,0,18),
            (3,3,1,guard,49,0,19),
            (5,3,3,clock,88,0,16),
            (5,3,3,clock,81,0x60000,19),
        ] {
            let (g,s,r,_,result) = run(&fs,n,TICK_LIMIT,Some((a,b)));
            result.unwrap();
            let (_,mut columns) = crate::meter::tick_columns(a,b,n);
            assert_eq!(s,format!("S {}",columns.join(" ")).into_bytes());
            let save = std::mem::replace(&mut fs[id].code[pc].kind,Kind::Local(Local::Push(wrong)));
            let (g2,s2,r2,_,result) = run(&fs,n,TICK_LIMIT,Some((a,b)));
            result.unwrap();
            assert_eq!((g2,r2),(g,r));
            if id == trial {
                assert_eq!(columns[slot],"ok");
                columns[slot] = crate::meter::tick_columns(8,6,2).1[slot].clone();
            } else if n != 27 {
                assert_ne!(columns[slot],"ok");
                columns[slot] = "ok".into();
            }
            assert_eq!(s2,format!("S {}",columns.join(" ")).into_bytes(),"{a}/{b}");
            assert_eq!(s == s2,n == 27);
            assert!(!checked(&fs)
                || !omega64lang_core::front_guard::check_clock_select(&fs,clock,trial,guard,neg)
                || !omega64lang_core::front_guard::check_trial_start(&fs,trial,neg));
            fs[id].code[pc].kind = save;
        }
        let (goal1,proof1,_,_,ok) = run(&fs,1,TICK_LIMIT,Some((1,1)));
        ok.unwrap();
        for (pc,op) in [(93,Local::Get(11)),(94,Local::Get(8)),(96,Local::Set(10))] {
            let save = std::mem::replace(&mut fs[clock].code[pc].kind,Kind::Local(op));
            assert!(!checked(&fs));
            let (text,wrong,_,_,result) = run(&fs,1,TICK_LIMIT,Some((1,1)));
            result.unwrap();
            assert_eq!(text,goal1);
            assert_ne!(wrong,proof1);
            fs[clock].code[pc].kind = save;
        }
        fs[clock].code[119].kind = Kind::Local(Local::Get(10));
        assert!(!checked(&fs));
        let (text,wrong,_,_,result) = run(&fs,92,TICK_LIMIT,None);
        result.unwrap();
        assert_eq!(text,good);
        assert_ne!(wrong,sound);
    }

    #[test]
    fn clock_extension_bytes_survive_pair_generation_and_reach_the_board() {
        use omega64lang_core::front_guard::{check_board_suffix,check_division_tables};
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let extra = front_id(&fs,"fn extra_tables ");
        let clock = front_id(&fs,"fn clock_board ");
        let mut vm = interpreter(&fs,TICK_LIMIT);
        vm.bytes = COMPILER.as_bytes();
        let nodes = vm.allocate(b"N").unwrap();
        let goal = vm.allocate(b"G").unwrap();
        let sound = vm.allocate(b"S").unwrap();
        let sums = vm.allocate(&[]).unwrap();
        let pairs = vm.allocate(&[]).unwrap();
        let flags = vm.allocate(&[]).unwrap();
        for name in ["fn sel_column_tables ", "fn sel_logic_tables "] {
            let mut stack = vec![sums,pairs,flags];
            vm.call(parent,front_id(&fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
            assert!(!check_board_suffix(&vm.heap,pairs.value));
        }
        // Stop before the first reset after the eight borrow entries.
        let mut slots = [Word::default();64];
        slots[..3].copy_from_slice(&[sums,pairs,flags]);
        let mut stack = vec![literal(42)];
        let mut measure = interpreter(&fs,TICK_LIMIT);
        measure.bytes = COMPILER.as_bytes();
        let mut t = [Word::default();64];
        for slot in &mut t[..3] { *slot = measure.allocate(&[]).unwrap(); }
        for name in ["fn sel_column_tables ", "fn sel_logic_tables "] {
            let mut args = t[..3].to_vec();
            measure.call(parent,front_id(&fs,name),ROOT_FRAME,&mut args,|e| e).unwrap();
        }
        let before = measure.stats.ticks;
        measure.function(extra,&mut t,ReplayFrame{pc:0,depth:2,base:1},&mut vec![literal(42)]).unwrap();
        vm.fuel = measure.stats.ticks-before-8537;
        let err = vm.function(extra,&mut slots,ReplayFrame{pc:0,depth:2,base:1},&mut stack).unwrap_err();
        assert!(err.contains(&format!("source byte {}: tick limit exceeded",fs[extra].code[56].pos)),
            "{err}");
        assert_eq!(stack,[literal(42)]);
        assert!(check_board_suffix(&vm.heap,pairs.value));
        let table = pairs.value as usize;
        let saved = vm.heap.buffers()[table].clone();
        vm.fuel = 8537;
        vm.function(extra,&mut slots,ReplayFrame{pc:56,depth:2,base:1},&mut stack).unwrap();
        assert_eq!(stack,[literal(42),literal(0)]);
        assert_eq!(vm.fuel,0);
        assert_eq!(vm.heap.buffers()[table],saved);
        assert!(check_board_suffix(&vm.heap,pairs.value));
        assert!(!check_board_suffix(&vm.heap,0));
        assert!(!check_board_suffix(&vm.heap,u64::MAX));
        let run = |vm:&mut Interpreter<'_>| {
            vm.fuel = TICK_LIMIT;
            let mut stack = vec![literal(5),literal(3),goal,sound,sums,pairs,literal(3),nodes];
            vm.call(parent,clock,ROOT_FRAME,&mut stack,|e| e).unwrap();
            let outputs = (vm.bytes(goal.value).unwrap(),vm.bytes(sound.value).unwrap(),
                           vm.bytes(nodes.value).unwrap(),TICK_LIMIT-vm.fuel);
            for dst in [goal,sound,nodes] { assert!(vm.heap.cut(dst.value as usize,1)); }
            outputs
        };
        let good = run(&mut vm);
        let (_,cols) = crate::meter::tick_columns(5,3,3);
        assert_eq!(good.1,format!("S {}",cols.join(" ")).as_bytes());
        // Both union01 and union10 have the same length and truth value.
        // Substitution preserves references' validity and VM cost.
        assert!(vm.heap.cut(table,26));
        for &h in &saved[26..] { assert!(vm.heap.push(table,if h==saved[26] {saved[28]} else {h})); }
        assert!(check_division_tables(&vm.heap,goal.value,sound.value,sums.value,pairs.value));
        assert!(!check_board_suffix(&vm.heap,pairs.value));
        let bad = run(&mut vm);
        assert_eq!((&bad.0,&bad.2,bad.3),(&good.0,&good.2,good.3));
        assert_ne!(good.1,bad.1);
        assert_eq!(bad.1,String::from_utf8(good.1).unwrap().replace("union01","union10").as_bytes());
        assert!(vm.heap.cut(table,26));
        for &h in &saved[26..] { assert!(vm.heap.push(table,h)); }
        for key in [24,26,28,30,40,41] {
            let src = saved[key] as usize;
            let data = vm.heap.buffers()[src].clone();
            for (i,&byte) in data.iter().enumerate() {
                assert!(vm.heap.cut(src,i));
                assert!(vm.heap.push(src,byte+256));
                for &b in &data[i+1..] { assert!(vm.heap.push(src,b)); }
                assert!(!check_board_suffix(&vm.heap,pairs.value),"{key} at {i}");
                assert!(vm.heap.cut(src,i));
                for &b in &data[i..] { assert!(vm.heap.push(src,b)); }
                assert!(check_board_suffix(&vm.heap,pairs.value));
            }
            assert!(vm.heap.cut(src,data.len()-1));
            assert!(!check_board_suffix(&vm.heap,pairs.value));
            assert!(vm.heap.push(src,*data.last().unwrap()));
            assert!(check_board_suffix(&vm.heap,pairs.value));
        }
        assert!(vm.heap.cut(table,41));
        assert!(!check_board_suffix(&vm.heap,pairs.value));
        for invalid in [0,u64::MAX] {
            assert!(vm.heap.push(table,invalid));
            assert!(!check_board_suffix(&vm.heap,pairs.value));
            assert!(vm.heap.cut(table,41));
        }
    }

    #[test]
    fn division_board_uses_real_tables_and_the_sound_destination() {
        use omega64lang_core::{control::Local, front_guard::*};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let div = front_id(&fs, "fn long_div ");
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let board = front_id(&fs, "fn div_board ");
        let run = |fs: &[Function], sel: Option<u64>| {
            let mut vm = interpreter(fs, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let goal = vm.allocate(b"G").unwrap();
            let sound = vm.allocate(b"S").unwrap();
            let sums = vm.allocate(&[]).unwrap();
            let pairs = vm.allocate(&[]).unwrap();
            let flags = vm.allocate(&[]).unwrap();
            for name in ["fn sel_column_tables ", "fn sel_logic_tables ", "fn extra_tables "] {
                let mut stack = vec![sums,pairs,flags];
                vm.call(parent,front_id(fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
            }
            let ready = |g,s| check_division_tables(&vm.heap,g,s,sums.value,pairs.value);
            assert!(ready(goal.value,sound.value));
            assert!(!ready(goal.value,goal.value));
            assert!(!ready(u64::MAX,sound.value));
            assert!(!ready(goal.value,sums.value));
            let suffix = vm.heap.buffers()[pairs.value as usize][41];
            assert!(!ready(suffix,sound.value));
            assert!(!ready(goal.value,vm.heap.buffers()[sums.value as usize][47]));
            let read = |table: Word, index: usize| {
                let handle = vm.heap.buffers()[table.value as usize][index];
                assert!(![0,goal.value,sound.value,sums.value,pairs.value].contains(&handle));
                vm.bytes(handle).unwrap()
            };
            let bit = |v| if v { "bad ok" } else { "ok bad" };
            for i in 0..8usize {
                let (a,b,c) = (i >> 2, (i >> 1) & 1, i & 1);
                let sum = a+b+c;
                assert_eq!(read(sums,i),format!(" ( sum{i:03b} {} )",bit(sum%2 == 1)).as_bytes());
                assert_eq!(read(sums,40+i),format!(" ( borrow{i:03b} {} )",bit(a < b+c)).as_bytes());
                for (base,name,high) in [(0,"add",sum >= 2),(8,"sub",a < b+c)] {
                    let mut args = ["bad";4];
                    args[2*(sum%2)+high as usize] = "ok";
                    assert_eq!(read(pairs,base+i),format!(" ( {name}{i:03b} {} )",args.join(" ")).as_bytes());
                }
            }
            for j in 0..4 {
                assert_eq!(read(pairs,24+2*j),format!(" ( union{j:02b} {} )",bit(j != 0)).as_bytes());
            }
            assert_eq!(read(pairs,40), b" ok");
            assert_eq!(read(pairs,41), b" ok".repeat(44));
            let mut expected = vec![b'S'];
            if let Some(sel) = sel {
                for j in 0..64 {
                    if j >= 20 || sel & (1 << j) == 0 { expected.extend(b" ok"); }
                    else { expected.extend(read(pairs, if j < 16 { j } else { 24+2*(j-16) })); }
                }
                let mut stack = vec![sound,literal(sel),pairs];
                vm.call(div,board,ROOT_FRAME,&mut stack,|e| e).unwrap();
                assert_eq!(stack, [literal(0)]);
            } else {
                let mut stack = vec![literal(30),literal(64),literal(8),goal,sound,sums,pairs,literal(8)];
                vm.call(parent,div,ROOT_FRAME,&mut stack,|e| e).unwrap();
                // Both appends individually have readable inputs. Aliasing the
                // goal to the suffix would also write the goal into the board.
                if check_board_call(fs,div,board) {
                    let normal = vm.bytes(sound.value).unwrap();
                    assert!(vm.heap.cut(sound.value as usize,1));
                    let mut stack = vec![literal(30),literal(64),literal(8),literal(suffix),
                        sound,sums,pairs,literal(8)];
                    vm.call(parent,div,ROOT_FRAME,&mut stack,|e| e).unwrap();
                    let extra = vm.bytes(goal.value).unwrap();
                    assert_eq!(vm.bytes(sound.value).unwrap(),[&normal[..],&extra[1..]].concat());
                    assert!(vm.heap.cut(sound.value as usize,normal.len()));
                    assert!(vm.heap.cut(pairs.value as usize,41));
                    assert!(!check_division_tables(&vm.heap,goal.value,sound.value,sums.value,pairs.value));
                    assert!(vm.heap.push(pairs.value as usize,u64::MAX));
                    assert!(!check_division_tables(&vm.heap,goal.value,sound.value,sums.value,pairs.value));
                }
            }
            (vm.bytes(goal.value).unwrap(),vm.bytes(sound.value).unwrap(),expected)
        };
        let bit = front_id(&fs, "fn sel_bit ");
        let digits = front_id(&fs, "fn sel_digits ");
        let tables = front_id(&fs, "fn sel_column_tables ");
        assert!(check_column_call(&fs,parent,tables,COMPILER.as_bytes()));
        for (pc,slot) in [(106,1),(107,13),(109,0),(110,12)] {
            let old = std::mem::replace(&mut fs[tables].code[pc].kind,Kind::Local(Local::Get(slot)));
            assert!(!check_column_math(&fs,tables), "column table accepted wrong slot at PC {pc}");
            fs[tables].code[pc].kind = old;
        }
        for pc in [45,60,71,89,100,104,105,108,111,117,118] {
            let old = std::mem::replace(&mut fs[tables].code[pc].kind,Kind::Local(Local::Push(0)));
            assert!(!check_column_math(&fs,tables), "column table accepted changed PC {pc}");
            fs[tables].code[pc].kind = old;
        }
        assert!(check_column_buffers(&fs,parent));
        assert!(check_sel_digits(&fs,digits,bit));
        let old = std::mem::replace(&mut fs[parent].code[15].kind,Kind::Local(Local::Set(24)));
        assert!(!check_column_buffers(&fs,parent));
        fs[parent].code[15].kind = old;
        let old = std::mem::replace(&mut fs[digits].code[15].kind,Kind::Local(Local::Push(49)));
        assert!(!check_sel_digits(&fs,digits,bit));
        fs[digits].code[15].kind = old;
        assert!(check_board_call(&fs,div,board));
        for sel in [0,1,1<<15,1<<16,1<<19,0x55555,u64::MAX] {
            let (goal,sound,expected) = run(&fs,Some(sel));
            assert_eq!(goal,b"G");
            assert_eq!(sound,expected);
        }
        for (pc,op,sel) in [(17,Local::Get(1),1),(28,Local::Push(26),1<<16),
                            (36,Local::Push(41),0),(47,Local::Push(40),0)] {
            let old = std::mem::replace(&mut fs[board].code[pc].kind,Kind::Local(op));
            let (_,sound,expected) = run(&fs,Some(sel));
            assert_ne!(sound,expected);
            assert!(!check_board_call(&fs,div,board));
            fs[board].code[pc].kind = old;
        }
        let (goal,sound,_) = run(&fs,None);
        assert!(sound.len() > 1);
        fs[div].code[265].kind = Kind::Local(Local::Get(3));
        let (wrong,empty,_) = run(&fs,None);
        assert_eq!(empty,b"S");
        assert_eq!(wrong,[&goal[..],&sound[1..]].concat());
        assert!(!check_board_call(&fs,div,board));
    }

    #[test]
    fn long_div_prefix_and_answer_checks() {
        use omega64lang_core::{control::Local, front_guard::*};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs, "fn long_div ");
        let caller = front_id(&fs, "fn sel_column_proofs ");
        assert!(check_div_used(&fs, front_id(&fs, "fn div_used ")));
        assert!(check_guard_set(&fs, front_id(&fs, "fn guard_set "), 0));
        assert!(check_div_prefix(&fs, id));
        for (owner, pc, kind) in [
            (id, 2, Kind::Local(Local::Push(11))), (id, 15, Kind::Call(72)),
            (id, 18, Kind::If(36)), (id, 31, Kind::Local(Local::Set(11))),
            (id, 34, Kind::Op(0)), (id, 45, Kind::If(114)), (id, 50, Kind::Op(3)),
            (id, 61, Kind::If(68)), (id, 87, Kind::Call(73)),
            (id, 96, Kind::Local(Local::Push(0))), (id, 101, Kind::Local(Local::Get(20))),
            (id, 104, Kind::If(115)), (id, 106, Kind::Op(22)),
            (id, 113, Kind::Local(Local::Set(21))), (0, 2, Kind::Op(11)),
            (1, 0, Kind::Local(Local::Push(1))), (72, 2, Kind::Op(8)), (73, 1, Kind::Call(1)),
        ] {
            let old = std::mem::replace(&mut fs[owner].code[pc].kind, kind);
            assert!(!check_div_prefix(&fs, id), "{owner} {pc} {kind:?}");
            fs[owner].code[pc].kind = old;
        }
        for (op, x, y, answer) in [
            (11, 64, 8, 7), (12, 64, 8, 8), (30, 64, 8, 8), (31, 64, 8, 0),
            (11, 1, 1, 0), (12, u64::MAX, u64::MAX, u64::MAX),
            (30, u64::MAX, 1, u64::MAX), (31, 0, 1, 0), (31, 9, 8, 1),
        ] {
            for out in [answer, answer ^ 1] {
                let mut vm = interpreter(&fs, TICK_LIMIT);
                vm.bytes = COMPILER.as_bytes();
                let goal = vm.allocate(&[]).unwrap();
                let sound = vm.allocate(&[]).unwrap();
                // Single-byte witnesses make each actual append observable.
                let cell = vm.allocate(b"X").unwrap();
                let table = vm.allocate(&[cell.value as u8; 64]).unwrap();
                let mut stack = vec![literal(op), literal(x), literal(y), goal, sound, table, table, literal(out)];
                let result = vm.call(caller, id, ROOT_FRAME, &mut stack, |e| e);
                let q = op == 11 || op == 30;
                if out == answer {
                    result.unwrap();
                    assert_eq!(vm.bytes(sound.value).unwrap(), [b'X'; 21]);
                } else {
                    let (pc, why) = if q { (242, "bad quotient") } else { (106, "bad remainder") };
                    assert_eq!(result.unwrap_err(),
                        format!("fn {id}, source byte {}: fail: {why}", fs[id].code[pc].pos));
                    assert!(vm.bytes(sound.value).unwrap().is_empty());
                }
                assert_eq!(vm.bytes(goal.value).unwrap().len(), if q || out == answer {64} else {0});
            }
        }
    }

    // Absolute tick counts at cuts in one selector invocation.
    #[derive(Debug)]
    struct SelectorVisit {
        start: usize,
        dispatch: usize,
        resumed: Option<usize>,
        next: usize,
    }

    struct SelectorReplay {
        status: Result<()>,
        ticks: usize,
        stack: Vec<Word>,
        artifacts: [Vec<u8>; 3],
        nodes: Word,
        trace: SelectorTrace,
        entry_ticks: usize,
        table: Word,
        rows: Vec<u64>,
    }

    // Follow the observed path. Predict charges and stack heights from the
    // instruction contracts, including argument entry and the free resume.
    fn checked_selector_frame(
        fs: &[Function], steps: &[SelectorStep], start: usize, id: usize,
        mut frame: ReplayFrame, mut ticks: usize,
    ) -> Result<(usize, usize)> {
        use omega64lang_core::control::Local::Set;

        let mut stack_len = frame.base;
        let mut index = start;
        loop {
            let step = steps.get(index).ok_or("truncated selector frame")?;
            if (step.id, step.frame_start, step.frame, step.ticks) != (id, start, frame, ticks) {
                return Err(format!("disconnected selector step {index}"));
            }
            if step.stack_len != stack_len {
                return Err(format!("wrong selector stack height at step {index}"));
            }
            let after = step.after.ok_or_else(|| format!("uncompleted selector step {index}"))?;
            let ins = fs[id].code.get(frame.pc).ok_or("selector pc out of graph")?;
            let step_index = index;
            index += 1;
            let (take, give, cost) = match ins.kind {
                Kind::Call(callee) => (fs[callee].args, 1, fs[callee].args),
                Kind::Local(Set(_)) | Kind::If(_) => (1, 0, 1),
                Kind::Local(_) | Kind::Text { .. } => (0, 1, 1),
                Kind::Op(23) => return Err(format!("fail cannot complete selector step {step_index}")),
                Kind::Op(op) => {
                    let (_, take, give) = PRIMITIVES[op];
                    (take, give, 1 + take + give)
                }
                Kind::Loop => (0, 0, 1),
                Kind::Else(_) | Kind::End(_) | Kind::Break(_) | Kind::Return | Kind::Finish => (0, 0, 0),
            };
            if stack_len - frame.base != ins.depth || take > ins.depth {
                return Err(format!("invalid selector stack at step {step_index}"));
            }
            stack_len -= take;
            ticks += cost;
            if let Kind::Call(callee) = ins.kind {
                let child = ReplayFrame { pc: 0, depth: frame.depth + 1, base: stack_len };
                (index, ticks) = checked_selector_frame(fs, steps, index, callee, child, ticks)?;
            }
            stack_len += give;
            if after.end != index {
                return Err(format!("disconnected selector extent at step {index}"));
            }
            if after.ticks != ticks {
                return Err(format!(
                    "wrong selector charge at step {step_index}: expected {ticks}, got {}", after.ticks,
                ));
            }
            let next = match ins.kind {
                Kind::Finish | Kind::Return => {
                    if after.next.is_some() || stack_len != frame.base + 1 {
                        return Err(format!("invalid selector return at step {step_index}"));
                    }
                    return Ok((index, ticks));
                }
                Kind::Else(to) | Kind::Break(to) | Kind::End(Some(to)) => to,
                Kind::If(to) if after.next == Some(to) => to,
                _ => frame.pc + 1,
            };
            if after.next != Some(next) {
                return Err(format!("wrong selector destination at step {step_index}"));
            }
            frame.pc = next;
        }
    }

    fn selector_rows(
        fs: &[Function], trace: &SelectorTrace, clock: usize, entry_ticks: usize,
        table: Word, rows: &[u64], prefix: Word,
    ) -> Result<Vec<SelectorVisit>> {
        let entry = ReplayFrame { pc: 0, depth: 2, base: 1 };
        let steps = &trace.steps;
        if checked_selector_frame(fs, steps, 0, trace.parent, entry, entry_ticks)?.0 != steps.len() {
            return Err("extra steps after selector return".into());
        }
        let &[a, b, c, resume] = trace.cuts.as_slice() else {
            return Err("expected four selector positions".into());
        };
        let mut cuts = steps.iter().enumerate().filter_map(|(i, step)| {
            step.cut.as_ref().map(|cut| (i, step, cut))
        });
        let mut take = |pc, row, op: Option<u64>, stack: &[Word]| {
            let (i, step, cut) = cuts.next().ok_or("missing selector cut")?;
            if (step.id, step.frame_start, step.frame, cut.table, cut.at.value, cut.row.value) !=
                (trace.parent, 0, ReplayFrame { pc, ..entry }, table, 11 * row, row)
                || op.is_some_and(|op| cut.op.value != op)
                || !cut.stack.starts_with(stack)
            {
                return Err(format!("disconnected selector cut at step {i}: expected row {row} pc {pc}, got row {:?} at {:?} frame {:?}",
                                   cut.row, cut.at, step.frame));
            }
            Ok((i, step, cut))
        };
        let mut start = take(a, 0, None, &[prefix])?;
        assert_eq!((start.2.at, start.2.row), (literal(0), literal(0)));
        let mut visits = Vec::new();
        assert_eq!(rows.len() % 11, 0);
        for (i, fields) in rows.chunks_exact(11).enumerate() {
            let row = i as u64;
            let (_, dispatch, dispatch_cut) = take(b, row, Some(fields[0]), &[prefix])?;
            if start.2.stack.len() != 1 || dispatch_cut.stack.len() != 1 {
                return Err(format!("unexpected selector stack before row {row}"));
            }
            let resumed = if fields[0] == 14 {
                let (call_index, call, cut) = take(c, row, Some(14), &[prefix])?;
                let (resume_index, resumed, resume_cut) = take(resume, row, Some(14), &[prefix, literal(0)])?;
                let after = call.after.unwrap();
                let finish = &steps[after.end - 1];
                if fs[trace.parent].code[c].kind != Kind::Call(clock)
                    || resume_index != after.end || resume_cut.stack.len() != 2
                    || finish.id != clock || finish.frame_start != call_index + 1
                    || fs[clock].code[finish.frame.pc].kind != Kind::Finish
                    || (finish.ticks, finish.stack_len) != (resumed.ticks, 2)
                    || cut.stack.len() != 9
                    || [cut.stack[1], cut.stack[2], cut.stack[7]]
                        != [literal(fields[5]), literal(fields[6]), literal(fields[8])]
                {
                    return Err(format!("disconnected clock call or finish in row {row}"));
                }
                Some(resumed.ticks)
            } else {
                None
            };
            let next = take(a, row + 1, None, &[prefix])?;
            let back = &steps[next.0 - 1];
            if back.frame_start != 0 || fs[trace.parent].code[back.frame.pc].kind != Kind::End(Some(a)) {
                return Err(format!("selector row {row} did not take its back edge"));
            }
            visits.push(SelectorVisit {
                start: start.1.ticks, dispatch: dispatch.ticks, resumed, next: next.1.ticks,
            });
            start = next;
        }
        if start.2.stack.len() != 1 || cuts.next().is_some() {
            return Err("unexpected selector exit cuts".into());
        }
        Ok(visits)
    }

    #[test]
    fn clock_selector_records_a_single_original_execution() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
        let parent = front_id(&fs, "fn sel_column_proofs ");
        let clock = front_id(&fs, "fn clock_board ");
        let trials = front_id(&fs, "fn clock_trials ");
        let row_name = front_id(&fs, "fn sel_row_name ");
        let tag = front_id(&fs, "fn sel_tag ");
        let (mut vm, mut stack) = column_input(&fs, COMPILER, "tick 3 2 0\ntick 3 2 0");
        let table = stack[0];
        let rows = vm.heap.buffers()[table.value as usize].clone();
        assert_eq!(&rows[..10], &rows[11..21]);
        assert_eq!((rows[10], rows[21]), (1, 2));
        let prefix = literal(42);
        stack.insert(0, prefix);
        let entry = vm.stats.ticks + fs[parent].args;
        vm.stats.selector = Some(SelectorTrace {
            parent, parent_frame_start: 0, cuts: vec![55, 105, 117, 118], steps: Vec::new(),
        });
        vm.call(fs.len() - 1, parent, ROOT_FRAME, &mut stack, |err| err).unwrap();
        let mut trace = vm.stats.selector.unwrap();
        let visits = |trace: &SelectorTrace| selector_rows(&fs, trace, clock, entry, table, &rows, prefix);
        let accepted = visits(&trace).unwrap();
        assert_eq!(accepted.len(), 2);
        assert_eq!(accepted[0].next, accepted[1].start);
        let calls = trace.steps.iter().enumerate().filter(|(_, step)| {
            step.id == parent && fs[parent].code[step.frame.pc].kind == Kind::Call(clock)
        }).map(|(i, _)| i).collect::<Vec<_>>();
        assert_eq!(calls.len(), 2, "both original tick rows must record their own calls");
        let heads = trace.steps.iter().enumerate().filter_map(|(i, step)| {
            (step.frame.pc == 55 && step.cut.is_some()).then_some(i)
        }).collect::<Vec<_>>();
        assert_eq!(heads.len(), 3);
        let mut resumes = Vec::new();
        let mut nested_tag = None;
        for (row, &call) in calls.iter().enumerate() {
            let resumed = trace.steps[call].after.unwrap().end;
            resumes.push(resumed);
            let child = &trace.steps[call + 1];
            assert_eq!((child.id, child.frame.pc, child.frame.depth), (clock, 0, 3));
            let trial = (call + 1..resumed).find(|&i| {
                let step = &trace.steps[i];
                step.id == clock && fs[clock].code[step.frame.pc].kind == Kind::Call(trials)
            }).unwrap();
            assert_eq!((trace.steps[trial + 1].id, trace.steps[trial + 1].frame.depth), (trials, 4));
            let tail = (resumed..heads[row + 1]).filter_map(|i| {
                let step = &trace.steps[i];
                match (step.frame_start, fs[step.id].code[step.frame.pc].kind) {
                    (0, Kind::Call(callee)) => Some((i, callee)),
                    _ => None,
                }
            }).collect::<Vec<_>>();
            assert_eq!(tail.iter().map(|&(_, callee)| callee).collect::<Vec<_>>(), [
                front_id(&fs, "fn nl "), row_name,
                front_id(&fs, "fn sel_statement "), front_id(&fs, "fn output_line "),
                front_id(&fs, "fn sel_statement "), front_id(&fs, "fn output_line "),
            ]);
            let name_call = tail[1].0;
            let name_end = trace.steps[name_call].after.unwrap().end;
            let tag_call = (name_call + 1..name_end).find(|&i| {
                let step = &trace.steps[i];
                step.id == row_name && fs[row_name].code[step.frame.pc].kind == Kind::Call(tag)
            }).unwrap();
            let tag_entry = &trace.steps[tag_call + 1];
            assert_eq!((tag_entry.id, tag_entry.frame.depth), (tag, 4));
            nested_tag = Some(tag_call + 1..trace.steps[tag_call].after.unwrap().end);
            println!("row={row} A={} C={call} E={} trial={} F={} resume={resumed} A'={} tail={tail:?} tag={}",
                     heads[row], call + 1, trial + 1, resumed - 1, heads[row + 1], tag_call + 1);
        }
        println!("original adjacent tick visits {accepted:?}");

        // Both boards return the same word, but the resume cut from row 0 is wrong for row 1.
        let wrong_row = trace.steps[resumes[0]].cut.as_ref().unwrap().row;
        let second_cut = trace.steps[resumes[1]].cut.as_mut().unwrap();
        let second_row = std::mem::replace(&mut second_cut.row, wrong_row);
        assert!(visits(&trace).unwrap_err().contains("expected row 1 pc 118"));
        trace.steps[resumes[1]].cut.as_mut().unwrap().row = second_row;

        let other_finish = resumes[1] - 1;
        let frame_start = trace.steps[other_finish].frame_start;
        trace.steps[other_finish].frame_start = calls[0] + 1;
        assert_eq!(visits(&trace).unwrap_err(), format!("disconnected selector step {other_finish}"));
        trace.steps[other_finish].frame_start = frame_start;

        let tag = nested_tag.unwrap();
        let start = tag.start;
        let helper = trace.steps.drain(tag).collect::<Vec<_>>();
        assert_eq!(visits(&trace).unwrap_err(), format!("disconnected selector step {start}"));
        trace.steps.splice(start..start, helper);

        // Shift one tick from a slot/literal step to the next local step. All
        // positions, links and total ticks still agree.
        let first = trace.steps.windows(2).position(|pair| {
            let [a, b] = pair else { unreachable!() };
            a.frame_start == b.frame_start
                && matches!(fs[a.id].code[a.frame.pc].kind, Kind::Local(_))
                && matches!(fs[b.id].code[b.frame.pc].kind, Kind::Local(_))
        }).unwrap();
        let underpaid = trace.steps[first].ticks;
        let expected = underpaid + 1;
        trace.steps[first].after.as_mut().unwrap().ticks = underpaid;
        trace.steps[first + 1].ticks = underpaid;
        assert_eq!(visits(&trace).unwrap_err(),
            format!("wrong selector charge at step {first}: expected {expected}, got {underpaid}"));
        trace.steps[first].after.as_mut().unwrap().ticks = expected;
        trace.steps[first + 1].ticks = expected;

        trace.steps.pop();
        assert_eq!(visits(&trace).unwrap_err(), "truncated selector frame");
    }

    fn selector_visits(compiler: &str, src: &str) -> (Vec<SelectorVisit>, [Vec<u8>; 3]) {
        use omega64lang_core::control::Local::{Get, Set};
        let fs = source::parse(compiler.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
        let id = front_id(&fs, "fn sel_column_proofs ");
        let clock = front_id(&fs, "fn clock_board ");
        let code = &fs[id].code;
        let a = code.iter().rev().find_map(|ins| match ins.kind {
            Kind::End(Some(head)) => Some(head),
            _ => None,
        }).unwrap();
        let call = code.iter().position(|ins| ins.kind == Kind::Call(clock)).unwrap();
        let b = call - 12;
        let resume = call + 1;
        assert_eq!((code[a].kind, code[b].kind, code[resume].kind),
                   (Kind::Loop, Kind::Local(Get(7)), Kind::Op(22)));
        assert_eq!(code[code.len() - 4].kind, Kind::Local(Set(5)));
        assert_eq!(code[code.len() - 3].kind, Kind::End(Some(a)));

        let diagnostic = |fault_id: usize, pc: usize, why: &str| {
            format!("fn {fault_id}, source byte {}: {why}", fs[fault_id].code[pc].pos)
        };
        let prefix = literal(42);
        let replay = |graph: &[Function], budget: usize| {
            let (mut vm, mut stack) = column_input(graph, compiler, src);
            let table = stack[0];
            let rows = vm.heap.buffers()[table.value as usize].clone();
            let outputs = [stack[1], stack[2], stack[3]];
            stack.insert(0, prefix);
            let entry_ticks = vm.stats.ticks + graph[id].args;
            vm.fuel = budget - vm.stats.ticks;
            vm.stats.selector = Some(SelectorTrace {
                parent: id, parent_frame_start: 0, cuts: vec![a, b, call, resume], steps: Vec::new(),
            });
            let status = vm.call(graph.len() - 1, id, ROOT_FRAME, &mut stack, |e| e);
            assert_eq!(vm.stats.ticks + vm.fuel, budget);
            assert_eq!(vm.heap.buffers()[table.value as usize], rows);
            SelectorReplay {
                status, ticks: vm.stats.ticks, stack, artifacts: outputs.map(|w| vm.bytes(w.value).unwrap()),
                nodes: outputs[2], trace: vm.stats.selector.unwrap(), entry_ticks, table, rows,
            }
        };
        let rows_from = |graph: &[Function], run: &SelectorReplay| {
            selector_rows(graph, &run.trace, clock, run.entry_ticks, run.table, &run.rows, prefix)
        };
        let original = replay(&fs, TICK_LIMIT);
        original.status.as_ref().unwrap();
        let visits = rows_from(&fs, &original).unwrap();
        let SelectorReplay { ticks: paid, stack, artifacts, trace, .. } = original;
        let final_head = trace.steps.iter().rev().find(|step| step.cut.is_some()).unwrap();
        assert_eq!(paid - final_head.ticks, 12); // final length check and returned zero
        assert_eq!(trace.steps.last().unwrap().after.unwrap().ticks, paid);
        assert_eq!(stack, [prefix, literal(0)]);
        let nodes = std::str::from_utf8(&artifacts[2]).unwrap();
        assert_eq!(nodes.lines().count(), visits.len());
        for (i, line) in nodes.lines().enumerate() {
            assert!(line.starts_with(&format!("{i} {} ", i + 1)));
        }

        let exact = replay(&fs, paid);
        exact.status.unwrap();
        assert_eq!((exact.ticks, exact.stack), (paid, stack));
        assert_eq!(exact.artifacts, artifacts);

        let first = &visits[0];
        let f = first.resumed.unwrap();
        let mut before_return = source::parse(compiler.as_bytes()).unwrap();
        let finish = before_return[clock].code.len() - 1;
        assert_eq!(before_return[clock].code[finish].kind, Kind::Finish);
        before_return[clock].code[finish].kind = Kind::Else(usize::MAX);
        let fault = replay(&before_return, TICK_LIMIT);
        let err = fault.status.as_ref().unwrap_err();
        println!("F budget={TICK_LIMIT} paid={} pc={finish} stack={:?} {err}", fault.ticks, fault.stack);
        assert_eq!(*err, diagnostic(clock, finish, "invalid control target"));
        assert_eq!((fault.ticks, fault.stack.as_slice()), (f, [prefix, literal(0)].as_slice()));
        let failed = fault.trace.steps.last().unwrap();
        assert_eq!((failed.id, failed.frame.pc, failed.frame.depth), (clock, finish, 3));
        assert!(failed.after.is_none());
        assert!(rows_from(&before_return, &fault).is_err());

        // The unmodified graph reproduces the first row's cuts at exact budgets.
        let line_end = front_id(&fs, "fn line_end ");
        let scan = code.iter().position(|ins| ins.kind == Kind::Call(line_end));
        let first_line = nodes.lines().next().unwrap();
        for (budget, pc, why, height) in [
            (first.start, a, "tick limit exceeded", 1),
            (first.dispatch, b, "tick limit exceeded", 1),
            (f, resume, "tick limit exceeded", 2),
            (first.next - 1, code.len() - 4, "tick limit exceeded", 2),
            (first.next, a, "tick limit exceeded", 1),
        ] {
            let fault = replay(&fs, budget);
            let err = fault.status.as_ref().unwrap_err();
            println!("budget={budget} paid={} pc={pc} stack={:?} {err}", fault.ticks, fault.stack);
            assert_eq!(*err, diagnostic(id, pc, why));
            assert_eq!((fault.ticks, fault.stack.len(), fault.stack[0]), (budget, height, prefix));
            let failed = fault.trace.steps.last().unwrap();
            assert_eq!((failed.id, failed.frame.pc, failed.frame.depth), (id, pc, 2));
            assert!(failed.after.is_none());
            assert!(rows_from(&fs, &fault).is_err());
            if budget == first.next {
                assert_eq!(fault.artifacts[2], format!("{first_line}\n").as_bytes());
            }
        }
        if let Some(pc) = scan {
            // Drop of clock result (2), two loads (2), then only one entry pop.
            for (budget, fault_id, stop_pc, why) in [
                (f + 5, id, pc, "tick limit exceeded while entering function"),
                (f + 6, line_end, 0, "tick limit exceeded"),
            ] {
                let fault = replay(&fs, budget);
                let err = fault.status.as_ref().unwrap_err();
                println!("budget={budget} paid={} pc={stop_pc} stack={:?} {err}", fault.ticks, fault.stack);
                assert_eq!(*err, diagnostic(fault_id, stop_pc, why));
                let failed = fault.trace.steps.last().unwrap();
                assert_eq!((failed.id, failed.frame.pc, failed.frame.depth),
                           (fault_id, stop_pc, if fault_id == id { 2 } else { 3 }));
                // At f the clock resumed. Drop and two reads cost 4, and
                // entering line_end takes two argument ticks.
                assert_eq!((failed.ticks, failed.stack_len), if fault_id == id {
                    (f + 4, 3)
                } else {
                    (f + 6, 1)
                });
                assert!(failed.after.is_none());
                assert!(rows_from(&fs, &fault).is_err());
                let expected = if fault_id == id { vec![prefix, fault.nodes] } else { vec![prefix] };
                assert_eq!((fault.ticks, fault.stack), (budget, expected));
                assert!(fault.artifacts[0].is_empty() && fault.artifacts[1].is_empty());
                assert_eq!(fault.artifacts[2], first_line.as_bytes());
            }
        }
        println!("A={a} B={b} F.resume={resume}; {visits:?}; nodes={nodes:?}");
        (visits, artifacts)
    }

    #[test]
    fn clock_selector_spans_pay_for_the_executed_arm_and_shared_tail() {
        let tail = "nodes nl drop\n    witness close cat";
        let ordinary = "op 1 eq if 9241421688590303745 >y end";
        let add_before = |at: &str, work: &str| {
            assert_eq!(COMPILER.matches(at).count(), 1);
            COMPILER.replacen(at, &format!("{work}{at}"), 1)
        };
        let scan = add_before(tail, "nodes 0 line_end drop ");
        let added_140 = add_before(tail, &format!("{}x >x ", "0 drop ".repeat(46)));
        let added_141 = add_before(tail, &"0 drop ".repeat(47));
        let other = add_before(ordinary, "0 drop ");

        for src in ["tick 10 5 0", "tick 10 5 0\nplus 0 0 0\ntick 9 9 0\n"] {
            println!("baseline {src:?}");
            let (base, artifacts) = selector_visits(COMPILER, src);
            assert_eq!(base.len(), src.lines().count());
            // The first output row has 35 bytes. line_end spends 30 per
            // non-newline byte and 12 at EOF (first visit) or 24 at an
            // existing newline (later visits, which rescan the first row).
            // Include two argument pops and four ticks for the two loads and drop.
            for (name, compiler, extra) in [
                ("scan", scan.as_str(), [1068, 1080, 1080]),
                ("ordinary", other.as_str(), [0, 3, 0]),
                ("+140", added_140.as_str(), [140; 3]),
                ("+141", added_141.as_str(), [141; 3]),
            ] {
                println!("{name} {src:?}");
                let (changed, changed_artifacts) = selector_visits(compiler, src);
                assert_eq!(changed_artifacts, artifacts);
                assert_eq!(changed.len(), base.len());
                for ((original, visit), delta) in base.iter().zip(&changed).zip(extra) {
                    assert_eq!(original.dispatch - original.start, 517);
                    assert_eq!(visit.dispatch - visit.start, 517);
                    match (original.resumed, visit.resumed) {
                        (Some(f), Some(g)) => {
                            assert_eq!(f - original.dispatch, g - visit.dispatch);
                            assert_eq!(original.next - f, 415);
                            assert_eq!(visit.next - g, 415 + delta);
                        }
                        (None, None) => {
                            assert_eq!(visit.next - visit.dispatch,
                                       original.next - original.dispatch + delta);
                        }
                        _ => panic!("tick dispatch changed"),
                    }
                }
            }
        }
    }

    fn column_input<'a>(fs: &'a [Function], compiler: &'a str, src: &str)
        -> (Interpreter<'a>, Vec<Word>)
    {
        let mut vm = interpreter(fs,TICK_LIMIT);
        vm.bytes = compiler.as_bytes();
        let caller = fs.len()-1;
        let mut stack = vec![vm.allocate(src.as_bytes()).unwrap()];
        vm.call(caller,front_id(fs,"fn op_names "),ROOT_FRAME,&mut stack,|e| e).unwrap();
        let names = stack[1];
        vm.call(caller,front_id(fs,"fn parse "),ROOT_FRAME,&mut stack,|e| e).unwrap();
        let spec = vm.allocate(&[]).unwrap();
        let proof = vm.allocate(&[]).unwrap();
        let nodes = vm.allocate(&[]).unwrap();
        stack.extend([spec,proof,nodes,names]);
        (vm, stack)
    }

    const NODE_FIELDS_SOURCE: &str = "plus 10 0 0\nplus 5 0 0\ntick $0 $1 0";
    const NODE_FIELDS_PREFIX: &str = "2 3 tick word64";
    const NODE_FIELDS_VALUES: [u64; 8] = [3, 0, 1, 0, 10, 5, 0, 1];
    // Six argument pops, 82 ticks to write the four fixed fields, and two to set k.
    const NODE_FIELDS_SETUP: usize = 90;
    const NODE_FIELDS_GUARD: usize = 8;
    // 12 to load the append arguments, 13 for the call, 2 to drop, 7 to advance k.
    const NODE_FIELDS_ROUND: usize = NODE_FIELDS_GUARD + 34;

    struct NodeFieldsRun {
        status: Result<()>,
        paid: usize,
        stack: Vec<Word>,
        visits: usize,
        nodes: String,
    }

    fn node_fields_run(fs: &[Function], budget: usize) -> NodeFieldsRun {
        let id = front_id(fs, "fn node_fields ");
        let caller = front_id(fs, "fn sel_column_proofs ");
        let views = front_id(fs, "fn view_names ");
        let (mut vm, mut stack) = column_input(fs, COMPILER, NODE_FIELDS_SOURCE);
        let [rows, nodes, names] = [stack[0], stack[3], stack[4]];
        vm.call(caller, views, ROOT_FRAME, &mut stack, |e| e).unwrap();
        let views = stack.pop().unwrap();
        let before = vm.heap.buffers().to_vec();
        assert!(bound_parse(NODE_FIELDS_SOURCE.as_bytes(), &before[rows.value as usize]));
        assert_eq!(&before[rows.value as usize][22..], &[14, 3, 0, 1, 0, 10, 5, 0, 1, 0, 3]);
        assert_eq!(fs[id].args, 6);
        stack = vec![literal(42), nodes, names, views, rows, literal(2), literal(22)];
        vm.fuel = budget;
        let setup = vm.stats.ticks;
        let status = vm.call(caller, id, ROOT_FRAME, &mut stack, |e| e);
        let paid = vm.stats.ticks - setup;
        assert_eq!(paid + vm.fuel, budget);
        assert_eq!(vm.heap.buffers().len(), before.len());
        for (handle, cells) in before.iter().enumerate() {
            if handle != nodes.value as usize {
                assert_eq!(&vm.heap.buffers()[handle], cells, "input buffer {handle}");
            }
        }
        let loop_pos = fs[id].code.iter().find(|ins| ins.kind == Kind::Loop).unwrap().pos;
        let visits = vm.stats.loop_visits.get(&loop_pos).copied().unwrap_or(0);
        let nodes = String::from_utf8(vm.bytes(nodes.value).unwrap()).unwrap();
        let diagnostic = status.as_ref().err();
        println!("budget={budget} paid={paid} loop_visits={visits} stack={stack:?} nodes={nodes:?} error={diagnostic:?}");
        NodeFieldsRun { status, paid, stack, visits, nodes }
    }

    fn node_fields_output(values: &[u64]) -> String {
        use std::fmt::Write;
        let mut nodes = NODE_FIELDS_PREFIX.to_owned();
        for value in values {
            write!(nodes, " {value}").unwrap();
        }
        nodes
    }

    fn node_fields_fault(run: &NodeFieldsRun, id: usize, instruction: &source::Instruction) {
        assert_eq!(run.status.as_ref().unwrap_err(),
            &format!("fn {id}, source byte {}: tick limit exceeded", instruction.pos));
    }

    fn check_node_fields_exit(fs: &[Function], values: &[u64]) -> usize {
        use omega64lang_core::control::Local::Push;

        let id = front_id(fs, "fn node_fields ");
        let code = &fs[id].code;
        let [push_return, finish] = &code[code.len() - 2..] else { unreachable!() };
        assert_eq!((push_return.kind, finish.kind), (Kind::Local(Push(0)), Kind::Finish));
        let before_return = NODE_FIELDS_SETUP + values.len() * NODE_FIELDS_ROUND + NODE_FIELDS_GUARD;
        let short = node_fields_run(fs, before_return);
        node_fields_fault(&short, id, push_return);
        assert_eq!(short.paid, before_return);
        assert_eq!(short.stack, [literal(42)]);
        assert_eq!(short.visits, values.len() + 1);
        assert_eq!(short.nodes, node_fields_output(values));

        let exact = node_fields_run(fs, before_return + 1);
        exact.status.unwrap();
        assert_eq!(exact.paid, before_return + 1);
        assert_eq!(exact.stack, [literal(42), literal(0)]);
        assert_eq!((exact.visits, exact.nodes), (short.visits, short.nodes));
        exact.paid
    }

    #[test]
    fn node_fields_pays_for_eight_complete_rounds_and_the_exit() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
        println!("input {NODE_FIELDS_SOURCE:?}, row 2, offset 22");
        let id = front_id(&fs, "fn node_fields ");
        let code = &fs[id].code;
        let head = code.iter().position(|ins| ins.kind == Kind::Loop).unwrap();
        let first_read = node_fields_run(&fs, NODE_FIELDS_SETUP + NODE_FIELDS_GUARD + 8);
        node_fields_fault(&first_read, id, &code[head + 12]);
        assert_eq!(first_read.stack.last().unwrap().value, 23);
        assert_eq!(first_read.nodes, NODE_FIELDS_PREFIX);

        // One tick for the loop head and one for loading k. The next
        // instruction sees the actual counter before comparing the limit.
        for count in 0..=NODE_FIELDS_VALUES.len() {
            let budget = NODE_FIELDS_SETUP + count * NODE_FIELDS_ROUND + 2;
            let run = node_fields_run(&fs, budget);
            node_fields_fault(&run, id, &code[head + 2]);
            assert_eq!(run.paid, budget);
            let [prefix, counter] = run.stack.as_slice() else { unreachable!() };
            assert_eq!((*prefix, counter.value), (literal(42), 1 + count as u64));
            assert_eq!(run.visits, count + 1);
            assert_eq!(run.nodes, node_fields_output(&NODE_FIELDS_VALUES[..count]));
        }
        assert_eq!(check_node_fields_exit(&fs, &NODE_FIELDS_VALUES), 435);
    }

    #[test]
    fn node_fields_counter_mutations_change_the_first_difference_and_price() {
        use omega64lang_core::control::Local::Push;

        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        println!("input {NODE_FIELDS_SOURCE:?}, row 2, offset 22");
        let id = front_id(&fs, "fn node_fields ");
        let head = fs[id].code.iter().position(|ins| ins.kind == Kind::Loop).unwrap();
        let baseline = check_node_fields_exit(&fs, &NODE_FIELDS_VALUES);
        let final_guard = node_fields_run(&fs, baseline - 2);
        node_fields_fault(&final_guard, id, &fs[id].code[head + 4]);
        let [prefix, condition] = final_guard.stack.as_slice() else { unreachable!() };
        assert_eq!((*prefix, condition.value), (literal(42), 1));
        for (change, pc, old, new, before, operands) in [
            ("initial", head - 2, 1, 0, NODE_FIELDS_SETUP - 2, &[literal(42)][..]),
            ("limit", head + 2, 9, 10, NODE_FIELDS_SETUP + 2, &[literal(42), literal(1)][..]),
        ] {
            assert_eq!(fs[id].code[pc].kind, Kind::Local(Push(old)));
            println!("{change} pc={pc} source_byte={} {old}->{new}", fs[id].code[pc].pos);
            let stop = node_fields_run(&fs, before + 1);
            node_fields_fault(&stop, id, &fs[id].code[pc + 1]);
            assert_eq!(stop.stack, [operands, &[literal(old)]].concat());
            fs[id].code[pc].kind = Kind::Local(Push(new));
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            let stop = node_fields_run(&fs, before);
            node_fields_fault(&stop, id, &fs[id].code[pc]);
            assert_eq!(stop.stack, operands);
            let stop = node_fields_run(&fs, before + 1);
            node_fields_fault(&stop, id, &fs[id].code[pc + 1]);
            assert_eq!(stop.stack, [operands, &[literal(new)]].concat());
            assert_eq!(stop.nodes, NODE_FIELDS_PREFIX);

            let mut values = NODE_FIELDS_VALUES.to_vec();
            let (completed, index) = if pc < head {
                values.insert(0, 14);
                (0, 22)
            } else {
                let run = node_fields_run(&fs, baseline - 2);
                node_fields_fault(&run, id, &fs[id].code[head + 4]);
                let [prefix, condition] = run.stack.as_slice() else { unreachable!() };
                assert_eq!((*prefix, condition.value), (literal(42), 0));
                assert_eq!(run.nodes, final_guard.nodes);
                values.push(0);
                (NODE_FIELDS_VALUES.len(), 31)
            };
            let body = NODE_FIELDS_SETUP + completed * NODE_FIELDS_ROUND + NODE_FIELDS_GUARD;
            let read = node_fields_run(&fs, body + 8);
            node_fields_fault(&read, id, &fs[id].code[head + 12]);
            assert_eq!(read.stack.last().unwrap().value, index);
            assert_eq!(read.nodes, node_fields_output(&values[..completed]));

            // When the caller reaches drop, append_word has returned in place.
            let append = node_fields_run(&fs, body + 12 + 13);
            node_fields_fault(&append, id, &fs[id].code[head + 14]);
            assert_eq!(append.stack, [literal(42), literal(0)]);
            assert_eq!(append.nodes, node_fields_output(&values[..=completed]));
            let price = check_node_fields_exit(&fs, &values);
            assert_eq!((price, price - baseline), (477, 42));

            // The old weighted price covers the nine bodies and one tick
            // of the closing check. The next local read still needs fuel.
            let old_budget = node_fields_run(&fs, 469);
            node_fields_fault(&old_budget, id, &fs[id].code[head + 1]);
            assert_eq!((old_budget.paid, old_budget.visits), (469, 10));
            assert_eq!(old_budget.stack, [literal(42)]);
            assert_eq!(old_budget.nodes, node_fields_output(&values));
            fs[id].code[pc].kind = Kind::Local(Push(old));
        }
    }

    fn column_artifacts(fs:&[Function],src:&str) -> (Result<()>,Vec<u64>,String,String,String) {
        let parent = front_id(fs,"fn sel_column_proofs ");
        let (mut vm, mut stack) = column_input(fs, COMPILER, src);
        let [spec, proof, nodes] = [stack[1], stack[2], stack[3]];
        let rows = stack[0].value as usize;
        let before = vm.heap.buffers()[rows].clone();
        let status = vm.call(fs.len()-1,parent,ROOT_FRAME,&mut stack,|e| e);
        assert_eq!(vm.heap.buffers()[rows],before);
        let text = |w:Word| String::from_utf8(vm.bytes(w.value).unwrap()).unwrap();
        (status,before,text(spec),text(proof),text(nodes))
    }

    fn clock_row_boards(spec:&str,proof:&str,stem:&str) -> (String,String) {
        let hyp = format!("$ board{} $", " ok".repeat(64));
        let goal = |suffix:&str| {
            let name = format!("{stem}_{suffix}");
            let start = format!("theorem {name}: {hyp} > ");
            let text = spec.lines().find_map(|line| line.strip_prefix(start.as_str())).unwrap()
                .strip_suffix(';').unwrap();
            let expected = format!("pub theorem {name} (h: {hyp}): {text} = 'h;");
            assert!(proof.lines().any(|line| line == expected));
            text.to_owned()
        };
        (goal("witness"),goal("sound"))
    }

    #[test]
    fn clock_site_checks_the_decoded_tick_arm() {
        use omega64lang_core::{control::Local::{Get,Push},front_guard::check_clock_site};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let clock = front_id(&fs,"fn clock_board ");
        let div = front_id(&fs,"fn long_div ");
        let pc = fs[parent].code.iter().position(|c| c.kind == Kind::Call(clock)).unwrap();
        omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
        assert!(check_clock_site(&fs,parent,clock,pc));
        for bad in [11,pc-1,fs[parent].code.len(),usize::MAX] {
            assert!(!check_clock_site(&fs,parent,clock,bad));
        }
        assert!(!check_clock_site(&fs,usize::MAX,clock,pc));
        assert!(!check_clock_site(&fs,parent,parent,pc));
        assert!(!check_clock_site(&fs,parent,div,pc));
        for (i,wrong) in [(pc-12,Kind::Local(Get(28))), (pc-11,Kind::Local(Push(22))),
            (pc-10,Kind::Op(11)), (pc-9,Kind::If(pc)), (pc-9,Kind::If(pc+4)),
            (pc,Kind::Call(div)), (pc+1,Kind::Op(23)), (pc+2,Kind::Else(pc+3))] {
            let saved = std::mem::replace(&mut fs[parent].code[i].kind,wrong);
            assert!(!check_clock_site(&fs,parent,clock,pc),"accepted {wrong:?} at PC {i}");
            fs[parent].code[i].kind = saved;
        }
        for i in pc-8..pc {
            let saved = std::mem::replace(&mut fs[parent].code[i].kind,Kind::Local(Get(0)));
            assert!(!check_clock_site(&fs,parent,clock,pc),"accepted wrong argument at PC {i}");
            fs[parent].code[i].kind = saved;
        }
    }

    #[test]
    fn clock_references_bind_the_original_row_even_when_the_count_agrees() {
        use omega64lang_core::{control::Local::{Push,Set,Get},front_guard::{check_clock_site,check_column_reads}};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let clock = front_id(&fs,"fn clock_board ");
        let pc = fs[parent].code.iter().position(|c| c.kind == Kind::Call(clock)).unwrap();
        let read = fs[parent].code.iter().position(|c| c.kind == Kind::Local(Set(8))).unwrap()-3;
        let start = read-6;
        assert!(check_clock_site(&fs,parent,clock,pc) && check_column_reads(&fs,parent,start));
        let src = "plus 10 0 0\nplus 5 0 0\ntick $0 $1 0";
        let (ok,rows,spec,proof,nodes) = column_artifacts(&fs,src);
        ok.unwrap();
        assert!(bound_parse(src.as_bytes(),&rows));
        assert_eq!(&rows[22..],&[14,3,0,1,0,10,5,0,1,0,3]);
        assert_eq!(nodes.lines().last().unwrap(),"2 3 tick word64 3 0 1 0 10 5 0 1 0");
        let (ok,literals,s2,p2,n2) = column_artifacts(&fs,"plus 10 0 0\nplus 5 0 0\ntick 10 5 0");
        ok.unwrap();
        assert_eq!(&literals[22..],&[14,0,10,5,0,10,5,0,1,0,3]);
        assert_eq!(n2.lines().last().unwrap(),"2 3 tick word64 0 10 5 0 10 5 0 1 0");
        let stem = "row2op14ref3x0y1z0";
        assert_eq!(spec.replace(stem,"row2op14ref0x10y5z0"),s2);
        assert_eq!(proof.replace(stem,"row2op14ref0x10y5z0"),p2);
        let want = |x,y| {
            let (witness,sound) = crate::meter::tick_columns(x,y,1);
            (format!("$ board {} $",witness.join(" ")),format!("$ board {} $",sound.join(" ")))
        };
        let good = clock_row_boards(&spec,&proof,stem);
        assert_eq!(good,want(10,5));

        let boundary = "plus 0 0 0\nplus 18446744073709551615 0 0\ntick $0 $1 0";
        let (ok,table,s,p,n) = column_artifacts(&fs,boundary);
        ok.unwrap();
        assert!(bound_parse(boundary.as_bytes(),&table));
        assert_eq!(&table[22..],&[14,3,0,1,0,0,u64::MAX,0,1,0,3]);
        assert_eq!(n.lines().last().unwrap(),"2 3 tick word64 3 0 1 0 0 18446744073709551615 0 1 0");
        assert_eq!(clock_row_boards(&s,&p,stem),want(0,u64::MAX));

        // Reading the raw reference index leaves the row and both the count
        // and remainder unchanged, but selects a different sound board.
        for (i,raw,x,y) in [(read,2,0,5),(read+6,3,10,1)] {
            let saved = std::mem::replace(&mut fs[parent].code[i].kind,Kind::Local(Push(raw)));
            assert!(!check_column_reads(&fs,parent,start));
            assert!(check_clock_site(&fs,parent,clock,pc));
            let (status,table,bad_spec,bad_proof,bad_nodes) = column_artifacts(&fs,src);
            status.unwrap();
            assert_eq!((&table,&bad_nodes),(&rows,&nodes));
            let wrong = clock_row_boards(&bad_spec,&bad_proof,stem);
            assert_eq!(wrong,want(x,y));
            assert_eq!(wrong.0,good.0);
            assert_ne!(wrong.1,good.1);
            fs[parent].code[i].kind = saved;
        }

        // 10/5, 5/5 and 9/9 all use the same board and append one zero.
        // This also exercises equal-valued x and y on the second row.
        let input = "tick 10 5 0\ntick 9 9 0";
        let good = column_artifacts(&fs,input);
        assert!(good.0.is_ok());
        assert_eq!(want(10,5),want(5,5));
        assert_eq!(want(10,5),want(9,9));
        fs[parent].code[pc-8].kind = Kind::Local(Get(9));
        assert!(!check_clock_site(&fs,parent,clock,pc));
        omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
        assert_eq!(column_artifacts(&fs,input),good);
    }

    #[test]
    fn clock_dispatch_and_faults_reach_the_real_row_consumer() {
        use omega64lang_core::{control::Local::{Get,Push},front_guard::check_clock_site};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let clock = front_id(&fs,"fn clock_board ");
        let pc = fs[parent].code.iter().position(|c| c.kind == Kind::Call(clock)).unwrap();
        let input = "tick 0 1 0\nplus 0 1 0";
        let (ok,rows,_,_,nodes) = column_artifacts(&fs,input);
        ok.unwrap();
        assert_eq!(nodes,"0 1 tick word64 0 0 1 0 0 1 0 1 0\n1 2 plus word64 0 0 1 0 0 1 0 1\n");
        fs[parent].code[pc-11].kind = Kind::Local(Push(22));
        assert!(!check_clock_site(&fs,parent,clock,pc));
        omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
        let (ok,table,_,_,bad_nodes) = column_artifacts(&fs,input);
        ok.unwrap();
        assert_eq!(rows,table);
        assert_eq!(bad_nodes,"0 1 tick word64 0 0 1 0 0 1 0 1\n1 2 plus word64 0 0 1 0 0 1 0 1 0\n");
        fs[parent].code[pc-11].kind = Kind::Local(Push(14));

        let input = "tick 10 5 0";
        let (ok,rows,_,_,nodes) = column_artifacts(&fs,input);
        ok.unwrap();
        assert_eq!(nodes,"0 1 tick word64 0 10 5 0 10 5 0 1 0\n");
        for (i,slot,failed,reason,partial) in [
            (pc-7,6,4,"zero divisor","0 1 tick word64 0 10 5 0 10 5 0 1"),
            (pc-2,9,45,"tick count","0 1 tick word64 0 10 5 0 10 5 0 1 0"),
        ] {
            let saved = std::mem::replace(&mut fs[parent].code[i].kind,Kind::Local(Get(slot)));
            assert!(!check_clock_site(&fs,parent,clock,pc));
            let (status,table,spec,proof,nodes) = column_artifacts(&fs,input);
            assert_eq!(status.unwrap_err(),format!("fn {clock}, source byte {}: fail: {reason}",fs[clock].code[failed].pos));
            assert_eq!(table,rows);
            assert_eq!(nodes,partial);
            assert!(spec.is_empty() && proof.is_empty());
            fs[parent].code[i].kind = saved;
        }
    }

    #[test]
    fn clock_dispatch_pays_for_the_eight_reads_and_call_entry() {
        use omega64lang_core::front_guard::check_clock_site;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let clock = front_id(&fs,"fn clock_board ");
        let pc = fs[parent].code.iter().position(|c| c.kind == Kind::Call(clock)).unwrap();
        assert!(check_clock_site(&fs,parent,clock,pc));
        // get, push, eq (dispatch, two pops and one push), if, eight gets, eight pops.
        for (budget,id,stop,remaining,reason) in [
            (13,parent,pc-2,6,"tick limit exceeded"),
            (14,parent,pc-1,7,"tick limit exceeded"),
            (15,parent,pc,8,"tick limit exceeded while entering function"),
            (22,parent,pc,1,"tick limit exceeded while entering function"),
            (23,clock,0,0,"tick limit exceeded"),
        ] {
            let mut vm = interpreter(&fs,budget);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            slots[7] = literal(14);
            slots[8] = literal(10);
            slots[9] = literal(5);
            slots[28] = literal(1);
            for i in [23,24,25,26,3] { slots[i] = vm.allocate(&[]).unwrap(); }
            let ordered = [8,9,23,24,25,26,28,3].map(|i| slots[i]);
            let mut stack = vec![literal(42)];
            let error = vm.function(parent,&mut slots,ReplayFrame {pc:pc-12,depth:2,base:1},&mut stack).unwrap_err();
            assert_eq!(error,format!("fn {id}, source byte {}: {reason}",fs[id].code[stop].pos));
            assert_eq!((vm.stats.ticks,vm.fuel),(budget,0));
            assert_eq!(stack,[&[literal(42)][..],&ordered[..remaining]].concat());
        }
    }

    #[test]
    fn division_reads_resolved_operands_and_writes_distinct_boards() {
        use omega64lang_core::{control::Local, front_guard::check_division_site};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let div = front_id(&fs,"fn long_div ");
        let pc = fs[parent].code.iter().position(|c| matches!(c.kind,Kind::Call(i) if i == div)).unwrap();
        assert!(check_division_site(&fs,parent,div,pc));
        for bad in [7,pc-1,usize::MAX] {
            assert!(!check_division_site(&fs,parent,div,bad));
        }
        for i in pc-8..pc {
            let saved = fs[parent].code[i].kind;
            fs[parent].code[i].kind = Kind::Local(Local::Get(0));
            assert!(!check_division_site(&fs,parent,div,pc));
            fs[parent].code[i].kind = saved;
        }
        let run = column_artifacts;
        use omega64lang_core::front_guard::{check_render_rows,check_cursor};
        let parse = front_id(&fs,"fn parse ");
        let render = front_id(&fs,"fn render ");
        let site = fs[render].code.iter().position(|c| matches!(c.kind,Kind::Call(id) if id == parent)).unwrap();
        assert!(check_render_rows(&fs,parse,render,parent,site));
        assert!(!check_render_rows(&fs,parse,render,parent,usize::MAX));
        for (id,i) in [(parse,fs[parse].code.len()-2),(render,3),(render,site-5)] {
            let old = fs[id].code[i].kind;
            fs[id].code[i].kind = Kind::Local(Local::Get(1));
            assert!(!check_render_rows(&fs,parse,render,parent,site));
            fs[id].code[i].kind = old;
        }
        let advance = fs[parent].code.iter().position(|c| matches!(c.kind,Kind::Local(Local::Set(6)))).unwrap()-3;
        assert!(check_cursor(&fs,parent,advance));
        assert!(!check_cursor(&fs,parent,usize::MAX));
        for i in advance..advance+9 {
            let old = fs[parent].code[i].kind;
            fs[parent].code[i].kind = Kind::Local(Local::Get(35));
            assert!(!check_cursor(&fs,parent,advance));
            fs[parent].code[i].kind = old;
        }

        // The four remainders agree. Skipping a row silently pairs the
        // second name with the third witness despite an unchanged table.
        let data = "mod 8 8 0\nmod 16 8 0\nmod 24 8 0\nmod 32 8 0";
        let (ok,base,spec,_,nodes) = run(&fs,data);
        ok.unwrap();
        assert_eq!((base.len(),spec.lines().count(),nodes.lines().count()),(44,8,4));
        for (i,row) in base.chunks_exact(11).enumerate() {
            let n = i as u64+1;
            assert_eq!((row[0],row[5],row[6],row[8],row[10]),(31,8*n,8,0,n));
        }
        let goals = |s:&str| s.lines().filter(|l| l.contains("_witness: "))
            .map(|l| l.split_once(" > ").unwrap().1.to_owned()).collect::<Vec<_>>();
        let orig = goals(&spec);
        assert_ne!(orig[1],orig[2]);
        fs[parent].code[advance+5].kind = Kind::Local(Local::Push(22));
        assert!(!check_cursor(&fs,parent,advance));
        let (ok,wrong,short,_,bad) = run(&fs,data);
        ok.unwrap();
        assert_eq!(base,wrong);
        assert_eq!((short.lines().count(),bad.lines().count()),(4,2));
        assert!(short.contains("theorem row1op31ref0x16y8z0_witness: "));
        assert_eq!(goals(&short),[orig[0].clone(),orig[2].clone()]);
        fs[parent].code[advance+5].kind = Kind::Local(Local::Push(11));

        // Conversely, holding the name index fixed preserves all four witnesses.
        fs[parent].code[advance+1].kind = Kind::Local(Local::Push(0));
        assert!(!check_cursor(&fs,parent,advance));
        let (ok,wrong,repeated,_,_) = run(&fs,data);
        ok.unwrap();
        assert_eq!(base,wrong);
        assert_eq!(goals(&repeated),orig);
        assert_eq!(repeated.matches("theorem row0op31ref0x8y8z0_witness: ").count(),4);
        fs[parent].code[advance+1].kind = Kind::Local(Local::Push(1));

        for (name,op,out) in [("quot",11,7),("rem",12,8),("div",30,8),("mod",31,0)] {
            let (ok,a,spec,proof,nodes) = run(&fs,&format!("div 128 2 0\n{name} $0 8 0"));
            ok.unwrap();
            let (ok,b,s2,p2,n2) = run(&fs,&format!("div 128 2 0\n{name} 64 8 0"));
            ok.unwrap();
            assert_eq!(&a[11..20],&[op,1,0,8,0,64,8,0,out]);
            assert_eq!(&b[11..20],&[op,0,64,8,0,64,8,0,out]);
            assert_ne!(nodes,n2);
            let reference = format!("row1op{op}ref1x0y8z0");
            let literal = format!("row1op{op}ref0x64y8z0");
            for text in [&spec,&proof] {
                assert!(text.contains(&format!("{reference}_witness")));
                assert!(text.contains(&format!("{reference}_sound")));
            }
            assert_eq!(spec.replace(&reference,&literal),s2);
            assert_eq!(proof.replace(&reference,&literal),p2);
            let line = spec.lines().find(|l| l.starts_with(&format!("theorem {reference}_witness: "))).unwrap();
            let column = if op == 11 || op == 30 {" ( borrow"} else {" ( sum"};
            assert_eq!(line.matches(column).count(),64);
        }

        let src = "div 128 2 0\ndiv $0 8 0";
        let read = fs[parent].code.iter().position(|c| matches!(c.kind,Kind::Local(Local::Set(8)))).unwrap()-3;
        assert!(matches!(fs[parent].code[read].kind,Kind::Local(Local::Push(5))));
        let start = read-6;
        let reads = |fs:&[Function],p| omega64lang_core::front_guard::check_column_reads(fs,parent,p);
        assert!(reads(&fs,start));
        assert!(!reads(&fs,usize::MAX));
        assert!(!reads(&fs,fs[parent].code.len()-21));
        for i in start..start+22 {
            let saved = fs[parent].code[i].kind;
            fs[parent].code[i].kind = Kind::Local(Local::Get(35));
            assert!(!reads(&fs,start),"accepted wrong field instruction at {i}");
            fs[parent].code[i].kind = saved;
        }

        // 8 mod 8 and 0 mod 8 agree. The trial for bit 3 differs.
        let same = "div 16 2 0\nmod $0 8 0";
        let (ok,rows,target,_,nodes) = run(&fs,same);
        ok.unwrap();
        assert_eq!(&rows[11..20],&[31,1,0,8,0,8,8,0,0]);
        fs[parent].code[read].kind = Kind::Local(Local::Push(2));
        assert!(!reads(&fs,start));
        assert!(check_division_site(&fs,parent,div,pc));
        let (ok,wrong_rows,wrong,_,wrong_nodes) = run(&fs,same);
        ok.unwrap();
        assert_eq!((wrong_rows,wrong_nodes),(rows,nodes));
        let witness = |s:&str| s.lines().find(|l| l.starts_with("theorem row1op31ref1x0y8z0_witness: "))
            .unwrap().split_once(" > ").unwrap().1.to_owned();
        let before = witness(&target);
        assert_eq!(before.matches(" ( sum110 ok bad )").count(),1);
        assert_eq!(witness(&wrong),before.replace(" ( sum110 ok bad )"," ( sum000 ok bad )"));
        assert_eq!(run(&fs,src).0.unwrap_err(),
            format!("fn {div}, source byte {}: fail: bad quotient",fs[div].code[242].pos));
        fs[parent].code[read].kind = Kind::Local(Local::Push(5));

        // Both destinations are valid handles. Swapping them still returns success.
        let (_,_,correct,_,_) = run(&fs,src);
        fs[parent].code[pc-5].kind = Kind::Local(Local::Get(24));
        fs[parent].code[pc-4].kind = Kind::Local(Local::Get(23));
        assert!(!check_division_site(&fs,parent,div,pc));
        let (status,_,swapped,_,_) = run(&fs,src);
        status.unwrap();
        let goals = |text:&str| text.lines().filter(|l| l.starts_with("theorem row1"))
            .map(|l| l.split_once(" > ").unwrap().1.to_owned()).collect::<Vec<_>>();
        let pair = goals(&correct);
        assert_eq!(pair.len(),2);
        assert_ne!(pair[0],pair[1]);
        assert_eq!(goals(&swapped),[pair[1].clone(),pair[0].clone()]);
    }

    #[test]
    fn division_consumes_generated_target_text() {
        use omega64lang_core::control::Local;
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let div = front_id(&fs,"fn long_div ");
        let extra = front_id(&fs,"fn extra_tables ");
        let run = |fs:&[Function],op:u64,x:u64,y:u64,miswire:bool| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let goal = vm.allocate(b"G").unwrap();
            let sound = vm.allocate(b"S").unwrap();
            let sums = vm.allocate(&[]).unwrap();
            let pairs = vm.allocate(&[]).unwrap();
            let flags = vm.allocate(&[]).unwrap();
            for name in ["fn sel_column_tables ","fn sel_logic_tables ","fn extra_tables "] {
                let mut stack = vec![sums,pairs,flags];
                vm.call(parent,front_id(fs,name),ROOT_FRAME,&mut stack,|e| e).unwrap();
            }
            if miswire {
                let other = vm.heap.buffers()[sums.value as usize][5];
                assert!(vm.heap.put(sums.value as usize,6,other));
            }
            let positive = op == 11 || op == 12;
            let quotient = op == 11 || op == 30;
            let a = x-u64::from(positive);
            let out = if quotient {a/y} else {a%y + u64::from(positive)};
            let mut stack = vec![literal(op),literal(x),literal(y),goal,sound,sums,pairs,literal(out)];
            vm.call(parent,div,ROOT_FRAME,&mut stack,|e| e).unwrap();
            let mut expected = String::from("G");
            let mut seen = 0u8;
            if !quotient {
                // Reconstruct the incoming carry or borrow serially, without the VM's XOR.
                let trial = (a as u128 % (2*y as u128)) as u64;
                let (left,right) = if positive {(a%y,1)} else {(trial,if trial < y {0} else {y})};
                let mut incoming = 0u64;
                for k in 0..64 {
                    let (p,r) = ((left >> k)&1, (right >> k)&1);
                    let key = 4*p + 2*r + incoming;
                    let bit = (p+r+incoming)%2;
                    assert_eq!(bit,(out >> k)&1);
                    let suffix = if bit == 1 {"bad ok"} else {"ok bad"};
                    expected.push_str(&format!(" ( sum{key:03b} {suffix} )"));
                    incoming = u64::from(if positive {p+r+incoming >= 2} else {p < r+incoming});
                }
                return (vm.bytes(goal.value).unwrap(),expected.into_bytes(),seen);
            }
            for k in 0..64 {
                let n = ((a as u128 >> k) % (2*y as u128)) as u64;
                let low = (1u64 << 63)-1;
                let incoming = u64::from((n & low) < (y & low));
                let key = 4*(n >> 63)+2*(y >> 63)+incoming;
                seen |= 1 << key;
                let suffix = if n < y {"bad ok"} else {"ok bad"};
                expected.push_str(&format!(" ( borrow{key:03b} {suffix} )"));
            }
            (vm.bytes(goal.value).unwrap(),expected.into_bytes(),seen)
        };
        let half = 1u64 << 63;
        for op in [11,30] {
            let mut seen = 0;
            for (x,y) in [(64,8),(half+1,half-1),(half,half),(1,half+2),
                          (half+1,half+2),(half+3,half+2),(u64::MAX,u64::MAX)] {
                let (actual,expected,hit) = run(&fs,op,x,y,false);
                assert_eq!(actual,expected);
                seen |= hit;
            }
            // 100 would require n >= 2^63 + y while y < 2^63 and n < 2*y.
            assert_eq!(seen,0xef);
        }
        for op in [12,31] {
            for (x,y) in [(0,1),(1,1),(8,8),(64,8),(65,8),(1,half+2),
                          (half,half-1),(u64::MAX,half+1),(u64::MAX,u64::MAX)] {
                if op == 12 && x == 0 { continue; }
                let (actual,expected,_) = run(&fs,op,x,y,false);
                assert_eq!(actual,expected,"op={op} x={x} y={y}");
            }
        }
        // Trial 8 minus 8 selects 110 only at bit 3. 101 has the same
        // result bit and byte count, but cites different operands.
        let (miswired,mut correct,_) = run(&fs,31,8,8,true);
        let size = b" ( sum110 ok bad )".len();
        let column = &mut correct[1+3*size..1+4*size];
        assert_eq!(column,b" ( sum110 ok bad )");
        column.copy_from_slice(b" ( sum101 ok bad )");
        assert_eq!(miswired,correct);
        fs[extra].code[39].kind = Kind::Local(Local::Push(9));
        let (wrong,expected,_) = run(&fs,30,64,8,false);
        assert_eq!(wrong.len(),expected.len());
        // For 64/8 the trials are 0, 0, 0, 8, 4, 2, 1, 0, ...
        // Only trial 8 selects 000. The other 63 read 001, whose
        // outgoing borrow agrees with 010 even after the index change.
        let mut changed = expected.clone();
        let width = b" ( borrow001 bad ok )".len();
        let start = 1+3*width;
        assert_eq!(&expected[start..start+width],b" ( borrow000 ok bad )");
        changed[start..start+width].copy_from_slice(b" ( borrow000 bad ok )");
        assert_eq!(wrong,changed);
    }

    #[test]
    fn long_div_emits_the_selected_column_before_advancing() {
        use omega64lang_core::{control::Local, front_guard::check_trial_loop};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs, "fn long_div ");
        let caller = front_id(&fs, "fn sel_column_proofs ");
        let neg = front_id(&fs, "fn not ");
        let run = |program: &[Function], op, x, y, out| {
            let mut vm = interpreter(program, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let goal = vm.allocate(&[]).unwrap();
            let sound = vm.allocate(&[]).unwrap();
            let mut ids = [0u8; 48];
            for (k, slot) in ids.iter_mut().enumerate() {
                *slot = u8::try_from(vm.allocate(&[k as u8]).unwrap().value).unwrap();
            }
            let table = vm.allocate(&ids).unwrap();
            let mut stack = vec![literal(op), literal(x), literal(y), goal, sound, table, table, literal(out)];
            let status = vm.call(caller, id, ROOT_FRAME, &mut stack, |e| e);
            (status, vm.bytes(goal.value).unwrap())
        };
        for (x,y) in [(64,8),(9,8),(0,1),(1,1),(1,u64::MAX),(u64::MAX,1),
            (u64::MAX,u64::MAX),(u64::MAX,1<<63),(1<<63,(1<<63)+1),(0x123456789abcdef0,73)] {
            for op in [11,12,30,31] {
                let positive = op < 30;
                if positive && x == 0 {continue;}
                let n = x - u64::from(positive);
                let quotient = op == 11 || op == 30;
                let out = if quotient {n/y} else {n%y + u64::from(positive)};
                let (status, bytes) = run(&fs, op, x, y, out);
                status.unwrap();
                assert_eq!(bytes.len(), 64);
                for (k, &observed) in bytes.iter().enumerate() {
                    // Use double width and compare the low prefixes to find
                    // a borrow independently of the VM's XOR identity.
                    let t = |i| ((n >> i) as u128 % (2 * y as u128)) as u64;
                    let (a,b,p) = if quotient {(t(k),y,63)}
                        else if positive {(n%y,1,k)}
                        else {(t(0), if t(0) < y {0} else {y},k)};
                    let low = (1u64 << p) - 1;
                    let incoming = if !quotient && positive {a & low == low && p > 0}
                        else {a & low < b & low};
                    let expected = 4*((a>>p)&1) + 2*((b>>p)&1) + u64::from(incoming);
                    assert_eq!(u64::from(observed), expected + if quotient {40} else {0},
                        "op={op} x={x} y={y} column={k}");
                }
            }
        }
        for (pc, kind, op, answer) in [
            (191, Kind::Local(Local::Push(0)), 30, 8),
            (210, Kind::Local(Local::Push(1)), 12, 8),
            (199, Kind::Local(Local::Get(11)), 30, 8),
            (226, Kind::Local(Local::Get(7)), 12, 8),
        ] {
            let correct = run(&fs, op, 64, 8, answer);
            let old = std::mem::replace(&mut fs[id].code[pc].kind, kind);
            let changed = run(&fs, op, 64, 8, answer);
            assert_ne!(changed, correct, "unchanged output at {pc}");
            assert!(!check_trial_loop(&fs, id, neg), "mutation at {pc} accepted");
            fs[id].code[pc].kind = old;
        }
    }

    #[test]
    fn long_div_guard_and_back_edge() {
        use omega64lang_core::{control::Local, front_guard::check_trial_loop};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs, "fn long_div ");
        let (head, tail) = (115, 229);
        let neg = front_id(&fs, "fn not ");
        let exit = tail + 5;
        assert_eq!(exit + 11, fs[id].code.len() - 25);
        omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
        assert!(check_trial_loop(&fs, id, neg));
        for (pc, kind) in [
            (head+2, Kind::Local(Local::Push(63))),
            (head+4, Kind::If(head+6)),
            (head+5, Kind::Break(tail+4)),
            (head+7+33, Kind::Local(Local::Set(22))),
            (head+7+55, Kind::Local(Local::Set(23))),
            (178, Kind::Local(Local::Get(8))),
            (179, Kind::If(229)),
            (205, Kind::Local(Local::Set(24))),
            (tail+3, Kind::Local(Local::Set(10))),
            (tail+4, Kind::End(Some(head+1))),
            (exit+2, Kind::Local(Local::Get(7))),
            (exit+6, Kind::If(exit+11)),
            (exit+8, Kind::Op(22)),
        ] {
            let old = std::mem::replace(&mut fs[id].code[pc].kind, kind);
            assert!(!check_trial_loop(&fs, id, neg), "{pc} {kind:?}");
            fs[id].code[pc].kind = old;
        }
    }

    #[test]
    fn trial_slots_collect_each_digit_without_overwriting_the_seed() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let helper = front_id(&fs, "fn trial_slots ");
        assert!(omega64lang_core::front_guard::check_trial_slots(&fs, helper));
        let div = front_id(&fs, "fn long_div ");
        let start = fs[div].code.len() - 25;
        assert!(omega64lang_core::front_guard::check_trial_pair(&fs, div, helper, start, 21, 8));
        assert!(omega64lang_core::front_guard::check_trial_pair(&fs, div, helper, start + 10, 23, 12));
        // long_div and component_board share this helper. Classify each
        // selected column independently, including both ends of the word.
        for (caller, base) in [("fn long_div ", 8), ("fn component_board ", 0)] {
            let id = front_id(&fs, caller);
            let mut vm = interpreter(&fs, TICK_LIMIT);
            for slot in [base, base + 1, base + 4, base + 5] {
                for i in 0..64 {
                    let bit = 1u64 << i;
                    for (mask, y) in [(0, bit), (bit, bit), (bit, !bit), (u64::MAX, bit)] {
                        let seed = 0x10000u64 | (1u64 << (slot ^ 1));
                        let mut expected = seed;
                        for j in 0..64 {
                            if (mask >> j) & 1 != 0 {
                                expected |= 1 << (slot + 2 * ((y >> j) & 1));
                            }
                        }
                        let mut stack = vec![literal(seed), literal(mask), literal(y), literal(slot)];
                        let before = vm.fuel;
                        vm.call(id, helper, ROOT_FRAME, &mut stack, |e| e).unwrap();
                        let paid = 4 + 20 + 17 * usize::from(mask & y != 0)
                            + 12 * usize::from(mask & !y != 0);
                        assert_eq!(before - vm.fuel, paid, "{slot} {mask:#x} {y:#x}");
                        assert_eq!(stack.len(), 1);
                        assert_eq!(stack[0].value, expected, "{slot} {mask:#x} {y:#x}");
                    }
                }
            }
        }
    }

    #[test]
    fn front_width_and_slot_guards_match_resolved_operands() {
        use omega64lang_core::{admissible, business_graph::replay_value};

        let functions = source::parse(COMPILER.as_bytes()).unwrap();
        let caller = front_id(&functions, "fn parse_row ");
        // Bind the decoded local indices used in the proof to their declared roles.
        let header = COMPILER[functions[caller].pos..].split_once(':').unwrap().0;
        assert_eq!(header.split_ascii_whitespace().skip(2).collect::<Vec<_>>(), [
            "fields", "rows", "names", "index", "line", "|", "at", "op", "arity", "refs",
            "k", "operand", "token", "err", "edge", "start", "radix", "raw", "source_at",
            "v", "view", "views", "x", "y", "z",
        ]);
        assert_eq!(PRIMITIVES[23], ("fail", 1, 0));
        assert_eq!(PRIMITIVES[14], ("get", 2, 1));
        assert_eq!(PRIMITIVES[13], ("len", 1, 1));
        let number = front_id(&functions, "fn number ");
        let width = front_id(&functions, "fn width ");
        let accepts = front_id(&functions, "fn accepts ");
        let neg = front_id(&functions, "fn not ");
        let site = |callee: usize, count: usize| {
            let code = &functions[caller].code;
            let mut calls = code.iter().enumerate().filter(|(_, i)| i.kind == Kind::Call(callee));
            let (pc, ins) = calls.next().unwrap();
            assert!(calls.next().is_none());
            assert_eq!(ins.depth, count);
            pc - count
        };
        let w = site(width, 1);
        let start = site(accepts, 5);
        assert_eq!(site(number, 4) + 45, start);
        assert!(omega64lang_core::front_guard::check_resolution(
            &functions, caller, width, accepts, neg, number, w, start,
        ));
        let mutant = COMPILER.replacen("b 97 102 between", "b 97 101 between", 1);
        let bad = source::parse(mutant.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&bad, &PRIMITIVES).unwrap();
        assert!(!omega64lang_core::front_guard::check_resolution(
            &bad, caller, width, accepts, neg, number, w, start,
        ));
        omega64lang_core::procedure::check_program(&functions, &PRIMITIVES).unwrap();
        let invoke = |callee, args: &[u64]| {
            let mut vm = interpreter(&functions, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let mut stack = args.iter().copied().map(literal).collect();
            vm.call(caller, callee, ROOT_FRAME, &mut stack, |e| e).unwrap();
            assert_eq!(stack.len(), 1);
            stack[0].value
        };
        for op in 1..=33 {
            // Choose a legal row to obtain the independently verified machine arity.
            let y = u64::from(matches!(op, 11 | 12 | 14 | 30 | 31));
            let x = u64::from(matches!(op, 11 | 12));
            let (_, used) = replay_value(op, x, y, 0).unwrap();
            assert_eq!(invoke(width, &[op]), used, "width of {op}");
            for k in 0..3 {
                for x in [0, 1, 2, 3, 4, 5, 7, 8, 63, 64, u64::MAX] {
                    for edge in [false, true] {
                        let args = [op, used, k, x, edge as u64];
                        assert_eq!(invoke(accepts, &args), admissible(op, k, x, edge) as u64,
                            "accepts {args:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn front_guard_rejects_a_hidden_value_and_a_changed_helper() {
        use omega64lang_core::front_guard::check_slot;

        let original = source::parse(COMPILER.as_bytes()).unwrap();
        let width = front_id(&original, "fn width ");
        let accepts = front_id(&original, "fn accepts ");
        assert!(check_slot(&original, width, accepts, 1, 0, false));
        for (from, to) in [
            ("k arity lt not if", "x 65537 eq if 0 return end k arity lt not if"),
            ("fn not a | : a 0 eq", "fn not a | : a 1 eq"),
        ] {
            let changed = COMPILER.replacen(from, to, 1);
            let fs = source::parse(changed.as_bytes()).unwrap();
            assert!(!check_slot(&fs, width, accepts, 1, 0, false), "{to}");
        }
    }

    #[test]
    fn front_calls_use_the_resolved_word_and_keep_the_reference_flag() {
        let functions = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&functions, "fn parse ");
        let names = front_id(&functions, "fn op_names ");
        for (text, error) in [
            ("plus 63 0 0\nshl 1 $0 0", None),
            ("plus 64 0 0\nshl 1 $0 0", Some("invalid operand 2 on line 2")),
            ("plus 0 0 0\nshl 1 0 $0", Some("invalid operand 3 on line 2")),
            ("plus 0 0 0\nshl 1 0 0", None),
            ("plus 1 0 0\ndiv 9 $0 0", None),
        ] {
            let mut vm = interpreter(&functions, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let caller = functions.len() - 1;
            let mut stack = vec![vm.allocate(text.as_bytes()).unwrap()];
            vm.call(caller, names, ROOT_FRAME, &mut stack, |e| e).unwrap();
            let result = vm.call(caller, parse, ROOT_FRAME, &mut stack, |e| e);
            if let Some(expected) = error {
                let actual = result.unwrap_err();
                assert!(actual.ends_with(expected), "{text}: {actual}");
            } else {
                result.unwrap();
                assert_eq!(stack.len(), 1);
                let rows = &vm.heap.buffers()[stack[0].value as usize];
                assert_eq!(rows.len(), 22);
                assert_eq!(rows[12], if text.contains('$') { 2 } else { 0 });
                assert_eq!(rows[14], 0);
                assert_eq!(rows[17], rows[8]);
            }
        }
    }

    #[test]
    fn front_source_fields_preserve_each_slice_and_stop_at_five() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let fields = front_id(&fs, "fn fields_of ");
        let line = front_id(&fs, "fn line_end ");
        let parse = front_id(&fs, "fn parse ");
        for (text, start, end, stop, expected) in [
            ("", 0, 0, 0, vec![]),
            ("a\n\n", 2, 2, 2, vec![]),
            ("x\n\x0bq", 2, 4, 4, vec!["\x0bq"]),
            ("x\n\x0c#q", 2, 5, 3, vec![]),
            ("abc\n\tplus\u{c}12 $0 0#x\nraw", 4, 19, 17, vec!["plus", "12", "$0", "0"]),
            ("#plus 12 3 4", 0, 12, 0, vec![]),
            ("x y z 0 extra sixth", 0, 19, 13, vec!["x", "y", "z", "0", "extra"]),
            ("\r\n", 0, 1, 1, vec![]),
            ("x y", 0, 3, 3, vec!["x", "y"]),
            ("x 1 2 3 4", 0, 9, 9, vec!["x", "1", "2", "3", "4"]),
            ("  ab    #tail", 0, 13, 8, vec!["ab"]),
        ] {
            let mut vm = interpreter(&fs, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let src = vm.allocate(text.as_bytes()).unwrap();
            let mut stack = vec![src, literal(start)];
            let fuel = vm.fuel;
            vm.call(parse, line, ROOT_FRAME, &mut stack, |e| e).unwrap();
            let terminal = if end as usize == text.len() { 12 } else { 24 };
            assert_eq!(fuel - vm.fuel, 2 + 30 * (end-start) as usize + terminal, "{text:?}");
            assert_eq!(stack.len(), 1);
            assert_eq!(stack[0].value, end, "{text:?}");
            let before = vm.heap.counters();
            let handles = vm.heap.buffers().len();
            let mut stack = vec![src, literal(start), literal(end), literal(1)];
            vm.call(parse, fields, ROOT_FRAME, &mut stack, |e| e).unwrap();
            assert_eq!(stack.len(), 1);
            let heap = vm.heap.buffers();
            let table = &heap[stack[0].value as usize];
            assert_eq!(table.len(), expected.len(), "{text:?}");
            let n = table.len();
            let bytes = expected.iter().map(|word| word.len()).sum::<usize>();
            let visits = |id: usize, pc: usize| {
                let ins = &fs[id].code[pc];
                assert_eq!(ins.kind, Kind::Loop);
                vm.stats.loop_visits.get(&ins.pos).copied().unwrap_or(0)
            };
            assert_eq!(visits(line, 0), (end - start) as usize + 1);
            let blanks = stop - start as usize - bytes;
            assert_eq!(visits(fields, 2), blanks + n + usize::from(n < 5), "{text:?}");
            assert_eq!(visits(fields, 35), bytes + n);
            let total: usize = fs[fields].code.iter().filter(|i| i.kind == Kind::Loop)
                .map(|i| vm.stats.loop_visits.get(&i.pos).copied().unwrap_or(0)).sum();
            assert_eq!(total, stop - start as usize + 2 * n + usize::from(n < 5));
            assert_eq!(heap.len(), handles + 1 + n);
            let after = vm.heap.counters();
            assert_eq!(after.0 - before.0, bytes + n);
            assert_eq!(after.1, before.1.max(after.0));
            assert_eq!(after.2 - before.2, bytes + n);
            for (&handle, word) in table.iter().zip(expected) {
                assert_eq!(heap[handle as usize], word.bytes().map(u64::from).collect::<Vec<_>>());
            }
        }
    }

    #[test]
    fn front_table_fuel_failure_distinguishes_allocated_and_returned() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let fields = front_id(&fs, "fn fields_of ");
        for (text, close) in [("z\nA", 11), ("z\nA\nx", 23)] {
            // From parse PC 17 through scanning one byte and entering fields_of.
            let entry = 14 + 30 + close;
            for extra in 0..=2 {
                let mut vm = traced_interpreter(&fs, entry + extra);
                vm.bytes = COMPILER.as_bytes();
                let mut slots = [Word::default(); 64];
                slots[0] = vm.allocate(text.as_bytes()).unwrap();
                slots[3] = literal(2);
                let caller = literal(42);
                let mut stack = vec![caller];
                let frame = ReplayFrame { pc: 17, depth: 2, base: 1 };
                let err = vm.function(parse, &mut slots, frame, &mut stack).unwrap_err();
                let pc = usize::from(extra == 2);
                let pos = fs[fields].code[pc].pos;
                assert_eq!(err, format!("fn {fields}, source byte {pos}: tick limit exceeded"));
                assert_eq!((vm.stats.ticks, vm.fuel), (entry + extra, 0));
                let steps = &vm.stats.selector.as_ref().unwrap().steps;
                let failed = steps.last().unwrap();
                assert_eq!((failed.id, failed.frame, failed.ticks, failed.stack_len),
                    (fields, ReplayFrame { pc, depth: 3, base: 1 }, entry + 2 * pc, 1 + pc));
                assert!(failed.after.is_none());
                if pc == 1 {
                    let buf = &steps[steps.len() - 2];
                    let after = buf.after.unwrap();
                    assert_eq!((buf.ticks, after.ticks, after.next), (entry, entry + 2, Some(1)));
                }
                assert_eq!(slots[5].value, 3);
                let mut expected = vec![vec![], text.bytes().map(u64::from).collect()];
                if extra > 0 { expected.push(vec![]); }
                assert_eq!(vm.heap.buffers(), expected);
                assert_eq!(vm.heap.counters(), (text.len(), text.len(), text.len()));
                let mut returned = vec![caller];
                if extra == 2 { returned.push(literal(2)); }
                assert_eq!(stack, returned);
            }
        }
    }

    #[test]
    fn front_partial_field_keeps_the_committed_prefix_and_first_fault() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let fields = front_id(&fs, "fn fields_of ");
        // PC 17 starts line_end. A final token can stop on EOF, LF or '#'.
        for (tail, lf, close) in [("", 13, 11), ("\nnext", 13, 23), ("#x\n", 15, 23)] {
            let text = format!("z\nA BC D E FG{tail}");
            let mut ticks = 18 + 30 * (lf - 2) + close;
            let mut cursor = 2;
            let mut committed = vec![vec![], text.bytes().map(u64::from).collect(), vec![]];
            for (lo, hi) in [(2, 3), (4, 6), (7, 8), (9, 10), (11, 13)] {
                let token: Vec<u64> = text[lo..hi].bytes().map(u64::from).collect();
                ticks += 83 * (lo - cursor) + 75 + 3 + 86 * (hi - lo)
                    + if hi == lf { 7 } else { 78 };
                for extra in 0..=17 {
                    let mut vm = interpreter(&fs, ticks + extra);
                    vm.bytes = COMPILER.as_bytes();
                    let mut slots = [Word::default(); 64];
                    slots[0] = vm.allocate(text.as_bytes()).unwrap();
                    slots[3] = literal(2);
                    let caller = literal(42);
                    let mut stack = vec![caller];
                    let frame = ReplayFrame { pc: 17, depth: 2, base: 1 };
                    let err = vm.function(parse, &mut slots, frame, &mut stack).unwrap_err();
                    let pc = match extra {
                        0..=4 => 66 + extra,
                        5..=8 => 71,
                        9..=13 => 72,
                        14..=16 => 73,
                        _ => 74,
                    };
                    let pos = fs[fields].code[pc].pos;
                    assert_eq!(err, format!("fn {fields}, source byte {pos}: tick limit exceeded"),
                        "{text:?} at {lo}, {extra} ticks");
                    assert_eq!((vm.stats.ticks, vm.fuel), (ticks + extra, 0));
                    assert_eq!(slots[5].value, lf as u64);
                    assert_eq!(stack[0], caller);
                    let height = match extra {
                        0..=5 => 1 + extra,
                        6..=8 => 12 - extra,
                        9..=10 => 5,
                        11..=13 => 15 - extra,
                        14..=15 => 3,
                        _ => 18 - extra,
                    };
                    assert_eq!(stack.len(), height, "{lo}, {extra} ticks");
                    if (9..=10).contains(&extra) {
                        assert_eq!(stack[4].value, token.len() as u64);
                        assert!(stack[4].origin.is_some());
                    }
                    let mut expected = committed.clone();
                    // Four ticks at Slice copy the bytes but cannot return the handle.
                    if extra >= 13 { expected.push(token.clone()); }
                    if extra == 17 { expected[2].push(committed.len() as u64); }
                    assert_eq!(vm.heap.buffers(), expected, "{lo}, {extra} ticks");
                    let used = expected.iter().map(Vec::len).sum::<usize>();
                    assert_eq!(vm.heap.counters(), (used, used, used));
                }
                let handle = committed.len() as u64;
                committed.push(token);
                committed[2].push(handle);
                cursor = hi;
                ticks += 17 + 11;
            }
        }
    }

    #[test]
    fn front_fields_entry_keeps_stop_and_charges_each_argument_once() {
        use omega64lang_core::front_guard::check_fields;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let fields = front_id(&fs, "fn fields_of ");
        let line = front_id(&fs, "fn line_end ");
        let row = front_id(&fs, "fn parse_row ");
        let caller = Word { value: 8, origin: Some((2, 8)) };
        let start = Word { value: 0, origin: Some((3, 0)) };
        let src = Word { value: 1, origin: Some((0, 1)) };
        let run = |program: &[Function], bytes: &[u8], fuel: usize, stop: Word| {
            let mut vm = interpreter(program, fuel);
            vm.bytes = bytes;
            let input: &[u8] = if stop.value == 0 { b"\n" } else { b"x\n" };
            assert_eq!(vm.allocate(input).unwrap().value, src.value);
            let mut slots = [Word::default(); 64];
            slots[0] = src;
            slots[3] = start;
            slots[5] = literal(42);
            let mut expected = slots;
            if fuel > 0 { expected[5] = stop; }
            let mut stack = vec![caller, stop];
            let frame = ReplayFrame { pc: 20, depth: 2, base: 1 };
            let err = vm.function(parse, &mut slots, frame, &mut stack).unwrap_err();
            let (id, pc, suffix) = match fuel {
                0..=4 => (parse, 20 + fuel, ""),
                5..=8 => (parse, 25, " while entering function"),
                _ => (fields, 0, ""),
            };
            let pos = fs[id].code[pc].pos;
            assert_eq!(err, format!("fn {id}, source byte {pos}: tick limit exceeded{suffix}"));
            assert_eq!((vm.stats.ticks, vm.fuel), (fuel, 0));
            assert_eq!(slots, expected);
            stack
        };
        let stop = Word { value: 0, origin: Some((5, 0)) };
        let at = |fuel| run(&fs, COMPILER.as_bytes(), fuel, stop);
        assert_eq!(at(0), [caller, stop]);
        let args = [caller, src, start, stop, literal(1)];
        for n in 0..4 {
            assert_eq!(at(1 + n), args[..=n]);
            assert_eq!(at(9 - n), args[..=n]);
        }
        assert_eq!(at(5), args);

        // Same empty line, values and diagnostic location. Only the third argument's origin changes.
        let text = COMPILER.replacen("src i stop 1 fields_of", "src i i    1 fields_of", 1);
        let changed = source::parse(text.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&changed, &PRIMITIVES).unwrap();
        assert!(!check_fields(&changed, parse, line, fields, row));
        let wrong = run(&changed, text.as_bytes(), 5, stop);
        assert_eq!(wrong, [caller, src, start, start, literal(1)]);
        let end = literal(1);
        assert_eq!(run(&fs, COMPILER.as_bytes(), 5, end), [caller, src, start, end, literal(1)]);
        assert_eq!(run(&changed, text.as_bytes(), 5, end), wrong);
    }

    #[test]
    fn front_table_branch_charges_the_condition_once_and_keeps_the_caller() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let fields = front_id(&fs, "fn fields_of ");
        let code = &fs[parse].code;
        for (text, n) in [(" \t\r", 0), (" #skip", 0), ("plus#tail", 1),
            ("plus 12 3 0", 4), ("x 1 2 3 4 extra", 5)] {
            let mut vm = interpreter(&fs, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let src = vm.allocate(text.as_bytes()).unwrap();
            let caller = Word { value: n, origin: Some((3, 7)) };
            let mut stack = vec![caller, src, literal(0), literal(text.len() as u64), literal(1)];
            vm.call(parse, fields, ROOT_FRAME, &mut stack, |e| e).unwrap();
            let table = stack[1];
            let frame = ReplayFrame { pc: 26, depth: 2, base: 1 };
            let mut fail_at = |fuel, pc: usize| {
                let mut slots = [Word::default(); 64];
                slots[0] = src;
                let mut data = stack.clone();
                let before = vm.stats.ticks;
                vm.fuel = fuel;
                let err = vm.function(parse, &mut slots, frame, &mut data).unwrap_err();
                assert_eq!(err, format!("fn {parse}, source byte {}: tick limit exceeded", code[pc].pos));
                assert_eq!((vm.stats.ticks - before, vm.fuel), (fuel, 0));
                assert_eq!(slots[6], if fuel == 0 { Word::default() } else { table });
                data
            };
            assert_eq!(fail_at(0, 26), [caller, table]);
            assert_eq!(fail_at(1, 27), [caller]);
            assert_eq!(fail_at(2, 28), [caller, table]);
            assert_eq!(fail_at(3, 28), [caller, table]);
            assert_eq!(fail_at(4, 28), [caller]);
            let mut at_if = fail_at(5, 29);
            assert_eq!(at_if, [caller, literal(n)], "{text:?}");
            assert_eq!(fail_at(6, if n == 0 { 38 } else { 30 }), [caller]);

            let mut failed = ReplayFrame { pc: 29, ..frame };
            let mut left = 1;
            let mut trace = Trace::new();
            trace.row(22, [literal(0); 3], 1);
            for _ in 1..omega64lang_core::audit_rules::K5_ROWS - 2 {
                trace.numeric(0, literal(0), literal(0)).unwrap();
            }
            let result = trace.dispatch(&mut at_if, &mut failed, code.len(), &mut left, code[29].kind);
            assert_eq!(result.err().as_deref(), Some("scalar segment 1: Rule(0)"));
            assert_eq!((failed.pc, left), (29, 0));
            assert_eq!(at_if, [caller]);

            // The host sees the same first fault at the actual source byte.
            // The rejected segment can be inspected again without losing prior outputs.
            vm.trace = trace;
            vm.files.rust = Some(b"prior".to_vec());
            vm.files.nodes = Some(vec![]);
            let before = (vm.stats.ticks, vm.stats.instructions);
            vm.fuel = 1;
            at_if.push(literal(n));
            let mut slots = [Word::default(); 64];
            slots[0] = src;
            slots[6] = table;
            let err = vm.function(parse, &mut slots, failed, &mut at_if).unwrap_err();
            assert_eq!(err, format!("fn {parse}, source byte {}: scalar segment 1: Rule(0)", code[29].pos));
            assert_eq!((vm.stats.ticks - before.0, vm.stats.instructions - before.1, vm.fuel), (1, 1, 0));
            assert_eq!(at_if, [caller]);
            assert_eq!(vm.files.rust.as_deref(), Some(b"prior".as_slice()));
            assert_eq!(vm.files.nodes, Some(vec![]));
            assert_eq!(vm.trace.finish().unwrap_err(), "scalar segment 1: Rule(0)");
        }
    }

    #[test]
    fn front_scanners_reject_wrong_fields_even_with_the_same_first_error() {
        use omega64lang_core::front_guard::check_fields;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let fields = front_id(&fs, "fn fields_of ");
        let line = front_id(&fs, "fn line_end ");
        let row = front_id(&fs, "fn parse_row ");
        assert!(check_fields(&fs, parse, line, fields, row));
        for (from, to) in [
            ("i src len eq if break end src i get 10 eq", "i src len eq if break end src i get 13 eq"),
            ("src i stop 1 fields_of", "src i stop 0 fields_of"),
            ("x 32 eq x 9 eq or", "x 32 eq x 8 eq or"),
            ("b 35 eq comments meet or", "b 256 eq comments meet or"),
            ("fields src start i start minus slice", "fields src 0 i start minus slice"),
            ("fields src start i start minus slice", "fields src start i i minus slice"),
            ("fields src start i start minus slice", "src src start i start minus slice"),
            ("fields len 5 eq", "fields len 6 eq"),
            ("fields rows names index line parse_row", "rows fields names index line parse_row"),
        ] {
            assert_eq!(COMPILER.matches(from).count(), 1, "{from}");
            let text = COMPILER.replacen(from, to, 1);
            let changed = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&changed, &PRIMITIVES).unwrap();
            assert!(!check_fields(&changed, parse, line, fields, row), "{to}");
        }
    }

    #[test]
    fn front_resolution_rejects_misbound_rows_and_flags() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let caller = front_id(&fs, "fn parse_row ");
        let width = front_id(&fs, "fn width ");
        let accepts = front_id(&fs, "fn accepts ");
        let neg = front_id(&fs, "fn not ");
        let number = front_id(&fs, "fn number ");
        for (from, to) in [
            ("raw at 11 div lt", "raw at 10 div lt"),
            ("raw 11 times >source_at", "raw 10 times >source_at"),
            ("source_at 8 plus get >v", "source_at 9 plus get >v"),
            ("source_at 9 plus get >view", "source_at 8 plus get >view"),
            ("source_at 9 plus get >view", "source_at 9 raw 2719 eq minus plus get >view"),
            ("refs 1 k shl or >refs", "refs 2 k shl or >refs"),
        ] {
            let changed = COMPILER.replacen(from, to, 1);
            let candidate = source::parse(changed.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&candidate, &PRIMITIVES).unwrap();
            let site = |id| candidate[caller].code.iter()
                .position(|ins| ins.kind == Kind::Call(id)).unwrap();
            let w = site(width) - 1;
            let start = site(accepts) - 5;
            assert!(omega64lang_core::front_guard::check_call(
                &candidate, caller, width, accepts, neg, w, start, 22, 0, true,
            ), "{to}");
            assert!(!omega64lang_core::front_guard::check_resolution(
                &candidate, caller, width, accepts, neg, number, w, start,
            ), "{to}");
        }
    }

    #[test]
    fn front_number_reads_the_current_byte_and_returns_the_accumulator() {
        use omega64lang_core::front_guard::check_number_read;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let number = front_id(&fs, "fn number ");
        let neg = front_id(&fs, "fn not ");
        let digit = front_id(&fs, "fn digit ");
        let between = front_id(&fs, "fn between ");
        for b in 0..=255u8 {
            let expected = match b { b'A' => Some(2), b'a' => Some(3), _ => None };
            let mut vm = if expected.is_some() { traced_interpreter(&fs, TICK_LIMIT) }
                else { interpreter(&fs, TICK_LIMIT) };
            vm.bytes = COMPILER.as_bytes();
            let mut stack = vec![literal(u64::from(b))];
            vm.call(number, digit, ROOT_FRAME, &mut stack, |e| e).unwrap();
            assert_eq!(stack.len(), 1);
            let want = char::from(b).to_digit(16).unwrap_or(16);
            assert_eq!(stack[0].value, u64::from(want), "byte {b}");
            if let Some(count) = expected {
                let trace = vm.stats.selector.unwrap();
                let ranges = trace.steps.iter().filter(|s| s.id == between && s.frame.pc == 0).count();
                assert_eq!(ranges, count);
                eprintln!("byte={b} ranges={ranges} digit={want}");
            }
        }
        for (from, to) in [
            ("b 97 102 between", "b 97 101 between"),
            ("b 48 57 between", "b 48 58 between"),
            ("i token len lt not if err fail", "i token len eq not if err fail"),
            ("i token len eq if break", "i token len lt if break"),
            ("token i get digit", "token 0 get digit"),
            ("d base lt not", "d 16 lt not"),
            ("d base lt not", "d base 1 plus lt not"),
            ("d base lt not if err fail", "d base lt not if token fail"),
            ("d minus base div n lt", "d minus base div n eq"),
            ("n base times d plus", "n base plus d plus"),
            ("n base times d plus >n", "n base times d plus >d"),
            ("i 1 plus >i\n  end n\n;", "i 2 plus >i\n  end n\n;"),
            ("i 1 plus >i\n  end n\n;", "i 1 plus >i\n  end d\n;"),
        ] {
            let text = COMPILER.replacen(from, to, 1);
            let candidate = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&candidate, &PRIMITIVES).unwrap();
            assert!(!check_number_read(&candidate, number, neg), "{to}");
        }
    }

    #[test]
    fn front_number_prefix_rejects_wrong_arguments_and_short_reads() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let caller = front_id(&fs, "fn parse_row ");
        let neg = front_id(&fs, "fn not ");
        let number = front_id(&fs, "fn number ");
        let pc = fs[caller].code.iter().position(|ins| ins.kind == Kind::Call(number)).unwrap();
        assert!(omega64lang_core::front_guard::check_prefix(&fs, caller, neg, number, pc));
        for (from, to) in [
            ("fields operand get >token", "fields k get >token"),
            ("token 0 get 36 eq", "token 0 get 37 eq"),
            ("token len 2 lt not", "token len 1 lt not"),
            ("token 1 get 120 eq", "token 0 get 120 eq"),
            ("2 >start 16 >radix", "2 >start 10 >radix"),
            ("token start radix err number", "token start radix line number"),
        ] {
            let changed = COMPILER.replacen(from, to, 1);
            let candidate = source::parse(changed.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&candidate, &PRIMITIVES).unwrap();
            assert_eq!(candidate[caller].code[pc].kind, Kind::Call(number));
            assert!(!omega64lang_core::front_guard::check_prefix(
                &candidate, caller, neg, number, pc,
            ), "{to}");
        }
    }

    #[test]
    fn front_writes_check_every_branch_and_called_helper() {
        use omega64lang_core::front_guard::Writers;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let writers = Writers {
            row: front_id(&fs, "fn parse_row "),
            layout: front_id(&fs, "fn layout "),
            message: front_id(&fs, "fn on_line "),
        };
        assert!(writers.check(&fs));
        for (before, after) in [
            ("op not if `unknown operation`", "op not if fields 0 fields 0 get put `unknown operation`"),
            ("buf >views", "fields >views"),
            ("err line on_line drop", "fields line on_line drop"),
            ("msg line num msg", "line msg num msg"),
            ("err k 1 plus num", "views k 1 plus num"),
            ("d base lt not if err fail", "d base lt not if token 0 cut err fail"),
            ("rows raw push", "fields raw push"),
            ("rows op x y z eval push", "fields op x y z eval push"),
        ] {
            let changed = COMPILER.replacen(before, after, 1);
            let fs = source::parse(changed.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            assert!(!writers.check(&fs), "{after}");
        }
    }

    #[test]
    fn front_field_guard_tracks_destinations_across_calls() {
        use omega64lang_core::front_guard::check_destination;
        for (op, take) in [(15, 3), (16, 2), (17, 2), (18, 2), (21, 2)] {
            for dst in [4, 5, 6, 7] {
                let mut stack = vec![literal(5); take + 1];
                stack[1] = literal(dst);
                assert_eq!(check_destination(Kind::Op(op), &stack, 1, 5, 7), dst == 4 || dst == 7);
                assert!(check_destination(Kind::Op(op), &stack, 2, 5, 7));
            }
        }
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let row = front_id(&fs, "fn parse_row ");
        let names = front_id(&fs, "fn op_names ");
        for (from, to, op) in [
            ("rows op push", "fields 2 get 0 fields 2 get 0 get put rows op push", 15),
            ("err operand num", "fields 2 get operand num", 21),
            ("err line on_line drop", "fields line on_line drop", 17),
        ] {
            let changed = COMPILER.replacen(from, to, 1);
            let fs = source::parse(changed.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            let mut vm = interpreter(&fs, TICK_LIMIT);
            vm.bytes = changed.as_bytes();
            vm.stats.watch_row = Some(row);
            let mut stack = vec![vm.allocate(b"plus 12 3 0").unwrap()];
            let caller = fs.len()-1;
            vm.call(caller, names, ROOT_FRAME, &mut stack, |e| e).unwrap();
            let err = vm.call(caller, parse, ROOT_FRAME, &mut stack, |e| e).unwrap_err();
            assert!(err.contains("write to fields") && err.ends_with(&format!("by Op({op})")), "{err}");
            assert_eq!(vm.stats.fields, None);
        }
    }

    #[test]
    fn front_row_preserves_the_table_and_all_operand_bytes() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let row = front_id(&fs, "fn parse_row ");
        let fields = front_id(&fs, "fn fields_of ");
        let names = front_id(&fs, "fn op_names ");
        let index = front_id(&fs, "fn operation_index ");
        for (text, fuel, error) in [
            ("plus 12 3 0", TICK_LIMIT, None),
            ("plus 12 3 0", 300, Some("tick limit exceeded")),
            ("plus 12 $0 0", TICK_LIMIT, Some("invalid operand 2 on line 1")),
            ("plus 12 3 1", TICK_LIMIT, Some("invalid operand 3 on line 1")),
            ("plus 12 3 0 9", TICK_LIMIT, Some("extra operand 4 on line 1")),
        ] {
            let mut vm = interpreter(&fs, TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let src = vm.allocate(text.as_bytes()).unwrap();
            let caller = fs.len() - 1;
            let mut stack = Vec::new();
            vm.call(caller, names, ROOT_FRAME, &mut stack, |e| e).unwrap();
            let names = stack.pop().unwrap();
            let rows = vm.allocate(&[]).unwrap();
            vm.call(parse, index, ROOT_FRAME, &mut stack, |e| e).unwrap();
            let index = stack.pop().unwrap();
            let first = vm.heap.buffers().len();
            stack.extend([src, literal(0), literal(text.len() as u64), literal(1)]);
            vm.call(parse, fields, ROOT_FRAME, &mut stack, |e| e).unwrap();
            assert_eq!(stack[0].value as usize, first);
            let after = vm.heap.buffers().len();
            let original = vm.heap.buffers()[first..after].to_vec();
            let saved = [Word { value: 7, origin: Some((1, 0)) }, Word { value: 7, origin: Some((1, 1)) }];
            stack.splice(..0, saved);
            stack.extend([rows, names, index, literal(1)]);
            vm.fuel = fuel;
            vm.stats.watch_row = Some(row);
            let result = vm.call(parse, row, ROOT_FRAME, &mut stack, |e| e);
            assert_eq!(vm.stats.watched_rows, 1);
            assert_eq!(vm.stats.fields, None);
            assert_eq!(vm.heap.buffers()[first..after], original, "{text}");
            assert_eq!(stack.get(..saved.len()), Some(saved.as_slice()), "{text}");
            if let Some(expected) = error {
                let reason = result.unwrap_err();
                assert!(reason.ends_with(expected), "{text}: {reason}");
                if fuel < TICK_LIMIT {
                    assert_eq!(vm.fuel, 0);
                    assert_eq!(vm.heap.buffers()[rows.value as usize], [22, 0]);
                }
            } else {
                result.unwrap();
                assert_eq!(&stack[saved.len()..], &[literal(0)]);
                assert_eq!(vm.heap.buffers()[rows.value as usize],
                    [22, 0, 12, 3, 0, 12, 3, 0, 15, 0, 1]);
            }
        }
    }

    // Only source bytes and the actual VM buffer enter this check.
    fn bound_parse(src: &[u8], rows: &[u64]) -> bool {
        omega64lang_core::business_input::bind_parsed_rows(src, rows).is_some()
    }

    // Capture directly at dispatch, before any load in the write block.
    // Count actual edits, not just matching PCs or changes in the heap.
    fn visits_match(stats: &Stats, cells: &[u64]) -> bool {
        let Some(table) = stats.parse_table else { return false; };
        if cells.is_empty() || cells.len()%11 != 0 || stats.parse_args.len() != cells.len()/11
            || stats.parse_visits.len() != 5*(cells.len()/11) {
            return false;
        }
        for (i, (group, row)) in stats.parse_visits.chunks_exact(5).zip(cells.chunks_exact(11)).enumerate() {
            let start = 12*i;
            let at = 11*i;
            let args = &stats.parse_args[i];
            if args.table != table || args.line != row[10] || args.words != at || args.edits != start {
                return false;
            }
            let head = &group[0];
            let tail = &group[4];
            for (j, &(pc, edits)) in [(30,0), (154,2), (154,3), (154,4), (228,5)].iter().enumerate() {
                let v = &group[j];
                if v.pc != pc || v.edits != start+edits || v.slots[1] != table || v.height != 0
                    || v.depth != args.depth+1 || v.slots[4] != args.line || v.slots[5] != at as u64 {
                    return false;
                }
            }
            for k in 0..3 {
                let operand = &group[k+1];
                if operand.slots[9] != k as u64 || operand.slots[16] != row[k+2] { return false; }
            }
            let s = &tail.slots;
            if head.slots[6] != row[0] || s[8] != row[1] ||
                s[6] != row[0] || s[21..24] != row[5..8] || s[19] != row[9] {
                return false;
            }
        }
        stats.parse_edits.len() == 12*(cells.len()/11)
    }

    // Verify the caller and callee separately. A program under test
    // may compute the right numbers even when a source is wrong.
    fn parse_outcome(compiler:&str,src:&[u8]) -> (Result<()>,Vec<u64>,Stats,bool,bool) {
        use omega64lang_core::front_guard::{check_fields,check_parse_writes};
        let fs = source::parse(compiler.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
        let id = |prefix: &str| fs.iter().position(|f| compiler[f.pos..].starts_with(prefix)).unwrap();
        let row = id("fn parse_row ");
        let parse = id("fn parse ");
        let mut vm = interpreter(&fs,TICK_LIMIT);
        vm.bytes = compiler.as_bytes();
        vm.stats.watch_row = Some(row);
        vm.stats.watch_parse = Some(parse);
        let caller = fs.len()-1;
        let mut stack = vec![vm.allocate(src).unwrap()];
        vm.call(caller,id("fn op_names "),ROOT_FRAME,&mut stack,|e| e).unwrap();
        let table = vm.heap.buffers().len();
        vm.stats.parse_table = Some(table as u64);
        let result = vm.call(caller,parse,ROOT_FRAME,&mut stack,|e| e);
        if result.is_ok() {
            assert_eq!(stack.len(),1);
            assert_eq!(stack[0].value,table as u64);
        }
        let cells = vm.heap.buffers()[table].clone();
        let args = check_fields(&fs,parse,id("fn line_end "),id("fn fields_of "),row);
        (result,cells,vm.stats,args,check_parse_writes(&fs,row))
    }

    fn run_parse_trace(compiler:&str,src:&[u8]) -> (Vec<u64>,Stats,bool,bool) {
        let (result,cells,stats,args,writes) = parse_outcome(compiler,src);
        result.unwrap();
        assert!(omega64lang_core::front_guard::check_parse_edits(&stats.parse_edits,&cells));
        (cells,stats,args,writes)
    }

    fn observe_parse(compiler:&str,src:&[u8]) -> (Vec<u64>,Stats,bool,bool) {
        let result = run_parse_trace(compiler,src);
        assert!(bound_parse(src,&result.0));
        result
    }

    fn check_name_table(vm: &Interpreter<'_>, table: u64, expected: &[&str]) {
        let names = &vm.heap.buffers()[table as usize];
        assert_eq!(names.len(), expected.len());
        for (i, &handle) in names.iter().enumerate() {
            assert_eq!(handle, table + 1 + i as u64);
            assert_eq!(vm.bytes(handle).unwrap(), expected[i].as_bytes(), "name {i}, handle {handle}");
        }
    }

    fn ordinary_pause(fs: &[Function], fuel: usize, index: usize, id: usize, pc: usize)
        -> (Interpreter<'_>, Vec<Word>)
    {
        let (vm, stack, err) = ordinary_render(traced_interpreter(fs, fuel), COMPILER, PAIR_SOURCE);
        let why = if (id == fs.len()-1 && pc == 22)
            || (id == front_id(fs, "fn render ") && matches!(pc, 2 | 8 | 15 | 19)) {
            "tick limit exceeded while entering function"
        } else { "tick limit exceeded" };
        assert_eq!(err, format!("fn {id}, source byte {}: {why}", fs[id].code[pc].pos));
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        assert_eq!((vm.stats.ticks, vm.fuel, steps.len()), (fuel, 0, index+1));
        let last = &steps[index];
        assert_eq!((last.id, last.frame.pc), (id, pc));
        assert!(last.after.is_none() && vm.files.rust.is_none() && vm.files.nodes.is_none());
        eprintln!("ticks={fuel}, step={index}, PC={pc}, stack={stack:?}, buffers={}, parse={:?}, {err}",
            vm.heap.buffers().len(), vm.stats.parse_start);
        (vm, stack)
    }

    fn ordinary_parse_return() -> (Vec<u64>, usize, usize) {
        // The standalone observation runs op_names (103 visits) and parse.
        let (rows, body, _, _) = observe_parse(COMPILER, PAIR_SOURCE);
        let returned = 197 + body.ticks - body.parse_start.unwrap().0;
        let resume = 119 + body.instructions as usize - 103;
        (rows, returned, resume)
    }

    // vm_project gives depth = root depth + caller count. A nested return
    // can lower depth while still staying inside the selected frame.
    fn first_shallower(steps: &[SelectorStep], start: usize) -> Option<usize> {
        let depth = steps[start].frame.depth;
        (start+1..steps.len()).find(|&i| steps[i].frame.depth < depth)
    }

    #[test]
    fn ordinary_launch_tracks_the_nested_name_table_return() {
        use omega64lang_core::business_input::NAMES;
        use omega64lang_core::control::Local;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let main = fs.len()-1;
        let names = front_id(&fs, "fn op_names ");
        let render = front_id(&fs, "fn render ");
        let parse = front_id(&fs, "fn parse ");
        let pause = |fuel, index, id, pc| ordinary_pause(&fs, fuel, index, id, pc);
        // The two host reads yield plain mode words. The two false comparisons
        // carry numerical provenance and are consumed by different branches.
        for (fuel, index, pc, origin, rows, edges) in [
            (2, 1, 1, None, 0, 0), (7, 3, 3, Some((0, 4)), 5, 5),
            (10, 5, 9, None, 8, 9), (15, 7, 11, Some((0, 12)), 13, 14),
        ] {
            // With one tick missing eq has already recorded five rows.
            // The push and fallthrough still have no successful successor.
            let (stopped, stack) = pause(fuel-1, index-1, main, pc-1);
            assert!(stack.is_empty());
            let failed = &stopped.stats.selector.as_ref().unwrap().steps[index-1];
            let partial = stopped.trace.finish().unwrap();
            assert_eq!((partial.rows, partial.edges), (rows, edges));
            let (vm, stack) = pause(fuel, index, main, pc);
            assert_eq!(stack, [Word { value: 0, origin }]);
            let from = &vm.stats.selector.as_ref().unwrap().steps[index-1];
            assert_eq!((from.id, from.frame, from.ticks), (main, failed.frame, failed.ticks));
            let (op, cost) = if origin.is_none() { (27, 2) } else { (10, 4) };
            assert_eq!(fs[main].code[pc-1].kind, Kind::Op(op));
            let after = from.after.unwrap();
            assert_eq!((from.ticks, after.ticks, after.next, after.end), (fuel-cost, fuel, Some(pc), index));
            let complete = vm.trace.finish().unwrap();
            assert_eq!((complete.rows, complete.edges), (rows, edges));
            eprintln!("op={op}, PC={}→{pc}, ticks={fuel}, rows={rows}, edges={edges}", pc-1);
        }
        let args = [literal(1), literal(6), literal(7), literal(41)];
        let inputs = [literal(1), literal(7)];
        for (fuel, index, id, pc, expected, buffers) in [
            (18, 11, names, 0, &args[..2], 7), (20, 12, names, 1, &args[..3], 8),
            (186, 112, names, 101, &args[..2], 41), (187, 114, main, 21, &args[..3], 41),
            (188, 114, main, 21, &args[..3], 42), (189, 115, main, 22, &args[..], 42),
            (190, 115, main, 22, &args[..3], 42), (191, 115, main, 22, &args[..2], 42),
            (192, 115, main, 22, &args[..1], 42), (193, 116, render, 0, &[], 42),
            (194, 117, render, 1, &inputs[..1], 42), (195, 118, render, 2, &inputs[..], 42),
            (196, 118, render, 2, &inputs[..1], 42), (197, 119, parse, 0, &[], 42),
            // buf allocates before charging the push of its handle.
            (198, 119, parse, 0, &[], 43), (199, 120, parse, 1, &[literal(42)], 43),
        ] {
            let (vm, stack) = pause(fuel, index, id, pc);
            assert_eq!(stack, expected);
            let heap = vm.heap.buffers();
            assert_eq!(heap.len(), buffers);
            assert_eq!(vm.bytes(6).unwrap(), b"program");
            if buffers >= 41 { check_name_table(&vm, 7, &NAMES); }
            assert!(heap.iter().skip(41).all(Vec::is_empty));
            assert_eq!(vm.stats.parse_start, (fuel >= 197).then_some((197, inputs[0], inputs[1])));
            if fuel >= 193 {
                let last = &vm.stats.selector.as_ref().unwrap().steps[index];
                let (start, depth) = if id == render { (116, 2) } else { (119, 3) };
                assert_eq!((last.frame_start, last.frame.depth, last.frame.base), (start, depth, 0));
                // At 196 the first argument pop succeeded. At 198 the allocation succeeded.
                assert_eq!(last.ticks, fuel - usize::from(matches!(fuel, 196 | 198)));
                assert_eq!(last.stack_len, stack.len() + usize::from(fuel == 196));
                assert!(heap[0].is_empty());
                assert_eq!(vm.bytes(1).unwrap(), PAIR_SOURCE);
                assert_eq!(vm.bytes(2).unwrap(), [b' '; 25993]);
                assert!(heap[3..6].iter().all(Vec::is_empty));
            }
            if fuel == 189 {
                // Main's visits 11 and 12 follow 103 nested instruction visits.
                let steps = &vm.stats.selector.as_ref().unwrap().steps;
                let call = &steps[10];
                assert_eq!((call.id, call.frame.pc, call.ticks, call.stack_len), (main, 20, 18, 2));
                let child = ReplayFrame { pc: 0, depth: 2, base: 2 };
                assert_eq!(checked_selector_frame(&fs, steps, 11, names, child, 18), Ok((114, 187)));
                let finish = &steps[113];
                assert_eq!((finish.id, finish.frame.pc, finish.ticks, finish.stack_len), (names, 102, 187, 3));
                let after = call.after.unwrap();
                assert_eq!((after.end, after.next, after.ticks), (114, Some(21), 187));
                assert_eq!(steps[114].frame, ReplayFrame { pc: 21, ..ROOT_FRAME });
            }
        }

        // The first Finish inside parse returns the index, not the row table.
        let (vm, stack) = pause(201, 124, parse, 3);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let first = &steps[123];
        assert_eq!((first.id, first.frame.depth, first.frame.pc),
            (front_id(&fs, "fn operation_index "), 4, 1));
        assert_eq!(fs[first.id].code[1].kind, Kind::Finish);
        assert_eq!((first.after.unwrap().next, steps[124].frame_start), (None, 119));
        assert_eq!(first_shallower(steps, 120), None);
        assert!(steps[118].after.is_none() && vm.heap.buffers()[42].is_empty());
        assert_eq!(stack, [literal(43)]);

        let (rows, returned, resume) = ordinary_parse_return();
        let child = ReplayFrame { pc: 0, depth: 3, base: 0 };
        for (fuel, index, id, pc) in [
            (returned-1, resume-2, parse, 50), (returned, resume, render, 3),
            (returned+1, resume+1, render, 4),
        ] {
            let (vm, stack) = pause(fuel, index, id, pc);
            assert_eq!(vm.heap.buffers()[42], rows);
            let steps = &vm.stats.selector.as_ref().unwrap().steps;
            let read = &steps[resume-2];
            assert_eq!((read.id, read.frame.pc, read.ticks), (parse, 50, returned-1));
            assert_eq!(fs[parse].code[50].kind, Kind::Local(Local::Get(2)));
            if fuel < returned {
                assert!(steps[118].after.is_none() && stack.is_empty());
                continue;
            }
            assert_eq!(checked_selector_frame(&fs, steps, 119, parse, child, 197),
                Ok((resume, returned)));
            let finish = &steps[resume-1];
            assert_eq!((finish.id, finish.frame.pc, finish.ticks), (parse, 51, returned));
            assert_eq!(fs[parse].code[51].kind, Kind::Finish);
            let after = steps[118].after.unwrap();
            assert_eq!((after.end, after.next, after.ticks), (resume, Some(3), returned));
            let store = &steps[resume];
            assert_eq!((store.id, store.frame_start, store.frame.depth, store.frame.pc), (render, 116, 2, 3));
            assert_eq!((store.ticks, store.stack_len), (returned, 1));
            assert_eq!(fs[render].code[3].kind, Kind::Local(Local::Set(4)));
            if pc == 3 {
                assert_eq!(stack, [literal(42)]);
            } else {
                let done = store.after.unwrap();
                assert_eq!((done.next, done.end, done.ticks), (Some(4), index, returned+1));
                assert_eq!((steps[index].frame_start, steps[index].frame.depth), (116, 2));
                assert!(stack.is_empty());
            }
        }
    }

    #[test]
    fn ordinary_render_distinguishes_the_two_not_returns_before_machine() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let not = front_id(&fs, "fn not ");
        let machine = front_id(&fs, "fn machine ");
        let (rows, returned, resume) = ordinary_parse_return();
        let (t, i) = (returned+1, resume+1); // render PC4
        let pause = |ticks, step, pc| ordinary_pause(&fs, t+ticks, i+step, render, pc).1;
        assert_eq!(pause(5, 3, 7), [literal(25993); 2]);
        let equal = pause(9, 4, 8);
        assert_eq!(equal.len(), 1);
        assert!(equal[0].value == 1 && equal[0].origin.is_some());
        let genesis = pause(16, 9, 9);
        assert_eq!(pause(21, 12, 15), [literal(0)]); // empty runtime
        let runtime = pause(28, 17, 16);
        assert_eq!((genesis.len(), runtime.len()), (1, 1));
        assert_eq!((genesis[0].value, runtime[0].value), (0, 1));
        assert!(genesis[0].origin.is_some() && runtime[0].origin.is_some());
        assert_ne!(genesis[0].origin, runtime[0].origin);

        // Loading both arguments and popping each of them costs one tick per word.
        assert_eq!(pause(30, 19, 18), [literal(41)]);
        let mut args = pause(31, 20, 19);
        assert_eq!(args, [literal(41), literal(1)]);
        assert_eq!(pause(32, 20, 19), [literal(41)]);
        let (vm, stack) = ordinary_pause(&fs, t+33, i+21, machine, 0);
        assert!(stack.is_empty() && vm.heap.buffers()[41].is_empty());
        assert_eq!(vm.heap.buffers()[42], rows);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let child = ReplayFrame { pc: 0, depth: 3, base: 0 };
        for (offset, pc, start, next) in [(4, 8, 9, 13), (12, 15, 21, 17)] {
            let call = &steps[i+offset];
            let branch = i+offset+5;
            assert_eq!((call.id, call.frame.pc, call.ticks), (render, pc, t+start));
            assert_eq!(checked_selector_frame(&fs, steps, i+offset+1, not, child, t+start+1),
                Ok((branch, t+start+7)));
            let done = call.after.unwrap();
            assert_eq!((done.end, done.next, done.ticks), (branch, Some(pc+1), t+start+7));
            let test = &steps[branch];
            assert_eq!((test.id, test.frame_start, test.frame.pc), (render, 116, pc+1));
            assert_eq!(test.after.unwrap().next, Some(next));
            assert_eq!((steps[branch+1].frame.pc, steps[branch+1].ticks), (next, t+start+8));
        }
        // Inspect private callee slots by applying enter_function to the observed stack.
        let call = &steps[i+20];
        assert_eq!((call.id, call.frame_start, call.frame.pc, call.stack_len), (render, 116, 19, 2));
        assert_eq!((call.ticks, steps[i+21].ticks), (t+31, t+33));
        let mut slots = [Word::default(); 64];
        let mut fuel = 2;
        let entry = enter_function(&fs, render, machine, call.frame, &mut args, &mut slots, &mut fuel);
        assert_eq!(entry, Some(Ok(child)));
        assert_eq!((steps[i+21].frame, steps[i+21].frame_start), (child, i+21));
        assert_eq!(slots[..2], [literal(41), literal(1)]);
        assert!(args.is_empty() && fuel == 0);
    }

    #[test]
    fn ordinary_machine_resumes_render_only_after_its_helpers_return() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let machine = front_id(&fs, "fn machine ");
        let arithmetic = front_id(&fs, "fn arithmetic ");
        let (rows, returned, resume) = ordinary_parse_return();
        let (at, call) = (returned+32, resume+21); // render PC19
        let (prior, args) = ordinary_pause(&fs, at, call, render, 19);
        assert_eq!(args, [literal(41), literal(1)]);
        assert_eq!(prior.heap.buffers()[42], rows);
        let done = at + MACHINE_TICKS;
        let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
        // Release this trace before the later PC31 observation.
        let (vm, stack, err) = ordinary_render(traced_interpreter(&fs, done), COMPILER, PAIR_SOURCE);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let child = ReplayFrame { pc: 0, depth: 3, base: 0 };
        let outer = first_shallower(steps, call+1).unwrap();
        let caller = &steps[call];
        assert_eq!((caller.id, caller.frame.pc, caller.stack_len, caller.ticks), (render, 19, 2, at));
        assert_eq!(checked_selector_frame(&fs, steps, call+1, machine, child, at+2), Ok((outer, done)));
        let first = (call+1..outer).find(|&i| {
            let s = &steps[i];
            fs[s.id].code[s.frame.pc].kind == Kind::Finish
        }).unwrap();
        // Both calls return zero. At the first Finish the runtime is still empty.
        assert_eq!(steps[first].id, front_id(&fs, "fn binding "));
        assert_eq!((steps[first+1].id, steps[first+1].frame.depth), (arithmetic, 4));
        let (short, early) = ordinary_pause(&fs, steps[first].ticks, first+1, arithmetic, 7);
        assert_eq!(early, [literal(0)]);
        assert!(short.heap.buffers()[41].is_empty());
        assert_eq!(short.heap.buffers()[42], rows);
        let partial = &short.stats.selector.as_ref().unwrap().steps;
        assert!(partial[call].after.is_none());
        assert_eq!(first_shallower(partial, call+1), None);
        let end = caller.after.unwrap();
        assert_eq!((end.end, end.next, end.ticks), (outer, Some(20), done));
        let last = &steps[outer-1];
        assert_eq!((last.id, last.frame_start, last.ticks), (machine, call+1, done));
        assert_eq!(fs[machine].code[last.frame.pc].kind, Kind::Finish);
        let back = &steps[outer];
        assert_eq!((back.id, back.frame_start, back.frame), (render, 116, ReplayFrame { pc: 20, ..caller.frame }));
        assert_eq!((back.ticks, back.stack_len, steps.len()), (done, 1, outer+1));
        assert!(back.after.is_none());
        assert_eq!(stack, early);
        for (id, old) in prior.heap.buffers().iter().enumerate() {
            if id != 41 { assert_eq!(&vm.heap.buffers()[id], old); }
        }
        let check = |vm: &Interpreter<'_>, err: &str, ticks: usize, id: usize, pc: usize| {
            assert_eq!(err, format!("fn {id}, source byte {}: tick limit exceeded", fs[id].code[pc].pos));
            assert_eq!((vm.stats.ticks, vm.fuel), (ticks, 0));
            assert!(vm.files.rust.is_none() && vm.files.nodes.is_none());
            assert_eq!(vm.bytes(41).unwrap(), prefix.as_bytes());
            assert_eq!(vm.heap.buffers()[42], rows);
            eprintln!("ticks={ticks}, step={}, PC={pc}, runtime={} bytes, {err}",
                vm.stats.instructions-1, prefix.len());
        };
        check(&vm, &err, done, render, 20);
        let text = vm.heap.buffers().len();
        drop(vm);
        // The bytes are complete before machine pushes zero. Drop consumes two ticks.
        for (ticks, id, pc, index, height) in [
            (done-1, machine, 43, outer-2, 0), (done+1, render, 20, outer, 1),
            (done+2, render, 21, outer+1, 0),
        ] {
            let (vm, stack, err) = ordinary_render(interpreter(&fs, ticks), COMPILER, PAIR_SOURCE);
            check(&vm, &err, ticks, id, pc);
            assert_eq!(vm.stats.instructions as usize, index+1);
            assert_eq!(stack, early[..height]);
        }
        ordinary_render_copies_the_entry_only_after_the_newline(&fs, done, outer, text, &rows, &prefix);
    }

    // nl returns to output_line before output_line returns to render or rust_row.
    fn check_output_line_trace(
        fs: &[Function], steps: &[SelectorStep], call: usize, line_depth: usize, resume_pc: usize,
    ) {
        let line = front_id(fs, "fn output_line ");
        let nl = front_id(fs, "fn nl ");
        let ticks = steps[call].ticks;
        for (start, end, id, depth, enter, leave, pc) in [
            (6, 11, nl, line_depth+1, 9, 15, 5), (1, 14, line, line_depth, 2, 18, resume_pc),
        ] {
            let frame = ReplayFrame { pc: 0, depth, base: 0 };
            assert_eq!(checked_selector_frame(fs, steps, call+start, id, frame, ticks+enter),
                Ok((call+end, ticks+leave)));
            let after = steps[call+start-1].after.unwrap();
            assert_eq!((after.end, after.next, after.ticks), (call+end, Some(pc), ticks+leave));
        }
    }

    // Reuse the measured PC20 boundary after its trace has been released.
    fn ordinary_render_copies_the_entry_only_after_the_newline(
        fs: &[Function], done: usize, outer: usize, text: usize, rows: &[u64], prefix: &str,
    ) {
        let render = front_id(fs, "fn render ");
        let line = front_id(fs, "fn output_line ");
        let rust = text+1;
        let intro = format!("{prefix}fn main(){{\n");
        let (vm, stack) = ordinary_pause(fs, done+32, outer+24, render, 31);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let finish = &steps[outer-1];
        assert_eq!((finish.id, fs[finish.id].code[finish.frame.pc].kind, finish.ticks),
            (front_id(fs, "fn machine "), Kind::Finish, done));
        let resumed = steps[finish.frame_start-1].after.unwrap();
        assert_eq!((resumed.end, resumed.next, resumed.ticks), (outer, Some(20), done));
        for (offset, pc, ticks, height) in [
            (0,20,0,1), (1,21,2,0), (2,22,3,1), (3,23,4,2), (17,24,22,1),
            (18,25,24,0), (19,26,24,0), (20,27,26,1), (21,28,27,0),
            (22,29,28,1), (23,30,29,2), (24,31,32,0),
        ] {
            let s = &steps[outer+offset];
            assert_eq!((s.id, s.frame_start, s.frame.pc, s.ticks, s.stack_len),
                (render, 116, pc, done+ticks, height));
        }
        check_output_line_trace(fs, steps, outer+3, 3, 24);
        assert_eq!(vm.heap.buffers().len(), rust+1);
        assert_eq!(vm.heap.buffers()[42], rows);
        assert_eq!(vm.bytes(text as u64).unwrap(), b"fn main(){");
        assert_eq!(vm.bytes(41).unwrap(), intro.as_bytes());
        assert_eq!(vm.bytes(rust as u64).unwrap(), intro.as_bytes());
        assert!(stack.is_empty());
        eprintln!("runtime=41, text={text}, rust={rust}, copied={} bytes, rows={}", intro.len(), rows.len()/11);
        drop(vm);

        // Interrupt the same ordinary input before the LF, after both returns,
        // before allocation and one tick before the final cat completes.
        for (cost, index, id, pc, expected) in [
            (11, 7, line, 3, &[][..]), (19, 14, line, 5, &[literal(0)]),
            (22, 17, render, 24, &[literal(0)]), (24, 19, render, 26, &[]),
            (31, 23, render, 30, &[literal(rust as u64)]),
        ] {
            let (vm, stack, err) = ordinary_render(interpreter(fs, done+cost), COMPILER, PAIR_SOURCE);
            assert_eq!(err, format!("fn {id}, source byte {}: tick limit exceeded", fs[id].code[pc].pos));
            assert_eq!((vm.stats.ticks, vm.fuel, vm.stats.instructions as usize),
                (done+cost, 0, outer+index+1));
            assert!(vm.files.rust.is_none() && vm.files.nodes.is_none());
            assert_eq!(stack, expected);
            assert_eq!(vm.heap.buffers()[42], rows);
            assert_eq!(vm.heap.buffers().len(), rust+usize::from(cost > 24));
            if cost > 24 { assert!(vm.heap.buffers()[rust].is_empty()); }
            let runtime = vm.bytes(41).unwrap();
            let len = intro.len()-usize::from(cost == 11);
            assert_eq!(runtime, &intro.as_bytes()[..len]);
            eprintln!("ticks={}, step={}, PC={pc}, runtime={len}, stack={stack:?}, {err}", done+cost, outer+index);
        }
        ordinary_render_exits_only_after_break(fs, done+32, outer+24, rust, rows, &intro);
    }

    fn check_rust_row_visits(
        vm: &Interpreter<'_>, entry: usize, resume: usize, row: usize, args: &[Word],
    ) {
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let mut visits = vm.stats.rust_row_visits.iter().filter(|v| (entry..resume).contains(&v.step));
        let fields = &vm.heap.buffers()[args[3].value as usize][args[4].value as usize..];
        let mask = literal(fields[1]);
        assert_eq!(mask.value, row as u64); // Only the second row references v0.
        let mut take = |pc, elapsed, k, text: &str| {
            let v = visits.next().unwrap();
            let s = &steps[v.step];
            assert_eq!((s.frame_start, s.frame.pc, s.ticks), (entry, pc, steps[entry].ticks+elapsed));
            assert_eq!(&v.slots[..5], args);
            assert_eq!(v.slots[5], if pc < 6 { literal(0) } else { mask });
            assert_eq!((v.slots[6].value, v.slots[6].origin.is_some()), (k, k != 0));
            assert_eq!(v.body, text.as_bytes());
            v
        };
        let mut lines = PAIR_BODY.split_inclusive('\n');
        let mut text = lines.by_ref().take(row).collect::<String>();
        assert!(take(0, 0, 0, &text).stack.is_empty());
        let lookup = &take(4, 7, 0, &text).stack;
        assert_eq!(lookup[0], args[3]);
        assert_eq!((lookup[1].value, lookup[1].origin.is_some()), (args[4].value+1, true));
        assert_eq!(take(5, 11, 0, &text).stack, [mask]);
        assert!(take(6, 12, 0, &text).stack.is_empty());

        // Split off the three expected arguments from the fixed Rust output.
        let line = lines.next().unwrap().strip_suffix(");\n").unwrap();
        let parts = line.rsplitn(4, ',').collect::<Vec<_>>();
        text.push_str(parts[3]);
        let argument = front_id(vm.functions, "fn argument ");
        let mut head = take(32, 57, 0, &text);
        for k in 0..3 {
            let start = 57+68*k;
            assert!(head.stack.is_empty());
            text.push(',');
            let call = take(52, start+32, k as u64, &text);
            let raw = fields[2+k];
            assert_eq!(call.stack, [args[0], mask, head.slots[6], literal(raw)]);
            text.push_str(parts[2-k]);
            let back = take(53, start+59, k as u64, &text);
            assert_eq!(back.stack, [literal(0)]);
            let next = take(32, start+68, k as u64+1, &text);
            assert_eq!(head.step, entry+32+40*k);
            assert_eq!((call.step, back.step, next.step), (head.step+18, call.step+16, head.step+40));
            let ticks = steps[head.step].ticks;
            for (offset, pc, elapsed) in [(4,36,7), (5,39,8), (17,51,28), (39,58,68)] {
                let s = &steps[head.step+offset];
                assert_eq!((s.frame_start, s.frame.pc, s.ticks), (entry, pc, ticks+elapsed));
            }
            // Both arms have the same length and cost. The raw word alone cannot select one.
            let (arm, spelling) = if mask.value & (1 << k) != 0 {
                (6, format!("v{raw}"))
            } else {
                (13, format!("{raw}u64"))
            };
            for (offset, pc, elapsed) in [
                (1,0,4), (6,5,15), (7,arm,16), (13,arm+6,26), (14,20,26), (15,21,27),
            ] {
                let s = &steps[call.step+offset];
                assert_eq!((s.id, s.frame_start, s.frame.pc, s.ticks),
                    (argument, call.step+1, pc, ticks+32+elapsed));
            }
            let end = steps[call.step].after.unwrap();
            assert_eq!((end.next, end.end, end.ticks), (Some(53), back.step, ticks+32+27));
            assert_eq!(back.body.strip_prefix(call.body.as_slice()), Some(spelling.as_bytes()));
            eprintln!("row={row} slot={k} raw={raw} arm={arm} emitted={spelling} head={} call={} back={} next={}",
                head.step, call.step, back.step, next.step);
            head = next;
        }
        assert!(head.stack.is_empty());
        let tail = take(59, 269, 3, &text);
        let exit = &steps[head.step+5];
        assert_eq!((exit.frame.pc, tail.step, exit.ticks), (37, head.step+6, steps[head.step].ticks+8));
        assert_eq!(exit.after.unwrap().next, Some(59));
        assert!(tail.stack.is_empty());
        let line_call = take(61, 271, 3, &text);
        assert_eq!(line_call.stack[0], args[0]);
        assert_eq!(vm.bytes(line_call.stack[1].value).unwrap(), b");");
        check_output_line_trace(vm.functions, steps, line_call.step, 4, 62);
        text.push_str(");\n");
        let back = take(62, 289, 3, &text);
        let finish = take(64, 292, 3, &text);
        assert_eq!(back.stack, [literal(0)]);
        assert_eq!(finish.stack, [literal(0)]);
        assert_eq!((line_call.step+14, finish.step+1), (back.step, resume));
        assert!(visits.next().is_none());
        eprintln!("row={row} entry={entry} mask={mask:?} tail={} line={} back={} finish={} resume={resume} body={text:?}",
            tail.step, line_call.step, back.step, finish.step);
    }

    fn check_ordinary_row_call(
        vm: &Interpreter<'_>, head: usize, next: usize, row: usize, op: u64, rust: usize, cursor: Word,
    ) {
        let fs = vm.functions;
        let render = front_id(fs, "fn render ");
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let start = steps[head].ticks+11;
        let call = head+23;
        let resume = next-6;
        let returned = start+29+297;
        for (j, cost) in [0,1,2,6,7,8,9,10,14,15,19,23,24,25,26,27,28,29].into_iter().enumerate() {
            let s = &steps[head+6+j];
            assert_eq!((s.id, s.frame_start, s.frame.pc, s.ticks), (render, 116, 39+j, start+cost));
        }
        for (j, cost) in [0,2,3,4,8,9].into_iter().enumerate() {
            let s = &steps[resume+j];
            assert_eq!((s.id, s.frame_start, s.frame.pc, s.ticks), (render, 116, 57+j, returned+cost));
        }
        // Both lookups are in the caller. The first yields a one-based opcode,
        // the second uses its zero-based index in the name table.
        let stack = |pc: usize| {
            let i = if pc <= 56 { head+6+(pc-39) } else { resume+(pc-57) };
            steps[i].cut.as_ref().unwrap().stack.as_slice()
        };
        assert_eq!(stack(41), [cursor, literal(11)]);
        let index = stack(42)[0];
        assert_eq!((index.value, index.origin.is_some()), (row as u64, true));
        assert_eq!(stack(46), [literal(7), literal(42), cursor]);
        assert_eq!(stack(47), [literal(7), literal(op)]);
        assert_eq!(stack(48), [literal(7), literal(op), literal(1)]);
        let offset = stack(49)[1];
        assert_eq!(stack(49)[0], literal(7));
        assert_eq!((offset.value, offset.origin.is_some()), (op-1, true));
        let name = literal(7 + op);
        assert_eq!(vm.heap.buffers()[7][offset.value as usize], name.value);
        assert_eq!(vm.bytes(name.value).unwrap(), ["plus", "times"][row].as_bytes());
        assert_eq!(stack(50), [name]);
        assert_eq!(stack(56), [literal(rust as u64), index, name, literal(42), cursor]);
        let child = front_id(fs, "fn rust_row ");
        let frame = ReplayFrame { pc: 0, depth: 3, base: 0 };
        assert_eq!(checked_selector_frame(fs, steps, call+1, child, frame, start+29+5),
            Ok((resume, returned)));
        check_rust_row_visits(vm, call+1, resume, row, stack(56));
        let end = steps[call].after.unwrap();
        assert_eq!((end.next, end.end, end.ticks), (Some(57), resume, returned));
        assert_eq!(stack(57), [literal(0)]);
        assert!(stack(58).is_empty());
        assert_eq!(stack(60), [cursor, literal(11)]);
        let advanced = stack(61)[0];
        assert_eq!((advanced.value, advanced.origin.is_some()), (cursor.value+11, true));
        assert_eq!(steps[next+3].cut.as_ref().unwrap().stack[0], advanced);
        let back = steps[next-1].after.unwrap();
        assert_eq!((back.next, back.end, back.ticks), (Some(31), next, returned+9));
        eprintln!("row={row} op={op} offset={offset:?} call={call} args={:?} resume={resume} next={next} advanced={advanced:?}",
            stack(56));
    }

    // 24 visits through the call, rust_row (three 40-step operands), six to resume the loop.
    const ROW_STEPS: usize = 24 + (32 + 3*40 + 6 + 19) + 6; // 207
    const ROW_TICKS: usize = 346;

    fn ordinary_render_exits_only_after_break(
        fs: &[Function], start: usize, head: usize, rust: usize, rows: &[u64], intro: &str,
    ) {
        let render = front_id(fs, "fn render ");
        assert_eq!(rows.len(), 22);
        let count = rows.len()/11;
        let done = start + ROW_TICKS*count + 11;
        // Follow the same nested render in ordinary main through both rows and the exit test.
        let mut input = interpreter(fs, done);
        input.stats.watch_rust_row = Some((front_id(fs, "fn rust_row "), intro.len()));
        input.stats.selector = Some(SelectorTrace {
            parent: render, parent_frame_start: 116,
            cuts: vec![34, 35, 36, 41, 42, 46, 47, 48, 49, 50, 56, 57, 58, 60, 61],
            steps: Vec::new(),
        });
        let (vm, stack, err) = ordinary_render(input, COMPILER, PAIR_SOURCE);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        assert_eq!(fs[render].code[35].kind, Kind::Op(10));
        assert_eq!(fs[render].code[56].kind, Kind::Call(front_id(fs, "fn rust_row ")));
        let mut heads = steps.iter().enumerate().filter_map(|(i, s)| {
            (s.id == render && s.frame_start == 116 && s.frame.pc == 31).then_some(i)
        });
        for row in 0..=count {
            let i = head+ROW_STEPS*row;
            assert_eq!(heads.next(), Some(i));
            if row > 0 {
                let back = &steps[i-1];
                assert_eq!((back.id, back.frame_start, fs[render].code[back.frame.pc].kind),
                    (render, 116, Kind::End(Some(31))));
            }
            let t = start + ROW_TICKS*row;
            let branch = if row == count { 37 } else { 39 };
            for (offset, pc, cost, height) in [
                (0,31,0,0), (1,32,1,0), (2,33,2,1), (3,34,3,2),
                (4,35,6,2), (5,36,10,1), (6,branch,11,0),
            ] {
                let s = &steps[i+offset];
                assert_eq!((s.id, s.frame_start, s.frame.pc, s.ticks, s.stack_len),
                    (render, 116, pc, t+cost, height));
            }
            let cut = |offset: usize| steps[i+offset].cut.as_ref().unwrap().stack.as_slice();
            let cursor = cut(3)[0];
            let result = cut(5)[0];
            eprintln!("step={i} ticks={t} len={:?} eq={:?} result={result:?} next={branch}", cut(3), cut(4));
            assert_eq!((cursor.value, cursor.origin.is_some()), (11*row as u64, row != 0));
            assert_eq!(cut(3), [cursor, literal(42)]);
            assert_eq!(cut(4), [cursor, literal(rows.len() as u64)]);
            assert_eq!((result.value, result.origin.is_some()), (u64::from(row == count), true));
            let after = steps[i+5].after.unwrap();
            assert_eq!((after.next, after.end, after.ticks), (Some(branch), i+6, t+11));
            if row < count {
                check_ordinary_row_call(&vm, i, i+ROW_STEPS, row, rows[11*row], rust, cursor);
            } else {
                // Break has a distinct step even though it costs zero ticks.
                assert_eq!(fs[render].code[37].kind, Kind::Break(63));
                let exit = steps[i+6].after.unwrap();
                assert_eq!((exit.next, exit.end, exit.ticks), (Some(63), i+7, done));
                let tail = &steps[i+7];
                assert_eq!((tail.id, tail.frame_start, tail.frame.pc, tail.ticks), (render, 116, 63, done));
                assert!(tail.after.is_none() && steps.len() == i+8);
            }
        }
        assert!(heads.next().is_none());
        assert_eq!(err, format!("fn {render}, source byte {}: tick limit exceeded", fs[render].code[63].pos));
        assert_eq!((vm.stats.ticks, vm.fuel), (done, 0));
        assert!(stack.is_empty() && vm.files.rust.is_none() && vm.files.nodes.is_none());
        assert_eq!(vm.heap.buffers()[42], rows);
        assert_eq!(vm.bytes(41).unwrap(), intro.as_bytes());
        assert_eq!(vm.bytes(rust as u64).unwrap(), format!("{intro}{PAIR_BODY}").as_bytes());
        eprintln!("steps={} ticks={done} break=37 exit=63 {err}", steps.len());
    }

    #[test]
    fn ordinary_launch_detects_equal_length_swapped_names() {
        use omega64lang_core::business_input::NAMES;
        let changed = COMPILER.replacen("t `meet` push t `plus` push", "t `plus` push t `meet` push", 1);
        let mut swapped = NAMES;
        swapped.swap(20, 21);
        for (code, expected) in [(changed.as_str(), swapped), (COMPILER, NAMES)] {
            let fs = source::parse(code.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            let (vm, stack, err) = ordinary_render(interpreter(&fs, 189), code, PAIR_SOURCE);
            let main = fs.len()-1;
            assert_eq!(err, format!("fn {main}, source byte {}: tick limit exceeded while entering function",
                fs[main].code[22].pos));
            assert_eq!((vm.stats.ticks, vm.fuel), (189, 0));
            assert_eq!(stack, [literal(1), literal(6), literal(7), literal(41)]);
            check_name_table(&vm, stack[2].value, &expected);
            assert!(vm.files.rust.is_none() && vm.files.nodes.is_none());
            // Follow the first lookup. The original index still sends plus
            // to slot 21, which now holds meet in the swapped program.
            let (vm, _, err) = ordinary_render(interpreter(&fs, TICK_LIMIT), code, PAIR_SOURCE);
            let rows = &vm.heap.buffers()[vm.stats.parse_args[0].table as usize];
            let verdict = crate::check_compiler_entry(code.as_bytes());
            eprintln!("handles 28/29: {:?}, entry={verdict:?}, rows={}, {err}", &expected[20..22], rows.len());
            if code == COMPILER {
                verdict.unwrap();
                assert!(bound_parse(PAIR_SOURCE, rows));
                let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
                assert_eq!(vm.files.rust.as_deref().unwrap(), format!("{prefix}fn main(){{\n{PAIR_BODY}}}\n").as_bytes());
                assert!(err.ends_with("unexpected self output name")); // later MM0 save
            } else {
                assert_eq!(verdict.unwrap_err(), "compiler source: invalid main or ordered render arguments");
                assert!(err.ends_with("fail: unknown operation on line 1"));
                assert!(rows.is_empty() && vm.files.rust.is_none() && vm.files.nodes.is_none());
            }
        }
    }

    #[test]
    fn ordinary_main_passes_render_arguments() {
        use omega64lang_core::front_guard::check_main_render;
        let src = b"mod 11 8 0";
        let other = b"mod 15 8 0";
        let run = |code:&str, mode, second:&[u8], source| {
            let fs = source::parse(code.as_bytes()).unwrap();
            let main = fs.len()-1;
            let id = |s:&str| fs.iter().position(|f| code[f.pos..].starts_with(s)).unwrap();
            let (names,render,parse) = (id("fn op_names "),id("fn render "),id("fn parse "));
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let accepted = check_main_render(&fs,code.as_bytes(),main,names,render);
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.stats.host_mode = Some(mode);
            vm.bytes = code.as_bytes();
            vm.stats.watch_parse = Some(parse);
            vm.allocate(src).unwrap();
            // A second valid source in place of genesis exposes wrong
            // routing while stopping render immediately after parse.
            vm.allocate(second).unwrap();
            for _ in 3..=5 { vm.allocate(&[]).unwrap(); }
            let err = vm.function(main,&mut [Word::default();64],ROOT_FRAME,&mut Vec::new()).unwrap_err();
            let table = vm.stats.parse_args.first().map(|a| a.table);
            let cells = table.map(|t| vm.heap.buffers()[t as usize].clone()).unwrap_or_default();
            if accepted {
                assert_eq!(table, Some(42));
                eprintln!("parse={:?}, table={table:?}, cells={cells:?}, {err}", vm.stats.parse_start);
                assert_eq!(vm.stats.parse_start, Some((197, literal(source), literal(7))));
                check_name_table(&vm, 7, &omega64lang_core::business_input::NAMES);
            }
            (accepted,err,table,cells,vm.bytes(6).unwrap())
        };
        // Equal bytes hide a wrong handle even in the parsed row table.
        // Keep byte positions unchanged so the later length error also agrees.
        let changed = COMPILER.replacen("src names parse", "2   names parse", 1);
        let plain = run(COMPILER,0,other,1);
        assert_eq!(plain,run(COMPILER,1,other,1));
        for (code, source) in [(changed.as_str(), 2), (COMPILER, 1)] {
            assert_eq!(run(code,0,src,source), plain);
            let verdict = crate::check_compiler_entry(code.as_bytes());
            eprintln!("equal bytes, entry={verdict:?}");
            if code == COMPILER { verdict.unwrap(); }
            else { assert_eq!(verdict.unwrap_err(), "compiler source: invalid parse or column proof arguments"); }
        }
        let (ok,err,table,cells,prefix) = plain;
        assert!(ok && err.ends_with("column proofs require the MM0 column genesis"));
        assert_eq!(prefix,b"program");
        assert!(bound_parse(src,&cells));
        let change = |from:&str,to:&str| {
            let (ok,error,rows,data,first) = run(&COMPILER.replacen(from,to,1),0,other,1);
            assert!(!ok,"accepted {to}");
            (error,rows,data,first)
        };
        let (wrong,rows,data,_) = change("1 `program`","2 `program`");
        assert_eq!((&wrong,rows),(&err,table));
        assert!(bound_parse(other,&data) && !bound_parse(src,&data));
        assert_eq!((cells[8],data[8]),(3,7));
        let (wrong,_,data,prefix) = change("1 `program`","1 `pr0gram`");
        assert_eq!((&wrong,&data),(&err,&cells));
        assert_eq!(prefix,b"pr0gram");
        let (wrong,rows,data,_) = change("op_names buf render","op_names 1 render");
        assert_eq!((&wrong,&data),(&err,&cells));
        assert_eq!(rows.unwrap()+1,table.unwrap());
        for (from,to,why) in [
            ("1 `program`","operation_index `program`","unknown operation on line 1"),
            ("op_names buf render","operation_index buf render","invalid buffer handle 48"),
            ("op_names buf render","buf op_names render","invalid get offset"),
            ("t `mod` push","t `m0d` push","unknown operation on line 1"),
            ("mode 3 eq if 1 compile_self","mode 0 eq if 1 compile_self","invalid source at byte 0"),
            ("mode 2 eq if 1 op_names","mode 0 eq if 1 op_names","invalid initial state"),
        ] {
            let (wrong,rows,data,_) = change(from,to);
            assert!(wrong.ends_with(why) && data.is_empty(),"{to} gave {wrong}");
            assert_eq!(rows.is_none(),from.starts_with("mode "));
        }
    }

    #[test]
    fn render_argument_preserves_prefix_stack_and_exact_cost() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let row = front_id(&fs, "fn rust_row ");
        let arg = front_id(&fs, "fn argument ");
        assert_eq!(fs[render].code[56].kind, Kind::Call(row));
        assert_eq!(fs[row].code[52].kind, Kind::Call(arg));
        assert_eq!(fs[arg].code.len(), 22);
        // Four arguments, three reads/constants, two arithmetic operations,
        // the branch, two writes with their inputs, and the zero return.
        let ticks = 4 + 3 + 2 * 4 + 1 + 2 * (2 + 3) + 1;
        for refs in 0..8 {
            for slot in 0..3 {
                for raw in [0, u64::MAX] {
                    let mut vm = interpreter(&fs, ticks);
                    vm.bytes = COMPILER.as_bytes();
                    vm.allocate(b"prior").unwrap();
                    let dst = vm.allocate(b"old:").unwrap();
                    vm.allocate(&[0, 255]).unwrap();
                    let saved = [Word { value: 7, origin: Some((1, 0)) },
                                 Word { value: 7, origin: Some((1, 1)) }];
                    let mut stack = saved.to_vec();
                    stack.extend([dst, literal(refs), literal(slot), literal(raw)]);
                    let caller = ReplayFrame { pc: 52, base: saved.len(), depth: 3 };
                    vm.call(row, arg, caller, &mut stack, |e| e).unwrap();
                    assert_eq!(stack, [saved[0], saved[1], literal(0)]);
                    assert_eq!((vm.stats.ticks, vm.fuel, vm.stats.instructions), (ticks, 0, 15));
                    let reference = (refs >> slot) & 1 == 1;
                    let result = if reference { format!("old:v{raw}") } else { format!("old:{raw}u64") };
                    assert_eq!(vm.bytes(dst.value).unwrap(), result.as_bytes());
                    assert_eq!(vm.bytes(1).unwrap(), b"prior");
                    assert_eq!(vm.bytes(3).unwrap(), [0, 255]);
                    assert_eq!(vm.heap.buffers().len(), if reference { 4 } else { 5 });
                    if !reference { assert_eq!(vm.bytes(4).unwrap(), b"u64"); }
                    let cells = 5 + result.len() + 2 + if reference { 0 } else { 3 };
                    assert_eq!(vm.heap.counters(), (cells, cells, cells));
                }
            }
        }
    }

    #[test]
    fn render_argument_loop_visits_each_raw_slot_and_exits_after_the_third_return() {
        let src = b"plus 1 0 0\nplus 2 0 0\nplus 2 0 0\ncrt $0 1 $2\ncrt 2 $1 4\n";
        let (rows, _, true, true) = observe_parse(COMPILER, src) else { panic!("parse"); };
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let row = front_id(&fs, "fn rust_row ");
        for (i, refs, operands) in [
            (3, 5, [(0,"v0"), (1,"1u64"), (2,"v2")]),
            (4, 2, [(2,"2u64"), (1,"v1"), (4,"4u64")]),
        ] {
            let saved = Word { value: 7, origin: Some((1, 0)) };
            let prepare = |ticks| {
                let mut vm = interpreter(&fs, ticks);
                vm.bytes = COMPILER.as_bytes();
                let dst = vm.allocate(b"old:").unwrap();
                let name = vm.allocate(b"crt").unwrap();
                let table = vm.allocate(&[]).unwrap();
                for &cell in &rows { assert!(vm.heap.push(table.value as usize, cell)); }
                (vm, [dst, literal(i), name, table, literal(11*i)])
            };
            // Replay from row entry each time. At zero fuel the next call,
            // drop or local read cannot consume a word.
            let pause = |pc: usize, ticks, k: usize, text: &str| {
                let (mut vm, args) = prepare(ticks);
                let [dst, _, _, table, _] = args;
                let mut slots = [Word::default(); 64];
                slots[..5].copy_from_slice(&args);
                let mut stack = vec![saved];
                let frame = ReplayFrame { pc: 0, base: 1, depth: 3 };
                let err = vm.function(row, &mut slots, frame, &mut stack).unwrap_err();
                let why = if pc == 52 { "tick limit exceeded while entering function" }
                          else { "tick limit exceeded" };
                assert_eq!(err, format!("fn {row}, source byte {}: {why}", fs[row].code[pc].pos));
                assert_eq!((vm.stats.ticks, vm.fuel), (ticks, 0));
                assert_eq!(vm.stats.loop_visits[&fs[row].code[32].pos], k+1);
                assert_eq!(&slots[..5], &args);
                assert_eq!(slots[5], literal(refs));
                assert_eq!((slots[6].value, slots[6].origin.is_some()), (k as u64, k != 0));
                match pc {
                    52 => assert_eq!(stack, [saved, dst, literal(refs), slots[6], literal(operands[k].0)]),
                    53 => assert_eq!(stack, [saved, literal(0)]),
                    32 | 59 | 63 => assert_eq!(stack, [saved]),
                    _ => unreachable!(),
                }
                assert_eq!(vm.heap.buffers()[table.value as usize], rows);
                assert_eq!(vm.bytes(dst.value).unwrap(), text.as_bytes());
            };
            let mut text = format!("old:let v{i}=m_row(\"crt\",{i},13");
            let mut ticks = 12 + 45; // mask and row prefix
            pause(32, ticks, 0, &text);
            for (k, (_, spelling)) in operands.iter().enumerate() {
                text.push(',');
                ticks += 8 + 24; // guard, comma and four arguments
                pause(52, ticks, k, &text);
                text.push_str(spelling);
                ticks += 27; // call through return
                pause(53, ticks, k, &text);
                ticks += 2 + 7; // drop, increment and jump back
            }
            ticks += 8;
            pause(59, ticks, 3, &text);
            text.push_str(");\n");
            ticks += 2 + 18 + 2; // destination and text, output_line (including nl), drop
            pause(63, ticks, 3, &text);
            ticks += 1; // return zero
            let render = front_id(&fs, "fn render ");
            let caller = ReplayFrame { pc: 56, base: 1, depth: 2 };
            let (mut vm, args) = prepare(5 + ticks);
            let mut stack = vec![saved];
            stack.extend(args);
            vm.call(render, row, caller, &mut stack, |e| e).unwrap();
            assert_eq!((vm.stats.ticks, vm.fuel), (5 + ticks, 0));
            assert_eq!(stack, [saved, literal(0)]);
            assert_eq!(vm.bytes(args[0].value).unwrap(), text.as_bytes());
            assert_eq!(vm.bytes(args[2].value).unwrap(), b"crt");
            assert_eq!(vm.heap.buffers()[args[3].value as usize], rows);
        }
    }

    #[test]
    fn render_argument_call_selects_the_current_name_and_advances_one_row() {
        let src = b"plus 0 0 0\nplus $0 0 0\ntimes $0 0 0\n";
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let op_names = front_id(&fs, "fn op_names ");
        let parse = front_id(&fs, "fn parse ");
        // The last two rows have equal operands and results, but distinct names.
        for (i, op, name, line) in [
            (1, 22, "plus", "old:let v1=m_row(\"plus\",1,22,v0,0u64,0u64);\n"),
            (2, 23, "times", "old:let v2=m_row(\"times\",2,23,v0,0u64,0u64);\n"),
        ] {
            // Start at PC39. Stop just before the call, after it returns,
            // or on the next loop test. Neither End nor a failed tick costs fuel.
            let setup = 7 + 17 + 5; // index, two lookups, arguments
            for (pc, ticks) in [(56, setup), (57, setup+297), (31, setup+297+2+7)] {
                let mut vm = interpreter(&fs, TICK_LIMIT);
                vm.bytes = COMPILER.as_bytes();
                let mut stack = vec![vm.allocate(src).unwrap()];
                vm.call(fs.len()-1, op_names, ROOT_FRAME, &mut stack, |e| e).unwrap();
                let names = stack[1];
                vm.call(render, parse, ROOT_FRAME, &mut stack, |e| e).unwrap();
                let rows = stack.pop().unwrap();
                let prior = vm.heap.buffers().to_vec();
                assert!(bound_parse(src, &prior[rows.value as usize]));
                let dst = vm.allocate(b"old:").unwrap();
                let mut slots = [Word::default(); 64];
                slots[2] = names;
                slots[4] = rows;
                slots[6] = dst;
                slots[9] = literal(11*i);
                let saved = Word { value: 7, origin: Some((1, 0)) };
                stack.push(saved);
                let start = vm.stats.ticks;
                vm.fuel = ticks;
                let frame = ReplayFrame { pc: 39, base: 1, depth: 2 };
                let err = vm.function(render, &mut slots, frame, &mut stack).unwrap_err();
                let why = if pc == 56 { "tick limit exceeded while entering function" }
                          else { "tick limit exceeded" };
                assert_eq!(err, format!("fn {render}, source byte {}: {why}", fs[render].code[pc].pos));
                assert_eq!((vm.stats.ticks-start, vm.fuel), (ticks, 0));
                assert_eq!((slots[2], slots[4], slots[6]), (names, rows, dst));
                assert_eq!((slots[10].value, slots[10].origin.is_some()), (i, true));
                assert_eq!(slots[11], literal(names.value+op));
                assert_eq!(vm.bytes(slots[11].value).unwrap(), name.as_bytes());
                assert_eq!((slots[9].value, slots[9].origin.is_some()),
                    if pc == 31 { (11*i+11, true) } else { (11*i, false) });
                match pc {
                    56 => assert_eq!(stack, [saved, dst, slots[10], slots[11], rows, literal(11*i)]),
                    57 => assert_eq!(stack, [saved, literal(0)]),
                    31 => assert_eq!(stack, [saved]),
                    _ => unreachable!(),
                }
                assert_eq!(vm.heap.buffers()[..prior.len()], prior);
                assert_eq!(vm.bytes(dst.value).unwrap(), if pc == 56 { b"old:" } else { line.as_bytes() });
            }
        }
    }

    #[test]
    fn render_entry_checks_the_genesis_length_branch_and_parse_return() {
        let guard = "2 len 25993 eq not if `column proofs require the MM0 column genesis` fail end";
        assert_eq!(COMPILER.matches(guard).count(), 1);
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let invalid = "compiler source: invalid render runtime initialization";
        let mut mismatches = Vec::new();
        for (from, to) in [
            ("2 len", "1 len"),
            ("2 len", "2 not"),
            ("25993", "25992"),
            ("eq not", "lt not"),
            ("not if", "len if"),
            ("MM0", "MM1"),
            ("fail", "drop"),
        ] {
            assert_eq!(guard.matches(from).count(), 1);
            let code = COMPILER.replacen(guard, &guard.replacen(from, to, 1), 1);
            let fs = source::parse(code.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            let verdict = crate::check_compiler_entry(code.as_bytes());
            eprintln!("{from} -> {to}: {verdict:?}");
            if verdict.as_ref().err().map(String::as_str) != Some(invalid) {
                mismatches.push((from, to, verdict));
            }
        }
        // Earlier row binding errors retain priority even with a bad length.
        for (from, to) in [
            ("`empty program` fail end rows", "`empty program` fail end src"),
            ("src names parse >rows", "src names parse >at"),
        ] {
            assert_eq!(COMPILER.matches(from).count(), 1);
            let code = COMPILER.replacen(from, to, 1).replacen("2 len 25993", "2 len 25992", 1);
            let fs = source::parse(code.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            assert_eq!(crate::check_compiler_entry(code.as_bytes()).unwrap_err(),
                "compiler source: invalid parse or column proof arguments", "{to}");
        }
        assert!(mismatches.is_empty(), "unexpected genesis verdicts {mismatches:?}");
    }

    const PAIR_SOURCE: &[u8] = b"plus 1 0 0\ntimes $0 2 0\n";
    const PAIR_GOALS: &[u8] = b"plus 1 0 0 1\ntimes 1 2 0 2\n";

    #[test]
    fn render_vm_keeps_the_parsed_table_and_checks_only_genesis_length() {
        let src = PAIR_SOURCE;
        let (_, parse, _, _) = observe_parse(COMPILER, src);
        let body = parse.ticks - parse.parse_start.unwrap().0;
        let returned = 2 + 2 + body; // src, names, two transfers and the separately measured parse body
        let ready = returned + 1 + 1 + 3 + 1 + 4 + 7 + 1; // store, handle, len, constant, eq, not, If
        let saved = [Word { value: 7, origin: Some((1, 0)) }, literal(99)];
        let pause = |guard: &str, genesis: &[u8], ticks, pc: usize| {
            let code = COMPILER.replacen("2 len 25993", guard, 1);
            let fs = source::parse(code.as_bytes()).unwrap();
            let id = |name: &str| fs.iter().position(|f| code[f.pos..].starts_with(name)).unwrap();
            let render = id("fn render ");
            let mut vm = interpreter(&fs, TICK_LIMIT);
            vm.bytes = code.as_bytes();
            let source = vm.allocate(src).unwrap();
            // Ordinary and ordered launch preload handle 2. The selectors
            // host's deferred file read is outside this replay.
            assert_eq!(vm.allocate(genesis).unwrap(), literal(2));
            for _ in 3..=5 { vm.allocate(&[]).unwrap(); }
            let prefix = vm.allocate(b"program").unwrap();
            let mut stack = saved.to_vec();
            vm.call(fs.len()-1, id("fn op_names "), ROOT_FRAME, &mut stack, |e| e).unwrap();
            let names = stack.pop().unwrap();
            let runtime = vm.allocate(&[]).unwrap();
            let prior = vm.heap.buffers().to_vec();
            let rows = literal(prior.len() as u64);
            vm.stats.watch_parse = Some(id("fn parse "));
            vm.stats.parse_table = Some(rows.value);
            vm.stats.fields = Some((0, prior.len()));
            let mut slots = [Word::default(); 64];
            slots[..4].copy_from_slice(&[source, prefix, names, runtime]);
            let mut expected = slots;
            let start = vm.stats.ticks;
            vm.fuel = ticks;
            let frame = ReplayFrame { pc: 0, base: saved.len(), depth: 2 };
            let err = vm.function(render, &mut slots, frame, &mut stack).unwrap_err();
            let fail = ready + 1; // the diagnostic text is now on the stack
            let reported = pc == 11 && ticks >= fail + 2;
            let why = if reported { "fail: column proofs require the MM0 column genesis" }
                      else { "tick limit exceeded" };
            assert_eq!(err, format!("fn {render}, source byte {}: {why}", fs[render].code[pc].pos));
            let spent = if reported { fail + 2 } else { ticks };
            assert_eq!((vm.stats.ticks-start, vm.fuel), (spent, ticks-spent));
            assert_eq!(vm.stats.parse_start, Some((start+4, source, names)));
            assert_eq!(vm.heap.buffers()[..prior.len()], prior);
            let cells = &vm.heap.buffers()[rows.value as usize];
            assert_eq!(cells, &[
                22, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1,
                23, 1, 0, 2, 0, 1, 2, 0, 2, 0, 2,
            ]);
            assert!(omega64lang_core::front_guard::check_parse_edits(&vm.stats.parse_edits, cells));
            if pc != 3 { expected[4] = rows; }
            assert_eq!(slots, expected);
            assert_eq!(&stack[..saved.len()], &saved);
            let active = &stack[saved.len()..];
            match pc {
                3 => assert_eq!(active, [rows]),
                9 => {
                    assert_eq!(active.len(), 1);
                    assert_eq!((active[0].value, active[0].origin.is_some()), (0, true));
                }
                11 => {
                    let message = literal((vm.heap.buffers().len()-1) as u64);
                    assert_eq!(vm.bytes(message.value).unwrap(), b"column proofs require the MM0 column genesis");
                    if reported { assert!(active.is_empty()); }
                    else { assert_eq!(active, [message]); }
                }
                4 | 13 => assert!(active.is_empty()),
                _ => unreachable!(),
            }
            assert!(vm.files.rust.is_none() && vm.files.nodes.is_none());
            eprintln!("{guard}, length={}, first={}, parse={body}, PC={pc}, ticks={spent}, left={}, rows={}, {err}",
                genesis.len(), genesis[0], vm.fuel, rows.value);
            vm.heap
        };
        let guard = "2 len 25993";
        let mut genesis = vec![b' '; 25993];
        pause(guard, &genesis, returned, 3);
        pause(guard, &genesis, ready-1, 9);
        pause(guard, &genesis, ready, 13);
        pause("1 len 25993", &genesis, ready+4, 11);
        pause("2 len 25992", &genesis, ready+4, 11);
        // The guard adds only the message to the post-parse heap. At fail,
        // the first tick pays for dispatch and the second pops the text.
        let parsed = pause(guard, &genesis[..25992], returned+1, 4);
        let n = parsed.buffers().len();
        for left in 0..=3 {
            let stopped = pause(guard, &genesis[..25992], ready+1+left, 11);
            assert_eq!(stopped.buffers().len(), n+1);
            assert_eq!(&stopped.buffers()[..n], parsed.buffers());
        }
        pause("2 len 25992", &genesis[..25992], ready, 13);
        genesis.push(b' ');
        pause(guard, &genesis, ready+4, 11);
        genesis[0] ^= 1;
        pause(guard, &genesis[..25993], ready, 13);
    }

    #[test]
    fn render_runtime_entry_checks_the_branch_machine_and_opening_line() {
        let init = "runtime len not if runtime 1 machine drop runtime `fn main(){` output_line drop end";
        assert_eq!(COMPILER.matches(init).count(), 1);
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let mut mismatches = Vec::new();
        for (from, to) in [
            ("runtime len", "prefix len"),
            ("len not", "len len"),
            ("runtime 1", "prefix 1"),
            ("runtime 1", "runtime 0"),
            ("machine drop", "append_word drop"),
            ("machine drop", "machine >at"),
            ("runtime `fn", "prefix `fn"),
            ("fn main", "fn Main"),
            ("output_line drop", "append_word drop"),
            ("output_line drop", "output_line >at"),
        ] {
            assert_eq!(init.matches(from).count(), 1);
            let code = COMPILER.replacen(init, &init.replacen(from, to, 1), 1);
            let fs = source::parse(code.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            let verdict = crate::check_compiler_entry(code.as_bytes());
            eprintln!("{from} -> {to}: {verdict:?}");
            let expected = match to {
                "prefix 1" | "prefix `fn" => "compiler source: invalid parse or column proof arguments",
                _ => "compiler source: invalid render runtime initialization",
            };
            if verdict.as_ref().err().map(String::as_str) != Some(expected) {
                mismatches.push((from, to, verdict));
            }
        }
        assert!(mismatches.is_empty(), "unexpected runtime verdicts {mismatches:?}");
    }

    fn render_inputs<'a>(fs: &'a [Function], render: usize, src: &[u8], intro: &[u8])
        -> (Interpreter<'a>, [Word; 64])
    {
        use omega64lang_core::business_input::NAMES;
        let mut vm = interpreter(fs, TICK_LIMIT);
        vm.bytes = COMPILER.as_bytes();
        let source = vm.allocate(src).unwrap();
        let prefix = vm.allocate(b"program").unwrap();
        let mut args = vec![source];
        vm.call(fs.len()-1, front_id(fs, "fn op_names "), ROOT_FRAME, &mut args, |e| e).unwrap();
        let names = args[1];
        // Both production modes allocate runtime immediately after the names.
        let runtime = vm.allocate(intro).unwrap();
        assert_eq!(runtime.value, names.value+34);
        vm.call(render, front_id(fs, "fn parse "), ROOT_FRAME, &mut args, |e| e).unwrap();
        let [rows] = args.as_slice() else { panic!("parse return stack {args:?}"); };
        let prior = vm.heap.buffers();
        assert!(bound_parse(src, &prior[rows.value as usize]));
        check_name_table(&vm, names.value, &NAMES);
        let mut slots = [Word::default(); 64];
        slots[..5].copy_from_slice(&[source, prefix, names, runtime, *rows]);
        (vm, slots)
    }

    // Measured by actual_machine_body_replays_under_bound for this machine
    // source, including the two argument transfers.
    const MACHINE_TICKS: usize = 1_330_004;

    #[test]
    fn render_runtime_vm_appends_the_entry_once_and_reuses_it() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
        let intro = format!("{prefix}fn main(){{\n");
        let saved = [Word { value: 7, origin: Some((1, 0)) }, literal(99)];
        let guard = 1 + 3 + 7 + 1; // runtime, len, not, If
        let line = guard + 2 + MACHINE_TICKS + 2 + 2; // arguments, machine, drop, output arguments
        let first = line + 18 + 2; // output_line, drop, then the free End
        let pause = |vm: &mut Interpreter<'_>, mut slots: [Word; 64], reuse: bool, ticks: usize, pc: usize| {
            let runtime = slots[3];
            let original = slots;
            let prior = vm.heap.buffers().to_vec();
            // Observe both sides of the runtime handle during the full machine
            // call on successive boundaries. Reuse must not write any old word.
            vm.stats.fields = Some(if reuse { (0, prior.len()) }
                else if pc <= 23 { (0, runtime.value as usize) }
                else { (runtime.value+1, prior.len()) });
            let mut stack = saved.to_vec();
            let start = vm.stats.ticks;
            vm.fuel = ticks;
            let frame = ReplayFrame { pc: 13, base: saved.len(), depth: 2 };
            let err = vm.function(render, &mut slots, frame, &mut stack).unwrap_err();
            let why = if matches!(pc, 19 | 23) { "tick limit exceeded while entering function" }
                      else { "tick limit exceeded" };
            assert_eq!(err, format!("fn {render}, source byte {}: {why}", fs[render].code[pc].pos));
            assert_eq!((vm.stats.ticks-start, vm.fuel), (ticks, 0));
            assert_eq!(slots, original);
            assert_eq!(&stack[..saved.len()], &saved);
            let active = &stack[saved.len()..];
            match pc {
                16 => {
                    assert_eq!(active.len(), 1);
                    assert_eq!((active[0].value, active[0].origin.is_some()), (u64::from(!reuse), true));
                }
                19 => assert_eq!(active, [runtime, literal(1)]),
                23 => {
                    assert_eq!(active.len(), 2);
                    assert_eq!(active[0], runtime);
                    assert_eq!(vm.bytes(active[1].value).unwrap(), b"fn main(){");
                }
                24 => assert_eq!(active, [literal(0)]),
                26 => assert!(active.is_empty()),
                _ => unreachable!(),
            }
            let text = vm.bytes(runtime.value).unwrap();
            if reuse || pc < 23 {
                assert_eq!(vm.heap.buffers(), prior);
            } else {
                assert_eq!(text, if pc == 23 { prefix.as_bytes() } else { intro.as_bytes() });
                for (id, buffer) in prior.iter().enumerate() {
                    if id != runtime.value as usize { assert_eq!(&vm.heap.buffers()[id], buffer); }
                }
            }
            assert!(vm.files.rust.is_none() && vm.files.nodes.is_none());
            eprintln!("reuse={reuse}, PC={pc}, ticks={ticks}, runtime bytes={}, active={active:?}", text.len());
        };
        for (ticks, pc) in [(guard-1, 16), (guard+2, 19), (line, 23), (first-1, 24), (first, 26)] {
            let (mut vm, slots) = render_inputs(&fs, render, b"plus 1 0 0\n", b"");
            pause(&mut vm, slots, false, ticks, pc);
            if pc == 26 {
                // Re-enter with the same heap and the handle filled by machine and output_line.
                pause(&mut vm, slots, true, guard-1, 16);
                pause(&mut vm, slots, true, guard, 26);
            }
        }
    }

    #[test]
    fn render_loop_vm_visits_rows_and_charges_final_check() {
        use omega64lang_core::business_input::NAMES;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let publish = front_id(&fs, "fn publish ");
        let examples = [
            ("plus 1 0 0\n", 22, "let v0=m_row(\"plus\",0,22,1u64,0u64,0u64);\n"),
            ("times $0 2 0\n", 23, "let v1=m_row(\"times\",1,23,v0,2u64,0u64);\n"),
            ("plus 2 0 0\n", 22, "let v2=m_row(\"plus\",2,22,2u64,0u64,0u64);\n"),
            ("crt $0 1 $2\n", 13, "let v3=m_row(\"crt\",3,13,v0,1u64,v2);\n"),
            ("crt 2 $1 4\n", 13, "let v4=m_row(\"crt\",4,13,2u64,v1,4u64);\n"),
        ];
        let intro = "old:\nfn main(){\n";
        let saved = [Word { value: 7, origin: Some((1, 0)) }, literal(99)];
        let copy_ticks = 2 + 1 + 2 + 3; // buf, store, two reads, cat
        let length_ticks = 1 + 2 + 3; // Loop, two local reads, len
        let compare_ticks = length_ticks + 4; // eq
        let guard_ticks = compare_ticks + 1; // If
        let args_ticks = 29;
        let call_ticks = 297;
        let row_ticks = guard_ticks + args_ticks + call_ticks + 2 + 7; // drop, advance, End
        let close_ticks = 2 + 18 + 2; // destination and text, output_line, drop
        let publish_args_ticks = 3; // prefix, extension and data
        let publish_entry_ticks = 3; // child frame takes three arguments
        for n in [1, examples.len()] {
            let src: String = examples[..n].iter().map(|r| r.0).collect();
            // Each sample runs from the allocation at PC26 with the
            // real name and parse tables. Limit fuel to expose a boundary.
            let pause = |id: usize, pc: usize, ticks: usize, i: usize, transferred: usize| {
                let (mut vm, mut slots) = render_inputs(&fs, render, src.as_bytes(), intro.as_bytes());
                let [_, prefix, names, runtime, rows, ..] = slots;
                let prior = vm.heap.buffers().to_vec();
                assert_eq!(prior[rows.value as usize].len(), 11*n);
                let rust = literal(prior.len() as u64);
                let mut expected_slots = slots;
                let mut stack = saved.to_vec();
                let start = vm.stats.ticks;
                vm.fuel = ticks;
                let frame = ReplayFrame { pc: 26, base: saved.len(), depth: 2 };
                let err = vm.function(render, &mut slots, frame, &mut stack).unwrap_err();
                let entered_publish = id == publish;
                let why = if id == render && matches!(pc, 56 | 65 | 70) {
                    "tick limit exceeded while entering function"
                } else { "tick limit exceeded" };
                assert_eq!(err, format!("fn {id}, source byte {}: {why}", fs[id].code[pc].pos),
                    "N={n}, row={i}, ticks={ticks}, fn={id}, PC={pc}");
                assert_eq!((vm.stats.ticks-start, vm.fuel), (ticks, 0));
                assert_eq!(vm.heap.buffers()[..prior.len()], prior);
                assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
                assert_eq!(&stack[..saved.len()], &saved);
                let active = &stack[saved.len()..];
                let visits = vm.stats.loop_visits.get(&fs[render].code[31].pos).copied().unwrap_or(0);
                if ticks <= copy_ticks {
                    assert_eq!(vm.heap.buffers().len(), prior.len() + usize::from(ticks > 0));
                }
                if ticks >= 3 { expected_slots[6] = rust; }
                if ticks < copy_ticks {
                    assert_eq!(visits, 0);
                    assert_eq!(slots, expected_slots);
                    // buf allocates before its output tick. With one tick
                    // missing, cat has popped only the source handle.
                    if ticks > 0 { assert!(vm.bytes(rust.value).unwrap().is_empty()); }
                    match ticks {
                        0 | 1 | 3 => assert!(active.is_empty()),
                        2 | 4 | 7 => assert_eq!(active, [rust]),
                        5 | 6 => assert_eq!(active, [rust, runtime]),
                        _ => unreachable!(),
                    }
                    eprintln!("N={n}, PC={pc}, ticks={ticks}, visits={visits}, rust={:?}, active={active:?}, {err}", slots[6]);
                    return;
                }
                // Loop visits are counted on arrival, including a guard
                // whose first tick fails. At PC36 the comparison is on stack.
                assert_eq!(visits, i+1);
                assert_eq!(&slots[..9], &expected_slots[..9]);
                assert_eq!((slots[9].value, slots[9].origin.is_some()), (11*i as u64, i != 0));
                let selected = if matches!(pc, 56 | 57) { Some(i) } else { i.checked_sub(1) };
                if let Some(j) = selected {
                    let op = examples[j].1;
                    assert_eq!((slots[10].value, slots[10].origin.is_some()), (j as u64, true));
                    assert_eq!(slots[11], literal(names.value+op));
                    assert_eq!(vm.bytes(slots[11].value).unwrap(), NAMES[op as usize-1].as_bytes());
                } else {
                    assert_eq!(&slots[10..12], &expected_slots[10..12]);
                }
                match (entered_publish, pc) {
                    (false, 35) => assert_eq!(active, [slots[9], literal((11*n) as u64)]),
                    (false, 36) => {
                        assert_eq!(active.len(), 1);
                        assert_eq!((active[0].value, active[0].origin.is_some()), (u64::from(i == n), true));
                    }
                    (false, 56) => assert_eq!(active, [rust, slots[10], slots[11], rows, slots[9]]),
                    (false, 57 | 66) => assert_eq!(active, [literal(0)]),
                    (false, 64) => assert_eq!(active, [rust]),
                    (false, 65) => {
                        assert_eq!(active.len(), 2);
                        assert_eq!(active[0], rust);
                        assert!(active[1].value > rust.value && active[1].origin.is_none());
                        assert_eq!(vm.bytes(active[1].value).unwrap(), b"}");
                    }
                    (false, 68) => assert_eq!(active, [prefix]),
                    (false, 70) if transferred == 2 => assert_eq!(active, [prefix]),
                    (false, 69 | 70) => {
                        assert_eq!(active.len(), if pc == 69 { 2 } else { 3 - transferred });
                        assert_eq!(active[0], prefix);
                        assert!(active[1].value > rust.value && active[1].origin.is_none());
                        assert_eq!(vm.bytes(active[1].value).unwrap(), b".rs");
                        if pc == 70 && transferred == 0 {
                            assert_eq!(active[2], rust);
                            // Use the actual enter step with the VM's pre-call stack
                            // to inspect the child slots, which are private to call.
                            for paid in 0..=publish_entry_ticks {
                                let mut entry_stack = stack.clone();
                                let mut child_slots = [Word::default(); 64];
                                let mut fuel = paid;
                                let entry = enter_function(&fs, render, publish,
                                    ReplayFrame { pc: 70, ..frame }, &mut entry_stack,
                                    &mut child_slots, &mut fuel).unwrap();
                                assert_eq!(fuel, 0);
                                assert_eq!(entry_stack, stack[..stack.len()-paid]);
                                let mut expected = [literal(0); 4];
                                expected[3-paid..3].copy_from_slice(&active[3-paid..]);
                                assert_eq!(child_slots[..4], expected);
                                if paid < publish_entry_ticks {
                                    assert!(matches!(entry, Err(Fault::Fuel)));
                                } else {
                                    let child = entry.unwrap();
                                    assert_eq!((child.pc, child.depth, child.base), (0, 3, saved.len()));
                                }
                            }
                        }
                    }
                    (false, 31 | 39 | 63 | 67) | (true, 0) => assert!(active.is_empty()),
                    _ => unreachable!(),
                }
                let written = i+usize::from(pc == 57);
                let mut expected = intro.to_string();
                for row in &examples[..written] { expected.push_str(row.2); }
                if entered_publish || pc >= 66 { expected.push_str("}\n"); }
                let actual = vm.bytes(rust.value).unwrap();
                assert_eq!(actual, expected.as_bytes());
                eprintln!("N={n}, fn={id}, PC={pc}, ticks={}, left={}, visits={}, at={}, i={}, active={active:?}, text bytes={}, {err}",
                    vm.stats.ticks-start, vm.fuel, visits,
                    slots[9].value, slots[10].value, actual.len());
                if pc == 70 || entered_publish {
                    eprintln!("N={n}, publish boundary: stack={stack:?}, text={:?}",
                        String::from_utf8(actual).unwrap());
                }
            };
            let at_render = |pc, ticks, i| pause(render, pc, ticks, i, 0);
            for (ticks, pc) in [26, 26, 27, 28, 29, 30, 30, 30].into_iter().enumerate() {
                at_render(pc, ticks, 0);
            }
            for i in 0..n {
                let spent = copy_ticks+row_ticks*i;
                at_render(31, spent, i); // immediately after copying or taking a back edge
                at_render(35, spent+length_ticks, i); // offset and table length
                at_render(36, spent+compare_ticks, i); // false comparison, one tick before If
                at_render(39, spent+guard_ticks, i); // false branch enters the next row
                at_render(56, spent+guard_ticks+args_ticks, i); // all five call arguments
                at_render(57, spent+guard_ticks+args_ticks+call_ticks, i); // row text appended, zero returned
            }
            let spent = copy_ticks+row_ticks*n;
            at_render(31, spent, n);
            at_render(35, spent+length_ticks, n);
            at_render(36, spent+compare_ticks, n); // true comparison remains, final If lacks fuel
            let tail = copy_ticks+346*n+11; // normal exit, before the closing brace
            at_render(63, tail, n);
            at_render(64, tail+1, n);
            at_render(65, tail+2, n);
            at_render(66, tail+20, n);
            at_render(67, tail+close_ticks, n);
            at_render(68, tail+close_ticks+1, n);
            at_render(69, tail+close_ticks+2, n);
            let before_entry = tail+close_ticks+publish_args_ticks;
            at_render(70, before_entry, n);
            // Each paid tick commits one pop, starting with the data.
            for paid in 1..publish_entry_ticks {
                pause(render, 70, before_entry+paid, n, paid);
            }
            // Exactly 28 ticks from PC63 reach publish's first instruction.
            pause(publish, 0, before_entry+publish_entry_ticks, n, 0);
        }
    }

    fn ordinary_render<'a>(mut vm: Interpreter<'a>, code: &'a str, src: &[u8])
        -> (Interpreter<'a>, Vec<Word>, String)
    {
        let fs = vm.functions;
        vm.bytes = code.as_bytes();
        vm.stats.host_mode = Some(0);
        vm.stats.watch_parse = Some(fs.iter().position(|f| code[f.pos..].starts_with("fn parse ")).unwrap());
        vm.allocate(src).unwrap();
        // Render checks only the genesis length here. Observe the saved
        // files before the self-replay host stops at the MM0 filename.
        vm.allocate(&[b' '; 25993]).unwrap();
        for _ in 3..=5 { vm.allocate(&[]).unwrap(); }
        let mut stack = vec![];
        let err = vm.function(fs.len() - 1, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
        (vm, stack, err)
    }

    #[test]
    fn parse_line_walk_charges_eof_and_parent_frame_separately() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let line_end = front_id(&fs, "fn line_end ");
        assert_eq!(fs[parse].code[19].kind, Kind::Call(line_end));

        for (src, lines, visits, child_ticks, parent_ticks) in [
            (b"".as_slice(), 0, 0, 0, 0),
            (b"\n", 1, 1, 26, 2),
            (b"plus 0 0 0", 1, 11, 314, 2),
            (b"plus 0 0 0\n", 1, 11, 326, 2),
            (b"\nplus 0 0 0", 2, 12, 340, 4),
            (b"\nplus 0 0 0\n", 2, 12, 352, 4),
        ] {
            let (vm, _, error) = ordinary_render(traced_interpreter(&fs, TICK_LIMIT), COMPILER, src);
            if src.is_empty() || src == b"\n" {
                assert!(error.ends_with("empty program"), "{error}");
            } else {
                assert!(error.ends_with("unexpected self output name"), "{error}");
            }
            let steps = &vm.stats.selector.as_ref().unwrap().steps;
            let mut totals = (0, 0, 0, 0);
            for (i, call) in steps.iter().enumerate()
                .filter(|(_, step)| step.id == parse && step.frame.pc == 19)
            {
                let setup = &steps[i - 2];
                let resumed = &steps[call.after.unwrap().end];
                assert_eq!((setup.id, setup.frame.pc), (parse, 17));
                assert_eq!((resumed.id, resumed.frame.pc), (parse, 20));
                assert_eq!(setup.frame_start, call.frame_start);
                assert_eq!(resumed.frame_start, call.frame_start);
                totals.0 += 1;
                totals.1 += steps[i + 1..call.after.unwrap().end].iter()
                    .filter(|step| step.id == line_end && step.frame.pc == 0).count();
                totals.2 += resumed.ticks - call.ticks;
                totals.3 += call.ticks - setup.ticks;
            }
            assert_eq!(totals, (lines, visits, child_ticks, parent_ticks), "{src:?}");
            assert_eq!(
                steps.iter().filter(|step| step.id == parse && step.frame.pc == 4).count(),
                lines + 1,
                "the final parse guard is outside the child calls"
            );
        }
    }

    #[test]
    fn parse_cost_partitions_the_recorded_child_calls() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs, "fn parse ");
        let render = front_id(&fs, "fn render ");
        let line_end = front_id(&fs, "fn line_end ");
        let fields = front_id(&fs, "fn fields_of ");
        assert_eq!(fs[parse].code[19].kind, Kind::Call(line_end));
        assert_eq!(fs[parse].code[25].kind, Kind::Call(fields));

        // A blank line spends 7 in the field loop; a leading comment spends 26.
        // The four-token row spends 528 + 353 + 353 + 282 and a final 7.
        for (src, expected_line, expected_body) in [
            (b"plus 0 0 0".as_slice(), &[314][..], &[1523][..]),
            (b"\nplus 0 0 0\n", &[26, 326][..], &[7, 1523][..]),
            (b"#\nplus 0 0 0", &[56, 314][..], &[26, 1523][..]),
            (b"plus 0 0 0\n#", &[326, 44][..], &[1523, 26][..]),
        ] {
            let tail_comment = src == b"plus 0 0 0\n#";
            let mut input = traced_interpreter(&fs, TICK_LIMIT);
            if tail_comment {
                let trace = input.stats.selector.as_mut().unwrap();
                trace.parent = render;
                trace.parent_frame_start = 116;
                trace.cuts = vec![3, 4, 31, 32, 33, 34, 35];
            }
            let (vm, _, error) = ordinary_render(input, COMPILER, src);
            assert!(error.ends_with("unexpected self output name"), "{error}");
            let steps = &vm.stats.selector.as_ref().unwrap().steps;
            let entry = steps.iter().position(|s| s.id == parse && s.frame.pc == 0).unwrap();
            let exit = steps.iter().position(|s| s.id == parse && s.frame.pc == 50).unwrap();
            let owner = steps[entry].frame_start;
            assert_eq!(steps[exit].frame_start, owner);
            let mut gap_start = steps[entry].ticks;
            let (mut line_ticks, mut field_ticks, mut other_ticks, mut n) = (0, 0, 0, 0);
            for (i, line) in steps.iter().enumerate().take(exit).skip(entry)
                .filter(|(_, s)| s.frame_start == owner && s.id == parse && s.frame.pc == 19)
            {
                let line_return = line.after.unwrap().end;
                let field_call = line_return + 5;
                let field = &steps[field_call];
                let field_return = field.after.unwrap().end;
                assert!(entry < i && i < line_return && field_call < field_return && field_return <= exit);
                for (at, pc) in [(line_return, 20), (field_call, 25), (field_return, 26)] {
                    assert_eq!((steps[at].id, steps[at].frame_start, steps[at].frame.pc), (parse, owner, pc));
                }
                let child = &steps[field_call + 1..field_return];
                assert_eq!((child[0].id, child[0].frame.pc), (fields, 0));
                let first = child.iter().find(|s| s.id == fields && s.frame.pc == 3).unwrap();
                let load = child.iter().find(|s| s.id == fields && s.frame.pc == 83).unwrap();
                assert_eq!(load.ticks - first.ticks, expected_body[n], "{src:?}");
                let line_paid = steps[line_return].ticks - line.ticks;
                let field_paid = steps[field_return].ticks - field.ticks;
                assert_eq!(line_paid, expected_line[n], "{src:?}");
                assert_eq!(field_paid, 9 + expected_body[n], "{src:?}");
                line_ticks += line_paid;
                field_ticks += field_paid;
                other_ticks += line.ticks - gap_start + field.ticks - steps[line_return].ticks;
                gap_start = steps[field_return].ticks;
                n += 1;
            }
            assert_eq!(n, expected_line.len(), "{src:?}");
            other_ticks += steps[exit].ticks - gap_start;
            assert_eq!(steps[exit].ticks - steps[entry].ticks, line_ticks + field_ticks + other_ticks);
            if tail_comment {
                check_tail_comment_render(&vm, src, entry, exit, &error);
            }
        }
    }

    // Use the same run as the child-cost checks, including the failing save.
    fn check_tail_comment_render(
        vm: &Interpreter<'_>, src: &[u8], entry: usize, exit: usize, error: &str,
    ) {
        use omega64lang_core::control::Local;

        let fs = vm.functions;
        let render = front_id(fs, "fn render ");
        let parse = front_id(fs, "fn parse ");
        let publish = front_id(fs, "fn publish ");
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        assert_eq!(vm.stats.physical, [
            (4, 0, 0, None), (13, 0, 0, None), (26, 1, 0, Some(4)),
            (30, 1, 0, None), (38, 1, 0, None), (4, 1, 11, None),
            (13, 1, 11, None), (26, 2, 11, Some(0)), (38, 2, 11, None),
            (4, 2, 13, None), (43, 2, 13, None),
        ]);
        assert_eq!(vm.stats.parse_args.len(), 1);
        let table = literal(vm.stats.parse_args[0].table);
        assert_eq!(table, literal(42));
        let rows = &vm.heap.buffers()[table.value as usize];
        assert_eq!(rows.len(), 11);
        assert_eq!(rows[10], 1);
        assert!(bound_parse(src, rows));

        let call = &steps[entry - 1];
        let parent = call.frame_start;
        assert_eq!((parent, entry, call.id, call.frame.pc), (116, 119, render, 2));
        assert_eq!(fs[steps[parent - 1].id].code[steps[parent - 1].frame.pc].kind, Kind::Call(render));
        assert_eq!(fs[render].code[2].kind, Kind::Call(parse));
        let child = ReplayFrame { pc: 0, depth: 3, base: 0 };
        let (resume, returned) = checked_selector_frame(fs, steps, entry, parse, child, 197).unwrap();
        assert_eq!(first_shallower(steps, entry + 1), Some(resume));
        assert_eq!(resume, exit + 2);
        assert_eq!(steps[exit].frame_start, entry);
        assert_eq!(fs[parse].code[50].kind, Kind::Local(Local::Get(2)));
        assert_eq!(steps[exit + 1].frame.pc, 51);
        assert_eq!(fs[parse].code[51].kind, Kind::Finish);
        let done = call.after.unwrap();
        assert_eq!((done.end, done.next, done.ticks), (resume, Some(3), returned));

        let cut = |i: usize| steps[i].cut.as_ref().unwrap().stack.as_slice();
        let store = &steps[resume];
        assert_eq!((store.id, store.frame_start, store.frame, store.ticks),
            (render, parent, ReplayFrame { pc: 3, ..call.frame }, returned));
        assert_eq!(fs[render].code[3].kind, Kind::Local(Local::Set(4)));
        assert_eq!(cut(resume), [table]);
        let stored = store.after.unwrap();
        assert_eq!((stored.end, stored.next, stored.ticks), (resume + 1, Some(4), returned + 1));
        assert!(cut(resume + 1).is_empty());

        let head = steps.iter().position(|s| {
            s.id == render && s.frame_start == parent && s.frame.pc == 31
        }).unwrap();
        assert!(head > resume + 1);
        assert_eq!(fs[render].code[31].kind, Kind::Loop);
        assert_eq!(fs[render].code[32].kind, Kind::Local(Local::Get(9)));
        assert_eq!(fs[render].code[33].kind, Kind::Local(Local::Get(4)));
        assert_eq!(fs[render].code[34].kind, Kind::Op(13));
        for (offset, ticks) in [0, 1, 2, 3, 6].into_iter().enumerate() {
            let s = &steps[head + offset];
            assert_eq!((s.id, s.frame_start, s.frame, s.ticks),
                (render, parent, ReplayFrame { pc: 31 + offset, ..call.frame }, steps[head].ticks + ticks));
            if offset != 0 {
                let after = steps[head + offset - 1].after.unwrap();
                assert_eq!((after.end, after.next, after.ticks), (head + offset, Some(s.frame.pc), s.ticks));
            }
        }
        assert!(cut(head).is_empty() && cut(head + 1).is_empty());
        assert_eq!(cut(head + 2), [literal(0)]);
        assert_eq!(cut(head + 3), [literal(0), table]);
        assert_eq!(cut(head + 4), [literal(0), literal(rows.len() as u64)]);

        let failed = steps.last().unwrap();
        let writer = &steps[failed.frame_start - 1];
        assert_eq!((writer.id, writer.frame_start), (render, parent));
        assert_eq!(fs[render].code[writer.frame.pc].kind, Kind::Call(publish));
        assert_eq!((failed.id, failed.frame.pc), (publish, 10));
        assert_eq!(fs[publish].code[10].kind, Kind::Op(24));
        assert!(writer.after.is_none() && failed.after.is_none());
        let name = (vm.heap.buffers().len() - 1) as u64;
        assert_eq!(vm.bytes(name).unwrap(), b"program.mm0");
        assert_eq!(error, format!("fn {publish}, source byte {}: unexpected self output name",
            fs[publish].code[10].pos));
        assert!(vm.files.rust.is_some() && vm.files.nodes.is_some());
    }

    fn saved_render(code: &str, src: &[u8]) -> (Vec<u8>, Vec<u8>, Vec<u64>) {
        let fs = source::parse(code.as_bytes()).unwrap();
        let (vm, _, err) = ordinary_render(interpreter(&fs, TICK_LIMIT), code, src);
        let publish = fs.iter().position(|f| code[f.pos..].starts_with("fn publish ")).unwrap();
        assert_eq!(err, format!("fn {publish}, source byte {}: unexpected self output name",
            fs[publish].code[10].pos));
        let rows = vm.heap.buffers()[vm.stats.parse_args[0].table as usize].clone();
        assert!(bound_parse(src, &rows));
        (vm.files.rust.unwrap(), vm.files.nodes.unwrap(), rows)
    }

    const PAIR_BODY: &str = concat!(
        "let v0=m_row(\"plus\",0,22,1u64,0u64,0u64);\n",
        "let v1=m_row(\"times\",1,23,v0,2u64,0u64);\n",
    );

    fn ordinary_tail_through_first_save(
        vm: &Interpreter<'_>, rows: &[u64], resume: usize, call: usize, args: &[Word], entry: usize, save: usize,
    ) {
        let fs = vm.functions;
        let render = front_id(fs, "fn render ");
        let publish = front_id(fs, "fn publish ");
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        // The ordinary root adds one to callers.len(). Step 120 follows the
        // allocation at parse PC0, so its parent is still the original render.
        assert_eq!(steps[0].frame, ROOT_FRAME);
        let parse = front_id(fs, "fn parse ");
        let p = first_shallower(steps, 120).unwrap();
        let q = first_shallower(steps, p+22).unwrap();
        assert_eq!(p, resume);
        let runtime = front_id(fs, "fn machine ");
        for (i, id, frame_start, depth, pc) in [
            (119, parse, 119, 3, 0), (120, parse, 119, 3, 1), (p-2, parse, 119, 3, 50),
            (p-1, parse, 119, 3, 51), (p, render, 116, 2, 3),
            (p+22, runtime, p+22, 3, 0), (q, render, 116, 2, 20),
        ] {
            let s = &steps[i];
            assert_eq!((s.id, s.frame_start, s.frame.depth, s.frame.pc), (id, frame_start, depth, pc));
        }
        for (end, id, start, pc) in [(p, parse, 119, 3), (q, runtime, p+22, 20)] {
            let last = &steps[end-1];
            assert_eq!((last.id, last.frame_start, fs[id].code[last.frame.pc].kind), (id, start, Kind::Finish));
            let receipt = steps[start-1].after.unwrap();
            assert_eq!((receipt.end, receipt.next, receipt.ticks), (end, Some(pc), steps[end].ticks));
            eprintln!("entry={start} fn={id} depth={} finish={} resume={end} pc={pc} depth={} ticks={}",
                steps[start].frame.depth, end-1, steps[end].frame.depth, steps[end].ticks);
        }
        let machine = &steps[p+21];
        assert_eq!((machine.id, machine.frame_start, machine.frame.pc), (render, 116, 19));
        let returned = steps[q].ticks;
        assert_eq!(returned, machine.ticks+MACHINE_TICKS);
        let copy = &steps[q+19];
        assert_eq!((copy.id, copy.frame_start, copy.frame.pc, copy.ticks),
            (render, 116, 26, returned+24));
        let first = q+24;
        let count = rows.len()/11;
        assert_eq!(vm.heap.buffers()[42], rows);
        for row in 0..=count {
            let i = first+ROW_STEPS*row;
            let s = &steps[i];
            assert_eq!((s.id, s.frame_start, s.frame.pc, s.ticks),
                (render, 116, 31, returned+32+ROW_TICKS*row));
            assert_eq!(steps[i+6].frame.pc, if row == count { 37 } else { 39 });
        }
        let head = first+ROW_STEPS*count;
        assert_eq!(steps.iter().rposition(|s| s.id == render && s.frame.pc == 31), Some(head));
        let tail = head+7;
        assert_eq!(tail+20, call);
        let start = steps[head].ticks;
        assert_eq!(start+11+28, entry); // final guard, then closing line and writer entry
        for (offset, pc, elapsed, height) in [
            (0,31,0,0), (5,36,10,1), (6,37,11,0), (7,63,11,0), (8,64,12,1), (9,65,13,2),
            (23,66,31,1), (24,67,33,0), (25,68,34,1), (26,69,35,2), (27,70,36,3),
        ] {
            let s = &steps[head+offset];
            assert_eq!((s.id, s.frame_start, s.frame.pc, s.ticks, s.stack_len),
                (render, 116, pc, start+elapsed, height));
        }
        let cut = |i: usize| steps[i].cut.as_ref().unwrap().stack.as_slice();
        let test = cut(head+5)[0];
        assert_eq!((test.value, test.origin.is_some()), (1, true));
        let close = cut(tail+2);
        assert_eq!(close[0], args[2]);
        assert_eq!(vm.bytes(close[1].value).unwrap(), b"}");
        check_output_line_trace(fs, steps, tail+2, 3, 66);
        assert_eq!(cut(tail+16), [literal(0)]);
        assert_eq!(cut(call), args);
        // The save has succeeded inside the call. The caller has not yet resumed.
        assert!(steps[call].after.is_none());
        for (pc, ticks, height) in [(0, entry, 0), (10, save, 2), (11, save+3, 0)] {
            let s = &steps[call+1+pc];
            assert_eq!((s.id, s.frame_start, s.frame, s.ticks, s.stack_len),
                (publish, call+1, ReplayFrame { pc, depth: 3, base: 0 }, ticks, height));
        }
        let request = head+38;
        assert_eq!(request, call+11);
        assert_eq!(fs[publish].code[10].kind, Kind::Op(24));
        let after = steps[request].after.unwrap();
        assert_eq!((after.next, after.end, after.ticks), (Some(11), request+1, save+3));
        assert!(steps[request+1].after.is_none() && steps.len() == request+2);
        eprintln!("parse={p} PC20={q} first={first} count={count} head={head} tail={tail} close={close:?}");
        eprintln!("call={call} args={args:?} entry={entry} request={request} ticks={save} saved={}", after.end);
    }

    #[test]
    fn ordinary_main_saves_rust_before_publish_returns() {
        use crate::business::check_business;
        let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
        let expected = format!("{prefix}fn main(){{\n{PAIR_BODY}}}\n");
        let trusted = format!("{prefix}fn main(){{\n}}\n");
        let at = expected.rfind(",v0,").unwrap()+1;
        let line = 1 + expected[..at].bytes().filter(|&b| b == b'\n').count();
        let (rows, returned, resume) = ordinary_parse_return();
        let writes = returned - 197 - 1; // exclude the final Get
        let entry = 189 + writes + ROW_TICKS*(rows.len()/11) + 112 + MACHINE_TICKS;
        let save = entry + 2 + 1 + 2*(2+3) + 2; // buf, store, two appends, two loads
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let publish = front_id(&fs, "fn publish ");
        let reversed = COMPILER.replacen("name prefix cat name ext cat", "name ext cat name prefix cat", 1);
        let bad = source::parse(reversed.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&bad, &PRIMITIVES).unwrap();
        // The same arguments and next allocation can yield two different names.
        let before = |fs: &[Function], code: &str| {
            let (vm, args, err) = ordinary_render(interpreter(fs, entry-3), code, PAIR_SOURCE);
            assert_eq!(err, format!("fn {render}, source byte {}: tick limit exceeded while entering function",
                fs[render].code[70].pos));
            let &[stem, ext, data] = args.as_slice() else { panic!("publish arguments {args:?}"); };
            assert_eq!((vm.stats.ticks, vm.fuel), (entry-3, 0));
            assert_eq!(vm.bytes(stem.value).unwrap(), b"program");
            assert_eq!(vm.bytes(ext.value).unwrap(), b".rs");
            assert_eq!(vm.bytes(data.value).unwrap(), expected.as_bytes());
            assert!(vm.files.rust.is_none() && vm.files.nodes.is_none());
            eprintln!("ticks={} args={args:?} content={} {err}", vm.stats.ticks, expected.len());
            (vm.stats.instructions as usize-1, [stem, ext, data, literal(vm.heap.buffers().len() as u64)])
        };
        let inputs = before(&fs, COMPILER);
        assert_eq!(before(&bad, &reversed), inputs);
        let (call, [stem, ext, data, name]) = inputs;
        for (extra, pc, depth, wrong) in [
            (0, 10, 2, false), (1, 10, 2, false), (2, 10, 1, false),
            (4, 10, 0, true), (3, 11, 0, false), (8, 14, 0, false),
        ] {
            let (program, code) = if wrong { (&bad, reversed.as_str()) } else { (&fs, COMPILER) };
            let mut input = interpreter(program, save+extra);
            if extra == 3 {
                input.stats.selector = Some(SelectorTrace {
                    parent: render, parent_frame_start: 116, cuts: vec![36, 65, 66, 70], steps: Vec::new(),
                });
            }
            let (vm, stack, err) = ordinary_render(input, code, PAIR_SOURCE);
            if extra == 3 {
                ordinary_tail_through_first_save(&vm, &rows, resume, call, &[stem, ext, data], entry, save);
            }
            assert_eq!(vm.stats.instructions as usize-1, call+1+pc);
            let why = if wrong { "unexpected self output name" } else { "tick limit exceeded" };
            assert_eq!(err, format!("fn {publish}, source byte {}: {why}", program[publish].code[pc].pos));
            let left = usize::from(wrong);
            assert_eq!((vm.stats.ticks, vm.fuel), (save+extra-left, left));
            assert_eq!(stack, [name, data][..depth]);
            assert_eq!(vm.bytes(stem.value).unwrap(), b"program");
            assert_eq!(vm.bytes(ext.value).unwrap(), b".rs");
            let label = vm.bytes(name.value).unwrap();
            assert_eq!(label, if wrong { b".rsprogram" } else { b"program.rs" });
            let content = vm.bytes(data.value).unwrap();
            // save takes a snapshot. Only the subsequent cut clears its source.
            assert_eq!(content, if pc == 14 { &[][..] } else { expected.as_bytes() });
            if pc == 10 { assert!(vm.files.rust.is_none() && vm.files.nodes.is_none()); }
            else {
                assert!(vm.files.nodes.is_none());
                let saved = vm.files.rust.as_deref().unwrap();
                assert_eq!(saved, expected.as_bytes());
                // Keep the actual file fixed. The first result and the literal are both one.
                let check = |source: &[u8], goals: &[u8]| check_business(source, goals, saved, trusted.as_bytes());
                assert_eq!(check(PAIR_SOURCE, PAIR_GOALS).unwrap(), prefix.as_bytes());
                let wiring = check(b"plus 1 0 0\ntimes 1 2 0\n", PAIR_GOALS).unwrap_err();
                assert_eq!(wiring, format!("business Rust row 1: line {line}, byte {at}: expected 0x31, got 0x76"));
                let goal = check(PAIR_SOURCE, b"plus 1 0 0 1\ntimes 1 2 0 3\n").unwrap_err();
                assert_eq!(goal, "business goal row 1: K5 Rule(1)");
                // Both rows still yield 1 and 2. Only the spelling may change.
                let graph = check(PAIR_SOURCE, b"plus 1 0 0 1\nplus 0 2 0 2\n").unwrap_err();
                assert_eq!(graph, "business goal row 1: K5 Graph(1)");
                let premise = check(PAIR_SOURCE, b"plus 1 0 0 1\ntimes 2 1 0 2\n").unwrap_err();
                assert_eq!(premise, "business goal row 1: K5 Premise(1)");
                assert_eq!(check(PAIR_SOURCE, b"plus 1 0 0 1\ntimes\t+1 02 0 2\n").unwrap(), prefix.as_bytes());
                let reference = |r: &[u8]| check_business(PAIR_SOURCE, PAIR_GOALS, saved, r).unwrap_err();
                let mut changed = trusted.as_bytes().to_vec();
                changed[0] ^= 1;
                assert_eq!(reference(&changed), "trusted business prefix: line 1, byte 0: mismatch");
                assert_eq!(reference(format!("{trusted}fn main(){{\n}}\n").as_bytes()),
                    "trusted business program needs a nonempty prefix and one entry");
                assert_eq!(check(PAIR_SOURCE, PAIR_GOALS).unwrap(), prefix.as_bytes());
                eprintln!("PC={pc} saved={} buffer={} restored after {wiring}, {graph}, {premise}, {goal}",
                    saved.len(), content.len());
            }
            eprintln!("W={writes}, PC={pc}, extra={extra}, ticks={}, left={left}, stack={stack:?}, name={}, data={}, rust_saved={}, {err}",
                vm.stats.ticks, String::from_utf8(label).unwrap(), content.len(), vm.files.rust.is_some());
        }
        assert_eq!(crate::check_compiler_entry(reversed.as_bytes()).unwrap_err(),
            "compiler source: invalid main or ordered render arguments");
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
    }

    #[test]
    fn render_publish_saves_the_complete_program_and_exposes_bad_tail_bytes() {
        use crate::business::check_business;
        let src = PAIR_SOURCE;
        let goals = PAIR_GOALS;
        let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
        let trusted = format!("{prefix}fn main(){{\n}}\n");
        let body = PAIR_BODY;
        let before_close = format!("{prefix}fn main(){{\n{body}");
        let (rust, nodes, rows) = saved_render(COMPILER, src);
        assert_eq!(rust, format!("{before_close}}}\n").as_bytes());
        assert_eq!(check_business(src, goals, &rust, trusted.as_bytes()).unwrap(), prefix.as_bytes());

        let tail = "rust `}` output_line drop\n  prefix `.rs` rust publish drop";
        let line = 1 + before_close.bytes().filter(|&b| b == b'\n').count();
        let at = before_close.len();
        for (from, to, bytes, error) in [
            ("runtime `fn main(){` output_line", "runtime `fn Main(){` output_line",
             format!("{prefix}fn Main(){{\n{body}}}\n"),
             format!("business entry: line {}, byte {}: expected 0x6d, got 0x4d", line-3, prefix.len()+3)),
            // The wrong length skips initialization because "program" is nonempty.
            ("runtime len not if", "prefix len not if", format!("{body}}}\n"),
             "trusted business prefix: line 1, byte 0: mismatch".to_owned()),
            (tail, "rust `]` output_line drop\n  prefix `.rs` rust publish drop",
             format!("{before_close}]\n"),
             format!("business entry end: line {line}, byte {at}: expected 0x7d, got 0x5d")),
            (tail, "runtime `}` output_line drop\n  prefix `.rs` rust publish drop",
             before_close.clone(),
             format!("business entry end: line {line}, byte {at}: expected 0x7d, got EOF")),
            (tail, "rust `}` output_line drop\n  prefix `.rs` runtime publish drop",
             format!("{prefix}fn main(){{\n"),
             format!("business Rust row 0: line {}, byte {}: expected 0x6c, got EOF",
                 line-2, at-body.len())),
        ] {
            assert_eq!(COMPILER.matches(from).count(), 1);
            let changed = COMPILER.replacen(from, to, 1);
            let (bad, same_nodes, same_rows) = saved_render(&changed, src);
            assert_eq!((&same_nodes, &same_rows), (&nodes, &rows), "{to}");
            assert_eq!(bad, bytes.as_bytes(), "{to}");
            assert_eq!(check_business(src, goals, &bad, trusted.as_bytes()).unwrap_err(), error);
            eprintln!("{to}: {} bytes instead of {}, {error}", bad.len(), rust.len());
        }
    }

    fn clock_entry_variants() -> [(&'static str, String); 7] {
        let change = |from, to| {
            assert_eq!(COMPILER.matches(from).count(), 1, "{from}");
            COMPILER.replacen(from, to, 1)
        };
        let writer = change("nodes r append_word drop", "nodes r clock_other_append drop")
            .replacen("fn clock_board ",
                "fn clock_other_append b n | : b 33 push b n num 0 ;\nfn clock_board ", 1);
        [
            ("saturation count", change("count 28 lt if", "count 1 lt if")),
            ("node field limit", change("k 9 eq if break end", "k 10 eq if break end")),
            ("trial arguments", change("x y count clock_trials", "y y count clock_trials")),
            ("remainder writer target", writer),
            ("trial result", change("sel 65280 meet\n;\nfn clock_board",
                "sel 0 meet\n;\nfn clock_board")),
            ("trial subtraction offset", change("sel n b d 8 div_used >sel",
                "sel n b d 7 div_used >sel")),
            ("unpriced selector call", change("nodes nl drop\n    witness close cat",
                "nodes 0 line_end drop nodes nl drop\n    witness close cat")),
        ]
    }

    #[test]
    fn clock_entry_rejects_control_valid_clock_changes() {
        for (name, text) in clock_entry_variants() {
            let fs = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES)
                .unwrap_or_else(|error| panic!("{name}: {error:?}"));
            let expected = match name {
                "node field limit" | "unpriced selector call" =>
                    "compiler source: unpriced tick selector or invalid field loop",
                _ => "compiler source: invalid clock board or trial graph",
            };
            assert_eq!(crate::check_compiler_entry(text.as_bytes()).unwrap_err(), expected, "{name}");
        }
    }

    #[test]
    fn clock_entry_follows_both_scan_targets_and_their_helpers() {
        for (from,to) in [
            ("position 1 plus >position", "position 0 plus >position"),
            ("sel 65280 eq if sel return end\n    a b rem", "sel 0 eq if sel return end\n    a b rem"),
            ("prefix if sel 17920 or >sel end", "prefix if sel 17921 or >sel end"),
            ("sel 32512 eq if sel a b clock_last", "sel 32513 eq if sel a b clock_last"),
            ("kept common xor if sel 4096 or", "kept common xor if sel 8192 or"),
            ("1 count lt if sel 66 or", "1 count lt if sel 65 or"),
            ("goal sums 112 get cat\n  sound sel pairs div_board",
             "goal sums 111 get cat\n  sound sel pairs div_board"),
        ] {
            assert_eq!(COMPILER.matches(from).count(), 1, "{from}");
            let text = COMPILER.replacen(from,to,1);
            let fs = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            assert_eq!(crate::check_compiler_entry(text.as_bytes()).unwrap_err(),
                "compiler source: invalid clock board or trial graph", "{to}");
        }
    }

    #[test]
    fn clock_entry_keeps_controls_and_the_first_error() {
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let spaced = COMPILER.replacen("count 28 lt if", "count  \t28\n  lt if", 1);
        assert_ne!(spaced, COMPILER);
        crate::check_compiler_entry(spaced.as_bytes()).unwrap();
        let ordinary = COMPILER.replacen("op 1 eq if 9241421688590303745 >y end",
            "0 drop op 1 eq if 9241421688590303745 >y end", 1);
        assert_ne!(ordinary, COMPILER);
        let fs = source::parse(ordinary.as_bytes()).unwrap();
        omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
        crate::check_compiler_entry(ordinary.as_bytes()).unwrap();
        let wrong = COMPILER.replacen("x y witness sound sums pairs out nodes clock_board",
            "y y witness sound sums pairs out nodes clock_board", 1);
        let first = "compiler source: clock_board must use the checked tick dispatch and resolved row fields";
        assert_eq!(crate::check_compiler_entry(wrong.as_bytes()).unwrap_err(), first);
        let both = wrong.replacen("count 28 lt if", "count 1 lt if", 1);
        assert_eq!(crate::check_compiler_entry(both.as_bytes()).unwrap_err(), first);
        let malformed = both.replacen("count 1 lt if", "count 1 unknown_clock_word if", 1);
        let parser_error = source::parse(malformed.as_bytes()).err().unwrap();
        assert!(parser_error.ends_with("unknown word \"unknown_clock_word\""));
        assert_eq!(crate::check_compiler_entry(malformed.as_bytes()).unwrap_err(), parser_error);
    }

    #[test]
    fn clock_entry_vm_observes_rows_boards_and_ticks() {
        let src = "tick 10 5 0\n";
        let run = |text: &str| {
            let fs = source::parse(text.as_bytes()).unwrap();
            let parent = fs.iter().position(|f| text[f.pos..].starts_with("fn sel_column_proofs ")).unwrap();
            let (mut vm, mut stack) = column_input(&fs, text, src);
            let [rows, spec, proof, nodes] = [stack[0], stack[1], stack[2], stack[3]];
            let before = vm.stats.ticks;
            vm.call(fs.len() - 1, parent, ROOT_FRAME, &mut stack, |e| e).unwrap();
            assert_eq!(stack, [literal(0)]);
            let output = |handle: Word| String::from_utf8(vm.bytes(handle.value).unwrap()).unwrap();
            let (witness, sound) = clock_row_boards(&output(spec), &output(proof), "row0op14ref0x10y5z0");
            let rows = vm.heap.buffers()[rows.value as usize].clone();
            assert!(bound_parse(src.as_bytes(), &rows));
            (rows, witness, sound, output(nodes), vm.stats.ticks - before)
        };
        let (rows, witness, sound, nodes, ticks) = run(COMPILER);
        assert_eq!(nodes, "0 1 tick word64 0 10 5 0 10 5 0 1 0\n");
        eprintln!("baseline: selector ticks {ticks}, nodes {nodes:?}");
        for (name, text) in clock_entry_variants() {
            let (actual_rows, actual_witness, actual_sound, actual_nodes, actual_ticks) = run(&text);
            assert_eq!((&actual_rows, &actual_witness), (&rows, &witness), "{name}");
            let first_sound_byte = actual_sound.bytes().zip(sound.bytes()).position(|(a, b)| a != b);
            eprintln!("{name}: selector ticks {actual_ticks}, delta {}, nodes {actual_nodes:?}, first sound difference {first_sound_byte:?}",
                actual_ticks as i64 - ticks as i64);
            match name {
                "saturation count" => {
                    assert_eq!(actual_nodes, nodes);
                    assert_ne!(actual_sound, sound);
                    assert!(actual_ticks < ticks);
                }
                "node field limit" => {
                    assert_eq!(actual_nodes, "0 1 tick word64 0 10 5 0 10 5 0 1 0 0\n");
                    assert_eq!(actual_sound, sound);
                    assert_eq!(actual_ticks, ticks + 42);
                }
                "remainder writer target" => {
                    assert_eq!(actual_nodes, "0 1 tick word64 0 10 5 0 10 5 0 1!0\n");
                    assert_eq!((&actual_sound, actual_ticks), (&sound, ticks));
                }
                "trial arguments" | "trial subtraction offset" => {
                    // The final board can hide bad work in an earlier scan.
                    assert_eq!((&actual_nodes, &actual_sound), (&nodes, &sound));
                    assert!(actual_ticks < ticks, "{name}");
                }
                "trial result" => {
                    assert_eq!(actual_nodes, nodes);
                    assert_ne!(actual_sound, sound, "{name}");
                }
                "unpriced selector call" => {
                    assert_eq!((&actual_nodes, &actual_sound), (&nodes, &sound));
                    assert!(actual_ticks > ticks);
                }
                _ => unreachable!("{name}"),
            }
        }
    }

    #[test]
    fn clock_row_reaches_the_saved_nodes_through_render() {
        let src = b"tick 10 5 0\ntick 9 9 0\n";
        let good = saved_render(COMPILER,src);
        assert_eq!(good.1,b"0 1 tick word64 0 10 5 0 10 5 0 1 0\n1 2 tick word64 0 9 9 0 9 9 0 1 0\n");
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let call = "x y witness sound sums pairs out nodes clock_board";
        let wrong = COMPILER.replacen(call,"y y witness sound sums pairs out nodes clock_board",1);
        assert_ne!(wrong,COMPILER);
        assert_eq!(saved_render(&wrong,src),good);
        for (from,to) in [
            (call,"y y witness sound sums pairs out nodes clock_board"),
            (call,"x y witness sound sums pairs out witness clock_board"),
            (call,"x y witness sound sums pairs out nodes long_div"),
            ("rows at 5 plus get >x","rows at 2 plus get >x"),
            ("sound board cat\n    op 14","sound board cat y >x\n    op 14"),
            ("sound board cat\n    op 14","sound board cat witness >nodes\n    op 14"),
            ("sound board cat\n    op 14","sound board cat sound >witness\n    op 14"),
            ("nodes nl drop\n    witness close cat","nodes nl drop witness >nodes\n    witness close cat"),
            ("nodes nl drop\n    witness close cat","nodes nl drop sums >pairs\n    witness close cat"),
        ] {
            let changed = COMPILER.replacen(from,to,1);
            assert_ne!(changed,COMPILER);
            assert!(crate::check_compiler_entry(changed.as_bytes()).is_err(),"{to}");
        }
        let bad_dst = COMPILER.replacen(call,"x y witness sound sums pairs out witness clock_board",1);
        let bad = saved_render(&bad_dst,src);
        assert_eq!((bad.0,bad.2),(good.0,good.2));
        assert_eq!(bad.1,b"0 1 tick word64 0 10 5 0 10 5 0 1\n1 2 tick word64 0 9 9 0 9 9 0 1\n");
    }

    #[test]
    fn render_argument_distinguishes_zero_reference_in_saved_rust() {
        use crate::business::check_business;
        let by_ref = b"plus 0 0 0\nplus $0 1 0\n";
        let direct = b"plus 0 0 0\nplus 0 1 0\n";
        let goals = b"plus 0 0 0 0\nplus 0 1 0 1\n";
        let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
        let trusted = format!("{prefix}fn main(){{\n}}\n");
        let left = saved_render(COMPILER, by_ref).0;
        let right = saved_render(COMPILER, direct).0;
        // Both reference masks equal their row numbers in by_ref. The same
        // wrong slot becomes visible on row 1 when its mask is zero.
        let wrong = COMPILER.replacen("rust i num rust 44", "rust refs num rust 44", 1);
        assert_eq!(saved_render(&wrong, by_ref).0, left);
        let bad = saved_render(&wrong, direct).0;
        assert!(bad.ends_with(b"let v1=m_row(\"plus\",0,22,0u64,1u64,0u64);\n}\n"));
        let err = check_business(direct, goals, &bad, trusted.as_bytes()).unwrap_err();
        assert!(err.starts_with("business Rust row 1:") && err.ends_with("expected 0x31, got 0x30"));
        assert_eq!(crate::check_compiler_entry(wrong.as_bytes()).unwrap_err(),
            "compiler source: invalid main or ordered render arguments");
        for (src, rust, operand) in [(by_ref.as_slice(), &left, "v0"), (direct.as_slice(), &right, "0u64")] {
            assert_eq!(check_business(src, goals, rust, trusted.as_bytes()).unwrap(), prefix.as_bytes());
            let text = std::str::from_utf8(rust).unwrap();
            assert!(text.ends_with(&format!("let v1=m_row(\"plus\",1,22,{operand},1u64,0u64);\n}}\n")));
        }
        let at = left.iter().zip(&right).position(|(a, b)| a != b).unwrap();
        let line = 1 + left[..at].iter().filter(|&&b| b == b'\n').count();
        for (src, other, mismatch) in [
            (by_ref.as_slice(), &right, "expected 0x76, got 0x30"),
            (direct.as_slice(), &left, "expected 0x30, got 0x76"),
        ] {
            let err = check_business(src, goals, other, trusted.as_bytes()).unwrap_err();
            assert_eq!(err, format!("business Rust row 1: line {line}, byte {at}: {mismatch}"));
            println!("{err}");
        }
    }

    #[test]
    fn render_argument_reads_raw_slots_even_when_the_resolved_indices_are_equivalent() {
        use crate::business::check_business;
        // Rows 0 and 1 both give 1. Rows 2 and 3 both give 2. Replacing
        // referenced indices with the values they denote changes the graph
        // while leaving every operand value and result unchanged.
        let head = "plus 1 0 0\nplus 1 0 0\nplus 2 0 0\nplus 2 0 0\n";
        let src = format!("{head}crt $0 1 $3\ncrt 2 $3 4\n");
        let other = format!("{head}crt $1 1 $2\ncrt 2 $2 4\n");
        let goals = b"plus 1 0 0 1\nplus 1 0 0 1\nplus 2 0 0 2\nplus 2 0 0 2\ncrt 1 1 2 37\ncrt 2 2 4 14\n";
        let (before, _, true, true) = observe_parse(COMPILER, src.as_bytes()) else { panic!("parse"); };
        assert_eq!(&before[44..55], &[13, 5, 0, 1, 3, 1, 1, 2, 37, 0, 5]);
        assert_eq!(&before[55..66], &[13, 2, 2, 3, 4, 2, 2, 4, 14, 0, 6]);
        let changed = COMPILER.replacen("rows at 2 plus k plus", "rows at 5 plus k plus", 1);
        let (rust, nodes, rows) = saved_render(COMPILER, src.as_bytes());
        let (wrong, same_nodes, same_rows) = saved_render(&changed, src.as_bytes());
        assert_eq!(before, rows);
        assert_eq!(rows, same_rows);
        assert_eq!(nodes, same_nodes);
        let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
        let trusted = format!("{prefix}fn main(){{\n}}\n");
        let check = |source: &str, bytes: &[u8]| {
            check_business(source.as_bytes(), goals, bytes, trusted.as_bytes()).map(|_| ())
        };
        check(&src, &rust).unwrap();
        check(&other, &wrong).unwrap();
        let err = check(&src, &wrong).unwrap_err();
        let at = rust.iter().zip(&wrong).position(|(a, b)| a != b).unwrap();
        let line = 1 + rust[..at].iter().filter(|&&b| b == b'\n').count();
        assert_eq!(err, format!("business Rust row 4: line {line}, byte {at}: expected 0x30, got 0x31"));
        println!("{err}");
        // Reading row zero's opcode works for all four plus rows. Only
        // the first crt row reveals the stale name in the generated Rust.
        let stale = COMPILER.replacen(">i names rows at get", ">i names rows 0 get", 1);
        let (bad, same_nodes, same_rows) = saved_render(&stale, src.as_bytes());
        assert_eq!((&nodes, &rows), (&same_nodes, &same_rows));
        let err = check(&src, &bad).unwrap_err();
        let at = rust.iter().zip(&bad).position(|(a, b)| a != b).unwrap();
        assert_eq!(err, format!("business Rust row 4: line {line}, byte {at}: expected 0x63, got 0x70"));
        println!("{err}");
        assert_eq!(crate::check_compiler_entry(stale.as_bytes()).unwrap_err(),
            "compiler source: invalid main or ordered render arguments");
    }

    #[test]
    fn render_argument_entry_rejects_wrong_calls_mask_and_spelling() {
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let mut mismatches = Vec::new();
        for (from, to) in [
            ("rust i name rows at rust_row", "0 drop rust i name rows at rust_row"),
            // render PCs 39..50 compute the row number and select the opcode's name.
            ("at 11 div >i", "i 11 div >i"),
            ("at 11 div >i", "at 12 div >i"),
            ("at 11 div >i", "at 11 rem >i"),
            ("at 11 div >i", "at 11 div >at"),
            (">i names rows at get", ">i rows rows at get"),
            (">i names rows at get", ">i names names at get"),
            (">i names rows at get", ">i names rows at plus"),
            ("1 minus get >name", "0 minus get >name"),
            ("1 minus get >name", "1 plus get >name"),
            ("1 minus get >name", "1 minus plus >name"),
            ("1 minus get >name", "1 minus get >i"),
            // PCs 51..55 push the five arguments for the call at PC56.
            ("rust i name rows at rust_row", "1 i name rows at rust_row"),
            ("rust i name rows at rust_row", "rust 0 name rows at rust_row"),
            ("rust i name rows at rust_row", "rust i names rows at rust_row"),
            ("rust i name rows at rust_row", "rust i name names at rust_row"),
            ("rust i name rows at rust_row", "rust i name rows i rust_row"),
            // PCs 57..62 discard the result and step to the next row.
            ("rust_row drop at", "rust_row >at at"),
            ("rust_row drop at", "rust_row drop i"),
            ("rust_row drop at 11", "rust_row drop at 12"),
            ("rust_row drop at 11 plus", "rust_row drop at 11 minus"),
            ("rust_row drop at 11 plus >at", "rust_row drop at 11 plus >i"),
            ("rust_row drop at 11 plus >at", "rust_row drop at 11 plus >at break"),
            ("rust refs k rows", "0 drop rust refs k rows"),
            ("rows at rust_row drop", "rows at sel_tag drop"),
            ("get argument drop", "get number drop"),
            ("refs 1 slot shl meet", "refs 2 slot shl meet"),
            ("refs 1 slot shl meet", "refs 1 slot shr meet"),
            ("dst 118 push dst n num", "dst 119 push dst n num"),
            ("dst `u64` cat end 0", "dst `u65` cat end 0"),
            ("dst `u64` cat end 0", "dst `u64` cat end 1"),
            // rust_row PCs 0..5 load the selected row's reference mask.
            ("rows at 1 plus get >refs", "name at 1 plus get >refs"),
            ("rows at 1 plus get >refs", "rows i 1 plus get >refs"),
            ("rows at 1 plus get >refs", "rows at 2 plus get >refs"),
            ("rows at 1 plus get >refs", "rows at 1 minus get >refs"),
            ("rows at 1 plus get >refs", "rows at 1 plus plus >refs"),
            ("rows at 1 plus get >refs", "rows at 1 plus get >k"),
            // PCs 6..31 must emit the destination, name, row and opcode.
            ("rust `let v` cat", "1 `let v` cat"),
            ("rust `let v` cat", "rust `let w` cat"),
            ("rust i num rust `=m_row", "rust at num rust `=m_row"),
            ("`=m_row(\"` cat", "`=n_row(\"` cat"),
            ("rust name cat rust", "rust rows cat rust"),
            ("rust `\",` cat", "rust `\".` cat"),
            ("rust 44 push rust rows", "rust 45 push rust rows"),
            ("rust rows at get num", "rust rows i get num"),
            ("rust rows at get num", "rust rows at plus num"),
            ("rust rows at get num", "rust rows at get push"),
            // Still five instructions. Starting k at one skips the first operand.
            ("rust rows at get num", "1 >k rust i num"),
            // PCs 39..51 write the separator and load the four arguments.
            ("rust 44 push rust refs", "name 44 push rust refs"),
            ("rust 44 push rust refs", "rust 45 push rust refs"),
            ("rust 44 push rust refs", "rust 44 num rust refs"),
            ("rust refs k rows", "name refs k rows"),
            ("rust refs k rows", "rust i k rows"),
            ("rust refs k rows", "rust refs i rows"),
            ("rust refs k rows", "rust refs k name"),
            ("rows at 2 plus k plus", "rows i 2 plus k plus"),
            ("rows at 2 plus k plus", "rows at 5 plus k plus"),
            ("rows at 2 plus k plus", "rows at 2 minus k plus"),
            ("rows at 2 plus k plus", "rows at 2 plus i plus"),
            ("rows at 2 plus k plus", "rows at 2 plus k minus"),
            ("k plus get argument drop", "k plus plus argument drop"),
            // A valid call can still omit or repeat an operand.
            ("loop k 3 eq if break end", "loop k 2 eq if break end"),
            ("loop k 3 eq if break end", "loop i 3 eq if break end"),
            ("loop k 3 eq if break end", "loop k 3 plus if break end"),
            ("loop k 3 eq if break end", "loop k 3 eq if end break"),
            ("get argument drop", "get argument >refs"),
            ("argument drop\n    k 1 plus >k", "argument drop i 1 plus >k"),
            ("argument drop\n    k 1 plus >k", "argument drop k 2 plus >k"),
            ("argument drop\n    k 1 plus >k", "argument drop k 1 minus >k"),
            ("argument drop\n    k 1 plus >k", "argument drop k 1 plus >i"),
            ("argument drop\n    k 1 plus >k", "argument drop k 1 plus >k break"),
            // PCs 59..64 close the statement, append the newline and return.
            ("rust `);` output_line", "1 `);` output_line"),
            ("rust `);` output_line", "rust `),` output_line"),
            ("rust `);` output_line", "rust `);` append_word"),
            ("rust `);` output_line drop 0", "rust `);` output_line >k 0"),
            ("rust `);` output_line drop 0", "rust `);` output_line drop 1"),
            ("rust `);` output_line drop 0", "rust `);` output_line drop 0 drop 1"),
        ] {
            assert_eq!(COMPILER.matches(from).count(), 1);
            let code = COMPILER.replacen(from, to, 1);
            let fs = source::parse(code.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            let result = crate::check_compiler_entry(code.as_bytes());
            if !matches!(&result, Err(e) if e == "compiler source: invalid main or ordered render arguments") {
                mismatches.push((to, result));
            }
        }
        assert!(mismatches.is_empty(), "unexpected entry verdicts {mismatches:?}");
    }

    #[test]
    fn render_publish_entry_binds_the_closing_line_and_writer() {
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let expected = "compiler source: invalid main or ordered render arguments";
        let tail = "rust `}` output_line drop\n  prefix `.rs` rust publish drop";
        assert_eq!(COMPILER.matches(tail).count(), 1);
        let mut mismatches = Vec::new();
        for (pc, from, to) in [
            (63, "rust `}` output_line", "runtime `}` output_line"),
            (63, "rust `}` output_line", "src `}` output_line"),
            (64, "rust `}` output_line", "rust `]` output_line"),
            (64, "rust `}` output_line", "rust `}}` output_line"),
            (65, "rust `}` output_line", "rust `}` append_word"),
            (66, "rust `}` output_line drop", "rust `}` output_line >name"),
            (67, "prefix `.rs` rust publish", "runtime `.rs` rust publish"),
            (68, "prefix `.rs` rust publish", "prefix `.rS` rust publish"),
            (69, "prefix `.rs` rust publish", "prefix `.rs` runtime publish"),
            (69, "prefix `.rs` rust publish", "prefix `.rs` names publish"),
            (70, "prefix `.rs` rust publish", "prefix `.rs` rust suffix"),
            (70, "prefix `.rs` rust publish", "prefix `.rs` rust identifier"),
            (71, "prefix `.rs` rust publish drop", "prefix `.rs` rust publish >name"),
        ] {
            assert_eq!(tail.matches(from).count(), 1);
            let code = COMPILER.replacen(tail, &tail.replacen(from, to, 1), 1);
            let fs = source::parse(code.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            let result = crate::check_compiler_entry(code.as_bytes());
            eprintln!("PC{pc}: {to}: {result:?}");
            if result.as_ref().err().map(String::as_str) != Some(expected) {
                mismatches.push((pc, to, result));
            }
        }
        assert!(mismatches.is_empty(), "unexpected entry verdicts {mismatches:?}");
    }

    #[test]
    fn render_loop_checks_both_table_lengths_and_column_stride() {
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let render = "compiler source: invalid main or ordered render arguments";
        let columns = "compiler source: clock_board must use the checked tick dispatch and resolved row fields";
        let fields = "nodes names views rows row at node_fields drop";
        let bypass = "break nodes names views rows row at node_fields drop";
        let src = b"tick 10 5 0\n";
        let (rust, nodes, rows) = saved_render(COMPILER,src);
        assert!(!nodes.is_empty());
        assert_eq!(saved_render(&COMPILER.replacen(fields,bypass,1),src),(rust,vec![],rows));
        let mut wrong = Vec::new();
        for (from,to,expected) in [
            ("loop at rows len eq", "loop i rows len eq", render),
            ("loop at rows len eq", "loop at names len eq", render),
            ("loop at rows len eq", "loop at rows len lt", render),
            ("loop\n    at rows len eq", "loop\n    row rows len eq", columns),
            ("loop\n    at rows len eq", "loop\n    at names len eq", columns),
            ("loop\n    at rows len eq", "loop\n    at rows len lt", columns),
            ("loop\n    at rows len eq", "0 return loop\n    at rows len eq", columns),
            (fields,bypass,columns),
            (fields,"0 return nodes names views rows row at node_fields drop",columns),
            (fields,"0 if nodes names views rows row at node_fields drop end",columns),
            ("nodes nl drop\n    witness close cat", "nodes nl drop break\n    witness close cat", columns),
            ("nodes nl drop\n    witness close cat", "nodes nl drop 0 return\n    witness close cat", columns),
            ("row 1 plus >row at 11", "row 2 plus >row at 11", columns),
            ("row 1 plus >row at 11", "row 1 plus >row at 12", columns),
            ("row 1 plus >row at 11", "row 1 plus >row row 11", columns),
            ("nodes nl drop\n    witness close cat", "nodes nl drop row >at\n    witness close cat", columns),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let code = COMPILER.replacen(from,to,1);
            let fs = source::parse(code.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let result = crate::check_compiler_entry(code.as_bytes());
            if result.as_ref().err().map(String::as_str) != Some(expected) {
                wrong.push((to,result));
            }
        }
        assert!(wrong.is_empty(),"{wrong:?}");
    }

    #[test]
    fn render_passes_source_and_names_into_the_parser() {
        use omega64lang_core::{control::Local, front_guard::check_render_rows};
        let mut fs = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&fs,"fn parse ");
        let render = front_id(&fs,"fn render ");
        let parent = front_id(&fs,"fn sel_column_proofs ");
        let site = fs[render].code.iter().position(|c| c.kind == Kind::Call(parent)).unwrap();
        let guarded = |fs:&[Function]| check_render_rows(fs,parse,render,parent,site);
        let src = b"mod 11 8 0";
        let prefix = b"mod 15 8 0";
        // Give the prefix a second valid program. Buffer 2 deliberately
        // fails render's genesis-size check immediately after parse.
        let run = |fs:&[Function]| {
            omega64lang_core::procedure::check_program(fs,&PRIMITIVES).unwrap();
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let caller = fs.len()-1;
            let mut stack = vec![vm.allocate(src).unwrap(),vm.allocate(prefix).unwrap()];
            vm.call(caller,front_id(fs,"fn op_names "),ROOT_FRAME,&mut stack,|e| e).unwrap();
            stack.push(vm.allocate(&[]).unwrap());
            let table = vm.heap.buffers().len();
            let err = vm.call(caller,render,ROOT_FRAME,&mut stack,|e| e).unwrap_err();
            let cells = vm.heap.buffers()[table].clone();
            (err,cells)
        };
        assert!(guarded(&fs));
        let (err,original) = run(&fs);
        assert!(err.ends_with("column proofs require the MM0 column genesis"));
        assert!(bound_parse(src,&original));
        fs[render].code[0].kind = Kind::Local(Local::Get(1));
        let (other,wrong) = run(&fs);
        assert_eq!(err,other);
        assert!(bound_parse(prefix,&wrong) && !bound_parse(src,&wrong));
        assert_eq!((original[8],wrong[8]),(3,7));
        let wrong_source = guarded(&fs);
        fs[render].code[0].kind = Kind::Local(Local::Get(0));
        fs[render].code[1].kind = Kind::Local(Local::Get(3));
        let (missing,empty) = run(&fs);
        assert!(missing.ends_with("invalid get offset") && empty.is_empty());
        let wrong_names = guarded(&fs);
        fs[render].code[1].kind = Kind::Local(Local::Get(2));
        let wrong_arity = [parse,render].map(|id| {
            fs[id].args -= 1;
            let ok = guarded(&fs);
            fs[id].args += 1;
            ok
        });
        assert_eq!((wrong_source,wrong_names,wrong_arity),(false,false,[false,false]));
    }

    fn check_parse_frame(src: &[u8], rows: &[u64], trace: &Stats, tokens: &[(&[u8], u64, u64)]) {
        use omega64lang_core::control::Local;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let render = front_id(&fs, "fn render ");
        let Kind::Call(parse) = fs[render].code[2].kind else { panic!("parse call"); };
        // Reuse the standalone scan to stop ordinary main at the first
        // instruction after parse, or at the empty-program diagnostic.
        let budget = 197 + trace.ticks - trace.parse_start.unwrap().0;
        let mut input = interpreter(&fs, budget);
        let row = front_id(&fs, "fn parse_row ");
        let number = front_id(&fs, "fn number ");
        let digit = front_id(&fs, "fn digit ");
        let between = front_id(&fs, "fn between ");
        input.stats.parse_stacks = Some(ParseStacks {
            row, number, digit, digits: Vec::new(), inputs: Vec::new(), accumulator: Vec::new(),
            records: Vec::new(), operands: Vec::new(),
        });
        input.stats.selector = Some(SelectorTrace {
            parent: parse, parent_frame_start: 119, cuts: vec![1, 29, 35, 44, 45, 51], steps: Vec::new(),
        });
        let (vm, stack, err) = ordinary_render(input, COMPILER, src);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        assert_eq!((steps[118].id, steps[118].frame.pc), (render, 2));
        let child = ReplayFrame { pc: 0, base: 0, depth: 3 };
        assert_eq!((steps[119].id, steps[119].frame), (parse, child));
        assert_eq!(fs[parse].code[0].kind, Kind::Op(12));
        let resume = first_shallower(steps, 120);
        let end = resume.unwrap_or(steps.len());
        let neg = front_id(&fs, "fn not ");
        let numeric = |i: usize, id, start, pc, op| {
            let s = &steps[i];
            assert_eq!(fs[s.id].code[s.frame.pc].kind, Kind::Op(op));
            assert_eq!((s.id, s.frame_start, s.frame.pc), (id, start, pc), "step {i}");
            let done = s.after.unwrap();
            assert_eq!((done.next, done.end, done.ticks), (Some(pc+1), i+1, s.ticks+4));
        };
        let mut physical = trace.physical.iter();
        for (i, s) in steps[..end].iter().enumerate().skip(119) {
            if s.frame.depth != child.depth { continue; }
            assert_eq!((s.id, s.frame_start), (parse, 119));
            if s.frame.pc == 50 { assert_eq!(resume, Some(i+2)); }
            if !matches!(s.frame.pc, 4 | 13 | 26 | 30 | 38 | 43) { continue; }
            let &(pc, line, pos, count) = physical.next().unwrap();
            assert_eq!(s.frame.pc, pc);
            match pc {
                4 | 43 => {
                    let (call, at, dst) = if pc == 4 {
                        numeric(i+4, parse, 119, 8, 11);
                        (i+5, 9, if pos < src.len() as u64 { 13 } else { 11 })
                    } else {
                        (i+2, 45, if rows.is_empty() { 47 } else { 50 })
                    };
                    assert_eq!((steps[call].id, steps[call].frame_start, steps[call].frame.pc), (parse, 119, at));
                    assert_eq!(fs[parse].code[at].kind, Kind::Call(neg));
                    // Both EOF tests reach not PC2. Only this call owns this frame.
                    numeric(call+3, neg, call+1, 2, 10);
                    assert_eq!(steps[call].after.unwrap().end, call+5);
                    assert_eq!(steps[call+6].frame.pc, dst);
                    if dst == 11 { assert_eq!(steps[i+12].frame.pc, 43); }
                    eprintln!("line={line} pos={pos} pc={pc} step={i} not_eq={} next={dst}", call+3);
                }
                13 | 38 => {
                    numeric(i+2, parse, 119, pc+2, 0);
                    if pc == 38 { assert_eq!(steps[i+5].frame.pc, 4); }
                    eprintln!("line={line} pos={pos} pc={pc} add={}", i+2);
                }
                26 => assert_eq!(steps[i+4].frame.pc, if count == Some(0) { 38 } else { 30 }),
                _ => {}
            }
        }
        assert!(physical.next().is_none());
        assert!(vm.files.rust.is_none() && vm.files.nodes.is_none());
        assert_eq!(vm.stats.physical, trace.physical);
        let mut cuts = steps.iter().filter_map(|s| s.cut.as_ref().map(|c| (s.frame.pc, c)));
        let mut take = |pc| {
            let (actual, cut) = cuts.next().unwrap();
            assert_eq!(actual, pc);
            cut.stack.as_slice()
        };
        let table = take(1)[0];
        assert_eq!(table, literal(42));
        assert_eq!(vm.heap.buffers()[table.value as usize], rows);
        assert_eq!(fs[row].code[102].kind, Kind::Call(number));
        assert_eq!(fs[row].code[103].kind, Kind::Local(Local::Set(16)));
        assert!(omega64lang_core::front_guard::check_number_read(&fs, number, neg));
        let snapshots = vm.stats.parse_stacks.as_ref().unwrap();
        assert_eq!(tokens.len(), 3*(rows.len()/11));
        assert_eq!(snapshots.inputs.len(), tokens.len());
        let records = &snapshots.records;
        let mut operands = snapshots.operands.iter().copied();
        let mut digits = snapshots.digits.iter().copied();
        let mut accumulator = snapshots.accumulator.iter();
        assert_eq!(records.len(), 4*(rows.len()/11));
        let mut tails = steps.iter().enumerate().filter(|(_, s)| s.id == row && s.frame.pc == 228);
        let mut previous_eval = None;
        for (i, group) in records.chunks_exact(4).enumerate() {
            let (start, tail) = tails.next().unwrap();
            let caller = &steps[tail.frame_start-1];
            let base = 11*i;
            assert_eq!((caller.id, caller.frame.pc, caller.cut.as_ref().unwrap().stack[4].value),
                (parse, 35, rows[base+10]));
            // Nested calls can visit the same PCs. Keep only this parse_row frame.
            let frame = tail.frame_start;
            let mut visits = steps[frame..start].iter().enumerate().filter(|(_, s)|
                s.frame_start == frame && matches!(s.frame.pc, 30 | 38 | 60 | 98 | 102 | 103 | 154 | 181 | 190));
            let mut at = |pc| {
                let (offset, s) = visits.next().unwrap();
                assert_eq!((s.id, s.frame.pc), (row, pc));
                frame+offset
            };
            let mut head = at(30)+8;
            for (k, (branch, next)) in [(189, 38), (189, 38), (187, 190)].into_iter().enumerate() {
                assert_eq!(at(38), head);
                numeric(head+3, row, frame, 41, 0);
                let field = at(60);
                let args = at(98);
                let read = at(102);
                assert!(head+5 <= field && field+4 <= args);
                assert_eq!(args+4, read);
                let (entry, token, [handle, start, radix]) = &snapshots.inputs[3*i+k];
                assert_eq!(*entry, read+1);
                assert_eq!((token.as_slice(), *start, *radix), tokens[3*i+k], "entry {entry}");
                assert_eq!(token.starts_with(b"$"), rows[base+1] & (1<<k) != 0);
                // The first nested return still belongs to the number call.
                let back = first_shallower(steps, read+1).unwrap();
                let inner = (read+1..back).find(|&j| steps[j].after.unwrap().next.is_none()).unwrap();
                assert!(inner+1 < back);
                assert_eq!((steps[inner+1].id, steps[inner+1].frame_start), (number, read+1));
                assert_eq!(back, at(103));
                assert_eq!(steps[read].after.unwrap().end, back);
                let (step, raw) = operands.next().unwrap();
                assert_eq!(step, back);
                let mut cursor = *start;
                let mut point = |pc, value, expected: &[u64]| {
                    let &(j, slots, ref stack) = accumulator.next().unwrap();
                    let s = &steps[j];
                    assert_eq!((s.frame_start, s.frame.pc, slots, stack.as_slice()),
                        (*entry, pc, [*handle, cursor, value], expected), "step {j}");
                    // Set(1) at PC 50 commits the cursor for the next observation.
                    if pc == 50 { cursor = cursor.checked_add(1).unwrap(); }
                    j
                };
                let mut n = 0u64;
                let len = token.len() as u64;
                let mut reads = 0;
                // Follow the observed branch to count reads, including a leading zero.
                let exit = loop {
                    let pos = *start + reads;
                    let head = point(9, n, &[]);
                    point(10, n, &[]);
                    point(11, n, &[pos]);
                    point(12, n, &[pos, *handle]);
                    numeric(point(13, n, &[pos, len]), number, *entry, 13, 10);
                    let test = point(14, n, &[u64::from(pos == len)]);
                    let next = steps[test].after.unwrap().next.unwrap();
                    eprintln!("entry={entry} head={head} reads={reads} pos={pos} len={len} next={next}");
                    let branch = point(next, n, &[]);
                    assert_eq!(branch, head+6);
                    if next == 15 {
                        assert_eq!(pos, len);
                        break branch;
                    }
                    assert_eq!(next, 17);
                    assert!(pos < len, "step {test} continued at {pos}/{len}");
                    let byte = token[pos as usize];
                    point(18, n, &[*handle]);
                    let get = point(19, n, &[*handle, pos]);
                    numeric(get, number, *entry, 19, 14);
                    let d = u64::from(char::from(byte).to_digit(*radix as u32).unwrap());
                    let call = point(20, n, &[u64::from(byte)]);
                    assert_eq!(digits.next(), Some((call+1, u64::from(byte))));
                    // not returns to between, then between returns to this digit frame.
                    let resume = first_shallower(steps, call+1).unwrap();
                    let inner = (call+1..resume).find(|&j| steps[j].after.unwrap().next.is_none()).unwrap();
                    assert_eq!((steps[inner].id, steps[inner+1].id), (neg, between));
                    let again = first_shallower(steps, inner+1).unwrap();
                    assert_eq!(steps[again].frame_start, call+1);
                    assert!(again < resume);
                    assert_eq!(steps[call].after.unwrap().end, resume);
                    assert_eq!(point(21, n, &[d]), resume);
                    assert_eq!(digits.next(), Some((resume+1, d)));
                    eprintln!("byte={byte} call={call} inner={inner} again={again} resume={resume} digit={d}");
                    let product = n.checked_mul(*radix).unwrap();
                    let sum = product.checked_add(d).unwrap();
                    assert_eq!(digits.next(), Some((point(41, n, &[]), d)));
                    point(42, n, &[n]);
                    let mul = point(43, n, &[n, *radix]);
                    numeric(mul, number, *entry, 43, 2);
                    point(44, n, &[product]);
                    numeric(point(45, n, &[product, d]), number, *entry, 45, 0);
                    point(46, n, &[sum]);
                    let saved = point(47, sum, &[]);
                    point(48, sum, &[pos]);
                    numeric(point(49, sum, &[pos, 1]), number, *entry, 49, 0);
                    point(50, sum, &[pos+1]);
                    point(51, sum, &[]);
                    eprintln!("entry={entry} get={get} handle={handle} pos={pos} byte={byte}");
                    eprintln!("entry={entry} mul={mul} saved={saved} {n}*{radix}+{d}={sum}");
                    n = sum;
                    reads += 1;
                };
                let last = point(52, n, &[]);
                assert_eq!(last, exit+1);
                assert_eq!(point(53, n, &[n]), last+1);
                assert_eq!(back, last+2);
                assert_eq!(cursor, len);
                eprintln!("entry={entry} last={last} handle={handle} cursor={cursor}");
                assert_eq!(raw.value, n);
                let store = at(154);
                assert_eq!(operands.next(), Some((store, raw)));
                assert_eq!(raw.value, rows[base+2+k]);
                let end = at(181);
                assert_eq!(steps[end].stack_len, steps[end].frame.base);
                numeric(end+4, row, frame, 185, 10);
                eprintln!("row={i} head={head} read={read} inner={inner} back={back} store={store} \
                    token={} start={start} radix={radix} raw={} value={} end={end} via={} next={}",
                    std::str::from_utf8(token).unwrap(), raw.value, rows[base+5+k],
                    steps[end+6].frame.pc, steps[end+7].frame.pc);
                assert_eq!(steps[end+5].after.unwrap().next, Some(branch));
                assert_eq!(steps[end+6].after.unwrap().next, Some(next));
                head = end+7;
            }
            assert_eq!(at(190), head);
            assert!(visits.next().is_none());
            for (k, offset, op, cost) in [(0, 3, 0, 4), (2, 20, 25, 6)] {
                let j = start+offset;
                let step = &steps[j];
                let pc = 228+offset;
                assert_eq!((group[k].0, group[k+1].0), (j, j+1));
                assert_eq!((step.id, step.frame_start, step.frame.pc), (row, tail.frame_start, pc));
                assert_eq!(fs[row].code[pc].kind, Kind::Op(op));
                // checked_selector_frame checks each dispatch and its successor.
                assert_eq!(steps[j+1].ticks, step.ticks+cost);
                let before = group[k].1.iter().map(|w| w.value).collect::<Vec<_>>();
                let output = &group[k+1].1;
                assert_eq!(output.len(), 2);
                assert_eq!(output[0], table);
                assert!(output[1].origin.is_some());
                if k == 0 {
                    assert_eq!(before, [table.value, base as u64, 1]);
                    assert_eq!(output[1].value, base as u64+1);
                } else {
                    assert_eq!(before, [table.value, rows[base], rows[base+5], rows[base+6], rows[base+7]]);
                    assert_eq!(output[1].value, rows[base+8]);
                    assert_ne!(output[1].origin, previous_eval);
                    previous_eval = output[1].origin;
                }
                eprintln!("row={i}, pc={pc}, step={j}, cost={cost}, before={before:?}, after={output:?}");
            }
        }
        assert!(tails.next().is_none());
        assert!(operands.next().is_none());
        assert!(accumulator.next().is_none());
        assert!(digits.next().is_none());
        for &(_, line, _, count) in &trace.physical {
            let Some(n) = count else { continue; };
            assert_eq!(take(29), [literal(n as u64)]);
            if n != 0 {
                let args = take(35);
                assert_eq!((args[1], args[4].value), (table, line));
            }
        }
        assert_eq!(take(44), [table]);
        assert_eq!(take(45), [literal(rows.len() as u64)]);
        if rows.is_empty() {
            assert_eq!(resume, None);
            assert!(steps[118].after.is_none());
            assert_eq!(steps.last().unwrap().frame.pc, 48);
            assert_eq!(err, format!("fn {parse}, source byte {}: fail: empty program", fs[parse].code[48].pos));
        } else {
            let p = resume.unwrap();
            // The first PC50 belongs to fields_of. Only the outer frame reads the row table.
            let early = (120..p).find(|&i| steps[i].frame.pc == 50).unwrap();
            assert_eq!((steps[early].id, steps[early].frame.depth), (front_id(&fs, "fn fields_of "), 4));
            let read = &steps[p-2];
            assert_eq!((read.id, read.frame_start, read.frame.pc), (parse, 119, 50));
            assert_eq!(fs[read.id].code[read.frame.pc].kind, Kind::Local(Local::Get(2)));
            assert_eq!(take(51), [table]);
            assert_eq!(stack, [table]);
            assert_eq!(checked_selector_frame(&fs, steps, 119, parse, child, 197), Ok((p, budget)));
            assert_eq!((steps[p].id, steps[p].frame.pc, steps[118].after.unwrap().end), (render, 3, p));
            assert_eq!(err, format!("fn {render}, source byte {}: tick limit exceeded", fs[render].code[3].pos));
            eprintln!("nested PC50={early} outer PC50={} table={table:?}", p-2);
        }
        assert!(cuts.next().is_none());
        eprintln!("parse={parse} words={} budget={budget} resume={resume:?} {err}", rows.len());
    }

    #[test]
    fn parse_line_counter_and_field_dispatch_follow_physical_lines() {
        let src = b"# head\nplus 3 5 0\n\n\tdiv 0x10 2 0# eight\r\nmod $1 8 0";
        let (rows,trace,true,true) = observe_parse(COMPILER,src) else { panic!("original"); };
        let mut expected = Vec::new();
        for (line,pos,count) in [(1,0,0),(2,7,4),(3,18,0),(4,19,4),(5,41,4)] {
            expected.push((4,line-1,pos,None));
            expected.push((13,line-1,pos,None));
            expected.push((26,line,pos,Some(count)));
            if count > 0 { expected.push((30,line,pos,None)); }
            expected.push((38,line,pos,None));
        }
        expected.push((4,5,src.len() as u64+1,None));
        expected.push((43,5,src.len() as u64+1,None));
        assert_eq!(trace.physical,expected);
        assert_eq!([rows[10],rows[21],rows[32]],[2,4,5]);
        // The sum and quotient agree. Their eval records must still be distinct.
        assert_eq!((rows[8], rows[19]), (8, 8));
        assert_eq!((rows[24], rows[27]), (1, 8)); // $1 and its value
        check_parse_frame(src, &rows, &trace, &[
            (b"3",0,10), (b"5",0,10), (b"0",0,10),
            (b"0x10",2,16), (b"2",0,10), (b"0",0,10),
            (b"$1",1,10), (b"8",0,10), (b"0",0,10),
        ]);
        // Row ordinals are valid only after removing the comment and blank line.
        let compact = [&src[7..18], &src[19..]].concat();
        let mut dense = rows.clone();
        [dense[10], dense[21], dense[32]] = [1, 2, 3];
        assert!(bound_parse(&compact, &dense));
        assert!(!bound_parse(src, &dense));
        assert!(!bound_parse(&compact, &rows));
        assert!(bound_parse(src, &rows));

        // i and line are both zero on the first line. The instruction
        // check must distinguish them even if every write agrees.
        let from = "line 1 plus >line src i line_end";
        assert_eq!(COMPILER.matches(from).count(),1);
        let changed = COMPILER.replacen(from,"i 1 plus >line src i line_end",1);
        let first = b"plus 16 1 0";
        let (good,original,true,true) = observe_parse(COMPILER,first) else { panic!("first"); };
        // Decimal literals share the raw words of 0x10 and $1 above.
        check_parse_frame(first, &good, &original, &[(b"16",0,10), (b"1",0,10), (b"0",0,10)]);
        assert_eq!((good[2], good[3]), (rows[13], rows[24]));
        let (same,other,false,true) = observe_parse(&changed,first) else { panic!("changed"); };
        assert_eq!(good,same);
        assert_eq!(original.parse_edits,other.parse_edits);
        let next = b"# head\nplus 16 1 0";
        let (good,_,true,true) = observe_parse(COMPILER,next) else { panic!("second"); };
        let (bad,_,false,true) = run_parse_trace(&changed,next) else { panic!("offset"); };
        assert_eq!((good[10],bad[10]),(2,8));
        assert!(!bound_parse(next,&bad));
    }

    #[test]
    fn parse_line_cursor_uses_the_scanner_return_even_when_the_table_agrees() {
        for src in [b"plus 0 0 0".as_slice(), b"plus 0 0 0\n"] {
            let (words,good,true,true) = observe_parse(COMPILER,src) else { panic!("original"); };
            assert_eq!(good.physical,[(4,0,0,None),(13,0,0,None),(26,1,0,Some(4)),
                (30,1,0,None),(38,1,0,None),(4,1,11,None),(43,1,11,None)]);
            let changed = COMPILER.replacen("stop 1 plus >i","stop 2 plus >i",1);
            let (other,trace,ok,true) = observe_parse(&changed,src) else { panic!("changed"); };
            assert_eq!(words,other);
            assert_eq!(trace.physical.last(),Some(&(43,1,12,None)));
            assert!(!ok,"advancing past the successor byte must fail the caller check");
        }
        let src = b"plus 0 0 0\n#plus 3 4 0";
        let (words,_,true,true) = observe_parse(COMPILER,src) else { panic!("comment"); };
        let changed = COMPILER.replacen("stop 1 plus >i","stop 2 plus >i",1);
        let (other,_,false,true) = run_parse_trace(&changed,src) else { panic!("skipped #"); };
        assert_eq!((words.len(),other.len(),other[21]),(11,22,2));
        assert!(!bound_parse(src,&other));
    }

    #[test]
    fn parse_line_exit_tests_the_table_even_when_the_source_is_nonempty() {
        let from = "rows len not if `empty program` fail end rows";
        assert_eq!(COMPILER.matches(from).count(),1);
        let changed = COMPILER.replacen(from,"src len not if `empty program` fail end rows",1);
        for src in [b"".as_slice(), b"#", b"plus 0 0 0"] {
            let (a,words,trace,true,true) = parse_outcome(COMPILER,src) else { panic!("original"); };
            let (b,other,_,false,true) = parse_outcome(&changed,src) else { panic!("changed"); };
            assert_eq!(words,other);
            if src.starts_with(b"plus") {
                a.unwrap();
                b.unwrap();
                assert_eq!(words.len(),11);
            } else {
                assert!(words.is_empty());
                assert!(a.unwrap_err().contains("empty program"));
                check_parse_frame(src, &words, &trace, &[]);
                assert_eq!(b.is_ok(),src == b"#");
            }
        }
    }

    #[test]
    fn ordered_attempt_charges_one_test_and_only_a_successful_step() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn ordered ");
        // The second rule succeeds without changing the state. A hit must
        // still restart the scan, unless it is the last step in the part.
        for (state,cursor,steps,total,fuel,pc,rows,next_operand,next_cursor,halt) in [
            (1,0,128,256,171,65,"hit 1 0 2\n","1",2,0),
            (0,2,128,256,173,196,"hit 0 1 1\n","0",4,1),
            (1,2,128,257,297,65,"hit 1 1 1\nstep 1 1 1\n","$2",0,0),
            (1,2,255,510,295,196,"hit $253 1 1\nstep $253 1 1\n","$255",2,0),
        ] {
            let mut vm = interpreter(&fs,fuel);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            slots[5] = literal(state);
            slots[6] = vm.allocate(&[0,2,1,1]).unwrap();
            slots[8] = literal(total);
            slots[9] = literal(steps);
            slots[12] = literal(256);
            slots[13] = literal(128);
            slots[14] = vm.allocate(b"prior\n").unwrap();
            let old = if steps == 255 { "$253".to_string() } else { state.to_string() };
            slots[15] = vm.allocate(old.as_bytes()).unwrap();
            slots[16] = literal(cursor);
            let before = slots;
            let mut stack = vec![literal(42)];
            let err = vm.function(id,&mut slots,ReplayFrame {pc:65,depth:2,base:1},&mut stack).unwrap_err();
            assert_eq!(err,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[pc].pos));
            assert_eq!((vm.stats.ticks,vm.fuel),(fuel,0));
            assert_eq!(stack,[literal(42)]);
            let hit = u64::from(state == 1 && cursor == 2);
            assert_eq!((slots[5].value,slots[19].value,slots[22].value),(state,hit,halt));
            assert_eq!(slots[5].origin.is_some(),hit != 0);
            assert_eq!((slots[8].value,slots[9].value,slots[16].value),(total+1+hit,steps+hit,next_cursor));
            assert_eq!(&slots[10..15],&before[10..15]);
            assert_eq!(vm.bytes(slots[14].value).unwrap(),format!("prior\n{rows}").as_bytes());
            assert_eq!(vm.bytes(slots[15].value).unwrap(),next_operand.as_bytes());
            assert_eq!(vm.bytes(before[15].value).unwrap(),old.as_bytes());
            assert_eq!(slots[15] != before[15],hit != 0);
        }
        for (from,to) in [
            ("input stop 1 plus rules_of","input stop 2 plus rules_of"),
            ("input stop 1 plus rules_of","input i 1 plus rules_of"),
            ("rules_of >rules buf >index","rules_of >index buf >rules"),
            ("operand total first minus num","operand total stepbase minus num"),
            ("steps stepbase minus 128 eq","steps stepbase minus 127 eq"),
            ("rule 2 plus >rule","rule 1 plus >rule"),
            ("rule rules len eq","first rules len eq"),
            ("7 state a d eval >state","7 state d a eval >state"),
            ("hit if\n        total","state if\n        total"),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1,"{from}");
            assert!(crate::check_compiler_entry(COMPILER.replacen(from,to,1).as_bytes()).is_err(),"{to}");
        }
    }

    #[test]
    fn ordered_segment_accounts_for_every_reference_and_the_final_exit() {
        // PC0 of ordered to the first arrival at PC196, before the index
        // is written. The countdown fires once per unit and misses at 0.
        let run = |code:&str, initial:usize, seed:usize, final_attempt:usize| {
            let fs = source::parse(code.as_bytes()).unwrap();
            let id = fs.iter().position(|f|code[f.pos..].starts_with("fn ordered ")).unwrap();
            let split = initial == 128;
            let ticks = seed + (initial-usize::from(split))*297 + final_attempt;
            let mut vm = interpreter(&fs,ticks);
            vm.bytes = code.as_bytes();
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(format!("{initial}\n0 1\n").as_bytes()).unwrap();
            slots[1] = vm.allocate(&[]).unwrap();
            slots[2] = vm.allocate(&[]).unwrap();
            let e = vm.function(id,&mut slots,ReplayFrame {pc:0,depth:2,base:0},&mut Vec::new()).unwrap_err();
            assert_eq!(e,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[196].pos));
            assert_eq!((vm.stats.ticks,vm.fuel),(ticks,0));
            let steps = initial as u64;
            let halt = u64::from(!split);
            assert_eq!((slots[5].value,slots[8].value,slots[9].value),(0,2*steps+halt,steps));
            assert_eq!((slots[11].value,slots[12].value,slots[13].value,slots[22].value),(steps,0,0,halt));
            assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
            vm.bytes(slots[14].value).unwrap().to_vec()
        };
        let mut original = Vec::new();
        for n in [4,127,128] {
            let rows = run(COMPILER,n,if n==4 {1410} else {1694},if n==128 {295} else {173});
            let mut expected = String::new();
            let mut operand = n.to_string();
            for step in 0..n {
                expected.push_str(&format!("hit {operand} 0 1\nstep {operand} 0 1\n"));
                operand = format!("${}",2*step+1);
            }
            if n < 128 { expected.push_str(&format!("hit {operand} 0 1\n")); }
            assert_eq!(rows,expected.as_bytes());
            if n == 4 {original = rows;}
        }
        // Same row count, fuel and byte length. The first wrong operand
        // is a reference to a hit instead of the value of the last step.
        let wrong = COMPILER.replacen("operand total first minus","operand total steps minus",1);
        let changed = run(&wrong,4,1410,173);
        assert_eq!((original.len(),changed.len()),(101,101));
        let fifth = |s:&[u8]| s.split(|c|*c==b'\n').nth(4).unwrap().to_vec();
        assert_eq!(fifth(&original),b"hit $3 0 1");
        assert_eq!(fifth(&changed),b"hit $2 0 1");
        assert!(crate::check_compiler_entry(wrong.as_bytes()).is_err());
    }

    #[test]
    fn ordered_sweep_keeps_repeated_misses_and_restarts_after_an_unchanged_hit() {
        // All cases start at ordered PC0. The bytes after the repeated
        // miss and the terminal cursor distinguish a halt from a restart.
        let run = |code:&str, input:&[u8], cost:usize, pc:usize, rows:&[u8],
                   count:u64, cursor:u64, halted:u64, operand:&[u8]| {
            let fs = source::parse(code.as_bytes()).unwrap();
            let id = fs.iter().position(|f|code[f.pos..].starts_with("fn ordered ")).unwrap();
            let mut vm = interpreter(&fs,cost);
            vm.bytes = code.as_bytes();
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(input).unwrap();
            slots[1] = vm.allocate(&[]).unwrap();
            slots[2] = vm.allocate(&[]).unwrap();
            let error = vm.function(id,&mut slots,ReplayFrame {pc:0,depth:2,base:0},&mut Vec::new()).unwrap_err();
            assert_eq!(error,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[pc].pos));
            assert_eq!((vm.stats.ticks,vm.fuel),(cost,0));
            assert_eq!((slots[5].value,slots[8].value,slots[9].value),(1,count,1-halted));
            assert_eq!((slots[16].value,slots[22].value),(cursor,halted));
            assert_eq!(vm.bytes(slots[14].value).unwrap(),rows);
            assert_eq!(vm.bytes(slots[15].value).unwrap(),operand);
            assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
        };
        let restart = b"1\n0 2\n0 2\n1 1\n";
        let seed = 261 + 3 + 3*1078 + 48 + 20;
        run(COMPILER,restart,seed+2*171+297,65,
            b"hit 1 0 2\nhit 1 0 2\nhit 1 1 1\nstep 1 1 1\n",4,0,0,b"$3");
        run(COMPILER,b"1\n0 2\n0 2\n0 3\n",seed+2*171+173,196,
            b"hit 1 0 2\nhit 1 0 2\nhit 1 0 3\n",3,6,1,b"1");
        run(COMPILER,b"1\n0 2\n1 1\n0 1\n",seed+171+297,65,
            b"hit 1 0 2\nhit 1 1 1\nstep 1 1 1\n",3,0,0,b"$2");

        // Advancing by two pairs preserves the value and decision but
        // omits a real miss and changes the emitted reference.
        let wrong = COMPILER.replacen("rule 2 plus >rule","rule 4 plus >rule",1);
        run(&wrong,restart,seed+171+297,65,b"hit 1 0 2\nhit 1 1 1\nstep 1 1 1\n",3,0,0,b"$2");
        assert!(crate::check_compiler_entry(wrong.as_bytes()).is_err());
    }

    #[test]
    fn ordered_reference_preserves_the_step_not_a_literal() {
        let original = b"hit 1 0 1\nstep 1 0 1\nhit $1 0 1\n";
        for mark in ["$", "0", "!"] {
            let text = COMPILER.replacen("`$` >operand", &format!("`{mark}` >operand"), 1);
            let bytes = text.as_bytes();
            let fs = source::parse(bytes).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = bytes;
            vm.stats.host_mode = Some(2);
            vm.stats.watch_parse = fs.iter().position(|f| text[f.pos..].starts_with("fn parse "));
            vm.allocate(b"1\n0 1").unwrap();
            for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
            let err = vm.function(fs.len()-1,&mut [Word::default();64],ROOT_FRAME,&mut vec![]).unwrap_err();
            let (_,src,_) = vm.stats.parse_start.unwrap();
            let actual = vm.bytes(src.value).unwrap();
            assert_eq!(actual,format!("hit 1 0 1\nstep 1 0 1\nhit {mark}1 0 1\n").as_bytes());
            if mark == "!" {
                assert!(err.ends_with("invalid operand 1 on line 3"),"{err}");
            } else {
                assert!(err.ends_with("column proofs require the MM0 column genesis"),"{err}");
                let rows = &vm.heap.buffers()[vm.stats.parse_args[0].table as usize];
                assert_eq!(rows.len(),33);
                assert_eq!((rows[23],rows[27],rows[30]), if mark == "$" { (1,0,0) } else { (0,1,1) });
                assert!(bound_parse(&actual,rows));
                assert_eq!(bound_parse(original,rows),mark == "$");
            }
            assert_eq!(crate::check_compiler_entry(bytes).is_ok(),mark == "$","{mark}");
        }
    }

    #[test]
    fn ordered_rules_of_binds_both_fields_and_visits_the_last_line() {
        // Inspect the rows at parse entry, before the short genesis rejects
        // rendering. Both mutants still halt at state zero on these inputs.
        let (before,tail) = COMPILER.split_once("fn rules_of ").unwrap();
        let (body,after) = tail.split_once("fn transition ").unwrap();
        let mut admitted = Vec::new();
        for (from,to,input,rows) in [
            ("","","0\n0 1","hit 0 0 1\n"),
            ("fields 0 get","fields 1 get","0\n0 1","hit 0 1 1\n"),
            ("","","0\n0 1\n0 2","hit 0 0 1\nhit 0 0 2\n"),
            ("stop 1 plus","stop 4 plus","0\n0 1\n0 2","hit 0 0 1\n"),
            ("","","0\r\n0 1\r\n2\t3\n","hit 0 0 1\nhit 0 2 3\n"),
        ] {
            let changed = body.replacen(from,to,1);
            let text = format!("{before}fn rules_of {changed}fn transition {after}");
            let bytes = text.as_bytes();
            let fs = source::parse(bytes).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = bytes;
            vm.stats.host_mode = Some(2);
            vm.stats.watch_parse = fs.iter().position(|f| text[f.pos..].starts_with("fn parse "));
            vm.allocate(input.as_bytes()).unwrap();
            for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
            let err = vm.function(fs.len()-1,&mut [Word::default();64],ROOT_FRAME,&mut vec![]).unwrap_err();
            assert!(err.ends_with("column proofs require the MM0 column genesis"),"{err}");
            let (_,src,_) = vm.stats.parse_start.unwrap();
            assert_eq!(vm.bytes(src.value).unwrap(),rows.as_bytes());
            assert!(bound_parse(rows.as_bytes(),&vm.heap.buffers()[vm.stats.parse_args[0].table as usize]));
            admitted.push(crate::check_compiler_entry(bytes).is_ok());
        }
        assert_eq!(admitted,[true,false,true,false,true]);
        for (from,to) in [
            ("fields 1 get","fields 0 get"), ("0 10 err number","0 16 err number"),
            ("stop 0 fields_of","stop 1 fields_of"), ("8192 eq","8194 eq"),
            ("fields len 2 eq","fields len 3 eq"), ("rules len not","src len not"),
            ("invalid rule ","invalid rule"), ("empty rules","bad rules"),
        ] {
            assert!(body.contains(from));
            let changed = body.replacen(from,to,1);
            let text = format!("{before}fn rules_of {changed}fn transition {after}");
            assert!(crate::check_compiler_entry(text.as_bytes()).is_err(),"{to}");
        }
    }

    #[test]
    fn ordered_rule_scan_binds_raw_bytes_and_exact_dispatch_before_number() {
        // Unlike parse, rules_of calls fields_of with comments off. Check
        // the two exits before a bad decimal and a bad field count can
        // produce the same final message.
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs, "fn rules_of ");
        for (line, words, pc) in [
            ("\n7 8", vec![], 40),
            ("\t \r\n", vec![], 40),
            ("\x0c#2", vec!["#2"], 40),
            ("1 #", vec!["1", "#"], 43),
            ("1\t2#end\r\n9 8", vec!["1", "2#end"], 43),
            (" 12\x0c34 \t", vec!["12", "34"], 43),
            ("1 2 #", vec!["1", "2", "#"], 40),
            ("1 2 3 4 5 6\n", vec!["1", "2", "3", "4", "5"], 40),
        ] {
            let source = format!("0\n{line}");
            let row = line.split('\n').next().unwrap();
            let mut ticks = 20 + 30 * row.len() + if row.len() == line.len() { 11 } else { 23 };
            let mut cursor = 0;
            for (index, word) in words.iter().enumerate() {
                let blanks = row[cursor..].find(word).unwrap();
                cursor += blanks + word.len();
                ticks += 83 * blanks + 75 + 3 + 86 * word.len()
                    + if cursor == row.len() { 7 } else { 78 }
                    + 17 + if index == 4 { 10 } else { 11 };
            }
            if words.len() < 5 { ticks += 83 * (row.len() - cursor) + 7; }
            ticks += 45;
            let mut vm = interpreter(&fs, ticks);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default(); 64];
            slots[0] = vm.allocate(source.as_bytes()).unwrap();
            slots[1] = literal(2);
            slots[2] = vm.allocate(&[7, 9]).unwrap();
            let old = vm.heap.buffers().to_vec();
            let mut stack = vec![literal(42)];
            let at_line = ReplayFrame { pc: 11, depth: 2, base: 1 };
            let err = vm.function(id, &mut slots, at_line, &mut stack).unwrap_err();
            assert_eq!(err, format!("fn {id}, source byte {}: tick limit exceeded", fs[id].code[pc].pos), "{line:?}");
            assert_eq!((vm.stats.ticks, vm.fuel), (ticks, 0));
            assert_eq!(stack, [literal(42)]);
            assert_eq!(slots[1], literal(2));
            assert_eq!(slots[3].value, (row.len() + 2) as u64);
            assert_eq!(slots[4], literal(old.len() as u64));
            let heap = vm.heap.buffers();
            assert_eq!(&heap[..old.len()], old);
            assert_eq!(heap.len(), old.len() + 2 + words.len());
            assert_eq!(heap[old.len()].len(), words.len());
            for (&token, word) in heap[old.len()].iter().zip(words) {
                assert_eq!(vm.bytes(token).unwrap(), word.as_bytes());
            }
            assert_eq!(vm.bytes(slots[5].value).unwrap(), b"invalid rule 1");
        }
    }

    #[test]
    fn ordered_rule_guard_keeps_the_input_and_reports_the_first_bad_rule() {
        // Stop immediately after the branch. Neither branch has consumed
        // an operand yet, so a final error string alone cannot mask a bad jump.
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn rules_of ");
        for (prior,fields,pc) in [(0,0,40),(9,1,40),(10,2,43),(100,3,40),
                                  (4095,2,43),(4096,2,40),(4096,3,40)] {
            let mut vm = interpreter(&fs,45);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(b"7 8 #").unwrap();
            slots[2] = vm.allocate(&[2,3].repeat(prior)).unwrap();
            slots[4] = vm.allocate(&[]).unwrap();
            for &byte in &b"78#"[..fields] {
                let token = vm.allocate(&[byte]).unwrap();
                assert!(vm.heap.push(slots[4].value as usize,token.value));
            }
            let original = vm.heap.buffers().to_vec();
            let mut stack = vec![literal(42)];
            let frame = ReplayFrame {pc:21,depth:2,base:1};
            let err = vm.function(id,&mut slots,frame,&mut stack).unwrap_err();
            assert_eq!(err,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[pc].pos));
            assert_eq!((vm.stats.ticks,vm.fuel),(45,0));
            assert_eq!(stack,[literal(42)]);
            assert_eq!(&vm.heap.buffers()[..original.len()],original);
            assert_eq!(slots[5],literal(original.len() as u64));
            assert_eq!(vm.bytes(slots[5].value).unwrap(),format!("invalid rule {prior}").as_bytes());
        }
    }

    #[test]
    fn ordered_rules_of_returns_pairs_in_order_or_fails_at_the_first_bad_rule() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn rules_of ");
        let check = |input:&str,expected:&[u64],error:Option<&str>| {
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(input.as_bytes()).unwrap();
            slots[1] = literal(2);
            let mut stack = vec![literal(42)];
            let result = vm.function(id,&mut slots,ReplayFrame {pc:0,depth:2,base:1},&mut stack);
            if let Some(reason) = error {
                let err = result.unwrap_err();
                assert!(err.ends_with(reason),"{err}");
            } else {
                result.unwrap();
                assert_eq!(stack,[literal(42),slots[2]]);
                assert_eq!(slots[1].value,input.len() as u64 + u64::from(!input.ends_with('\n')));
                assert_eq!(vm.heap.buffers()[stack[1].value as usize],expected);
                assert_eq!(vm.stats.loop_visits[&fs[id].code[2].pos],expected.len()/2+1);
            }
        };
        check("0\n2 3\r\n18446744073709551615\t10",&[2,3,u64::MAX,10],None);
        check("0\n0 1\n0 2\n",&[0,1,0,2],None);
        check("0\n",&[],Some("empty rules"));
        check("0\n\n0 1",&[],Some("invalid rule 0"));
        check("0\n1 2#ignored",&[],Some("invalid rule 0"));
        check("0\n2 3\n4 5 #\n6",&[],Some("invalid rule 1"));
        check("0\n2 3\n4 18446744073709551616",&[],Some("invalid rule 1"));
        let limit = format!("0\n{}","0 1\n".repeat(4096));
        check(&limit,&[0,1].repeat(4096),None);
        check(&format!("{limit}2 3"),&[],Some("invalid rule 4096"));
    }

    #[test]
    fn ordered_initial_state_binds_untrimmed_rule_start_and_numeric_token() {
        // The guard must reject semantic changes before any ordered input
        // is processed, even if a particular first line still reads as 1.
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn ordered ");
        let read = front_id(&fs,"fn rules_of ");
        let run = |compiler: &str, input: &str, ticks: usize| {
            let program = source::parse(compiler.as_bytes()).unwrap();
            let mut vm = interpreter(&program,ticks);
            vm.bytes = compiler.as_bytes();
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(input.as_bytes()).unwrap();
            slots[1] = vm.allocate(&[]).unwrap();
            slots[2] = vm.allocate(&[]).unwrap();
            let mut stack = vec![literal(42)];
            let error = vm.function(id,&mut slots,ReplayFrame {pc:0,depth:2,base:1},&mut stack).unwrap_err();
            assert_eq!(vm.bytes(slots[0].value).unwrap(),input.as_bytes());
            assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
            (error, slots, vm.stats.ticks)
        };
        let error = |func:usize, pc:usize, reason:&str| {
            format!("fn {func}, source byte {}: {reason}",fs[func].code[pc].pos)
        };
        let lf = "1\n0 1\n";
        let crlf = "1\r\n0 1\n";
        let (err,l,t) = run(COMPILER,lf,261+1227);
        let (other,r,fee) = run(COMPILER,crlf,298+1227);
        assert_eq!(other,error(id,112,"tick limit exceeded"));
        assert_eq!((r[3].value,r[4].value,r[5].value,r[19].value,fee),(1,2,1,1,1525));
        assert_eq!(err,error(id,112,"tick limit exceeded"));
        assert_eq!((l[3].value,l[4].value,l[5].value,l[19].value,t),(1,1,1,1,1488));
        assert_eq!(run(COMPILER,"1",TICK_LIMIT).0,error(read,71,"fail: empty rules"));
        for bad in ["\n0 1","1\r","1\r\r\n0 1"," 1\n0 1","18446744073709551616\n0 1"] {
            assert!(run(COMPILER,bad,TICK_LIMIT).0.ends_with("fail: invalid initial state"),"{bad:?}");
        }
        let mutate = |from:&str,to:&str| {
            let (before,tail) = COMPILER.split_once("fn ordered ").unwrap();
            assert_eq!(tail.matches(from).count(),1);
            format!("{before}fn ordered {}",tail.replacen(from,to,1))
        };
        let changed = mutate("get 13 eq if i","get 12 eq if i");
        assert!(run(&changed,crlf,TICK_LIMIT).0.ends_with("fail: invalid initial state"));
        for (from,to) in [
            ("input 0 line_end","input 1 line_end"),
            ("i input len lt","i input len eq"),
            ("get 13 eq if i","get 12 eq if i"),
            ("input 0 i slice","input 0 stop slice"),
            ("slice 0 10 `invalid initial state`","slice 0 16 `invalid initial state`"),
            ("`invalid initial state`","`invalid state`"),
        ] {
            assert!(crate::check_compiler_entry(mutate(from,to).as_bytes()).is_err(),"{to}");
        }
    }

    #[test]
    fn ordered_rule_list_reaches_the_first_test_from_source() {
        // Start when the state parse returns. A one-digit pair costs
        // 18 for the loop test, 692 for the scan and 86 + 2*141 for
        // dispatch, decimal conversion and the back edge. EOF saves 12.
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let run = front_id(&fs, "fn ordered ");
        let read = front_id(&fs, "fn rules_of ");
        for (input, table, hit) in [
            ("1\n0 1\n", &[0, 1][..], 1),
            ("1\n0 1\n0 2", &[0, 1, 0, 2], 1),
            ("1\r\n0 2\n0 1\n", &[0, 2, 0, 1], 0),
            ("1\n0 2\n0 2\n0 1", &[0, 2, 0, 2, 0, 1], 0),
        ] {
            let count = table.len()/2;
            let ticks = 3 + count*1078 + 146 - if input.ends_with('\n') { 0 } else { 12 };
            let mut vm = interpreter(&fs, ticks);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default(); 64];
            slots[0] = vm.allocate(input.as_bytes()).unwrap();
            slots[3] = literal(1);
            slots[4] = literal(input.find('\n').unwrap() as u64);
            let old = vm.heap.buffers().to_vec();
            let n = old.len();
            let mut stack = vec![literal(42),literal(1)];
            let start = ReplayFrame { pc:38, depth:2, base:1 };
            let err = vm.function(run, &mut slots, start, &mut stack).unwrap_err();
            assert_eq!(err, format!("fn {run}, source byte {}: tick limit exceeded", fs[run].code[112].pos), "{input:?}");
            assert_eq!((vm.stats.ticks,vm.fuel),(ticks,0));
            assert_eq!(stack, [literal(42)]);
            assert_eq!(vm.stats.loop_visits[&fs[read].code[2].pos], count+1);
            assert_eq!(slots[5], literal(1));
            assert_eq!(slots[6], literal(n as u64));
            assert_eq!(slots[7], literal((n+1+4*count) as u64));
            assert_eq!(slots[23], literal((n+2+4*count) as u64));
            let heap = vm.heap.buffers();
            assert_eq!(&heap[..n],old);
            assert_eq!(heap.len(),n+7+4*count);
            assert_eq!(heap[n],table);
            assert_eq!(slots[16..19], [literal(0),literal(table[0]),literal(table[1])]);
            assert_eq!(slots[19].value,hit);
        }
    }

    #[test]
    fn ordered_head_preserves_operand_and_fetches_rule_before_hit() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn ordered ");
        for (start,fuel,state,rule,operand,a,d,hit) in [
            (49,98,129,0,"129",0,1,1),
            (65,78,0,2,"$1",0,2,0),
        ] {
            let mut vm = interpreter(&fs,fuel);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            slots[5] = literal(state);
            slots[6] = vm.allocate(&[0,1,0,2]).unwrap();
            slots[8] = literal(256);
            slots[9] = literal(128);
            slots[12] = literal(252);
            slots[14] = vm.allocate(b"earlier\n").unwrap();
            slots[15] = vm.allocate(b"$1").unwrap();
            slots[16] = literal(2);
            let prior = slots;
            let n = vm.heap.buffers().len();
            let mut stack = vec![literal(42)];
            let err = vm.function(id,&mut slots,ReplayFrame {pc:start,depth:2,base:1},&mut stack).unwrap_err();
            assert_eq!(err,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[112].pos));
            assert_eq!(stack,[literal(42)]);
            assert_eq!((vm.stats.ticks,vm.fuel),(fuel,0));
            assert_eq!(&slots[..11],&prior[..11]);
            if start == 49 {
                assert_eq!(slots[11..14],[prior[5],prior[8],prior[9]]);
                assert_eq!(slots[14..16],[literal(n as u64),literal(n as u64+1)]);
            } else {
                assert_eq!(slots[11..16],prior[11..16]);
            }
            assert_eq!(vm.bytes(slots[14].value).unwrap(),if start == 49 {b"".as_slice()} else {b"earlier\n"});
            assert_eq!(vm.bytes(slots[15].value).unwrap(),operand.as_bytes());
            assert_eq!(slots[16..19],[literal(rule),literal(a),literal(d)]);
            assert_eq!(slots[19].value,hit);
            assert_eq!(vm.heap.buffers().len(),n+if start == 49 {4} else {2});
            assert_eq!(vm.bytes(slots[20].value).unwrap(),
                format!("invalid transition at step 128 rule {}",rule/2).as_bytes());
        }
    }

    #[test]
    fn ordered_head_rejects_wrong_first_operand_or_rule_source() {
        for (from,to,expected) in [
            ("operand state num","operand state num","hit 1 0 1\nstep 1 0 1\nhit $1 0 1\n"),
            ("operand state num","operand first num","hit 0 0 1\nstep 0 0 1\nhit $1 0 1\n"),
            ("err steps num","operand steps num","hit 10 0 1\nstep 10 0 1\nhit $11 0 1\n"),
            ("rules rule get >a","rules first get >a","hit 1 0 1\nstep 1 0 1\nhit $1 0 1\n"),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let text = COMPILER.replacen(from,to,1);
            let bytes = text.as_bytes();
            let fs = source::parse(bytes).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = bytes;
            vm.stats.host_mode = Some(2);
            vm.stats.watch_parse = fs.iter().position(|f| text[f.pos..].starts_with("fn parse "));
            vm.allocate(b"1\n0 1").unwrap();
            for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
            vm.function(fs.len()-1,&mut [Word::default();64],ROOT_FRAME,&mut vec![]).unwrap_err();
            let (_,src,_) = vm.stats.parse_start.unwrap();
            assert_eq!(vm.bytes(src.value).unwrap(),expected.as_bytes());
            assert_eq!(crate::check_compiler_entry(bytes).is_ok(),from == to,"{to}");
        }
        for (from,to) in [
            ("total >first","steps >first"), ("rules rule 1 plus","rules rule 2 plus"),
            ("8 state a d valid","8 start a d valid"), ("8 state a d eval","8 state d a eval"),
            ("total 4096 eq if","steps 4096 eq if"), ("0 >rule","1 >rule"),
        ] {
            let text = COMPILER.replacen(from,to,1);
            assert!(crate::check_compiler_entry(text.as_bytes()).is_err(),"{to}");
        }
    }

    #[test]
    fn ordered_exit_writes_the_index_before_dropping_the_line_result() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn ordered ");
        let partial = b"0 0 383 0 128 1280 129 continue\n1 383 384 128 128 129 1";
        for (halted,label,drop_pc,target) in [(0,b" continue".as_slice(),242,49),(1,b" halt",236,244)] {
            for (ticks,pc) in [(23,drop_pc),(24,target)] {
                let mut vm = interpreter(&fs,ticks);
                vm.bytes = COMPILER.as_bytes();
                let mut slots = [Word::default();64];
                slots[7] = vm.allocate(partial).unwrap();
                slots[14] = vm.allocate(b"preserve this source").unwrap();
                slots[22] = literal(halted);
                slots[23] = vm.allocate(&[]).unwrap();
                assert!(vm.heap.push(slots[23].value as usize,slots[14].value));
                let before = slots;
                let mut expected = vm.heap.buffers().to_vec();
                let (live,_,charged) = vm.heap.counters();
                let mut stack = vec![literal(99)];
                let error = vm.function(id,&mut slots,ReplayFrame {pc:231,depth:2,base:1},&mut stack).unwrap_err();
                assert_eq!(error,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[pc].pos));
                assert_eq!(slots,before);
                assert_eq!(stack[0],literal(99));
                if pc == target {
                    assert_eq!((vm.stats.ticks,vm.fuel),(24,0));
                    assert_eq!(stack,[literal(99)]);
                }
                let text: Vec<u64> = label.iter().copied().map(u64::from).collect();
                expected[slots[7].value as usize].extend(&text);
                expected[slots[7].value as usize].push(10);
                expected.push(text);
                assert_eq!(vm.heap.buffers(),expected);
                let growth = 2*label.len()+1;
                assert_eq!(vm.heap.counters(),(live+growth,live+growth,charged+growth));
                assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
            }
        }
    }

    #[test]
    fn ordered_index_charges_digits_before_publishing_the_source() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn ordered ");
        // A prior part occupies slot zero. The render cursor still says
        // zero, but the stored part count makes the new rank one.
        let old = b"0 0 383 0 128 1280 129 continue\n";
        let fields = b"1 383 384 128 128 129 1";
        for (ticks,pc) in [(120,228),(125,231)] {
            let mut vm = interpreter(&fs,ticks);
            vm.bytes = COMPILER.as_bytes();
            let mut slots = [Word::default();64];
            let prev = vm.allocate(b"first source").unwrap();
            slots[7] = vm.allocate(old).unwrap();
            slots[23] = vm.allocate(&[]).unwrap();
            let table = slots[23].value as usize;
            assert!(vm.heap.push(table,prev.value));
            slots[14] = vm.allocate(b"second source").unwrap();
            for (i,n) in [(5,1),(8,767),(9,256),(11,129),(12,383),(13,128)] {
                slots[i] = literal(n);
            }
            let before = slots;
            let heap = vm.heap.buffers().to_vec();
            let (live,_,charged) = vm.heap.counters();
            let mut stack = vec![literal(99)];
            let error = vm.function(id,&mut slots,ReplayFrame {pc:196,depth:2,base:1},&mut stack).unwrap_err();
            assert_eq!(error,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[pc].pos));
            assert_eq!((vm.stats.ticks,vm.fuel),(ticks,0));
            assert_eq!(slots,before);
            assert_eq!(stack,[literal(99)]);
            let mut expected = heap;
            expected[slots[7].value as usize].extend(fields.iter().copied().map(u64::from));
            if pc == 231 { expected[table].push(slots[14].value); }
            assert_eq!(vm.heap.buffers(),expected);
            let added = fields.len()+usize::from(pc==231);
            assert_eq!(vm.heap.counters(),(live+added,live+added,charged+added));
            assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
        }
    }

    #[test]
    fn ordered_index_binds_end_state_and_segment_exit_text() {
        let run = |code:&str, initial:u64| {
            let fs = source::parse(code.as_bytes()).unwrap();
            let id = fs.iter().position(|f|code[f.pos..].starts_with("fn ordered ")).unwrap();
            let names = fs.iter().position(|f|code[f.pos..].starts_with("fn op_names ")).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = code.as_bytes();
            vm.stats.host_mode = Some(2);
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(format!("{initial}\n0 1\n").as_bytes()).unwrap();
            for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
            let mut stack = Vec::new();
            vm.call(fs.len()-1,names,ROOT_FRAME,&mut stack,|e| e).unwrap();
            slots[1] = stack.pop().unwrap();
            slots[2] = vm.allocate(&[]).unwrap();
            let error = vm.function(id,&mut slots,
                ReplayFrame { pc: 0, depth: 2, base: 0 }, &mut stack).unwrap_err();
            assert!(error.ends_with("column proofs require the MM0 column genesis"), "{error}");
            let parts = &vm.heap.buffers()[slots[23].value as usize];
            let sources = parts.iter().map(|&i| vm.bytes(i).unwrap().to_vec()).collect::<Vec<_>>();
            (vm.bytes(slots[7].value).unwrap().to_vec(),sources,vm.stats.ticks)
        };
        let mut accepted = Vec::new();
        for (n,from,to,correct,bad) in [
            (4,"index state append_word","index start append_word","0 0 9 0 4 4 0 halt\n","0 0 9 0 4 4 4 halt\n"),
            (128,"` continue` output_line","` halt` output_line",
                "0 0 256 0 128 128 0 continue\n1 256 1 128 0 0 0 halt\n",
                "0 0 256 0 128 128 0 halt\n1 256 1 128 0 0 0 halt\n"),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let changed = COMPILER.replacen(from,to,1);
            let (index,parts,ticks) = run(COMPILER,n);
            let (other,other_parts,cost) = run(&changed,n);
            assert_eq!(index,correct.as_bytes());
            assert_eq!(other,bad.as_bytes());
            assert_eq!((parts,ticks),(other_parts,cost));
            if crate::check_compiler_entry(changed.as_bytes()).is_ok() { accepted.push(to); }
        }
        assert!(accepted.is_empty(),"wrong trajectory accepted: {accepted:?}");
    }

    #[test]
    fn ordered_restarts_references_at_the_part_row_offset() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let mut vm = interpreter(&fs, TICK_LIMIT);
        vm.bytes = COMPILER.as_bytes();
        vm.stats.host_mode = Some(2);
        let mut slots = [Word::default(); 64];
        slots[0] = vm.allocate(b"129\n0 1").unwrap();
        for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
        let mut stack = Vec::new();
        vm.call(fs.len()-1, front_id(&fs,"fn op_names "), ROOT_FRAME, &mut stack, |e| e).unwrap();
        slots[1] = stack.pop().unwrap();
        slots[2] = vm.allocate(&[]).unwrap();
        // All parts are built before the first render checks the short genesis.
        let error = vm.function(front_id(&fs,"fn ordered "), &mut slots,
            ReplayFrame { pc: 0, depth: 2, base: 0 }, &mut stack).unwrap_err();
        assert!(error.ends_with("column proofs require the MM0 column genesis"), "{error}");
        let parts = &vm.heap.buffers()[slots[23].value as usize];
        assert_eq!(parts.len(), 2);
        assert_eq!(vm.bytes(slots[7].value).unwrap(),
            b"0 0 256 0 128 129 1 continue\n1 256 3 128 1 1 0 halt\n");
        // Row 257 is row 1 within part 1, even though only 128 steps preceded it.
        let second = vm.bytes(parts[1]).unwrap();
        assert_eq!(second, b"hit 1 0 1\nstep 1 0 1\nhit $1 0 1\n");
        let (rows, _, true, true) = observe_parse(COMPILER, &second) else { panic!("part 1") };
        assert_eq!(rows.len(), 3 * 11);
    }

    #[test]
    fn ordered_nested_writes_bind_actual_arguments_even_when_the_bytes_match() {
        use omega64lang_core::front_guard::RowEdit::{Other,Replace};
        // The normal self-replay host admits program.rs and program.nodes.
        // Stop at its first unsupported name, after observing the actual
        // write by parse, a deeper helper or publish.
        let source = b"hit 0 0 1\n".as_slice();
        let prefix = b"program".as_slice();
        let fields = "fn fields_of src i stop comments | fields b start :";
        let parse = "buf >rows operation_index >index";
        let save = "prefix `.rs` rust publish drop";
        let mut accepted = Vec::new();
        for (from,to,watch_prefix,edit,expected) in [
            (fields,fields,false,None,source),
            (fields,fields,true,None,prefix),
            (parse,"src 4 src 4 get put buf >rows operation_index >index",
                false,Some(Replace(4,48)),source),
            (parse,"src 4 49 put buf >rows operation_index >index",
                false,Some(Replace(4,49)),b"hit 1 0 1\n"),
            (parse,"src rewrite drop buf >rows operation_index >index",
                false,Some(Replace(4,48)),source),
            (save,"prefix rewrite drop prefix `.rs` rust publish drop",
                true,Some(Replace(4,114)),prefix),
            (fields,"fn fields_of src i stop comments | fields b start : src 4 48 put",
                false,Some(Replace(4,48)),source),
            (fields,"fn fields_of src i stop comments | fields b start : src 4 49 put",
                false,Some(Replace(4,49)),b"hit 1 0 1\n"),
            (save,"prefix `.rs` src publish drop",false,Some(Other),b""),
            (save,"prefix `.rs` prefix publish drop",true,Some(Other),b""),
            (save,"src >rust prefix `.rs` rust publish drop",false,Some(Other),b""),
            (save,"src len if prefix >rust end prefix `.rs` rust publish drop",true,Some(Other),b""),
            (save,"prefix `.rs` src relay publish drop",false,Some(Other),b""),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let mut text = COMPILER.replacen(from,to,1);
            if to.contains("rewrite") {
                text = text.replacen("fn parse src","fn rewrite x | : x 4 x 4 get put 0 ;\nfn parse src",1);
            } else if to.contains("relay") {
                text = text.replacen("fn parse src","fn relay x | : x ;\nfn parse src",1);
            }
            let fs = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let id = |s:&str| fs.iter().position(|f|text[f.pos..].starts_with(s)).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = text.as_bytes();
            vm.stats.host_mode = Some(2);
            // Only the size is consumed here. No MM0 proof is accepted.
            vm.allocate(&[]).unwrap();
            vm.allocate(&[b' ';25993]).unwrap();
            for _ in 3..=5 { vm.allocate(&[]).unwrap(); }
            let mut stack = Vec::new();
            vm.call(fs.len()-1,id("fn op_names "),ROOT_FRAME,&mut stack,|e|e).unwrap();
            let names = stack.pop().unwrap();
            let src = vm.allocate(source).unwrap();
            let stem = vm.allocate(prefix).unwrap();
            let runtime = vm.allocate(b"runtime").unwrap();
            let target = if watch_prefix { stem } else { src };
            vm.stats.parse_table = Some(target.value);
            stack.extend([src,stem,names,runtime]);
            let err = vm.call(id("fn ordered "),id("fn render "),ROOT_FRAME,&mut stack,|e|e).unwrap_err();
            let writer = id("fn publish ");
            assert_eq!(err,format!("fn {writer}, source byte {}: unexpected self output name",
                fs[writer].code[10].pos),"{to}");
            assert_eq!(vm.stats.parse_edits,edit.as_slice(),"{to}");
            assert_eq!(vm.bytes(target.value).unwrap(),expected,"{to}");
            if edit == Some(Other) {
                assert_eq!(vm.files.rust.as_deref().unwrap(),if watch_prefix { prefix } else { source },"{to}");
            }
            let checked = crate::check_compiler_entry(text.as_bytes());
            if edit.is_none() { checked.unwrap(); }
            else if checked.is_ok() { accepted.push(to); }
        }
        assert!(accepted.is_empty(),"unchecked nested writes {accepted:?}");
    }

    #[test]
    fn ordered_first_return_spans_the_whole_publication_before_counting() {
        use omega64lang_core::control::Local;
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let ordered = front_id(&fs,"fn ordered ");
        let render = front_id(&fs,"fn render ");
        let publish = front_id(&fs,"fn publish ");
        let columns = front_id(&fs,"fn sel_column_proofs ");
        // Observe these four frames only. Delegate every other call to
        // the replay VM. Its self-host file policy stays unchanged.
        type Point = (usize,usize,usize,u64,usize,u64); // function, depth, PC, index, fuel, table
        fn visit(vm:&mut Interpreter<'_>, ids:[usize;4], id:usize, mut frame:ReplayFrame,
            slots:&mut [Word;64], stack:&mut Vec<Word>, points:&mut Vec<Point>, parts:u64,
            save_slot:usize, files:&mut BTreeMap<String,Vec<u8>>) -> Result<()> {
            let code = &vm.functions[id].code;
            let mut index = None;
            loop {
                let row = code[frame.pc];
                assert!(stack_matches(stack.len()-frame.base,row.depth));
                points.push((id,frame.depth,frame.pc,
                    if vm.functions[id].slots>10 {slots[10].value} else {0},vm.fuel,
                    if vm.functions[id].slots>23 {slots[23].value} else {0}));
                if id == ids[0] && matches!(frame.pc,244|266|271|279) {
                    let scan = (slots[7].value,vm.bytes(slots[7].value)?);
                    if index.is_none() {
                        assert_eq!(frame.pc,244);
                        index = Some(scan);
                    } else {
                        assert_eq!(index,Some(scan));
                    }
                }
                match row.kind {
                    Kind::Call(child) if ids.contains(&child) => {
                        let mut local = [Word::default();64];
                        let entry = enter_function(vm.functions,id,child,frame,stack,&mut local,&mut vm.fuel)
                            .unwrap().unwrap();
                        visit(vm,ids,child,entry,&mut local,stack,points,parts,save_slot,files)?;
                    }
                    Kind::Call(child) => vm.call(id,child,frame,stack,|e|e)?,
                    Kind::Op(24) => {
                        let mut saved = None;
                        data_step(row.kind,&PRIMITIVES,vm.heap.buffers().len(),stack,slots,frame.base,
                            &mut vm.fuel,|args,n| {
                                assert_eq!(n,2);
                                saved = Some((args[0].value,args[1].value));
                                Ok::<_,()>(None)
                            }).unwrap();
                        let (filename,data) = saved.unwrap();
                        let name = String::from_utf8(vm.bytes(filename)?).unwrap();
                        if id == ids[0] {
                            assert_eq!(frame.pc,279);
                            assert_eq!(name,"trajectory");
                            assert_eq!(files.len(),5*parts as usize);
                            assert_eq!(data,slots[save_slot].value);
                            assert_eq!(data == slots[7].value,save_slot == 7);
                        } else {
                            assert_eq!(id,ids[2]);
                            assert_eq!((filename,data),(slots[3].value,slots[2].value));
                            assert!((0..parts).any(|i| ["rs","nodes","mm0","mm1","o64"].iter()
                                .any(|ext|name==format!("part{i}.{ext}"))));
                        }
                        assert!(files.insert(name,vm.bytes(data)?).is_none());
                    }
                    k @ (Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)) => {
                        let progress = vm.advance_data(
                            k, &mut slots[..vm.functions[id].slots], stack, &mut frame, code.len(),
                        )?;
                        match progress {
                            ReplayProgress::Moved => continue,
                            _ => panic!("unexpected control at {id} {}", frame.pc),
                        }
                    }
                    _ => {}
                }
                match vm.trace.dispatch(stack,&mut frame,code.len(),&mut vm.fuel,row.kind)? {
                    ReplayProgress::Moved => {}
                    ReplayProgress::Returned => return Ok(()),
                    _ => panic!("unexpected control at {id} {}",frame.pc),
                }
            }
        }
        let run = |fuel,parts,fs:&[Function],bytes:&[u8],save_slot| {
            let mut vm = interpreter(fs,TICK_LIMIT);
            vm.bytes = bytes;
            vm.stats.host_mode = Some(2);
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(if parts==1 {b"0\n0 1"} else {b"128\n0 1"}).unwrap();
            // Render tests the length alone. This fixture is not an MM0 acceptance.
            vm.allocate(&[b' ';25993]).unwrap();
            for _ in 3..=5 { vm.allocate(&[]).unwrap(); }
            let mut stack = vec![];
            vm.call(fs.len()-1,front_id(fs,"fn op_names "),ROOT_FRAME,&mut stack,|e|e).unwrap();
            slots[1] = stack.pop().unwrap();
            slots[2] = vm.allocate(&[]).unwrap();
            let mut points = vec![];
            vm.fuel = fuel;
            let mut files = BTreeMap::new();
            let result = visit(&mut vm,[ordered,render,publish,columns],ordered,ReplayFrame {depth:2,..ROOT_FRAME},
                &mut slots,&mut stack,&mut points,parts,save_slot,&mut files);
            assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
            if parts==2 { assert!(files["part0.o64"].starts_with(b"hit 128 0 1\n")); }
            assert_eq!(files[&format!("part{}.o64",parts-1)],b"hit 0 0 1\n");
            assert_eq!(files.len(),5*parts as usize + usize::from(result.is_ok()));
            assert!(vm.bytes(slots[14].value).unwrap().is_empty());
            (points,result,files)
        };
        let original = |fuel,parts| run(fuel,parts,&fs,COMPILER.as_bytes(),7);
        let (points,result,one) = original(TICK_LIMIT,1);
        result.unwrap();
        assert_eq!(one["trajectory"],b"0 0 1 0 0 0 0 halt\n");
        let call = points.iter().position(|p| (p.0,p.2) == (ordered,265)).unwrap();
        let r = call+1+points[call+1..].iter().position(|p|p.1 == 2).unwrap();
        assert_eq!((points[r].0,points[r].2),(ordered,266));
        assert!(points[call+1..r].iter().all(|p|p.1 > 2));
        assert_eq!(points[call+1..r].windows(2).filter(|w|
            (w[0].0,w[0].1,w[0].2,w[1].0,w[1].1) == (publish,4,15,render,3)).count(),4);
        let tail:Vec<_> = points[r..].iter().map(|p|(p.0,p.1,p.2)).collect();
        let expected:Vec<_> = (266..=270).map(|pc|(ordered,2,pc))
            .chain((0..16).map(|pc|(publish,3,pc)))
            .chain((271..=276).chain(244..=250).chain(277..=281).map(|pc|(ordered,2,pc))).collect();
        assert_eq!(tail,expected);
        assert_eq!(points[r+22].2,272);
        assert!(points[r..=r+25].iter().all(|p|p.3 == 0));
        assert_eq!(points[r+26].3,1);
        // Stop before the writer's final push, before the caller's
        // drop, then exactly at the first counter load (PC272).
        for end in [r+19,r+21,r+22] {
            let (short,error,_) = original(TICK_LIMIT-points[end].4,1);
            assert_eq!(error.unwrap_err(),"tick limit exceeded");
            assert_eq!(short.len(),end+1);
            let last = short.last().unwrap();
            assert_eq!(last.4,0);
            assert_eq!((last.0,last.1,last.2) == (ordered,2,272),end == r+22);
            assert!(short.iter().zip(&points).all(|(a,b)|(a.0,a.1,a.2,a.3,a.5) == (b.0,b.1,b.2,b.3,b.5)));
        }
        // A later PC272 at the same depth can still refer to the same table.
        let (trace,done,mut files) = original(TICK_LIMIT,2);
        done.unwrap();
        let pcs = |pc| trace.iter().enumerate().filter_map(|(n,p)|
            ((p.0,p.1,p.2)==(ordered,2,pc)).then_some(n)).collect::<Vec<_>>();
        let (begin,end) = (pcs(265),pcs(272));
        assert_eq!((begin.len(),end.len()),(2,2));
        let table = trace[begin[0]].5;
        assert!(table>5 && end[0]<begin[1]);
        // PC237 exits the scan. PC276 returns to the very same header
        // after the first publication, with the same table and a new index.
        let index = pcs(244);
        assert_eq!(index.len(),3);
        assert_eq!((trace[index[2]].3,trace[index[2]].5),(2,table));
        let (first_head,second_head) = (index[0],index[1]);
        assert!(first_head<begin[0] && end[0]<second_head && second_head<begin[1]);
        assert_eq!((trace[first_head-1].2,trace[second_head-1].2),(237,276));
        assert_eq!((trace[first_head].3,trace[first_head].5),(0,table));
        assert_eq!((trace[second_head].3,trace[second_head].5),(1,table));
        let startup = &trace[..first_head];
        assert!(startup.windows(2).any(|w| (w[0].1,w[0].2,w[1].1,w[1].2)==(2,243,2,49)));
        assert!(startup.iter().any(|p| (p.0,p.1,p.2)==(ordered,2,48)
            && fs[p.0].code[p.2].kind == Kind::Local(Local::Set(23))));
        assert!(startup.iter().filter(|p|p.1==2).all(|p|
            p.0==ordered && p.2<244 && p.3==0 &&
            !matches!(fs[p.0].code[p.2].kind, Kind::Local(Local::Set(10))
                | Kind::Return | Kind::Finish)));
        let first = |i:usize,j:usize| trace[i..j].iter().all(|p|(p.1,p.2)!=(2,272));
        assert!(!first(begin[0],end[1]));
        for i in 0..2 {
            let (a,b) = (begin[i],end[i]);
            assert!(a<b && first(a,b));
            assert!(trace[a..b].iter().filter(|p|p.1==2).all(|p|
                !matches!(fs[p.0].code[p.2].kind, Kind::Local(Local::Set(10|23))
                    | Kind::Return | Kind::Finish)));
            assert!(trace[a..=b].iter().all(|p|p.1>2 ||
                (p.0,p.1,p.3,p.5)==(ordered,2,i as u64,table)));
            assert!(trace[a..b].iter().any(|p| (p.0,p.1)==(render,3) &&
                fs[render].code[p.2].kind == Kind::Local(Local::Set(10))));
            assert!(trace[a..b].windows(2).any(|w| (w[0].0,w[0].1)==(columns,4) &&
                fs[columns].code[w[0].2].kind == Kind::Local(Local::Set(23)) &&
                w[1].0==columns && w[1].5>table));
            assert_eq!((trace[b-22].0,trace[b-22].1,trace[b-22].2),(ordered,2,266));
            assert_eq!((trace[b+3].2,trace[b+3].3,trace[b+3].5),(275,i as u64,table));
            assert_eq!((trace[b+4].2,trace[b+4].3,trace[b+4].5),(276,i as u64+1,table));
        }
        // Change only PC278. The input is another valid buffer, so the VM
        // can finish all ten part saves and still deliver the wrong bytes.
        let from = "`trajectory` index save";
        assert_eq!(COMPILER.matches(from).count(),1);
        let changed = COMPILER.replacen(from,"`trajectory` input save",1);
        let other = source::parse(changed.as_bytes()).unwrap();
        let (_,result,mut altered) = run(TICK_LIMIT,2,&other,changed.as_bytes(),0);
        result.unwrap();
        let good = files.remove("trajectory").unwrap();
        let bad = altered.remove("trajectory").unwrap();
        assert_eq!(files,altered);
        assert_eq!(good,b"0 0 256 0 128 128 0 continue\n1 256 1 128 0 0 0 halt\n");
        assert_eq!(bad,b"128\n0 1");
        assert_eq!(good.iter().zip(&bad).position(|(a,b)|a!=b),Some(0));
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        assert_eq!(crate::check_compiler_entry(changed.as_bytes()).unwrap_err(),
            "compiler source: invalid main or ordered render arguments");
    }

    #[test]
    fn ordered_publish_binds_source_slot_and_clears_only_saved_data() {
        // Stop immediately before calling publish. The self-replay host
        // accepts only program.rs and program.nodes, not partN.o64.
        for (from,to,data,ext) in [
            ("src publish drop part","src publish drop part",b"hit 0 0 1\n".as_slice(),".o64"),
            ("src publish drop part","index publish drop part",b"trajectory row\n",".o64"),
            ("`.o64` src publish","`.o65` src publish",b"hit 0 0 1\n",".o65"),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let text = COMPILER.replacen(from,to,1);
            let fs = source::parse(text.as_bytes()).unwrap();
            let id = fs.iter().position(|f| text[f.pos..].starts_with("fn ordered ")).unwrap();
            let mut vm = interpreter(&fs,5);
            vm.bytes = text.as_bytes();
            let mut slots = [Word::default();64];
            slots[7] = vm.allocate(b"trajectory row\n").unwrap();
            slots[14] = vm.allocate(b"hit 0 0 1\n").unwrap();
            slots[21] = vm.allocate(b"part2").unwrap();
            let mut stack = vec![literal(99),literal(0)];
            let error = vm.function(id,&mut slots,
                ReplayFrame {pc:266,depth:2,base:1},&mut stack).unwrap_err();
            assert_eq!(error,format!("fn {id}, source byte {}: tick limit exceeded while entering function",fs[id].code[270].pos));
            assert_eq!(stack.len(),4);
            assert_eq!(stack[..2],[literal(99),slots[21]]);
            assert_eq!(vm.bytes(stack[2].value).unwrap(),ext.as_bytes());
            assert_eq!(vm.bytes(stack[3].value).unwrap(),data);
            assert_eq!(crate::check_compiler_entry(text.as_bytes()).is_ok(),from == to,"{to}");
        }

        // Exercise the shared writer with a name admitted by this host.
        // The saved bytes must be captured before the destructive cut.
        let original = "name data save data 0 cut";
        assert_eq!(COMPILER.matches(original).count(),1);
        for (to,saved,prefix,data) in [
            (original,b"source".as_slice(),b"program".as_slice(),b"".as_slice()),
            ("name prefix save data 0 cut",b"program",b"program",b""),
            ("name data save prefix 0 cut",b"source",b"",b"source"),
            ("name data save data 1 cut",b"source",b"program",b"s"),
        ] {
            let text = COMPILER.replacen(original,to,1);
            let fs = source::parse(text.as_bytes()).unwrap();
            let id = fs.iter().position(|f|text[f.pos..].starts_with("fn publish ")).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = text.as_bytes();
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(b"program").unwrap();
            slots[1] = vm.allocate(b".rs").unwrap();
            slots[2] = vm.allocate(b"source").unwrap();
            let later = vm.allocate(b"unread").unwrap();
            vm.function(id,&mut slots,ReplayFrame {pc:0,depth:2,base:0},&mut Vec::new()).unwrap();
            assert_eq!(vm.files.rust.as_deref().unwrap(),saved);
            assert_eq!(vm.bytes(slots[0].value).unwrap(),prefix);
            assert_eq!(vm.bytes(slots[1].value).unwrap(),b".rs");
            assert_eq!(vm.bytes(slots[2].value).unwrap(),data);
            assert_eq!(vm.bytes(later.value).unwrap(),b"unread");
            assert_eq!(crate::check_compiler_entry(text.as_bytes()).is_ok(),to == original,"{to}");
        }
        // Even another valid three-argument function isn't the part writer.
        for (from,to) in [
            ("src publish drop part","src suffix drop part"),
            ("name ext cat name data save","name prefix cat name data save"),
            ("render drop prefix `.o64`","render drop index `.o64`"),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let text = COMPILER.replacen(from,to,1);
            let fs = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            assert_eq!(crate::check_compiler_entry(text.as_bytes()).unwrap_err(),
                "compiler source: invalid main or ordered render arguments","{to}");
        }
    }

    #[test]
    fn ordered_publish_name_needs_its_own_write_range() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let publish = front_id(&fs,"fn publish ");
        for protect in [false,true] {
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let src = vm.allocate(b"hit 0 0 1\n").unwrap();
            let end = vm.heap.buffers().len();
            let prefix = vm.allocate(b"part0").unwrap();
            assert_eq!(prefix.value as usize,end);
            let limit = if protect { end+1 } else { end };
            vm.stats.fields = Some((src.value,limit));
            let mut edit = vec![prefix,literal(0),literal(b'x' as u64)];
            let result = vm.step(Kind::Op(15),0,&mut [],&mut edit);
            if protect {
                assert_eq!(result.unwrap_err(),format!("write to fields [{}, {limit}) by Op(15)",src.value));
            } else { result.unwrap(); }
            let ext = vm.allocate(b".o64").unwrap();
            let name = vm.heap.buffers().len() as u64;
            let mut args = vec![prefix,ext,src];
            let err = vm.call(fs.len()-1,publish,ROOT_FRAME,&mut args,|e|e).unwrap_err();
            assert!(err.ends_with("unexpected self output name"),"{err}");
            assert_eq!(vm.bytes(name).unwrap(),if protect { b"part0.o64" } else { b"xart0.o64" });
            assert_eq!(vm.bytes(src.value).unwrap(),b"hit 0 0 1\n");
            assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
        }
    }

    #[test]
    fn ordered_publish_stops_at_the_first_write_or_host_error() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let publish = front_id(&fs,"fn publish ");
        let data = b"hit 128 0 1\n";
        // Stop on the fresh name, reject a duplicate at save, stop at
        // the destructive cut, or protect only the following source.
        for stop in [4,10,13,16] {
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = COMPILER.as_bytes();
            let prefix = vm.allocate(b"program").unwrap();
            let ext = vm.allocate(b".rs").unwrap();
            let src = vm.allocate(data).unwrap();
            let next = vm.allocate(b"hit 129 0 1\n").unwrap();
            let name = vm.heap.buffers().len();
            if stop == 10 { vm.files.rust = Some(b"prior".to_vec()); }
            let range = match stop {
                4 => (name as u64,name+1),
                13 => (src.value,name),
                _ => (next.value,name),
            };
            vm.stats.fields = Some(range);
            let mut stack = vec![literal(99),prefix,ext,src];
            let result = vm.call(fs.len()-1,publish,ROOT_FRAME,&mut stack,|e| e);
            if stop < 16 {
                let at = &fs[publish].code[stop];
                let reason = if stop == 10 { "duplicate self output program.rs".to_string() }
                    else { format!("write to fields [{}, {}) by {:?}",range.0,range.1,at.kind) };
                assert_eq!(result.unwrap_err(),format!("fn {publish}, source byte {}: {reason}",at.pos));
            } else {
                result.unwrap();
                assert_eq!(stack,[literal(99),literal(0)]);
            }
            assert_eq!(vm.bytes(name as u64).unwrap(),if stop == 4 { b"".as_slice() } else { b"program.rs" });
            assert_eq!(vm.files.rust.as_deref(),match stop {
                4 => None, 10 => Some(b"prior".as_slice()), _ => Some(data.as_slice()),
            });
            assert_eq!(vm.bytes(src.value).unwrap(),if stop == 16 { b"".as_slice() } else { data });
            assert_eq!(vm.bytes(next.value).unwrap(),b"hit 129 0 1\n");
        }
    }

    #[test]
    fn ordered_unread_write_guard_catches_equal_length_changes_before_parse() {
        // Exercise the real writer with an output name accepted by the
        // replay host. Put the next source immediately after this one.
        let original = "name data save data 0 cut";
        let next = b"hit 128 0 1\n";
        for (tail,expected) in [
            ("",next.as_slice()),
            (" data 1 plus 6 57 put",b"hit 129 0 1\n"),
            (" data 1 plus 6 56 put",next),
            (" data 1 plus 0 cut",b""),
        ] {
            let text = COMPILER.replacen(original,&format!("{original}{tail}"),1);
            let fs = source::parse(text.as_bytes()).unwrap();
            let id = |s:&str| fs.iter().position(|f|text[f.pos..].starts_with(s)).unwrap();
            let main = fs.len()-1;
            let publish = id("fn publish ");
            let parse = id("fn parse ");
            assert_eq!(crate::check_compiler_entry(text.as_bytes()).is_ok(),tail.is_empty());
            for guard in [false,true] {
                let mut vm = interpreter(&fs,TICK_LIMIT);
                vm.bytes = text.as_bytes();
                let mut stack = Vec::new();
                vm.call(main,id("fn op_names "),ROOT_FRAME,&mut stack,|e| e).unwrap();
                let names = stack.pop().unwrap();
                let prefix = vm.allocate(b"program").unwrap();
                let ext = vm.allocate(b".rs").unwrap();
                let src = vm.allocate(b"hit 256 0 1\n").unwrap();
                let later = vm.allocate(next).unwrap();
                let end = vm.heap.buffers().len();
                assert_eq!(later.value,src.value+1);
                vm.stats.fields = guard.then_some((src.value+1,end));
                stack.extend([prefix,ext,src]);
                let result = vm.call(main,publish,ROOT_FRAME,&mut stack,|e| e);
                assert_eq!(vm.files.rust.as_deref().unwrap(),b"hit 256 0 1\n");
                assert!(vm.bytes(src.value).unwrap().is_empty());
                if guard && !tail.is_empty() {
                    let error = result.unwrap_err();
                    assert!(error.contains(&format!("write to fields [{}, {end})",later.value)),"{error}");
                    assert_eq!(vm.bytes(later.value).unwrap(),next);
                    continue;
                }
                result.unwrap();
                assert_eq!(vm.bytes(later.value).unwrap(),expected);
                if expected.is_empty() { continue; }
                assert_eq!(expected.len(),next.len());
                let mut args = vec![later,names];
                vm.call(main,parse,ROOT_FRAME,&mut args,|e| e).unwrap();
                let rows = &vm.heap.buffers()[args[0].value as usize];
                assert!(bound_parse(expected,rows));
                assert_eq!(bound_parse(next,rows),expected == next);
            }
        }
    }

    #[test]
    fn ordered_render_cannot_edit_the_next_input_after_parsing() {
        use omega64lang_core::front_guard::RowEdit::{Append,Replace};
        // Let ordered allocate its own part table. Observe the second
        // source even on failure, before its first parser invocation.
        let run = |text:&str, watch:Option<u64>| {
            let fs = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let id = |s:&str| fs.iter().position(|f|text[f.pos..].starts_with(s)).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = text.as_bytes();
            vm.stats.host_mode = Some(2);
            let mut slots = [Word::default();64];
            slots[0] = vm.allocate(b"256\n0 1").unwrap();
            for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
            let mut stack = Vec::new();
            vm.call(fs.len()-1,id("fn op_names "),ROOT_FRAME,&mut stack,|e|e).unwrap();
            slots[1] = stack.pop().unwrap();
            slots[2] = vm.allocate(&[]).unwrap();
            vm.stats.parse_table = watch;
            let error = vm.function(id("fn ordered "),&mut slots,
                ReplayFrame {pc:0,depth:2,base:0},&mut stack).unwrap_err();
            assert!(error.ends_with("column proofs require the MM0 column genesis"),"{error}");
            let parts = &vm.heap.buffers()[slots[23].value as usize];
            assert_eq!(parts.len(),3);
            if let Some(handle)=watch { assert!(handle==parts[1] || handle==slots[23].value); }
            (parts[1]-parts[0],slots[23].value,parts.clone(),vm.bytes(parts[1]).unwrap(),vm.stats.parse_edits)
        };
        let (gap,table,parts,next,_) = run(COMPILER,None);
        let handle=parts[1];
        let (_,_,_,_,original) = run(COMPILER,Some(handle));
        assert!(next.starts_with(b"hit 128 0 1\n"));
        assert!(crate::check_compiler_entry(COMPILER.as_bytes()).is_ok());
        let after = "src names parse >rows";
        assert_eq!(COMPILER.matches(after).count(),1);
        let mut accepted = Vec::new();
        for (write, digit) in [
            (format!("src {gap} plus 6 57 put"),b'9'),
            (format!("src {gap} plus 6 56 put"),b'8'),
            (format!("src {gap} plus >rust rust 6 57 put"),b'9'),
        ] {
            let changed = COMPILER.replacen(after,&format!("{after} {write}"),1);
            let (actual_gap,_,actual_parts,bytes,edits) = run(&changed,Some(handle));
            assert_eq!(actual_parts,parts);
            // A same-value put is visible only in the successful write log.
            assert_eq!(edits.strip_prefix(original.as_slice()).unwrap(), &[Replace(6,digit as u64)]);
            let mut expected = next.clone();
            expected[6] = digit;
            assert_eq!(gap,actual_gap);
            assert_eq!(bytes,expected);
            if crate::check_compiler_entry(changed.as_bytes()).is_ok() { accepted.push(write); }
        }
        // The table is allocated before any source. A same-value
        // replacement preserves every handle but still counts as a write.
        let offset=parts[0]-table;
        let (_,seen,saved,_,log)=run(COMPILER,Some(table));
        assert_eq!(seen,table);
        assert_eq!(saved,parts);
        assert_eq!(log,parts.iter().copied().map(Append).collect::<Vec<_>>());
        for (word,expected) in [(format!("src {offset} minus 1 get"),parts[1]),("src".into(),parts[0])] {
            let write=format!("src {offset} minus 1 {word} put");
            let changed=COMPILER.replacen(after,&format!("{after} {write}"),1);
            let (_,t,actual,_,edits)=run(&changed,Some(table));
            assert_eq!(t,table);
            let mut wanted=parts.clone();
            wanted[1]=expected;
            assert_eq!(actual,wanted);
            assert_eq!(edits.strip_prefix(log.as_slice()).unwrap(),&[Replace(1,expected)]);
            if crate::check_compiler_entry(changed.as_bytes()).is_ok() { accepted.push(write); }
        }
        assert!(accepted.is_empty(),"unchecked writes {accepted:?}");
    }

    #[test]
    fn ordered_render_binds_the_three_output_appends_in_order() {
        let rust = "buf >rust rust runtime cat";
        let wrong_source = "buf >rust rust src cat";
        let spec = "4 >spec spec 2 cat";
        let proof = "5 >proof proof 2 cat";
        let opening = "runtime `fn main(){` output_line drop end\n  buf >rust rust runtime cat";
        let late = "end\n  buf >rust rust runtime cat runtime `fn main(){` output_line drop";
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();
        let mut admitted = Vec::new();
        for (from,to) in [
            (rust,"src >rust rust runtime cat"),
            (rust,"buf >rust src runtime cat"),
            (rust,wrong_source),
            (opening,late),
            (rust,"src >runtime buf >rust rust runtime cat"),
            (spec,"5 >spec spec 2 cat"),
            (proof,"5 >proof proof 1 cat"),
            (proof,spec),
            (spec,"4 >spec"),
            (proof,"5 >proof proof 2 cat 5 >proof proof 2 cat"),
            ("4 >spec spec 2 cat 5 >proof proof 2 cat","5 >proof proof 2 cat 4 >spec spec 2 cat"),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let text = COMPILER.replacen(from,to,1);
            let fs = source::parse(text.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let verdict = crate::check_compiler_entry(text.as_bytes());
            if to == late {
                // Moving the opening line past cat leaves the row loop at
                // PC31 but copies a runtime without the entry point.
                let src = b"plus 1 0 0\n";
                let (good, nodes, rows) = saved_render(COMPILER, src);
                let (bad, wrong_nodes, wrong_rows) = saved_render(&text, src);
                assert_eq!((wrong_nodes, wrong_rows), (nodes, rows));
                let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
                let body = "let v0=m_row(\"plus\",0,22,1u64,0u64,0u64);\n}\n";
                assert_eq!(good, format!("{prefix}fn main(){{\n{body}").as_bytes());
                assert_eq!(bad, format!("{prefix}{body}").as_bytes());
                let trusted = format!("{prefix}fn main(){{\n}}\n");
                let error = crate::business::check_business(src, b"plus 1 0 0 1\n", &bad, trusted.as_bytes()).unwrap_err();
                let line = 1 + prefix.bytes().filter(|&b| b == b'\n').count();
                assert_eq!(error, format!("business entry: line {line}, byte {}: expected 0x66, got 0x6c", prefix.len()));
                eprintln!("late entry: {} bytes instead of {}, {error}", bad.len(), good.len());
            }
            if to == late || to == wrong_source {
                eprintln!("{to}: {verdict:?}");
                assert_eq!(verdict, Err("compiler source: invalid parse or column proof arguments".into()));
            } else if verdict.is_ok() { admitted.push(to); }
        }
        assert!(admitted.is_empty(),"unchecked appends {admitted:?}");
    }

    // An empty genesis stops the first render before publication.
    fn ordered_scan<'a>(fs: &'a [Function], input: &[u8])
        -> (Interpreter<'a>, [Word; 64], String)
    {
        let id = front_id(fs, "fn ordered ");
        let names = front_id(fs, "fn op_names ");
        let mut vm = interpreter(fs, TICK_LIMIT);
        vm.bytes = COMPILER.as_bytes();
        vm.stats.host_mode = Some(2);
        let mut slots = [Word::default(); 64];
        slots[0] = vm.allocate(input).unwrap();
        for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
        let mut stack = Vec::new();
        vm.call(fs.len()-1,names,ROOT_FRAME,&mut stack,|e| e).unwrap();
        slots[1] = stack.pop().unwrap();
        slots[2] = vm.allocate(&[]).unwrap();
        let error = vm.function(id,&mut slots,
            ReplayFrame { pc: 0, depth: 2, base: 0 }, &mut stack).unwrap_err();
        assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
        (vm, slots, error)
    }

    #[test]
    fn ordered_row_limit_includes_the_final_failed_scan() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs, "fn ordered ");
        let render = fs[id].code[244].pos;
        // 4537 = 4 * 1024 + 441. Rule 2 fires four times, each after
        // a miss, adding 400 units. Both guards must still fail at zero.
        let (vm, slots, error) = ordered_scan(&fs, b"4537\n0 1\n400 1024\n");
        let parts = &vm.heap.buffers()[slots[23].value as usize];
        assert_eq!(parts.len(), 16);
        let mut rows = 0;
        let mut bytes = 0;
        for (i, &handle) in parts.iter().enumerate() {
            let src = vm.bytes(handle).unwrap();
            let expected = match i {
                3 | 6 | 9 | 12 => (257, 3369),
                13 | 14 => (256, 3344),
                15 => (252, 3294),
                _ => (256, 3346),
            };
            let mut count = 0;
            for line in src.split_inclusive(|&b| b == b'\n') {
                assert!(line.ends_with(b"\n") && line.len() <= 69);
                count += 1;
            }
            assert_eq!((count, src.len()), expected, "part {i}");
            rows += count;
            bytes += src.len();
        }
        assert_eq!((rows, bytes), (4096, 53572));
        assert_eq!((slots[8].value, slots[9].value), (4096, 2045));
        assert!(vm.bytes(parts[15]).unwrap().ends_with(b"hit $249 0 1\nhit $249 400 1024\n"));
        let index = vm.bytes(slots[7].value).unwrap();
        let records: Vec<_> = index.split_inclusive(|&b| b == b'\n').collect();
        assert_eq!((records.len(), index.len()), (16, 601));
        assert!(records[..15].iter().all(|line| line.ends_with(b" continue\n") && line.len() <= 80));
        assert_eq!(records[15], b"15 3844 252 1920 125 125 0 halt\n");
        assert!(error.ends_with("column proofs require the MM0 column genesis"), "{error}");
        assert_eq!(vm.stats.loop_visits.get(&render), Some(&1));

        // One more successful step leaves no space for the final scan.
        let (vm, slots, error) = ordered_scan(&fs, b"4538\n0 1\n400 1024\n");
        assert_eq!(error, format!("fn {id}, source byte {}: fail: row limit before halt",
            fs[id].code[104].pos));
        assert_eq!((slots[8].value, slots[9].value), (4096, 2046));
        assert!(!vm.stats.loop_visits.contains_key(&render));
        assert_eq!(vm.heap.buffers()[slots[23].value as usize].len(), 15);
    }

    #[test]
    fn ordered_exact_double_segment_finishes_with_a_separate_stop_part() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let (vm, slots, error) = ordered_scan(&fs, b"256\n0 1");
        assert!(error.ends_with("column proofs require the MM0 column genesis"), "{error}");
        let parts = &vm.heap.buffers()[slots[23].value as usize];
        assert_eq!(parts.len(), 3);
        let first = vm.bytes(parts[0]).unwrap();
        let second = vm.bytes(parts[1]).unwrap();
        let stop = vm.bytes(parts[2]).unwrap();
        assert!(first.starts_with(b"hit 256 0 1\nstep 256 0 1\n"));
        // The second complete segment restarts its source operand at the
        // segment's state. It does not continue the first segment's text.
        assert!(second.starts_with(b"hit 128 0 1\nstep 128 0 1\n"));
        assert_eq!(stop, b"hit 0 0 1\n");
        let index = vm.bytes(slots[7].value).unwrap();
        let lines = index.split(|c| *c == b'\n').filter(|line| !line.is_empty()).collect::<Vec<_>>();
        assert_eq!(lines.len(), 3);
        assert!(lines[0].ends_with(b"continue"));
        assert!(lines[1].ends_with(b"continue"));
        assert!(lines[2].ends_with(b"halt"));
        assert!(crate::check_compiler_entry(COMPILER.as_bytes()).is_ok());
    }

    #[test]
    // The caller has a live value below its working stack.
    fn ordered_transition_emits_one_line_and_charges_the_callers_drop() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let id = front_id(&fs,"fn ordered ");
        // Stop on the final drop or the very next instruction in the
        // real caller. Both traces have already returned from transition.
        for (start,label,operand,a,d) in [
            (112,"hit ","$128",0,u64::MAX),
            (148,"step ","18446744073709551615",u64::MAX,1),
        ] {
            let row = format!("{label}{operand} {a} {d}\n");
            for fuel in [66,67] {
                let mut vm = interpreter(&fs,fuel);
                vm.bytes = COMPILER.as_bytes();
                let mut slots = [Word::default();64];
                slots[14] = vm.allocate(b"older\n").unwrap();
                slots[15] = vm.allocate(operand.as_bytes()).unwrap();
                slots[17] = literal(a);
                slots[18] = literal(d);
                let before = slots;
                let n = vm.heap.buffers().len();
                let cells = vm.heap.counters().2;
                let mut stack = vec![literal(42)];
                let frame = ReplayFrame { pc:start,depth:2,base:1 };
                let err = vm.function(id,&mut slots,frame,&mut stack).unwrap_err();
                let stop = start + if fuel == 66 {6} else {7};
                assert_eq!(err,format!("fn {id}, source byte {}: tick limit exceeded",fs[id].code[stop].pos));
                assert_eq!(slots,before);
                assert_eq!(vm.bytes(slots[14].value).unwrap(),format!("older\n{row}").as_bytes());
                assert_eq!(vm.bytes(slots[15].value).unwrap(),operand.as_bytes());
                // PC 155 allocates "$" before charging for the push.
                // At zero remaining fuel this allocation is still visible.
                let extra = usize::from(start == 148 && fuel == 67);
                if extra == 1 { assert_eq!(vm.bytes((n+1) as u64).unwrap(),b"$"); }
                assert_eq!(vm.heap.buffers().len(),n+1+extra);
                assert_eq!(vm.bytes(n as u64).unwrap(),label.as_bytes());
                assert_eq!(vm.heap.counters().2,cells+row.len()+label.len()+extra);
                if fuel == 67 {
                    assert_eq!((vm.stats.ticks,vm.fuel),(67,0));
                    assert_eq!(stack,[literal(42)]);
                }
            }
        }
    }

    #[test]
    fn ordered_transition_binds_labels_operands_and_writer() {
        use omega64lang_core::{business_input::bind_parsed_rows, Layout::{Bool, Prime}};
        let original = "hit 1 0 1\nstep 1 0 1\nhit $1 0 1\n";
        let hit = "src `hit ` operand a d transition";
        let step = "src `step ` operand a d transition";
        let (before, rest) = COMPILER.split_once(hit).unwrap();
        let (between, after) = rest.split_once(step).unwrap();
        // Run each decoded program independently of its admission check.
        // Some wrong sources emit identical rows on this particular input.
        for (h,s,expected) in [
            (hit,step,original),
            ("src `hit ` operand d a transition",step,"hit 1 1 0\nstep 1 0 1\nhit $1 1 0\n"),
            (hit,"src `step ` operand d a transition","hit 1 0 1\nstep 1 1 0\nhit $1 0 1\n"),
            (step,hit,"step 1 0 1\nhit 1 0 1\nstep $1 0 1\n"),
            ("src `hit ` operand 0 d transition",step,original),
            (hit,"src `step ` operand state d transition",original),
        ] {
            let text = format!("{before}{h}{between}{s}{after}");
            let bytes = text.as_bytes();
            let fs = source::parse(bytes).unwrap();
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = bytes;
            vm.stats.host_mode = Some(2);
            vm.stats.watch_parse = fs.iter().position(|f| text[f.pos..].starts_with("fn parse "));
            vm.allocate(b"1\n0 1").unwrap();
            for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
            let err = vm.function(fs.len()-1,&mut [Word::default();64],ROOT_FRAME,&mut vec![]).unwrap_err();
            let (_,src,_) = vm.stats.parse_start.unwrap();
            assert_eq!(vm.bytes(src.value).unwrap(),expected.as_bytes());
            if h == step {
                assert!(err.ends_with("incompatible layout at operand 1 on line 3"),"{err}");
            } else {
                assert!(err.ends_with("column proofs require the MM0 column genesis"),"{err}");
                let rows = &vm.heap.buffers()[vm.stats.parse_args[0].table as usize];
                assert_eq!(bind_parsed_rows(expected.as_bytes(), rows).unwrap(), [Bool, Prime, Bool]);
                assert_eq!(bound_parse(original.as_bytes(),rows),expected == original);
            }
            assert_eq!(crate::check_compiler_entry(bytes).is_ok(),text == COMPILER,"{h} / {s}");
        }
        for (from,to) in [
            (hit,step), (step,hit), (hit,"src `hit` operand a d transition"),
            (step,"src `step ` src a d transition"),
            ("src op cat src operand cat","src operand cat src op cat"),
            ("src a append_word drop src d append_word","src d append_word drop src a append_word"),
            ("b 32 push b n num","b 33 push b n num"), ("b 10 push 0 ;","b 13 push 0 ;"),
        ] {
            let text = COMPILER.replacen(from,to,1);
            let error = crate::check_compiler_entry(text.as_bytes()).unwrap_err();
            assert_eq!(error,"compiler source: invalid main or ordered render arguments","{to}");
        }
    }

    #[test]
    fn ordered_parts_allocates_its_own_table() {
        use omega64lang_core::{control::Local::{Get,Set},front_guard::check_ordered_render};
        let run = |txt:&str| {
            let fs = source::parse(txt.as_bytes()).unwrap();
            let id = |s:&str| fs.iter().position(|f|txt[f.pos..].starts_with(s)).unwrap();
            let ordered = id("fn ordered ");
            let main = fs.len()-1;
            let code = &fs[ordered].code;
            let allowed = check_ordered_render(&fs,txt.as_bytes(),main,id("fn op_names "),ordered,id("fn render "));
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.bytes = txt.as_bytes();
            vm.stats.host_mode = Some(2);
            vm.stats.watch_parse = Some(id("fn parse "));
            vm.allocate(b"0\n0 2").unwrap();
            for _ in 2..=5 { vm.allocate(&[]).unwrap(); }
            let err = vm.function(main,&mut [Word::default();64],ROOT_FRAME,&mut vec![]).unwrap_err();
            (allowed,code[47].kind,code[48].kind,err)
        };
        let base = run(COMPILER);
        let a = run(&COMPILER.replacen("buf >index buf >parts","buf >index index >parts",1));
        let b = run(&COMPILER.replacen("buf >index buf >parts","buf >index buf >index",1));
        assert!(base.3.ends_with("column proofs require the MM0 column genesis"));
        assert!(a.3.ends_with("unknown operation on line 1"));
        assert!(b.3.ends_with("invalid buffer handle 0"));
        assert_eq!((base.1,base.2),(Kind::Op(12),Kind::Local(Set(23))));
        assert_eq!((a.1,a.2),(Kind::Local(Get(7)),Kind::Local(Set(23))));
        assert_eq!((b.1,b.2),(Kind::Op(12),Kind::Local(Set(7))));
        assert_eq!((base.0,a.0,b.0),(true,false,false));
    }

    #[test]
    fn ordered_render_enters_parse_with_the_original_words_at_eight_ticks() {
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let ordered = front_id(&fs,"fn ordered ");
        let render = front_id(&fs,"fn render ");
        let parse = front_id(&fs,"fn parse ");
        assert_eq!(fs[ordered].code[265].kind,Kind::Call(render));
        assert_eq!(fs[render].code[2].kind,Kind::Call(parse));
        // Starting just before the render call, loading four arguments,
        // two locals and two parse arguments costs 4 + 2 + 2. At eight
        // ticks parse can start, but cannot execute its first instruction.
        for budget in [7,8] {
            let mut vm = interpreter(&fs,budget);
            vm.bytes = COMPILER.as_bytes();
            vm.stats.watch_parse = Some(parse);
            let src = Word { value: 48, origin: Some((3,0)) };
            let names = Word { value: 4, origin: Some((1,2)) };
            let mut stack = vec![src,literal(54),names,literal(38)];
            let error = vm.call(ordered,render,ROOT_FRAME,&mut stack,|e| e).unwrap_err();
            let (id,pc,reason,entry) = if budget == 7 {
                (render,2,"tick limit exceeded while entering function",None)
            } else {
                (parse,0,"tick limit exceeded",Some((8,src,names)))
            };
            assert_eq!(error,format!("fn {id}, source byte {}: {reason}",fs[id].code[pc].pos));
            assert_eq!(vm.stats.parse_start,entry);
            assert_eq!((vm.stats.ticks,vm.fuel),(budget,0));
        }
    }

    #[test]
    fn ordered_render_binds_part_source_and_arguments() {
        use omega64lang_core::front_guard::{check_ordered_render,check_render_rows};
        let run = |txt:&str| {
            let fs = source::parse(txt.as_bytes()).unwrap();
            let id = |s:&str| fs.iter().position(|f| txt[f.pos..].starts_with(s)).unwrap();
            let (main,names,ordered,render,parse,parent) = (fs.len()-1,id("fn op_names "),id("fn ordered "),
                id("fn render "),id("fn parse "),id("fn sel_column_proofs "));
            let site = fs[render].code.iter().position(|c| c.kind==Kind::Call(parent)).unwrap();
            assert!(check_render_rows(&fs,parse,render,parent,site));
            omega64lang_core::procedure::check_program(&fs,&PRIMITIVES).unwrap();
            let bound = check_ordered_render(&fs,txt.as_bytes(),main,names,ordered,render);
            let mut vm = interpreter(&fs,TICK_LIMIT);
            vm.stats.host_mode = Some(2);
            vm.bytes = txt.as_bytes();
            vm.stats.watch_parse = Some(parse);
            // A second valid ordered input as buffer 2 lets both runs
            // finish parsing and reject the same short genesis.
            for bytes in [b"0\n0 2".as_slice(),b"1\n0 2",b"",b"",b""] {
                vm.allocate(bytes).unwrap();
            }
            let err = vm.function(main,&mut [Word::default();64],ROOT_FRAME,&mut vec![]).unwrap_err();
            let arg = &vm.stats.parse_args[0];
            (bound,err,vm.heap.buffers()[arg.table as usize].clone())
        };
        let (ok,err,rows) = run(COMPILER);
        assert!(ok && err.ends_with("column proofs require the MM0 column genesis"));
        assert!(bound_parse(b"hit 0 0 2\n",&rows));
        let changed = COMPILER.replacen("1 op_names buf ordered","2 op_names buf ordered",1);
        let (ok,other,wrong) = run(&changed);
        assert_eq!(err,other);
        assert!(!ok && bound_parse(b"hit 1 0 2\n",&wrong) && rows != wrong);
        let fs = source::parse(COMPILER.as_bytes()).unwrap();
        let (names,ordered,render) = (front_id(&fs,"fn op_names "),front_id(&fs,"fn ordered "),front_id(&fs,"fn render "));
        for (from,to) in [("parts part get >src","parts part get >prefix"),
            ("src prefix names runtime render","src prefix runtime names render"),
            ("src prefix names runtime render","input prefix names runtime render"),
            ("src prefix names runtime render","src prefix names input render")] {
            let txt = COMPILER.replacen(from,to,1);
            let fs = source::parse(txt.as_bytes()).unwrap();
            assert!(!check_ordered_render(&fs,txt.as_bytes(),fs.len()-1,names,ordered,render),"{to}");
        }
    }

    #[test]
    fn parse_row_base_comes_from_the_live_table() {
        let first = b"plus 0 0 0";
        let (cells,good,true,true) = observe_parse(COMPILER,first) else { panic!("original"); };
        assert!(visits_match(&good,&cells));
        // The first row has base zero. All these changes keep the same
        // observable table and write sequence, including the backpatch.
        for (from,to,caller_ok) in [
            ("rows len >at","rows len >raw",true),
            ("err operand num err line on_line drop","err operand num at >at 0 drop",true),
            ("err operand num err line on_line drop","err operand num rows >rows 0 drop",true),
            ("err operand num err line on_line drop","err operand num line >line 0 drop",true),
            ("err operand num err line on_line drop","err operand num op >op 0 drop",true),
            ("fields rows names index line parse_row","fields rows names index 1 parse_row",false),
        ] {
            assert_eq!(COMPILER.matches(from).count(),1);
            let changed = COMPILER.replacen(from,to,1);
            let (same,trace,caller,writer) = observe_parse(&changed,first);
            assert_eq!(same,cells,"{to}");
            assert_eq!(trace.parse_edits,good.parse_edits,"{to}");
            assert!(visits_match(&trace,&same),"{to}");
            assert_eq!((caller,writer),(caller_ok,!caller_ok),"{to}");
        }
        let src = b"# heading\nplus 3 5 0\n\n\tdiv 0x10 2 0# eight\r\nmod $1 8 0";
        let (rows,mut trace,true,true) = observe_parse(COMPILER,src) else { panic!("multi"); };
        assert!(visits_match(&trace,&rows));
        assert_eq!(trace.parse_args.iter().map(|a| (a.line,a.words)).collect::<Vec<_>>(),
            [(2,0),(4,11),(5,22)]);
        trace.parse_args[1].words = 12;
        assert!(!visits_match(&trace,&rows));
        trace.parse_args[1].words = 11;
        trace.parse_args[2].line = 3;
        assert!(!visits_match(&trace,&rows));
    }

    #[test]
    fn parse_visits_distinguish_three_equal_operands() {
        let observe = |compiler: &str| {
            let (cells,stats,true,true) = observe_parse(compiler,b"plus 0 0 0")
                else { panic!("write path"); };
            (cells,stats)
        };
        let (cells,mut good) = observe(COMPILER);
        assert!(visits_match(&good,&cells));
        good.parse_visits.swap(1,2);
        assert!(!visits_match(&good,&cells));

        // Keep all PCs and the increment via the saved operand. Resetting
        // k after that save makes all three loads claim the first slot.
        let compiler = COMPILER.replacen("err operand num err line on_line drop",
            "err operand num 0 >k 0 drop",1);
        let (same,changed) = observe(&compiler);
        assert_eq!(same,cells);
        assert_eq!(changed.parse_edits,good.parse_edits);
        assert_eq!(changed.parse_visits[1..4].iter().map(|v| v.slots[9]).collect::<Vec<_>>(),[0,0,0]);
        assert!(!visits_match(&changed,&cells));
    }

    #[test]
    fn parse_preserves_physical_lines_and_equal_valued_edges() {
        let src = b"# heading\nplus 3 5 0\n\n\tdiv 0x10 2 0# eight\r\nmod $1 8 0";
        let parse_source = |compiler: &str, src: &[u8]| {
            let fs = source::parse(compiler.as_bytes()).unwrap();
            let id = |prefix: &str| fs.iter().position(|f| compiler[f.pos..].starts_with(prefix)).unwrap();
            let mut vm = interpreter(&fs, TICK_LIMIT);
            vm.bytes = compiler.as_bytes();
            let caller = fs.len()-1;
            let mut stack = vec![vm.allocate(src).unwrap()];
            vm.call(caller, id("fn op_names "), ROOT_FRAME, &mut stack, |e| e).unwrap();
            vm.stats.parse_table = Some(vm.heap.buffers().len() as u64);
            vm.call(caller, id("fn parse "), ROOT_FRAME, &mut stack, |e| e).unwrap();
            assert_eq!(vm.stats.parse_table, Some(stack[0].value));
            (vm.heap.buffers()[stack[0].value as usize].clone(), vm.stats.parse_edits)
        };
        let parse = |compiler: &str| parse_source(compiler,src);
        use omega64lang_core::front_guard::{check_parse_edits, check_parse_writes, RowEdit::*};
        let writes = |compiler: &str| {
            let fs = source::parse(compiler.as_bytes()).unwrap();
            let row = fs.iter().position(|f| compiler[f.pos..].starts_with("fn parse_row ")).unwrap();
            check_parse_writes(&fs,row)
        };
        assert!(writes(COMPILER));
        // The value of row 1 is itself 1. Replacing the literal reference
        // with its value preserves even the entire sequence of edits.
        let equal = b"plus 2 3 0\nplus 1 0 0\nplus $1 2 0";
        let baseline = parse_source(COMPILER,equal);
        assert!(bound_parse(equal,&baseline.0));
        for (from,to) in [
            ("rows raw push","rows v push"),
            ("rows op x y z eval push","rows op y x z eval push"),
        ] {
            let changed = COMPILER.replacen(from,to,1);
            let observed = parse_source(&changed,equal);
            assert_eq!(observed,baseline);
            assert!(check_parse_edits(&observed.1,&baseline.0));
            assert!(!writes(&changed),"{to}");
        }
        let patched = COMPILER.replacen("rows at 1 plus refs put","rows at 0 plus refs put",1);
        let broken = parse_source(&patched,equal);
        assert_eq!(broken.0[0],0);
        assert!(!check_parse_edits(&broken.1,&baseline.0));
        assert!(!writes(&patched));
        assert!(!writes(&COMPILER.replacen("rows 0 push buf >views","rows 1 push buf >views",1)));
        let (rows, log) = parse(COMPILER);
        let expected = [
            22,0,3,5,0,3,5,0,8,0,2,
            30,0,16,2,0,16,2,0,8,0,4,
            31,1,1,8,0,8,8,0,0,0,5,
        ];
        assert_eq!(rows, expected);
        assert_eq!(&log[24..], &[Append(31),Append(0),Append(1),Append(8),Append(0),
            Replace(23,1),Append(8),Append(8),Append(0),Append(0),Append(0),Append(5)]);
        assert!(check_parse_edits(&log, &expected));
        for i in 0..log.len() {
            let mut bad = log.clone();
            bad[i] = match bad[i] {
                Append(v) => Append(v^1),
                Replace(p,v) => Replace(p-1,v),
                Other => unreachable!(),
            };
            assert!(!check_parse_edits(&bad, &expected), "edit {i}");
            assert!(!check_parse_edits(&log[..i], &expected));
        }

        // The final buffer conceals an intervening overwrite of row zero.
        let (restored, extra_writes) = parse(&COMPILER.replacen("rows at 1 plus refs put",
            "at if rows 0 31 put rows 0 22 put end rows at 1 plus refs put", 1));
        assert_eq!(restored, rows);
        assert!(bound_parse(src, &restored));
        assert_eq!(&extra_writes[17..19], &[Replace(0,31),Replace(0,22)]);
        assert!(!check_parse_edits(&extra_writes, &expected));

        // A nonzero placeholder is corrected by put. Even the total number
        // of writes and their destinations remain unchanged.
        let (restored, wrong_reserve) = parse(&COMPILER.replacen("rows 0 push buf >views",
            "rows 1 push buf >views", 1));
        assert_eq!(restored, rows);
        assert_eq!(wrong_reserve.len(),log.len());
        assert!(!check_parse_edits(&wrong_reserve, &expected));
        for i in 0..rows.len() {
            let mut bad = rows.clone();
            bad[i] ^= 1;
            assert!(!bound_parse(src, &bad), "word {i}");
        }
        assert!(!bound_parse(src, &rows[..32]));
        assert!(!bound_parse(src, &rows[..22]));
        let mut extra = rows.clone();
        extra.push(0);
        assert!(!bound_parse(src, &extra));
        assert!(!bound_parse(&src[10..], &rows));

        // Change only the stored reference, leaving both input values and
        // the result intact. It belongs to the program with $0 instead.
        let (changed, wrong_edge) = parse(&COMPILER.replacen("rows raw push", "rows raw edge minus push", 1));
        assert!(!check_parse_edits(&wrong_edge, &expected));
        let mut wrong = rows.clone();
        wrong[24] = 0;
        assert_eq!(changed, wrong);
        assert!(!bound_parse(src, &changed));
        let other = std::str::from_utf8(src).unwrap().replace("$1", "$0");
        assert!(bound_parse(other.as_bytes(), &changed));
        assert!(!bound_parse(other.as_bytes(), &rows));
        assert!(bound_parse(src, &rows));
    }

    #[test]
    fn front_references_use_prior_values_views_and_row_bounds() {
        let functions = source::parse(COMPILER.as_bytes()).unwrap();
        let parse = front_id(&functions, "fn parse ");
        let row = front_id(&functions, "fn parse_row ");
        assert!(omega64lang_core::front_guard::check_parse_writes(&functions,row));
        assert!(!omega64lang_core::front_guard::check_parse_writes(&functions,functions.len()));
        let names = front_id(&functions, "fn op_names ");
        for (prior, last, error) in [
            (0, "plus $0 0 0", Some("invalid operand 1 on line 1")),
            (1, "plus %0 0 0", Some("invalid operand 1 on line 2")),
            (1, "plus 0x: 0 0", Some("invalid operand 1 on line 2")),
            (1, "plus 0xG 0 0", Some("invalid operand 1 on line 2")),
            (1, "plus A 0 0", Some("invalid operand 1 on line 2")),
            (1, "plus 0 $ 0", Some("invalid operand 2 on line 2")),
            (1, "plus 0x 0 0", Some("invalid operand 1 on line 2")),
            (1, "plus $0x0 0 0", Some("invalid operand 1 on line 2")),
            (1, "plus 0 0x10000000000000000 0", Some("invalid operand 2 on line 2")),
            (1, "plus 0 $18446744073709551615 0", Some("invalid operand 2 on line 2")),
            (2719, "cell 0 0 0\nplus $2719 0 0", Some("incompatible layout at operand 1 on line 2721")),
            (4095, "plus $4095 0 0", Some("invalid operand 1 on line 4096")),
            (4094, "plus 28 35 0\nplus $4094 $4093 0", None),
        ] {
            let text = "plus 2 3 0\n".repeat(prior) + last;
            let mut vm = interpreter(&functions, TICK_LIMIT);
            vm.stats.watch_row = Some(row);
            vm.stats.watch_parse = Some(parse);
            vm.bytes = COMPILER.as_bytes();
            let caller = functions.len() - 1;
            let mut stack = vec![vm.allocate(text.as_bytes()).unwrap()];
            vm.call(caller, names, ROOT_FRAME, &mut stack, |e| e).unwrap();
            vm.stats.parse_table = Some(vm.heap.buffers().len() as u64);
            let result = vm.call(caller, parse, ROOT_FRAME, &mut stack, |e| e);
            assert_eq!(vm.stats.watched_rows, prior + last.lines().count());
            assert_eq!(vm.stats.fields, None);
            if let Some(expected) = error {
                let actual = result.expect_err(last);
                assert!(actual.ends_with(expected), "{last}: {actual}");
            } else {
                result.unwrap();
                let rows = &vm.heap.buffers()[stack[0].value as usize];
                assert_eq!(&rows[4095 * 11..], &[22, 3, 4094, 4093, 0, 63, 5, 0, 68, 0, 4096]);
                assert!(bound_parse(text.as_bytes(), rows));
                assert_eq!(vm.stats.parse_table, Some(stack[0].value));
                assert_eq!(vm.stats.parse_edits.len(), 12*4096);
                assert_eq!(vm.stats.parse_visits.len(),5*4096);
                assert_eq!(vm.stats.physical.len(),5*4096+2);
                let end = text.len() as u64+1;
                assert_eq!(&vm.stats.physical[5*4096..],&[(4,4096,end,None),(43,4096,end,None)]);
                for (index,steps) in vm.stats.physical[..5*4096].chunks_exact(5).enumerate() {
                    let line = index as u64+1;
                    let pos = if line <= 4095 {11*(line-1)} else {11*4094+13};
                    assert_eq!(steps,[(4,line-1,pos,None),(13,line-1,pos,None),(26,line,pos,Some(4)),
                        (30,line,pos,None),(38,line,pos,None)]);
                }
                assert!(visits_match(&vm.stats,rows));
                assert!(omega64lang_core::front_guard::check_parse_edits(&vm.stats.parse_edits, rows));
            }
        }
    }

    #[test]
    fn front_layout_matches_receiver_for_every_view_triple() {
        use omega64lang_core::{layout, Layout::*};

        let bytes = COMPILER.as_bytes();
        let functions = source::parse(bytes).unwrap();
        let caller = front_id(&functions, "fn parse_row ");
        let callee = front_id(&functions, "fn layout ");
        let mut vm = interpreter(&functions, TICK_LIMIT);
        vm.bytes = bytes;
        let mut stack = Vec::new();
        vm.call(functions.len() - 1, front_id(&functions, "fn view_names "), ROOT_FRAME, &mut stack, |e| e)
            .unwrap();
        let ids = &vm.heap.buffers()[stack[0].value as usize];
        let names: Vec<_> = ids.iter().map(|&id| vm.bytes(id).unwrap()).collect();
        assert_eq!(names, ["word64", "matrix64", "board64", "cell6", "prime64",
            "bool1", "signed64", "slots64"].map(str::as_bytes));

        // Encoding 8 is a literal. Include triples unreachable after arity checks.
        let views = [Word, Matrix, Board, Cell, Prime, Bool, Signed, Slots];
        let mut counts = [0usize; 4];
        for op in 1..=33 {
            for n in 0..729u16 {
                let slots = [n % 9, n / 9 % 9, n / 81].map(|i| i as u8);
                let [x, y, z] = slots.map(|i| views.get(i as usize).copied());
                let mut vm = interpreter(&functions, TICK_LIMIT);
                vm.bytes = bytes;
                let handle = vm.allocate(&slots).unwrap();
                let mut stack = vec![literal(op), handle, literal(123)];
                let actual = vm.call(caller, callee, ROOT_FRAME, &mut stack, |e| e);
                match layout(op, x, y, z) {
                    Ok(view) => {
                        assert!(actual.is_ok(), "{op} {slots:?} {actual:?}");
                        assert_eq!(stack.len(), 1);
                        assert_eq!(views.get(stack[0].value as usize), Some(&view), "{op} {slots:?}");
                        counts[0] += 1;
                    }
                    Err(k) => {
                        let suffix = format!(": fail: incompatible layout at operand {k} on line 123");
                        assert!(actual.as_ref().is_err_and(|e| e.ends_with(&suffix)),
                            "{op} {slots:?} expected {suffix}, got {actual:?}");
                        counts[k] += 1;
                    }
                }
            }
        }
        println!("layout successes and first failures by slot {counts:?}");
    }

    const OPERAND_NUMBER: &str = "token start radix err number >raw";
    const OPERAND_DUPLICATE: &str = "token start radix err number >raw token start radix err number drop";
    const OPERAND_MIXED_SOURCE: &[u8] = b"# heading\nplus 3 5 0\n\n\tdiv 0x10 2 0# eight\r\nmod $1 8 0";
    const OPERAND_INVALID: &[u8] = b"# heading\nplus 0xG 18446744073709551616 0\nunknown";
    const OPERAND_ERROR: &str = "err operand num err line on_line drop";
    const OPERAND_WRONG_LINE: &str = "err operand num err operand on_line drop";
    const OPERAND_WRONG_INDEX: &str = "err line num err line on_line drop";
    const OPERAND_TABLE: &str = "rows op push rows 0 push buf >views";
    const OPERAND_REBOUND: &str = "rows op push rows 0 push buf >fields";
    const OPERAND_EXIT: &str = "operand >k k 3 eq if break end";
    const OPERAND_EARLY_EXIT: &str = "operand >k k 2 eq if break end";
    const OPERAND_ROW_END: &str = "rows view push rows line push 0";
    const OPERAND_EXTRA_LOOP: &str =
        "rows view push rows line push 0 >source_at loop source_at if break end 1 >source_at end 0";

    fn change_operand_code(from: &str, to: &str) -> String {
        assert_eq!(COMPILER.matches(from).count(), 1, "{from}");
        COMPILER.replacen(from, to, 1)
    }

    #[test]
    fn operand_rate_entry_rejects_duplicate_scans() {
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();

        let direct = change_operand_code(OPERAND_NUMBER, OPERAND_DUPLICATE);
        let indirect = change_operand_code(
            "fn on_line msg line | :",
            "fn on_line msg line | scan : buf >scan scan line num scan 0 10 msg number drop",
        );
        let direct = crate::check_compiler_entry(direct.as_bytes());
        let indirect = crate::check_compiler_entry(indirect.as_bytes());
        assert!(direct.is_err() && indirect.is_err(), "direct {direct:?}, indirect {indirect:?}");
    }

    #[test]
    fn operand_rate_entry_rejects_wrong_call_and_loop_paths() {
        let layout = "op views line layout";
        let spaced = change_operand_code(
            OPERAND_NUMBER,
            "token  start\t radix\n    err # same operands\n    number >raw",
        );
        crate::check_compiler_entry(spaced.as_bytes()).unwrap();
        let spaced = change_operand_code(layout, "op\tviews # same arguments\n    line layout");
        crate::check_compiler_entry(spaced.as_bytes()).unwrap();

        let test = "k 2 eq if v 0 eq return end";
        let changed = "k 2 eq if v 1 eq return end";
        let moved = change_operand_code("2 >k\n  loop", "2 >k 0 drop\n  loop")
            .replacen("fn compatible ", "fn view_check ", 1)
            .replacen("get compatible not", "get view_check not", 1);
        crate::check_compiler_entry(moved.as_bytes()).unwrap();
        // The two predicates have the same price. Separately check that a
        // later call cannot stand in for a wrong argument in the loop.
        let other = change_operand_code("op k views k get compatible not",
            "op k views 0 get compatible not")
            .replacen("views 0 get >x", "op k views k get compatible drop views 0 get >x", 1);
        for wrong in [
            change_operand_code(test, changed), moved.replacen(test, changed, 1), other,
            change_operand_code("2 >k\n  loop", "0 >op 2 >k\n  loop"),
            change_operand_code("2 >k\n  loop", "0 >views 2 >k\n  loop"),
            change_operand_code("get compatible not if", "get compatible if"),
        ] {
            assert_eq!(crate::check_compiler_entry(wrong.as_bytes()).unwrap_err(),
                "compiler source: invalid operand scan or row arguments");
        }
        crate::check_compiler_entry(COMPILER.as_bytes()).unwrap();

        let delegated = change_operand_code(
            "fn parse_row fields",
            "fn operand_number token start radix err | : token start radix err number ;\nfn parse_row fields",
        ).replacen(OPERAND_NUMBER, "token start radix err operand_number >raw", 1);
        let mut accepted = Vec::new();
        for (label, changed) in [
            ("number target", delegated),
            ("number start", change_operand_code(OPERAND_NUMBER, "token edge radix err number >raw")),
            ("row line", change_operand_code("fields rows names index line parse_row", "fields rows names index 1 parse_row")),
            ("error line", change_operand_code(OPERAND_ERROR, OPERAND_WRONG_LINE)),
            ("error index", change_operand_code(OPERAND_ERROR, OPERAND_WRONG_INDEX)),
            ("error prefix", change_operand_code("`invalid operand ` >err", "`ignored operand ` >err")),
            ("line suffix", change_operand_code("msg ` on line ` cat", "msg ` on file ` cat")),
            ("line value", change_operand_code("msg line num msg ;", "msg msg num msg ;")),
            ("field table", change_operand_code(OPERAND_TABLE, OPERAND_REBOUND)),
            ("field index", change_operand_code("fields operand get >token", "fields 1 get >token")),
            ("layout field count", change_operand_code("fields len 4 eq not if", "fields len 5 eq not if")),
            ("layout opcode", change_operand_code(layout, "arity views line layout")),
            ("layout views", change_operand_code(layout, "op rows line layout")),
            ("layout line", change_operand_code(layout, "op views k layout")),
            ("layout target", change_operand_code(layout, "op views line compatible")),
            ("layout result", change_operand_code("layout >view", "layout >raw")),
            ("late view write", change_operand_code("cat err line on_line fail\n  end", "cat err fail end view >view")),
            ("extra mask write", change_operand_code("op views line layout >view", "op views line layout >refs")),
            ("raw for resolved z", change_operand_code("k 2 eq if v >z", "k 2 eq if raw >z")),
            ("z into x", change_operand_code("k 2 eq if v >z", "k 2 eq if v >x")),
            ("late x write", change_operand_code("op views line layout >view", "op views line layout >x")),
            ("operand count", change_operand_code(OPERAND_EXIT, OPERAND_EARLY_EXIT)),
            ("extra back edge", change_operand_code(OPERAND_ROW_END, OPERAND_EXTRA_LOOP)),
        ] {
            let fs = source::parse(changed.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            if crate::check_compiler_entry(changed.as_bytes()).is_ok() {
                accepted.push(label);
            }
        }
        assert!(accepted.is_empty(), "accepted {accepted:?}");
    }

    #[test]
    fn operand_rate_duplicate_scan_preserves_outputs_and_charges_by_length() {
        let duplicate = change_operand_code(OPERAND_NUMBER, OPERAND_DUPLICATE);
        let row = [22, 0, 3, 5, 0, 3, 5, 0, 8, 0, 1];
        let mixed_rows = [
            22, 0, 3, 5, 0, 3, 5, 0, 8, 0, 2,
            30, 0, 16, 2, 0, 16, 2, 0, 8, 0, 4,
            31, 1, 1, 8, 0, 8, 8, 0, 0, 0, 5,
        ];
        for (src, expected, extra) in [
            (b"plus 3 5 0".as_slice(), row.as_slice(), 453),
            (b"plus 00000000000000000003 5 0".as_slice(), row.as_slice(), 2581),
            (OPERAND_MIXED_SOURCE, mixed_rows.as_slice(), 1471),
        ] {
            let (rows, before, _, _) = observe_parse(COMPILER, src);
            let (other, after, _, _) = observe_parse(&duplicate, src);
            assert_eq!(rows, expected);
            assert_eq!(other, rows);
            assert!(visits_match(&before, &rows));
            assert_eq!(after.parse_edits, before.parse_edits);
            assert_eq!(after.ticks, before.ticks + extra);
            assert_eq!(saved_render(&duplicate, src), saved_render(COMPILER, src));
        }

        let (first, cells, before, _, _) = parse_outcome(COMPILER, OPERAND_INVALID);
        let (same, other, after, _, _) = parse_outcome(&duplicate, OPERAND_INVALID);
        assert!(first.as_ref().unwrap_err().ends_with("fail: invalid operand 1 on line 2"));
        assert_eq!((same, other, after.ticks), (first, cells, before.ticks));

        let overflow = b"# heading\nplus 3 18446744073709551616 0\nunknown";
        let (first, cells, before, _, _) = parse_outcome(COMPILER, overflow);
        let (same, other, after, _, _) = parse_outcome(&duplicate, overflow);
        assert!(first.as_ref().unwrap_err().ends_with("fail: invalid operand 2 on line 2"));
        assert_eq!(cells, [22, 0, 3]);
        assert_eq!((same, other, after.ticks), (first, cells, before.ticks + 151));
    }

    #[test]
    fn operand_rate_same_price_wiring_can_change_the_first_error() {
        let wrong_start = change_operand_code(OPERAND_NUMBER, "token edge radix err number >raw");
        let wrong_line = change_operand_code(OPERAND_ERROR, OPERAND_WRONG_LINE);
        let wrong_field = change_operand_code("fields operand get >token", "fields 1 get >token");
        let plain = b"plus 3 5 0";
        let (plain_rows, plain_stats, _, _) = observe_parse(COMPILER, plain);
        let (rows, stats, _, _) = observe_parse(&wrong_start, plain);
        assert_eq!((rows, stats.ticks), (plain_rows, plain_stats.ticks));

        let (bad, cells, _, _, _) = parse_outcome(&wrong_start, OPERAND_MIXED_SOURCE);
        assert!(bad.unwrap_err().ends_with("fail: invalid operand 1 on line 4"));
        assert_eq!(cells, [22, 0, 3, 5, 0, 3, 5, 0, 8, 0, 2, 30, 0]);
        let (bad, cells, _, _, _) = parse_outcome(&wrong_field, plain);
        assert!(bad.unwrap_err().ends_with("fail: invalid operand 3 on line 1"));
        assert_eq!(cells, [22, 0, 3, 3]);

        let zeros = b"plus 0 0 0";
        let (rows, before, _, _) = observe_parse(COMPILER, zeros);
        let (other, after, _, _) = observe_parse(&wrong_field, zeros);
        assert_eq!((other, after.ticks), (rows, before.ticks));

        let (first, cells, before, _, _) = parse_outcome(COMPILER, OPERAND_INVALID);
        let (bad, other, after, _, _) = parse_outcome(&wrong_line, OPERAND_INVALID);
        let first = first.unwrap_err();
        assert!(first.ends_with("fail: invalid operand 1 on line 2"));
        assert_eq!(bad.unwrap_err(), first.replace("on line 2", "on line 1"));
        assert_eq!((other, after.ticks), (cells, before.ticks));

        let wrong_index = change_operand_code(OPERAND_ERROR, OPERAND_WRONG_INDEX);
        let (bad, other, after, _, _) = parse_outcome(&wrong_index, OPERAND_INVALID);
        eprintln!("wrong operand number {bad:?}");
        assert_eq!(bad.unwrap_err(), first.replace("operand 1", "operand 2"));
        assert_eq!((other, after.ticks), (vec![22, 0], before.ticks));

        let rebound = change_operand_code(OPERAND_TABLE, OPERAND_REBOUND);
        let (bad, other, after, _, _) = parse_outcome(&rebound, plain);
        eprintln!("rebound fields {bad:?}");
        assert!(bad.unwrap_err().ends_with("invalid get offset"));
        assert_eq!(other, [22, 0]);
        assert!(after.ticks < plain_stats.ticks);
    }

    #[test]
    fn operand_rate_vm_distinguishes_count_and_an_extra_back_edge() {
        let early = change_operand_code(OPERAND_EXIT, OPERAND_EARLY_EXIT);
        let extra = change_operand_code(OPERAND_ROW_END, OPERAND_EXTRA_LOOP);
        let src = b"plus 3 5 0";
        let (err, partial, _, _, _) = parse_outcome(&early, src);
        assert!(err.unwrap_err().ends_with("invalid get offset"));
        assert_eq!(partial, [22, 0, 3, 5]);

        let (rows, before, _, _) = observe_parse(COMPILER, src);
        let (other, after, _, _) = observe_parse(&extra, src);
        assert_eq!(other, rows);
        assert_eq!(after.parse_edits, before.parse_edits);
        assert_eq!(after.ticks, before.ticks + 10);
    }

    #[test]
    fn call_failure_keeps_the_effect_of_arguments_already_popped() {
        let src = b"fn child left right | : left ; fn main | : 0 ;";
        let functions = source::parse(src).unwrap();
        let words = [literal(99), Word { value: 41, origin: Some((1, 7)) },
            Word { value: 41, origin: Some((1, 8)) }];
        for fuel in 0..=1 {
            let mut vm = traced_interpreter(&functions, fuel);
            let mut stack = words.to_vec();
            let fail = vm.call(1, 0, ROOT_FRAME, &mut stack, |reason| reason);
            assert_eq!(fail.unwrap_err(), "tick limit exceeded while entering function");
            assert_eq!((vm.fuel, vm.stats.ticks), (0, fuel));
            assert_eq!(stack, words[..3-fuel]);
            assert!(vm.stats.selector.as_ref().unwrap().steps.is_empty());
        }
        let mut vm = interpreter(&functions, 3);
        let mut stack = words.to_vec();
        let fail = vm.call(1, 2, ROOT_FRAME, &mut stack, |reason| reason);
        assert_eq!(fail.unwrap_err(), "invalid callee");
        assert_eq!((vm.fuel, vm.stats.ticks), (3, 0));
        assert_eq!(stack, words);
        vm.call(1, 0, ROOT_FRAME, &mut stack, |reason| reason).unwrap();
        assert_eq!(stack, words[..2]);
        assert_eq!((vm.fuel, vm.stats.ticks), (0, 3));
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
        let mut vm = traced_interpreter(&functions, 7);
        let mut stack = Vec::new();
        let failure = vm.function(2, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(failure, "fn 0, source byte 19: tick limit exceeded");
        assert_eq!((vm.stats.ticks, vm.fuel), (7, 0));
        assert_eq!(stack.iter().map(|word| word.value).collect::<Vec<_>>(), [55, 77, 66, 1]);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        // Five paid literal steps and two free entries precede div. Only the
        // primitive dispatch and the first argument pop can be paid at div.
        assert_eq!(steps.len(), 8);
        assert_eq!(steps.iter().filter(|step| step.after.is_some()).count(), 5);
        let failed = &steps[7];
        assert_eq!((failed.id, failed.frame, failed.ticks, failed.stack_len),
            (0, ReplayFrame { pc: 3, depth: 3, base: 2 }, 5, 5));
        assert!(failed.after.is_none());
        assert!(steps[1].after.is_none() && steps[3].after.is_none());
    }

    #[test]
    fn fetch_instruction_checks_pc_then_frame_then_depth() {
        use omega64lang_core::procedure::{fetch_instruction, FetchFault};
        let fs = source::parse(b"fn main | : 42 ;").unwrap();
        let code = &fs[0].code;
        let frame = ReplayFrame { pc: 1, depth: 2, base: 1 };
        let bad_pc = ReplayFrame { pc: code.len(), ..frame };
        assert!(matches!(fetch_instruction(code, bad_pc, 0), Err(FetchFault::Index)));
        assert!(matches!(fetch_instruction(code, frame, 0), Err(FetchFault::Frame)));
        assert!(matches!(fetch_instruction(code, frame, 1),
            Err(FetchFault::Depth { pos, expected: 1, actual: 0 }) if pos == code[1].pos));
        let (ins, local) = fetch_instruction(code, frame, 2).unwrap();
        assert_eq!((ins.pos, ins.kind, local), (code[1].pos, Kind::Finish, 1));

        for (start, error, count) in [
            (bad_pc, "invalid instruction index".to_string(), 0),
            (frame, "invalid active stack frame".to_string(), 0),
            (ReplayFrame { base: 0, ..frame },
                format!("fn 0, source byte {}: expected stack depth 1, got 0", code[1].pos), 1),
        ] {
            let mut vm = interpreter(&fs, 1);
            let mut stack = Vec::new();
            assert_eq!(vm.function(0, &mut [literal(0); 64], start, &mut stack), Err(error));
            assert_eq!((vm.fuel, vm.stats.ticks, vm.stats.instructions), (1, 0, count));
            assert!(stack.is_empty());
        }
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

    #[test]
    fn root_literal_commits_only_with_fuel_and_valid_initial_depth() {
        let src = b"fn main | : 7 ;";
        let functions = source::parse(src).unwrap();
        omega64lang_core::procedure::check_program(&functions, &PRIMITIVES).unwrap();

        for (depth, budget, expected, attempts, paid, words, peak_calls) in [
            (1, 0, Err("fn 0, source byte 12: tick limit exceeded"), 1, 0, &[][..], 1),
            (1, 1, Ok(()), 2, 1, &[literal(7)][..], 1),
            (129, 1, Err("call depth exceeds 128"), 0, 0, &[][..], 0),
        ] {
            let mut vm = traced_interpreter(&functions, budget);
            let frame = ReplayFrame { depth, ..ROOT_FRAME };
            let mut stack = Vec::new();
            let status = vm.function(0, &mut [Word::default(); 64], frame, &mut stack);
            assert_eq!(status.as_ref().map(|()| ()).map_err(String::as_str), expected);
            assert_eq!(stack, words);
            assert_eq!((vm.stats.instructions, vm.stats.ticks, vm.fuel, vm.stats.peak_calls),
                (attempts, paid, budget - paid, peak_calls));
            let steps = &vm.stats.selector.as_ref().unwrap().steps;
            assert_eq!(steps.len() as u64, attempts);
            if let Some(first) = steps.first() {
                assert_eq!((first.id, first.frame, first.ticks, first.stack_len), (0, frame, 0, 0));
                if budget == 0 {
                    assert!(first.after.is_none());
                } else {
                    assert_eq!(first.after.unwrap().next, Some(1));
                    assert_eq!(checked_selector_frame(&functions, steps, 0, 0, frame, 0), Ok((2, 1)));
                }
            }
        }

        // The public entry uses three startup ticks and requires a zero word.
        assert_eq!(replay(&functions, src, 3).err().unwrap(), "fn 0, source byte 12: tick limit exceeded");
        assert_eq!(replay(&functions, src, 4).err().unwrap(), "main returned 7, expected 0");
    }

    #[test]
    fn root_finish_is_unreachable_after_a_child_store_or_save_error() {
        for (src, budget, message, id, frame, expected) in [
            (b"fn child x | y : x >y y ; fn main | : 99 42 child drop drop 0 ;".as_slice(),
                7, "fn 0, source byte 19: tick limit exceeded", 1,
                ReplayFrame { pc: 1, depth: 2, base: 1 }, &[literal(99), literal(42)][..]),
            (b"fn main | : 0 2 save 0 ;".as_slice(),
                8, "fn 0, source byte 16: invalid buffer handle 0", 0,
                ReplayFrame { pc: 2, depth: 1, base: 0 }, &[][..]),
        ] {
            let fs = source::parse(src).unwrap();
            assert_eq!(replay(&fs, src, budget).err().unwrap(), message);
            let mut root = omega64lang_core::procedure::begin_replay(&fs, src, budget).unwrap();
            let mut vm = traced_interpreter(&fs, root.fuel);
            vm.bytes = src;
            vm.heap = root.heap;
            vm.trace = Trace::from_segment(root.segment);
            assert_eq!(root.id, id);
            let failure = vm.function(id, &mut root.slots, root.frame, &mut root.stack).unwrap_err();
            assert_eq!(failure, message);
            assert_eq!(root.stack, expected);
            assert_eq!((vm.stats.ticks, vm.fuel), (budget - 3, 0));
            assert_eq!(vm.files, ReplayOutputs { rust: None, nodes: None });
            let steps = &vm.stats.selector.as_ref().unwrap().steps;
            let last = steps.last().unwrap();
            assert_eq!((last.id, last.frame), (0, frame));
            assert!(last.after.is_none());
            if id == 1 { assert!(steps[2].after.is_none()); }
        }
    }

    #[test]
    fn fail_stops_the_successful_edge_prefix() {
        let src = b"fn main | : `x` fail 0 ;";
        let functions = source::parse(src).unwrap();
        omega64lang_core::procedure::check_program(&functions, &PRIMITIVES).unwrap();
        let budget = 4;
        let mut vm = traced_interpreter(&functions, budget);
        vm.bytes = src;
        let mut stack = Vec::new();
        let error = vm.function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(error, "fn 0, source byte 16: fail: x");
        assert!(stack.is_empty());
        assert_eq!((vm.stats.instructions, vm.stats.ticks, vm.fuel, vm.stats.peak_calls), (2, 3, 1, 1));

        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        let [text, fail] = steps.as_slice() else { panic!("expected text and fail attempts") };
        assert_eq!((text.id, text.frame_start, text.frame, text.ticks, text.stack_len),
            (0, 0, ROOT_FRAME, 0, 0));
        let after = text.after.unwrap();
        assert_eq!((after.next, after.ticks, after.end), (Some(1), 1, 1));
        assert_eq!((fail.id, fail.frame_start, fail.frame, fail.ticks, fail.stack_len),
            (0, 0, ReplayFrame { pc: 1, ..ROOT_FRAME }, 1, 1));
        assert!(fail.after.is_none());

        // drop has the same stack effect and charge as the claimed fail edge.
        let mut with_drop = source::parse(src).unwrap();
        with_drop[0].code[1].kind = Kind::Op(22);
        let mut forged = traced_interpreter(&with_drop, budget);
        forged.bytes = src;
        forged.function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut Vec::new()).unwrap();
        let steps = &forged.stats.selector.as_ref().unwrap().steps;
        assert_eq!(checked_selector_frame(&with_drop, steps, 0, 0, ROOT_FRAME, 0), Ok((4, 4)));
        assert_eq!(checked_selector_frame(&functions, steps, 0, 0, ROOT_FRAME, 0),
            Err("fail cannot complete selector step 1".into()),
            "actual VM: {error}; stack {stack:?}, {} ticks spent, {} left; text edge to pc {:?} at tick {}",
            vm.stats.ticks, vm.fuel, after.next, after.ticks);
    }

    #[test]
    fn recorded_numeric_prefix_commits_only_the_actual_result() {
        for (op, zero_error, value) in [
            ("div", "division by zero", 3),
            ("rem", "remainder by zero", 1),
        ] {
            let result_word = [Word { value, origin: Some((0, 0)) }];
            let left_operand = [literal(7)];
            let fuel_error = Some("tick limit exceeded");
            // The two literals cost two ticks. Arithmetic then charges one
            // to start, one per operand, and one to publish the result.
            for (lhs, rhs, budget, error, spent, words, rows) in [
                (1, 0, 6, Some(zero_error), 5, &[][..], 0),
                (7, 2, 4, fuel_error, 4, &left_operand[..], 0),
                (7, 2, 5, fuel_error, 5, &[][..], 1),
                (7, 2, 6, None, 6, &result_word[..], 1),
            ] {
                let src = format!("fn main | : {lhs} {rhs} {op} ;");
                let functions = source::parse(src.as_bytes()).unwrap();
                omega64lang_core::procedure::check_program(&functions, &PRIMITIVES).unwrap();
                let mut vm = traced_interpreter(&functions, budget);
                vm.bytes = src.as_bytes();
                let mut stack = Vec::new();
                let status = vm.function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut stack);
                let context = format!("{src} with {budget} ticks");
                assert_eq!(status.err(), error.map(|reason| format!("fn 0, source byte 16: {reason}")),
                    "{context}: stack {stack:?}, {} spent, {} left", vm.stats.ticks, vm.fuel);
                assert_eq!(stack, words, "{context}");

                let steps = &vm.stats.selector.as_ref().unwrap().steps;
                let attempts = if error.is_some() { 3 } else { 4 };
                assert_eq!((steps.len(), vm.stats.instructions, vm.stats.ticks, vm.fuel),
                    (attempts, attempts as u64, spent, budget - spent), "{context}");
                for (pc, step) in steps.iter().enumerate() {
                    assert_eq!((step.id, step.frame_start, step.frame),
                        (0, 0, ReplayFrame { pc, ..ROOT_FRAME }), "{context}");
                }
                for (pc, step) in steps[..2].iter().enumerate() {
                    let after = step.after.unwrap();
                    assert_eq!((step.ticks, step.stack_len, after.next, after.ticks, after.end),
                        (pc, pc, Some(pc + 1), pc + 1, pc + 1), "{context}");
                }
                let numeric = &steps[2];
                assert_eq!((numeric.ticks, numeric.stack_len), (2, 2), "{context}");
                if error.is_some() {
                    assert!(numeric.after.is_none(), "{context}");
                } else {
                    let after = numeric.after.unwrap();
                    assert_eq!((after.next, after.ticks, after.end), (Some(3), 6, 3), "{context}");
                    let finish = &steps[3];
                    let after = finish.after.unwrap();
                    assert_eq!((finish.ticks, finish.stack_len, after.next, after.ticks, after.end),
                        (6, 1, None, 6, 4), "{context}");
                }

                // With only the output tick missing, the K5 row still seals.
                let k5 = vm.trace.finish().unwrap();
                assert_eq!((k5.rows, k5.segments, k5.edges), (rows, rows as usize, 0), "{context}");
            }
        }
    }

    #[test]
    fn record_failure_keeps_the_last_segment_and_the_source_position() {
        use omega64lang_core::audit_rules::K5_ROWS;
        let rejected = "scalar segment 1: Rule(0)";
        for (body, pc, spent, bad, message) in [
            ("1 0 div", 2, 5, false, "division by zero"),
            ("1 0 rem", 2, 5, false, "remainder by zero"),
            ("1 0 div", 2, 5, true, rejected),
            ("1 if 0 drop end 1", 1, 2, true, rejected),
            ("22 2 3 0 eval", 4, 9, true, rejected),
        ] {
            let src = format!("fn main | : {body} ;");
            let functions = source::parse(src.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&functions, &PRIMITIVES).unwrap();
            let mut vm = traced_interpreter(&functions, spent + 1);
            for row in 0..K5_ROWS {
                vm.trace.row(22, [literal(0); 3], u64::from(bad && row == 0));
            }
            let mut stack = Vec::new();
            let err = vm.function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
            assert_eq!(err, format!("fn 0, source byte {}: {message}", functions[0].code[pc].pos));
            assert_eq!((vm.stats.ticks, vm.fuel), (spent, 1));
            assert!(stack.is_empty());
            let steps = &vm.stats.selector.as_ref().unwrap().steps;
            assert_eq!(steps.len(), pc + 1);
            assert_eq!(steps[pc].frame.pc, pc);
            assert!(steps[pc].after.is_none());
            if bad {
                assert_eq!(vm.trace.finish().unwrap_err(), rejected);
            } else {
                // This fixture appends directly, without reserving another
                // segment. Only an already completed seal makes room here.
                let first = vm.trace.row(22, [literal(0); 3], 0);
                assert_eq!(first.origin, Some((1, 0)));
                let stats = vm.trace.finish().unwrap();
                assert_eq!((stats.rows, stats.segments), (K5_ROWS as u64 + 1, 2));
            }
        }
    }

    #[test]
    fn mode_replay_requires_both_ticks_and_rejects_the_default_nonzero_return() {
        let src = b"fn main | : mode ;";
        let functions = source::parse(src).unwrap();
        for (budget, message) in [
            (3, "fn 0, source byte 12: tick limit exceeded"),
            (4, "fn 0, source byte 12: tick limit exceeded"),
            (5, "main returned 3, expected 0"),
        ] {
            assert_eq!(replay(&functions, src, budget).err().as_deref(), Some(message),
                "{budget} ticks");
        }
    }

    #[test]
    fn ordinary_subtraction_and_mode_keep_the_suspended_prefix() {
        for (left, right, answer, total) in [(6, 3, 3, 80), (3, 6, u64::MAX-2, 74)] {
            let src = format!("fn leaf | : {left} {right} minus mode drop ; fn main | : 77 leaf plus ;");
            let fs = source::parse(src.as_bytes()).unwrap();
            omega64lang_core::procedure::check_program(&fs, &PRIMITIVES).unwrap();
            // Three literals, then four ticks for minus, two for mode,
            // two to drop the mode and four for the caller's addition.
            for (budget, stop, expected) in [
                (5, Some(2), &[77, left][..]), (6, Some(2), &[77][..]),
                (7, Some(3), &[77, answer][..]), (8, Some(3), &[77, answer][..]),
                (9, Some(4), &[77, answer, 0][..]), (15, None, &[total][..]),
            ] {
                let mut vm = traced_interpreter(&fs, budget);
                vm.stats.host_mode = Some(0);
                vm.bytes = src.as_bytes();
                let mut stack = vec![];
                let status = vm.function(1, &mut [Word::default(); 64], ROOT_FRAME, &mut stack);
                if let Some(pc) = stop {
                    assert_eq!(status.unwrap_err(),
                        format!("fn 0, source byte {}: tick limit exceeded", fs[0].code[pc].pos));
                    let last = vm.stats.selector.as_ref().unwrap().steps.last().unwrap();
                    assert_eq!(last.frame, ReplayFrame { pc, depth: 2, base: 1 });
                    assert!(last.after.is_none());
                } else {
                    status.unwrap();
                }
                assert_eq!((vm.stats.ticks, vm.fuel), (budget, 0));
                assert_eq!(stack.iter().map(|w| w.value).collect::<Vec<_>>(), expected, "{src}, {budget}");
                eprintln!("{left} {right} minus, ticks={budget}, stop={stop:?}, stack={stack:?}");
            }
        }
    }

    #[test]
    fn mode_reads_preserve_the_caller_prefix_across_calls_and_branches() {
        let src = b"fn read_mode | : mode ; fn route | : read_mode if 9 return end 7 ; \
            fn main | : 22 2 3 0 eval read_mode route plus plus ;";
        let functions = source::parse(src).unwrap();
        let parent = Word { value: 5, origin: Some((0, 0)) };

        // Four literals and eval cost 10; the first mode costs 2.
        // The second mode costs 2, if and its chosen literal cost 1 each,
        // and the two additions cost 4 each. Calls here take no arguments.
        assert_eq!(replay(&functions, src, 27).err().as_deref(),
            Some("main returned 17, expected 0"));

        for (mode, value, answer) in [(None, 3, 17), (Some(0), 0, 12), (Some(1), 1, 15), (Some(2), 2, 16)] {
            let word = Word { value, origin: None };
            for (budget, id, frame, before, message, expected) in [
                (12, 0, ReplayFrame { pc: 0, depth: 3, base: 2 }, 12,
                    "fn 0, source byte 17: tick limit exceeded", &[parent, word][..]),
                (13, 0, ReplayFrame { pc: 0, depth: 3, base: 2 }, 12,
                    "fn 0, source byte 17: tick limit exceeded", &[parent, word][..]),
                (14, 1, ReplayFrame { pc: 1, depth: 2, base: 2 }, 14,
                    "fn 1, source byte 47: tick limit exceeded", &[parent, word, word][..]),
            ] {
                let context = format!("mode {mode:?}, {budget} ticks");
                let mut vm = traced_interpreter(&functions, budget);
                vm.stats.host_mode = mode;
                let mut stack = Vec::new();
                let error = vm.function(2, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
                assert_eq!(error, message, "{context}");
                assert_eq!((vm.stats.ticks, vm.fuel), (budget, 0), "{context}");
                assert_eq!(stack, expected, "{context}");
                let steps = &vm.stats.selector.as_ref().unwrap().steps;
                let last = steps.last().unwrap();
                assert_eq!((last.id, last.frame, last.ticks), (id, frame, before), "{context}");
                assert!(last.after.is_none(), "{context}");
                let k5 = vm.trace.finish().unwrap();
                assert_eq!((k5.rows, k5.edges), (1, 0), "{context}");
            }

            let mut vm = interpreter(&functions, 24);
            vm.stats.host_mode = mode;
            let mut stack = Vec::new();
            vm.function(2, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap();
            assert_eq!(stack, [Word { value: answer, origin: Some((0, 5)) }], "mode {mode:?}");
            assert_eq!((vm.stats.ticks, vm.fuel), (24, 0), "mode {mode:?}");
            let k5 = vm.trace.finish().unwrap();
            assert_eq!((k5.rows, k5.edges), (6, 4), "mode {mode:?}");
        }
    }

    #[test]
    fn explicit_row_and_host_mode_have_exact_committed_charges() {
        let src = b"fn main | : 22 2 3 0 valid drop 22 2 3 0 eval mode drop ;";
        let functions = source::parse(src).unwrap();
        omega64lang_core::procedure::check_program(&functions, &PRIMITIVES).unwrap();
        // Two groups of four words and a four-argument op, then three
        // ordinary host operations (drop, mode, drop).
        let budget = 2 * (4 + (1 + 4 + 1)) + 3 * 2;
        let mut vm = traced_interpreter(&functions, budget);
        let mut stack = Vec::new();
        vm.function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap();
        // Both valid and eval record an in-domain row. Eval returns the
        // second row's word with its origin.
        assert_eq!(stack, [Word { value: 5, origin: Some((0, 1)) }]);
        assert_eq!((vm.stats.ticks, vm.fuel), (budget, 0));
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        assert_eq!(steps.len(), 14);
        assert_eq!(checked_selector_frame(&functions, steps, 0, 0, ROOT_FRAME, 0), Ok((14, 26)));
        assert_eq!(vm.trace.finish().unwrap().rows, 2);
    }

    #[test]
    fn nested_calls_count_success_edges_beyond_the_single_frame_bound() {
        let src = b"fn leaf | : 7 ;\nfn w0 | : leaf ;\nfn w1 | : w0 ;\nfn main | : w1 ;";
        let functions = source::parse(src).unwrap();
        let fuel = 1usize;
        let frame_len = functions.last().unwrap().code.len();
        let mut vm = traced_interpreter(&functions, fuel);
        let mut stack = Vec::new();
        vm.function(functions.len() - 1, &mut [Word::default(); 64], ROOT_FRAME, &mut stack)
            .unwrap();

        let successful_edges = vm.stats.instructions - 1;
        let single_frame_bound = (fuel * (frame_len + 1) + frame_len) as u64;
        assert_eq!(frame_len, 2);
        assert_eq!(vm.stats.instructions, 8);
        assert_eq!(successful_edges, 7);
        assert_eq!(single_frame_bound, 5);
        assert!(successful_edges > single_frame_bound);
        assert_eq!((vm.stats.ticks, vm.fuel, vm.stats.peak_calls), (1, 0, 4));
        assert_eq!(stack, [literal(7)]);
        let steps = &vm.stats.selector.as_ref().unwrap().steps;
        assert_eq!(checked_selector_frame(&functions, steps, 0, 3, ROOT_FRAME, 0), Ok((8, 1)));

        let mut empty = traced_interpreter(&functions, 0);
        let mut stack = Vec::new();
        let err = empty.function(3, &mut [Word::default(); 64], ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(err, "fn 0, source byte 12: tick limit exceeded");
        assert_eq!((empty.stats.instructions, empty.stats.ticks, empty.fuel, empty.stats.peak_calls),
            (4, 0, 0, 4));
        assert!(stack.is_empty());
        let steps = &empty.stats.selector.as_ref().unwrap().steps;
        assert_eq!(steps.len(), 4);
        for (i, step) in steps.iter().enumerate() {
            assert_eq!((step.id, step.frame_start, step.frame, step.ticks, step.stack_len),
                (3 - i, i, ReplayFrame { depth: i + 1, ..ROOT_FRAME }, 0, 0));
            // Child entry committed even though the suspended Call never resumed.
            assert!(step.after.is_none());
        }
    }

    #[test]
    fn loop_back_edge_is_free_but_each_loop_head_still_needs_fuel_before_finish() {
        let src = "fn main | i : 0 >i loop i 2 eq if break end i 1 plus >i end i ;";
        let functions = source::parse(src.as_bytes()).unwrap();
        let loop_pc = functions[0]
            .code
            .iter()
            .position(|instruction| instruction.kind == Kind::Loop)
            .unwrap();

        let mut complete = interpreter(&functions, 41);
        let mut complete_stack = Vec::new();
        complete
            .function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut complete_stack)
            .unwrap();
        assert_eq!(complete_stack.iter().map(|word| word.value).collect::<Vec<_>>(), [2]);
        assert_eq!(
            (complete.stats.instructions, complete.stats.instructions - 1, complete.stats.ticks, complete.fuel),
            (30, 29, 41, 0),
        );
        assert_eq!(complete.stats.loop_visits.get(&functions[0].code[loop_pc].pos), Some(&3));

        let mut short = interpreter(&functions, 40);
        let mut short_stack = Vec::new();
        let failure = short
            .function(0, &mut [Word::default(); 64], ROOT_FRAME, &mut short_stack)
            .unwrap_err();
        assert!(failure.ends_with("tick limit exceeded"));
        assert_eq!((short.stats.instructions, short.stats.ticks, short.fuel), (29, 40, 0));
        assert_eq!(short.stats.loop_visits.get(&functions[0].code[loop_pc].pos), Some(&3));
        assert_ne!(short_stack.iter().map(|word| word.value).collect::<Vec<_>>(), [2]);

        // 2 for initialization; 1+1+1+4+1+1+1+4+1 for the first turn.
        let mut back = traced_interpreter(&functions, 2 + (1 + 1 + 1 + 4 + 1 + 1 + 1 + 4 + 1));
        let mut slots = [Word::default(); 64];
        let mut stack = Vec::new();
        let failure = back.function(0, &mut slots, ROOT_FRAME, &mut stack).unwrap_err();
        assert_eq!(failure, "fn 0, source byte 19: tick limit exceeded");
        assert_eq!((back.stats.instructions, back.stats.ticks, back.fuel), (13, 17, 0));
        assert_eq!(slots[0].value, 1);
        assert!(stack.is_empty());
        let steps = &back.stats.selector.as_ref().unwrap().steps;
        let (end, head) = (&steps[11], &steps[12]);
        assert_eq!(functions[0].code[end.frame.pc].kind, Kind::End(Some(loop_pc)));
        let after = end.after.unwrap();
        assert_eq!((end.ticks, after.ticks, after.next, after.end), (17, 17, Some(loop_pc), 12));
        assert_eq!((head.frame.pc, head.ticks, head.stack_len), (loop_pc, 17, 0));
        assert!(head.after.is_none());
    }
}
