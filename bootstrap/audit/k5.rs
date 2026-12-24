use omega64lang_core::audit_rules::K5_ROWS as ROWS;
#[cfg(test)]
use omega64lang_core::buffer_rules::ReplayHeap;
#[cfg(test)]
use omega64lang_core::control::{ReplayFrame, ReplayProgress};
#[cfg(test)]
use omega64lang_core::front_guard::{advance_control, advance_operation};
use omega64lang_core::procedure::{DispatchStatus, FinishFault, Kind, NumericFault, Operation};
#[cfg(test)]
use omega64lang_core::procedure::{finish_replay, DataFault, ReplayOutputs, REPLAY_MODE};
pub use omega64lang_core::control::ReplayWord as Word;
#[cfg(test)]
use omega64lang_core::scalar_closure::ReplaySegment;
use omega64lang_core::scalar_closure::{RawEvent, Seal, SealFault};
use std::time::{Duration, Instant};

#[derive(Debug, Default)]
pub struct Stats {
    pub rows: u64,
    pub segments: usize,
    pub peak_rows: usize,
    pub edges: u64,
    pub raw_invalid: u64,
    pub scalar_rows: u64,
    pub scalar_segments: usize,
    pub elapsed: Duration,
}

#[derive(Default)]
pub(super) struct TraceMeter {
    stats: Stats,
    began: Option<Instant>,
}

impl TraceMeter {
    // verus-boundary 5b0dfdeb262c902c16b582dc4a8cf18e3a58817e920e7a692365bc4a96c99704 在可能发生封段的指令前读取宿主时钟。
    #[inline]
    pub(super) fn instruction(&mut self, kind: Kind, rows: usize) {
        let may_seal = match kind {
            Kind::If(_) => rows > ROWS - 3,
            Kind::Op(0..=11) => rows > ROWS - 8,
            Kind::Op(25 | 26) => rows == ROWS,
            _ => false,
        };
        self.began = may_seal.then(Instant::now);
    }

    // verus-boundary 849abf361c2774623aac5831a3b3ac21c619453619074ac2b33f321d809d250f 计入已核验的封段和实际引用，即使返回字未能压栈。
    #[inline]
    fn charge(&mut self, sealed: Option<Seal>, edges: u64, ordinal: usize) {
        if let Some(seal) = sealed {
            self.account(seal, ordinal);
        }
        self.stats.edges += edges;
    }

    // verus-boundary 72fd79b03e44762ff1dc3d4837e2a4762974d65700091b1d9afc47fed5b91570 将同一次数据操作的封段、引用和无效 raw 事件计入宿主审计报告。
    #[inline]
    pub(super) fn data(&mut self, op: &Operation, ordinal: usize) {
        match op {
            Operation::Numeric((_, Some((sealed, edges)))) => self.charge(*sealed, *edges, ordinal),
            Operation::Raw((_, Some(RawEvent::Invalid))) => self.stats.raw_invalid += 1,
            Operation::Raw((_, Some(RawEvent::Recorded { sealed, refs }))) => {
                self.charge(*sealed, u64::from(refs.count_ones()), ordinal);
            }
            _ => {}
        }
    }

    // verus-boundary a7142da81e9a2c17aa0efe99c08e314c1330c6d35662e4597cb0b6e99087aee4 将已完成的条件记录收据计入宿主审计报告。
    #[inline]
    pub(super) fn control(&mut self, status: &DispatchStatus, ordinal: usize) {
        if let Some((sealed, (_, edges))) = status.1 {
            self.charge(sealed, edges, ordinal);
        }
    }

    // verus-boundary 5b33e5ef8eb255282da6ed6415ca69d717c6162a46799759b4440aa3274db90d 按封段收据和实际段号累计宿主统计，并用宿主时钟读取封段用时。
    fn account(&mut self, seal: Seal, ordinal: usize) {
        self.stats.elapsed += self.began.expect("seal timer must start before the step").elapsed();
        self.stats.rows += seal.rows as u64;
        self.stats.peak_rows = self.stats.peak_rows.max(seal.rows);
        self.stats.segments = ordinal;
        if seal.scalar {
            self.stats.scalar_rows += seal.rows as u64;
            self.stats.scalar_segments += 1;
        }
    }

    // verus-boundary 212ec4167ccea9a883f5aca98ccc815afae37e9c7a8acdab2dbd59da0c5a5535 在 core 核对根返回和末段之前读取宿主时钟。
    pub(super) fn finishing(&mut self) {
        self.began = Some(Instant::now());
    }

    // verus-boundary 498ceb3a5080b335c71cfcaae31f0824a3e890b0d4ac1515e786ef6ae0bc78f0 按 core 返回的可选末段收据完成宿主统计。
    pub(super) fn finish(mut self, seal: Option<Seal>, ordinal: usize) -> Stats {
        if let Some(seal) = seal {
            self.account(seal, ordinal);
        }
        self.stats
    }
}

#[cfg(test)]
pub struct Trace {
    segment: ReplaySegment,
    meter: TraceMeter,
}

#[cfg(test)]
impl Trace {
    pub fn new() -> Self {
        Self::from_segment(omega64lang_core::scalar_closure::empty_segment())
    }

    pub(super) fn from_segment(segment: ReplaySegment) -> Self {
        Self {
            segment,
            meter: TraceMeter::default(),
        }
    }

    pub(super) fn row(&mut self, op: u64, args: [Word; 3], out: u64) -> Word {
        let (word, refs) = self.segment.record(op, args, out).expect("test fixture exceeds K5 limit");
        self.meter.stats.edges += u64::from(refs.count_ones());
        word
    }

    pub(super) fn ordinal(&self) -> usize {
        self.segment.ordinal()
    }

    #[inline]
    pub fn dispatch(&mut self, stack: &mut Vec<Word>, frame: &mut ReplayFrame, len: usize,
        fuel: &mut usize, kind: Kind) -> Result<ReplayProgress<Word>, String>
    {
        self.meter.instruction(kind, self.segment.rows());
        let status = advance_control(stack, frame, len, fuel, kind, &mut self.segment);
        self.meter.control(&status, self.segment.ordinal());
        status.0.map_err(|e| diagnostic(e, self.segment.ordinal()))
    }

    pub fn condition(&mut self, word: Word) -> Result<(), String> {
        let mut stack = vec![word];
        let mut frame = ReplayFrame { pc: 0, base: 0, depth: 1 };
        let mut fuel = 1;
        let out = self.dispatch(&mut stack, &mut frame, 3, &mut fuel, Kind::If(2))?;
        assert!(matches!(out, ReplayProgress::Moved));
        assert_eq!((frame.pc, fuel, stack.len()), (if word.value == 0 { 2 } else { 1 }, 0, 0));
        Ok(())
    }

    #[inline]
    pub(super) fn advance(
        &mut self, kind: Kind, mode: u64, bytes: &[u8], heap: &mut ReplayHeap,
        files: &mut ReplayOutputs, stack: &mut Vec<Word>, slots: &mut [Word],
        frame: &mut ReplayFrame, len: usize, fuel: &mut usize,
    ) -> (Operation, Option<Result<ReplayProgress<Word>, String>>) {
        self.meter.instruction(kind, self.segment.rows());
        let (out, progress) = advance_operation(kind, mode, bytes, heap, &mut self.segment, files,
            stack, slots, frame, len, fuel);
        self.meter.data(&out, self.segment.ordinal());
        (out, progress.map(|(out, _)| out.map_err(|e| diagnostic(e, self.segment.ordinal()))))
    }

    pub(super) fn operation(
        &mut self, kind: Kind, mode: u64, bytes: &[u8], heap: &mut ReplayHeap,
        files: &mut ReplayOutputs, stack: &mut Vec<Word>, slots: &mut [Word],
        base: usize, fuel: &mut usize,
    ) -> Operation {
        let mut frame = ReplayFrame { pc: 0, base, depth: 1 };
        self.advance(kind, mode, bytes, heap, files, stack, slots, &mut frame, 2, fuel).0
    }

    fn test_operation(&mut self, kind: Kind, stack: &mut Vec<Word>, base: usize, fuel: &mut usize)
        -> Operation
    {
        let mut heap = omega64lang_core::buffer_rules::empty_replay_heap();
        let mut files = ReplayOutputs { rust: None, nodes: None };
        self.operation(kind, REPLAY_MODE, &[], &mut heap, &mut files, stack, &mut [], base, fuel)
    }

    pub(super) fn numeric(&mut self, op: usize, x: Word, y: Word) -> Result<Word, String> {
        let mut stack = vec![x, y];
        let mut fuel = 4;
        let Operation::Numeric((out, _)) = self.test_operation(Kind::Op(op), &mut stack, 0, &mut fuel)
        else { panic!("expected a numeric operation") };
        out.map_err(|e| super::replay::data_error(e, |f| numeric_error(f, self.ordinal())))?;
        assert_eq!((stack.len(), fuel), (1, 0));
        Ok(stack[0])
    }

    pub fn explicit(&mut self, kind: Kind, stack: &mut Vec<Word>, base: usize, fuel: &mut usize)
        -> Option<Result<(), DataFault<SealFault>>>
    {
        if !matches!(kind, Kind::Op(25 | 26)) { return None; }
        let Operation::Raw((out, _)) = self.test_operation(kind, stack, base, fuel)
        else { unreachable!("expected an explicit K5 operation") };
        Some(out)
    }

    pub fn finish_main(mut self, stack: &[Word]) -> Result<Stats, String> {
        self.meter.finishing();
        let receipt = finish_replay(stack, &mut self.segment)
            .map_err(|fault| finish_error(fault, self.segment.ordinal()))?;
        Ok(self.meter.finish(receipt, self.segment.ordinal()))
    }

    pub fn finish(self) -> Result<Stats, String> {
        self.finish_main(&[Word::default()])
    }
}

// verus-boundary c41b166e962e0a75aa10bf18e4e7a392e476fab789e3189e6ccc9a7b9a20ba30 按封段或算术错误翻译数值步骤的诊断。
pub(super) fn numeric_error(fault: NumericFault, ordinal: usize) -> String {
    match fault {
        NumericFault::Seal(f) => diagnostic(f, ordinal),
        NumericFault::Undefined(3) => "division by zero".into(),
        NumericFault::Undefined(4) => "remainder by zero".into(),
        NumericFault::Undefined(i) => format!("invalid numeric primitive {i}"),
    }
}

// verus-boundary c5d278c83fabf75eb6b93c72205224fc04b5310348d5839eae40314a9111a492 将段号和核验器返回的首错转成宿主诊断。
pub(super) fn diagnostic(fault: SealFault, ordinal: usize) -> String {
    match fault {
        SealFault::Rejected(scalar, error) => {
            let name = if scalar { "scalar" } else { "K5" };
            let segment = ordinal as u128 + 1;
            format!("{name} segment {segment}: {error:?}")
        }
        SealFault::Ordinal => "K5 segment counter overflow".into(),
    }
}

// verus-boundary 0bfc168c905c29f1697e0274bc054537920e89f6b647b7ac862266d37c94a162 将 core 收尾故障转换为宿主诊断。
pub(super) fn finish_error(fault: FinishFault, ordinal: usize) -> String {
    match fault {
        FinishFault::Stack => "invalid main return stack".into(),
        FinishFault::Nonzero(n) => format!("main returned {n}, expected 0"),
        FinishFault::Seal(e) => diagnostic(e, ordinal),
    }
}
