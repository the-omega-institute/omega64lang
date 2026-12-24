use omega64lang_core::audit_rules::K5_ROWS as ROWS;
use omega64lang_core::buffer_rules::ReplayHeap;
use omega64lang_core::control::{ReplayFrame, ReplayProgress};
use omega64lang_core::front_guard::{advance_control, advance_operation};
use omega64lang_core::procedure::{
    Kind, NumericFault, Operation, ReplayOutputs,
};
#[cfg(test)]
use omega64lang_core::procedure::{DataFault, REPLAY_MODE};
pub use omega64lang_core::control::ReplayWord as Word;
use omega64lang_core::scalar_closure::{RawEvent, ReplaySegment, Seal, SealFault};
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

pub struct Trace {
    segment: ReplaySegment,
    stats: Stats,
}

impl Trace {
    #[cfg(test)]
    pub fn new() -> Self {
        Self::from_segment(omega64lang_core::scalar_closure::empty_segment())
    }

    // verus-boundary cac4d6d872a831353080fc0256480c8d30be6c146c0ba0338a5a48f820f15615 将启动时已核验的段移入宿主计时和统计对象。
    pub(super) fn from_segment(segment: ReplaySegment) -> Self {
        Self {
            segment,
            stats: Stats::default(),
        }
    }

    #[cfg(test)]
    pub(super) fn row(&mut self, op: u64, args: [Word; 3], out: u64) -> Word {
        let (word, refs) = self.segment.record(op, args, out).expect("test fixture exceeds K5 limit");
        self.stats.edges += u64::from(refs.count_ones());
        word
    }

    // verus-boundary 77f21d3a849666d4874adfc3da0f4359c0f4c801f6db0785ae9c19f866da0b72 计入已核验的封段和实际引用，即使返回字未能压栈。
    #[inline]
    fn charge(&mut self, sealed: Option<Seal>, edges: u64, began: Option<Instant>) {
        if let Some(s) = sealed {
            self.account(s, began.expect("scalar expansions use at most eight rows"));
        }
        self.stats.edges += edges;
    }

    // verus-boundary 3bbb40d650e10e08690d0e36d275a22848dd168ff7cc55ca0596014702147e53 把活动段和物理栈交给控制步入口，累计同一次分派的封段与引用，翻译原始错误。
    #[inline]
    pub fn dispatch(&mut self, stack: &mut Vec<Word>, frame: &mut ReplayFrame, len: usize,
        fuel: &mut usize, kind: Kind) -> Result<ReplayProgress<Word>, String>
    {
        let began = (matches!(kind, Kind::If(_)) && self.segment.rows() > ROWS - 3)
            .then(Instant::now);
        let (out, event) = advance_control(stack, frame, len, fuel, kind, &mut self.segment);
        if let Some((sealed, (_, edges))) = event {
            self.charge(sealed, edges, began);
        }
        out.map_err(|e| self.diagnostic(e))
    }

    #[cfg(test)]
    pub fn condition(&mut self, word: Word) -> Result<(), String> {
        let mut stack = vec![word];
        let mut frame = ReplayFrame { pc: 0, base: 0, depth: 1 };
        let mut fuel = 1;
        let out = self.dispatch(&mut stack, &mut frame, 3, &mut fuel, Kind::If(2))?;
        assert!(matches!(out, ReplayProgress::Moved));
        assert_eq!((frame.pc, fuel, stack.len()), (if word.value == 0 { 2 } else { 1 }, 0, 0));
        Ok(())
    }

    // verus-boundary 8473ce5295a9405fc07615bed25627017d46740cbb5c2c1917ae83bb2525c6f2 将活动帧、段和数据状态交给同一个数据推进入口。用调用前的段长决定计时，按实际操作收据统计封段、引用和无效调用，包括压栈失败留下的收据。翻译同一次调用返回的控制结果。
    #[inline]
    pub(super) fn advance(
        &mut self, kind: Kind, mode: u64, bytes: &[u8], heap: &mut ReplayHeap,
        files: &mut ReplayOutputs, stack: &mut Vec<Word>, slots: &mut [Word],
        frame: &mut ReplayFrame, len: usize, fuel: &mut usize,
    ) -> (Operation, Option<Result<ReplayProgress<Word>, String>>) {
        let may_seal = match kind {
            Kind::Op(0..=11) => self.segment.rows() > ROWS - 8,
            Kind::Op(25 | 26) => self.segment.rows() == ROWS,
            _ => false,
        };
        let began = may_seal.then(Instant::now);
        let (out, progress) = advance_operation(kind, mode, bytes, heap, &mut self.segment, files,
            stack, slots, frame, len, fuel);
        match &out {
            Operation::Numeric((_, Some((sealed, edges)))) => self.charge(*sealed, *edges, began),
            Operation::Raw((_, Some(RawEvent::Invalid))) => self.stats.raw_invalid += 1,
            Operation::Raw((_, Some(RawEvent::Recorded { sealed, refs }))) => {
                self.charge(*sealed, u64::from(refs.count_ones()), began);
            }
            _ => {}
        }
        (out, progress.map(|(out, _)| out.map_err(|e| self.diagnostic(e))))
    }

    #[cfg(test)]
    pub(super) fn operation(
        &mut self, kind: Kind, mode: u64, bytes: &[u8], heap: &mut ReplayHeap,
        files: &mut ReplayOutputs, stack: &mut Vec<Word>, slots: &mut [Word],
        base: usize, fuel: &mut usize,
    ) -> Operation {
        let mut frame = ReplayFrame { pc: 0, base, depth: 1 };
        self.advance(kind, mode, bytes, heap, files, stack, slots, &mut frame, 2, fuel).0
    }

    // verus-boundary 2fcb57b6b57d5496274fac0fb3b76b4d4b1474742ac224f3b6a2a90fc877e181 按封段或算术错误翻译数值步骤的诊断。
    pub fn numeric_error(&self, fault: NumericFault) -> String {
        match fault {
            NumericFault::Seal(f) => self.diagnostic(f),
            NumericFault::Undefined(3) => "division by zero".into(),
            NumericFault::Undefined(4) => "remainder by zero".into(),
            NumericFault::Undefined(i) => format!("invalid numeric primitive {i}"),
        }
    }

    #[cfg(test)]
    fn test_operation(&mut self, kind: Kind, stack: &mut Vec<Word>, base: usize, fuel: &mut usize)
        -> Operation
    {
        let mut heap = omega64lang_core::buffer_rules::empty_replay_heap();
        let mut files = ReplayOutputs { rust: None, nodes: None };
        self.operation(kind, REPLAY_MODE, &[], &mut heap, &mut files, stack, &mut [], base, fuel)
    }

    #[cfg(test)]
    pub(super) fn numeric(&mut self, op: usize, x: Word, y: Word) -> Result<Word, String> {
        let mut stack = vec![x, y];
        let mut fuel = 4;
        let Operation::Numeric((out, _)) = self.test_operation(Kind::Op(op), &mut stack, 0, &mut fuel)
        else { panic!("expected a numeric operation") };
        out.map_err(|e| super::replay::data_error(e, |f| self.numeric_error(f)))?;
        assert_eq!((stack.len(), fuel), (1, 0));
        Ok(stack[0])
    }

    #[cfg(test)]
    pub fn explicit(&mut self, kind: Kind, stack: &mut Vec<Word>, base: usize, fuel: &mut usize)
        -> Option<Result<(), DataFault<SealFault>>>
    {
        if !matches!(kind, Kind::Op(25 | 26)) { return None; }
        let Operation::Raw((out, _)) = self.test_operation(kind, stack, base, fuel)
        else { unreachable!("expected an explicit K5 operation") };
        Some(out)
    }

    // verus-boundary b8f79d307b68fc2742b1294e734ccaa65af6ddada595ffb2e408a0cb856a4613 按已证封段收据和实际段号累计统计。显式调用换段计时包含该步开销。
    fn account(&mut self, seal: Seal, began: Instant) {
        self.stats.elapsed += began.elapsed();
        self.stats.rows += seal.rows as u64;
        self.stats.peak_rows = self.stats.peak_rows.max(seal.rows);
        self.stats.segments = self.segment.ordinal();
        if seal.scalar {
            self.stats.scalar_rows += seal.rows as u64;
            self.stats.scalar_segments += 1;
        }
    }

    // verus-boundary 4604d7968c442fd02763ecdc7cce29fb3339a46ebacfd9e85c153e0ecfa4a00a 将段号和核验器返回的首错转成宿主诊断。
    pub fn diagnostic(&self, fault: SealFault) -> String {
        match fault {
            SealFault::Rejected(scalar, error) => {
                let name = if scalar { "scalar" } else { "K5" };
                let segment = self.segment.ordinal() as u128 + 1;
                format!("{name} segment {segment}: {error:?}")
            }
            SealFault::Ordinal => "K5 segment counter overflow".into(),
        }
    }

    // verus-boundary a4e2b2ba47d307e7e5797cec9034558226926f22b75cf735510ba3014c147124 由已证入口核对主栈、零值及末段，翻译首错，只按成功的封段收据计时与累计。
    pub fn finish_main(mut self, stack: &[Word]) -> Result<Stats, String> {
        use omega64lang_core::procedure::{finish_replay, FinishFault};
        let began = Instant::now();
        match finish_replay(stack, &mut self.segment) {
            Ok(Some(receipt)) => self.account(receipt, began),
            Ok(None) => {}
            Err(FinishFault::Stack) => return Err("invalid main return stack".into()),
            Err(FinishFault::Nonzero(n)) => return Err(format!("main returned {n}, expected 0")),
            Err(FinishFault::Seal(e)) => return Err(self.diagnostic(e)),
        }
        Ok(self.stats)
    }

    #[cfg(test)]
    pub fn finish(self) -> Result<Stats, String> {
        self.finish_main(&[Word::default()])
    }
}
