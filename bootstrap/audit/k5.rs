use omega64lang_core::audit_rules::K5_ROWS as ROWS;
use omega64lang_core::scalar_closure::expansion::Expansion;
use omega64lang_core::procedure::{numeric_step, raw_step, DataFault, Kind, NumericFault};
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

    // verus-boundary edc78f2b84b23c9a8285d829c346000184788f842be9a6cc2a12cd8555ef8677 将分支弹出的字交给三行非零检查，控制步骤单独决定跳转。
    pub fn condition(&mut self, word: Word) -> Result<(), String> {
        let began = (self.segment.rows() > ROWS - 3).then(Instant::now);
        let (sealed, written) = self.segment.expand(Expansion::Condition(word))
            .map_err(|e| self.diagnostic(e))?;
        let (_, edges) = written.ok_or("missing K5 condition")?;
        self.charge(sealed, edges, began);
        Ok(())
    }

    // verus-boundary 6aeb162d52535804c01b07121113a1dbce9d574f8b20a74aadbffcdd3292ce1b 由已证数值步骤取栈操作数并写回末行，宿主累计实际收据。
    #[inline]
    pub fn arithmetic(&mut self, kind: Kind, stack: &mut Vec<Word>, base: usize, fuel: &mut usize)
        -> Option<Result<(), DataFault<NumericFault>>>
    {
        let began = (self.segment.rows() > ROWS - 8).then(Instant::now);
        let (out, event) = numeric_step(kind, &mut self.segment, stack, base, fuel)?;
        if let Some((sealed, edges)) = event {
            self.charge(sealed, edges, began);
        }
        Some(out)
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
    pub(super) fn numeric(&mut self, op: usize, x: Word, y: Word) -> Result<Word, String> {
        let mut stack = vec![x, y];
        let mut fuel = 4;
        self.arithmetic(Kind::Op(op), &mut stack, 0, &mut fuel).unwrap()
            .map_err(|e| super::replay::data_error(e, |f| self.numeric_error(f)))?;
        assert_eq!((stack.len(), fuel), (1, 0));
        Ok(stack[0])
    }

    // verus-boundary 759f41adbb52e5158a65bb5041fcb567ac874ceffe4c1cd105155647b5f47385 将显式调用交给已证的栈与段步骤。即使返回扣费失败，仍按真实事件累计无效次数或换段和引用计数。
    #[inline]
    pub fn explicit(&mut self, kind: Kind, stack: &mut Vec<Word>, base: usize, fuel: &mut usize)
        -> Option<Result<(), DataFault<SealFault>>>
    {
        let began = (self.segment.rows() == ROWS).then(Instant::now);
        let (out, event) = raw_step(kind, &mut self.segment, stack, base, fuel)?;
        match event {
            Some(RawEvent::Invalid) => self.stats.raw_invalid += 1,
            Some(RawEvent::Recorded { sealed, refs }) => {
                if let Some(s) = sealed {
                    self.account(s, began.expect("only a full segment rolls over"));
                }
                self.stats.edges += u64::from(refs.count_ones());
            }
            None => {}
        }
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

    // verus-boundary 2ff5d0e41a727338ffa21fbdfc4f6300a6fc429e1fa9dad02fcb8305e2213e1d 非空段由实际 seal 入口核验，核验成功后接收收据。
    fn check(&mut self) -> Result<(), String> {
        if self.segment.rows() == 0 { return Ok(()); }
        let began = Instant::now();
        let seal = self.segment.seal().map_err(|e| self.diagnostic(e))?;
        self.account(seal, began);
        Ok(())
    }

    // verus-boundary 6762a2be5b33b8091b41381a1cb7950093ed59055555c2e33f5d84a18c12b5fb 在返回核验统计前检查末段，并将拒绝结果传回调用者。
    pub fn finish(mut self) -> Result<Stats, String> {
        self.check()?;
        Ok(self.stats)
    }
}
