use omega64lang_core::audit_rules::K5_ROWS as ROWS;
use omega64lang_core::scalar_closure::expansion::Expansion;
use omega64lang_core::procedure::{raw_step, DataFault, Kind};
pub use omega64lang_core::control::ReplayWord as Word;
use omega64lang_core::scalar_closure::{empty_segment, RawEvent, ReplaySegment, Seal, SealFault};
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
    // verus-boundary c21f6d6ea5248b0cf4b075b3cc2926f2f9ddb7293ab44d8ad944ba613e148cb6 初始化实际节点及观测缓冲区。
    pub fn new() -> Self {
        Self {
            segment: empty_segment(),
            stats: Stats::default(),
        }
    }

    #[cfg(test)]
    pub(super) fn row(&mut self, op: u64, args: [Word; 3], out: u64) -> Word {
        let (word, refs) = self.segment.record(op, args, out).expect("test fixture exceeds K5 limit");
        self.stats.edges += u64::from(refs.count_ones());
        word
    }

    // verus-boundary fc323bbad9e7c7fbdbdaa51a9db51ac86c797d7c8367211fe73d05ea25dc1ee3 已证展开负责预留、换段和所写行。宿主记录引用数量及换段耗时，算术错误也先累计已核验的段。
    #[inline]
    fn expand(&mut self, request: Expansion) -> Result<Word, String> {
        let began = (self.segment.rows() > ROWS - 8).then(Instant::now);
        let (sealed, written) = self.segment.expand(request).map_err(|e| self.diagnostic(e))?;
        if let Some(s) = sealed {
            self.account(s, began.expect("scalar expansions use at most eight rows"));
        }
        let (word, edges) = written.ok_or_else(|| match request {
            Expansion::Numeric(3, ..) => "division by zero".into(),
            Expansion::Numeric(4, ..) => "remainder by zero".into(),
            Expansion::Numeric(op, ..) => format!("invalid numeric primitive {op}"),
            Expansion::Condition(_) => "missing K5 condition".into(),
        })?;
        self.stats.edges += edges;
        Ok(word)
    }

    // verus-boundary 8be6c2c54e44819d589b5cbcfe6b585f76b5d6256ed20fcf4c84ee4ba6fb676e 将分支弹出的字交给三行非零检查，控制步骤单独决定跳转。
    pub fn condition(&mut self, word: Word) -> Result<(), String> {
        self.expand(Expansion::Condition(word)).map(|_| ())
    }

    // verus-boundary 47b250475e0fda6282113e8aa4f7e5094fd9645afdbc916f0ecea60ebf192d19 传入原始 VM 操作和两个带来源的字，返回已记录的末行。
    pub fn numeric(&mut self, op: usize, x: Word, y: Word) -> Result<Word, String> {
        self.expand(Expansion::Numeric(op, x, y))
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
