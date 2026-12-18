use omega64lang_core::audit_rules::{nonzero, segment_fits, word_binary, K5_ROWS as ROWS};
use omega64lang_core::procedure::{raw_step, DataFault, Kind};
use omega64lang_core::control::literal;
pub use omega64lang_core::control::ReplayWord as Word;
use omega64lang_core::scalar_closure::{empty_segment, RawEvent, ReplaySegment, Seal, SealFault};
use std::time::{Duration, Instant};

const ADD: u64 = 22;
const MUL: u64 = 23;
const SUB: u64 = 24;
const AND: u64 = 25;
const OR: u64 = 26;
const XOR: u64 = 27;
const SHL: u64 = 28;
const SHR: u64 = 29;
const DIV: u64 = 30;
const MOD: u64 = 31;
const NEG: u64 = 32;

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

    // verus-boundary 3d506eb999eb5946dfa602394e2b93542b2b653385a63766169e308fa1d99b7b 用经 Verus 核验的 4096 行容量规则检查本次展开，超长展开直接报错，当前段空间不足时调用闭合检查并刷新该段。
    fn room(&mut self, bound: usize) -> Result<(), String> {
        if !segment_fits(0, bound) {
            return Err("K5 expansion exceeds segment row limit".into());
        }
        if !segment_fits(self.segment.rows(), bound) {
            self.check()?;
        }
        Ok(())
    }

    // verus-boundary 8fa16d7dbe6ae3f4edac9d753fd8b8bd4872e7c8f4f496202788a5bcf29093a4 将标量展开的三槽和结果交给已证段写入，预留行数仍由宿主负责。
    #[inline]
    pub(super) fn row(&mut self, op: u64, args: [Word; 3], out: u64) -> Word {
        let (word, refs) = self.segment.record(op, args, out).expect("reserved K5 row");
        self.stats.edges += u64::from(refs.count_ones());
        word
    }

    // verus-boundary 4991763eeebbe2f37bceab223d485aff73d7def9caec14f311d3c781c94f4213 把两个字操作数转成 K5 三槽调用，第三槽使用无来源的字面零。
    fn binary(&mut self, op: u64, x: Word, y: Word, out: u64) -> Word {
        self.row(op, [x, y, literal(0)], out)
    }

    // verus-boundary b2842616cff399789573bae3d50478d23d01542a25b6167624fa3d9ec863e7bc 把非零谓词展开为 K5 的取负、按位或与右移，用 Verus 核验的非零值作为末行候选，整段由独立闭合检查核验。
    fn nonzero(&mut self, word: Word) -> Word {
        let neg = self.row(NEG, [word, literal(0), literal(0)], word.value.wrapping_neg());
        let bits = self.binary(OR, word, neg, word.value | neg.value);
        self.binary(SHR, bits, literal(63), nonzero(word.value))
    }

    // verus-boundary 0b630c246490d24dae184d63532de79ee6dcf78bf8eef0f2e19b87db941278fc 预留三行并记录弹出字的非零检查，所在段必须通过闭合检查。分支由已核验的控制步骤选择。
    pub fn condition(&mut self, word: Word) -> Result<(), String> {
        self.room(3)?;
        self.nonzero(word);
        Ok(())
    }

    // verus-boundary 9075094dd3677fd2e0c475ac40c920ded37c3f55bf0f7996abc60806e0df2f25 将 VM 的 0 至 11 号二元字操作映射到冻结 K5 行或等式展开。候选返回字来自 Verus 核验的 word_binary，关系检查独立核验行结果，Rust 负责宽移位分支与 VM 操作映射。
    pub fn numeric(&mut self, op: usize, x: Word, y: Word) -> Result<Word, String> {
        self.room(match op {
            5 | 6 if y.value >= 64 => 2,
            10 => 5,
            11 => 8,
            _ => 1,
        })?;
        let a = x.value;
        let b = y.value;
        let value = word_binary(op, a, b).ok_or_else(|| match op {
            3 => "division by zero".to_owned(),
            4 => "remainder by zero".to_owned(),
            _ => format!("invalid numeric primitive {op}"),
        })?;
        let opcode = match op {
            0 => ADD,
            1 => SUB,
            2 => MUL,
            3 => DIV,
            4 => MOD,
            5 | 6 if b >= 64 => {
                // K5 shifts require distances below 64. Certify the guard and zero separately.
                self.binary(SHR, y, literal(6), b >> 6);
                return Ok(self.binary(XOR, x, x, value));
            }
            5 => SHL,
            6 => SHR,
            7 => 21,
            8 => OR,
            9 => XOR,
            10 => {
                let difference = self.binary(XOR, x, y, a ^ b);
                let nonzero = self.nonzero(difference);
                return Ok(self.binary(XOR, nonzero, literal(1), value));
            }
            11 => {
                // The most significant subtraction borrow decides unsigned comparison.
                let inverted_a = self.binary(XOR, x, literal(u64::MAX), !a);
                let generate = self.binary(AND, inverted_a, y, !a & b);
                let unequal = self.binary(XOR, x, y, a ^ b);
                let equal = self.binary(XOR, unequal, literal(u64::MAX), !(a ^ b));
                let difference = self.binary(SUB, x, y, a.wrapping_sub(b));
                let propagate = self.binary(AND, equal, difference, equal.value & difference.value);
                let borrows =
                    self.binary(OR, generate, propagate, generate.value | propagate.value);
                return Ok(self.binary(SHR, borrows, literal(63), value));
            }
            _ => unreachable!("word_binary rejected this opcode"),
        };
        Ok(self.binary(opcode, x, y, value))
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
