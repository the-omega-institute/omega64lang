use omega64lang_core::audit_rules::{nonzero, segment_fits, word_binary, K5_ROWS as ROWS};
use omega64lang_core::business_graph::{replay_value, Observation, RawNode};
use omega64lang_core::control::literal;
pub use omega64lang_core::control::ReplayWord as Word;
use omega64lang_core::scalar_closure;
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
    nodes: Vec<RawNode>,
    goals: Vec<Observation>,
    has_raw_rows: bool,
    stats: Stats,
}

impl Trace {
    // verus-boundary 1ac5f78726a2f67396735150f05b51da5150209482217853116acf09cc712489 初始化实际节点及观测缓冲区。
    pub fn new() -> Self {
        Self {
            nodes: Vec::with_capacity(ROWS),
            goals: Vec::with_capacity(ROWS),
            has_raw_rows: false,
            stats: Stats::default(),
        }
    }

    // verus-boundary 0b308582d3fc5cf95f9be172d38958ae0fb87eaf045eba174184953d9d9931f9 用经 Verus 核验的 4096 行容量规则检查本次展开，超长展开直接报错，当前段空间不足时调用闭合检查并刷新该段。
    fn room(&mut self, bound: usize) -> Result<(), String> {
        if !segment_fits(0, bound) {
            return Err("K5 expansion exceeds segment row limit".into());
        }
        if !segment_fits(self.nodes.len(), bound) {
            self.check()?;
        }
        Ok(())
    }

    // verus-boundary 223249c3809e3284f8c87e6779802437907b8a60ac34ea082ef9ca3c15253d41 将真实三槽及候选结果保存为同序节点和观测。段内来源为行引用，跨段或宿主值按字面量交接。
    pub(super) fn row(&mut self, op: u64, args: [Word; 3], out: u64) -> Word {
        let [x, y, z] = args.map(|word| (word.value, word.origin));
        let (node, goal) = scalar_closure::trace_row(self.stats.segments, op, x, y, z, out);
        let row = self.nodes.len() as u64;
        self.stats.edges += u64::from(node.refs.count_ones());
        self.nodes.push(node);
        self.goals.push(goal);
        Word {
            value: out,
            origin: Some((self.stats.segments, row)),
        }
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

    // verus-boundary 04e0997de78f6f8b90ad7029ec34398c5755dbace59a6ebf7fe8bc5e07315431 预留三行后编码非零检查，将 0 或 1 结果转换为 VM 分支布尔值。解释器使用该值转移，审计成功要求所在段通过闭合检查。
    pub fn condition(&mut self, word: Word) -> Result<bool, String> {
        self.room(3)?;
        Ok(self.nonzero(word).value != 0)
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

    // verus-boundary 130f0d6e8828a642d13b5ba210868da5b7c5f87b52e670e08643686afd21a359 用已核验的运行时检查原始三槽，按返回元数保留来源。宿主负责分段、记录和选择返回值，独立段检查复核每个合法调用。
    pub fn raw(&mut self, valid: bool, op: u64, x: Word, y: Word, z: Word) -> Result<Word, String> {
        let Some((result, used)) = replay_value(op, x.value, y.value, z.value) else {
            self.stats.raw_invalid += 1;
            return Ok(literal(0));
        };
        self.room(1)?;
        self.has_raw_rows = true;
        let mut args = [x, y, z];
        args[used as usize..].fill(literal(0));
        let word = self.row(op, args, result);
        Ok(if valid { literal(1) } else { word })
    }

    // verus-boundary de47fda18346025b6128fccdb2560321e43834abd22e081f5ced82e494274d40 非空段按实际操作号选用标量闭合或完整混合段核验。仅在核验成功后累计计数并清空。
    fn check(&mut self) -> Result<(), String> {
        if self.nodes.is_empty() {
            return Ok(());
        }
        let began = Instant::now();
        let scalar = !self.has_raw_rows
            && self.nodes.iter().all(|node| scalar_closure::supports(node.op));
        let segment = self.stats.segments + 1;
        if scalar {
            scalar_closure::check(&self.nodes, &self.goals)
                .map_err(|error| format!("scalar segment {segment}: {error:?}"))?;
            self.stats.scalar_rows += self.nodes.len() as u64;
            self.stats.scalar_segments += 1;
        } else {
            scalar_closure::check_all(&self.nodes, &self.goals)
                .map_err(|error| format!("K5 segment {segment}: {error:?}"))?;
        }
        self.stats.elapsed += began.elapsed();
        self.stats.rows += self.nodes.len() as u64;
        self.stats.peak_rows = self.stats.peak_rows.max(self.nodes.len());
        self.stats.segments += 1;
        self.nodes.clear();
        self.goals.clear();
        self.has_raw_rows = false;
        Ok(())
    }

    // verus-boundary 6762a2be5b33b8091b41381a1cb7950093ed59055555c2e33f5d84a18c12b5fb 在返回核验统计前检查末段，并将拒绝结果传回调用者。
    pub fn finish(mut self) -> Result<Stats, String> {
        self.check()?;
        Ok(self.stats)
    }
}
