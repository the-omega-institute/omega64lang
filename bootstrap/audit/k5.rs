use omega64lang_core::audit_rules::{nonzero, segment_fits, word_binary, K5_ROWS as ROWS};
use omega64lang_core::changes;
use omega64mm0_core::{check_closed, eval, Goal, Node, CLOSED};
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

#[derive(Clone, Copy, Default)]
pub struct Word {
    pub value: u64,
    origin: Option<(usize, u64)>,
}

impl From<u64> for Word {
    // verus-boundary 8f56d072ee83297ed02c6f5c4c865adf29fe732e2b16c86698c8261d08f0f3fa 将宿主 u64 包装为 VM 字面量，来源字段为空，因此进入 K5 行时使用字值。
    fn from(value: u64) -> Self {
        Self {
            value,
            origin: None,
        }
    }
}

#[derive(Debug, Default)]
pub struct Stats {
    pub rows: u64,
    pub segments: usize,
    pub peak_rows: usize,
    pub edges: u64,
    pub raw_invalid: u64,
    pub elapsed: Duration,
}

pub struct Trace {
    nodes: Vec<Node>,
    goals: Vec<Goal>,
    proof: Vec<u64>,
    stats: Stats,
}

impl Trace {
    // verus-boundary 30e3b10591d3a240919c55ebf1b7d6cc1ffd187e4c149c7732bc5c5f9ff728be 为冻结 K5 闭合证书初始化节点、目标及证明缓冲区，将证明头设为 CLOSED 和待填的行数。
    pub fn new() -> Self {
        let mut proof = Vec::with_capacity(2 + 6 * ROWS);
        proof.extend([CLOSED, 0]);
        Self {
            nodes: Vec::with_capacity(ROWS),
            goals: Vec::with_capacity(ROWS),
            proof,
            stats: Stats::default(),
        }
    }

    // verus-boundary 0b308582d3fc5cf95f9be172d38958ae0fb87eaf045eba174184953d9d9931f9 用经 Verus 核验的 4096 行容量规则检查本次展开，超长展开直接报错，当前段空间不足时调用冻结 K5 检查并刷新该段。
    fn room(&mut self, bound: usize) -> Result<(), String> {
        if !segment_fits(0, bound) {
            return Err("K5 expansion exceeds segment row limit".into());
        }
        if !segment_fits(self.nodes.len(), bound) {
            self.check()?;
        }
        Ok(())
    }

    // verus-boundary 6029e0b979cb2611ca711027ef86b711dba65375ce7ef475fc2028078a4c1c79 将三个操作数和候选结果编码为同序 Node、Goal 与六个证明字。段内来源编码为行引用，跨段或无来源值按字面量交接。末字调用已证明的 changes 生成，整行交冻结 K5 核验。
    pub(super) fn row(&mut self, op: u64, args: [Word; 3], out: u64) -> Word {
        let mut refs = 0;
        let [x, y, z] = args.map(|word| word.value);
        let [raw_x, raw_y, raw_z] = std::array::from_fn(|slot| {
            let word = args[slot];
            match word.origin {
                Some((segment, row)) if segment == self.stats.segments => {
                    refs |= 1 << slot;
                    self.stats.edges += 1;
                    row
                }
                // Cross-segment and host-origin values enter as concrete words.
                _ => word.value,
            }
        });
        let row = self.nodes.len() as u64;
        self.nodes.push(Node {
            op,
            refs,
            x: raw_x,
            y: raw_y,
            z: raw_z,
        });
        self.goals.push(Goal { op, x, y, z, out });
        self.proof
            .extend([op, refs, raw_x, raw_y, raw_z, changes(x, out)]);
        Word {
            value: out,
            origin: Some((self.stats.segments, row)),
        }
    }

    // verus-boundary 7ae2b5085739f9aaf74d2072d60794e795402155366b0a4cfc6b14556dcd4c7a 把两个字操作数转成 K5 三槽调用，第三槽使用无来源的字面零。
    fn binary(&mut self, op: u64, x: Word, y: Word, out: u64) -> Word {
        self.row(op, [x, y, 0.into()], out)
    }

    // verus-boundary ff7f8d57ba545bcd9741e33292f34b8dde99c30079f96d8e2b6869f668e799ff 把非零谓词展开为 K5 的取负、按位或与右移，用 Verus 核验的非零值作为末行候选，整段由冻结 K5 检查。
    fn nonzero(&mut self, word: Word) -> Word {
        let neg = self.row(NEG, [word, 0.into(), 0.into()], word.value.wrapping_neg());
        let bits = self.binary(OR, word, neg, word.value | neg.value);
        self.binary(SHR, bits, 63.into(), nonzero(word.value))
    }

    // verus-boundary 04e0997de78f6f8b90ad7029ec34398c5755dbace59a6ebf7fe8bc5e07315431 预留三行后编码非零检查，将 0 或 1 结果转换为 VM 分支布尔值。解释器使用该值转移，审计成功要求所在段通过 K5。
    pub fn condition(&mut self, word: Word) -> Result<bool, String> {
        self.room(3)?;
        Ok(self.nonzero(word).value != 0)
    }

    // verus-boundary a3bdcded854701674dff4fe4abda63ef70fe4e23e6b92c722afa7468793e1365 将 VM 的 0 至 11 号二元字操作映射到冻结 K5 行或等式展开。候选返回字来自 Verus 核验的 word_binary，K5 核验行关系，Rust 负责宽移位分支与 VM 操作映射。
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
                self.binary(SHR, y, 6.into(), b >> 6);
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
                return Ok(self.binary(XOR, nonzero, 1.into(), value));
            }
            11 => {
                // The most significant subtraction borrow decides unsigned comparison.
                let inverted_a = self.binary(XOR, x, u64::MAX.into(), !a);
                let generate = self.binary(AND, inverted_a, y, !a & b);
                let unequal = self.binary(XOR, x, y, a ^ b);
                let equal = self.binary(XOR, unequal, u64::MAX.into(), !(a ^ b));
                let difference = self.binary(SUB, x, y, a.wrapping_sub(b));
                let propagate = self.binary(AND, equal, difference, equal.value & difference.value);
                let borrows =
                    self.binary(OR, generate, propagate, generate.value | propagate.value);
                return Ok(self.binary(SHR, borrows, 63.into(), value));
            }
            _ => unreachable!("word_binary rejected this opcode"),
        };
        Ok(self.binary(opcode, x, y, value))
    }

    // verus-boundary 6d6e0120a229041ec386d8dc4a9c1dcadc625429de5b9ed9b802dc1d74b7436b 调用冻结 K5 的 eval 判定原始操作的定义域，域内按其元数将结果编码入段，valid 请求返回 1。域外请求计数并返回 0，闭合证书只收录域内行。
    pub fn raw(&mut self, valid: bool, op: u64, x: Word, y: Word, z: Word) -> Result<Word, String> {
        let Some(result) = eval(op, x.value, y.value, z.value) else {
            self.stats.raw_invalid += 1;
            return Ok(0.into());
        };
        self.room(1)?;
        // Reserved and unused inputs must remain literal zero in K5.
        let x = if op == 19 { 0.into() } else { x };
        let y = if matches!(op, 1..=4 | 6 | 17..=20 | 32) {
            0.into()
        } else {
            y
        };
        let z = if matches!(op, 7 | 8 | 10 | 13 | 33) {
            z
        } else {
            0.into()
        };
        let word = self.row(op, [x, y, z], result);
        Ok(if valid { 1.into() } else { word })
    }

    // verus-boundary 127f5cdb3deeaf369eed7c6c255cb7d2580f6d8c653a8cbcdcfeb317f9e94faa 非空段写入实际行数后将 Node、Goal 和证明字传给冻结 check_closed，用单调时钟计时。仅在核验成功后累计计数并清空当前段。
    fn check(&mut self) -> Result<(), String> {
        if self.nodes.is_empty() {
            return Ok(());
        }
        self.proof[1] = self.nodes.len() as u64;
        let began = Instant::now();
        let result = check_closed(&self.nodes, &self.goals, &self.proof);
        self.stats.elapsed += began.elapsed();
        result.map_err(|error| format!("K5 segment {}: {error:?}", self.stats.segments + 1))?;
        self.stats.rows += self.nodes.len() as u64;
        self.stats.peak_rows = self.stats.peak_rows.max(self.nodes.len());
        self.stats.segments += 1;
        self.nodes.clear();
        self.goals.clear();
        self.proof.truncate(2);
        Ok(())
    }

    // verus-boundary 6762a2be5b33b8091b41381a1cb7950093ed59055555c2e33f5d84a18c12b5fb 在返回核验统计前把末段交给同一冻结 K5 检查路径，并将拒绝结果传回调用者。
    pub fn finish(mut self) -> Result<Stats, String> {
        self.check()?;
        Ok(self.stats)
    }
}
