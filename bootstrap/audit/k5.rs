use omega64lang_core::audit_rules::{nonzero, segment_fits, word_binary, K5_ROWS as ROWS};
use omega64lang_core::business_graph::{Observation, RawNode};
use omega64lang_core::changes;
use omega64lang_core::scalar_closure;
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
    pub scalar_rows: u64,
    pub scalar_segments: usize,
    pub elapsed: Duration,
}

pub struct Trace {
    nodes: Vec<RawNode>,
    goals: Vec<Observation>,
    proof: Vec<u64>,
    has_raw_rows: bool,
    stats: Stats,
}

impl Trace {
    // verus-boundary 46161a8b99b61474d5f38ee642385c75c7de7d6221a57e5f60f383da4c624e29 初始化实际节点、观测及供混合段使用的证明缓冲区。
    pub fn new() -> Self {
        Self {
            nodes: Vec::with_capacity(ROWS),
            goals: Vec::with_capacity(ROWS),
            proof: Vec::new(),
            has_raw_rows: false,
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

    // verus-boundary dc71a49ed8a12caadd7262d1a25cccbc8d7e9ea37f3196319208f03fb70911ca 调用冻结 K5 的 eval 判定原始操作的定义域，域内按其元数将结果编码入段，valid 请求返回 1。域外请求计数并返回 0，闭合证书只收录域内行。
    pub fn raw(&mut self, valid: bool, op: u64, x: Word, y: Word, z: Word) -> Result<Word, String> {
        let Some(result) = eval(op, x.value, y.value, z.value) else {
            self.stats.raw_invalid += 1;
            return Ok(0.into());
        };
        self.room(1)?;
        self.has_raw_rows = true;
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

    // verus-boundary 92d1640dc93cc8af5563b1f5877eefdf1d1e8eeb8fdff73b4933f60a2cc1b6b4 非空段按实际操作号选用标量闭合或完整混合段核验。仅在核验成功后累计计数并清空。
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
            self.check_mixed()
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

    // verus-boundary 3d34e4a7624c56229c3bf8a66a126c7e0caea5640465996dc30f2a44ad6d7c0b 按字段取得完整混合段的冻结节点、目标和闭合证明字，保留段内接线。
    fn check_mixed(&mut self) -> Result<(), omega64mm0_core::Failure> {
        let nodes: Vec<_> = self.nodes.iter().map(|&RawNode { op, refs, x, y, z }| {
            Node { op, refs, x, y, z }
        }).collect();
        let goals: Vec<_> = self.goals.iter().map(|&Observation { op, x, y, z, out }| {
            Goal { op, x, y, z, out }
        }).collect();
        self.proof.clear();
        self.proof.extend([CLOSED, nodes.len() as u64]);
        for (node, goal) in nodes.iter().zip(&goals) {
            self.proof.extend([node.op, node.refs, node.x, node.y, node.z, changes(goal.x, goal.out)]);
        }
        check_closed(&nodes, &goals, &self.proof)
    }

    // verus-boundary 6762a2be5b33b8091b41381a1cb7950093ed59055555c2e33f5d84a18c12b5fb 在返回核验统计前检查末段，并将拒绝结果传回调用者。
    pub fn finish(mut self) -> Result<Stats, String> {
        self.check()?;
        Ok(self.stats)
    }
}
