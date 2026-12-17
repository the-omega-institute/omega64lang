use omega64mm0_core::{check_closed, eval, Goal, Node, CLOSED};
use std::time::{Duration, Instant};

const ROWS: usize = 4096;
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

    fn room(&mut self, bound: usize) -> Result<(), String> {
        if self.nodes.len() + bound > ROWS {
            self.check()?;
        }
        Ok(())
    }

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
        self.proof.extend([op, refs, raw_x, raw_y, raw_z, x ^ out]);
        Word {
            value: out,
            origin: Some((self.stats.segments, row)),
        }
    }

    fn binary(&mut self, op: u64, x: Word, y: Word, out: u64) -> Word {
        self.row(op, [x, y, 0.into()], out)
    }

    fn nonzero(&mut self, word: Word) -> Word {
        let neg = self.row(NEG, [word, 0.into(), 0.into()], word.value.wrapping_neg());
        let bits = self.binary(OR, word, neg, word.value | neg.value);
        self.binary(SHR, bits, 63.into(), bits.value >> 63)
    }

    pub fn condition(&mut self, word: Word) -> Result<bool, String> {
        self.room(3)?;
        Ok(self.nonzero(word).value != 0)
    }

    pub fn numeric(&mut self, op: usize, x: Word, y: Word) -> Result<Word, String> {
        self.room(match op {
            5 | 6 if y.value >= 64 => 2,
            10 => 5,
            11 => 8,
            _ => 1,
        })?;
        let a = x.value;
        let b = y.value;
        let (opcode, value) = match op {
            0 => (ADD, a.wrapping_add(b)),
            1 => (SUB, a.wrapping_sub(b)),
            2 => (MUL, a.wrapping_mul(b)),
            3 => (DIV, a.checked_div(b).ok_or("division by zero")?),
            4 => (MOD, a.checked_rem(b).ok_or("remainder by zero")?),
            5 | 6 if b >= 64 => {
                // K5 shifts require distances below 64. Certify the guard and zero separately.
                self.binary(SHR, y, 6.into(), b >> 6);
                return Ok(self.binary(XOR, x, x, 0));
            }
            5 => (SHL, a << b),
            6 => (SHR, a >> b),
            7 => (21, a & b),
            8 => (OR, a | b),
            9 => (XOR, a ^ b),
            10 => {
                let difference = self.binary(XOR, x, y, a ^ b);
                let nonzero = self.nonzero(difference);
                return Ok(self.binary(XOR, nonzero, 1.into(), u64::from(a == b)));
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
                return Ok(self.binary(SHR, borrows, 63.into(), u64::from(a < b)));
            }
            _ => return Err(format!("invalid numeric primitive {op}")),
        };
        Ok(self.binary(opcode, x, y, value))
    }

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

    pub fn finish(mut self) -> Result<Stats, String> {
        self.check()?;
        Ok(self.stats)
    }
}
