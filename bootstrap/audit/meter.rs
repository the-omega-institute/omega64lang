use omega64lang_core::control::Local;
use super::source::{self, Function, Kind, PRIMITIVES};
use omega64lang_core::business_bounds::{
    COMPILER_FUEL, FUEL_FIXED, FUEL_PER_PHYSICAL_LINE, FUEL_PER_ROW, FUEL_PER_SOURCE_BYTE,
    MACHINE_FUEL_BOUND, ordinary_front_line_visits,
};
use omega64lang_core::front_guard::{
    clock_row_rest, check_operand_graph, check_preset_111, clock_selector_cost, may_reach_111,
    CLOCK_COVERED_FUEL, CLOCK_DISPATCH_FUEL,
};
use std::collections::{BTreeMap, BTreeSet};

// Source units and their order are the same as in bootstrap/build.sh.
pub(super) const COMPILER: &str = concat!(
    include_str!("../predicates.o64"),
    include_str!("../words.o64"),
    include_str!("../self.o64"),
    "fn machine_source | : @\n",
    include_str!("../predicates.o64"),
    include_str!("../machine.o64"),
    "@ ;\n",
    include_str!("../runtime.o64"),
    include_str!("../native.o64"),
    include_str!("../target.o64"),
    include_str!("../compile.o64"),
    include_str!("../front.o64"),
    include_str!("../selectors.o64"),
    include_str!("../render.o64"),
    include_str!("../ordered.o64"),
);

struct Meter<'a> {
    bytes: &'a str,
    functions: Vec<Function>,
    indices: BTreeMap<&'a str, usize>,
}

fn instruction_ticks(kind: Kind, calls: &BTreeMap<usize, u64>) -> u64 {
    match kind {
        Kind::Local(_) | Kind::Text { .. } => 1,
        Kind::Op(op) => {
            let (_, take, give) = PRIMITIVES[op];
            (1 + take + give) as u64
        }
        Kind::Call(callee) => calls[&callee],
        _ => unreachable!("control instruction needs a path"),
    }
}

impl<'a> Meter<'a> {
    fn new() -> Self {
        Self::parse(COMPILER)
    }

    fn parse(bytes: &'a str) -> Self {
        let functions = source::parse(bytes.as_bytes()).unwrap();
        let indices = functions
            .iter()
            .enumerate()
            .map(|(id, f)| {
                let mut header = bytes[f.pos..].split_ascii_whitespace();
                assert_eq!(header.next(), Some("fn"));
                (header.next().unwrap(), id)
            })
            .collect();
        Self { bytes, functions, indices }
    }

    fn tokens(&self, name: &str) -> String {
        let index = self.indices[name];
        self.bytes[self.functions[index].pos..self.functions[index + 1].pos]
            .lines()
            .filter(|line| !line.trim_start().starts_with('#'))
            .flat_map(str::split_ascii_whitespace)
            .collect::<Vec<_>>()
            .join(" ")
    }

    // Bounds include the closing guard. Each loop bound here applies per
    // invocation, so a conditional can take the larger arm on every visit.
    fn cost(&self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>) -> u64 {
        self.cost_on(name, loops, calls, None)
    }

    fn cost_on(
        &self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>, branch: Option<(usize, bool)>,
    ) -> u64 {
        self.weighted_cost(name, loops, calls, false, |parent, visits| parent * visits, branch)
    }

    // Use this only for whole calls with fixed visit limits. A difference
    // of two path maxima need not bound an extra visit. Follow the VM's edges
    // so a return never incurs the suffix and a break only pays it once.
    fn path_cost(&self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>) -> u64 {
        self.path_cost_on(name, loops, calls, |_| None)
    }

    fn path_cost_on(
        &self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>,
        branch: impl Fn(usize) -> Option<bool>,
    ) -> u64 {
        self.path_cost_with_closing(name, loops, calls, &BTreeMap::new(), branch)
    }

    fn path_cost_with_closing(
        &self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>,
        closing: &BTreeMap<usize, usize>, branch: impl Fn(usize) -> Option<bool>,
    ) -> u64 {
        let f = &self.functions[self.indices[name]];
        let mut suffix = vec![0u64; f.code.len() + 1];
        let mut limits = loops.iter().rev();
        let mut active = None;
        let mut final_guard = None;
        let mut pc = f.code.len();
        while pc > 0 {
            pc -= 1;
            let next = suffix[pc + 1];
            let kind = f.code[pc].kind;
            suffix[pc] = match kind {
                Kind::Return | Kind::Finish => 0,
                Kind::Break(dst) | Kind::Else(dst) => suffix[dst],
                Kind::If(_) if final_guard == Some(pc) => 1 + next,
                Kind::If(dst) => 1 + match branch(pc) {
                    Some(true) => next,
                    Some(false) => suffix[dst],
                    None => next.max(suffix[dst]),
                },
                Kind::End(None) => next,
                Kind::End(Some(start)) => {
                    assert!(active.is_none(), "nested loop in {name}");
                    let visits = *limits.next().expect("missing loop bound");
                    assert!(visits > 0);
                    active = Some((start, pc, visits));
                    final_guard = closing.get(&start).copied();
                    // Keep even a partial visit that faults before
                    // reaching this edge. Only a new visit is excluded.
                    0
                }
                Kind::Loop => 1 + next,
                _ => next + instruction_ticks(kind, calls),
            };
            if kind == Kind::Loop {
                final_guard = None;
                let (start, end, visits) = active.take().expect("missing loop end");
                assert_eq!(pc, start);
                if visits > 1 {
                    suffix[end] = suffix[start];
                    active = Some((start, end, visits - 1));
                    pc = end;
                }
            }
        }
        assert!(active.is_none() && limits.next().is_none());
        f.args as u64 + suffix[0]
    }

    fn prefix_scan_cost(
        &self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>,
        branch: impl Fn(usize) -> Option<bool>,
    ) -> u64 {
        let closing = self.prefix_loops(name).into_iter().map(|(start, guard, _)| (start, guard))
            .collect();
        self.path_cost_with_closing(name, loops, calls, &closing, branch)
    }

    fn prefix_loops(&self, name: &str) -> Vec<(usize, usize, usize)> {
        let f = &self.functions[self.indices[name]];
        let op = |name| Kind::Op(PRIMITIVES.iter().position(|p| p.0 == name).unwrap());
        let kind = |pc: usize| f.code[pc].kind;
        let mut prefix = None;
        let mut writes = Vec::new();
        let mut loops = Vec::new();
        for (end, ins) in f.code.iter().enumerate() {
            let Kind::End(Some(start)) = ins.kind else { continue };
            if name == "clock_100" && loops.len() == 2 {
                let pair = Kind::Local(Local::Get(6));
                let write = Kind::Local(Local::Set(6));
                assert_eq!(f.code[start + 1..start + 6].iter().map(|ins| ins.kind).collect::<Vec<_>>(), [
                    pair, Kind::If(start + 4), Kind::Else(start + 6), Kind::Break(end + 1), Kind::End(None),
                ]);
                assert_eq!(f.code[end - 6..end].iter().map(|ins| ins.kind).collect::<Vec<_>>(), [
                    pair, Kind::Local(Local::Push(4)), op("shr"),
                    Kind::Local(Local::Push(576188069258921983)), op("meet"), write,
                ], "packed fields must advance by four without crossing lane boundaries");
                assert!(f.code.iter().enumerate().filter_map(|(i, ins)| (ins.kind == write).then_some(i))
                    .eq([start - 1, end - 1]));
                loops.push((start, start + 2, end));
                continue;
            }
            let Kind::Local(Local::Get(local)) = kind(start + 1) else {
                panic!("prefix scan must test its prefix at entry");
            };
            assert!(prefix.is_none_or(|prior| prior == local));
            prefix = Some(local);
            // The divisor-three table precedes initialization of low and
            // stop. Its final charged visit must break at prefix zero.
            let cutoff = kind(start + 2);
            match (name, loops.len()) {
                ("clock_slots", 0) => assert_eq!(cutoff, Kind::Call(self.indices["not"]),
                    "short prefix cutoff must test zero for the divisor-three table"),
                ("clock_slots", _) => assert_eq!(cutoff, Kind::Local(Local::Get(17)),
                    "short prefix cutoff must read stop"),
                ("clock_mixed", _) => assert_eq!(cutoff, Kind::Local(Local::Get(4)),
                    "short prefix cutoff must read the supplied stop"),
                _ => {}
            }
            let guard = if cutoff == Kind::Call(self.indices["not"]) {
                start + 3
            } else {
                assert!(matches!(cutoff, Kind::Local(Local::Get(_))));
                assert_eq!(kind(start + 3), op("lt"));
                start + 4
            };
            if kind(guard + 1) == Kind::Break(end + 1) {
                assert_eq!(kind(guard), Kind::If(guard + 3));
                assert_eq!(kind(guard + 2), Kind::End(None));
            } else {
                assert_eq!(kind(guard), Kind::If(guard + 4));
                assert_eq!(kind(guard + 1), Kind::Local(Local::Get(0)));
                assert_eq!(kind(guard + 2), Kind::Return);
                assert_eq!(kind(guard + 3), Kind::End(None));
            }
            let get = Kind::Local(Local::Get(local));
            let set = Kind::Local(Local::Set(local));
            let shift = match name {
                "clock_hard" => [1, 2, 2, 4][loops.len()],
                "clock_100" => [1, 4][loops.len()],
                _ => 1,
            };
            assert_eq!(
                std::array::from_fn::<_, 4, _>(|i| kind(end - 4 + i)),
                [get, Kind::Local(Local::Push(shift)), op("shr"), set],
                "prefix scan must advance by its accounted prefix count",
            );
            writes.push(end - 1);
            loops.push((start, guard, end));
        }
        let local = prefix.expect("missing prefix scan");
        let set = Kind::Local(Local::Set(local));
        let mut setters = f.code.iter().enumerate().filter_map(|(i, ins)| (ins.kind == set).then_some(i));
        if name != "clock_mixed" {
            let init = setters.next().expect("missing proper-prefix initialization");
            assert_eq!(
                std::array::from_fn::<_, 3, _>(|i| kind(init - 3 + i)),
                [Kind::Local(Local::Get(if matches!(name, "clock_100" | "clock_last") { 0 } else { 1 })),
                    Kind::Local(Local::Push(1)), op("shr")],
            );
        } else {
            assert_eq!(local, 3, "mixed scan must start with its prefix argument");
        }
        assert!(setters.eq(writes), "prefix scan must preserve the halving sequence");
        loops
    }

    // Charge the final visit to a lead guard separately from full visits.
    fn closing_guard(&self, name: &str, cursor: &str, input: &str) -> Option<u64> {
        let code = &self.functions[self.indices[name]].code;
        let start = code.iter().position(|ins| ins.kind == Kind::Loop)?;
        let guard = code.get(start..start + 8)?;
        let word = |i: usize| self.bytes[guard[i].pos..].split_ascii_whitespace().next();
        if word(1) != Some(cursor) || word(2) != Some(input) {
            return None;
        }
        let [Kind::Loop, Kind::Local(Local::Get(_)), Kind::Local(Local::Get(_)),
            Kind::Op(len), Kind::Op(eq), Kind::If(next), Kind::Break(exit), Kind::End(None)]
            = std::array::from_fn(|i| guard[i].kind) else { return None };
        if next != start + 8 || exit <= next || code.get(exit - 1)?.kind != Kind::End(Some(start)) {
            return None;
        }
        let ("len", a, b) = PRIMITIVES[len] else { return None };
        let ("eq", c, d) = PRIMITIVES[eq] else { return None };
        // Loop, two local reads, two primitives with their operands, if.
        Some((6 + a + b + c + d) as u64)
    }

    // Here each bound counts visits across the full call, including
    // visits from every invocation by its enclosing loops.
    fn aggregate_cost(&self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>) -> u64 {
        self.weighted_cost(name, loops, calls, true, |_, visits| visits, None)
    }

    fn weighted_cost(
        &self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>,
        aggregate: bool, loop_weight: impl Fn(u64, u64) -> u64, branch: Option<(usize, bool)>,
    ) -> u64 {
        let f = &self.functions[self.indices[name]];
        let mut cost = f.args as u64;
        let mut weights = vec![(usize::MAX, 1)];
        let mut branches = Vec::new();
        let mut visits = loops.iter();
        for (pc, instruction) in f.code.iter().enumerate() {
            let mut weight = weights.last().unwrap().1;
            let ticks = match instruction.kind {
                Kind::Loop => {
                    let limit = *visits.next().expect("every loop needs a visit bound");
                    weight = loop_weight(weight, limit);
                    weights.push((pc, weight));
                    1
                }
                Kind::End(Some(begin)) => {
                    assert_eq!(weights.pop().unwrap().0, begin);
                    0
                }
                Kind::If(_) => {
                    branches.push((pc, cost + weight, None));
                    cost = 0;
                    0
                }
                Kind::Else(_) => {
                    branches.last_mut().unwrap().2 = Some(cost);
                    cost = 0;
                    0
                }
                Kind::End(None) => {
                    let (site, prefix, then_arm) = branches.pop().unwrap();
                    let (then_arm, else_arm) = match then_arm {
                        Some(then_arm) => (then_arm, cost),
                        None => (cost, 0),
                    };
                    // Aggregate bounds can cover different visits of the
                    // two arms. Both totals must then be charged.
                    cost = prefix + match branch {
                        Some((pc, true)) if pc == site => then_arm,
                        Some((pc, false)) if pc == site => else_arm,
                        _ if aggregate => then_arm + else_arm,
                        _ => then_arm.max(else_arm),
                    };
                    0
                }
                Kind::Break(_) | Kind::Return | Kind::Finish => 0,
                kind => instruction_ticks(kind, calls),
            };
            cost += ticks * weight;
        }
        assert!(visits.next().is_none());
        assert!(branches.is_empty());
        assert_eq!(weights.len(), 1);
        cost
    }
}

#[test]
fn row_exit_charges_only_the_closing_guard() {
    for count in [0, 1, 5] {
        for work in ["", "0 drop"] {
            let source = format!(
                "fn main | rows at : @{}@ >rows loop at rows len eq if break end \
                 {work} at 1 plus >at end 0 ;",
                "x".repeat(count),
            );
            let meter = Meter::parse(&source);
            let run = super::replay::replay(&meter.functions, source.as_bytes(), 1024).unwrap();
            let calls = BTreeMap::new();
            let bound = meter.cost("main", &[count as u64], &calls)
                + meter.closing_guard("main", "at", "rows").unwrap();
            assert_eq!(3 + bound, run.stats.ticks as u64, "{count} rows, {work}");
        }
    }
}

#[test]
fn row_exit_requires_the_immediate_break_on_the_row_boundary() {
    for guard in ["at rows len eq if 0 drop break end", "at at len eq if break end",
        "i rows len eq if break end", "at rows len lt if break end"] {
        let source = format!("fn main | rows at i : buf >rows loop {guard} end 0 ;");
        assert_eq!(Meter::parse(&source).closing_guard("main", "at", "rows"), None, "{guard}");
    }
}

#[test]
fn returning_paths_stop_at_the_exit_taken() {
    for (source, visits) in [
        ("fn main | : 1 if 0 drop 0 drop 0 return end 0 drop 0 ;", &[][..]),
        ("fn main | : 0 if 0 drop 0 return end 0 drop 0 drop 0 ;", &[]),
        ("fn main | : 1 if 0 drop 0 drop else 0 drop end 0 ;", &[]),
        ("fn main | : 0 if 0 drop else 0 drop 0 drop end 0 ;", &[]),
        ("fn main | i : loop i 2 eq if 0 drop 0 drop 0 drop 0 return end i 1 plus >i end 0 ;", &[3]),
        ("fn main | i : loop i 2 eq if 0 drop 0 drop 0 drop break end i 1 plus >i end 0 ;", &[3]),
    ] {
        let meter = Meter::parse(source);
        let run = super::replay::replay(&meter.functions, source.as_bytes(), 1024).unwrap();
        let cost = meter.path_cost("main", visits, &BTreeMap::new());
        assert_eq!(3 + cost, run.stats.ticks as u64, "{source}");
    }
}

#[test]
fn successive_loops_use_their_own_visit_limits() {
    // Include the partial last body up to a potential fault. It costs
    // seven ticks versus the one-tick successful suffix. Keep the two
    // body costs distinct so exchanging the visit limits is observable.
    let source = "fn main | i : loop i 1 eq if break end 0 drop i 1 plus >i end \
        loop i 3 eq if break end i 1 plus >i end 0 ;";
    let meter = Meter::parse(source);
    let run = super::replay::replay(&meter.functions, source.as_bytes(), 1024).unwrap();
    let cost = meter.path_cost("main", &[2, 3], &BTreeMap::new());
    assert_eq!(3 + cost, run.stats.ticks as u64 + 7 - 1);
    assert_eq!(meter.path_cost("main", &[3, 2], &BTreeMap::new()), cost + 3);
}

// At ordered Euclidean pair i, X_i >= X_(i+1) > 0. A call means
// some trial slot was absent from every earlier complete pair, since
// clock_trials takes all final trials first and the second scan adds the
// union for the proper prefixes. Include the call that fills this slot.
//
// 110 occurs at the first prefix as wide as the divisor's low bit.
// X_2 < 2^63 (a larger first divisor forces quotient one or exact
// division). From pair 2 the zero prefix supplies 010 and 001, and a
// successful trial supplies 000 in the high column. The zero prefix
// also supplies 011 unless the divisor is a power of two. Two successive
// power-of-two divisors terminate the chain. Thus for i >= 4 only
// 100, 101 and 111 can still be missing.
//
// Missing 100 forces X_1..X_i odd by the prefix 1. For j=1..i-2
// the quotient q_j is even, so the final trial is X_(j+2). At its
// lowest difference from X_(j+1) it must be the one with digit 0,
// else we see 100. Thus X_2..X_i have nonincreasing bit-reversed
// low k bits. For k=1,2,3 there are at most 0,1,3 strict changes.
// Each spoils at most two triples. Each equal triple forces 2^k | q_j.
// Summing the three divisibility levels over j=2..i-2 gives at least
// 3(i-3)-8 factors of two, hence width(X_i) <= 64 - (3i-17).
//
// Missing 101 or 111 forces nonincreasing normalized values s_j in
// [1,2), obtained by shifting each leading bit to the units place.
// Otherwise the dividend prefix as wide as the divisor is smaller,
// giving 111 at their top bit. The next trial has one extra bit and
// gives 101 there (the ordered dividend must be wider).
// With d_j the successive width drops this implies q_j >= 2^d_j.
// Euclidean division gives s_j - s_(j+1) >= 2^-e, e=d_j+d_(j+1),
// for j=0..i-2. Since 32*2^-e >= 6-e for integer e >= 0 (the line
// through e=4,5), telescoping gives 2(64-width(X_i)) > 6(i-1)-32.
// Hence width(X_i) <= 82-3i in all cases.
//
// At i=26 we need X_i >= 2 to divide by another positive remainder.
// Missing 100 is already impossible: adding k=4 gives another
// (26-3)-14 = 9 factors, so the total is at least 70.
// For 101 or 111, expand s_j >= s_(j+1) + 2^-e_j s_(j+2).
// In addition to 1 and all 25 single terms this includes every
// product of two nonadjacent terms. Sum e_j <= 124. The 276 pairs
// have total exponent <= 23*124. Using 32*2^-e >= 6-e on singles
// and 2048*2^-e >= 12-e on products gives
// s_0 >= 1 + 26/32 + 460/2048 > 2, impossible. Thus even with
// an initial swap there are at most 27 calls, and a chain reaching
// visit 28 already has all slots in the union of its prefix trials.
fn clock_board_cost(meter: &Meter, calls: &BTreeMap<usize, u64>) -> [u64; 4] {
    let slots = meter.indices["clock_slots"];
    let mixed = meter.indices["clock_mixed"];
    let hard = meter.indices["clock_hard"];
    let trials = meter.indices["clock_trials"];
    let board = &meter.functions[meter.indices["clock_board"]];
    let scan = &meter.functions[trials];
    let unique = |f: &Function, callee| {
        let mut sites = f.code.iter().enumerate().filter(|(_, ins)| ins.kind == Kind::Call(callee));
        let (pc, _) = sites.next().expect("missing clock call");
        assert!(sites.next().is_none());
        pc
    };
    let site = unique(scan, slots);
    let mut scans = scan.code.iter().enumerate().filter_map(|(end, ins)| {
        if let Kind::End(Some(start)) = ins.kind { Some((end, start)) } else { None }
    });
    let (final_end, final_start) = scans.next().expect("missing final-trial loop");
    let (end, start) = scans.next().expect("missing prefix loop");
    assert!(scans.next().is_none());
    let narrow = unique(scan, hard);
    assert!(start < site && site < narrow && narrow < end);
    let call = unique(board, trials);
    let count = |word| Kind::Local(Local::Push(word));
    let op = |name| Kind::Op(PRIMITIVES.iter().position(|p| p.0 == name).unwrap());
    let lt = op("lt");
    let get = |i| Kind::Local(Local::Get(i));
    let set = |i| Kind::Local(Local::Set(i));
    let [(board_begin, board_end)] = board.code.iter().enumerate().filter_map(|(end, ins)| {
        if let Kind::End(Some(begin)) = ins.kind { Some((begin, end)) } else { None }
    }).collect::<Vec<_>>().try_into().expect("one clock remainder loop");
    assert!(board_begin < board_end && board_end < call);
    assert_eq!(
        std::array::from_fn::<_, 8, _>(|i| board.code[board_end - 8 + i].kind),
        [get(11), count(1), op("plus"), set(11), get(14), set(13), get(9), set(14)],
        "clock_board must count each remainder loop body",
    );
    assert!(board.code.iter().enumerate().filter_map(|(i, ins)|
        (ins.kind == set(11)).then_some(i)).eq([board_end - 5]),
        "clock_board count must only change in the remainder loop");
    assert_eq!(board.code[call - 7].kind, get(11)); // clock_board count
    // A round count bounds the trial scans only for the pair that produced it.
    assert_eq!(
        std::array::from_fn::<_, 3, _>(|i| board.code[call - 3 + i].kind),
        [get(0), get(1), get(11)],
        "clock_trials must receive the original clock_board pair and count",
    );
    assert!(board.code[..call].iter().all(|ins| ins.kind != set(0) && ins.kind != set(1)),
        "clock_board must preserve both input operands before clock_trials");
    assert_eq!(board.code[call - 6].kind, count(28));
    assert_eq!(board.code[call - 5].kind, lt);
    assert!(matches!(board.code[call - 4].kind, Kind::If(dst) if dst > call));

    // The caller emits all remainders before testing the count. At
    // 28..92 there is no scan. Bound both arms of the final branch,
    // including its argument reads, even when the call itself is absent.
    let short_guard = board.code.windows(4).position(|ins|
        [ins[0].kind, ins[1].kind, ins[2].kind] == [get(11), count(3), lt]
            && matches!(ins[3].kind, Kind::If(_)))
        .expect("clock nonzero guard selection must branch on the round count") + 3;
    let outer = |rounds: u64, charge| {
        let mut board_calls = calls.clone();
        board_calls.insert(trials, charge);
        meter.path_cost_on("clock_board", &[rounds + 1], &board_calls, |pc|
            (rounds < 28 && pc == short_guard).then_some(rounds < 3))
    };
    let saturated = outer(92, 0);
    assert_eq!(scan.args, 3);
    assert!(!scan.code.iter().any(|i| i.kind == Kind::Local(Local::Set(2))));
    assert_eq!(scan.code[site - 8].kind, get(2), "prefix scan must branch on the round count");
    assert_eq!(scan.code[site - 7].kind, count(4));
    assert_eq!(scan.code[site - 6].kind, lt);
    let prefix_dispatch = site - 5;
    assert_eq!(scan.code[prefix_dispatch].kind, Kind::If(narrow - 3));
    assert_eq!(scan.code[site + 6].kind, Kind::Else(narrow + 3));
    let check = scan.code[start..start + 6].iter().map(|ins| ins.kind).collect::<Vec<_>>();
    assert_eq!(check, [
        Kind::Loop, get(1), Kind::Call(meter.indices["not"]), Kind::If(start + 6),
        Kind::Break(end + 1), Kind::End(None),
    ], "prefix scan must stop at a zero divisor");
    let rem = op("rem");
    let advance = scan.code[end - 8..end].iter().map(|ins| ins.kind).collect::<Vec<_>>();
    assert_eq!(advance, [get(0), get(1), rem, set(5), get(1), set(0), get(5), set(1)],
        "prefix scan must advance the Euclidean pair");
    for (local, pc) in [(0, end - 3), (1, end - 1)] {
        let writes = scan.code.iter().enumerate().filter_map(|(i, ins)| (ins.kind == set(local)).then_some(i));
        assert!(writes.eq([pc]), "prefix scan must keep the original Euclidean pair");
    }
    let position = 9;
    assert_eq!(scan.code[site - 1].kind, get(position));
    assert_eq!(
        std::array::from_fn::<_, 4, _>(|i| scan.code[site + 2 + i].kind),
        [get(position), count(1), op("plus"), set(position)],
        "short prefix scan must increment position after each call",
    );
    assert!(scan.code.iter().enumerate().filter_map(|(i, ins)|
        (ins.kind == set(position)).then_some(i)).eq([site + 5]),
        "short prefix position must begin at zero and have only its loop increment");
    let slot_code = &meter.functions[slots];
    let mixed_site = unique(slot_code, mixed);
    let kind = |pc: usize| slot_code.code[pc].kind;
    assert_eq!(slot_code.args, 4);
    assert!(!slot_code.code.iter().any(|ins| ins.kind == set(3)));
    let limit = mixed_site - 14;
    assert_eq!(
        std::array::from_fn::<_, 4, _>(|i| kind(limit + i)),
        [count(1), get(3), lt, Kind::If(mixed_site - 7)],
        "only the first two pairs may dispatch a mixed scan",
    );
    assert!(matches!(kind(limit + 4), Kind::Text { .. }));
    assert_eq!(kind(limit + 5), op("fail"));
    assert_eq!(kind(limit + 6), Kind::End(None));
    assert_eq!(
        std::array::from_fn::<_, 7, _>(|i| kind(mixed_site - 7 + i)),
        [get(0), get(1), get(2), get(13), get(17), get(5), get(14)],
        "mixed scan must receive the proper prefix and its cutoff",
    );
    let mut phases = slot_code.code.windows(4).enumerate().filter_map(|(pc, ins)| {
        ([ins[0].kind, ins[1].kind, ins[2].kind] == [count(1), get(3), lt]
            && matches!(ins[3].kind, Kind::If(_))).then_some(pc)
    });
    let head = phases.next().expect("short slot head must branch on position");
    assert_eq!(phases.next(), Some(limit));
    assert!(phases.next().is_none() && head < limit);

    let div_used = meter.indices["div_used"];
    let full = unique(scan, div_used);
    assert!(final_start < full && full < final_end && final_end < start);
    let short = 10;
    let short_setup = scan.code[..final_start].windows(4).position(|ins|
        [ins[0].kind, ins[1].kind, ins[2].kind, ins[3].kind] == [get(2), count(4), lt, set(short)])
        .expect("final-trial dispatch must cache count < 4");
    assert!(scan.code[..short_setup].iter().all(|ins|
        matches!(ins.kind, Kind::Local(_) | Kind::Text { .. } | Kind::Op(_))));
    assert_eq!(scan.code.iter().filter(|ins| ins.kind == set(short)).count(), 1);
    assert_eq!(scan.code[full - 7].kind, get(short));
    let final_dispatch = full - 6;
    assert!(matches!(scan.code[final_dispatch].kind, Kind::If(dst) if dst > full));
    let scan_kind = |pc: usize| scan.code[pc].kind;
    assert_eq!(
        std::array::from_fn::<_, 6, _>(|i| scan_kind(final_start + i)),
        [Kind::Loop, get(4), Kind::Call(meter.indices["not"]), Kind::If(final_start + 6),
         Kind::Break(final_end + 1), Kind::End(None)],
        "final-trial scan must stop at a zero divisor",
    );
    assert_eq!(
        std::array::from_fn::<_, 4, _>(|i| scan_kind(final_start - 4 + i)),
        [get(0), set(3), get(1), set(4)],
        "final-trial scan must start with the original Euclidean pair",
    );
    assert_eq!(
        std::array::from_fn::<_, 8, _>(|i| scan_kind(final_end - 8 + i)),
        [get(3), get(4), rem, set(5), get(4), set(3), get(5), set(4)],
        "final-trial scan must advance the Euclidean pair",
    );
    for (local, writes) in [(3, [final_start - 3, final_end - 3]),
                            (4, [final_start - 1, final_end - 1])] {
        let pcs = scan.code.iter().enumerate().filter_map(|(pc, ins)|
            (ins.kind == set(local)).then_some(pc));
        assert!(pcs.eq(writes), "final-trial scan must keep the original Euclidean pair");
    }

    let mut small = calls.clone();
    small.insert(hard, 0);
    small.insert(slots, 0);
    small.insert(div_used, 0);
    let mut late = calls.clone();
    late.insert(mixed, 0);
    // Each pair chooses its own exit, singleton, or multi-slot scan. The
    // mixed callee is reachable only in positions zero and one. All
    // paths still pay their guards, including the final loop visit.
    let small_short = (1..=3).map(|rounds| {
        let trials_cost = meter.path_cost_on("clock_trials", &[rounds + 1; 2], &small,
            |pc| (pc == final_dispatch || pc == prefix_dispatch).then_some(true))
            + rounds * calls[&div_used];
        let early_cost = rounds.min(2) * calls[&slots];
        // X_3 is below 2^63 even with an initial inversion and two
        // high divisors. All later dividends decrease.
        let late_cost: u64 = (2..rounds).map(|position| {
            let width = if position == 2 { 64 } else { 63 };
            // The table scans positive prefixes. Otherwise, a live
            // hard slot needs a prefix of at least two. The top cutoff
            // is >= 4 and each surviving gap or second bit is >= 2.
            meter.prefix_scan_cost("clock_slots", &[width, width - 1, width - 1, width - 1], &late,
                |pc| (pc == limit + 3 || pc == head + 3).then_some(true))
        }).sum();
        outer(rounds, trials_cost + early_cost + late_cost)
    }).max().unwrap();

    // Starting at four divisions, the prefix scan processes all
    // remaining masks in the same three phases.
    assert_eq!(
        std::array::from_fn::<_, 3, _>(|i| scan_kind(narrow - 3 + i)),
        [get(8), get(0), get(1)],
        "medium prefix scan must receive the current Euclidean pair",
    );
    let hard_code = &meter.functions[hard].code;
    let hard_loops = meter.prefix_loops("clock_hard");
    let [(reduced, _, _), (unreduced, _, _), (paired, _, _), (narrow, _, _)] = hard_loops.as_slice()
        else { panic!("expected four medium prefix loops") };
    assert_eq!(
        [*reduced, *unreduced, *paired, *narrow].map(|pc| hard_code[pc + 2].kind),
        [get(3), get(11), get(11), get(15)],
        "medium reduction must stop at twice the divisor",
    );
    assert!(meter.tokens("clock_hard").contains(
        "b 63 shr if 18446744073709551615 >twice else b 1 shl >twice end b 0 b minus meet >low"
    ), "medium cutoffs must be the doubled divisor and its lowest one");
    assert_eq!(hard_code.iter().filter(|ins| ins.kind == set(3)).count(), 2);
    assert_eq!(hard_code.iter().filter(|ins| ins.kind == set(9)).count(), 1);
    let hard_tokens = meter.tokens("clock_hard");
    assert!(hard_tokens.contains(
        "stop >wide_stop stop 2147483648 lt if 2147483648 >wide_stop end loop p wide_stop lt if break end"
    ), "ordinary prefix scans must switch fields at bit 31");
    assert_eq!(hard_code.iter().filter(|ins| ins.kind == set(11)).count(), 4);
    assert!(meter.tokens("clock_hard").contains(
        "end p stop lt if sel b kept changed clock_ones return end p 32768 lt not if stop >wide_stop stop 32768 lt if 32768 >wide_stop end b 2147483647 meet 4294967297 times >lane_b loop p wide_stop lt if break end"
    ), "wide cutoff above bit 31 must exit before the paired scan");
    assert!(hard_tokens.contains(
        "kept pair_kept 2147483647 meet pair_kept 32 shr or or >kept p stop lt if sel b kept changed clock_ones return end end b 32767 meet 281479271743489 times >lane_b 0 >pair_kept loop p stop lt if break end"
    ), "the four-lane scan must consume only prefixes below bit 15");
    assert_eq!(hard_code.iter().filter(|ins| ins.kind == set(15)).count(), 1);
    assert!(hard_tokens.contains("1 low lt if sel 4096 or >sel end")
        && hard_tokens.contains("n if sel 4096 or b kept changed clock_ones return end sel 8192 or >sel end sel 65280 eq if sel return end low >stop sel 36864 meet 4096 eq if")
        && hard_tokens.contains("sel p b clock_111 or return end stop >wide_stop"),
        "the 111-only branch must return before the ordinary loops");

    // An edge requires seven lower zero digits, all inside the
    // word. Its eight positions cannot overlap any other edge.
    // Each loop visit removes exactly the lowest remaining edge.
    let edge_tokens = meter.tokens("clock_111");
    let mut prefix = "p >edges p 18446744073709551615 xor >zeros".to_owned();
    for i in 1..=6 {
        prefix.push_str(&format!(" edges zeros {i} shl meet >edges b b {i} shl meet >near edges near 0 near minus or meet if 32768 return end"));
    }
    prefix.push_str(" edges zeros 7 shl meet 18446744073709551488 meet >edges");
    assert!(edge_tokens.contains(&prefix), "each 111 edge must have seven lower zeros");
    assert!(edge_tokens.contains("loop edges if else break end edges 1 minus >prior edges prior xor >mask edges prior meet >edges")
        && edge_tokens.contains("tails start xor >tails end 0 ;")
        && edge_tokens.matches(">edges").count() == 9
        && edge_tokens.matches(">prior").count() == 1
        && edge_tokens.matches(">zeros").count() == 1,
        "the 111 scan must remove exactly one edge per visit");
    let only_111 = hard_code.windows(6).position(|w|
        w[..5].iter().map(|ins| ins.kind).eq([get(0), count(36864), op("meet"), count(4096), op("eq")])
            && matches!(w[5].kind, Kind::If(_)))
        .expect("the narrow 111 dispatch must branch on the known slots") + 5;
    let pair_dispatch = hard_code.windows(5).position(|w|
        w[..4].iter().map(|ins| ins.kind).eq([get(4), count(32768), lt,
            Kind::Call(meter.indices["not"])])
            && matches!(w[4].kind, Kind::If(_)))
        .expect("missing 15-bit lane dispatch") + 4;
    assert!(*unreduced < pair_dispatch && pair_dispatch < *paired);
    let before_101 = hard_code.windows(6).position(|w|
        w[..5].iter().map(|ins| ins.kind).eq([get(0), count(12288), op("meet"), count(12288), lt])
            && matches!(w[5].kind, Kind::If(dst) if dst < only_111))
        .expect("known 100 and 101 must skip the preliminary scan") + 5;
    // Only the branch falling through to "sel 8192 or >sel" can
    // newly publish 101 and still reach an ordinary scan.
    let mut additions = hard_code.windows(4).enumerate().filter_map(|(pc, w)|
        w.iter().map(|ins| ins.kind).eq([get(0), count(8192), op("or"), set(0)])
            .then_some(pc));
    let publish = additions.next().expect("missing 101 publication");
    assert!(additions.next().is_none() && before_101 < publish && publish < only_111);
    let publish_101 = (before_101 + 1..publish).find(|&pc|
        hard_code[pc - 1].kind == get(5) && hard_code[pc].kind == Kind::If(publish))
        .expect("the run test must fall through to 101 publication");
    // The zero-body path pays every applicable guard, helper, and
    // early exit. A body is acyclic, so its cost is at most the sum of
    // its instructions.
    let mut prices = calls.clone();
    let only_100 = meter.indices["clock_100"];
    let fast_call = unique(&meter.functions[hard], only_100);
    assert_eq!(hard_code[fast_call - 7..fast_call - 4].iter().map(|ins| ins.kind).collect::<Vec<_>>(),
        [get(0), count(61184), op("eq")]);
    let fast_dispatch = fast_call - 4;
    assert_eq!(hard_code[fast_dispatch].kind, Kind::If(fast_call + 4));
    assert_eq!(hard_code[fast_dispatch + 1..fast_call].iter().map(|ins| ins.kind).collect::<Vec<_>>(),
        [get(0), get(1), get(2)]);
    assert_eq!(hard_code[fast_call + 1].kind, op("or"));
    assert_eq!(hard_code[fast_call + 2].kind, Kind::Return);
    assert!(hard_code[..fast_call - 7].iter().all(|ins|
        matches!(ins.kind, Kind::Local(_) | Kind::Text { .. } | Kind::Op(_))
            && ![set(0), set(1), set(2)].contains(&ins.kind)));
    assert!(fast_dispatch < *reduced);
    let last = meter.indices["clock_last"];
    let last_call = unique(&meter.functions[hard], last);
    let last_dispatch = last_call - 4;
    assert_eq!(last_call, fast_call + 11);
    assert!(hard_tokens.contains(
        "sel 61184 eq if sel a b clock_100 or return end sel 32512 eq if sel a b clock_last or return end"
    ), "the final 111 scan requires all other slots on entry");
    assert_eq!(hard_code[last_dispatch].kind, Kind::If(last_call + 4));
    let last_code = &meter.functions[last].code;
    let [(begin, _, end)] = meter.prefix_loops("clock_last").try_into().unwrap();
    assert!(meter.tokens("clock_last").contains(
        "a 1 shr >p a 2 shr b lt if p b clock_111 return end b 1 shl >twice loop p twice lt if break end"
    ), "the 111 cutoff must double a representable divisor");
    assert!(last_code.iter().all(|ins| ![set(0), set(1)].contains(&ins.kind)));
    assert_eq!(last_code.iter().filter(|ins| ins.kind == set(3)).count(), 1);
    let no_reduction = clock_last_dispatch(meter);
    let last_body = last_code[begin..end].iter().map(|ins| match ins.kind {
        Kind::Loop | Kind::If(_) => 1,
        Kind::Return | Kind::Break(_) | Kind::Else(_) | Kind::End(None) => 0,
        kind => instruction_ticks(kind, calls),
    }).sum::<u64>();
    prices.insert(last, 0);
    prices.insert(only_100, 0);
    prices.insert(meter.indices["clock_111"], 0);
    let fast_entry = meter.prefix_scan_cost("clock_hard", &[1; 4], &prices,
        |pc| (pc == fast_dispatch).then_some(true));
    let fast = clock_100_cost(meter, calls, fast_entry);
    let edge_code = &meter.functions[meter.indices["clock_111"]].code;
    let small = meter.indices["clock_111_small"];
    let small_dispatch = unique(&meter.functions[meter.indices["clock_111"]], small) - 3;
    assert!(edge_tokens.starts_with("fn clock_111 p b | edges zeros near tails prior start mask part : p 32768 lt if p b clock_111_small return end "));
    let edge_scan = clock_111_loop(edge_code, 2, calls);
    let small_code = &meter.functions[small].code;
    assert!(small_code.iter().all(|ins| ![set(0), set(1)].contains(&ins.kind)),
        "the packed 111 scan must preserve its inputs");
    let small_scan = clock_111_loop(small_code, 2, calls);
    assert!(meter.tokens("clock_111_small").starts_with("fn clock_111_small p b | pair divisor bias : p 128 lt if "));
    assert!(meter.tokens("clock_111_small").contains("p 35185445863425 times 1152675210780966911 meet >pair b 32767 meet"));
    assert!(meter.tokens("clock_111_small").ends_with("pair 4 shr 576188069258921983 meet >pair end 0 ;"));
    assert_eq!(small_code.iter().filter(|ins| ins.kind == set(2)).count(), 3);
    let mut rates = [(0, 0); 8];
    let mut quick = [[0; 2]; 8];
    for (groups, rate) in rates.iter_mut().enumerate() {
        let small_price = meter.path_cost_on("clock_111_small", &[1], calls, |pc| {
            if pc == 3 { Some(groups == 0) }
            else if pc == small_scan.0 { Some(false) }
            else { None }
        }) + if groups == 1 { 4 * small_scan.1 } else { 0 };
        prices.insert(small, small_price);
        let edges = meter.path_cost_on("clock_111", &[1], &prices, |pc| {
            if pc == small_dispatch { Some(groups < 2) }
            else if pc == edge_scan.0 { Some(false) }
            else { None }
        }) + if groups >= 2 { groups as u64 * edge_scan.1 } else { 0 };
        prices.insert(meter.indices["clock_111"], edges);
        quick[groups] = [true, false].map(|no_body| {
            prices.insert(last, meter.prefix_scan_cost("clock_last", &[1], &prices,
                |pc| (pc == no_reduction).then_some(no_body)));
            meter.prefix_scan_cost("clock_hard", &[1; 4], &prices, |pc| {
                if pc == fast_dispatch { Some(false) } else if pc == last_dispatch { Some(true) } else { None }
            })
        });
        prices.insert(last, 0);
        let price = |known| meter.prefix_scan_cost("clock_hard", &[1; 4], &prices, |pc| {
            if pc == fast_dispatch { Some(false) }
            else if pc == before_101 { known }
            else if pc == only_111 { Some(true) }
            else { None }
        });
        *rate = (price(None), price(Some(false)));
    }
    let ordinary = [false, true].map(|has_pair|
        meter.prefix_scan_cost("clock_hard", &[1; 4], &prices, |pc| {
            if pc == fast_dispatch { Some(false) }
            else if pc == pair_dispatch { Some(has_pair) }
            else if pc == only_111 { Some(false) }
            else { None }
        }));
    let when_101_absent = meter.prefix_scan_cost("clock_hard", &[1; 4], &prices,
        |pc| match pc {
            pc if pc == fast_dispatch => Some(false),
            pc if pc == before_101 || pc == publish_101 => Some(true),
            _ => None,
        });
    let body_rates: Vec<_> = hard_loops.iter().map(|&(start, _, end)| {
        hard_code[start..end].iter().map(|ins| match ins.kind {
            Kind::Loop | Kind::If(_) => 1,
            Kind::Return | Kind::Break(_) | Kind::Else(_) | Kind::End(None) => 0,
            kind => instruction_ticks(kind, calls),
        }).sum::<u64>()
    }).collect();
    // Price a transition from the general scan to the 111-only path
    // using the entry mask, including the call that fills the last slot.
    let [short_bodies, missing_100, missing_101, missing_111] = clock_hard_scan_costs(
        &body_rates, ordinary, rates, when_101_absent, &fast, quick, last_body,
    );

    let mut direct = calls.clone();
    direct.insert(slots, 0);
    direct.insert(hard, 0);
    direct.insert(div_used, 0);
    let closing = BTreeMap::from([(final_start, final_start + 3), (start, start + 3)]);
    let hard_cost = |rounds: u64, bodies: &[u64; 28]| {
        let traversal = meter.path_cost_with_closing("clock_trials", &[rounds + 1; 2], &direct, &closing,
            |pc| (pc == prefix_dispatch || pc == final_dispatch).then_some(false));
        outer(rounds, traversal + bodies[rounds as usize])
    };
    let easy_short = (4..=5).map(|r| hard_cost(r, &short_bodies)).max().unwrap();
    let short = small_short.max(easy_short);
    // Drop the first pair (possible inversion) and the last
    // (exact division). At 22 rounds, absence of 111 would cost
    // at least 128 bits of width while a positive pair remains.
    assert!(missing_111_drops()[20] >= 128);
    assert!(meter.tokens("clock_trials").contains(
        "short not if 20224 >sel 18 count lt if 24320 >sel end"
    ), "100 must be included from round 19");
    assert!(meter.tokens("clock_trials").contains(
        "21 count lt if 57088 >sel end count 4 eq if"
    ), "111 must be included from round 22");
    let medium_by_missing = [(missing_100, 27), (missing_101, 27), (missing_111, 21)]
        .map(|(bodies, limit)| (6..=limit).map(|r| hard_cost(r, &bodies)).max().unwrap());
    let medium = *medium_by_missing.iter().max().unwrap();
    println!("clock_board by rounds 1..5 {short}, 6..27 {medium}, 28..92 {saturated}");
    println!("clock_board medium by missing slot 100/101/111 {medium_by_missing:?}");
    println!("clock_board short split 1..3 {small_short}, 4..5 {easy_short}");
    [small_short, easy_short, medium, saturated]
}

const LOW_BITS: usize = 8;
const MODULUS: usize = 1 << LOW_BITS;

// At shift k the restoring trial is (a >> k) - 2*b*(q >> (k+1)).
// Its low LOW_BITS-k digits only depend on the three residues.
fn may_lack_100(a: usize, b: usize, q: usize) -> bool {
    (0..LOW_BITS).all(|k| {
        let n = (a >> k).wrapping_sub(2 * b * (q >> (k + 1)));
        n & !b & n.wrapping_sub(b) & ((MODULUS >> k) - 1) == 0
    })
}

// For each total round count and entry position, enclose the widths
// of (a,b) by an upper bound for a and a lower bound for b.
type Widths100 = [[(usize, usize); 28]; 28];

fn suffixes_100() -> (Vec<Vec<(u128,u128)>>, Vec<Vec<(usize,u128)>>) {
    // If call 2 still lacks 100, the first divisor was odd. All final
    // trials have already run, so no odd dividend can be followed by
    // an even divisor (bit 0 would give 100). From call 2 we have a>b.
    const M: usize = MODULUS;
    const N: usize = M / 2;
    let index = |a: usize, b: usize| a / 2 * N + b / 2;
    let mut completed = vec![Vec::new(); N * N];
    let mut finals = vec![Vec::new(); N * N];
    let mut terminal = vec![(0, 0); N * N];
    for a in (1..M).step_by(2) {
        for b in (1..M).step_by(2) {
            // At exact division the odd quotient is >=3. Its smallest
            // representative in residue class 1 is M+1.
            let s = index(a, b);
            let q = (3..=M + 1).step_by(2).find(|q| q * b % M == a).unwrap();
            terminal[s] = ((q * b) as u128, b as u128);
            for q in (2..=M).step_by(2) {
                // All nonterminal quotients are positive even. Their
                // final trial is the remainder c. Proper prefixes need
                // only lack 100 on the way to a later missing entry.
                let c = a.wrapping_sub(q * b) % M;
                if c & !b & c.wrapping_sub(b) != 0 { continue; }
                let edge = (index(b, c), q as u128);
                finals[s].push(edge);
                if may_lack_100(a, b, q) { completed[s].push(edge); }
            }
        }
    }

    // For a suffix of length r, bound each word below. Since a=q*b+c,
    // minima from different successors can only enlarge the interval.
    let mut need = vec![vec![], terminal];
    let infinity = 1u128 << 64;
    for len in 2..27 {
        let mut lower = vec![(infinity, infinity); N * N];
        for (s, row) in finals.iter().enumerate() {
            for &(to, q) in row {
                let (b, c) = need[len - 1][to];
                lower[s].0 = lower[s].0.min(q * b + c);
                lower[s].1 = lower[s].1.min(b);
            }
        }
        need.push(lower);
    }
    (need, completed)
}

fn absent_100_widths() -> Widths100 {
    const M: usize = MODULUS;
    const N: usize = M / 2;
    let (need, completed) = suffixes_100();
    // Validate the actual suffix table before using the round-19 preset.
    // The checker enumerates divisors, remainders and quotients independently.
    assert!(omega64lang_core::front_guard::check_preset_100(&need));
    let floor = |cap: u128, s: usize| {
        let a = (2 * (s / N) + 1) as u128;
        if cap < a { 0 } else { cap - (cap - a) % M as u128 }
    };
    let width = |x: u128| 128 - x.leading_zeros() as usize;
    let mut bounds = [[(0, 65); 28]; 28];
    for (rounds, limits) in bounds.iter_mut().enumerate().skip(2) {
        limits[1] = (64, 1);
        let mut caps: Vec<_> = (0..N * N).map(|s| floor(u64::MAX as u128, s)).collect();
        for pos in 2..=rounds {
            let left = rounds + 1 - pos;
            let mut next = vec![0; N * N];
            for (s, &cap) in caps.iter().enumerate() {
                let (a, b) = need[left][s];
                if cap < a { continue; }
                limits[pos].0 = limits[pos].0.max(width(cap));
                limits[pos].1 = limits[pos].1.min(width(b));
                if left == 1 { continue; }
                for &(to, q) in &completed[s] {
                    let (b, c) = need[left - 1][to];
                    let upper = floor(cap.saturating_sub(c) / q, to);
                    if upper >= b { next[to] = next[to].max(upper); }
                }
            }
            caps = next;
        }
    }
    bounds
}

fn limits_100() -> &'static Widths100 {
    // The arithmetic bounds are independent of instruction prices.
    static LIMITS: std::sync::OnceLock<Widths100> = std::sync::OnceLock::new();
    LIMITS.get_or_init(absent_100_widths)
}

#[test]
fn low_trial_filter_matches_independent_subtraction() {
    // Add a high bit to b so every residue c is a valid remainder.
    // Include q = MODULUS, whose representative must remain positive.
    for b in (MODULUS + 1..2 * MODULUS).step_by(2) {
        for c in (1..MODULUS).step_by(2) {
            for q in (2..=MODULUS).step_by(2) {
                let a = q * b + c;
                let witness = (0..LOW_BITS).any(|k| {
                    let trial = (a >> k) % (2 * b);
                    (0..LOW_BITS - k).any(|j| {
                        let bit = 1 << j;
                        trial & bit != 0 && b & bit == 0 && trial % bit >= b % bit
                    })
                });
                assert_eq!(may_lack_100(a % MODULUS, b % MODULUS, q), !witness, "{a}/{b}");
            }
        }
    }
}

#[test]
fn missing_100_widths_cover_restoring_trials() {
    let check = |x: u64, y: u64, widths: &Widths100| {
        let (mut a, mut b) = (u128::from(x), u128::from(y));
        let mut pairs = Vec::new();
        while b != 0 {
            pairs.push((a, b));
            (a, b) = (b, a % b);
        }
        let hit = |n: u128, b| (0..64).any(|j| {
            let bit = 1 << j;
            n & bit != 0 && b & bit == 0 && n % bit >= b % bit
        });
        if pairs.len() < 4 || pairs.iter().any(|&(a, b)| hit(a % (2 * b), b)) {
            return 0;
        }
        for (i, &(a, b)) in pairs.iter().enumerate() {
            let (upper, lower) = widths[pairs.len()][i + 1];
            assert!(128 - a.leading_zeros() as usize <= upper, "{x}/{y} call {}", i + 1);
            assert!(128 - b.leading_zeros() as usize >= lower, "{x}/{y} call {}", i + 1);
            if (1..64).any(|k| hit((a >> k) % (2 * b), b)) { return i + 1; }
        }
        pairs.len()
    };
    let widths = limits_100();
    let mut longest = 0;
    for y in 1..128 {
        for x in 0..512 {
            longest = longest.max(check(x, y, widths));
        }
    }
    assert!(longest >= 4);
    // The final trials of 203/895 miss 100. Its second call adds
    // the slot, so requiring all suffix prefixes to miss is unsound.
    assert_eq!(check(203, 895, widths), 2);
    // An initial inversion, then quotient 2 and remainder 5.
    // The first two ordered dividends have widths 64 and 63.
    let x = (1u64 << 62) + 67;
    assert_eq!(check(x, 2 * x + 5, widths), 3);
}

// Consider completed ordered calls while 111 is still absent.
// A and B are the leading eleven bits, padded on the right. Once
// aligned, the dividend prefix is below 2*b. A 111 on its retained
// bits with borrow starting at a retained column survives truncation:
// the highest differing lower bit already forces that borrow.
fn missing_111_drops() -> &'static [usize; 21] {
    static DROPS: std::sync::OnceLock<[usize; 21]> = std::sync::OnceLock::new();
    DROPS.get_or_init(|| {
        let (drops, certificate) = top_drop_certificate();
        check_preset_111(&certificate, drops).expect("invalid 111 drop certificate or bounds")
    })
}

fn top_drop_certificate() -> ([usize; 21], Vec<[u8; 20]>) {
    const BITS: usize = 11;
    const ONE: usize = 1 << (BITS - 1);
    let mut pairs = Vec::new();
    let mut from = vec![Vec::new(); 2 * ONE];
    for a in ONE..2 * ONE {
        for b in ONE..=a {
            if (0..BITS).any(|k| {
                let n = a >> k;
                n & b & n.wrapping_sub(b) != 0
            }) { continue; }
            from[a].push((pairs.len(), b));
            pairs.push((a, b));
        }
    }

    // The last completed pair has no constraint on the next trial.
    // Its normalized drop lies in [2^-e, (A-B+1)/ONE).
    let mut loss: Vec<usize> = pairs.iter().map(|&(a, b)|
        if a == b { BITS } else { BITS - 1 - (a - b).ilog2() as usize }
    ).collect();
    // For two completed pairs, use a = q*b + c in units of the
    // leading bit of c divided by ONE. With e = log2(a)-log2(c),
    // m = q << (log2(b)-log2(c)) is an integer >= 2^e. It must fit
    // m*B+C < (A+1)*2^e and A*2^e < m*(B+1)+C+1. Test the largest
    // integer satisfying the first inequality. Round e >= BITS down to BITS.
    let edges: Vec<Vec<_>> = pairs.iter().zip(&loss).map(|(&(a, b), &lo)| {
        from[b].iter().map(|&(next, c)| {
            let drop = (lo..BITS).find(|&e| {
                let m = (((a + 1) << e) - c - 1) / b;
                m >= 1 << e && (a << e) < m * (b + 1) + c + 1
            }).unwrap_or(BITS);
            (next, drop)
        }).collect()
    }).collect();
    let mut drops = [0; 21];
    let mut certificate = vec![[0u8; 20]; ONE * ONE];
    for (step, bound) in drops[1..].iter_mut().enumerate() {
        if step > 0 {
            loss = edges.iter().map(|row| {
                row.iter().map(|&(next, drop)| drop + loss[next]).min().unwrap()
            }).collect();
        }
        *bound = *loss.iter().min().unwrap();
        for (&(a, b), &cost) in pairs.iter().zip(&loss) {
            certificate[(a - ONE) * ONE + b - ONE][step] = u8::try_from(cost).unwrap();
        }
    }
    (drops, certificate)
}

#[test]
fn preset_111_rejects_invalid_drop_bounds() {
    let (drops, mut table) = top_drop_certificate();
    assert_eq!(drops[20], 128);
    assert!(check_preset_111(&table[1..], drops).is_none());

    // Zero claims isolate failures in the certificate itself.
    let conservative = [0; 21];
    assert_eq!(check_preset_111(&table, conservative), Some(conservative));
    // The normalized pair (1024, 1024) survives the no-111 filter.
    for (step, bad) in [(0, 12), (9, 255), (19, 126)] {
        let old = table[0][step];
        table[0][step] = bad;
        assert!(check_preset_111(&table, conservative).is_none(), "step {step}");
        table[0][step] = old;
    }
    table.push([0; 20]);
    assert!(check_preset_111(&table, drops).is_none());
}

#[test]
fn preset_111_rejects_raised_middle_bound_with_original_certificate() {
    let (drops, certificate) = top_drop_certificate();
    assert_eq!(check_preset_111(&certificate, drops), Some(drops));
    for slot in [0, 1, 10, 20] {
        let mut raised = drops;
        raised[slot] += 1;
        assert!(check_preset_111(&certificate, raised).is_none(), "drop slot {slot}");
    }
}

#[test]
fn missing_111_drops_cover_unnormalized_trials() {
    let lower = missing_111_drops();
    // Split 21 completed pairs into adjacent prefixes of 20 and 1.
    assert!(lower[20] + lower[1] > 128);
    let width = |n: u64| 64 - n.leading_zeros() as usize;
    let mut longest = 0;
    for x in 1..=1024u64 {
        for y in 1..x.min(512) {
            let (mut a, mut b) = (x, y);
            let mut steps = 0;
            while a % b != 0 {
                if (0..width(a)).any(|k| {
                    let n = (a >> k) % (2 * b);
                    n & b & n.wrapping_sub(b) != 0
                }) { break; }
                (a, b) = (b, a % b);
                steps += 1;
                assert!(width(a) > width(b), "{x}/{y} at {steps}");
                assert!(width(x) + width(y) >= lower[steps] + width(a) + width(b), "{x}/{y}");
                assert!(may_reach_111(lower, steps + 2, width(a), width(b)), "{x}/{y} at {steps}");
            }
            longest = longest.max(steps);
        }
    }
    assert!(longest >= 4);
}

#[test]
fn missing_111_width_filter_counts_only_completed_pairs() {
    let drops = missing_111_drops();
    for (position, a, b, keep) in [
        (1, 63, 64, true),   // initial inversion
        (2, 64, 64, true),   // no completed ordered pairs
        (12, 42, 40, true), // 82 remaining bits plus 46 already consumed
        (12, 43, 40, false),
        (22, 2, 1, false),   // exact division still needs a positive pair
        (23, 2, 1, true),    // beyond the certified table
    ] {
        assert_eq!(may_reach_111(drops, position, a, b), keep, "position {position}, widths {a}/{b}");
    }
}

#[test]
fn clock_missing_111_requires_the_entire_trial_sequence() {
    let width = |x: u64| 64 - x.leading_zeros();
    for (x, y, expected) in [
        (255, 8191, None), // initial inversion
        (3, 2, None),
        (u64::MAX, 1 << 63, None),
        (63, 29, None),   // remainder 5 leads to the next case
        (29, 5, Some(1)), // the current pair supplies 111 after an absent pair
    ] {
        let mut first = None;
        let r = restore(&mut ColumnUses::default(), x, y, |k, _, row| {
            if row.inputs.contains(&[1, 1, 1]) { first.get_or_insert(k); }
        });
        assert_eq!(first, expected, "{x}/{y}");
        assert_eq!(width(r) < width(y), first.is_none(), "{x}/{y}");
    }
}

fn completed_without_100_or_111(position: usize, a: usize, b: usize, c: usize) -> bool {
    // The first pair can be inverted. For any ordered pair let n
    // be the B-bit prefix and y the divisor. If n < y, their top
    // bit witnesses 111. For x = floor(n/2) < y, no 100 or 111
    // means x & (x-y) == 0. Thus x is a submask of y-x-1 and
    // 2*x < y, so n <= y. With n = y the remainder fits A-B bits.
    position == 1 || c <= a.saturating_sub(b)
}

#[test]
fn clock_double_absence_bounds_only_completed_ordered_pairs() {
    let width = |x: u64| 64 - x.leading_zeros() as usize;
    for (x, y) in [(255u64, 8191u64), (2_097_151, 8191), (7936, 7681)] {
        let (mut a, mut b) = (x, y);
        let mut pairs = Vec::new();
        while b != 0 {
            let mut used = ColumnUses::default();
            let mut hit = None;
            restore(&mut used, a, b, |k, _, row| {
                if row.inputs.contains(&[1, 0, 0]) || row.inputs.contains(&[1, 1, 1]) {
                    assert_ne!(k, 0, "final trial {a}/{b}");
                    hit = Some(k);
                }
            });
            let c = a % b;
            pairs.push((width(a), width(b), width(c), hit));
            (a, b) = (b, c);
        }
        assert_eq!(pairs.len(), 6);
        for (i, (a, b, c, hit)) in pairs.into_iter().enumerate() {
            let fits = completed_without_100_or_111(i + 1, a, b, c);
            if hit.is_some() {
                assert_eq!((x, i, a, b, c), (7936, 0, 13, 13, 8));
                assert!(!completed_without_100_or_111(2, a, b, c));
                break;
            }
            assert!(fits, "{x}/{y} at {i}");
            if c == 0 { assert_eq!(i, 5); }
            else if i != 0 || x >= y { assert_eq!(a, b + c); }
            else { assert!(a < b && c == a); }
        }
    }
}

fn clock_100_cost(meter: &Meter<'_>, calls: &BTreeMap<usize, u64>, entry: u64) -> [[u64; 65]; 65] {
    let loops = meter.prefix_loops("clock_100");
    let code = &meter.functions[meter.indices["clock_100"]].code;
    let set = |i| Kind::Local(Local::Set(i));
    assert!(code.iter().all(|ins| ![set(0), set(1)].contains(&ins.kind)),
        "clock_100 must preserve the input widths");
    let tokens = meter.tokens("clock_100");
    assert!(tokens.contains("b 1 plus >next_bit b next_bit meet if else 0 return end b 18446744073709551615 xor >mask"));
    assert!(tokens.contains("b 1 shl >b2 b 63 shr if 18446744073709551615 >twice else b2 >twice end a 1 shr >p loop p twice lt if break end"));
    assert!(tokens.contains("p 32768 lt if else next_bit mask meet >limit limit 32768 lt if 32768 >limit end"));
    assert!(tokens.contains("loop p limit lt if break end"));
    assert!(tokens.contains("p 4 shr >p end p 32768 lt if else 0 return end end b 32767 meet"));
    assert!(tokens.contains("p 35185445863425 times 1152675210780966911 meet >pair loop pair if else break end"));
    let [reduce, wide, narrow] = loops.as_slice() else { panic!("expected three 100 scans") };
    let get = |i| Kind::Local(Local::Get(i));
    let op = |name| Kind::Op(PRIMITIVES.iter().position(|p| p.0 == name).unwrap());
    assert_eq!([reduce, wide].map(|l| code[l.0 + 2].kind), [get(4), get(17)]);
    for (local, writes) in [(4, 2), (5, 1), (9, 1), (16, 1), (17, 2)] {
        assert_eq!(code.iter().filter(|ins| ins.kind == set(local)).count(), writes);
    }
    let branch = |words: &[Kind]| code.windows(words.len() + 1).position(|w| {
        w[..words.len()].iter().map(|ins| ins.kind).eq(words.iter().copied())
            && matches!(w[words.len()].kind, Kind::If(_))
    }).unwrap() + words.len();
    let wide_dispatch = branch(&[get(2), Kind::Local(Local::Push(32768)), op("lt")]);
    assert!(reduce.2 < wide_dispatch && wide_dispatch < wide.0);
    let empty_tail = BTreeMap::from([(reduce.0, reduce.1), (wide.0, wide.1)]);
    let overhead = |branch: &dyn Fn(usize) -> Option<bool>| entry
        + meter.path_cost_with_closing("clock_100", &[1; 3], calls, &empty_tail, |pc| {
            if pc == narrow.1 { Some(false) } else { branch(pc) }
        });
    let fixed = [false, true].map(|wide| overhead(&|pc| {
        (pc == wide_dispatch).then_some(!wide)
    }));
    let unit_guard = branch(&[get(1), get(16), op("meet")]);
    assert!(unit_guard < reduce.0);
    let unit = overhead(&|pc| (pc == unit_guard).then_some(false));
    let rates: Vec<_> = loops.iter().map(|&(start, _, end)| {
        code[start..end].iter().map(|ins| match ins.kind {
            Kind::Loop | Kind::If(_) => 1,
            Kind::Return | Kind::Break(_) | Kind::Else(_) | Kind::End(None) => 0,
            kind => instruction_ticks(kind, calls),
        }).sum::<u64>()
    }).collect();
    let mut table = [[0; 65]; 65];
    for (a, row) in table.iter_mut().enumerate().skip(1) {
        for (b, ticks) in row.iter_mut().enumerate().skip(1) {
            if b == 1 { *ticks = unit; continue; }
            // Shift k >= 1 is reduced exactly when q >= 2^(k+1).
            // For operand widths a,b the quotient width is a-b or a-b+1.
            // Price that many visits even when a witness returns early.
            let drop = a.saturating_sub(b);
            *ticks = (drop.saturating_sub(2)..=drop.saturating_sub(1)).map(|r| {
                let n = a - 1 - r;
                let wide = n.saturating_sub(15).div_ceil(4);
                let narrow = (n - 4 * wide).div_ceil(4);
                fixed[usize::from(wide != 0)]
                    + r as u64 * rates[0] + wide as u64 * rates[1] + narrow as u64 * rates[2]
            }).max().unwrap();
        }
    }
    table
}

fn clock_last_dispatch(meter: &Meter<'_>) -> usize {
    let code = &meter.functions[meter.indices["clock_last"]].code;
    let get = |i| Kind::Local(Local::Get(i));
    let op = |name| Kind::Op(PRIMITIVES.iter().position(|p| p.0 == name).unwrap());
    code.windows(11).enumerate().find_map(|(pc, window)| {
        window.iter().map(|ins| ins.kind).eq([
            get(0), Kind::Local(Local::Push(2)), op("shr"), get(1), op("lt"), Kind::If(pc + 11),
            get(2), get(1), Kind::Call(meter.indices["clock_111"]), Kind::Return, Kind::End(None),
        ]).then_some(pc + 5)
    }).expect("clock_last must dispatch on the absence of reduced prefixes")
}

fn clock_111_loop(code: &[source::Instruction], local: usize, calls: &BTreeMap<usize, u64>) -> (usize, u64) {
    let start = code.iter().position(|ins| ins.kind == Kind::Loop).unwrap();
    let end = code.iter().position(|ins| ins.kind == Kind::End(Some(start))).unwrap();
    assert_eq!(code.iter().filter(|ins| ins.kind == Kind::Loop).count(), 1);
    assert_eq!(code[start + 1].kind, Kind::Local(Local::Get(local)));
    assert_eq!(code[start + 2].kind, Kind::If(start + 4));
    assert_eq!(code[start + 3].kind, Kind::Else(start + 6));
    assert_eq!(code[start + 4].kind, Kind::Break(end + 1));
    let body = code[start..end].iter().map(|ins| match ins.kind {
        Kind::Loop | Kind::If(_) => 1,
        Kind::Return | Kind::Break(_) | Kind::Else(_) | Kind::End(None) => 0,
        kind => instruction_ticks(kind, calls),
    }).sum();
    (start + 2, body)
}

fn clock_hard_scan_costs(
    rates: &[u64], ordinary: [u64; 2], edges: [(u64, u64); 8], when_101_absent: u64,
    fast: &[[u64; 65]; 65], quick: [[u64; 2]; 8], last_body: u64,
) -> [[u64; 28]; 4] {
    const WIDTH: usize = 64;
    let limits = limits_100();
    let width_without_100: [usize; 28] = std::array::from_fn(|pos|
        limits.iter().map(|row| row[pos].0).max().unwrap()
    );
    let drops = missing_111_drops();
    // A 100-known entry that does not yet have 101 either exits
    // early or publishes 101, whose extra cost is incurred once.
    let first_101 = edges.iter().map(|&(all, base)|
        all.saturating_sub(base.max(when_101_absent))).max().unwrap();
    let price_pair = |a: usize, b: usize, known_100: bool| {
        // A reduced prefix at shift k >= 1 has width at least B+1.
        // It consumes that prefix before either ordinary phase.
        (0..=a.saturating_sub(b + 1)).map(|r| {
            let n = a - 1 - r;
            let reduced = r as u64 * rates[0];
            if known_100 {
                return reduced + edges[n / 8].1.max(when_101_absent);
            }
            // Each wide body consumes two prefixes, including the
            // first narrow prefix when the wide count is odd.
            let wide = n.saturating_sub(31).div_ceil(2);
            let narrow = n.saturating_sub(2 * wide);
            let paired = narrow.saturating_sub(15).div_ceil(2);
            let four = narrow.saturating_sub(2 * paired);
            let overhead = ordinary[usize::from(n >= 16)];
            overhead + reduced + wide as u64 * rates[1] + paired as u64 * rates[2]
                + four.div_ceil(4) as u64 * rates[3]
        }).max().unwrap()
    };
    let mut pair = [[(0, 0); WIDTH + 1]; WIDTH + 1];
    let mut final_slot = [[0; WIDTH + 1]; WIDTH + 1];
    // The last slot is 111 only when both 100 and 101 were present
    // on entry. Otherwise a call may still publish either of them.
    for (a, row) in pair.iter_mut().enumerate().skip(1) {
        for (b, cost) in row.iter_mut().enumerate().skip(1) {
            let normal = price_pair(a, b, true);
            let specialized = (0..=a.saturating_sub(b + 1)).map(|r| {
                let n = a - 1 - r;
                (r as u64 * last_body + quick[n / 8][usize::from(r != 0)]).max(r as u64 * rates[0] + when_101_absent)
            }).max().unwrap();
            final_slot[a][b] = specialized;
            // Retain both rates for the short chains with exceptional masks.
            *cost = (price_pair(a, b, false), normal.max(specialized));
        }
    }
    // For a missing 111, track 100 absent, 100 alone, and both
    // 100 and 101. The final-trial pass can produce any of them.
    let scan = |limit: usize, missing_111: bool, preset_100: bool| {
        let mut missing_100 = [0; 28];
        let mut known_100 = [0; 28];
        let mut paths = [[(None, None, None); WIDTH + 1]; WIDTH + 1];
        for row in paths.iter_mut().skip(1) {
            for state in row.iter_mut().skip(1) {
                *state = ((!preset_100).then_some(0u64), missing_111.then_some(0u64), missing_111.then_some(0u64));
            }
        }
        for position in 1..=limit {
            let mut best_missing = 0;
            let mut next = [[(None, None, None); WIDTH + 1]; WIDTH + 1];
            let next_ordered = position - 1;
            let next_cap = if position == 1 { WIDTH }
                else { (WIDTH - next_ordered / 2).min(82 - 3 * next_ordered) };
            for a in 1..=WIDTH {
                for b in 1..=WIDTH {
                    // Apply the width bound only to paths missing 111.
                    // Skip the initial, possibly inverted pair. The two-step
                    // drops telescope to the loss in the sum of both widths.
                    if missing_111 && !may_reach_111(drops, position, a, b) {
                        continue;
                    }
                    let (unknown, partial, known) = paths[a][b];
                    if unknown.is_none() && partial.is_none() && known.is_none() { continue; }
                    let (mut full, mut trimmed) = pair[a][b];
                    if !missing_111 { full = full.max(fast[a][b]); }
                    if !missing_111 { trimmed += first_101; }
                    let keep_missing = unknown.map(|ticks| ticks + full);
                    let finish_missing = unknown.map(|ticks| ticks + full.max(trimmed));
                    let early = when_101_absent + a.saturating_sub(b + 1) as u64 * rates[0];
                    let keep_partial = partial.map(|ticks| ticks + early);
                    let finish_known = known.map(|ticks| ticks + final_slot[a][b])
                        .max(partial.map(|ticks| ticks + trimmed));
                    best_missing = best_missing.max(finish_missing.unwrap_or(0));
                    if let Some(ticks) = finish_known {
                        // An ordered suffix ending in exact division has
                        // final pair >= (2,1). Each earlier quotient is
                        // positive. Include the entry that supplies 111
                        // even if no further prefix calls are necessary.
                        let (mut x, mut y) = (2u64, 1u64);
                        for best in &mut known_100[position..=limit] {
                            if position > 1 && (x.ilog2() as usize >= a || y.ilog2() as usize >= b) {
                                break;
                            }
                            *best = (*best).max(ticks);
                            (x, y) = (x + y, x);
                        }
                    }
                    if position == limit { continue; }
                    if b > next_cap { continue; }
                    // A full-width X_2 requires two full-width
                    // inputs and an initial inversion.
                    let rem_cap = if position == 1 { if a == WIDTH { b } else { b.min(63) } }
                        else { b.min(a - 1) };
                    // While 111 stays absent, each restored remainder
                    // is below the divisor's highest bit H. Inductively
                    // the trial is below 2H, and [H, divisor) would
                    // borrow into the shared top bit, witnessing 111.
                    // Apply this only to successors, even on inversion.
                    let rem_cap = if missing_111 { rem_cap.min(b - 1) } else { rem_cap };
                    for c in 1..=rem_cap {
                        let (next_unknown, next_partial, next_known) = &mut next[b][c];
                        let fits_both = completed_without_100_or_111(position, a, b, c);
                        if !missing_111 || fits_both && b <= width_without_100[position + 1] {
                            let prior = if missing_111 { keep_missing } else { finish_missing };
                            *next_unknown = (*next_unknown).max(prior);
                        }
                        if missing_111 {
                            *next_partial = (*next_partial).max(finish_missing.max(keep_partial));
                            *next_known = (*next_known).max(finish_missing.max(finish_known));
                        }
                    }
                }
            }
            missing_100[position] = best_missing;
            paths = next;
        }
        [missing_100, known_100]
    };
    let [mut short, _] = scan(5, false, false);
    let mut missing = clock_missing_100_costs(limits, &pair, fast, rates[0], when_101_absent);
    // If the union lacks 100 then prefix 1 forces every divisor
    // odd, and every final trial also lacks 100. Call 2 must
    // therefore fit the nonempty suffix interval for this length.
    // A zero cap rules it out, including an inverted first pair.
    assert!(limits[19..].iter().all(|row| row[2].0 == 0));
    let [_, mut known] = scan(18, true, false);
    let [_, preset] = scan(21, true, true);
    known[19..].copy_from_slice(&preset[19..]);
    // With 100 present and 101 still absent, every prior call
    // returned before the ordinary loops. Their reduction counts
    // telescope from the first ordered width to the last call.
    let mut missing_101 = [0; 28];
    for calls in 1..=27 {
        missing[calls] += first_101;
        known[calls] += first_101;
        let ordered = calls.saturating_sub(2);
        let width_cap = (WIDTH - ordered / 2).min(82 - 3 * ordered);
        for a in 1..=width_cap {
            let reductions = if calls == 1 { 0 } else { (WIDTH - a).saturating_sub(ordered / 2) };
            let earlier = (calls as u64 - 1) * when_101_absent + reductions as u64 * rates[0];
            for &(_, last) in &pair[a][1..] {
                missing_101[calls] = missing_101[calls].max(earlier + last + first_101);
            }
        }
    }
    // Both 100 and 111 were priced for the actual round count.
    for path in [&mut short, &mut missing_101] {
        for i in 1..path.len() { path[i] = path[i].max(path[i - 1]); }
    }
    [short, missing, missing_101, known]
}

fn clock_missing_100_costs(
    limits: &Widths100, pair: &[[(u64, u64); 65]; 65], fast: &[[u64; 65]; 65],
    reduction: u64, before_101: u64,
) -> [u64; 28] {
    const KNOWN_101: usize = 1;
    const KNOWN_111: usize = 2;
    const ONLY_100: usize = KNOWN_101 | KNOWN_111;
    let mut bounds = [0; 28];
    for rounds in 6..=27 {
        // The final-trial traversal can already have either other slot.
        let mut prior = vec![[[Some(0u64); 4]; 65]; 65];
        for pos in 1..=rounds {
            let (upper, lower) = limits[rounds][pos];
            let mut next = vec![[[None; 4]; 65]; 65];
            for a in 1..=upper {
                for b in lower..=if pos == 1 { 64 } else { a - 1 } {
                    let (full, trimmed) = pair[a][b];
                    // From call 2 all divisors are odd on this path:
                    // the first completed pair rules out an even divisor,
                    // and an odd dividend with an even divisor has 100
                    // in its final trial. A two-bit divisor is therefore 3,
                    // which takes the same repunit exit as 1.
                    let fast_cost = fast[a][if pos > 1 && b == 2 { 1 } else { b }];
                    let early = before_101 + a.saturating_sub(b + 1) as u64 * reduction;
                    let rem = if pos == 1 { a.min(b) } else { (a - 1).min(b) };
                    for (flags, ticks) in prior[a][b].into_iter().enumerate() {
                        let Some(ticks) = ticks else { continue; };
                        let last = if flags == ONLY_100 { fast_cost } else { full.max(trimmed).max(early) };
                        bounds[rounds] = bounds[rounds].max(ticks + last);
                        for after in flags..=ONLY_100 {
                            if after & flags != flags { continue; }
                            let mut cap = rem;
                            if after & KNOWN_111 == 0 && pos > 1 { cap = cap.min(a - b); }
                            let body = if flags == ONLY_100 { fast_cost }
                                else if after & KNOWN_101 == 0 { early } else { full };
                            next[b][cap][after] = next[b][cap][after].max(Some(ticks + body));
                        }
                    }
                }
            }
            // Each edge covers all positive remainder widths <= its cap.
            for row in &mut next {
                for c in (1..64).rev() {
                    for flags in 0..=ONLY_100 {
                        row[c][flags] = row[c][flags].max(row[c + 1][flags]);
                    }
                }
            }
            prior = next;
        }
    }
    bounds
}

fn compiler_calls(meter: &Meter) -> BTreeMap<usize, u64> {
    let mut calls = BTreeMap::new();
    for name in [
        "line_end",
        "fields_of",
        "parse_row",
        "number",
        "parse",
        "machine",
        "sel_column_proofs",
        "render",
        "compile_self",
        "ordered",
    ] {
        calls.insert(meter.indices[name], 0);
    }
    for (name, loops) in [
        ("not", &[][..]),
        ("between", &[]),
        ("digit", &[]),
        ("space", &[]),
        ("nl", &[]),
        ("append_word", &[]),
        ("op_names", &[]),
        ("operation_index", &[]),
        ("operation_id", &[]),
        ("view_names", &[]),
        ("width", &[]),
        ("accepts", &[]),
        ("compatible", &[]),
        ("on_line", &[]),
        ("layout", &[3]),
        ("argument", &[]),
        ("output_line", &[]),
        ("rust_row", &[4]),
        ("publish", &[]),
        ("node_fields", &[9]),
        ("sel_bit", &[]),
        ("sel_tag", &[]),
        ("sel_pair", &[]),
        ("sel_digits", &[4]),
        ("sel_column_tables", &[17]),
        ("sel_logic_tables", &[4, 5]),
        ("sel_column_kind", &[]),
        ("sel_address_axes", &[]),
        ("sel_plane_part", &[4]),
        ("sel_no11_part", &[4]),
        ("sel_transpose_swap", &[]),
        ("sel_row_name", &[]),
        ("sel_ok_board", &[65]),
        ("sel_error", &[]),
        ("sel_statement", &[]),
        ("table", &[17, 49]),
        ("write_group", &[17]),
        ("div_used", &[]),
        ("guard_set", &[]),
        ("extra_tables", &[45, 9, 65, 29]),
        ("sum_digits", &[33]),
        ("sum_word", &[]),
        ("div_board", &[21]),
        ("factor_slots", &[]),
        ("dictionary", &[65]),
        ("trial_slots", &[]),
        ("long_div", &[65]),
        ("increments", &[]),
        ("clock_ones", &[]),
        ("clock_tail", &[]),
        ("clock_mixed", &[64]),
        ("clock_slots", &[64; 4]),
        ("crt_board", &[3]),
        ("lane_board", &[7, 7]),
        // Four lanes, each with the sign digit outside the 15-step loop.
        // Both guards follow the last body, with no extra loop visit.
        ("component_board", &[4, 15]),
        ("count_board", &[31, 65]),
    ] {
        let cost = match name {
            "clock_slots" | "clock_mixed" => meter.prefix_scan_cost(name, loops, &calls, |_| None),
            "operation_id" | "width" | "accepts" | "compatible" | "layout" =>
                meter.path_cost(name, loops, &calls),
            _ => meter.cost(name, loops, &calls),
        };
        calls.insert(meter.indices[name], cost);
    }

    // Only the clock emits four live pairs followed by a prebuilt tail.
    // The other boards still pay the full 32 pairs including their wrapper.
    let mut clock = calls.clone();
    let digits = meter.indices["sum_digits"];
    let board = &meter.functions[meter.indices["clock_board"]];
    let mut widths = board.code.windows(2).filter(|w| w[1].kind == Kind::Call(digits));
    assert_eq!(widths.next().unwrap()[0].kind, Kind::Local(Local::Push(8)));
    assert!(widths.next().is_none());
    clock.insert(digits, meter.cost("sum_digits", &[5], &calls));
    let paths = clock_board_cost(meter, &clock);
    calls.insert(meter.indices["clock_board"], *paths.iter().max().unwrap());
    calls
}

#[test]
#[should_panic(expected = "clock_board count must only change in the remainder loop")]
fn clock_meter_rejects_rewriting_the_saturation_count() {
    let dispatch = "count 28 lt if x y count clock_trials >sel else 65280 >sel end";
    let changed = COMPILER.replace(dispatch, &format!("27 count lt if 2 >count end\n  {dispatch}\n  out >count"));
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock_trials must receive the original clock_board pair and count")]
fn clock_meter_rejects_substituting_the_trial_pair() {
    let changed = COMPILER.replacen("x y count clock_trials", "a b count clock_trials", 1);
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock_board must preserve both input operands before clock_trials")]
fn clock_meter_rejects_restoring_a_replaced_trial_operand() {
    let dispatch = "count 28 lt if x y count clock_trials >sel else 65280 >sel end";
    let changed = COMPILER.replacen(dispatch, &format!("y >b 1 >y\n  {dispatch}\n  b >y"), 1);
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "prefix scan must branch on the round count")]
fn clock_meter_rejects_dispatch_on_a_different_operand() {
    let changed = COMPILER.replace("count 4 lt if\n      sel x y position clock_slots",
        "x 4 lt if\n      sel x y position clock_slots");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "prefix scan must stop at a zero divisor")]
fn clock_meter_rejects_a_closing_guard_on_the_dividend() {
    let changed = COMPILER.replace("y not if break end\n    count 4 lt if",
        "x not if break end\n    count 4 lt if");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "only the first two pairs may dispatch a mixed scan")]
fn clock_meter_rejects_a_third_mixed_call() {
    let changed = COMPILER.replace("1 position lt if `late mixed clock scan`",
        "2 position lt if `late mixed clock scan`");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "short prefix scan must increment position after each call")]
fn clock_meter_rejects_a_repeated_short_position() {
    let changed = COMPILER.replace("position 1 plus >position", "position 0 plus >position");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "final-trial scan must stop at a zero divisor")]
fn clock_meter_rejects_a_final_trial_guard_on_the_dividend() {
    let changed = COMPILER.replace("b not if break end\n    a 1 shr b rem",
        "a not if break end\n    a 1 shr b rem");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
fn clock_mixed_respects_the_short_dispatch_and_analytic_exits() {
    let meter = Meter::new();
    let start = meter.functions.last().unwrap().pos;
    let entry = meter.functions[meter.indices["clock_mixed"]].code[0].pos;
    for (x, y, count, mixed) in [
        (9_223_372_036_854_775_812u64, 9_223_372_036_854_775_809u64, 2, 0),
        (9_223_372_036_854_775_812, 4_611_686_018_427_387_905, 3, 1),
        (9_223_372_036_854_775_814, 9_223_372_036_854_775_809, 4, 0),
        (9_223_372_036_854_775_874, 9_223_372_036_854_775_809, 5, 0),
        (18_446_744_073_709_551_252, 9_223_372_036_854_775_458, 5, 0),
        (18_446_744_073_709_551_607, 9_223_372_036_854_775_800, 2, 0),
        (1_152_922_604_118_999_040, 9_223_389_629_049_208_834, 5, 0),
    ] {
        let main = format!(
            "fn main | out : buf >out out {x} {y} {count} clock_trials append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;"
        );
        let mut source = format!("{}{main}", &COMPILER[..start]);
        let replay = |source: &str| {
            let test = Meter::parse(source);
            super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
                .unwrap()
        };
        let original = replay(&source);
        source.insert_str(entry, "0 drop ");
        let charged = replay(&source);
        assert_eq!(charged.files, original.files);
        assert_eq!(charged.stats.ticks - original.stats.ticks, 3 * mixed, "{x} / {y}");
    }
}

#[test]
#[should_panic(expected = "111 must be included from round 22")]
fn clock_meter_requires_the_proved_111_threshold() {
    let bad = COMPILER.replace("21 count lt if 57088", "22 count lt if 57088");
    assert_ne!(bad, COMPILER);
    compiler_calls(&Meter::parse(&bad));
}
#[test]
#[should_panic(expected = "100 must be included from round 19")]
fn clock_meter_requires_the_proved_100_threshold() {
    let bad = COMPILER.replace("18 count lt if 24320", "17 count lt if 24320");
    assert_ne!(bad, COMPILER);
    compiler_calls(&Meter::parse(&bad));
}


#[test]
fn clock_100_rejects_false_suffix_bounds() {
    use omega64lang_core::front_guard::check_preset_100;
    let (mut t, _) = suffixes_100();
    assert!(check_preset_100(&t));
    // State (1,1) mod 256 admits the terminal pair (257,1).
    // Its predecessor with q=2 has residues (3,1) and value 515.
    for (row, index, bad) in [(1,0,258), (2,128,516), (18,0,u64::MAX as u128)] {
        let saved = std::mem::replace(&mut t[row][index].0, bad);
        assert!(!check_preset_100(&t), "row {row} index {index}");
        t[row][index].0 = saved;
    }
}

#[test]
fn clock_trials_include_each_slot_at_its_proved_threshold() {
    let meter = Meter::new();
    let start = meter.functions.last().unwrap().pos;
    for count in [18, 19, 21, 22] {
        for inverted in [false, true] {
            let (mut x, mut y) = (2u64, 1u64);
            for _ in 1..count - usize::from(inverted) { (x, y) = (x + y, x); }
            if inverted { (x, y) = (y, x); }
            let (mut a, mut b) = (x, y);
            let mut used = ColumnUses::default();
            let mut has_100 = false;
            let mut has_111 = false;
            for _ in 0..count {
                let r = restore(&mut used, a, b, |_, _, row| {
                    has_100 |= row.inputs.contains(&[1, 0, 0]);
                    has_111 |= row.inputs.contains(&[1, 1, 1]);
                });
                (a, b) = (b, r);
            }
            assert!(has_100 && has_111 && b == 0);
            let source = format!(
                "{}fn main | out : buf >out out {x} {y} {count} clock_trials append_word drop \
                 `program.rs` out save `program.nodes` buf save 0 ;", &COMPILER[..start]);
            let run = |src: &str| {
                let test = Meter::parse(src);
                super::replay::replay(&test.functions, src.as_bytes(), COMPILER_FUEL as usize).unwrap()
            };
            let base = run(&source);
            let charged = run(&source.replace("57088 >sel", "0 drop 57088 >sel"));
            let first = run(&source.replace("24320 >sel", "0 drop 24320 >sel"));
            assert_eq!(first.files, base.files);
            assert_eq!(first.stats.ticks - base.stats.ticks, if count >= 19 { 3 } else { 0 });
            assert_eq!(base.files.rust.as_deref().unwrap(), b" 65280");
            assert_eq!(base.files, charged.files);
            assert_eq!(charged.stats.ticks - base.stats.ticks, if count == 22 { 3 } else { 0 });
        }
    }
}

#[test]
fn clock_switches_prefix_scans_at_four_rounds() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    for (x, y, count, slots, hard) in [
        (9_223_372_036_854_775_732u64, 4_611_686_018_427_387_861u64, 3, true, false),
        (9_223_372_036_854_775_814, 9_223_372_036_854_775_809, 4, false, true),
        (18_446_744_073_709_551_252, 9_223_372_036_854_775_458, 5, false, true),
        (169, 420, 6, false, true),
    ] {
        let source = format!(
            "{}fn main | out : buf >out out {x} {y} {count} clock_trials append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &COMPILER[..start],
        );
        let test = Meter::parse(&source);
        let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        for (name, expected) in [("clock_slots", slots), ("clock_hard", hard)] {
            let mut charged = source.clone();
            charged.insert_str(test.functions[test.indices[name]].code[0].pos, "0 drop ");
            let changed = Meter::parse(&charged);
            let with_charge = super::replay::replay(&changed.functions, charged.as_bytes(), COMPILER_FUEL as usize)
                .unwrap();
            assert_eq!(run.files, with_charge.files);
            assert_eq!(with_charge.stats.ticks > run.stats.ticks, expected, "{count} rounds in {name}");
        }
    }
}

#[test]
#[should_panic(expected = "prefix scan must advance by its accounted prefix count")]
fn clock_meter_rejects_a_nonhalving_prefix_scan() {
    let changed = COMPILER.replacen("prefix 1 shr >prefix", "prefix 0 shr >prefix", 1);
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
fn clock_meter_checks_short_prefix_cutoffs() {
    // The divisor-three table runs before low is initialized. Comparing
    // against low instead of checking for zero never ends the scan.
    let table = "prefix not if break end";
    let changed = COMPILER.replacen(table, "prefix low lt if break end", 1);
    assert_ne!(changed, COMPILER);
    for (compiler, valid) in [(COMPILER, true), (changed.as_str(), false)] {
        let start = Meter::parse(compiler).functions.last().unwrap().pos;
        let input = format!(
            "{}fn main | out : buf >out out 22 3 2 clock_trials append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &compiler[..start],
        );
        let test = Meter::parse(&input);
        let result = super::replay::replay(&test.functions, input.as_bytes(), FUEL_PER_ROW as usize);
        if valid {
            assert_eq!(result.unwrap().files.rust.as_deref().unwrap(), b" 61184");
        } else {
            assert!(result.err().unwrap().contains("tick limit exceeded"));
        }
    }
    let reject = |source: &str| {
        let failure = std::panic::catch_unwind(|| compiler_calls(&Meter::parse(source)))
            .expect_err("invalid prefix cutoff was charged as a finite loop");
        let message = failure.downcast_ref::<String>().map(String::as_str)
            .or_else(|| failure.downcast_ref::<&str>().copied()).unwrap();
        assert!(message.contains("short prefix cutoff"), "{message}");
    };
    reject(&changed);
    let guard = "prefix stop lt if break end";
    let mut checked = 0;
    for (start, _) in COMPILER.match_indices(guard) {
        let mut source = COMPILER.to_owned();
        source.replace_range(start..start + guard.len(), "prefix prefix lt if break end");
        reject(&source);
        checked += 1;
    }
    assert_eq!(checked, 4);
}

#[test]
#[should_panic(expected = "medium reduction must stop at twice the divisor")]
fn clock_meter_rejects_an_unbounded_reduction_phase() {
    let changed = COMPILER.replace("p twice lt if break end\n    p twice rem >n\n    n b minus >d",
        "p low lt if break end\n    p twice rem >n\n    n b minus >d");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "ordinary prefix scans must switch fields at bit 31")]
fn clock_meter_rejects_a_wide_prefix_in_the_paired_scan() {
    let changed = COMPILER.replace("stop 2147483648 lt if 2147483648 >wide_stop end",
        "stop 4294967296 lt if 4294967296 >wide_stop end");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "each 111 edge must have seven lower zeros")]
fn clock_meter_rejects_charging_short_gaps_as_long_runs() {
    let changed = COMPILER.replace("edges zeros 7 shl meet", "edges zeros 6 shl meet");
    assert!(changed != COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "the 111 scan must remove exactly one edge")]
fn clock_meter_rejects_extra_write_to_remaining_edges() {
    let original = "edges if else 0 return end";
    let changed = COMPILER.replace(original, "p >edges edges if else 0 return end");
    assert!(changed != COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "the 111 scan must remove exactly one edge")]
fn clock_meter_rejects_overwriting_the_lowest_edge() {
    let original = "edges prior meet >edges";
    let changed = COMPILER.replace(original, "0 >prior edges prior meet >edges");
    assert!(changed != COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
fn clock_meter_charges_extra_work_on_each_possible_slot_call() {
    let meter = Meter::new();
    let costs = |m: &Meter| {
        let mut calls = compiler_calls(m);
        calls.insert(m.indices["sum_digits"], m.cost("sum_digits", &[5], &calls));
        clock_board_cost(m, &calls)
    };
    let before = costs(&meter);
    // A conditional charge in front of clock_last must not become
    // the dispatch for skipping reduction. At (2^63+9)/16 the
    // reduced arm pays all 512 operations on its first visit.
    let marker = "a 1 shr >p\n  a 2 shr b lt";
    let extra = format!("a 2 shr b lt not if {}end\n  {marker}", "0 drop ".repeat(512));
    let changed = COMPILER.replacen(marker, &extra, 1);
    assert_ne!(changed, COMPILER);
    let reduced_entry = |m: &Meter| {
        let pc = clock_last_dispatch(m);
        let calls = BTreeMap::from([(m.indices["clock_111"], 0), (m.indices["not"], m.cost("not", &[], &BTreeMap::new()))]);
        m.prefix_scan_cost("clock_last", &[1], &calls, |i| (i == pc).then_some(false))
    };
    assert!(reduced_entry(&Meter::parse(&changed)) >= reduced_entry(&meter) + 512 * 3);
    // One literal and one drop cost three ticks. The loop path walker
    // allows a partial final visit. A zero divisor precludes a slot call.
    for (name, visits) in [
        ("clock_slots", [3, 0, 0, 0]),
        ("clock_mixed", [2, 0, 0, 0]),
        // Check marginal charges at the maximizing paths.
        ("clock_hard", [0, 5, 18, 0]),
        ("clock_trials", [1, 1, 1, 0]),
        // The final board guard exits to the expensive proof suffix,
        // so the maximum path never adds a write on that visit.
        ("append_word", [3, 5, 18, 92]),
    ] {
        let mut extra = COMPILER.to_owned();
        extra.insert_str(meter.functions[meter.indices[name]].code[0].pos, "0 drop ");
        let after = costs(&Meter::parse(&extra));
        for i in 0..4 {
            assert_eq!(after[i] - before[i], 3 * visits[i], "{name}, path {i}");
        }
    }
    let body = COMPILER.replacen("prefix stop lt if break end\n    prefix twice rem >n",
        "prefix stop lt if break end\n    0 drop prefix twice rem >n", 1);
    assert_ne!(body, COMPILER);
    let after = costs(&Meter::parse(&body));
    assert_eq!(after[0] - before[0], 3 * 2 * 63);
    assert_eq!(after[1..], before[1..]);

    let reduced = COMPILER.replace("p twice lt if break end\n    p twice rem >n",
        "p twice lt if break end\n    0 drop p twice rem >n");
    assert_ne!(reduced, COMPILER);
    let after = costs(&Meter::parse(&reduced));
    assert!(after[1] > before[1]);
    // Marginal charge on the maximizing path. An individual path
    // can perform more reductions while taking fewer ordinary scans.
    assert_eq!(after[2] - before[2], 3 * 45);
    assert_eq!([after[0], after[3]], [before[0], before[3]]);

    let charged = COMPILER.replace("b mask meet >part", "0 drop b mask meet >part");
    assert!(charged != COMPILER);
    let after = costs(&Meter::parse(&charged));
    assert!(after[2] > before[2]);
    assert_eq!([after[0], after[3]], [before[0], before[3]]);

    let paired = COMPILER.replace("p 2147483649 times 4611686016279904255 meet >pair",
        "0 drop p 2147483649 times 4611686016279904255 meet >pair");
    assert_ne!(paired, COMPILER);
    let after = costs(&Meter::parse(&paired));
    assert!(after[1] > before[1]);
    assert!(after[2] > before[2]);
    assert_eq!([after[0], after[3]], [before[0], before[3]]);

    let four = COMPILER.replace("p 35185445863425 times 1152675210780966911 meet >pair",
        "0 drop p 35185445863425 times 1152675210780966911 meet >pair");
    assert_ne!(four, COMPILER);
    let after = costs(&Meter::parse(&four));
    assert!(after[1] > before[1]);
    assert!(after[2] > before[2]);
    assert_eq!([after[0], after[3]], [before[0], before[3]]);

    let wide = COMPILER.replace("p wide_stop lt if break end\n    p 1 shr >n",
        "p wide_stop lt if break end\n    0 drop p 1 shr >n");
    assert_ne!(wide, COMPILER);
    let after = costs(&Meter::parse(&wide));
    assert!(after[1] > before[1]);
    assert!(after[2] > before[2]);
    assert_eq!([after[0], after[3]], [before[0], before[3]]);
}

#[test]
fn short_clock_fits_its_static_budget() {
    let meter = Meter::new();
    let mut calls = compiler_calls(&meter);
    calls.insert(meter.indices["sum_digits"], meter.cost("sum_digits", &[5], &calls));
    let [one_to_three, four_to_five, _, _] = clock_board_cost(&meter, &calls);
    assert!(one_to_three.max(four_to_five) <= 19_055);
}

fn parse_row_cost(meter: &Meter<'_>, calls: &BTreeMap<usize, u64>) -> u64 {
    let row = meter.indices["parse_row"];
    let number = meter.indices["number"];
    assert!(
        check_operand_graph(
            &meter.functions,
            meter.indices["parse"],
            meter.indices["line_end"],
            meter.indices["fields_of"],
            row,
            meter.indices["not"],
            number,
            meter.indices["width"],
            meter.indices["accepts"],
            meter.bytes.as_bytes(),
            meter.indices["on_line"],
            meter.indices["layout"],
        ),
        "invalid operand graph",
    );

    // The separate digit and closing-visit allowances pay for the checked
    // number call in parse_row. All other edges need their own positive price.
    let mut pending = vec![row];
    let mut visited = BTreeSet::new();
    while let Some(caller) = pending.pop() {
        if !visited.insert(caller) {
            continue;
        }
        for instruction in &meter.functions[caller].code {
            let Kind::Call(callee) = instruction.kind else { continue; };
            assert!(
                calls.get(&callee).is_some_and(|&price| price > 0 || (caller == row && callee == number)),
                "parse_row dependency must have a positive price (function {caller} calls {callee})",
            );
            pending.push(callee);
        }
    }

    // check_operand_graph binds both writes to the decoded induction
    // variable and checks the back edge. The third comparison exits.
    meter.path_cost("parse_row", &[3], calls)
}

#[test]
fn ordinary_meter_is_derived_from_compiler_instructions() {
    ordinary_meter(&Meter::new());
}

#[test]
#[should_panic(expected = "parse_row dependency must have a positive price")]
fn ordinary_meter_rejects_a_free_digit_below_number() {
    let meter = Meter::new();
    let mut calls = compiler_calls(&meter);
    calls.insert(meter.indices["digit"], 0);
    parse_row_cost(&meter, &calls);
}

fn check_operand_scan_replay(changed: &str, inputs: [&str; 2]) {
    assert_ne!(changed, COMPILER);
    let mut added = [0; 2];
    for (i, input) in inputs.into_iter().enumerate() {
        let original = replay_column_run(COMPILER, input);
        let extra = replay_column_run(changed, input);
        assert_eq!(original.files, extra.files);
        added[i] = extra.stats.ticks - original.stats.ticks;
        println!(
            "input {input:?}: VM base {}, changed {}, added {}, same outputs",
            original.stats.ticks, extra.stats.ticks, added[i]
        );
    }
    assert!(added[0] > 0 && added[1] > added[0]);

    let invalid = "# heading\n\nplus 18446744073709551616 0 0\nunknown";
    let original_error = replay_front(COMPILER, invalid, COMPILER_FUEL as usize).unwrap_err();
    let changed_error = replay_front(changed, invalid, COMPILER_FUEL as usize).unwrap_err();
    println!("original error {original_error:?}, changed error {changed_error:?}");
    assert!(original_error.ends_with("invalid operand 1 on line 3"));
    assert_eq!(original_error, changed_error);
}

#[test]
#[should_panic(expected = "invalid operand graph")]
fn ordinary_meter_rejects_repeating_the_operand_number() {
    let changed = COMPILER.replacen(
        "token start radix err number >raw",
        "token start radix err number >raw token start radix err number drop",
        1,
    );
    check_operand_scan_replay(&changed, ["plus 0 0 0", "plus 0000000000000000 0 0"]);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "invalid operand graph")]
fn ordinary_meter_rejects_an_operand_scan_hidden_in_on_line() {
    let changed = COMPILER.replacen(
        "fn on_line msg line | : msg ` on line ` cat msg line num msg ;",
        "fn on_line msg line | start : msg ` on line ` cat msg len >start \
         msg line num msg start 10 msg number drop msg ;",
        1,
    );
    check_operand_scan_replay(&changed, ["plus 0 0 0", &format!("{}plus 0 0 0", "#\n".repeat(9))]);
    ordinary_meter(&Meter::parse(&changed));
}

fn clock_selector_spans(
    meter: &Meter<'_>, calls: &BTreeMap<usize, u64>, (head, call, end): (usize, usize, usize),
) -> Option<(u64, u64)> {
    let parent = meter.indices["sel_column_proofs"];

    // Only the actual selector spans need helper prices. The core
    // rechecks every selected quote and its nested leaf calls.
    let fields = meter.indices["node_fields"];
    let prices: Vec<_> = (0..parent).map(|id| calls.get(&id).copied().unwrap_or(0)).collect();
    clock_selector_cost(&meter.functions, parent, fields, head, call, end, &prices)
}

fn ordinary_meter(meter: &Meter<'_>) -> (u64, u64, u64) {
    let parent = meter.indices["sel_column_proofs"];
    let clock = meter.indices["clock_board"];
    let code = &meter.functions[parent].code;
    let span @ (_, call, _) = super::clock_call(&meter.functions, parent, clock).unwrap();
    let dispatch = call - 12;
    let branch = call - 9;

    let calls = compiler_calls(meter);
    let (before, after) = clock_selector_spans(meter, &calls, span)
        .expect("clock selector spans must have valid per-call prices");
    let line_end = |n| meter.cost("line_end", &[n], &calls);
    let fields_of = |outer, inner| meter.cost("fields_of", &[outer, inner], &calls);
    let parse = |n| meter.cost("parse", &[n], &calls);
    let number = |n| meter.cost("number", &[n], &calls);
    let render = |n| meter.cost("render", &[n], &calls);

    for name in ["sum_word","div_used","guard_set","div_board","dictionary","long_div","clock_slots","clock_board","crt_board","lane_board","component_board","count_board"] {
        println!("{name} {}",calls[&meter.indices[name]]);
    }
    let boards = |n, selected| meter.cost_on("sel_column_proofs", &[n, 65], &calls, selected);

    let line_scan = line_end(1) - line_end(0);
    let fields_outer = fields_of(1, 0) - fields_of(0, 0);
    let fields_inner = fields_of(1, 1) - fields_of(1, 0);
    let parse_line = parse(1) - parse(0);
    let number_digit = number(1) - number(0);
    let number_end = number(0) + meter.closing_guard("number", "i", "token").unwrap();
    let board_setup = boards(0, None);
    let board_row = boards(1, None) - board_setup;
    let render_row = render(1) - render(0);

    // ordinary_front_line_visits bounds line_end and the outer fields
    // loop by bytes + lines for a complete scan.
    // The inner fields loop visits at most bytes + four tokens per row.
    // number consumes at most the source bytes plus three closing visits
    // per row. The two render loops each have one final guard visit.
    let per_byte = line_scan + fields_outer + fields_inner + number_digit;
    let per_line = line_end(0) + line_scan + fields_of(0, 0) + fields_outer + parse_line;
    let operand_row = parse_row_cost(meter, &calls);
    let measured = omega64lang_core::front_guard::RowCharges {
        field: fields_inner, number: number_end, parse: operand_row, render: render_row,
    };
    let id = |name: &str| meter.indices[name];
    let paths = omega64lang_core::front_guard::RowPaths {
        operation:id("operation_id"),width:id("width"),accepts:id("accepts"),compatible:id("compatible"),
    };
    let (row_quote,scan_quote) = omega64lang_core::front_guard::outside_row_charges(
        &meter.functions,id("fields_of"),id("number"),id("parse_row"),id("layout"),id("render"),paths,
        id("line_end"),id("parse"),
    ).unwrap();
    assert_eq!(row_quote,measured);
    let scan = scan_quote.unwrap();
    assert_eq!(scan,omega64lang_core::front_guard::ScanCharges {
        line:line_scan,outer:fields_outer,digit:number_digit,line_fixed:line_end(0),
        fields_fixed:fields_of(0,0),parse_line,
    });
    assert_eq!(scan.totals(measured),(per_byte as u128,per_line as u128));
    let row_outside_boards = 4 * fields_inner + 3 * number_end + operand_row + render_row;
    println!("outside {row_outside_boards} = 4*{fields_inner} + 3*{number_end} + {operand_row} + {render_row}");
    let per_row = row_outside_boards + board_row;
    let fixed = 3
        + meter.cost("main", &[], &calls)
        + parse(1)
        + render(0) + meter.closing_guard("render", "at", "rows").unwrap()
        + board_setup + meter.closing_guard("sel_column_proofs", "at", "rows").unwrap();
    assert!(per_byte <= FUEL_PER_SOURCE_BYTE);
    assert!(per_line <= FUEL_PER_PHYSICAL_LINE);
    println!("per_byte {per_byte} lines {per_line} per_row {per_row} fixed {fixed}, board_row {board_row}, render {render_row}");
    println!("front {line_scan} {fields_outer} {fields_inner} {number_digit} board setup {board_setup}");
    assert!(fixed <= FUEL_FIXED);

    let non_clock = row_outside_boards + (boards(1, Some((branch, false))) - board_setup);
    let dispatch_ticks = code[dispatch..call].iter().map(|ins| match ins.kind {
        Kind::If(_) => 1,
        kind => instruction_ticks(kind, &calls),
    }).sum::<u64>();
    assert_eq!(dispatch_ticks, CLOCK_DISPATCH_FUEL);
    let rest = clock_row_rest(before, after, row_outside_boards)
        .expect("checked clock row exceeds FUEL_PER_ROW");
    // The child bound already includes its argument pops on entry.
    let clock_row = u128::from(rest) + u128::from(dispatch_ticks) + u128::from(calls[&clock]);
    let covered_row = u128::from(rest) + u128::from(CLOCK_DISPATCH_FUEL) + u128::from(CLOCK_COVERED_FUEL);
    println!("non-clock row {non_clock}, clock row {clock_row}, rest {rest}, covered row {covered_row}, selector spans {before}/{after}");
    assert!(non_clock <= FUEL_PER_ROW);
    assert!(per_row <= FUEL_PER_ROW);
    println!("source byte {per_byte}, physical line {per_line}, row {per_row}, fixed {fixed}");
    (before, after, rest)
}

#[test]
#[should_panic(expected = "clock_board must use the checked tick dispatch")]
fn clock_row_rejects_a_same_cost_read_of_the_raw_reference() {
    let changed = COMPILER.replace("rows at 5 plus get >x", "rows at 2 plus get >x");
    assert_ne!(changed, COMPILER);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "expected one clock_board call in sel_column_proofs")]
fn clock_row_rejects_another_call_target_of_the_same_arity() {
    let changed = COMPILER.replace("out nodes clock_board drop", "out nodes long_div drop");
    assert_ne!(changed, COMPILER);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "expected one clock_board call in sel_column_proofs")]
fn clock_row_rejects_an_extra_call() {
    let changed = COMPILER.replace("else\n      op 1 eq if 9241421688590303745 >y end",
        "else\n      x y witness sound sums pairs out nodes clock_board drop\n      op 1 eq if 9241421688590303745 >y end");
    assert_ne!(changed, COMPILER);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock_board must use the checked tick dispatch")]
fn clock_row_rejects_a_same_cost_dispatch_to_the_wrong_operation() {
    let changed = COMPILER.replace("op 14 eq if\n      x y witness sound sums pairs out nodes clock_board",
        "op 22 eq if\n      x y witness sound sums pairs out nodes clock_board");
    assert_ne!(changed, COMPILER);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock_board must use the checked tick dispatch")]
fn clock_row_rejects_substituting_the_second_operand_for_the_first() {
    let changed = COMPILER.replace("x y witness sound sums pairs out nodes clock_board",
        "y y witness sound sums pairs out nodes clock_board");
    assert_ne!(changed, COMPILER);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
fn clock_row_measures_the_tick_arm_and_excludes_work_in_the_other_arm() {
    let prices = ordinary_meter(&Meter::new());
    assert_eq!(prices, (551, 415, 5152));
    for work in ["0 drop", "nodes 0 names names sel_pair drop"] {
        let changed = COMPILER.replace("else\n      op 1 eq if 9241421688590303745 >y end",
            &format!("else\n      {work} op 1 eq if 9241421688590303745 >y end"));
        assert_ne!(changed, COMPILER);
        assert_eq!(ordinary_meter(&Meter::parse(&changed)), prices);
    }
}

fn clock_row_with_changed_helper(from: &str, to: &str) -> String {
    assert_eq!(COMPILER.matches(from).count(), 1);
    COMPILER.replacen(from, to, 1)
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_changed_field_limit() {
    let changed = clock_row_with_changed_helper("k 9 eq if break end", "k 10 eq if break end");
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_changed_field_start() {
    let changed = clock_row_with_changed_helper("1 >k loop k 9", "2 >k loop k 9");
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_an_extra_field_at_index_zero() {
    let changed = clock_row_with_changed_helper("1 >k loop k 9", "0 >k loop k 9");
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_changed_field_step() {
    let changed = clock_row_with_changed_helper(
        "k 1 plus >k\n  end 0\n;\nfn sel_column_proofs",
        "k 2 plus >k\n  end 0\n;\nfn sel_column_proofs",
    );
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_field_counter_write_in_the_body() {
    let changed = clock_row_with_changed_helper(
        "nodes rows at k plus get append_word drop",
        "nodes rows at k plus get append_word drop k 1 plus >k",
    );
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_branched_helper() {
    let header = "fn sel_statement spec proof name hyp goal | :";
    let changed = clock_row_with_changed_helper(header, &format!("{header} 1 if 0 drop end"));
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_straight_helper_calling_a_non_leaf() {
    let header = "fn sel_tag dest prefix row field index | :";
    let changed =
        clock_row_with_changed_helper(header, &format!("{header} dest prefix output_line drop"));
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_field_helper_calling_a_non_leaf() {
    let header = "fn node_fields nodes names views rows row at | k :";
    let changed =
        clock_row_with_changed_helper(header, &format!("{header} nodes names output_line drop"));
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
fn outside_row_charges_the_price_change_in_a_nested_leaf() {
    let header = "fn sel_tag dest prefix row field index | :";
    let changed = clock_row_with_changed_helper(header, &format!("{header} 0 drop"));
    assert_eq!(ordinary_meter(&Meter::parse(&changed)), (551, 418, 5155));
}

fn clock_row_with_added_work(work: &str) -> String {
    let at = "nodes nl drop\n    witness close cat";
    let changed = COMPILER.replace(at, &format!("{work}{at}"));
    assert_ne!(changed, COMPILER);
    changed
}

#[test]
fn clock_entry_checks_the_two_priced_spans_before_the_seed() {
    // 29,240 - 23,933 - 15 - 551 - 415 leaves 4,326 ticks before
    // allocating any work outside the selector. A push/drop costs three.
    let exact = clock_row_with_added_work(&"0 drop ".repeat(1442));
    let over = clock_row_with_added_work(&format!("{}x >x x >x ", "0 drop ".repeat(1441)));
    for (input, tail) in [(&exact, 415 + 4326), (&over, 415 + 4327)] {
        let meter = Meter::parse(input);
        let parent = meter.indices["sel_column_proofs"];
        let clock = meter.indices["clock_board"];
        let span = super::clock_call(&meter.functions, parent, clock).unwrap();
        assert_eq!(clock_selector_spans(&meter, &compiler_calls(&meter), span), Some((551, tail)));
    }
    // The two spans alone fit exactly. The shared parsing and rendering
    // charge still makes this a full-row rejection.
    assert_eq!(super::check_compiler_entry(exact.as_bytes()).unwrap_err(),
        "compiler source: tick row exceeds row budget");
    assert_eq!(super::check_compiler_entry(over.as_bytes()).unwrap_err(),
        "compiler source: tick selector exceeds row budget");
    assert_eq!(super::check_compiler_entry(COMPILER.as_bytes()), Ok(()));
}

#[test]
fn clock_row_includes_outside_work_without_wrapping() {
    use omega64lang_core::front_guard::RowCharges;
    let entry = RowCharges { field: 86, number: 36, parse: 3328, render: 406 };
    assert_eq!(entry.checked_rest(551,415),Some(5152));
    for charges in [
        RowCharges { field:u64::MAX, ..entry }, RowCharges { number:u64::MAX, ..entry },
        RowCharges { parse:u64::MAX, ..entry }, RowCharges { render:u64::MAX, ..entry },
    ] {
        assert_eq!(charges.checked_rest(551,415),None);
    }
    assert_eq!(clock_row_rest(551, 415, 4186), Some(5152));
    assert_eq!(clock_row_rest(551, 415 + 140, 4186), Some(5292));
    assert_eq!(clock_row_rest(551, 415 + 141, 0), Some(1107));
    assert_eq!(clock_row_rest(551, 415 + 141, 4186), None);
    assert_eq!(clock_row_rest(u64::MAX, 1, 0), None);
    assert_eq!(clock_row_rest(1, u64::MAX, 0), None);
    assert_eq!(clock_row_rest(551, 415, u64::MAX), None);
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_an_unpriced_scan_in_the_shared_tail() {
    let changed = clock_row_with_added_work("nodes 0 line_end drop ");
    for input in ["tick 10 5 0\n", "tick 10 5 0\ntick 9 9 0\n"] {
        let base = replay_column_run(COMPILER, input);
        let extra = replay_column_run(&changed, input);
        assert_eq!(base.files, extra.files);
        let added = extra.stats.ticks - base.stats.ticks;
        assert!(added > 4 * input.lines().count());
        println!(
            "input {input:?}: VM base {}, changed {}, added {added}, same outputs",
            base.stats.ticks, extra.stats.ticks
        );
    }
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
#[should_panic(expected = "clock selector spans must have valid per-call prices")]
fn clock_row_rejects_a_priced_helper_wrapping_an_unpriced_scan() {
    let header = "fn node_fields nodes names views rows row at | k :";
    let changed = COMPILER.replacen(header, &format!("{header} nodes 0 line_end drop"), 1);
    assert_ne!(changed, COMPILER);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
fn clock_row_selector_spans_reject_missing_mismatched_and_overflowing_prices() {
    let meter = Meter::new();
    let parent = meter.indices["sel_column_proofs"];
    let clock = meter.indices["clock_board"];
    let span = super::clock_call(&meter.functions, parent, clock).unwrap();
    let mut calls = compiler_calls(&meter);
    let fields = meter.indices["node_fields"];
    let quoted = calls.remove(&fields).unwrap();
    assert_eq!(clock_selector_spans(&meter, &calls, span), None);
    calls.insert(fields, quoted + 1);
    assert_eq!(clock_selector_spans(&meter, &calls, span), None);
    calls.insert(fields, u64::MAX);
    assert_eq!(clock_selector_spans(&meter, &calls, span), None);
    calls.insert(fields, quoted);
    let leaf = meter.indices["append_word"];
    let original = calls.remove(&leaf).unwrap();
    assert_eq!(clock_selector_spans(&meter, &calls, span), None);
    calls.insert(leaf, original+1);
    assert_eq!(clock_selector_spans(&meter, &calls, span), None);
    calls.insert(leaf, original);
    assert_eq!(clock_selector_spans(&meter, &calls, span), Some((551,415)));
}

#[test]
fn clock_row_accepts_the_exact_row_limit_with_added_work() {
    assert!(!omega64lang_core::front_guard::check_clock_row(u64::MAX));
    // A literal and drop cost 3. Reading and restoring x costs 2.
    let changed = clock_row_with_added_work(&format!("{}x >x ", "0 drop ".repeat(46)));
    assert_eq!(ordinary_meter(&Meter::parse(&changed)), (551, 415 + 140, 5152 + 140));
    assert_eq!(super::check_compiler_entry(changed.as_bytes()), Ok(()));
}

#[test]
fn clock_entry_rejects_one_tick_over_with_parsing_and_rendering() {
    let changed = clock_row_with_added_work(&"0 drop ".repeat(47));
    assert_eq!(super::check_compiler_entry(changed.as_bytes()).unwrap_err(),
        "compiler source: tick row exceeds row budget");
    assert_eq!(super::check_compiler_entry(COMPILER.as_bytes()), Ok(()));
}

#[test]
fn clock_entry_tracks_calls_across_local_helper_renames() {
    let rename = |text: &str| text.replace("fn compatible ", "fn compatiblx ")
        .replace("get compatible not", "get compatiblx not")
        .replace("operation_id", "operation_ix");
    let changed = rename(COMPILER);
    let original = Meter::new();
    let other = Meter::parse(&changed);
    assert_ne!(changed,COMPILER);
    assert_eq!(original.functions.len(),other.functions.len());
    for (a,b) in original.functions.iter().zip(&other.functions) {
        assert!(a.code.iter().map(|i| i.kind).eq(b.code.iter().map(|i| i.kind)));
    }
    assert_eq!(super::check_compiler_entry(changed.as_bytes()),Ok(()));
    assert_eq!(super::check_compiler_entry(rename(&layout_with_call("0 drop x >x x >x")).as_bytes())
        .unwrap_err(),"compiler source: tick row exceeds row budget");
}

#[test]
fn clock_entry_prices_work_before_layout_initialization() {
    let point = "2 >k\n  loop\n    op k views";
    let add = |work: &str| COMPILER.replacen(point,&format!("{work} {point}"),1);
    let changed = add("0 drop");
    assert_ne!(changed,COMPILER);
    assert_eq!(ordinary_meter(&Meter::parse(&changed)),(551,415,5155));
    assert_eq!(super::check_compiler_entry(changed.as_bytes()),Ok(()));
    assert_eq!(super::check_compiler_entry(add(&"0 drop ".repeat(47)).as_bytes()).unwrap_err(),
        "compiler source: tick row exceeds row budget");
}

#[test]
fn scan_price_totals_cover_both_limits_without_wrapping() {
    use omega64lang_core::front_guard::{RowCharges,ScanCharges};
    let row = RowCharges { field:86, number:36, parse:3328, render:406 };
    let base = ScanCharges { line:30, outer:105, digit:205, line_fixed:3, fields_fixed:8, parse_line:52 };
    assert_eq!(base.totals(row),(426,198));
    let full = ScanCharges { digit:212, parse_line:58, ..base };
    assert_eq!(full.totals(row),(433,204));
    assert_eq!(full.within_limits(row),(true,true));
    assert_eq!(ScanCharges { digit:213, ..full }.within_limits(row),(false,true));
    assert_eq!(ScanCharges { parse_line:59, ..full }.within_limits(row),(true,false));
    assert_eq!(ScanCharges { line:u64::MAX, ..base }.within_limits(row),(false,false));
    assert_eq!(ScanCharges { fields_fixed:u64::MAX, ..base }.within_limits(row),(true,false));
    assert_eq!(base.within_limits(RowCharges { field:u64::MAX, ..row }),(false,true));
}

// The operation lookup is the call that fills op on entry to parse_row.
// An unused suffix must not set the rate of number's digit lookup.
#[test]
fn scan_price_uses_the_operation_lookup_on_entry() {
    // A valid operation and a physical line number are both nonzero.
    // The failure branch must test the word stored by the lookup.
    let line = COMPILER.replacen("op not if `unknown operation`","line not if `unknown operation`",1);
    assert_ne!(line,COMPILER);
    assert_eq!(super::check_compiler_entry(line.as_bytes()).unwrap_err(),
        "compiler source: invalid operand scan or row arguments");
    let early = COMPILER.replacen("at 45056 eq","at 0 eq",1);
    assert_ne!(early,COMPILER);
    assert_eq!(super::check_compiler_entry(early.as_bytes()).unwrap_err(),
        "compiler source: invalid operand scan or row arguments");
    let entry = COMPILER.replacen("names index fields 0 get operation_id",
        "names index fields op get operation_id",1);
    let wrong = entry.replacen("rows line push 0",
        "rows line push 0 if names index fields 0 get digit drop drop drop end 0",1)
        .replacen("b 48 minus return","b 48 minus 0 plus 0 plus return",1);
    let meter = Meter::parse(&wrong);
    let calls = compiler_calls(&meter);
    assert_eq!(calls[&meter.indices["digit"]],141);
    let row = &meter.functions[meter.indices["parse_row"]].code;
    assert_eq!(row[17].kind,Kind::Call(meter.indices["operation_id"]));
    assert_eq!(row[18].kind,Kind::Local(Local::Set(6)));
    assert_eq!(super::check_compiler_entry(wrong.as_bytes()).unwrap_err(),
        "compiler source: unpriced tick row parsing or rendering");
    assert_eq!(super::check_compiler_entry(COMPILER.as_bytes()),Ok(()));
}

#[test]
fn scan_price_requires_a_real_fee_for_the_digit_call() {
    use omega64lang_core::front_guard::{outside_row_charges,RowPaths};
    let mut meter = Meter::new();
    let id = |name: &str| meter.indices[name];
    let paths = RowPaths { operation:id("operation_id"),width:id("width"),
        accepts:id("accepts"),compatible:id("compatible") };
    let quote = |functions:&[Function]| outside_row_charges(
        functions,id("fields_of"),id("number"),id("parse_row"),id("layout"),id("render"),
        paths,id("line_end"),id("parse"),
    ).unwrap();
    let prior = quote(&meter.functions);
    // A caller's helper selection must not shorten the digit price.
    let mut same = paths;
    same.operation = id("digit");
    let charged = outside_row_charges(&meter.functions,id("fields_of"),id("number"),
        id("parse_row"),id("layout"),id("render"),same,id("line_end"),id("parse")).unwrap();
    assert_eq!(charged.1,prior.1);
    let number = id("number");
    let original = meter.functions[number].code[20].kind;
    assert_eq!(original,Kind::Call(id("digit")));
    // Isolate the fee check. A loop is not a priced scalar leaf.
    meter.functions[number].code[20].kind = Kind::Call(id("line_end"));
    assert_eq!(quote(&meter.functions),(prior.0,None));
    meter.functions[number].code[20].kind = original;
    assert_eq!(quote(&meter.functions),prior);
}

#[test]
fn scan_price_preflight_keeps_the_byte_limit_and_first_error() {
    let with_digit = |work: &str| COMPILER.replacen("b 48 minus return",work,1);
    let cases = [
        ("0 if end b 48 minus 0 plus return",433),
        ("0 if 1 return end b 48 minus 0 plus return",434),
        ("b 48 minus 0 plus 0 plus return",436),
    ];
    for (work,expected) in cases {
        let changed = with_digit(work);
        let meter = Meter::parse(&changed);
        let calls = compiler_calls(&meter);
        let price = |name, loops: &[u64]| meter.cost(name,loops,&calls);
        let byte = price("line_end",&[1]) - price("line_end",&[0])
            + price("fields_of",&[1,1]) - price("fields_of",&[0,0])
            + price("number",&[1]) - price("number",&[0]);
        assert_eq!(byte,expected);
        let result = super::check_compiler_entry(changed.as_bytes());
        if expected <= FUEL_PER_SOURCE_BYTE {
            assert_eq!(result,Ok(()));
            ordinary_meter(&meter);
        } else {
            assert_eq!(result.unwrap_err(),"compiler source: scan exceeds source byte budget");
        }
    }
    let both = with_digit(cases[2].0).replace("line_end","line_end_old");
    assert_eq!(super::check_compiler_entry(both.as_bytes()).unwrap_err(),
        "compiler source: missing function line_end");
    let renamed = COMPILER.replace("fn digit ","fn digix ").replace("get digit >d","get digix >d");
    assert_ne!(renamed,COMPILER);
    assert_eq!(super::check_compiler_entry(renamed.as_bytes()),Ok(()));
    let both = clock_row_with_added_work(&"0 drop ".repeat(47))
        .replacen("b 48 minus return",cases[2].0,1);
    assert_eq!(super::check_compiler_entry(both.as_bytes()).unwrap_err(),
        "compiler source: tick row exceeds row budget");
    assert_eq!(super::check_compiler_entry(COMPILER.as_bytes()),Ok(()));
}

#[test]
#[should_panic(expected = "per_byte <= FUEL_PER_SOURCE_BYTE")]
fn scan_price_meter_detects_more_digit_work_with_identical_output() {
    // Keep the offsets in number's original failure report unchanged.
    let changed = COMPILER.replacen("# Decimal and hexadecimal words.","# Base 10/16 nums.",1)
        .replacen("b 48 minus return","b 48 minus 0 plus 0 plus return",1);
    assert_eq!(changed.len(),COMPILER.len());
    check_operand_scan_replay(&changed,["tick 3 2 0","tick 0000000000000003 2 0"]);
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
fn clock_entry_preserves_operand_lookup_order() {
    let changed = COMPILER.replace("line_end","line_end_old").replace("fields_of","fields_of_old");
    assert_eq!(super::check_compiler_entry(changed.as_bytes()).unwrap_err(),
        "compiler source: missing function line_end");
}

fn layout_with_call(after: &str) -> String {
    let point = "views 0 get >x views 1 get >y";
    COMPILER.replacen(point,&format!("0 digit drop {after} {point}"),1)
}

#[test]
fn clock_entry_prices_early_return_helpers() {
    // The meter charges all three guarded returns of digit, even when
    // only one is taken. Include the caller's push and drop as well.
    let exact = layout_with_call("x >x x >x x >x");
    let m = Meter::parse(&exact);
    let calls = compiler_calls(&m);
    assert_eq!(calls[&m.indices["digit"]],131);
    assert_eq!(parse_row_cost(&m,&calls),3468);
    assert_eq!(ordinary_meter(&m),(551,415,5292));
    assert_eq!(super::check_compiler_entry(exact.as_bytes()),Ok(()));
}

#[test]
fn clock_entry_rejects_one_tick_over_with_a_priced_helper() {
    let over = layout_with_call("0 drop x >x x >x");
    let m = Meter::parse(&over);
    assert_eq!(parse_row_cost(&m,&compiler_calls(&m)),3469);
    assert_eq!(super::check_compiler_entry(over.as_bytes()).unwrap_err(),
        "compiler source: tick row exceeds row budget");
}

#[test]
#[should_panic(expected = "checked clock row exceeds FUEL_PER_ROW")]
fn clock_entry_meter_rejects_one_tick_over_with_a_priced_helper() {
    ordinary_meter(&Meter::parse(&layout_with_call("0 drop x >x x >x")));
}

#[test]
fn clock_entry_prices_work_before_the_layout_loop_once() {
    let point = "2 >k\n  loop\n    op k views";
    let add = |work: &str| COMPILER.replacen(point,
        &format!("2 >k {work}\n  loop\n    op k views"),1);
    let changed = add("0 drop");
    assert_ne!(changed,COMPILER);
    assert_eq!(super::check_compiler_entry(changed.as_bytes()),Ok(()));
    assert_eq!(ordinary_meter(&Meter::parse(&changed)),(551,415,5155));
    assert_eq!(super::check_compiler_entry(add("0 >k").as_bytes()).unwrap_err(),
        "compiler source: unpriced tick row parsing or rendering");
    assert_eq!(super::check_compiler_entry(COMPILER.as_bytes()),Ok(()));
}

#[test]
fn clock_entry_prices_layout_work_and_checks_its_counter() {
    let point = "views 0 get >x views 1 get >y";
    let add = |work: &str| COMPILER.replacen(point,&format!("{work}{point}"),1);
    let exact = add(&format!("{}x >x ", "0 drop ".repeat(46)));
    assert_eq!(ordinary_meter(&Meter::parse(&exact)),(551,415,5292));
    assert_eq!(super::check_compiler_entry(exact.as_bytes()),Ok(()));
    let over = add(&"0 drop ".repeat(47));
    assert_eq!(super::check_compiler_entry(over.as_bytes()).unwrap_err(),
        "compiler source: tick row exceeds row budget");
    let counter = "k 1 plus 3 rem >k";
    for (from,change) in [
        (counter,"k 1 plus 4 rem >k"), (counter,"k 1 plus 3 rem >k 2 >k"),
        ("k 1 eq if break end","k 1 eq if 0 >op end k 1 eq if break end"),
        ("views 0 get >x","views 1 get >x"),
        ("views 0 get >x","0 >op views 0 get >x"),
        ("views 0 get >x","0 >views views 0 get >x"),
        ("op 7 eq if 4 return end","op 7 eq if 5 return end"),
        ("x 8 eq if y >x end","x 8 eq if x >x end"),
    ] {
        let bad = COMPILER.replacen(from,change,1);
        assert_eq!(super::check_compiler_entry(bad.as_bytes()).unwrap_err(),
            "compiler source: unpriced tick row parsing or rendering");
    }
    assert_eq!(super::check_compiler_entry(COMPILER.as_bytes()),Ok(()));
}

#[test]
#[should_panic(expected = "checked clock row exceeds FUEL_PER_ROW")]
fn clock_row_rejects_one_tick_over_the_row_limit_with_added_work() {
    let changed = clock_row_with_added_work(&"0 drop ".repeat(47));
    ordinary_meter(&Meter::parse(&changed));
}

#[test]
fn ordered_scan_meter_is_derived_from_compiler_instructions() {
    let meter = Meter::new();
    let mut calls = compiler_calls(&meter);
    let fields = |inner| meter.cost("fields_of", &[1, inner], &calls);
    let fields_inner = fields(1) - fields(0);
    // Charge the rule text to the same byte and line bounds as the front.
    // The remaining calls below exclude that text work and part rendering.
    // On rejection the scan can visit one additional guard or rule line.
    let number_end = meter.cost("number", &[1], &calls);
    let two_tokens = 2 * (fields_inner + number_end);
    let rules = meter.cost("rules_of", &[4097], &calls) + 4096 * two_tokens;
    calls.insert(meter.indices["rules_of"], rules);
    let transition = meter.cost("transition", &[], &calls);
    calls.insert(meter.indices["transition"], transition);
    let ordered = meter.aggregate_cost("ordered", &[17, 4097, 17], &calls) + number_end;
    println!("ordered scan overhead {ordered}");
    assert!(ordered <= omega64lang_core::business_bounds::ORDERED_SCAN_FUEL_BOUND);
}

fn replay_columns(input: &str) -> (String, String) {
    let (spec, proof, _) = replay_artifacts(input);
    (spec, proof)
}

fn replay_artifacts(input: &str) -> (String, String, String) {
    let run = replay_column_run(COMPILER, input);
    let spec = String::from_utf8(run.files.rust.unwrap()).unwrap();
    let joined = String::from_utf8(run.files.nodes.unwrap()).unwrap();
    let (proof, nodes) = joined.split_once('\0').unwrap();
    (spec, proof.to_owned(), nodes.to_owned())
}

fn replay_column_run(compiler: &str, input: &str) -> super::replay::Run {
    let start = Meter::parse(compiler).functions.last().unwrap().pos;
    // Reuse the self replay's two in-memory output slots for the specimen.
    let source = format!(
        "{}fn main | rows spec proof nodes : @{input}@ op_names parse >rows \
         buf >spec buf >proof buf >nodes rows spec proof nodes op_names sel_column_proofs drop \
         `program.rs` spec save proof 0 push proof nodes cat `program.nodes` proof save 0 ;\n",
        &compiler[..start]
    );
    let meter = Meter::parse(&source);
    super::replay::replay(&meter.functions, source.as_bytes(), COMPILER_FUEL as usize).unwrap()
}

#[test]
fn columns_bind_resolved_operands_and_keep_the_source_stem() {
    let (spec, proof) = replay_columns(
        "plus 10 0 0\nplus 12 0 0\nand $0 $1 0\nor $0 $1 0\nxor $0 $1 0\nmeet 10 12 0\n",
    );
    let hyp = format!("$ board{} $", " ok".repeat(64));
    let specs: Vec<_> = spec.lines().collect();
    let proofs: Vec<_> = proof.lines().collect();
    assert_eq!((specs.len(), proofs.len()), (12, 12));
    for (row, stem, family, result) in [
        (2, "row2op25ref3x0y1z0", "meet", 8u64),
        (3, "row3op26ref3x0y1z0", "union", 14),
        (4, "row4op27ref3x0y1z0", "xor", 6),
        (5, "row5op21ref0x10y12z0", "meet", 8),
    ] {
        let mut goal = "$ board".to_owned();
        for bit in 0..64 {
            let x = (10u64 >> bit) & 1;
            let y = (12u64 >> bit) & 1;
            let args = if result >> bit & 1 == 0 { "ok bad" } else { "bad ok" };
            goal.push_str(&format!(" ( {family}{x}{y} {args} )"));
        }
        goal.push_str(" $");
        for (index, suffix) in ["witness", "sound"].into_iter().enumerate() {
            let at = 2 * row + index;
            assert_eq!(specs[at], format!("theorem {stem}_{suffix}: {hyp} > {goal};"));
            assert_eq!(proofs[at], format!("pub theorem {stem}_{suffix} (h: {hyp}): {goal} = 'h;"));
        }
    }
}

#[test]
fn shift_columns_keep_wrapped_source_bits_and_resolved_distances() {
    let input = concat!(
        "plus 9223372036854775809 0 0\n",
        "plus 1 0 0\n",
        "shl $0 $1 0\n",
        "shr $0 $1 0\n",
        "shl $0 63 0\n",
        "shr $0 63 0\n",
        "shl $0 0 0\n",
        "shr $0 0 0\n",
    );
    let (spec, proof) = replay_columns(input);
    let specs: Vec<_> = spec.lines().collect();
    let proofs: Vec<_> = proof.lines().collect();
    assert_eq!((specs.len(), proofs.len()), (16, 16));
    let hyp = format!("$ board{} $", " ok".repeat(64));
    for (row, stem, left, distance, result) in [
        (2, "row2op28ref3x0y1z0", true, 1, 2u64),
        (3, "row3op29ref3x0y1z0", false, 1, 1u64 << 62),
        (4, "row4op28ref1x0y63z0", true, 63, 1u64 << 63),
        (5, "row5op29ref1x0y63z0", false, 63, 1),
        (6, "row6op28ref1x0y0z0", true, 0, 9223372036854775809),
        (7, "row7op29ref1x0y0z0", false, 0, 9223372036854775809),
    ] {
        let mut goal = "$ board".to_owned();
        for bit in 0..64 {
            let (source_bit, in_range) = if left {
                ((bit + 64 - distance) % 64, bit >= distance)
            } else {
                ((bit + distance) % 64, bit + distance < 64)
            };
            let a = (9223372036854775809u64 >> source_bit) & 1;
            let b = u8::from(in_range);
            let args = if result >> bit & 1 == 0 { "ok bad" } else { "bad ok" };
            goal.push_str(&format!(" ( meet{a}{b} {args} )"));
        }
        goal.push_str(" $");
        for (index, suffix) in ["witness", "sound"].into_iter().enumerate() {
            let at = 2 * row + index;
            assert_eq!(specs[at], format!("theorem {stem}_{suffix}: {hyp} > {goal};"));
            assert_eq!(proofs[at], format!("pub theorem {stem}_{suffix} (h: {hyp}): {goal} = 'h;"));
        }
    }
}

#[test]
fn board_columns_keep_both_three_bit_conditions() {
    let input = "plus 45 0 0\nplus 36 0 0\nplane $0 $1 0\nno11 0 0 0\n";
    let (spec, proof) = replay_columns(input);
    let specs: Vec<_> = spec.lines().collect();
    let proofs: Vec<_> = proof.lines().collect();
    assert_eq!((specs.len(), proofs.len()), (8, 8));
    let hyp = format!("$ board{} $", " ok".repeat(64));
    for (row, stem) in [(2, "row2op15ref3x0y1z0"), (3, "row3op19ref0x0y0z0")] {
        let mut goal = "$ board".to_owned();
        for i in 0..64 {
            let (a, b) = if row == 2 {
                (i & 45 & 7 == 36 & 7, i & 45 & 56 == 36 & 56)
            } else {
                let adjacent = i & (i << 1);
                (adjacent & 14 == 0, adjacent & 48 == 0)
            };
            let args = if a && b { "bad ok" } else { "ok bad" };
            goal.push_str(&format!(" ( meet{}{} {args} )", u8::from(a), u8::from(b)));
        }
        goal.push_str(" $");
        for (index, suffix) in ["witness", "sound"].into_iter().enumerate() {
            let at = 2 * row + index;
            assert_eq!(specs[at], format!("theorem {stem}_{suffix}: {hyp} > {goal};"));
            assert_eq!(proofs[at], format!("pub theorem {stem}_{suffix} (h: {hyp}): {goal} = 'h;"));
        }
    }
}

#[test]
fn matrix_columns_keep_mask_order_transpose_direction_and_source_stems() {
    let input = concat!(
        "pinch 9223372036854775937 0 0\n",
        "coherence 9223372036854775937 0 0\n",
        "transpose 9223372036854775937 0 0\n",
        "coherence $2 0 0\n",
        "transpose $3 0 0\n",
    );
    let (spec, proof) = replay_columns(input);
    let specs: Vec<_> = spec.lines().collect();
    let proofs: Vec<_> = proof.lines().collect();
    assert_eq!((specs.len(), proofs.len()), (10, 10));
    let hyp = format!("$ board{} $", " ok".repeat(64));
    let word = 9223372036854775937u64;
    for (row, (stem, op, x)) in [
        ("row0op1ref0x9223372036854775937y0z0", 1, word),
        ("row1op2ref0x9223372036854775937y0z0", 2, word),
        ("row2op3ref0x9223372036854775937y0z0", 3, word),
        ("row3op2ref1x2y0z0", 2, (1u64 << 63) | (1u64 << 56) | 1),
        ("row4op3ref1x3y0z0", 3, 1u64 << 56),
    ].into_iter().enumerate() {
        let mut goal = "$ board".to_owned();
        for i in 0..64 {
            let source = if op == 3 { 8 * (i % 8) + i / 8 } else { i };
            let a = (x >> source) & 1;
            let b = u64::from(op == 3 || (op == 1) == (i / 8 == i % 8));
            let args = if a & b == 1 { "bad ok" } else { "ok bad" };
            goal.push_str(&format!(" ( meet{a}{b} {args} )"));
        }
        goal.push_str(" $");
        for (index, suffix) in ["witness", "sound"].into_iter().enumerate() {
            let at = 2 * row + index;
            assert_eq!(specs[at], format!("theorem {stem}_{suffix}: {hyp} > {goal};"));
            assert_eq!(proofs[at], format!("pub theorem {stem}_{suffix} (h: {hyp}): {goal} = 'h;"));
        }
    }
}

#[test]
fn field_columns_keep_both_transformed_inputs_and_source_stems() {
    let input = concat!(
        "plus 6 0 0\n",
        "plus 7 0 0\n",
        "cell $0 $1 0\n",
        "conj $2 0 0\n",
        "zoom 0xf03fffffffffffff $1 0\n",
        "shadow $4 0 0\n",
        "zoom $5 63 0\n",
    );
    let (spec, proof) = replay_columns(input);
    let specs: Vec<_> = spec.lines().collect();
    let proofs: Vec<_> = proof.lines().collect();
    assert_eq!((specs.len(), proofs.len()), (14, 14));
    let hyp = format!("$ board{} $", " ok".repeat(64));
    for (row, stem, family, x, y) in [
        (2, "row2op16ref3x0y1z0", "xor", 54u64, 56u64),
        (3, "row3op18ref1x2y0z0", "xor", 14, 1),
        (4, "row4op5ref2x17311836967612186623y1z0", "xor",
            0xffffffffffffffc0, 0x8000000000000007),
        (5, "row5op20ref1x4y0z0", "meet", 0x7fffffffffffffc7, 0x0e38e38e38e38e38),
        (6, "row6op5ref1x5y63z0", "xor", 0x0e38e38e38e38000, 0x800000000000003f),
    ] {
        let mut goal = "$ board".to_owned();
        for bit in 0..64 {
            let a = (x >> bit) & 1;
            let b = (y >> bit) & 1;
            let value = if family == "xor" { a ^ b } else { a & b };
            let args = if value == 1 { "bad ok" } else { "ok bad" };
            goal.push_str(&format!(" ( {family}{a}{b} {args} )"));
        }
        goal.push_str(" $");
        for (index, suffix) in ["witness", "sound"].into_iter().enumerate() {
            let at = 2 * row + index;
            assert_eq!(specs[at], format!("theorem {stem}_{suffix}: {hyp} > {goal};"));
            assert_eq!(proofs[at], format!("pub theorem {stem}_{suffix} (h: {hyp}): {goal} = 'h;"));
        }
    }
}

#[test]
fn count_columns_keep_split_operands_and_carry_or_borrow() {
    let input = concat!(
        "transpose 18446744073709551615 0 0\n",
        "count $0 0 0\n",
        "eyes 0x03ffffffffffffff 0 0\n",
        "cell 7 0 0\n",
        "shell $3 0 0\n",
    );
    assert_arithmetic_columns(input, [
        (1, "row1op4ref1x0y0z0", count_columns(u64::MAX, 0..64, false)),
        (2, "row2op6ref0x288230376151711743y0z0", count_columns(0x03ff_ffff_ffff_ffff, 0..30, true)),
        (4, "row4op17ref1x3y0z0", count_columns(63, 3..6, false)),
    ]);
}

#[test]
fn digit_updates_distinguish_zero_before_and_after_the_first_one() {
    let input = concat!(
        "count 0 0 0\ncount 1 0 0\ncount 9223372036854775808 0 0\n",
        "count 3 0 0\ncount 7 0 0\ncount 15 0 0\n",
        "eyes 0 0 0\neyes 1 0 0\neyes 9 0 0\neyes 57 0 0\n",
        "eyes 1152921504606846975 0 0\n",
        "shell 7 0 0\nshell 32 0 0\nshell 8 0 0\nshell 48 0 0\nshell 56 0 0\n",
    );
    assert_arithmetic_columns(input, [
        (0, "row0op4ref0x0y0z0", count_columns(0, 0..64, false)),
        (1, "row1op4ref0x1y0z0", count_columns(1, 0..64, false)),
        (2, "row2op4ref0x9223372036854775808y0z0", count_columns(1 << 63, 0..64, false)),
        (3, "row3op4ref0x3y0z0", count_columns(3, 0..64, false)),
        (4, "row4op4ref0x7y0z0", count_columns(7, 0..64, false)),
        (5, "row5op4ref0x15y0z0", count_columns(15, 0..64, false)),
        (6, "row6op6ref0x0y0z0", count_columns(0, 0..30, true)),
        (7, "row7op6ref0x1y0z0", count_columns(1, 0..30, true)),
        (8, "row8op6ref0x9y0z0", count_columns(9, 0..30, true)),
        (9, "row9op6ref0x57y0z0", count_columns(57, 0..30, true)),
        (10, "row10op6ref0x1152921504606846975y0z0", count_columns((1 << 60) - 1, 0..30, true)),
        (11, "row11op17ref0x7y0z0", count_columns(7, 3..6, false)),
        (12, "row12op17ref0x32y0z0", count_columns(32, 3..6, false)),
        (13, "row13op17ref0x8y0z0", count_columns(8, 3..6, false)),
        (14, "row14op17ref0x48y0z0", count_columns(48, 3..6, false)),
        (15, "row15op17ref0x56y0z0", count_columns(56, 3..6, false)),
    ]);
}

#[test]
fn division_columns_match_all_restoring_trials() {
    let input = concat!(
        "plus 21 0 0\n",
        "plus 3 0 0\n",
        "quot $0 $1 0\n",
        "rem $0 $1 0\n",
        "div $0 $1 0\n",
        "mod $0 $1 0\n",
        "div 18446744073709551615 1 0\n",
        "quot 18446744073709551615 18446744073709551615 0\n",
        "rem 18446744073709551615 18446744073709551615 0\n",
        // Only bit 0 contributes slot 8, and only bit 63 contributes slot 14.
        "div 0 18446744073709551614 0\n",
        "div 9223372036854775808 9223372036854775808 0\n",
        "div 8 6 0\n", // All eight subtraction triples occur.
    );
    assert_arithmetic_columns(input, [
        (2, "row2op11ref3x0y1z0", division_columns(21, 3, true, true)),
        (3, "row3op12ref3x0y1z0", division_columns(21, 3, true, false)),
        (4, "row4op30ref3x0y1z0", division_columns(21, 3, false, true)),
        (5, "row5op31ref3x0y1z0", division_columns(21, 3, false, false)),
        (6, "row6op30ref0x18446744073709551615y1z0", division_columns(u64::MAX, 1, false, true)),
        (7, "row7op11ref0x18446744073709551615y18446744073709551615z0", division_columns(u64::MAX, u64::MAX, true, true)),
        (8, "row8op12ref0x18446744073709551615y18446744073709551615z0", division_columns(u64::MAX, u64::MAX, true, false)),
        (9, "row9op30ref0x0y18446744073709551614z0", division_columns(0, u64::MAX - 1, false, true)),
        (10, "row10op30ref0x9223372036854775808y9223372036854775808z0",
            division_columns(1 << 63, 1 << 63, false, true)),
        (11, "row11op30ref0x8y6z0", division_columns(8, 6, false, true)),
    ]);
}

#[test]
fn clock_keeps_unsaturated_paths_and_counter_boundaries() {
    let input = concat!(
        "tick 169 420 0\n",
        "tick 18446744073709551583 27 0\n",
        "tick 2 3 0\n",
        "tick 3 2 0\n",
        "tick 3 5 0\n", // Only a final trial supplies 101.
        "tick 9223372036854775808 1 0\n",
        "tick 13835058055282163714 9223372036854775809 0\n",
        "tick 13835058055282163715 9223372036854775809 0\n",
        "tick 13835058055282163713 9223372036854775808 0\n",
        // Only the second packed prefix of the first division supplies 111.
        "tick 5275648 27557888 0\n",
        "tick 7 59 0\n", // Only a final trial supplies 100.
        "tick 3 14 0\n", // Only a final trial supplies 111.
    );
    assert_arithmetic_columns(input, [
        (0, "row0op14ref0x169y420z0", tick_columns(169, 420, 6)),
        (1, "row1op14ref0x18446744073709551583y27z0", tick_columns(u64::MAX - 32, 27, 6)),
        (2, "row2op14ref0x2y3z0", tick_columns(2, 3, 3)),
        (3, "row3op14ref0x3y2z0", tick_columns(3, 2, 2)),
        (4, "row4op14ref0x3y5z0", tick_columns(3, 5, 4)),
        (5, "row5op14ref0x9223372036854775808y1z0", tick_columns(1 << 63, 1, 1)),
        (6, "row6op14ref0x13835058055282163714y9223372036854775809z0",
            tick_columns(13_835_058_055_282_163_714, (1 << 63) + 1, 4)),
        (7, "row7op14ref0x13835058055282163715y9223372036854775809z0",
            tick_columns(13_835_058_055_282_163_715, (1 << 63) + 1, 4)),
        (8, "row8op14ref0x13835058055282163713y9223372036854775808z0",
            tick_columns(13_835_058_055_282_163_713, 1 << 63, 5)),
        (9, "row9op14ref0x5275648y27557888z0", tick_columns(5_275_648, 27_557_888, 6)),
        (10, "row10op14ref0x7y59z0", tick_columns(7, 59, 4)),
        (11, "row11op14ref0x3y14z0", tick_columns(3, 14, 4)),
    ]);
}

#[test]
#[should_panic(expected = "prefix scan must advance by its accounted prefix count")]
fn clock_100_rejects_a_three_bit_stride() {
    let changed = COMPILER.replace("p 4 shr >p\n    end\n    p 32768 lt if else", "p 3 shr >p\n    end\n    p 32768 lt if else");
    assert_ne!(changed, COMPILER);
    Meter::parse(&changed).prefix_loops("clock_100");
}

#[test]
#[should_panic(expected = "clock_100 must preserve the input widths")]
fn clock_100_rejects_an_overwritten_divisor() {
    let changed = COMPILER.replace("b next_bit meet if else 0 return end",
        "b next_bit meet if else 0 return end 1 >b");
    assert_ne!(changed, COMPILER);
    let meter = Meter::parse(&changed);
    compiler_calls(&meter);
}

#[test]
fn clock_only_100_covers_each_wide_alignment() {
    let meter = Meter::new();
    let start = meter.functions.last().unwrap().pos;
    let b = (1u64 << 63) - 1 - (1 << 55);
    for shift in 0..4 {
        let p = (1u64 << 62) | (((1 << 56) - 1) << shift);
        let a = 2 * p;
        let mut witnesses = Vec::new();
        restore(&mut ColumnUses::default(), a, b, |k, _, row| {
            if k > 0 && row.inputs.contains(&[1, 0, 0]) { witnesses.push(k); }
        });
        assert_eq!(witnesses, [shift + 1]);
        let source = format!(
            "{}fn main | out : buf >out out 61184 {a} {b} clock_hard append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &COMPILER[..start],
        );
        let test = Meter::parse(&source);
        let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        assert_eq!(run.files.rust.as_deref().unwrap(), b" 65280", "wide alignment {shift}");
    }
}

#[test]
fn clock_only_100_rolls_packed_prefixes_without_spilling() {
    let meter = Meter::new();
    let start = meter.functions.last().unwrap().pos;
    for (a, b, first) in [(480u64, 247u64, Some(5)), (32, 9, None)] {
        let mut witness = None;
        restore(&mut ColumnUses::default(), a, b, |k, _, row| {
            if k > 0 && row.inputs.contains(&[1, 0, 0]) { witness = Some(k); }
        });
        assert_eq!(witness, first, "{a}/{b}");
        let source = format!(
            "{}fn main | out : buf >out out {a} {b} clock_100 append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &COMPILER[..start],
        );
        let test = Meter::parse(&source);
        let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        let flag: &[u8] = if first.is_some() { b" 4096" } else { b" 0" };
        assert_eq!(run.files.rust.as_deref().unwrap(), flag, "{a}/{b}");
    }
}

#[test]
fn clock_hard_skips_runs_with_an_arbitrary_low_tail() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    // b = 8 * 7, p = 8 * 31 + 5. Neither the low tail nor
    // reducing p modulo 112 can introduce a borrow on a trial one.
    let source = format!(
        "{}fn main | out : buf >out out 20224 506 56 clock_hard append_word drop \
         `program.rs` out save `program.nodes` buf save 0 ;",
        &COMPILER[..start],
    );
    let test = Meter::parse(&source);
    let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize).unwrap();
    assert_eq!(run.files.rust.as_deref().unwrap(), b" 24320");
    let code = &test.functions[test.indices["clock_hard"]].code;
    assert!(code.iter().filter(|ins| ins.kind == Kind::Loop)
        .all(|ins| !run.stats.loop_visits.contains_key(&ins.pos)));
}

#[test]
fn clock_hard_zero_divisor_stops_at_pc83() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    let source = format!(
        "{}fn main | out : buf >out out 20224 1 0 clock_hard append_word drop \
         `program.rs` out save `program.nodes` buf save 0 ;",
        &COMPILER[..start],
    );
    let test = Meter::parse(&source);
    let hard = test.indices["clock_hard"];
    let code = &test.functions[hard].code;
    assert_eq!(code.len(), 386);
    assert_eq!(code[83].kind, Kind::Op(4));
    let pos = code[83].pos;
    let error = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
        .err().expect("clock_hard accepted a zero divisor");
    assert_eq!(error, format!("fn {hard}, source byte {pos}: remainder by zero"));
    println!("clock_hard(20224, 1, 0) first fault at PC83: {error}");
}

#[test]
fn clock_hard_finishes_101_after_reduced_prefixes() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    for (a, b) in [
        (505u64, 27u64), (914, 265), (22, 3), (5, 9), (32, 7),
        (u64::MAX - 187, u64::MAX), (u64::MAX, 0x8000_0000_0000_0003),
        (u64::MAX, 0x7fff_ffff_ffff_ffff), (u64::MAX, 1 << 63),
        (u64::MAX - 32, 27), (u64::MAX - 2, 0x6000_0000_0000_0000),
    ] {
        let source = format!(
            "{}fn main | out : buf >out out 57088 {a} {b} clock_hard append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &COMPILER[..start],
        );
        let test = Meter::parse(&source);
        let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        let mut expected = 0xdf00u64;
        restore(&mut ColumnUses::default(), a, b, |index, _, row| {
            if index != 0 {
                for inputs in row.inputs {
                    expected |= 1 << ColumnOp::Sub.slot(inputs);
                }
            }
        });
        assert_eq!(run.files.rust.as_deref().unwrap(), format!(" {expected}").as_bytes(), "{a} / {b}");
        let visits = test.functions[test.indices["clock_hard"]].code.iter()
            .filter(|ins| ins.kind == Kind::Loop)
            .map(|ins| run.stats.loop_visits.get(&ins.pos).copied().unwrap_or(0)).sum::<usize>();
        let mut p = a >> 1;
        let mut reductions = 0;
        while p / 2 >= b {
            reductions += 1;
            p >>= 1;
        }
        assert!(visits <= reductions + 1, "{a} / {b}: {visits} loop visits");
    }
}

#[test]
#[should_panic(expected = "the final 111 scan requires all other slots on entry")]
fn clock_last_rejects_dispatch_before_101() {
    let changed = COMPILER.replace("sel 32512 eq if sel a b clock_last",
        "sel 24320 eq if sel a b clock_last");
    assert_ne!(changed, COMPILER);
    compiler_calls(&Meter::parse(&changed));
}

#[test]
fn clock_last_counts_the_reduction_that_supplies_111() {
    let meter = Meter::new();
    let start = meter.functions.last().unwrap().pos;
    let src = format!(
        "{}fn main | out : buf >out out 32512 29 5 clock_hard append_word drop \
         `program.rs` out save `program.nodes` buf save 0 ;", &COMPILER[..start]);
    let run = |bytes: &str| {
        let test = Meter::parse(bytes);
        super::replay::replay(&test.functions, bytes.as_bytes(), COMPILER_FUEL as usize).unwrap()
    };
    let base = run(&src);
    assert_eq!(base.files.rust.as_deref().unwrap(), b" 65280");
    let trial = "n b meet n b minus meet if 32768 return end";
    let charged = run(&src.replace(trial, &format!("0 drop {trial}")));
    assert_eq!(charged.stats.ticks - base.stats.ticks, 3);
    assert_eq!(charged.files, base.files);
    let omitted = run(&src.replace(trial, ""));
    assert_eq!(omitted.files.rust.as_deref().unwrap(), b" 32512");
    let skipped = run(&src.replace("a 2 shr b lt if p b clock_111", "a 3 shr b lt if p b clock_111"));
    assert_eq!(skipped.files.rust.as_deref().unwrap(), b" 32512");
}

#[test]
fn clock_hard_checks_111_across_unreduced_prefixes() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    for (a, b, added, visits) in [
        (8, 5, true, 0),   // distance two
        (10, 5, false, 0), // a trial one blocks its lower borrow
        (12, 5, false, 0),
        (32, 5, true, 0),  // follows a reduced trial
        (8, 23, true, 0),  // below the first divisor zero
        (14, 23, false, 0),
        (16, 9, true, 0),   // distance three with zero shift
        (32, 9, true, 0),   // distance three after one shift
        (36, 17, false, 0), // two zeros are insufficient
        (36, 41, false, 0), // the unique nonzero shift has no borrow
        (32, 73, true, 0),
        (146, 73, false, 0),
        (272, 145, true, 0), // the lowest divisor candidate would miss 111
        (1956, 1033, false, 0),
        (3010, 1033, true, 0),
        (256, 129, true, 0),   // seven low zeros
        (258, 129, false, 0),  // six low zeros
        (288, 129, false, 0),  // adjacent packed fields must stay independent
        (256, 257, false, 0),  // the higher divisor one is out of reach
        (1024, 8197, true, 0), // packed witness after the first four lanes
        (65536, 32769, true, 1),
        (65538, 32769, false, 2),
        (65536, 65537, false, 2),
        (0x1010_1010_1010_100, 0x8080_8080_8080_80, false, 8),
    ] {
        let source = format!(
            "{}fn main | out : buf >out out 32512 {a} {b} clock_hard append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &COMPILER[..start],
        );
        let test = Meter::parse(&source);
        let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        let mut uses = ColumnUses::default();
        let mut actual = false;
        restore(&mut uses, a, b, |k, _, row| {
            if k != 0 { actual |= row.inputs.contains(&[1, 1, 1]); }
        });
        assert_eq!(added, actual, "{a} / {b}");
        assert_eq!(run.files.rust.as_deref().unwrap(), if added { b" 65280" } else { b" 32512" }, "{a} / {b}");
        let code = &test.functions[test.indices["clock_111"]].code;
        let entry = code.iter().find(|ins| ins.kind == Kind::Loop).unwrap();
        let count = run.stats.loop_visits.get(&entry.pos).copied().unwrap_or(0);
        assert_eq!(count, visits, "{a} / {b}");
        if visits == 8 {
            let charged = source.replace("b mask meet >part", "0 drop b mask meet >part");
            let mutated = Meter::parse(&charged);
            let after = super::replay::replay(&mutated.functions, charged.as_bytes(), COMPILER_FUEL as usize)
                .unwrap();
            assert_eq!(run.files, after.files);
            assert_eq!(after.stats.ticks - run.stats.ticks, 7 * 3);
        }
    }
}

#[test]
fn clock_hard_visits_two_narrow_prefixes_per_iteration() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    for (a, b, initial) in [
        (1u64 << 29, (1u64 << 30) + 5, 24320u64),
        (4, 5, 20224),
        ((1u64 << 32) - 2, (1u64 << 63) + 5, 24320),
        (1u64 << 32, (1u64 << 63) + 5, 24320),
        ((1u64 << 32) + 2, (1u64 << 63) + 5, 20224),
        // The only 111 comes from the second lane, just below the paired cutoff.
        (262_144, 542_720, 32512),
    ] {
        let source = format!(
            "{}fn main | out : buf >out out {initial} {a} {b} clock_hard append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &COMPILER[..start],
        );
        let test = Meter::parse(&source);
        let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        let mut uses = ColumnUses::default();
        let mut expected = initial;
        restore(&mut uses, a, b, |index, _, row| {
            if index != 0 {
                for inputs in row.inputs {
                    expected |= 1 << ColumnOp::Sub.slot(inputs);
                }
            }
        });
        assert_eq!(run.files.rust.as_deref().unwrap(), format!(" {expected}").as_bytes(), "{a} / {b}");
        let visits = test.functions[test.indices["clock_hard"]].code.iter()
            .filter(|ins| ins.kind == Kind::Loop)
            .map(|ins| run.stats.loop_visits.get(&ins.pos).copied().unwrap_or(0)).sum::<usize>();
        assert!(visits < 21, "{a} / {b}: {visits} loop visits");
        if a == (1u64 << 32) + 2 {
            let code = &test.functions[test.indices["clock_hard"]].code;
            let [_, (wide, _, _), (paired, _, _), (four, _, _)] = test.prefix_loops("clock_hard").try_into().unwrap();
            assert_eq!(run.stats.loop_visits.get(&code[wide].pos), Some(&2));
            assert_eq!(run.stats.loop_visits.get(&code[paired].pos), Some(&9));
            assert_eq!(run.stats.loop_visits.get(&code[four].pos), Some(&5));
        }
    }
}

#[test]
fn clock_hard_matches_restoring_trials_for_each_initial_mask() {
    use std::fmt::Write;
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    let mut source = format!("{}fn main | out : buf >out ", &COMPILER[..start]);
    let mut expected = String::new();
    for (a, b) in [
        (1, 2), (2, 1), (12, 5), (13, 11), (64, 21), (64, 9), (96, 10), (131, 65),
        (505, 27), (914, 265), (22, 3), (5, 9), (32, 7),
        (u64::MAX, 1 << 63), (u64::MAX, u64::MAX), (u64::MAX - 1, 0x7fff_ffff),
        (68719476732, 144115188069564412), (18446744073709551611, 17870283321406128049),
    ] {
        let mut uses = ColumnUses::default();
        let mut last = 0;
        restore(&mut uses, a, b, |i, _, row| {
            if i == 0 {
                for inputs in row.inputs {
                    last |= 1u64 << ColumnOp::Sub.slot(inputs);
                }
            }
        });
        let all = (8..16).filter(|&i| uses.0[i]).fold(0, |m, i| m | (1u64 << i));
        // Combine the final trial with the ordinary five-slot seed.
        // The four-round exception is replayed at the board level.
        for extra in [0, 16, 32, 48, 128, 144, 160, 176] {
            let initial = last | ((0x4f | extra) << 8);
            write!(source, "out {initial} {a} {b} clock_hard append_word drop ").unwrap();
            write!(expected, " {}", initial | all).unwrap();
        }
    }
    source.push_str("`program.rs` out save `program.nodes` buf save 0 ;");
    let test = Meter::parse(&source);
    let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
        .unwrap();
    assert_eq!(run.files.rust.as_deref().unwrap(), expected.as_bytes());
}

#[test]
fn clock_short_combines_proved_prefix_runs_without_loop_visits() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    for (initial, a, b, want) in [
        (24320, 1u64 << 63, (1u64 << 62) + 21, 65280),
        (24320, 8, 9, 32512),
        (0, u64::MAX, 3, 18176),
        (0, 3u64 << 61, 3, 20224),
        (0, 16, 3, 61184),
    ] {
        let source = format!(
            "{}fn main | out : buf >out out {initial} {a} {b} 0 clock_slots append_word drop \
             `program.rs` out save `program.nodes` buf save 0 ;",
            &COMPILER[..start],
        );
        let test = Meter::parse(&source);
        let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        assert_eq!(run.files.rust.as_deref().unwrap(), format!(" {want}").as_bytes(), "{a} / {b}");
        assert!(test.functions[test.indices["clock_slots"]].code.iter()
            .filter(|ins| ins.kind == Kind::Loop)
            .all(|ins| !run.stats.loop_visits.contains_key(&ins.pos)), "{a} / {b}");
    }
}

#[test]
fn clock_short_witnesses_110_before_scanning_the_prefixes() {
    let compiler = Meter::new();
    let start = compiler.functions.last().unwrap().pos;
    let prefix = &COMPILER[..start];
    let source = format!(
        "{prefix}fn main | out : buf >out out 16128 18446744073709551252 \
         9223372036854775458 0 clock_slots append_word drop \
         `program.rs` out save `program.nodes` buf save 0 ;",
    );
    let test = Meter::parse(&source);
    let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
        .unwrap();
    assert_eq!(run.files.rust.as_deref().unwrap(), b" 32512");
    assert!(run.stats.ticks < 4_800, "{} ticks", run.stats.ticks);
}

#[test]
fn clock_slots_include_only_visited_subtractions_at_full_width() {
    for (a, b) in [
        (5, 8),
        (8, 13),
        (13, 8),
        (13, 21),
        (196418, 317811),
        (317811, 514229),
        (514229, 832040),
        (u64::MAX - 8, (1 << 63) - 8),
        (1152922604118999040, 9223389629049208834),
        (535, 2223),
        (38045097221, 35015207581),
        (u64::MAX - 363, 9223372036854775458),
        (0, 1 << 63),
        (1, 1 << 63),
        (1 << 63, 1 << 63),
        (2, (1 << 63) + 1),
        (1 << 63, (1 << 63) + 1),
        (u64::MAX, (1 << 63) + 1),
        (u64::MAX, 2),
        (u64::MAX - 1, 2),
        (u64::MAX, 4),
        (169 << 55, 420 << 55),
        (2196, 1493),
        (255, 4094),
        (4069, 3265),
        (u64::MAX, 0x8000_0000_0000_000d),
        (6088866971082817540, 15132095847476494352),
        (1152921642045800446, 1152921504606846975),
        (9187343239835811839, u64::MAX),
        (68719476732, 144115188075855868),
        (3783023686991249408, 15132094747965390848),
        (6088866696204910596, 15132094747964866576),
        (9550070356751248690, 6145385368593825147),
        (7540113804746346429, 12200160415121876738),
        (535 << 52, 2223 << 52),
        (u64::MAX, u64::MAX),
        (u64::MAX, 1 << 63),
        (u64::MAX, 1),
        (1, u64::MAX),
        (1 << 63, (1 << 63) - 1),
        (9_223_372_036_854_775_814, 9_223_372_036_854_775_809),
        (9_223_372_036_854_775_874, 9_223_372_036_854_775_809),
        ((1 << 63) + 3, (1 << 63) + 7),
        (u64::MAX - 3, u64::MAX),
        (u64::MAX - 6, u64::MAX - 6),
        (u64::MAX - 2, u64::MAX - 2),
        (u64::MAX, 3),
        (0, 3),
        (24, 9),
        (3u64 << 61, 3),
        (4, 3),
        (6, 3),
        (8, 3),
        (10, 3),
    ] {
        let (mut x, mut y, mut steps) = (a, b, 0);
        let mut suffix = String::new();
        while y != 0 {
            (x, y) = (y, x % y);
            suffix.push_str(&format!(" {y}"));
            steps += 1;
        }
        let input = format!("tick {a} {b} 0\n");
        let (spec, proof, nodes) = replay_artifacts(&input);
        assert_eq!(nodes, format!("0 1 tick word64 0 {a} {b} 0 {a} {b} 0 {steps}{suffix}\n"));
        let stem = format!("row0op14ref0x{a}y{b}z0");
        check_columns(&spec, &proof, 1, [
            (0, stem.as_str(), tick_columns(a, b, steps)),
        ]);
    }
}

#[test]
fn guard_slots_distinguish_first_one_and_both_suffix_digits() {
    let input = concat!(
        "div 0 9223372036854775808 0\n",
        "div 0 13835058055282163712 0\n",
        "div 0 9223372036854775809 0\n",
        "div 0 18446744073709551615 0\n",
    );
    assert_arithmetic_columns(input, [
        (0, "row0op30ref0x0y9223372036854775808z0", division_columns(0, 1 << 63, false, true)),
        (1, "row1op30ref0x0y13835058055282163712z0", division_columns(0, 3 << 62, false, true)),
        (2, "row2op30ref0x0y9223372036854775809z0", division_columns(0, (1 << 63) + 1, false, true)),
        (3, "row3op30ref0x0y18446744073709551615z0", division_columns(0, u64::MAX, false, true)),
    ]);
}

#[test]
fn product_and_tick_columns_encode_partial_products_and_euclidean_tail() {
    let input = concat!(
        "plus 18446744073709551615 0 0\n",
        "plus 4294967297 0 0\n",
        "times $0 $1 0\n",
        "tick 0 18446744073709551615 0\n",
        "tick 55 34 0\n",
        "tick 7540113804746346429 12200160415121876738 0\n",
    );
    assert_arithmetic_columns(input, [
        (2, "row2op23ref3x0y1z0", product_columns(u64::MAX, 4294967297)),
        (3, "row3op14ref0x0y18446744073709551615z0", tick_columns(0, u64::MAX, 1)),
        (4, "row4op14ref0x55y34z0", tick_columns(55, 34, 8)),
        (5, "row5op14ref0x7540113804746346429y12200160415121876738z0", tick_columns(7540113804746346429, 12200160415121876738, 92)),
    ]);
}

#[test]
fn product_columns_span_only_the_live_suffix_of_each_stage() {
    let input = concat!(
        "times 0 0 0\ntimes 1 0 0\ntimes 9223372036854775808 1 0\n",
        "times 9503899755861107956 5096184999620234291 0\n",
        "times 18446744073709551615 18446744073709551615 0\n",
        "times 9223372036854775808 9223372036854775808 0\n",
    );
    let full = product_columns(9503899755861107956, 5096184999620234291);
    for (index, cell) in full.1.iter().enumerate() {
        assert_eq!(cell == "ok", index >= 16 || matches!(index, 1 | 3 | 9 | 11));
    }
    assert_arithmetic_columns(input, [
        (0, "row0op23ref0x0y0z0", product_columns(0, 0)),
        (1, "row1op23ref0x1y0z0", product_columns(1, 0)),
        (2, "row2op23ref0x9223372036854775808y1z0", product_columns(1 << 63, 1)),
        (3, "row3op23ref0x9503899755861107956y5096184999620234291z0", full),
        (4, "row4op23ref0x18446744073709551615y18446744073709551615z0", product_columns(u64::MAX, u64::MAX)),
        (5, "row5op23ref0x9223372036854775808y9223372036854775808z0", product_columns(1 << 63, 1 << 63)),
    ]);
}

#[test]
fn crt_columns_keep_all_three_raw_slots_and_resolved_weights() {
    let input = concat!(
        "plus 2 0 0\n",
        "plus 3 0 0\n",
        "plus 4 0 0\n",
        "crt 0 0 0\n",
        "crt $0 $1 $2\n",
        "crt 2 3 $2\n",
        "crt 0 0 2\n",
    );
    assert_arithmetic_columns(input, [
        (3, "row3op13ref0x0y0z0", crt_columns([0, 0, 0])),
        (4, "row4op13ref7x0y1z2", crt_columns([2, 3, 4])),
        (5, "row5op13ref4x2y3z2", crt_columns([2, 3, 4])),
        (6, "row6op13ref0x0y0z2", crt_columns([0, 0, 2])),
    ]);
}

#[test]
fn component_columns_keep_the_signed_high_and_low_lane_sums() {
    let input = concat!(
        "plus 0x00020001fffe0003 0 0\n",
        "plus 0x000000010002ffff 0 0\n",
        "plus 1 0 0\n",
        "dot $0 $1 0\n",
        "spin $0 $1 $2\n",
        "spin $0 $1 2\n",
        "mulq $0 $1 $2\n",
        "mulq $0 $1 2\n",
    );
    let x = [2, 1, -2, 3];
    let y = [0, 1, 2, -1];
    assert_arithmetic_columns(input, [
        (3, "row3op9ref3x0y1z0", component_columns(x, y, 0, true, [1, -7])),
        (4, "row4op10ref7x0y1z2", component_columns(x, y, 1, true, [2, 4])),
        (5, "row5op10ref3x0y1z2", component_columns(x, y, 2, true, [3, -3])),
        (6, "row6op33ref7x0y1z2", component_columns(x, y, 1, false, [2, -4])),
        (7, "row7op33ref3x0y1z2", component_columns(x, y, 2, false, [5, 3])),
    ]);
}

#[test]
fn step_columns_keep_the_state_on_a_miss_before_checking_overflow() {
    let input = concat!(
        "step 523264 1024 1\n",
        "step 523265 1024 1025\n",
        "step 5764607523034234881 2 1\n",
    );
    assert_arithmetic_columns(input, [
        (0, "row0op7ref0x523264y1024z1", lane_columns(523264, 1024, 1, false, 523264)),
        (1, "row1op7ref0x523265y1024z1025", lane_columns(523265, 1024, 1025, false, 523264)),
        (2, "row2op7ref0x5764607523034234881y2z1", lane_columns(5764607523034234881, 2, 1, false, 5764607523034234882)),
    ]);
}

#[test]
fn hit_columns_distinguish_the_two_groups_even_on_a_miss() {
    let input = concat!(
        "hit 0 0 1\n",
        "hit 0 0 1073741824\n",
        "hit 0 0 1073741825\n",
        "hit 1073741825 0 1073741825\n",
    );
    assert_arithmetic_columns(input, [
        (0, "row0op8ref0x0y0z1", lane_columns(0, 0, 1, true, 0)),
        (1, "row1op8ref0x0y0z1073741824", lane_columns(0, 0, 1073741824, true, 0)),
        (2, "row2op8ref0x0y0z1073741825", lane_columns(0, 0, 1073741825, true, 0)),
        (3, "row3op8ref0x1073741825y0z1073741825", lane_columns(1073741825, 0, 1073741825, true, 1)),
    ]);
}

#[test]
fn range_columns_keep_all_zero_and_saturated_lanes_distinct() {
    let input = concat!(
        "step 0 0 0\nhit 0 0 0\n",
        "step 0xf000000000000000 0 0\n",
        "step 0 511 0\nstep 511 511 511\nhit 511 511 511\n",
    );
    assert_arithmetic_columns(input, [
        (0, "row0op7ref0x0y0z0", lane_columns(0, 0, 0, false, 0)),
        (1, "row1op8ref0x0y0z0", lane_columns(0, 0, 0, true, 1)),
        (2, "row2op7ref0x17293822569102704640y0z0", lane_columns(15 << 60, 0, 0, false, 15 << 60)),
        (3, "row3op7ref0x0y511z0", lane_columns(0, 511, 0, false, 511)),
        (4, "row4op7ref0x511y511z511", lane_columns(511, 511, 511, false, 511)),
        (5, "row5op8ref0x511y511z511", lane_columns(511, 511, 511, true, 1)),
    ]);
}

#[test]
fn signed_digits_keep_sign_subtraction_doubling_and_zero_addends() {
    let input = concat!(
        "dot 0 0 0\ndot 1 1 0\ndot 1 2 0\ndot 1 65535 0\n",
        "dot 65535 32768 0\ndot 32768 32768 0\ndot 32767 32767 0\n",
        "dot 0x8000800080008000 0x8000800080008000 0\n",
    );
    let lane = |x, y| component_columns([0,0,0,x], [0,0,0,y], 0, true, [0,x*y]);
    let lo = [-32768; 4];
    assert_arithmetic_columns(input, [
        (0, "row0op9ref0x0y0z0", lane(0, 0)),
        (1, "row1op9ref0x1y1z0", lane(1, 1)),
        (2, "row2op9ref0x1y2z0", lane(1, 2)),
        (3, "row3op9ref0x1y65535z0", lane(1, -1)),
        (4, "row4op9ref0x65535y32768z0", lane(-1, -32768)),
        (5, "row5op9ref0x32768y32768z0", lane(-32768, -32768)),
        (6, "row6op9ref0x32767y32767z0", lane(32767, 32767)),
        (7, "row7op9ref0x9223512776490647552y9223512776490647552z0",
            component_columns(lo, lo, 0, true, [1 << 31, 1 << 31])),
    ]);
}

type ProofBoards = (Vec<String>, Vec<String>);

fn assert_arithmetic_columns<'a>(input: &str, expected: impl IntoIterator<Item = (usize, &'a str, ProofBoards)>) {
    let (spec, proof) = replay_columns(input);
    check_columns(&spec, &proof, input.lines().count(), expected);
}

fn check_columns<'a>(spec: &str, proof: &str, rows: usize,
    expected: impl IntoIterator<Item = (usize, &'a str, ProofBoards)>) {
    let specs: Vec<_> = spec.split_inclusive('\n').collect();
    let proofs: Vec<_> = proof.split_inclusive('\n').collect();
    let lines = 2 * rows;
    assert_eq!((specs.len(), proofs.len()), (lines, lines));
    let hyp = format!("$ board{} $", " ok".repeat(64));
    for (row, stem, (witness, sound)) in expected {
        for (index, (suffix, columns)) in [("witness", witness), ("sound", sound)].into_iter().enumerate() {
            assert_eq!(columns.len(), 64);
            let goal = format!("$ board {} $", columns.join(" "));
            let at = 2 * row + index;
            assert_eq!(specs[at], format!("theorem {stem}_{suffix}: {hyp} > {goal};\n"));
            assert_eq!(proofs[at], format!("pub theorem {stem}_{suffix} (h: {hyp}): {goal} = 'h;\n"));
        }
    }
}

fn word_bit(word: u64, i: usize) -> usize {
    ((word >> i) & 1) as usize
}

fn one_hot(value: usize, arity: usize) -> String {
    (0..arity)
        .map(|i| if i == value { "ok" } else { "bad" })
        .collect::<Vec<_>>()
        .join(" ")
}

#[derive(Clone, Copy)]
enum ColumnOp {
    Add,
    Sub,
}

impl ColumnOp {
    fn term(self) -> &'static str {
        match self { Self::Add => "add", Self::Sub => "sub" }
    }

    fn digit(self, [a, b, flag]: [usize; 3]) -> (usize, usize) {
        let column = match self {
            Self::Add => a as i8 + b as i8 + flag as i8,
            Self::Sub => a as i8 - b as i8 - flag as i8,
        };
        (column.rem_euclid(2) as usize, usize::from(!(0..2).contains(&column)))
    }

    fn slot(self, inputs: [usize; 3]) -> usize {
        let [a, b, flag] = inputs;
        8 * usize::from(matches!(self, Self::Sub)) + 4 * a + 2 * b + flag
    }
}

struct WordColumns {
    inputs: [[usize; 3]; 64],
    value: u64,
    flag: usize,
}

impl WordColumns {
    fn new(op: ColumnOp, a: u64, b: u64) -> Self {
        let (mut value, mut flag) = (0, 0);
        let inputs = std::array::from_fn(|i| {
            let inputs = [word_bit(a, i), word_bit(b, i), flag];
            let (bit, next) = op.digit(inputs);
            value |= (bit as u64) << i;
            flag = next;
            inputs
        });
        let (word, overflow) = match op {
            ColumnOp::Add => a.overflowing_add(b),
            ColumnOp::Sub => a.overflowing_sub(b),
        };
        assert_eq!((value, flag), (word, usize::from(overflow)));
        Self { inputs, value, flag }
    }

    fn sum_board(&self) -> Vec<String> {
        self.inputs.iter().enumerate().map(|(i, &[a, b, carry])| {
            format!("( sum{a}{b}{carry} {} )", one_hot(word_bit(self.value, i), 2))
        }).collect()
    }
}

#[derive(Default)]
struct ColumnUses([bool; 20]);

impl ColumnUses {
    fn arithmetic(&mut self, op: ColumnOp, a: u64, b: u64) -> WordColumns {
        let row = WordColumns::new(op, a, b);
        for inputs in row.inputs {
            self.0[op.slot(inputs)] = true;
        }
        row
    }

    fn union(&mut self, a: usize, b: usize) -> usize {
        self.0[16 + 2 * a + b] = true;
        a | b
    }

    fn nonzero(&mut self, word: u64) {
        let result = (0..64).fold(0, |any, i| self.union(any, word_bit(word, i)));
        assert_eq!(result, 1);
    }

    fn boards(self, witness: Vec<String>) -> ProofBoards {
        let sound = (0..64).map(|slot| {
            if slot >= self.0.len() || !self.0[slot] {
                return "ok".into();
            }
            if slot >= 16 {
                let (a, b) = ((slot - 16) / 2, slot % 2);
                return format!("( union{a}{b} {} )", one_hot(a | b, 2));
            }
            let op = if slot < 8 { ColumnOp::Add } else { ColumnOp::Sub };
            let [a, b, flag] = [(slot >> 2) & 1, (slot >> 1) & 1, slot & 1];
            let (bit, next) = op.digit([a, b, flag]);
            format!("( {}{a}{b}{flag} {} )", op.term(), one_hot(2 * bit + next, 4))
        }).collect();
        (witness, sound)
    }
}

fn count_columns(x: u64, digits: std::ops::Range<usize>, eyes: bool) -> ProofBoards {
    let mut uses = ColumnUses::default();
    let op = if eyes { ColumnOp::Sub } else { ColumnOp::Add };
    let mut value = if eyes { 30 } else { 0 };
    let expected = if eyes {
        digits.clone().filter(|i| (x >> (2 * i)) & 3 == 0).count() as u64
    } else {
        ((x >> digits.start) & (u64::MAX >> (64 - digits.len()))).count_ones() as u64
    };
    let last = digits.map(|i| {
        let digit = if eyes { uses.union(word_bit(x, 2 * i), word_bit(x, 2 * i + 1)) }
            else { word_bit(x, i) };
        let row = uses.arithmetic(op, value, digit as u64);
        value = row.value;
        row
    }).last().unwrap();
    assert_eq!(value, expected);
    uses.boards(last.sum_board())
}

fn restore(
    uses: &mut ColumnUses, dividend: u64, divisor: u64,
    mut observe: impl FnMut(usize, u64, &WordColumns),
) -> u64 {
    let mut remainder = 0;
    for i in (0..64).rev() {
        let trial = (2 * remainder) | word_bit(dividend, i) as u64;
        let row = uses.arithmetic(ColumnOp::Sub, trial, divisor);
        remainder = if row.flag == 0 { row.value } else { trial };
        observe(i, trial, &row);
    }
    assert_eq!(remainder, dividend % divisor);
    remainder
}

fn division_columns(x: u64, y: u64, positive: bool, quotient: bool) -> ProofBoards {
    let mut uses = ColumnUses::default();
    uses.nonzero(y);
    let mut dividend = x;
    if positive {
        uses.nonzero(x);
        dividend = uses.arithmetic(ColumnOp::Sub, x, 1).value;
    }
    let (mut q, mut last_trial, mut final_borrow) = (0, 0, 0);
    let mut choices = vec![String::new(); 64];
    let remainder = restore(&mut uses, dividend, y, |i, trial, row| {
        let [a, b, flag] = row.inputs[63];
        choices[i] = format!("( borrow{a}{b}{flag} {} )", one_hot(row.flag, 2));
        q |= ((1 - row.flag) as u64) << i;
        last_trial = trial;
        final_borrow = row.flag;
    });
    assert_eq!(q, dividend / y);
    let witness = if quotient {
        choices
    } else {
        let last = if positive {
            uses.arithmetic(ColumnOp::Add, remainder, 1)
        } else {
            uses.arithmetic(ColumnOp::Sub, last_trial, if final_borrow == 0 { y } else { 0 })
        };
        assert_eq!(last.value, dividend % y + u64::from(positive));
        last.sum_board()
    };
    uses.boards(witness)
}

pub(super) fn tick_columns(mut x: u64, mut y: u64, expected: u64) -> ProofBoards {
    let mut uses = ColumnUses::default();
    let mut count = 0;
    let mut witness = Vec::new();
    while y != 0 {
        uses.nonzero(y);
        let remainder = restore(&mut uses, x, y, |_, _, _| {});
        let row = uses.arithmetic(ColumnOp::Add, count, 1);
        count = row.value;
        witness = row.sum_board();
        (x, y) = (y, remainder);
    }
    assert_eq!(count, expected);
    uses.boards(witness)
}

fn product_columns(x: u64, y: u64) -> ProofBoards {
    let mut slots = [false; 16];
    let mut accumulator = 0;
    let mut witness = Vec::new();
    for i in 0..64 {
        let shifted = x << i;
        let multiplier_bit = word_bit(y, i);
        let part = shifted * multiplier_bit as u64;
        let row = WordColumns::new(ColumnOp::Add, accumulator, part);
        let [a, b, flag] = row.inputs[i];
        assert_eq!(flag, 0);
        assert_eq!(word_bit(row.value, i), word_bit(x.wrapping_mul(y), i));
        witness.push(format!("( sum{a}{b}{flag} {} )", one_hot(word_bit(row.value, i), 2)));
        for column in i..64 {
            let [a, _, carry] = row.inputs[column];
            let u = word_bit(shifted, column);
            slots[8 * u + 4 * multiplier_bit + 2 * a + carry] = true;
        }
        accumulator = row.value;
    }
    assert_eq!(accumulator, x.wrapping_mul(y));
    let sound = (0..64).map(|slot| {
        if slot >= slots.len() || !slots[slot] {
            return "ok".into();
        }
        let (u, v, a, carry) = ((slot >> 3) & 1, (slot >> 2) & 1, (slot >> 1) & 1, slot & 1);
        let (bit, next) = ColumnOp::Add.digit([a, u & v, carry]);
        let leaf = one_hot(2 * bit + next, 4);
        format!("( meet{u}{v} ( add{a}0{carry} {leaf} ) ( add{a}1{carry} {leaf} ) )")
    }).collect();
    (witness, sound)
}

fn crt_columns(residues: [u64; 3]) -> ProofBoards {
    let [x, y, z] = residues;
    let result = (40 * x + 45 * y + 36 * z) % 60;
    let mut uses = ColumnUses::default();
    assert_eq!(uses.arithmetic(ColumnOp::Sub, result, 60).flag, 1);
    let mut witness = Vec::new();
    for (modulus, residue) in (3..=5).zip(residues) {
        assert_eq!(uses.arithmetic(ColumnOp::Sub, residue, modulus).flag, 1);
        let q = result / modulus;
        let twice = uses.arithmetic(ColumnOp::Add, q, q).value;
        let mut multiple = uses.arithmetic(ColumnOp::Add, twice, if modulus == 3 { q } else { twice }).value;
        if modulus == 5 {
            multiple = uses.arithmetic(ColumnOp::Add, multiple, q).value;
        }
        assert_eq!(multiple, q * modulus);
        let row = uses.arithmetic(ColumnOp::Add, multiple, residue);
        assert_eq!(row.value, result);
        witness = row.sum_board();
    }
    uses.boards(witness)
}

fn component_columns(x: [i64; 4], y: [i64; 4], component: usize, conjugate: bool, halves: [i64; 2]) -> ProofBoards {
    // Signs of ordered Hamilton basis products before conjugating the left factor.
    let negative = [[false, false, false, false], [false, true, false, true],
                    [false, true, true, false], [false, false, true, true]];
    let mut uses = ColumnUses::default();
    let (mut accumulator, mut totals) = (0, [0; 2]);
    let mut witness = Vec::new();
    for (i, a) in x.into_iter().enumerate() {
        let j = i ^ component;
        let b = y[j];
        let mut partial = 0;
        // Accumulate the signed multiplier's prefix from its sign bit down.
        for shift in (0..16).rev() {
            let digit = word_bit(b as u64, shift) as i64;
            let twice = uses.arithmetic(ColumnOp::Add, partial as u64, partial as u64).value;
            let op = if shift == 15 { ColumnOp::Sub } else { ColumnOp::Add };
            partial = uses.arithmetic(op, twice, (a * digit) as u64).value as i64;
            assert_eq!(partial, a * (b >> shift));
        }
        assert_eq!(partial, a * b);
        let negate = negative[i][j] ^ (conjugate && i != 0);
        let op = if negate { ColumnOp::Sub } else { ColumnOp::Add };
        totals[i / 2] += if negate { -a * b } else { a * b };
        let row = uses.arithmetic(op, accumulator, partial as u64);
        accumulator = row.value;
        witness = row.sum_board();
    }
    assert_eq!(totals, halves);
    assert_eq!(accumulator as i64, halves.into_iter().sum());
    uses.boards(witness)
}

fn lane_columns(x: u64, y: u64, z: u64, hit: bool, expected: u64) -> ProofBoards {
    let mut uses = ColumnUses::default();
    for rule in [y, z] {
        assert_eq!(uses.arithmetic(ColumnOp::Sub, rule, 1 << 60).flag, 1);
    }
    let lanes = |word| std::array::from_fn::<_, 6, _>(|i| (word >> (10 * i)) & 1023);
    let (state, adds, debits) = (lanes(x), lanes(y), lanes(z));
    let mut miss = 0;
    for i in 0..6 {
        for digit in [state[i], adds[i], debits[i]] {
            assert_eq!(uses.arithmetic(ColumnOp::Sub, digit, 512).flag, 1);
        }
        let guard = uses.arithmetic(ColumnOp::Sub, state[i], debits[i]);
        miss = uses.union(miss, guard.flag);
    }
    assert_eq!(miss != 0, (0..6).any(|i| state[i] < debits[i]));
    let packed = if miss != 0 {
        x & ((1 << 60) - 1)
    } else {
        (0..6).map(|i| {
            let next = uses.arithmetic(ColumnOp::Add, state[i] - debits[i], adds[i]).value;
            assert_eq!(uses.arithmetic(ColumnOp::Sub, next, 512).flag, 1);
            next << (10 * i)
        }).sum()
    };
    let row = if hit {
        uses.arithmetic(ColumnOp::Sub, 1, miss as u64)
    } else {
        uses.arithmetic(ColumnOp::Add, (x >> 60) << 60, packed)
    };
    assert_eq!(row.value, expected);
    uses.boards(row.sum_board())
}

fn machine_cost(meter: &Meter<'_>) -> u64 {
    let source = &meter.functions[meter.indices["machine_source"]].code;
    let [literal, exit] = source.as_slice() else {
        panic!("machine_source must return its fixed literal");
    };
    assert!(matches!(exit.kind, Kind::Finish));
    let Kind::Text { start, end } = literal.kind else {
        panic!("machine_source must begin with its fixed literal");
    };
    let mut bytes = meter.bytes.as_bytes()[start..end].to_vec();
    bytes.extend(source::machine_row(meter.bytes.as_bytes()).unwrap());
    let graph = source::parse_machine(&bytes).unwrap();
    let text = std::str::from_utf8(&bytes).unwrap();
    assert!(text.bytes().all(|byte| matches!(byte, b'\t' | b'\n' | b'\r' | b' '..=b'~')));
    assert!(!text.contains(['`', '@']));
    // The compiler's lex skips a comment only at the beginning of a word.
    let words: Vec<_> = text
        .lines()
        .flat_map(|line| line.split_ascii_whitespace().take_while(|word| !word.starts_with('#')))
        .collect();
    assert!(words.iter().all(|word| !word.contains('#')));
    let bytes = bytes.len() as u64;
    let tokens = words.len() as u64;
    let longest = words.iter().map(|word| word.len()).max().unwrap() as u64;
    let breaks = words.iter().filter(|&&word| word == "break").count() as u64;
    let functions = graph.len() as u64;
    let slots = graph.iter().map(|f| f.slots).max().unwrap() as u64;
    let args = graph.iter().map(|f| f.args).max().unwrap() as u64;
    let locals = graph.iter().map(|f| f.slots - f.args).max().unwrap() as u64;
    let binding = meter.indices["binding"];
    let arities: Vec<_> = ["arithmetic", "machine"]
        .into_iter()
        .flat_map(|name| meter.functions[meter.indices[name]].code.windows(4))
        .filter_map(|window| {
            if !matches!(window[3].kind, Kind::Call(id) if id == binding) {
                return None;
            }
            let Kind::Local(Local::Push(arity)) = window[0].kind else {
                panic!("primitive arity must be literal");
            };
            Some(arity)
        })
        .collect();
    let push = PRIMITIVES.iter().position(|&(name, _, _)| name == "push").unwrap();
    let keywords = meter.functions[meter.indices["syntax_words"]]
        .code
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::Op(op) if op == push))
        .count() as u64;
    let find_entries = functions.max(slots).max(keywords).max(arities.len() as u64);
    let primitive_visits = arities.iter().max().unwrap() + 1;

    let mut calls = BTreeMap::new();
    // The cost walk rejects any call outside this list. This path reads
    // only fixed literals and buffers allocated here, plus the fresh
    // ordinary-output buffer. It never queries the source table or mode.
    // find walks one of the two fixed tables, previously lowered names,
    // or slots from the current function.
    for (name, visits) in [
        ("not", &[][..]),
        ("between", &[]),
        ("digit", &[]),
        ("number", &[longest + 1]),
        ("space", &[]),
        ("nl", &[]),
        ("find", &[find_entries + 1]),
        ("at_error", &[]),
        ("output_line", &[]),
        ("suffix", &[]),
        ("syntax_words", &[]),
        ("identifier", &[longest + 1]),
        ("native_arg", &[]),
        ("native_call", &[args + 1]),
        ("native_let", &[]),
        ("native_header", &[args + 1, locals + 1]),
        ("native_token", &[]),
        ("binding", &[]),
        ("arithmetic", &[]),
        ("machine_source", &[]),
    ] {
        calls.insert(meter.indices[name], meter.cost(name, visits, &calls));
    }
    // Every continuing outer lex pass advances a byte. A comment scan
    // has at most one extra exit guard per newline (or at EOF), and a word
    // scan one per token. The fixed input has no quoted token.
    calls.insert(
        meter.indices["lex"],
        meter.aggregate_cost("lex", &[bytes + 1, bytes + 1, 0, bytes + tokens], &calls),
    );
    // Header and body loops advance one token per visit. Only a break
    // token scans the nesting table, bounded by native's 64-level check.
    // Each primitive processes its declared arguments plus the exit guard.
    calls.insert(
        meter.indices["native"],
        meter.aggregate_cost(
            "native",
            &[functions + 1, tokens, tokens, 0, 65 * breaks, primitive_visits * tokens],
            &calls,
        ),
    );
    let bound = meter.cost("machine", &[], &calls);
    println!(
        "machine bytes {bytes}, tokens {tokens}, functions {functions}, slots {slots}, maximum arity {args}, maximum locals {locals}, breaks {breaks}, longest token {longest}, bound {bound}"
    );
    bound
}

#[test]
fn machine_fuel_is_derived_from_fixed_compiler_bytes() {
    let meter = Meter::new();
    let render = &meter.functions[meter.indices["render"]].code;
    let callsites: Vec<_> = render
        .windows(2)
        .filter(|w| matches!(w[1].kind, Kind::Call(id) if id == meter.indices["machine"]))
        .collect();
    assert_eq!(callsites.len(), 1);
    assert!(matches!(callsites[0][0].kind, Kind::Local(Local::Push(1))));
    // Ordered rendering passes the same buffer handle to every part.
    // The first call fills it and render never shortens it.
    let render = meter.tokens("render");
    assert!(render.contains("runtime len not if runtime 1 machine drop runtime `fn main(){` output_line drop end"));
    assert_eq!(render.matches("runtime").count(), 5);
    assert!(meter.tokens("ordered").contains("src prefix names runtime render drop"));
    assert_eq!(machine_cost(&meter), MACHINE_FUEL_BOUND);
}

#[test]
fn machine_meter_counts_added_production_work() {
    let changed = COMPILER.replacen(
        "fn machine rust rows | n t src :",
        "fn machine rust rows | n t src : 0 drop",
        1,
    );
    assert_eq!(machine_cost(&Meter::parse(&changed)), MACHINE_FUEL_BOUND + 3);
}

#[test]
fn actual_machine_body_replays_under_bound() {
    let meter = Meter::new();
    let original = &COMPILER[..meter.functions.last().unwrap().pos];
    let expected = omega64lang_core::business_runtime::proved_prefix().unwrap();
    let mut counts = Vec::new();
    for allocations in [5, 301] {
        let pad = "buf drop ".repeat(allocations);
        let source = format!(
            "{original}fn main | rust : {pad}buf >rust rust 1 machine drop `program.rs` rust save 0 ;\n"
        );
        let harness = Meter::parse(&source);
        let run = super::replay::replay(&harness.functions, source.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        let without_machine = 3 + harness.cost("main", &[], &BTreeMap::from([
            (harness.indices["machine"], 0),
        ]));
        let ticks = run.stats.ticks as u64 - without_machine;
        assert_eq!(run.files.rust.as_deref().unwrap(), expected.as_bytes());
        assert!(ticks <= MACHINE_FUEL_BOUND);
        counts.push(ticks);
        if allocations == 5 {
            let first_short = run.stats.ticks - 1;
            let error = super::replay::replay(&harness.functions, source.as_bytes(), first_short)
                .err()
                .expect("one tick below the complete replay cost must fail");
            assert!(error.ends_with("tick limit exceeded"), "{error}");
        }
    }
    assert_eq!(counts[0], counts[1]);
    println!("replayed machine fuel {}", counts[0]);
}

#[cfg(test)]
const PUBLICATION_NATIVE_WORDS: &[(&str, u64, u64, &str)] = &[
    ("fuel", 0, 1, "self.fuel"),
    ("set_fuel", 1, 0, "self.fuel=a"),
    ("argv", 0, 0, "self.args=std::env::args().collect()"),
    ("argc", 0, 1, "self.args.len() as u64"),
    ("destination", 1, 0, "self.dest=std::path::PathBuf::from(&self.args[a as usize])"),
    ("no_leaf", 0, 1, "u64::from(self.dest.file_name().is_none())"),
    ("occupied", 0, 1, "u64::from(self.dest.symlink_metadata().is_ok())"),
    (
        "stage_path", 1, 0,
        r#"self.stage=self.dest.with_file_name(format!(".omega64lang-{}-{}.tmp",std::process::id(),a))"#,
    ),
    ("same_path", 0, 1, "u64::from(self.stage==self.dest)"),
    ("make_dir", 0, 0, "self.io=std::fs::create_dir(&self.stage)"),
    (
        "io_exists", 0, 1,
        "u64::from(self.io.as_ref().is_err_and(|e|e.kind()==std::io::ErrorKind::AlreadyExists))",
    ),
    ("files", 0, 1, "self.files.len() as u64"),
    ("file_keys", 0, 0, "self.keys=self.files.keys().cloned().collect()"),
    ("select_key", 1, 0, "self.name=self.keys[a as usize].clone()"),
    (
        "write_file", 0, 0,
        "self.io=std::fs::write(self.stage.join(&self.name),&self.files[&self.name])",
    ),
    (
        "rename_failed", 0, 1,
        concat!(
            "u64::from(unsafe{renameat2(",
            "-100,CString::new(self.stage.as_os_str().as_bytes()).unwrap().as_ptr(),",
            "-100,CString::new(self.dest.as_os_str().as_bytes()).unwrap().as_ptr(),",
            "1)}!=0)",
        ),
    ),
    ("capture_error", 0, 0, "self.io=Err(std::io::Error::last_os_error())"),
    (
        "remove_stage", 0, 0,
        "drop(std::fs::remove_dir_all(&self.stage).or_else(|_|std::fs::remove_dir(&self.stage)))",
    ),
    ("io_failed", 0, 1, "u64::from(self.io.is_err())"),
    ("report_io", 0, 0, r#"eprintln!("{}",self.io.as_ref().unwrap_err())"#),
    ("exit_error", 0, 0, "std::process::exit(1)"),
];

#[cfg(test)]
fn publication_system_words() -> &'static str {
    let meter = Meter::new();
    let index = meter.indices["system_words"];
    &meter.bytes[meter.functions[index].pos..meter.functions[index + 1].pos]
}

fn publication_rules(compiler: &str) -> Result<(), String> {
    let meter = Meter::parse(compiler);
    let table = super::replay::native_vocabulary(
        compiler, &meter.functions, meter.indices["runtime"], meter.indices["native"],
    )?;
    for &(word, take, give, expression) in PUBLICATION_NATIVE_WORDS {
        let mut matches = table.iter().filter(|row| row.0 == word.as_bytes());
        let Some((_, inputs, outputs, body)) = matches.next() else {
            return Err(format!("native template missing for {word}"));
        };
        if matches.next().is_some() || *inputs != take || *outputs != give
            || body != expression.as_bytes()
        {
            return Err(format!("native template differs for {word}"));
        }
    }
    Ok(())
}

#[test]
fn publication_fuel_matches_native_runtime() {
    let runtime = include_str!("../runtime.o64");
    let begin = runtime.find("fn publish |").unwrap();
    let end = runtime.find("fn launch |").unwrap();
    let publish: Vec<_> = runtime[begin..end]
        .lines()
        .filter(|line| !line.trim_start().starts_with('#'))
        .flat_map(str::split_ascii_whitespace)
        .collect();
    assert_eq!(
        publish.join(" "),
        concat!(
            "fn publish | i attempt : argc 1 minus destination ",
            "no_leaf occupied or if `output must be a fresh path` exit_error end ",
            "loop attempt stage_path same_path 0 eq if make_dir io_exists 0 eq if break end end ",
            "tick drop attempt 1 plus >attempt end 0 io_check drop file_keys ",
            "loop i files eq if break end i select_key write_file 1 io_check drop i 1 plus >i end ",
            "rename_failed if capture_error 1 io_check drop end 0 ;",
        )
    );
    assert!(runtime.contains("fuel 0 eq if `step limit` exit_error end fuel 1 minus set_fuel 0"));
    assert!(runtime.contains(&format!("{COMPILER_FUEL} 3 minus set_fuel")));
    publication_rules(COMPILER)
        .expect("publication native bindings passed by runtime");
}

#[test]
fn publication_native_rules_reject_shadowing_in_runtime() {
    let changed = COMPILER.replacen(
        "buf >n buf >t n t arithmetic drop n t system_words drop",
        concat!(
            "buf >n buf >t n t `remove_stage` 0 0 `drop(())` binding drop ",
            "n t arithmetic drop n t system_words drop",
        ),
        1,
    );
    assert_ne!(changed, COMPILER);

    // The real lowerer uses the first registration, so the later correct
    // binding does not restore the cleanup in the generated io_check.
    for (compiler, cleanup) in [
        (
            COMPILER,
            concat!("drop(std::fs::remove_dir_all(&self.stage)", ".or_else(|_|std::fs::remove_dir(&self.stage)));"),
        ),
        (changed.as_str(), "drop(());"),
    ] {
        let meter = Meter::parse(compiler);
        let prefix = &compiler[..meter.functions.last().unwrap().pos];
        let harness = format!(
            "{prefix}fn main | rust : buf >rust rust runtime drop `program.rs` rust save 0 ;\n"
        );
        let functions = source::parse(harness.as_bytes()).unwrap();
        let run = super::replay::replay(&functions, harness.as_bytes(), COMPILER_FUEL as usize)
            .unwrap();
        let rust = std::str::from_utf8(run.files.rust.as_deref().unwrap()).unwrap();
        let (_, methods) = rust.split_once("fn io_check(").unwrap();
        let (io_check, _) = methods.split_once("fn read_into(").unwrap();
        let cleanup_at = io_check.find(cleanup).unwrap_or_else(|| panic!("{io_check}"));
        let report_at = io_check.find("eprintln!(\"{}\",self.io.as_ref().unwrap_err());").unwrap();
        assert!(cleanup_at < report_at, "{io_check}");
        assert_eq!(io_check.contains("std::fs::remove_dir"), compiler == COMPILER);
        println!("io_check selected {cleanup}");
    }

    assert_eq!(
        publication_rules(&changed),
        Err("native template differs for remove_stage".into()),
    );
}

#[test]
fn publication_native_rules_reject_wrong_runtime_table() {
    let call = "system_source rust 1 n t native drop";
    assert_eq!(COMPILER.matches(call).count(), 1);
    for (replacement, error) in [
        ("system_source rust 1 buf buf native drop", "native template missing for fuel"),
        ("system_source rust 1 t n native drop", "native names and rules do not align"),
        ("0 drop", "runtime must pass exactly one method vocabulary to native"),
    ] {
        let changed = COMPILER.replacen(call, replacement, 1);
        assert_eq!(publication_rules(&changed), Err(error.into()), "{replacement}");
    }
}

#[test]
fn publication_native_rules_reject_miswired_words() {
    let words = publication_system_words();
    // arithmetic runs first and shares both buffers with system_words.
    let earlier = COMPILER.replacen("fn arithmetic n t | :",
        "fn arithmetic n t | : n t `remove_stage` 0 0 `drop(())` binding drop", 1);
    assert_eq!(publication_rules(&earlier).unwrap_err(), "native template differs for remove_stage");
    let same_path = words.lines().find(|line| line.contains("`same_path`")).unwrap();
    let duplicate = format!("{same_path}\n{same_path}");
    let hidden = format!("  n t `remove_stage` 0 0 `drop(())` binding 0 plus drop\n{same_path}");
    let commented_out = format!("# {same_path}");
    for (word, original, replacement) in [
        ("same_path", same_path, duplicate.as_str()),
        ("remove_stage", same_path, hidden.as_str()),
        ("same_path", "self.stage==self.dest", "self.stage!=self.dest"),
        ("write_file", "self.stage.join(&self.name)", "self.dest.join(&self.name)"),
        ("rename_failed", "self.dest.as_os_str()", "self.stage.as_os_str()"),
        ("rename_failed", ",1)}!=0)", ",0)}!=0)"),
        ("remove_stage", "remove_dir_all(&self.stage)", "remove_dir_all(&self.dest)"),
        ("remove_stage", "remove_dir(&self.stage)", "remove_dir(&self.dest)"),
        ("remove_stage", ".or_else(|_|std::fs::remove_dir(&self.stage))", ""),
        (
            "remove_stage",
            "drop(std::fs::remove_dir_all(&self.stage).or_else(|_|std::fs::remove_dir(&self.stage)))",
            "self.io=std::fs::remove_dir_all(&self.stage)",
        ),
    ] {
        assert_eq!(words.matches(original).count(), 1, "{word}: {original}");
        let changed = words.replacen(original, replacement, 1);
        let error = publication_rules(&COMPILER.replacen(words, &changed, 1)).unwrap_err();
        assert!(error.ends_with(&format!("native template differs for {word}")), "{error}");
    }
    let changed = words.replacen(same_path, &commented_out, 1);
    assert_eq!(
        publication_rules(&COMPILER.replacen(words, &changed, 1)).unwrap_err(),
        "native template missing for same_path",
    );
}

fn replay_front(compiler: &str, input: &str, fuel: usize) -> Result<(usize, usize, usize, usize, usize), String> {
    let original = Meter::parse(compiler);
    let start = original.functions.last().unwrap().pos;
    let setup = if input.contains('\x0c') {
        let mut init = String::from("buf >src");
        for byte in input.bytes() {
            init.push_str(&format!(" src {byte} push"));
        }
        init
    } else {
        format!("@{input}@ >src")
    };
    let source =
        format!("{}fn main | src : {setup} src op_names parse drop 0 ;\n", &compiler[..start]);
    let meter = Meter::parse(&source);
    let run = super::replay::replay(&meter.functions, source.as_bytes(), fuel)?;
    let visits = |name: &str| {
        let function = &meter.functions[meter.indices[name]];
        let mut loops = function.code.iter().filter(|i| matches!(i.kind, Kind::Loop));
        let offset = loops.next().unwrap().pos;
        assert!(loops.next().is_none());
        run.stats.loop_visits.get(&offset).copied().unwrap_or(0)
    };
    let mut fields = meter.functions[meter.indices["fields_of"]].code.iter()
        .filter(|i| matches!(i.kind, Kind::Loop))
        .map(|i| run.stats.loop_visits.get(&i.pos).copied().unwrap_or(0));
    let (outer, inner) = (fields.next().unwrap(), fields.next().unwrap());
    assert!(fields.next().is_none());
    Ok((visits("parse"), visits("line_end"), outer, inner, visits("number")))
}

#[test]
fn ordinary_front_line_proof_matches_compiler_control() {
    let meter = Meter::new();
    let tokens = |name| meter.tokens(name);
    assert_eq!(tokens("not"), "fn not a | : a 0 eq ;");
    assert_eq!(
        tokens("line_end"),
        "fn line_end src i | : loop i src len eq if break end src i get 10 eq if break end i 1 plus >i end i ;",
    );
    assert_eq!(tokens("space"), "fn space x | : x 32 eq x 9 eq or x 10 eq or x 13 eq or ;");
    assert_eq!(
        tokens("fields_of"),
        concat!(
            "fn fields_of src i stop comments | fields b start : buf >fields ",
            "loop i stop eq if break end src i get >b b 35 eq comments meet if break end ",
            "b space b 12 eq or if i 1 plus >i else i >start loop i stop eq if break end ",
            "src i get >b b space b 12 eq or b 35 eq comments meet or if break end i 1 plus >i end ",
            "fields src start i start minus slice push fields len 5 eq if break end end end fields ;",
        )
    );
    assert_eq!(
        tokens("parse"),
        concat!(
            "fn parse src names | rows i line stop fields index : buf >rows operation_index >index ",
            "loop i src len lt not if break end line 1 plus >line src i line_end >stop ",
            "src i stop 1 fields_of >fields fields len if fields rows names index line parse_row drop end ",
            "stop 1 plus >i end rows len not if `empty program` fail end rows ;",
        )
    );
}

#[test]
fn ordinary_front_accounts_for_the_eof_guard() {
    let quota_rows = "plus 0 0 0\n".repeat(4096);
    for (input, lines, rows, numbers) in [
        ("plus 0 0 0", 1, 1, 6),
        ("plus 0 0 0\n", 1, 1, 6),
        ("# first\n  \t\x0c\r\nplus\t  0 0 0#last", 3, 1, 6),
        ("\n# first\nplus 0 0 0\r\n# final", 4, 1, 6),
        ("plus 0 0 0\n\n", 2, 1, 6),
        ("plus 0x0A 2 0\nplus $000 0003 0", 2, 2, 18),
        (quota_rows.as_str(), 4096, 4096, 24576),
    ] {
        let expected = ordinary_front_line_visits(input.as_bytes());
        assert_eq!(expected.lines, lines);
        assert_eq!(expected.first_bad_width, None);
        assert_eq!(expected.rows, rows);
        assert_eq!(expected.number, numbers);
        assert!(expected.number <= input.len() + 3 * expected.rows);
        assert_eq!(expected.tokens, 4 * expected.rows);
        assert!(expected.inner <= input.len() + 4 * expected.rows);
        assert_eq!(expected.parse, lines + 1);
        assert_eq!(expected.line_end, input.len() + usize::from(!input.ends_with('\n')));
        assert_eq!(
            replay_front(COMPILER, input, COMPILER_FUEL as usize).unwrap(),
            (expected.parse, expected.line_end, expected.outer, expected.inner, expected.number)
        );
        println!("{} bytes, {lines} lines, parse {}, line_end {}, number {numbers}", input.len(), expected.parse, expected.line_end);
    }
}

#[test]
fn ordinary_front_index_resolves_the_catalogue_and_rejects_collisions() {
    // Both have the same stack effect. A constant true would accept
    // plvs as plus even though the two byte sequences differ.
    for (from,to) in [
        ("get word same if op return","get drop 1 if op return"),
        ("AF00B>00M0H00K002","AE00B>00M0H00K002"),
    ] {
        let changed = COMPILER.replacen(from,to,1);
        assert_ne!(changed,COMPILER);
        assert_eq!(super::check_compiler_entry(changed.as_bytes()),
            Err("compiler source: invalid operand scan or row arguments".to_owned()),"{from}");
    }
    assert_eq!(super::check_compiler_entry(COMPILER.as_bytes()),Ok(()));
    use std::fmt::Write;
    use omega64lang_core::business_input::{NAMES, check_operation_index};

    let meter = Meter::new();
    // Bind the Verus lookup model to the literal bytes, including unoccupied
    // slots, before trying individual words in the VM.
    let code = &meter.functions[meter.indices["operation_index"]].code;
    let [literal, exit] = code.as_slice() else { panic!("expected the operation index") };
    assert_eq!(exit.kind, Kind::Finish);
    let Kind::Text { start, end } = literal.kind else { panic!("expected the index bytes") };
    let index = &meter.bytes.as_bytes()[start..end];
    let table = NAMES.map(str::as_bytes);
    assert!(check_operation_index(index, &table));
    let mut bad = index.to_vec();
    bad[1] = 48 + 34; // id selects slot 1 and would read past the catalogue.
    assert!(!check_operation_index(&bad, &table));
    let mut swapped = table;
    swapped.swap(0, 1);
    assert!(!check_operation_index(index, &swapped));
    let mut catalogue = String::from("fn op_names | t : buf >t");
    for word in NAMES {
        write!(catalogue, " t `{word}` push").unwrap();
    }
    assert_eq!(meter.tokens("op_names"), catalogue + " t ;");
    assert_eq!(meter.tokens("operation_id"), concat!(
        "fn operation_id names index word | size slot op : word len >size ",
        "size 2 lt if 0 return end word 0 get size 12 times plus word size 1 minus get ",
        "4 shl minus 63 meet >slot index slot get 48 minus >op ",
        "op if names op 1 minus get word same if op return end end 0 ;",
    ));
    let start = meter.functions.last().unwrap().pos;
    let mut source = format!(
        "{}fn main | names index out : op_names >names operation_index >index buf >out ",
        &COMPILER[..start],
    );
    let mut expected = String::new();
    let words = NAMES.into_iter().zip(1..=33).chain([
        ("plvs", 0), // Same first byte, length and last byte as plus.
        ("id", 0), ("p", 0), ("PLUS", 0),
    ]);
    for (word, op) in words {
        write!(source, "out names index `{word}` operation_id append_word drop ").unwrap();
        write!(expected, " {op}").unwrap();
    }
    source.push_str("`program.rs` out save `program.nodes` buf save 0 ;");
    let test = Meter::parse(&source);
    let run = super::replay::replay(&test.functions, source.as_bytes(), COMPILER_FUEL as usize)
        .unwrap();
    assert_eq!(run.files.rust.as_deref().unwrap(), expected.as_bytes());
    let error = replay_front(COMPILER, "plus 0 0 0\n# skip\nplvs 0 0 0", COMPILER_FUEL as usize)
        .unwrap_err();
    assert!(error.ends_with("unknown operation on line 3"), "{error}");
}

#[test]
fn ordinary_front_meter_detects_a_changed_cursor_and_preserves_first_error() {
    let input = "plus 0 0 0\n";
    let changed = COMPILER.replacen(
        "src i get 10 eq if break end i 1 plus >i",
        "src i get 10 eq if break end i 2 plus >i",
        1,
    );
    let expected = ordinary_front_line_visits(input.as_bytes());
    let (parse, line_end, _, _, _) = replay_front(&changed, input, COMPILER_FUEL as usize).unwrap();
    assert_eq!(parse, expected.parse);
    assert_eq!(line_end, 6);
    assert_ne!(line_end, expected.line_end);

    let extra = ordinary_front_line_visits(b"plus 0 0 0 1 2");
    assert_eq!((extra.outer, extra.inner, extra.tokens), (9, 13, 5));
    assert_eq!(extra.first_bad_width, Some(1));
    let short = ordinary_front_line_visits(b"# header\nplus 1\nplus 0 0 0 1");
    assert_eq!(short.first_bad_width, Some(2));
    let error = replay_front(COMPILER, "plus 0 0 0 1 2", COMPILER_FUEL as usize).unwrap_err();
    assert!(error.ends_with("extra operand 4 on line 1"), "{error}");

    let invalid = "# heading\n\nplus 18446744073709551616 0 0\nunknown";
    let error = replay_front(COMPILER, invalid, COMPILER_FUEL as usize).unwrap_err();
    assert!(error.ends_with("invalid operand 1 on line 3"), "{error}");
    // Both references have the wrong view. Layout checks slot 3 before slot 1.
    let conflict = "plus 0 0 0\nstep $0 0 $0";
    let error = replay_front(COMPILER, conflict, COMPILER_FUEL as usize).unwrap_err();
    assert!(error.ends_with("incompatible layout at operand 3 on line 2"), "{error}");
    replay_front(COMPILER, "plus 0 0 0\nneg $0 0 0", COMPILER_FUEL as usize).unwrap();
    let edge = "plus 0 0 0\nneg $0 $0 0";
    let error = replay_front(COMPILER, edge, COMPILER_FUEL as usize).unwrap_err();
    assert!(error.ends_with("invalid operand 2 on line 2"), "{error}");
    println!("{error}");
}

fn replay_number(compiler: &str, input: &[u8], start: usize, base: u64)
    -> Result<(u64, usize), String>
{
    let original = Meter::parse(compiler);
    let main = original.functions.last().unwrap().pos;
    let mut setup = String::from("buf >token");
    for byte in input {
        setup.push_str(&format!(" token {byte} push"));
    }
    let source = format!(
        "{}fn main | token out : {setup} buf >out out token {start} {base} `numeric failure` number num `program.rs` out save 0 ;\n",
        &compiler[..main],
    );
    let meter = Meter::parse(&source);
    let result = super::replay::replay(&meter.functions, source.as_bytes(), COMPILER_FUEL as usize)?;
    let number = &meter.functions[meter.indices["number"]];
    let loop_pos = number.code.iter().find(|i| matches!(i.kind, Kind::Loop)).unwrap().pos;
    let value = std::str::from_utf8(result.files.rust.as_deref().unwrap()).unwrap().parse().unwrap();
    Ok((value, result.stats.loop_visits[&loop_pos]))
}

#[test]
fn ordinary_numbers_replay_the_threshold_and_eof_guard() {
    use omega64lang_core::number_from;
    for (token, start, base, value, visits) in [
        (b"18446744073709551615".as_slice(), 0, 10, u64::MAX, 21),
        (b"0xfFfFfFfFfFfFfFfF", 2, 16, u64::MAX, 17),
        (b"$000", 1, 10, 0, 4),
        (b"0000123", 0, 10, 123, 8),
    ] {
        assert_eq!(number_from(token, start, base), Ok(value));
        assert_eq!(replay_number(COMPILER, token, start, base).unwrap(), (value, visits));
    }
    for (token, start, base) in [
        (b"18446744073709551616?".as_slice(), 0, 10),
        (b"0x10000000000000000", 2, 16),
        (b"$0x0", 1, 10),
        (b"0x", 2, 16),
        (b"", 0, 10),
        (b"\xff", 0, 10),
        (b"F", 0, 10),
    ] {
        assert!(replay_number(COMPILER, token, start, base).unwrap_err().ends_with("numeric failure"));
    }
    for input in ["plus 0x 0 0", "plus 0X0 0 0", "plus $0x0 0 0", "plus $ 0 0"] {
        assert!(replay_front(COMPILER, input, COMPILER_FUEL as usize)
            .unwrap_err().ends_with("invalid operand 1 on line 1"), "{input}");
    }
    replay_front(COMPILER, "plus 0xA 0 0\nplus $000 0 0", COMPILER_FUEL as usize).unwrap();
}

#[test]
fn ordinary_number_proof_matches_source_and_reports_the_first_byte() {
    use omega64lang_core::{number_from, operand_number, NumberError::*};
    let meter = Meter::new();
    assert_eq!(
        meter.tokens("between"), "fn between x lo hi | : x lo lt not hi x lt not meet ;",
    );
    assert_eq!(
        meter.tokens("digit"),
        "fn digit b | : b 48 57 between if b 48 minus return end b 65 70 between if b 55 minus return end b 97 102 between if b 87 minus return end 16 ;",
    );
    let number = concat!(
        "i token len lt not if err fail end loop i token len eq if break end ",
        "token i get digit >d d base lt not if err fail end ",
        "18446744073709551615 d minus base div n lt if err fail end ",
        "n base times d plus >n i 1 plus >i end n ;",
    );
    assert_eq!(meter.tokens("number"), format!("fn number token i base err | n d : {number}"));
    let row = meter.tokens("parse_row");
    let (classify, _) = row.split_once(" >raw raw >v ").unwrap();
    assert!(classify.ends_with(concat!(
        "fields operand get >token token 0 get 36 eq >edge edge >start 10 >radix ",
        "token len 2 lt not if token 0 get 48 eq token 1 get 120 eq meet ",
        "if 2 >start 16 >radix end end token start radix err number",
    )));

    // Print the failing cursor in an evidence-only copy after the original
    // guards have selected their failure. The production diagnostic stays opaque.
    let first = meter.functions[meter.indices["number"]].pos;
    let next = meter.functions[meter.indices["space"]].pos;
    let instrumented = format!(
        "{}{}{}", &COMPILER[..first],
        COMPILER[first..next].replace("err fail", "err i num err fail"),
        &COMPILER[next..],
    );
    for (token, start, base, expected, cursor) in [
        (b"18446744073709551616?".as_slice(), 0, 10, Overflow(19), 19),
        (b"1844674407370955161?6", 0, 10, Digit(19), 19),
        (b"0x10000000000000000?", 2, 16, Overflow(18), 18),
        (b"$0x0", 1, 10, Digit(2), 2),
        (b"0x", 2, 16, Empty, 2),
        (b"\xff", 0, 10, Digit(0), 0),
    ] {
        assert_eq!(number_from(token, start, base), Err(expected));
        assert_eq!(operand_number(token), Err(expected));
        let error = replay_number(&instrumented, token, start, base).unwrap_err();
        assert!(error.ends_with(&format!("numeric failure{cursor}")), "{error}");
        println!("{token:?} {expected:?}: {error}");
    }
}
