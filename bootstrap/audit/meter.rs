use super::source::{self, Function, Kind, PRIMITIVES};
use omega64lang_core::business_bounds::{
    COMPILER_FUEL, FUEL_FIXED, FUEL_PER_PHYSICAL_LINE, FUEL_PER_ROW, FUEL_PER_SOURCE_BYTE,
    MACHINE_FUEL_BOUND,
};
use std::collections::BTreeMap;

// Source units and their order are the same as in bootstrap/build.sh.
const COMPILER: &str = concat!(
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

    // Sum both branches. A supplied bound counts entries to each lexical
    // loop, including an exiting guard. Omitted costs are accounted separately.
    fn cost(&self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>) -> u64 {
        self.weighted_cost(name, loops, calls, |parent, visits| parent * visits)
    }

    // Here each bound counts visits across the full call, including
    // visits from every invocation by its enclosing loops.
    fn aggregate_cost(&self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>) -> u64 {
        self.weighted_cost(name, loops, calls, |_, visits| visits)
    }

    fn weighted_cost(
        &self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>,
        loop_weight: impl Fn(u64, u64) -> u64,
    ) -> u64 {
        let f = &self.functions[self.indices[name]];
        let mut cost = f.args as u64;
        let mut weights = vec![(usize::MAX, 1)];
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
                Kind::Push(_) | Kind::Get(_) | Kind::Set(_) | Kind::Text { .. } | Kind::If(_) => 1,
                Kind::Op(op) => {
                    let (_, take, give) = PRIMITIVES[op];
                    (1 + take + give) as u64
                }
                Kind::Call(callee) => calls[&callee],
                Kind::Else(_) | Kind::End(None) | Kind::Break(_) | Kind::Return | Kind::Finish => 0,
            };
            cost += ticks * weight;
        }
        assert!(visits.next().is_none());
        assert_eq!(weights.len(), 1);
        cost
    }
}

#[test]
fn ordinary_meter_is_derived_from_compiler_instructions() {
    let meter = Meter::new();
    let mut calls = BTreeMap::new();
    for name in [
        "line_end",
        "fields_of",
        "parse_row",
        "number",
        "parse",
        "machine",
        "term_table",
        "conditional",
        "selectors",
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
        ("find", &[34]),
        ("append_word", &[]),
        ("op_names", &[]),
        ("view_names", &[]),
        ("width", &[]),
        ("accepts", &[]),
        ("compatible", &[]),
        ("on_line", &[]),
        ("layout", &[3]),
        ("little", &[9]),
        ("argument", &[]),
        ("output_line", &[]),
        ("rust_row", &[4]),
        ("term", &[17]),
        ("publish", &[]),
        ("clock_steps", &[93]),
    ] {
        let cost = meter.cost(name, loops, &calls);
        calls.insert(meter.indices[name], cost);
    }

    let line_end = |n| meter.cost("line_end", &[n], &calls);
    let fields_of = |outer, inner| meter.cost("fields_of", &[outer, inner], &calls);
    let parse = |n| meter.cost("parse", &[n], &calls);
    let number = |n| meter.cost("number", &[n], &calls);
    let term_table = |entries| meter.cost("term_table", &[entries, 5, 65], &calls);
    let conditional = |n| meter.cost("conditional", &[n, 4], &calls);
    let render = |n| meter.cost("render", &[n, 10], &calls);

    let line_scan = line_end(1) - line_end(0);
    let fields_outer = fields_of(1, 0) - fields_of(0, 0);
    let fields_inner = fields_of(1, 1) - fields_of(1, 0);
    let parse_line = parse(1) - parse(0);
    let number_digit = number(1) - number(0);
    let conditional_row = conditional(1) - conditional(0);
    let render_row = render(1) - render(0);

    // line_end and the outer fields loop each visit at most bytes + lines.
    // The inner fields loop visits at most bytes + four tokens per row.
    // number consumes at most the source bytes plus three closing visits
    // per row. The two render loops each have one final guard visit.
    let per_byte = line_scan + fields_outer + fields_inner + number_digit;
    let per_line = line_end(0) + line_scan + fields_of(0, 0) + fields_outer + parse_line;
    let per_row = 4 * fields_inner
        + 3 * number(1)
        + meter.cost("parse_row", &[4], &calls)
        + 2 * conditional_row
        + render_row;
    let fixed = 3
        + meter.cost("main", &[], &calls)
        + parse(1)
        + render(1)
        + 2 * conditional(1)
        + term_table(17)
        + term_table(257);
    assert_eq!(
        (per_byte, per_line, per_row, fixed),
        (
            FUEL_PER_SOURCE_BYTE,
            FUEL_PER_PHYSICAL_LINE,
            FUEL_PER_ROW,
            FUEL_FIXED
        )
    );
    println!("source byte {per_byte}, physical line {per_line}, row {per_row}, fixed {fixed}");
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
            let Kind::Push(arity) = window[0].kind else {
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
    assert!(matches!(callsites[0][0].kind, Kind::Push(1)));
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
    let expected = super::business::proved_prefix().unwrap();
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
        assert_eq!(run.files["program.rs"], expected.as_bytes());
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
    let target = include_str!("../target.o64");
    for binding in [
        "`same_path` 0 1 `u64::from(self.stage==self.dest)`",
        "`make_dir` 0 0 `self.io=std::fs::create_dir(&self.stage)`",
        "`io_exists` 0 1 `u64::from(self.io.as_ref().is_err_and(|e|e.kind()==std::io::ErrorKind::AlreadyExists))`",
    ] {
        assert!(target.contains(binding), "{binding}");
    }
}
