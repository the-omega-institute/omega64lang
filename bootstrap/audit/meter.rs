use super::source::{self, Function, Kind, PRIMITIVES};
use omega64lang_core::business_bounds::{
    FUEL_FIXED, FUEL_PER_PHYSICAL_LINE, FUEL_PER_ROW, FUEL_PER_SOURCE_BYTE,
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

struct Meter {
    functions: Vec<Function>,
    indices: BTreeMap<&'static str, usize>,
}

impl Meter {
    fn new() -> Self {
        let functions = source::parse(COMPILER.as_bytes()).unwrap();
        let indices = functions
            .iter()
            .enumerate()
            .map(|(id, f)| {
                let mut header = COMPILER[f.pos..].split_ascii_whitespace();
                assert_eq!(header.next(), Some("fn"));
                (header.next().unwrap(), id)
            })
            .collect();
        Self { functions, indices }
    }

    // Sum both branches. A supplied bound counts entries to each lexical
    // loop, including an exiting guard. Omitted costs are accounted separately.
    fn cost(&self, name: &str, loops: &[u64], calls: &BTreeMap<usize, u64>) -> u64 {
        let f = &self.functions[self.indices[name]];
        let mut cost = f.args as u64;
        let mut weights = vec![(usize::MAX, 1)];
        let mut visits = loops.iter();
        for (pc, instruction) in f.code.iter().enumerate() {
            let mut weight = weights.last().unwrap().1;
            let ticks = match instruction.kind {
                Kind::Loop => {
                    weight *= visits.next().expect("every loop needs a visit bound");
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
