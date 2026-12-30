use omega64lang_core::business_graph::{check_observations, Observation};
use omega64lang_core::business_input::{read_inputs, InputError, NAMES};
#[path = "../../crates/omega64lang-core/src/execute.rs"]
mod oracle_execution;
use oracle_execution::execute;

const ROWS_PER_TICK: usize = 74;
const HEAD_ROWS: usize = 13;
const TAIL_ROWS: usize = 13;
const LIMIT: usize = 4096;
const SHORT: [&[u8]; 2] = [
    include_bytes!("../six-state-segments/short-0.o64"),
    include_bytes!("../six-state-segments/short-1.o64"),
];
const LONG: [&[u8]; 3] = [
    include_bytes!("../six-state-segments/long-0.o64"),
    include_bytes!("../six-state-segments/long-1.o64"),
    include_bytes!("../six-state-segments/long-2.o64"),
];

// Each state has blank, zero, one and separator instructions, in that order.
// Source: WordNetwork/Simulation.lean and Tape.lean at 97f650907fa0162a9dc1b63fa9c98b0c7eeb052c.
const INSTRUCTIONS: [[(usize, u64); 4]; 6] = [
    [(0, 7), (0, 6), (0, 5), (1, 8)],
    [(4, 10), (1, 10), (0, 10), (1, 8)],
    [(2, 7), (4, 5), (2, 5), (4, 7)],
    [(4, 8), (3, 10), (1, 9), (3, 8)],
    [(2, 5), (5, 10), (5, 5), (4, 11)],
    [(0, 13), (4, 10), (3, 5), (0, 10)],
];

#[derive(Clone, Debug, PartialEq, Eq)]
struct Config {
    state: usize,
    left: Vec<u64>,
    right: Vec<u64>,
}

fn packed(cells: &[u64]) -> u64 {
    cells.iter().rev().fold(0, |word, cell| (word << 2) | cell)
}

fn entry(config: &Config) -> [u64; 5] {
    [
        config.state as u64,
        config.left.len() as u64,
        packed(&config.left),
        config.right.len() as u64,
        packed(&config.right),
    ]
}

fn selected(values: &[u64], indices: [usize; 5]) -> [u64; 5] {
    indices.map(|i| values[i])
}

fn audit_segment(source: &[u8], steps: usize, config: &mut Config) -> Result<bool, &'static str> {
    let (rows, _) = read_inputs(source, b"", &NAMES.map(str::as_bytes)).map_err(|_| "rows")?;
    if rows.len() != HEAD_ROWS + ROWS_PER_TICK * steps + TAIL_ROWS {
        return Err("row count");
    }
    let mut observations: Vec<Observation> = Vec::with_capacity(rows.len());
    let mut values = Vec::with_capacity(rows.len());
    for row in &rows {
        let mut operands = [row.x, row.y, row.z];
        for (slot, operand) in operands.iter_mut().enumerate() {
            if row.refs & (1 << slot) != 0 {
                *operand = *values.get(*operand as usize).ok_or("edge")?;
            }
        }
        let [x, y, z] = operands;
        let out = execute(row.op, x, y, z).ok_or("guard")?;
        values.push(out);
        observations.push(Observation {
            op: row.op,
            x,
            y,
            z,
            out,
        });
    }
    check_observations(&rows, &observations).map_err(|_| "observation")?;

    if selected(&values, [0, 1, 2, 3, 4]) != entry(config) {
        return Err("input configuration");
    }
    let footer = values.len() - TAIL_ROWS;
    let guards = [
        5,
        7,
        8,
        10,
        12,
        footer,
        footer + 2,
        footer + 3,
        footer + 5,
        footer + 7,
        footer + 12,
    ];
    if guards.into_iter().any(|i| values[i] != 0) {
        return Err("finite representation");
    }
    let mut halted = false;
    for i in 0..steps {
        let base = HEAD_ROWS + ROWS_PER_TICK * i;
        let scan = config.right.first().copied().unwrap_or(0);
        let (next, operation) = INSTRUCTIONS[config.state][scan as usize];
        halted = operation == 13;
        if [
            values[base],
            values[base + 20],
            values[base + 26],
            values[base + 30],
        ] != [scan, next as u64, operation, u64::from(halted)]
        {
            return Err("instruction");
        }
        if halted && i + 1 != steps {
            return Err("step after halt");
        }
        if !halted {
            let written = operation % 4;
            if !config.right.is_empty() {
                config.right.remove(0);
            }
            if operation < 8 {
                let moved = config.left.first().copied().unwrap_or(0);
                if !config.left.is_empty() {
                    config.left.remove(0);
                }
                config.right.insert(0, written);
                config.right.insert(0, moved);
            } else {
                config.left.insert(0, written);
            }
            config.state = next;
        }
        if config.left.len() > 31 || config.right.len() > 31 {
            return Err("finite tape");
        }
        if [
            values[base + 58],
            values[base + 63],
            values[base + 68],
            values[base + 73],
        ] != entry(config)[1..]
        {
            return Err("complete tape");
        }
    }
    Ok(halted)
}

fn audit_trace(
    start: &Config,
    requested_ticks: usize,
    segments: &[(&[u8], usize)],
) -> Result<(bool, Config), &'static str> {
    let mut config = start.clone();
    let mut halted = false;
    let mut total = 0;
    for &(source, ticks) in segments {
        if halted {
            return Err("segment after halt");
        }
        halted = audit_segment(source, ticks, &mut config)?;
        total += ticks;
    }
    if total != requested_ticks {
        return Err("tick count");
    }
    Ok((halted, config))
}

#[test]
fn six_state_segment_retains_an_explicit_blank_at_the_halt_boundary() {
    let start = Config {
        state: 4,
        left: vec![],
        right: vec![2],
    };
    let mut config = start.clone();
    assert_eq!(audit_segment(SHORT[0], 1, &mut config), Ok(false));
    assert_eq!(
        config,
        Config {
            state: 5,
            left: vec![],
            right: vec![0, 1]
        }
    );
    let stopped = config.clone();
    assert_eq!(audit_segment(SHORT[1], 1, &mut config), Ok(true));
    assert_eq!(config, stopped);

    let mut extra_blank = Config {
        right: vec![0, 1, 0],
        ..stopped.clone()
    };
    assert_eq!(packed(&extra_blank.right), packed(&stopped.right));
    assert_eq!(
        audit_segment(SHORT[1], 1, &mut extra_blank),
        Err("input configuration")
    );
    assert_eq!(
        audit_segment(SHORT[1], 1, &mut start.clone()),
        Err("input configuration")
    );
    assert_eq!(
        audit_segment(SHORT[0], 1, &mut config),
        Err("input configuration")
    );
    assert_eq!(
        audit_trace(&start, 2, &[(SHORT[0], 1), (SHORT[1], 1)]),
        Ok((true, stopped))
    );
    assert_eq!(audit_trace(&start, 2, &[(SHORT[0], 1)]), Err("tick count"));
    assert_eq!(
        audit_trace(&start, 2, &[(SHORT[0], 1), (SHORT[1], 1), (SHORT[1], 1)]),
        Err("segment after halt")
    );
}

#[test]
fn six_state_segments_respect_the_original_node_limit() {
    let start = Config {
        state: 4,
        left: vec![2, 2, 0, 0, 0, 2, 0, 2, 3, 3, 0, 3, 1, 1, 1, 0],
        right: vec![0, 2, 3, 0, 1, 3, 2, 1],
    };
    let mut config = start.clone();
    for (source, ticks, expected_rows) in [
        (LONG[0], 55, LIMIT),
        (LONG[1], 55, LIMIT),
        (LONG[2], 40, 2986),
    ] {
        let (rows, _) = read_inputs(source, b"", &NAMES.map(str::as_bytes)).unwrap();
        assert_eq!(rows.len(), expected_rows);
        assert_eq!(audit_segment(source, ticks, &mut config), Ok(false));
    }
    assert_eq!(entry(&config), [0, 12, 2801578, 16, 1431663967]);

    let mut excess = LONG[0].to_vec();
    excess.extend_from_slice(b"plus 0 0 0\n");
    assert!(matches!(
        read_inputs(&excess, b"", &NAMES.map(str::as_bytes)),
        Err((false, InputError::Limit))
    ));
    for order in [
        [(LONG[1], 55), (LONG[0], 55), (LONG[2], 40)],
        [(LONG[0], 55), (LONG[2], 40), (LONG[1], 55)],
        [(LONG[0], 55), (LONG[0], 55), (LONG[2], 40)],
    ] {
        assert_eq!(audit_trace(&start, 150, &order), Err("input configuration"));
    }
    assert_eq!(
        audit_trace(&start, 150, &[(LONG[0], 55), (LONG[2], 40)]),
        Err("input configuration")
    );
    assert_eq!(
        audit_trace(&start, 150, &[(LONG[0], 55), (LONG[1], 55)]),
        Err("tick count")
    );
}
