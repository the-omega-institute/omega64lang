//! Ordinary, selector and ordered compiles on the mode-aware heap. The
//! production main runs from the state that runtime.o64 launch hands over.

use super::*;
use omega64lang_core::procedure::buffer_step;
use crate::meter::COMPILER;
use crate::source;
use omega64lang_core::mode_heap::{launch_heap, ModeFault, ModeHeap, MEMORY};
use omega64lang_core::procedure::{dispatch, numeric_step, raw_step, NumericFault};
use omega64lang_core::scalar_closure::{empty_segment, ReplaySegment, SealFault};

const GENESIS_BYTES: usize = 25993;
const OUTPUT_BUDGET: usize = 50331648;

/// A ReplayHeap that repeats each buffer instruction of the metered run.
/// It keeps its own total and never learns about refunds.
struct Shadow {
    heap: ReplayHeap,
    /// Buffer instructions between two restarts. None never restarts.
    every: Option<usize>,
    steps: usize,
    restarts: usize,
    /// Largest total any segment reached.
    total: usize,
}

impl Shadow {
    /// The same contents with a total equal to the live size, built from
    /// ordinary heap operations. The proof calls this heap rebased.
    fn restart(from: &ModeHeap) -> ReplayHeap {
        let mut heap = empty_replay_heap();
        for (i, cells) in from.buffers().iter().enumerate().skip(1) {
            assert_eq!(heap.allocate(&[]).unwrap(), i);
            for &cell in cells { assert!(heap.push(i, cell)); }
        }
        let (live, peak, used) = heap.counters();
        assert_eq!((peak, used), (live, live));
        assert_eq!(live, from.counters().0);
        heap
    }

    fn before(&mut self, from: &ModeHeap) {
        if self.every.is_some_and(|n| self.steps % n == 0) {
            assert!(self.heap.buffers() == from.buffers());
            self.heap = Self::restart(from);
            self.restarts += 1;
        }
        self.steps += 1;
    }

    /// Hold the metered result against the proved rule for this step.
    fn after(&mut self, kind: Kind, bytes: &[u8], args: &[Word], metered: Option<Word>,
        now: &ModeHeap) -> Result<()> {
        let mut stack = args.to_vec();
        let mut fuel = 8;
        buffer_step(kind, bytes, &mut self.heap, &mut stack, 0, &mut fuel).unwrap()
            .map_err(|e| data_error(e, buffer_error))?;
        assert_eq!(stack.pop(), metered);
        assert_eq!(self.heap.buffers().len(), now.buffers().len());
        // Compare the end that this instruction wrote. restart checks the rest.
        let touched = match kind {
            Kind::Op(15..=18 | 21) => args[0].value as usize,
            _ => now.buffers().len() - 1,
        };
        let (mine, theirs) = (&self.heap.buffers()[touched], &now.buffers()[touched]);
        assert_eq!(mine.len(), theirs.len());
        let tail = mine.len().saturating_sub(32);
        assert_eq!(mine[tail..], theirs[tail..]);
        let (live, _, used) = self.heap.counters();
        assert_eq!(live, now.counters().0);
        assert!(now.counters().2 <= 8 * used);
        self.total = self.total.max(used);
        Ok(())
    }
}

struct Business<'a> {
    functions: &'a [Function],
    bytes: &'a [u8],
    mode: u64,
    heap: ModeHeap,
    // Selector mode reads its table when handle 2 is first used.
    unread: Option<&'a [u8]>,
    files: BTreeMap<String, Vec<u8>>,
    budget: usize,
    fuel: usize,
    segment: ReplaySegment,
    peak: usize,
    shadow: Option<Shadow>,
}

impl<'a> Business<'a> {
    fn launch(functions: &'a [Function], bytes: &'a [u8], mode: u64, source: &[u8], table: &'a [u8]) -> Self {
        let mut heap = launch_heap(mode);
        assert!(heap.load(1, source));
        if matches!(mode, 0 | 2) { assert!(heap.load(2, table)); }
        let peak = heap.counters().2;
        Business {
            functions, bytes, mode, heap, unread: (mode == 1).then_some(table), files: BTreeMap::new(),
            budget: OUTPUT_BUDGET, fuel: TICK_LIMIT - 3, segment: empty_segment(), peak, shadow: None,
        }
    }

    fn main(&mut self) -> Result<()> {
        omega64lang_core::procedure::check_program(self.functions, &PRIMITIVES).unwrap();
        let mut stack = Vec::new();
        self.function(self.functions.len() - 1, &mut [Word::default(); 64], ROOT_FRAME, &mut stack)?;
        assert_eq!(stack.len(), 1);
        if stack[0].value != 0 || self.files.is_empty() { return Err("invalid program result".into()); }
        Ok(())
    }

    fn function(&mut self, id: usize, slots: &mut [Word; 64], mut frame: ReplayFrame, stack: &mut Vec<Word>) -> Result<()> {
        let functions = self.functions;
        let function = &functions[id];
        loop {
            let instruction = &function.code[frame.pc];
            assert!(stack_matches(stack.len() - frame.base, instruction.depth));
            match instruction.kind {
                Kind::Call(callee) => {
                    let mut inner = [Word::default(); 64];
                    let child = enter_function(functions, id, callee, frame, stack, &mut inner, &mut self.fuel)
                        .unwrap().map_err(|fault| format!("{fault:?}"))?;
                    self.function(callee, &mut inner, child, stack)?;
                }
                kind @ (Kind::Local(_) | Kind::Text { .. } | Kind::Op(_)) =>
                    self.step(kind, frame.base, &mut slots[..function.slots], stack)
                        .map_err(|e| format!("fn {id}, source byte {}: {e}", instruction.pos))?,
                _ => {}
            }
            match dispatch(stack, &mut frame, function.code.len(), &mut self.fuel, instruction.kind,
                &mut self.segment).0.map_err(sealed)?
            {
                ReplayProgress::Moved => {}
                ReplayProgress::Returned => return Ok(()),
                ReplayProgress::Fuel => return Err("tick limit exceeded".into()),
                _ => panic!("checked programs only move or return"),
            }
            assert!(stack.len() - frame.base <= VALUE_LIMIT);
        }
    }

    fn step(&mut self, kind: Kind, base: usize, slots: &mut [Word], stack: &mut Vec<Word>) -> Result<()> {
        let mut fuel = self.fuel;
        let result = if let Some((out, _)) = numeric_step(kind, &mut self.segment, stack, base, &mut fuel) {
            out.map_err(|e| data_error(e, |f| match f {
                NumericFault::Seal(f) => sealed(f),
                f => format!("{f:?}"),
            }))
        } else if let Some((out, _)) = raw_step(kind, &mut self.segment, stack, base, &mut fuel) {
            out.map_err(|e| data_error(e, sealed))
        } else {
            data_step(kind, &PRIMITIVES, self.heap.buffers().len(), stack, slots, base, &mut fuel,
                |args, count| self.host(kind, &args[..count])).map_err(|e| data_error(e, |e| e))
        };
        self.fuel = fuel;
        result
    }

    fn host(&mut self, kind: Kind, args: &[Word]) -> Result<Option<Word>> {
        let handles = match kind {
            Kind::Op(17 | 20 | 24) => args,
            Kind::Op(13..=16 | 18 | 19 | 21 | 23) => &args[..1],
            _ => &[],
        };
        if handles.iter().any(|word| word.value == 2) {
            if let Some(table) = self.unread.take() {
                if !self.heap.load(2, table) { return Err(mode_error(MEMORY)); }
            }
        }
        match kind {
            Kind::Op(22) => Ok(None),
            Kind::Op(23) => Err(format!("fail: {}", String::from_utf8(self.contents(args[0].value)?).unwrap())),
            Kind::Op(24) => {
                let name = String::from_utf8(self.contents(args[0].value)?).unwrap();
                let data = self.contents(args[1].value)?;
                self.budget = charge(self.budget, data.len()).ok_or("output exceeds 48 MiB")?;
                assert!(self.files.insert(name, data).is_none(), "duplicate output");
                Ok(None)
            }
            Kind::Op(27) => Ok(Some(literal(self.mode))),
            _ => {
                if let Some(shadow) = &mut self.shadow { shadow.before(&self.heap); }
                let out = self.heap.apply(kind, self.bytes, args).map_err(mode_error);
                self.peak = self.peak.max(self.heap.counters().2);
                if let (Some(shadow), Ok(word)) = (&mut self.shadow, &out) {
                    shadow.after(kind, self.bytes, args, *word, &self.heap)?;
                }
                out
            }
        }
    }

    fn contents(&self, handle: u64) -> Result<Vec<u8>> {
        assert!(valid_handle(index(handle)?, self.heap.buffers().len()));
        self.heap.buffers()[handle as usize].iter()
            .map(|&cell| u8::try_from(cell).map_err(|_| "invalid byte".into())).collect()
    }
}

fn sealed(fault: SealFault) -> String { format!("{fault:?}") }

/// The words that runtime.o64 prints.
fn mode_error(fault: ModeFault) -> String {
    match fault {
        MEMORY => "memory limit".into(),
        ModeFault::Byte => "invalid byte".into(),
        ModeFault::Source => "byte stream requires a byte destination".into(),
        ModeFault::Buffer(fault) => buffer_error(fault),
    }
}

/// The same main on ReplayHeap, which never refunds. An ordinary compile
/// has generated everything once the host refuses the first MM0 name.
fn word_cells(source: &str) -> (Result<()>, usize) {
    let functions = source::parse(COMPILER.as_bytes()).unwrap();
    let mut vm = Interpreter {
        functions: &functions, bytes: COMPILER.as_bytes(), heap: empty_replay_heap(),
        files: ReplayOutputs { rust: None, nodes: None }, fuel: TICK_LIMIT - 3, trace: Trace::new(), stats: Stats::default(),
    };
    vm.stats.host_mode = Some(0);
    vm.allocate(source.as_bytes()).unwrap();
    vm.allocate(&[b' '; GENESIS_BYTES]).unwrap();
    for _ in 3..=5 { vm.allocate(&[]).unwrap(); }
    let out = vm.function(functions.len() - 1, &mut [Word::default(); 64], ROOT_FRAME, &mut vec![]);
    (out, vm.heap.counters().2)
}

/// ReplayHeap applies the self-mode rule in every mode and runs out below
/// the declared 4,096 rows. The metered heap has to accept all of them.
fn accepts_every_row(row: &str) {
    let source = row.repeat(4096);
    let (out, used) = word_cells(&source);
    assert!(out.unwrap_err().ends_with("buffer cell limit exceeded"));
    assert_eq!(used, 32_000_000);

    let functions = source::parse(COMPILER.as_bytes()).unwrap();
    let mut vm = Business::launch(&functions, COMPILER.as_bytes(), 0, source.as_bytes(), &[b' '; GENESIS_BYTES]);
    vm.main().unwrap();
    assert_eq!(vm.files.keys().collect::<Vec<_>>(), ["program.mm0", "program.mm1", "program.nodes", "program.rs"]);
    eprintln!("peak debit {} bytes, live cells, peak cells and final debit {:?}", vm.peak, vm.heap.counters());
}

#[test]
fn ordinary_mode_accepts_4096_wide_sums() {
    accepts_every_row("plus 18446744073709551615 18446744073709551615 0\n");
}

#[test]
fn ordinary_mode_accepts_4096_borrows() {
    accepts_every_row("minus 0 1 0\n");
}

#[test]
fn ordinary_mode_accepts_4096_cells() {
    accepts_every_row("cell 3 5 0\n");
}

#[test]
fn ordinary_mode_heap_reaches_the_original_parse_allocation() {
    use omega64lang_core::control::Local;
    let src = b"plus 1 0 0\ntimes $0 2 0\n";
    let table = [b' '; GENESIS_BYTES];
    let bytes = COMPILER.as_bytes();
    let functions = source::parse(bytes).unwrap();
    let parse = functions.iter().position(|f| bytes[f.pos..].starts_with(b"fn parse ")).unwrap();
    assert_eq!(functions[parse].code[0].kind, Kind::Op(12));
    assert_eq!(functions[parse].code[1].kind, Kind::Local(Local::Set(2)));
    for (fuel, handles, stopped_at, stack) in [
        (197, 42, 0, vec![]),
        (198, 43, 0, vec![]),
        (199, 43, 1, vec![literal(42)]),
    ] {
        let mut vm = Business::launch(&functions, bytes, 0, src, &table);
        vm.fuel = fuel;
        let mut observed = Vec::new();
        let mut slots = [Word::default(); 64];
        let err = vm.function(functions.len() - 1, &mut slots, ROOT_FRAME, &mut observed).unwrap_err();
        assert_eq!(observed, stack);
        assert_eq!(vm.fuel, 0);
        assert_eq!(vm.heap.buffers().len(), handles);
        assert_eq!(vm.contents(1).unwrap(), src);
        assert_eq!(vm.contents(2).unwrap(), table);
        assert_eq!(vm.contents(6).unwrap(), b"program");
        let names = &vm.heap.buffers()[7];
        assert_eq!(names.len(), omega64lang_core::business_input::NAMES.len());
        for (&handle, expected) in names.iter().zip(omega64lang_core::business_input::NAMES) {
            assert_eq!(vm.contents(handle).unwrap(), expected.as_bytes());
        }
        if handles == 43 { assert!(vm.heap.buffers()[42].is_empty()); }
        assert!(vm.files.is_empty());
        assert!(err.starts_with(&format!("fn {parse}, source byte {}: ", functions[parse].code[stopped_at].pos)), "{err}");
    }
}

/// 3,099 rows are the first that one unbroken ReplayHeap cannot carry.
/// Restarting its total at the live size carries all of them, step for step
/// with the metered heap. The native compiler accepts this source too.
#[test]
fn restarting_the_total_carries_the_rows_that_one_total_cannot() {
    let functions = source::parse(COMPILER.as_bytes()).unwrap();
    let source = "plus 18446744073709551615 18446744073709551615 0\n".repeat(3099);
    let run = |every| {
        let mut vm = Business::launch(&functions, COMPILER.as_bytes(), 0, source.as_bytes(), &[b' '; GENESIS_BYTES]);
        vm.shadow = Some(Shadow { heap: Shadow::restart(&vm.heap), every, steps: 0, restarts: 0, total: 0 });
        let out = vm.main();
        (out, vm)
    };
    let (out, _) = run(None);
    assert!(out.unwrap_err().ends_with("buffer cell limit exceeded"));

    let (out, vm) = run(Some(1_000_000));
    out.unwrap();
    assert_eq!(vm.files.len(), 4);
    let shadow = vm.shadow.unwrap();
    assert!(shadow.heap.buffers() == vm.heap.buffers());
    assert!(shadow.restarts > 1 && shadow.total < 32_000_000);
    eprintln!("{} steps, {} restarts, largest total {}", shadow.steps, shadow.restarts, shadow.total);
}

/// In self mode the heap must repeat production replay, cell for cell.
#[test]
fn self_mode_repeats_the_production_counters() {
    let functions = source::parse(COMPILER.as_bytes()).unwrap();
    let run = replay(&functions, COMPILER.as_bytes(), TICK_LIMIT).unwrap();
    let mut vm = Business::launch(&functions, COMPILER.as_bytes(), 3, COMPILER.as_bytes(), b"");
    vm.main().unwrap();
    assert_eq!(vm.files.len(), 2);
    assert_eq!(vm.files["program.rs"].as_slice(), run.files.rust.as_deref().unwrap());
    assert_eq!(vm.files["program.nodes"].as_slice(), run.files.nodes.as_deref().unwrap());
    let (_, peak, debit) = vm.heap.counters();
    assert_eq!((peak, debit), (run.stats.peak_cells, 8 * run.stats.charged_cells));
    assert_eq!(vm.heap.buffers().len() - 1, run.stats.buffers);
    assert_eq!(TICK_LIMIT - vm.fuel, run.stats.ticks);
}

/// No declared source reaches 256 MB, so this program does. 1,230 copies of
/// the table leave about 20 kB, then each input byte runs one row.
const PROBE: &str = "
fn main | src table family i k work name :
  1 >src 2 >table buf >work `out` >name
  src 0 get >family
  loop
    k 1230 eq if break end
    table 0 table len slice drop k 1 plus >k
  end
  1 >i
  loop
    i src len eq if break end
    family 97 eq if 4 7 push end
    family 98 eq if work 1000 push end
    family 99 eq if 4 7 push 4 8 push 4 4 len 1 minus cut end
    family 100 eq if work i push work i push work work len 1 minus cut end
    family 101 eq if work i num work 1 cut 4 `ab` cat 4 4 len 1 minus cut end
    i 1 plus >i
  end
  name src save 0
;
";

/// The row counts are those of the native program built from PROBE by the
/// bootstrapped compiler. It prints the same words at the same row.
#[test]
fn memory_limit_falls_on_the_native_row() {
    let functions = source::parse(PROBE.as_bytes()).unwrap();
    let table = [b' '; GENESIS_BYTES];
    for (mode, family, last) in [
        (0, "a", 2322), (0, "b", 1306), (0, "c", 2322), (0, "d", 1306), (0, "e", 835),
        (1, "e", 835), (2, "e", 835),
    ] {
        for (rows, expected) in [(last, Ok(())), (last + 1, Err("memory limit"))] {
            let source = format!("{family}{}", ".".repeat(rows));
            let mut vm = Business::launch(&functions, PROBE.as_bytes(), mode, source.as_bytes(), &table);
            let out = vm.main();
            let reason = out.as_ref().map(|_| ()).map_err(|e| e.rsplit(": ").next().unwrap());
            assert_eq!(reason, expected, "mode {mode}, family {family}, {rows} rows");
        }
    }
}

fn runtime_program() -> String {
    let words = source::runtime_words(include_bytes!("../runtime.o64"));
    let mut program = String::from("
        fn set_memory x | : 1 0 x put 0 ;
        fn vec_len h | : h 2 plus len ;
        fn vec_get h i | : h 2 plus i get ;
        fn vec_put h i x | : h 2 plus i x put 0 ;
        fn vec_push h x | : h 2 plus x push 0 ;
        fn vec_cut h n | : h 2 plus n cut 0 ;
        fn vec_shrink h | : 0 ;
        fn byte_len k | : k 9 plus len ;
        fn byte_get k i | : k 9 plus i get ;
        fn byte_put k i x | : k 9 plus i x put 0 ;
        fn byte_push k x | : k 9 plus x push 0 ;
        fn byte_cut k n | : k 9 plus n cut 0 ;
        fn byte_shrink k | : 0 ;
    ");
    let mut found = 0;
    for body in words.split_inclusive(|word| *word == ";") {
        if !matches!(body[1], "charge" | "stream_slot" | "stream" | "size" | "raw" | "replace" | "append"
            | "copy" | "cut_data" | "refund_cut" | "shorten" | "decimal_scale" | "decimal_digits" | "decimal")
        { continue; }
        found += 1;
        for &word in body {
            program.push_str(match word {
                "memory" => "1 0 get",
                "read_mode" => "1 1 get",
                // A native local, but a primitive in the replay language.
                "mode" => "kind",
                "exit_error" => "fail",
                _ => word,
            });
            if matches!(word, "set_memory" | "vec_put" | "vec_push" | "vec_cut" | "vec_shrink"
                | "byte_put" | "byte_push" | "byte_cut" | "byte_shrink") { program.push_str(" drop"); }
            program.push(' ');
        }
    }
    assert_eq!(found, 14);
    // The guard and the copy of operation 17 sit between its operand pops.
    let cat: Vec<_> = "b stream a stream 0 eq meet if".split(' ')
        .chain(["`byte stream requires a byte destination`"])
        .chain("exit_error end a b 0 b size copy drop".split(' ')).collect();
    assert!(words.windows(cat.len()).any(|w| w == cat));
    program.push_str("fn join a b | : ");
    program.push_str(&cat.join(" ").replace("exit_error", "fail"));
    program.push_str(" 0 ; fn main | : 0 ;");
    program
}

/// Run runtime.o64's own accounting functions next to the heap, on both
/// sides of the memory limit. Only the target words are replaced.
#[test]
fn accounting_functions_of_the_runtime_agree_with_the_heap() {
    let program = runtime_program();
    let functions = source::parse(program.as_bytes()).unwrap();
    let id = |name: &str| functions.iter()
        .position(|f| program[f.pos..].starts_with(&format!("fn {name} "))).unwrap();
    let [push, cut, join, decimal, put, debit] =
        ["append", "shorten", "join", "decimal", "replace", "charge"].map(id);
    let mut seen = BTreeMap::<(u64, String), usize>::new();
    for mode in 0..4 {
        let mut heap = launch_heap(mode);
        // Mode 3 keeps the charge of cells that are gone again.
        let filler = vec![0; omega64lang_core::buffer_rules::MEMORY_BYTES / 8 - 24];
        assert!(heap.load(1, &filler));
        drop(filler);
        if mode == 3 {
            assert!(heap.cut(1, 0));
            for _ in 4..6 { heap.apply(Kind::Op(12), b"", &[]).unwrap(); }
        }
        heap.apply(Kind::Op(12), b"", &[]).unwrap();
        let mut vm = Interpreter {
            functions: &functions, bytes: program.as_bytes(), heap: empty_replay_heap(),
            files: ReplayOutputs { rust: None, nodes: None }, fuel: TICK_LIMIT, trace: Trace::new(), stats: Stats::default(),
        };
        for _ in 0..10 { vm.allocate(&[]).unwrap(); }
        let free = |heap: &ModeHeap| (omega64lang_core::buffer_rules::MEMORY_BYTES - heap.counters().2) as u64;
        assert!(vm.heap.push(1, free(&heap)) && vm.heap.push(1, mode));
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut draw = |n: u64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) % n
        };
        for round in 0..20_000 {
            let a = 3 + draw(4);
            let b = 3 + draw(4);
            let len = heap.buffers()[a as usize].len() as u64;
            let (kind, function, args, call) = match draw(12) {
                0..=3 => { let x = draw(300); (Kind::Op(16), push, vec![a, x], vec![a, x]) }
                4..=6 => { let n = draw(len + 2); (Kind::Op(18), cut, vec![a, n], vec![a, n]) }
                7 | 8 => (Kind::Op(17), join, vec![a, b], vec![a, b]),
                9 => { let x = [0, 9, 10, 255, 256, u64::MAX][draw(6) as usize]; (Kind::Op(21), decimal, vec![a, x], vec![a, x]) }
                10 if len > 0 => { let (i, x) = (draw(len), draw(300)); (Kind::Op(15), put, vec![a, i, x], vec![a, i, x]) }
                _ => {
                    // A literal pays before it opens a handle.
                    if mode == 3 && round % 97 != 0 { continue; }
                    let n = 1 + draw(3);
                    (Kind::Text { start: 0, end: n as usize }, debit, vec![], vec![8 * n])
                }
            };
            let args: Vec<_> = args.into_iter().map(literal).collect();
            let model = heap.apply(kind, program.as_bytes(), &args).map(|_| ()).map_err(mode_error);
            let mut stack: Vec<_> = call.into_iter().map(literal).collect();
            let real = vm.call(functions.len() - 1, function, ROOT_FRAME, &mut stack, |e| e)
                .map_err(|e| e.rsplit(": ").next().unwrap().to_string());
            let real = real.map_err(|e| if e == "invalid cut" { "cut extends buffer".into() } else { e });
            assert_eq!(model, real, "mode {mode}, round {round}, {kind:?}");
            assert_eq!(free(&heap), vm.heap.buffers()[1][0], "mode {mode}, round {round}, {kind:?}");
            for h in 3..7 {
                let real = if mode != 3 && (h == 4 || h == 5) { h + 5 } else { h + 2 };
                assert_eq!(heap.buffers()[h], vm.heap.buffers()[real], "mode {mode}, round {round}, handle {h}");
            }
            *seen.entry((mode, model.err().unwrap_or_default())).or_default() += 1;
        }
    }
    eprintln!("{seen:?}");
}
