# Omega64lang

## Bootstrap

Run `sh verify.sh --bootstrap /absolute/new/directory` with Rust 1.100.1.
From the resulting directory use `C/compiler` with the ordinary arguments below,
or `C/compiler --self compiler.o64 next` to regenerate program.rs and program.nodes.
[The build](bootstrap/build.sh) assembles the six .o64 modules, removes the
Rust seed after producing B, uses B to produce C and C to produce D, and
compares generated files, host libraries and executable bytes. The independent
[replayer](bootstrap/audit.rs) checks the correspondence to the source and
submits bounded word computations to the frozen K5 checker. Control, buffers,
I/O, rustc, and the host runtime remain external. The research repository
checks the application results independently. See the [module and limit
table](README.zh-CN.md#自举) and [acceptance record](https://github.com/the-omega-institute/omega64lang/issues/8).

Use `omega64lang-cli --selectors INPUT selectors.mm0 NEW_DIR` for the candidate
MM0 computation profile with a fixed board premise. The same parsed rows
produce program.rs, native evidence, source map, MM0 and MM1. Compile program.rs
with rustc and MM1 with mm0-rs compile -W -s. Use the [pinned kernel's tables](https://github.com/the-omega-institute/omega64mm0/blob/beb259655fe3ecd7259184fc938723ee43d8bd7c/spec/selectors.mm0).
Step and hit share the six-lane borrow guard in the MM0 definitions.
The compiler skips zero literal lanes and shortens borrow chains when the
incoming borrow equals the subtrahend bit. References keep the original wires.
All 33 operations support ground conversions. Referenced masks and shift distances
have explicit link theorems. Arithmetic witnesses check the result digit and carry
or borrow in the same MM0 column. MM0 and MM1 are capped at
16 MiB each. Keep the original native closed checks for independent acceptance.

When the left input of plus or minus refers to another plus or minus
and the right input is literal, the compiler emits intermediate MM1
conversions. This keeps the MM0 statements unchanged. The two-row
MAX + 1 followed by subtraction of 1 takes 2,892,499 bytes of MM1.
Check resource limits separately for longer chains.

[中文](README.zh-CN.md) · [Example](tests/example.o64) · [Host guide](.chrono-harness/USAGE.md)

Build with `sh verify.sh` and run the compiler with a fresh output path.

```sh
target/release/omega64lang-cli tests/example.o64 ../omega64mm0/spec/genesis.mm0 target/example
```

Each nonempty line is one mnemonic from the [kernel](https://github.com/the-omega-institute/omega64mm0)
and three operands. Use unsigned decimal, 0x hex or $N to refer to a previous
zero-based row. A hash starts a comment. Maximum 4096 instructions and 512 KiB.
The pinned native evaluator rejects undefined instructions. Generated Rust
preserves references and embeds [independent arithmetic](crates/omega64lang-core/src/execute.rs).
Compile program.rs directly with Rust 2021 without a kernel library. The K1 certificate retains
original ordinals and literal slots. MM0 and MM1 express conditional conversions.
The caller supplies the trusted vocabulary and separate source and goals.
The compiler stages all five files before publishing a fresh output directory.

Use `omega64lang-cli --ordered INPUT genesis.mm0 NEW_DIR` for an ordered
trace. Supply an unsigned decimal initial state on line one and one packed
K0 increment and denominator pair per line thereafter. Every attempted rule
emits hit. Only the first match emits step and restarts the scan. A full
scan of misses ends the trace. Overflow, invalid rules and exhausted bounds
fail. Both modes limit the whole output to 4096 rows and 48 MiB before writing.

After every 128 successful transitions a fresh part begins, even when it
will contain only the final scan. Each part has partN.o64 and five matching
outputs. References are local and each part starts with a literal state.
Each trajectory record contains the zero-based part number, global row offset,
row count, global step offset, step count, input state, output state and
continue or halt. Starting at 1152 with rules `0 1024` and `0 1` takes 129
steps with boundary state 1. Verus checks the single guard decision and byte
debit. The receiver must reconstruct sources, goals and index independently
from its own state and ordered rules, including failed guards and termination.

Read program.nodes as whitespace-separated records in output order. The
columns are zero-based ordinal, one-based source line, operation, result
view, reference bits, three raw operands, three resolved operands and result.
Bits 0 to 2 mark the corresponding raw slots as earlier ordinals. A cell
address (cell6) and a board bit are distinct. Matrix operations use matrix64
in row-major order. A plane or no11 produces a board64 predicate. Count
accepts either board and meet requires matching layouts. Masks and shifts
retain a board's view. Other bitwise results are plain words. Two references
in and, or or xor must have the same layout. A literal uses the slot's view.
The shift amount must be a word in 0..63. Signed components and boolean flags
can feed modular arithmetic. Slot and exponent words retain separate views.

Reordering a row-major address into Morton order moves low-to-high bits to
positions [0,2,4,1,3,5]. The inverse uses [0,3,1,4,2,5]. The compiler tests
perform both permutations explicitly with masks, shifts and unions for all
64 addresses. A cell stores G in its low three bits and G XOR P above them.
Decode these fields first to preserve the original matrix coordinates.

[Science replay](https://github.com/the-omega-institute/omega64mmX) supplies
independent expectations. The reference and emitted program share the K0
contract, source graph, Rust toolchain and machine integer operations. The
reference uses packed lanes and explicit Hamilton formulas. Generated code
checks lanes separately and multiplies quaternion basis vectors. The tests
report accepted and rejected calls for each operation.
Verus covers digit accumulation, prefix lookups, selected slot domains,
board provenance through bit operations and bit change masks.
The arithmetic proof covers bounds and selected result contracts. Full equivalence
of the two implementations remains outside it. Parsing the source lines,
emitting files, compiling Rust and MM1 are outside that proof. Host setup
uses the omegamm0 35e5fed template with digest checked tool downloads.
