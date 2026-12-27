# Omega64lang

## Bootstrap

Run `sh verify.sh --bootstrap /absolute/new/directory` with Rust 1.100.1.
From the resulting directory use `C/compiler` with the ordinary arguments below,
or `C/compiler --self compiler.o64 next` to regenerate program.rs and program.nodes.
[The build](bootstrap/build.sh) assembles compiler.o64 from twelve .o64 files.
Before the seed runs, `omega64-audit --compiler-source` checks the assembled
source. The Rust seed interprets it once. After A exits and is removed,
B compiles the same source into C, and C into D. Each generation is compiled
in its own directory with only program.rs and Rust 2021. Publication requires
byte equality of the Rust, node tables and executables. B and C are delivered.
The bootstrap receipt records the compiler source digest, seed digest and
rustc version. Builds, bootstrap and [differential tests](tests/oracle/Cargo.toml)
use only local Cargo packages. The tests have their own workspace and lockfile.

[Native lowering](bootstrap/native.o64) compiles postfix functions from
[runtime.o64](bootstrap/runtime.o64) for stack, buffers, quotas, files and
control, and from [machine.o64](bootstrap/machine.o64) for all 33 operations.
[Target bindings](bootstrap/target.o64) supply Rust syntax, scalar and standard
library operations, and one Linux libc call. The compiler uses renameat2 with
RENAME_NOREPLACE to publish a directory without replacing an existing one.
This requires Linux with libc and filesystem support for that operation.
Business Rust needs only the standard library. It recomputes rows from
operands and previous outputs, using the same .o64 word definitions.

Before rustc builds each generation, the auditor compares the emitted
stack, fuel, allocation and handle methods and dispatch through ID 27 with
an [independent model](crates/omega64lang-core/src/procedure_render/binary.rs).
Verus checks operation IDs 0 through 11, including operand order, fuel,
short stacks and division by zero. With two operands, the result matches
`physical_binary` in the replay proof. For ID 12, the model and the real
`buffer_step` agree on the first fault, fuel, heap and returned handle for a
valid frame with matching initial state. A failed push retains the newly
allocated buffer. For IDs 13 through 15 the same state drives length, read
and write. Given enough operands in the frame, mode 3 and no pending table load
(`table == 0`), the proof compares the stack, provenance, fuel, first fault
and heap with `buffer_step`. Given the indexed source and a replay path,
the proof locates each call at the current instruction. For IDs 16 through
18 it compares dispatch with `buffer_step`, including the first invalid
handle, self-concatenation at the original length, the paid prefix on
exhaustion and cumulative charges after truncation. For ID 19 a slice keeps the
new handle and the paid prefix on copy exhaustion. If only the final push
runs out of fuel, the full copy remains in the heap. ID 20 checks the right
handle first and compares the contents even for distinct buffers. ID 21
appends decimal digits in order and keeps the paid prefix on exhaustion.
ID 22 spends one tick on dispatch and one on taking the top word. In a
frame with an operand it preserves all remaining words and their origins.
If fuel runs out on either tick, the stack is unchanged.
Any finite sequence of
successful instructions 12 through 22 uses a single initial state, including
an empty prefix. The result also supplies the input to a final failed step.
ID 23 always stops. With an operand in the frame, the model matches
the word and its origin, the two ticks or earlier exhaustion, invalid
handles, the prefix before a nonbyte and the bytes delivered on success.
The audit checks the generated UTF-8 test, diagnostic and exit text.
Decoding, stderr and process termination rely on the host.
ID 24 checks the data handle first, then the name. The
[save model](crates/omega64lang-core/src/procedure_render/save.rs) checks
the general name grammar separately. Replay agrees on the two bootstrap
names, with two operands, matching queued files and the
remaining part of the original 48 MiB budget. Success establishes valid
indices. Failure classification still assumes a 64-bit target. The 16 MiB per-file limit
precedes duplicate detection. Duplicates spend no bytes. A nonbyte stops
packing after the budget debit and leaves the queue intact. A successful
save queues a snapshot. String conversion, map operations and publication
rely on the host.
For IDs 25 and 26 the audit also compares the generated numeric functions
through the end of `m_eval` with the verified source. The [dispatch proof](crates/omega64lang-core/src/procedure_render/raw.rs)
requires four words in the frame. It matches argument order and the raw
event with `raw_step`. Five ticks can produce an event without pushing a
word. Six allow a push, including a zero result for a valid calculation.
A segment seal failure belongs to replay alone.
ID 27 reads the mode with an empty or nonempty frame. Dispatch and push
each cost one tick. The local rule checks available fuel before stack
capacity. A recorded mode 3 path has at most 16,257 words, so the full
16,384-word boundary is a local case. The audit compares the complete runtime
through the start of the user functions. It covers dispatch, including the
invalid-ID diagnostic, startup, the result check and publication. The dispatch
proof assumes an ID between 0 and 27. The host locates each range in the
generated format, projects fault returns into diagnostics and process exit,
and strips proof text.

The startup model distinguishes four command lines and immediate or deferred
table reads. In self mode it connects a successful read to the initial replay
stack, heap, files and budgets for the same bytes. The return check uses the
stack and files left by the user program. The publication model accounts for
staging retries, the first failed write, commit and cleanup requests using
the supplied host results. It does not guarantee filesystem effects. The
correspondence of user steps, segment checks, decoding, rustc and the host
operations need their own evidence.

The [self-mode proof](crates/omega64lang-core/src/procedure_render/relay.rs)
starts with a successful audit of both files, a source of at most 524288 bytes
and a budget of 500000000 ticks. Given function IDs, instruction positions
and local slots matching each edge of the same replay, it runs the verified
methods on one machine from startup to the publication request. It keeps
the stack, heap, files, fuel and output allowance across calls and returns.
It does not construct the observations, prove every failure path or replace
the host check of the runtime prefix.

For a failed instruction the observations include that final attempt.
At root return or file comparison only the prefix is required. The proof
keeps the effects of arguments already taken. A save
that encounters a non-byte element spends the output allowance for the
data even though it queues no file. This case assumes a 64-bit target
and a recognized bootstrap name when the name and data handles are valid
and at least three ticks remain. Replay also enforces a call limit and
seals segments. A refusal there can leave the generated machine without
a runtime fault. On a zero root return it can request publication with
one file while the receiver checks both files byte for byte.

The same audit checks [eighteen buffer methods](crates/omega64lang-core/src/procedure_render/buffers.rs)
against logical cells, including range and equality checks. In mode 3,
handles 4 and 5 store words. In other modes they store bytes, so a write
above 255 must stop. The read and write contracts require valid handles
and indices. Appending a byte costs one unit and appending a word costs eight.
A stopped copy retains only the successfully appended prefix. Loading the
buffers is a separate obligation.
Shortening a buffer in mode 3 preserves cumulative charges. Other modes refund
only the removed cells at the corresponding byte or word price. The decimal
writer appends digits in order and preserves the paid prefix on exhaustion.
The proof checks the indices for both calls to `shrink_to_fit`. It relies on the
standard library to preserve length and contents on return. Capacity and actual
allocator usage are outside this model.
Packing clears the pending bytes and stops at the first word larger than 255.
The model checks the exact prefix against the original input. The file writer
handles publication separately.

The [independent replayer](bootstrap/audit.rs) checks nodes and user code
against the source, then replays the entire source and checks every output
byte including the runtime. The verified closure checks scalar and mixed
segments against the word relations, using the original operand slots and
segment-local references. For explicit `eval` and `valid` calls the replayer
uses [the verified runtime](crates/omega64lang-core/src/native_proof.rs).
The verified [instruction step](crates/omega64lang-core/src/procedure.rs)
pops the operation number and three arguments in stack order. It calls
`replay_value` on the original three words. An invalid call returns zero
without recording a row or flushing a full segment. For a valid call the
[segment writer](crates/omega64lang-core/src/scalar_closure.rs) checks a
full segment before advancing, keeps references to used operands in the
current segment and passes older values as literals. A failed check retains
the old segment. Each new row records the actual result. `eval` returns
its reference and `valid` returns the literal one. A failed output push
preserves the row. These contracts assume equal node and observation counts
within the segment limit and a clear mixed flag on an empty segment.
The [scalar writer](crates/omega64lang-core/src/scalar_closure/expansion.rs)
reserves the entire expansion before checking the arithmetic domain. Ordinary
operations use one row, wide shifts two, conditions three, equality five and
unsigned comparison eight. A failed seal retains the old segment. A successful
seal still counts if division by zero then prevents the write. The proof binds
each row, operand and reference, the result and the edge count. It preserves
closure given a closed or empty segment and words from literals, earlier
segments or matching rows of the current segment. It also preserves the
validity of existing word sources. For all twelve binary word operations,
[numeric_step](crates/omega64lang-core/src/procedure.rs) takes the actual
two stack operands and pushes the last written row with its original tag.
The operand pops cost three ticks including dispatch. An arithmetic failure
precedes the output tick. If the push fails, the written rows and seal still
count. The host supplies decoded instructions, the stack and frame boundary,
condition callbacks, timing and diagnostics. Timing for a rollover
includes the expansion. Full execution and provenance across calls, I/O,
Rust semantics and rustc remain outside this proof. The research
repository checks business results against independent goals. See the
[module and limit table](README.zh-CN.md#自举) and
[acceptance record](https://github.com/the-omega-institute/omega64lang/issues/21).

### Business translation audit

Build the independent auditor with `cargo build --locked --release --bin omega64-audit`.
Use `target/release/omega64-audit --business SOURCE GOAL PROGRAM.rs TRUSTED_PROGRAM.rs`.
The receiver supplies the original graph, expected observations and a separately
authenticated reference program. Its bytes before the canonical main function
fix the permitted runtime. Never derive that trust decision from the candidate.
The [machine audit](bootstrap/audit/machine.rs) independently parses
the embedded predicates, machine procedures and row wrapper. It checks
the native primitive templates and reconstructs the actual Rust prefix
before comparing that prefix with the Verus module. The parser and
re-encoder remain reviewed Rust. The division proof relates the checked
word operations to all four generated division branches for every u64 input.
The audit checks the complete Rust file, including row indices, original
operand references, lexical form, entry and end. It checks resolved observations
against the word rules, referenced layouts and the Verus-verified division
evaluator. The independently verified closure consumes the receiver's original
rows and observations. The language reader checks the original three slots
and a receiver-owned table of all 33 mnemonics. It reads the source first.
On row 4097 source capacity takes precedence over syntax. Goal syntax takes
precedence over capacity. Both files are limited to 524288 bytes each.
The auditor also reconstructs the runtime from the
[registered Verus module](crates/omega64lang-core/src/native_proof.rs).
A shared edit to the reference and candidate cannot change this second input.
The module retains the emitted code and inserts specifications and proofs.
The only excluded statement prints the result. The auditor checks its spelling
and checks that the proof's rejection guard is the one in the actual row.

For all 33 opcodes and all three u64 arguments, the proof covers
[operand validity](crates/omega64lang-core/src/native_laws.rs), the raw
zero on invalid input and the [local K5 result relation](crates/omega64lang-core/src/native_k5.rs)
on valid input. These specifications are local to the proof. The build and
tests use no external kernel crate.
The K5 relation for resolved operands has no reference flags.
The independent graph check retains the actual flags and original references.
A failed guard reaches the Rust assertion before evaluation. The mathematical
[division relation](crates/omega64lang-core/src/division_proof.rs) distinguishes
positive and ordinary remainders. After closure checking, the receiver
[rechecks the projected graph](crates/omega64lang-core/src/business_graph.rs)
using the emitted arity, guard and evaluation functions. The check accepts
exactly closed graphs, including the reference bits on unused slots, and
reports the first failed row on well-shaped input. Together with successful
entry comparison, this supplies the premises for executing each statement. The production call in
`emit_checked_row` preserves the prefix and returns the unique expected
word. Induction gives equality of the resolved observations. The [body checker](crates/omega64lang-core/src/business_render.rs)
proves that successful comparison binds the entire entry to those statements,
including decimal operands, reference markers and the final byte.
The [input check](crates/omega64lang-core/src/business_input.rs) reads the
original source and goal bytes again. With a fixed mnemonic table, any two
successful checks agree on all nodes and observations, including the difference
between a reference to row zero and a literal zero. Success also binds this
unique pair to the execution proof. The reader proves that every pair in
this byte grammar is readable, and that successful nonempty, equal-length
results satisfy the same grammar. Its first error is determined by the
two byte strings and the table. General compiler acceptance and equivalence
to the historical parser remain open.

The CLI passes the four byte strings to the [verified decision](crates/omega64lang-core/src/business_verdict.rs).
On success the fixed mnemonic table determines one source graph and one goal
sequence. The candidate consists of the selected prefix and the exact canonical
entry. A complete normal trace exists, and every complete normal trace of the
decoded entry agrees with the goals on every row and output.

The converse holds for the production decision on bytes. Given a source and
goal pair in the byte grammar, a closed graph with valid layouts, a reference
with one canonical entry after a nonempty prefix, and the exact prefix plus
the canonical statements for the graph, the checker returns that prefix.
The proof derives the mnemonic syntax from all 33 receiver names. The
compiler still has to produce these bytes on every valid input.

These guarantees apply to the specified statement semantics. File selection, UTF-8 checks,
runtime extraction and binding, and diagnostic formatting remain reviewed
Rust. Output, assertion
handling, rustc and the operating system are external. General compiler
correctness requires additional proofs. See [the verification roadmap](https://github.com/the-omega-institute/omega64lang/issues/27).

## Column proofs

For a program using any of the 33 operations, use
`omega64lang-cli INPUT genesis.mm0 NEW_DIR` with the
[64-bit genesis](https://github.com/the-omega-institute/omega64mm0/blob/2b4d25d80e1f60c864180e64abf5964afb4ea23d/spec/genesis.mm0).
The ordinary entry and `--selectors INPUT genesis.mm0 NEW_DIR` use the same
specification. Both produce
`program.rs`, `program.nodes`, `program.mm0` and `program.mm1`. Compile MM1
with `mm0-rs compile -W -s NEW_DIR/program.mm1 NEW_DIR/program.mmb`.

Each row emits a `_witness` theorem followed by a `_sound` theorem. The stem
`row2op22ref3x0y1z0` encodes row 2, addition, reference mask 3 and raw
slots 0, 1, 0. Both operands refer to earlier rows. A literal and a reference
with equal values must be distinguished by the receiver. Negation keeps the
original operand in the stem and uses zero minus that operand in the columns.
Each board starts at bit zero. Arithmetic rows prove the result and its
carry or borrow. Each incoming flag after the first comes from the previous
column. Bitwise rows use the same board in both theorems. Each bit pair of the
resolved operands selects a `meet`, `union` or `xor` definition. Shift rows
use the same `meet` board in both theorems. The first selector is the
rotated source bit and the second indicates whether that bit lies within
the shift's range. The distance is below 64 and the third slot is a literal
zero. A `plane` column uses `meet` to combine separate masked comparisons
on the low and high three address bits. A `no11` column combines two
adjacency checks. The first checks pairs whose higher bit is 1, 2 or 3,
including the pair crossing the three-bit boundary. The second checks the
pairs whose higher bit is 4 or 5. For `pinch` and `coherence`, the first
input to `meet` is the source bit and the second indicates whether the
position is on or off the matrix diagonal, respectively. For `transpose`,
the output at row `r`, column `c` uses the source bit at row `c`, column `r`
and a constant one. Field rows also use the same board in both theorems.
The two `xor` inputs are `x | (x << 3)` and `y << 3` for `cell`, `x` and
`x >> 3` for `conj`, and
`(x & 0xf000000000000000) | ((x & 0x003fffffffffffff) << 6)` and
`0x8000000000000000 | y` for `zoom`. A `shadow` column uses `meet`
with the source bit first and the bit of `0x0e38e38e38e38e38` second.
The `count` and `shell` columns add the low bit of `w` to the population
count of `w >> 1`. The word `w` is `x` for `count` and `x >> 3` for
`shell`. The `eyes` columns subtract the population count of
`(x | (x >> 1)) & 0x0555555555555555` from 30.
The division rows use `t = x - 1` for `quot` and `rem`, and `t = x` for
`div` and `mod`. Both conventions require `y > 0`. The first also
requires `x > 0`. For each bit `k` from 0 through 63, let `p = t >> k`
and `n = 2 * ((p >> 1) % y) + (p & 1)`. The generator tries `n - y`.
Each quotient column records the final borrow. The quotient bit is one
exactly when there is no borrow. At `k = 0`, subtracting `y` on success
and zero otherwise gives `r = t % y`. The `mod` witness records that
subtraction and `rem` records `r + 1`. The sound board includes every
subtraction triple used in any trial, indexed by the two operand bits
and the incoming borrow. For example, `div 8 6 0` uses all eight triples.
The `times` columns add two partial products modulo `2^64`. They multiply
`x` by the low 32 bits of `y` and by the high 32 bits of `y` in their original
positions, respectively. The `tick` columns add 1 to the Euclidean division
count starting at `(y, x % y)`. The initial divisor is positive. The
sequence in `program.nodes` includes the final zero remainder.
The `crt` columns subtract `(s / 60) * 60` from `s = 40*x + 45*y + 36*z`.
The resolved residues satisfy `x < 3`, `y < 4` and `z < 5`.
The `dot`, `spin` and `mulq` columns add the signed contributions from
the high two lanes of `x` to those from its low two lanes. Each half keeps
the original lane positions and uses the same operation, right operand and
component selector as the source row. The selector is a literal zero for
`dot` and below 4 for `spin` and `mulq`.
The `step` columns add `x` and zero on a miss, or `x - z` and `y` on a
hit. The `hit` columns use `meet` with the sufficiency bit for lanes 0–2
first and the bit for lanes 3–5 second. A miss takes precedence over a
lane addition overflow after the input fields have passed validation.
References keep the source row number in the theorem stem.

The compiler's prefix length check only catches size mismatches. Verify the
actual prefix and MM0B against the independently selected genesis. Check the
entire target against the original graph, including the names, each resolved
reference and the column arguments. A proof alone can validate a different
question. The [migration](https://github.com/the-omega-institute/omega64lang/issues/56)
still tracks full graph verification and bootstrap auditing.

The ordinary, `--selectors` and `--ordered` entries require the 25,993-byte column
genesis. Use the compiler revision recorded by a historical replay when
rebuilding its archived package.

[中文](README.zh-CN.md) · [Example](tests/example.o64) · [Host guide](.chrono-harness/USAGE.md)

`sh verify.sh` installs generation C as `target/release/omega64lang-cli`.
Cargo builds the seed, verifier and tests. Save the linked 64-bit genesis
as `column-genesis.mm0` and run C with a fresh output path.

```sh
target/release/omega64lang-cli tests/example.o64 column-genesis.mm0 target/example
```

Each nonempty line is one mnemonic from the [kernel operation table](https://github.com/the-omega-institute/omega64mm0/blob/2b4d25d80e1f60c864180e64abf5964afb4ea23d/spec/judgments.md#primitive-relations)
and three operands. Use unsigned decimal, 0x hex or $N to refer to a previous
zero-based row. A hash starts a comment. Maximum 4096 instructions and 512 KiB.
The compiler rejects undefined instructions. Generated Rust
preserves references.
Compile program.rs directly with Rust 2021 without a kernel library.
The caller supplies the trusted vocabulary and separate source and goals.
The compiler stages all output files before publishing a fresh output directory.

Use `omega64lang-cli --ordered INPUT genesis.mm0 NEW_DIR` for an ordered
trace. Supply an unsigned decimal initial state on line one and one packed
K0 increment and denominator pair per line thereafter. Every attempted rule
emits hit. Only the first match emits step and restarts the scan. A full
scan of misses ends the trace. Overflow, invalid rules and exhausted bounds
fail. Each part gets two column theorems per row, with the same bytes as
compiling that part as a standalone source. All business modes limit the
whole output to 4096 rows and 48 MiB before writing.

After every 128 successful transitions a fresh part begins, even when it
will contain only the final scan. Each part has `partN.o64` and matching
`.rs`, `.nodes`, `.mm0` and `.mm1` files. References are local and each
part starts with a literal state.
Each trajectory record contains the zero-based part number, global row offset,
row count, global step offset, step count, input state, output state and
continue or halt. Starting at 1152 with rules `0 1024` and `0 1` takes 129
steps with boundary state 1. Verus checks the single guard decision and byte
debit. The receiver must reconstruct sources, goals and index independently
from its own state and ordered rules, including failed guards and termination.

Read program.nodes as whitespace-separated records in output order. The
first twelve fields are zero-based ordinal, one-based source line, operation, result
view, reference bits, three raw operands, three resolved operands and result.
Only `tick` appends one ordinary remainder per step. Start with the two
resolved operands. For each remainder r, check b > 0 and r = a mod b,
then replace (a,b) by (b,r). Require exactly the reported number of steps
and a final zero. For (55,34) the suffix is `21 13 8 5 3 2 1 0`.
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
independent expectations. The [differential tests](tests/oracle/differential.rs)
check row values and the first failure against [individual word operations](crates/omega64lang-core/src/execute.rs).
They also check source and goal syntax against explicit expected cases.
The CLI tests compare those word operations with [replay_value](crates/omega64lang-core/src/business_graph.rs)
and report accepted and rejected calls for each operation. Both sides share K0,
Rust and machine integer semantics.
Verus covers digit accumulation, prefix lookups, selected slot domains,
board provenance through bit operations and bit change masks.
The arithmetic proof covers bounds and selected contracts of the Rust oracle.
It does not establish equivalence of all .o64 and generated operations. Parsing the source lines,
emitting files, compiling Rust and MM1 are outside that proof. Host setup
downloads template tools from pinned releases and checks their digests.
