# Omega64lang

[中文](README.zh-CN.md) · [Example](tests/example.o64) · [Host guide](.chrono-harness/USAGE.md)

Build with `sh verify.sh` and run the compiler with a fresh output path.

```sh
target/release/omega64lang-cli tests/example.o64 ../omega64mm0/spec/genesis.mm0 target/example
```

Each nonempty line is one mnemonic from the [kernel](https://github.com/the-omega-institute/omega64mm0)
and three operands. Use unsigned decimal, 0x hex or $N to refer to a previous
zero-based row. A hash starts a comment. Maximum 4096 instructions and 512 KiB.
The pinned native evaluator rejects undefined instructions. Generated Rust
preserves references and calls that same library. The K1 certificate retains
original ordinals and literal slots. MM0 and MM1 express conditional conversions.
The caller supplies the trusted vocabulary and separate source and goals.
The compiler stages all five files before publishing a fresh output directory.

Read program.nodes as whitespace-separated records in output order. The
columns are zero-based ordinal, one-based source line, operation, result
view, reference bits, three raw operands, three resolved operands and result.
Bits 0 to 2 mark the corresponding raw slots as earlier ordinals. A cell
address and a board bit are distinct. Layout conversions are external.

[Science replay](https://github.com/the-omega-institute/omega64mmX) supplies
independent expectations. A shared evaluator cannot establish its own correctness.
Verus covers digit accumulation, prefix lookups, selected slot domains and bit change masks. Parsing the source lines,
emitting files, compiling Rust and MM1 are outside that proof. Host setup
uses the omegamm0 35e5fed template with digest checked tool downloads.
