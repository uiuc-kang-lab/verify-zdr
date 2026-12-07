# Machine proofs for the actual service's arithmetic leaves

This track checks the retained production arithmetic functions inside a freshly
built Linux ARM64 `nitro-service`, using the optional `machine-assurance` feature.
It adds Verus proofs of instruction decoding, bounded execution, frame
properties and correspondence to the real source arithmetic specifications.
**It is not a proof of the complete service executable.** The generated coverage
ledger lists all remaining function symbols and the uncovered byte count.

The normal service build keeps arithmetic inlined. The assurance feature applies
`inline(never)` to ten existing arithmetic functions, with no change to their
bodies or contracts. Eight currently survive linking: add, subtract, multiply,
divide, negate, less-than, float-to-i32 and i32-to-float. Unused less-or-equal and
equality functions are removed by the linker; the checker also handles them if
a later service uses them. These are the functions called by the feature build's
inference code, rather than extra demonstration wrappers linked into a binary.
The rest of inference, including the exponential routine and callers, remains
outside this leaf certificate.

The 2026-11-27 development-gate snapshot certified **68 of 611,096 executable
bytes**, with **1,710 function symbols uncovered**, in this feature build. Its
default optimized service had zero certified bytes in this track. These numbers
belong to that receipt's source/artifact snapshot; a later build must produce its
own coverage ledger. Passing standalone ChaCha20-Poly1305 or X25519 proofs in the
[reuse track](../crypto-reuse/README.md) does not add bytes to this service ledger.

## Reproduce

```sh
source scripts/env.sh
python3 proof/machine/check.py --output target/service-machine
```

The command requires the pinned Rust 1.100.0, Verus and Z3 distributions and the
installed `aarch64-unknown-linux-musl` target. It freshly builds the real service
offline with the pinned `rust-lld`, retaining the analyzed ELF. It does not run
Linux or Nitro. The output includes:

* `service.rs`: generated goals with exact function instruction words and
  addresses, importing the actual `native_float` specifications;
* Verus logs, independent SMT floating-point queries and solver results;
* eleven semantic mutation checks and two malformed-loader-image checks;
* `coverage.json`: certified bytes, all executable segment sizes and every
  uncovered function symbol;
* `report.json`: source, binary, tool, proof and query hashes, explicit premises
  and the `machine-assurance` build profile.

`--check-default-build` also freshly cross-builds the normal optimized service.
Its report records **zero certified arithmetic bytes for that default binary**.
The separate [native-wipe checker](../native-wipe/README.md) certifies its selected
cleanup helper and Noise adapter when that checker's fresh replay passes. Its
entry-to-return HMAC theorem covers both 64-byte pads under explicit native
hash domain, return and frame premises. Production discharge of the premises
remains open. The native-wipe replay has its own ELF and receipt.
`--artifact PATH` can inspect an existing assurance ELF, but that mode records
that the binary was not freshly bound to the current source snapshot. Release
checks must use the default fresh-build mode. `--require-whole-program` exits
unsuccessfully because complete executable assurance is not available; a scoped
leaf proof cannot silently satisfy that stronger request. A failed check deletes
the prior passing `report.json` before starting.

## What the machine proof establishes

[`aarch64.rs`](aarch64.rs) specifies an explicit A64 scalar subset. It proves that
every accepted word reconstructs exactly from an independent opcode/operand
constructor grammar, and that every valid member of that grammar is accepted
with its original operands. The latter prevents a decoder that rejects every
input from passing soundness vacuously. Unknown instructions, unsupported
conditions, early returns and missing returns are rejected.

The state includes scalar result values, full 64-bit integer registers, condition
flags, program counter, stack pointer, abstract data memory and instruction-fetch
addresses. For successful bounded execution, the checked frame theorem proves:

* data memory and the stack pointer are unchanged;
* scalar registers 8–31 and integer registers 8–30 are unchanged;
* the original link register determines the return program counter;
* exactly one instruction is fetched at each consecutive program address;
* execution returns at the final instruction and cannot fall off the program.

A further theorem connects the fetch trace to an instruction-memory map holding
the supplied words. Loading those words at the measured ELF addresses remains
an OS/loader premise. This is an abstract data-memory frame theorem for these
register-only instructions, not a proof about caches, physical memory or all
stores in the service.

Each generated leaf theorem states existence of successful execution, the
corresponding source result, and its frame/return conditions. Its result
specification imports [`src/native_float.rs`](../../src/native_float.rs), rather
than retyping a separate SMT expression. The comparison bridge is proved with
Verus's floating-point solver, including unordered NaNs and signed zeros. A
second check still uses the original Python/SMT lifter to compare the same
binary words independently. The Verus result does not rely on that Python
lifter being correct.

The Verus model projects FP values through the source's canonical-NaN quotient.
It does not preserve NaN payload/sign, FPSR, upper SIMD register bits, timing or
microarchitectural observations. The model's interpretation of A64 opcodes as
IEEE operations remains an explicit architecture premise. We have not imported
Arm's ASL/Sail formal semantics or proved that this model refines that semantics.
The existing, reviewed Rust bit-conversion library contracts are imported; no
new `assume`, `external_body` or native-semantics axiom is introduced here.

Semantic regressions change decoded operand fields, reject a valid opcode,
write a callee-saved register, alter data memory or the stack pointer, return
through the wrong register, and omit an instruction fetch. Four additional
mutations change actual selected machine operations, operands or conditions;
they must fail the source theorem and have an independent SMT counterexample.
Tool failures, parser errors and timeouts do not count as semantic rejections.

## Runtime floating-point controls

The measured service worker calls
[`fp_environment::establish`](../../tee/nitro/src/bin/service/fp_environment.rs)
before its inference work and checks the controls again before serving the
encrypted request. AArch64 writes FPCR=0, clears FPSR, executes ISB and checks
readback. This selects round-to-nearest-even, gradual underflow and no traps or
alternate FP modes. x86-64 establishes MXCSR=0x1f80 and the standard x87 control
word; x86-64 has no instruction certificate in this track. Unsupported
architectures fail closed.

Both recorded ARM64 service images now have a checked result for the actual
worker guards and for FPCR preservation through instructions fetched from their
executable pages. Each image has one explicit FPCR writer, which clears the
register. The conditional result applies to the layer-zero decoder arithmetic
on a guarded worker. The OS must preserve thread state across signals and
context switches, the mapped code must stay intact and EL0 FP access must be
enabled. Sticky FPSR exception flags are permitted.
[Worker proof, assumptions and replay](fp-controls/README.md)

Run the native control-register tests on the host architecture with:

```sh
rustc --test tee/nitro/src/bin/service/fp_environment.rs -o target/fp-environment-tests
target/fp-environment-tests
```

The optional arithmetic call-overhead benchmark is deliberately separate from
model-throughput or security claims:

```sh
CARGO_TARGET_DIR=target/machine-bench cargo run --manifest-path proof/machine/bench/Cargo.toml --release --offline
CARGO_TARGET_DIR=target/machine-bench cargo run --manifest-path proof/machine/bench/Cargo.toml --release --offline --features machine-assurance
```

On an AArch64 host at revision `6c443d3`, the median time for 8,389,632
operations was 3.270 and 3.275 ms with default inlining, and 11.360 and
11.375 ms with `machine-assurance`. Both release builds used Rust 1.100.0
and returned result bits `1151406462` in all four invocations. The runs
shared one pinned core and used seven trials per median, in default,
assurance, assurance, default order. Keeping arithmetic leaves out of line
gives the instruction checker named functions to inspect. The measured
3.5× cost applies to this arithmetic loop. End-to-end inference latency and
proof time would require separate measurements.

## Remaining executable refinement

The current compiler is Rust 1.100.0 using LLVM 23.1.5. There is no demonstrated
drop-in whole-service proof pipeline for that compiler in this repository:

* [SAW 1.5's release](https://www.galois.com/articles/galois-releases-saw-1-5-and-cryptol-3-5-0)
  supports Rust through 1.91 and LLVM through 20. Its
  [current verification manual](https://galoisinc.github.io/saw-script/master/saw-user-manual/verifying-code.html)
  describes an experimental x86-64 binary backend. A MIR proof also leaves the
  MIR-to-native compiler and linker bridge open. Adapting its extraction to the
  pinned Rust version would require real integration work.
* [Alive2](https://github.com/AliveToolkit/alive2) checks LLVM IR optimizations
  and explicitly excludes interprocedural transformations. It does not itself
  establish the Rust frontend, machine-code backend, linker or loader theorem.
* The [Sail Arm model](https://github.com/rems-project/sail-arm) and
  [Isla symbolic executor](https://github.com/rems-project/isla) offer a concrete
  architecture-based route for extending instruction semantics. They have not
  been integrated here, and their availability is not evidence that this service
  has been verified.

A complete route must bind the source specifications to all retained compiled
functions and the actual calling convention; prove memory, aliasing and control
flow including loops and indirect calls; cover every linked library, startup,
native adapter, syscall and termination path; establish the loader mapping and
stable FP environment; and compose that result with the service security
experiment. The ELF parser and source/symbol selection also remain reviewed
adapters. No arithmetic leaf certificate proves erasure, constant time, absence of extra
outputs, or the complete source-to-executable refinement.
