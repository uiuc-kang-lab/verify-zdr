# Compiled arithmetic validation pilot

This pilot builds eleven wrapper instances that call the real production functions
in [`src/native_float.rs`](../../src/native_float.rs), extracts their ARM64
instruction words from the resulting Mach-O or ELF executable, and checks their result
values for **all binary32 or signed 32-bit inputs** using SMT floating-point semantics. It is a
conditional translation-validation experiment, not a verified compiler or a
certificate for the Nitro service executable.

The eleven checked results are addition, subtraction, multiplication, division,
negation, multiplication followed by a separate addition, three comparisons
(`<`, `<=`, `==`), a saturating float-to-i32 cast and an i32-to-float cast. The expected
specification for multiply-then-add rounds twice; an unsupported fused
instruction is rejected. The current compiled wrappers contain the appropriate
scalar arithmetic, comparison/condition or conversion instructions followed by
`RET X30`.

## Reproduce

On macOS ARM64 with the repository's pinned toolchain:

```sh
source scripts/env.sh
python3 proof/compiler-pilot/check.py
python3 proof/compiler-pilot/check.py --target aarch64-unknown-linux-musl \
  --output target/compiler-linux-arm64-pilot
```

The command requires Rust 1.100.0 and the verifier distribution's Z3. It performs
a fresh offline release build in an isolated Cargo output directory, retains
the exact analyzed executable, and writes `target/compiler-pilot/report.json`,
SMT queries, solver outputs and build log. The report binds source, binary,
solver and query hashes. A failed rerun removes the previous passing report.
The second command cross-builds and analyzes a Linux ARM64 ELF using the pinned
`rust-lld` and installed musl target; it does not execute Linux or Nitro code.
Each report identifies its own target. Unsupported targets fail explicitly;
neither result qualifies x86-64.

Eleven counterexample queries must be `unsat`. Ten semantic instruction/operand
mutations must yield real `sat` counterexamples: replacing add with subtract,
multiply with add, reading an unrelated register, omitting the multiply, and
omitting an operation, changing comparison conditions and converting unrelated
float/integer registers. Unknown instructions, early/missing return and
uninitialized/unmodeled conditions must be rejected. A malformed image that redirects the section offset to clean
bytes while the loader maps different code must also be rejected. This guards the validator's ability to distinguish wrong
machine programs; it is not a proof of the validator's soundness.
Darwin mapping checks require aligned 16 KiB segment starts and file offsets,
non-overlapping rounded pages and bounded 64-bit addresses. A congruence mutant
shifts the segment, section and symbol addresses together while retaining the
file offset; the validator must reject it even though its byte equations agree.
Linux also rejects a later PT_LOAD that overwrites an analyzed code page while
its declared byte range is disjoint. Load mappings must have congruent offsets
and non-overlapping pages for ARM64 Linux's 4 KiB, 16 KiB and 64 KiB granules.

## Model and trust boundary

The small Python validator decodes Mach-O load commands or ELF load segments,
code sections and symbol tables directly, and requires the symbol bytes to
match the executable loader mapping. Linux inputs must be static ET_EXEC images
without PT_INTERP or PT_DYNAMIC. The theorem starts at a wrapper entry with
instruction memory equal to these bytes; no runtime/loader patching is modeled. It recognizes scalar binary32 FADD, FSUB,
FMUL, FDIV, FNEG, FCMP, selected CSET conditions, SCVTF, FCVTZS and RET X30 encodings. Unsupported reachable instructions, branches,
calls and writes outside the allowed caller-saved registers fail closed.
All initial float and integer registers are independent variables; reading an unspecified
register does not accidentally give it an assumed zero value.

The register model maps arithmetic to the
[SMT-LIB floating-point theory](https://smt-lib.org/theories-FloatingPoint.shtml)
under round-to-nearest, ties-to-even and gradual underflow. Logical equality
distinguishes signed zeros and identifies NaN representations. Therefore this
proves equality of result **values modulo NaN payload/sign**, not bitwise
equality of every NaN. The correspondence to the source model's canonical-NaN
relation is reviewed, not a mechanically imported cross-tool theorem.

The architecture premise is conventional IEEE behavior with FP enabled, no
traps, a stable rounding/subnormal environment and no alternate FP behavior.
Inputs occupy S0/S1/S2 or W0 as appropriate and X30 is a valid return address. FPSR,
upper vector bits, NaN payloads, timing and instruction fetch behavior are not
observations of this result-value theorem. See Arm's
[scalar FADD semantics](https://support.arm.com/documentation/ddi0596/2021-06/SIMD-FP-Instructions/FADD--scalar---Floating-point-Add--scalar--?lang=en)
and [FPCR definition](https://support.arm.com/documentation/ddi0601/2023-12/AArch64-Registers/FPCR--Floating-point-Control-Register).
The script does not establish or enforce FPCR settings at runtime.

The conversion model explicitly handles NaN, infinities and overflow before
using SMT `fp.to_sbv`; that SMT operation alone is unspecified out of range.
FCVTZS uses signed saturation and round-toward-zero, while SCVTF uses RNE.
Comparison flags distinguish unordered NaN from equality, less-than and
less-or-equal. These architecture mappings remain reviewed premises, including
[FCVTZS behavior](https://support.arm.com/documentation/dui0801/h/A64-Floating-point-Instructions/FCVTZS--scalar--integer-).

The Mach-O/ELF extractors, instruction decoder/lifter, chosen architecture-to-SMT
mapping and solver remain trusted. No checked proof of these Python components
is supplied. The report is unsigned local evidence produced by a trusted
builder; the release gate separately binds the larger source/tool/dependency
snapshot. A compromised builder or toolchain is outside this pilot's guarantee.

## Next bridge obligations

The separate machine track now checks selected leaves in the real service's
`machine-assurance` build, imports their source specifications into Verus, and
provides native FP-control setup. Extend that coverage through bit operations,
vectors, memory, control flow, the entire decoder, libraries, ABI and startup;
prove or independently certify the remaining extraction/architecture adapters
and preserve the FP environment across every relevant transition. The current eleven wrappers do not
discharge `native_model()` for every call site or the entire source-to-machine
preservation premise. Scoped erasure and absence of hidden output effects need
their own machine-state reasoning.

The [compiler bridge plan](../../docs/compiler-hardware-bridge.md) records the
larger objective and the [assurance status](../../assurance/README.md) records
which pilot evidence is available.

The separate [production machine track](../machine/README.md) now validates the
retained arithmetic leaves inside an optional `machine-assurance` Linux ARM64
service build. It adds checked decoder/frame/source-specification proofs and
runtime FP control enforcement in the service. Its coverage ledger remains
explicitly partial; it does not certify this pilot's Python ELF extractor or the
complete default service executable.
