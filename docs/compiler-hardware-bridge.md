# Compiler and hardware boundary for native arithmetic

The inference arithmetic proofs are conditional on the native-operation model.
They prove the Rust algorithms using contracts for primitive floating-point
operations; they do not prove that rustc, LLVM, a linker, or a processor implements
those contracts. In particular, a proof-erased binary having the same instructions
as an ordinary Rust baseline establishes absence of instrumentation in that
probe, not compiler correctness or end-to-end machine-code noninterference.

## The semantic chain

The intended chain is:

1. Verified request and arithmetic code establishes a source-level property.
2. Rust compilation and proof erasure preserve that property's relevant behavior.
3. The emitted target instructions implement the specified operations under the
   selected floating-point environment.
4. The OS/TEE saves, restores, and isolates execution state as specified, and the
   physical processor executes the instructions correctly.

The current project checks parts of the first link. The
[compiled arithmetic pilot](../proof/compiler-pilot/README.md) now validates eleven
actual wrapper instances per target, macOS ARM64 and Linux ARM64, at the third link using a small trusted
instruction lifter and universal SMT queries. It does not discharge the second
link or import a complete compiler-refinement theorem. Remaining links are
explicit assumptions, supported by scoped artifact and runtime evidence.

The [service machine track](../proof/machine/README.md) additionally checks
actual arithmetic leaves in an explicit Linux ARM64 `machine-assurance` build.
Its Verus decoder, execution/frame/fetch model and generated source-spec goals
reduce reliance on the Python lifter for those exact words. The worker now
establishes and reads back its floating-point controls. The report enumerates
all uncovered service symbols and bytes, and whole-program acceptance fails
while any remain. This feature preserves call boundaries at a performance cost;
it does not transfer coverage to the default optimized service or to x86-64.
The independent HOL ARM [native-wipe checker](../proof/native-wipe/README.md)
certifies the default service's selected cleanup helper and Noise adapter when
its fresh replay passes. A separate replay proves both 64-byte pads zero on
return from the linked 292-byte HMAC caller under explicit hash domain, return
and frame premises. Production discharge of those premises, other callers and
whole-service compilation remain open.

Rust documents primitive `f32` addition, subtraction, multiplication, and
division with round-to-nearest, ties-to-even results, while allowing a set of NaN
representations. Bit conversions preserve the representation. Our relational
model therefore distinguishes the two zeros and identifies NaN payloads/signs
only where consumers cannot observe them. See the
[Rust float semantics](https://doc.rust-lang.org/std/primitive.f32.html#nan-bit-patterns).

LLVM's ordinary floating-point environment assumes disabled traps, unobserved
status flags, nearest rounding, and preserved subnormals. Fast-math flags,
denormal attributes, and constrained intrinsics can change the applicable
contract. See the [LLVM language reference](https://www.llvm.org/docs/LangRef.html#floating-point-environment).

## Supported deployment profile obligations

Before claiming the source theorem for a deployment artifact, its adapter and
build receipt must identify:

- Rust/LLVM/Verus versions, target triple and CPU features, linker version, source
  hashes, complete build flags, and the resulting executable hash.
- Primitive arithmetic and conversion semantics, including whether an operation
  is a separate multiply/add or explicitly fused. No unreviewed fast-math,
  reassociation, approximate reciprocal, or flush-to-zero mode is permitted.
- The floating-point control environment at entry and after any callback or
  foreign-code transition. It cannot inherit settings from an earlier request.
- The handling of floating-point status flags. If callers can observe sticky
  flags left by previous requests, they are an additional history channel even
  when result values are independent. They must be outside the observation
  boundary or initialized and handled as part of the platform contract.
- The ordinary-return, panic/abort, and cancellation boundaries. Source-level
  cleanup does not establish erasure of register copies or cleanup after abort.

For AArch64, the platform review must address FPCR controls affecting rounding,
subnormals, exceptional behavior, and any enabled architectural extensions;
reviewing only a historical subset of FPCR bits is insufficient for every CPU.
Arm publishes the [FPCR register definition](https://support.arm.com/documentation/ddi0601/2023-12/AArch64-Registers/FPCR--Floating-point-Control-Register).
Other architectures need their own equivalent review. A native macOS ARM64
codegen receipt is not an execution qualification for Linux ARM64 or x86-64.

The safe `no_std` inference crate does not set architectural control registers.
The Nitro service's native adapter now establishes and reads back the selected
AArch64 or x86-64 controls before inference. That reviewed assembly and its
runtime tests do not prove that the OS, signal handlers or later native calls
preserve the controls. The complete execution-environment predicate therefore
remains a caller/platform assumption; see the
[machine track's exact scope](../proof/machine/README.md#runtime-floating-point-controls).

## What artifact checks can establish

The existing fixed-size dot-product probe compares the actual AArch64 instruction
words from the proof-erased implementation and baseline. Additional kernel
receipts can check for expected native instructions, unexpected math-library
calls, changed fusion/reduction order, and instrumentation. Numerical reference
tests exercise the final linked artifact, including exceptional-value probes.
Each receipt must state its source, compiler, target, function, and input scope.

These are useful regression checks. A sampled execution test, an LLVM-IR scan,
or two identical instruction streams is not a proof that arbitrary compiled
programs preserve the source theorem. Likewise, exhaustively checking a small
primitive is not a proof of the surrounding compiler transformations.

## Paths to reducing the compiler assumption

The existing pilots start translation validation for the small native
arithmetic boundary: produce target code, give those instructions formal
semantics, and check equivalence to the primitive specification for all modeled
operand representations and admitted control states. Extending this route
requires the validator and its proof checker, rather than each compiler
optimization, become part of the trust argument. Loops, memory, vectorization,
ABI transitions, and exceptional paths require explicit coverage; a wrapper
validator alone does not validate an entire decoder binary.

A broader alternative is a verified compiler path preserving the relevant
Rust subset, libraries, proof erasure, target ABI, and floating-point semantics.
This repository does not provide one. Neither approach eliminates the need for
an architectural semantics model and hardware/TEE assumptions. They are
separate assurance projects, not runtime overhead required by the current
conditional arithmetic proof.

The remaining bridge work extends these partial deliverables:

1. Pin one deployment target, ABI, compiler pipeline, and FP control-state
   profile. The service already has tested entry control-register setup; cover
   every exit/foreign-code transition and status-flag treatment as well. Runtime
   setup narrows the environment obligation but is not a compiler proof.
2. Give each emitted scalar/vector arithmetic, comparison, conversion, and
   bit-move instruction a checked architectural model. Prove agreement with the
   source primitive model for all operand bit patterns under that profile.
   Include signed zeros, NaNs, infinities, subnormals, and overflow/underflow.
3. Validate the emitted instruction sequences for the kernels, including
   reductions, loads/stores, bounds checks, and control flow. Keep build hashes
   and proof certificates tied to the exact artifact, and reject an unsupported
   optimizer transformation instead of silently trusting it.
4. Extend validation through the complete decoder, ABI, proof-erasure path,
   linking, and call boundaries before claiming the whole source theorem is
   preserved in machine code. A primitive/kernel bridge alone leaves the
   surrounding compiler in the trusted base.
5. Qualify a second architecture as a separate backend. The source-level decoder
   proof can be reused, but instruction semantics, FP state, ABI, and artifact
   certificates are target-specific.

The wrapper pilot retains its Python decoder, architecture mapping and SMT
solver as trusted components. The separate service machine track has checked
decoder/frame/source-specification proofs for selected leaves; its architecture
interpretation and ELF extraction remain premises. Extending either track into
a checked whole-program bridge remains future work. Hardware
implementation, OS/TEE isolation, and physical side channels remain separate
assumptions even after a compiler-refinement result.

The current practical boundary is therefore explicit: source proofs plus pinned
build and artifact evidence, under compiler, floating-point environment, and
hardware assumptions. It should not be described as a fully verified
Rust-to-silicon stack.

The [formal assurance plan](formal-assurance-plan.md) places this compiler and
instruction-semantics work alongside cryptographic refinement, native-adapter
verification and deployment evidence. This document defines the arithmetic
part of that plan; the wrapper and service-leaf receipts each cover only their
identified functions and artifacts, not completion of the larger bridge.
