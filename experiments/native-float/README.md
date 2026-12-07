# Native hardware-float proof experiment

This experiment demonstrates compositional history isolation while retaining
ordinary hardware `f32` addition and multiplication. It is separate from the
Qwen decoder and does not change its arithmetic, weights, or reference results.
It is retained as a small reproducible precursor to the now-integrated
[production arithmetic proofs](../../docs/native-arithmetic-integration.md).
Its counts and code-generation receipt describe this experiment, not the whole
current service.

Run from the repository root after the normal toolchain bootstrap:

```sh
bash scripts/check-native-float.sh
```

The script runs Verus with `--no-cheating`, six negative proof mutations, debug
and release runtime tests, and a machine-code comparison. The final codegen gate
currently requires macOS ARM64 and Apple's `llvm-objdump`; the Rust code is
`no_std` and the proofs do not depend on that host. Other targets still need
their own build, execution, floating-point environment, and codegen checks.

## What is proved

`equivalent(a, b)` means identical representations, or both values are NaN.
It preserves the difference between positive and negative zero. The following
facts are machine checked:

- Add/multiply result contracts preserve this equivalence.
- Every accepted dot product follows its specified ordered arithmetic trace,
  starting from positive zero, reading only the supplied arrays. Shape rejection
  is determined by lengths. No per-element NaN tests or canonicalization run.
- Two dot traces on equivalent operands produce equivalent results, for every
  finite slice length, including empty inputs. This is an inductive proof, not
  bounded unrolling over one particular vector size.
- `cached_roundtrip` uses the **actual** `src/session.rs`: begin, append,
  initialized view, bit decode, and finish. It preserves each run's exact result
  bits while ignoring arbitrary previous valid histories and clearing the whole
  backing store on completion. It requires at least one storage word.
- `dot_cached_pair` executes both dot products and cache paths. Old cache
  contents and capacities may differ. The final observations agree and both
  stores are logically zero. An observation is the exact non-NaN bits or a common
  NaN rejection; NaN payloads are not exposed.
- `exp_reduced` follows its fixed seven-coefficient Horner trace. Two equivalent
  inputs yield equal observations. The dependence and termination proofs cover
  all input representations.

The polynomial is only a **reduced-domain approximation**, tested on
`[-0.35, 0.35]`. It is not a full-range `exp`, has no range reduction or saturation
policy, and must not replace the production full-range exponential as-is. Numerical error is
tested separately; it is not part of the formal theorem.

## The explicit arithmetic boundary

Every executable arithmetic proof requires `native_model()`. This is a concrete,
**unproved precondition**, not a new trusted axiom:

- For strict Rust addition, NaN operands or opposite infinities produce some NaN;
  otherwise the result is the IEEE round-to-nearest, ties-to-even result.
- For multiplication, NaN operands or zero times infinity produce some NaN;
  otherwise the result is the corresponding IEEE result.

These clauses specify all result bits except permitted NaN payload/sign changes.
They correspond to [Rust's documented primitive float semantics][rust-float].
The pinned Verus executable-operation contracts expose `add_ensures` and
`mul_ensures`, but do not provide these clauses. The prototype proves the
**conditional composition**, not that the premise holds. Removing the premise
from the native-add wrapper is one of the negative proof tests and fails.

`bit_contracts.rs` contains just two trusted standard-library specifications:
`f32::to_bits` and `f32::from_bits` preserve representations. No application
function has an assumed body. Arithmetic wrappers contain the real `+` and `*`;
the proof is over those executable bodies. Rust compilation of ghost-free code,
the verifier and its dependencies, and correct hardware execution remain trusted.
Runtime callers must obey function preconditions; proof preconditions are not
runtime validation. In particular, the cache helper is a proof building block,
not a defensive public service interface for zero-capacity buffers.

Supporting a deployment means justifying this boundary under the selected
compiler and platform's Rust execution semantics. Rounding and subnormal modes
must satisfy those semantics and must not depend on previous callers. Do not use
fast-math/algebraic operations or change reduction/fusion order without updating
the contracts. The two-run result is within a supported execution configuration;
it is not a promise that different backends give identical Qwen responses.

This experiment does **not** prove constant time, access-pattern secrecy,
physical erasure, TEE isolation, or the full inference confidentiality theorem.
Logical cache zeroing does not erase compiler copies or CPU registers.

## Recorded validation

On macOS ARM64 with Rust 1.100.0 and Verus 0.2026.11.22.1ce6a59:

- **27 verification obligations passed**, including the imported Session module.
- **Six mutations rejected**: removed native premise, incorrect dot initializer,
  retained old cache history, missing cleanup, exposed NaN payload, and incorrect
  polynomial initializer. The gate requires a proof failure, not a syntax error.
- **Seven tests passed in both debug and release**, covering signed zeros,
  subnormals, overflow, infinities, signaling/quiet NaNs, generated bit patterns,
  poisoned backing stores and live previous histories.
- The exponential's largest sampled relative error was **2.28848e-7** over
  8,193 samples in its stated interval, below the test's `1e-6` tolerance against
  host `f64::exp`. This is empirical accuracy, not a certified bound.
- The fixed 64-element dot and an ordinary Rust baseline emitted **146 identical
  machine instructions each**, including SIMD `fmul.4s` and scalar `fadd`, with
  no calls or classification instructions. This demonstrates zero added proof
  instrumentation in this probe, not an end-to-end inference speedup.

The checked-in [codegen receipt](codegen-report.json) records source, instruction,
and executable hashes. Re-running writes a fresh receipt under `target/`.

## Integration status and remaining work

Production now uses an explicit `native_float::native_model()` premise,
additional primitive operations, deterministic comparison/tie decisions, checked
full-range `exp` and `sqrt` algorithms, fixed RoPE tables, and NaN-aware tensor and
cache relations. The decoder, tokenizer, generation and text proofs are composed
through the [concrete service producer](../../docs/service-composition.md).
These are separate production implementations; this experiment remains unchanged
as a focused check of the original approach.

Remaining formal work includes establishing the native-operation premise for a
selected compiled artifact and connecting the complete source theorem to machine
execution. See the [compiler/hardware bridge](../../docs/compiler-hardware-bridge.md)
and [stronger assurance plan](../../docs/formal-assurance-plan.md). Packaging a
primitive assumption differently does not prove the compiler or hardware.

No Kani result or automatic import of a Kani theorem into Verus is claimed by
this experiment.

[rust-float]: https://doc.rust-lang.org/std/primitive.f32.html#nan-bit-patterns
