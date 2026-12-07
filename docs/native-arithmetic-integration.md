# Native arithmetic in the verified Qwen decoder

The production Qwen3-0.6B decoder now uses the same executable Rust bodies that
Verus checks. The theorem is conditional on `native_float::native_model()`, the
explicit compiler/hardware floating-point premise accepted for this phase. No
software emulation of FP32 multiplication or addition is introduced.

## What the decoder contract establishes

For an admitted `Decoder::step` call, the returned logits are exactly the pure
`decoder_model::logits` sequence determined by:

- the immutable weights;
- the current token and position;
- the initialized cache records from the current request, with NaNs identified.

The model covers embedding selection, all 28 transformer layers, normalization,
rotary embeddings, grouped-query attention, softmax, residuals, gated activation,
cache publication, final normalization, and the tied output projection. The
executable step is proved to implement this model; this is not a second runtime
implementation tested against the first.

No incoming activation, attention, score, intermediate, or output scratch buffer
appears in that model. Thus equal current inputs and cache values yield equal
returned logits regardless of those buffers' histories. Cache accesses use only
published records; every new K/V record comes from the current computation. The
local packing record is logically cleared after publication. The step preserves
its state invariant and advances exactly one position.

Internal arithmetic identifies all NaN representations while preserving the
difference between positive and negative zero. Only the public output boundary
canonicalizes NaNs to `0x7fc00000`. Consequently the successful step's guarantee
covers **exact output bits**, including exceptional results, without checking or
normalizing every multiply/add. Internal cache NaN payloads are not exposed by
the safe decoder API and are consumed only through the canonical arithmetic
model.

Validation failures preserve both decoder state and the supplied output buffer.
They do not make that old output into a new response. A caller must inspect the
`Result` and must not serialize a failed call's output as a successful result.
The numerical/request theorem covers admitted, successful steps; it does not
claim arbitrary preexisting output buffers become equal on rejected calls.

`Decoder::reset` proves an empty active cache and resets the designated scratch
through the existing verified reset helper. Paired-execution harnesses in
`decoder_isolation.rs` call the actual entry points to connect equal current
request state, and reset after distinct histories, to equal raw logits.

## Arithmetic implementation

The weight kernels retain the original eight independent multiply/add chains
and reduction order. FP32 native slices, little-endian FP32 bytes, and BF16
bytes all have verified reads, slicing, and matrix products. BF16 expansion is
bit exact; accumulations and activations remain FP32.

Primitive add/subtract/multiply/divide, comparisons, and the required float/int
conversions execute hardware operations under the explicit native model. The
model assumes the supported IEEE rounding and subnormal behavior, and excludes
unreviewed reassociation and implicit contraction. These are proof premises,
not axioms asserted by the implementation or runtime checks that configure a CPU.

`exp` uses a fixed range reduction, polynomial, and power-of-two scaling,
including subnormals and exceptional values. `sqrt` uses bounded integer
operations, including normalization, integer-root search, and rounding. Their
proofs establish bounds, termination, and exact dependence on their algorithmic
models. A theorem about approximation error or correctly rounded mathematical
`exp`/`sqrt` is **not** included. Numerical tests separately exercise these
claims: the exponential corpus observed at most one FP32 ULP of error and the
square-root corpus matched hardware for one million sampled bit patterns.

RoPE uses immutable FP32 constants for all 2,048 positions, generated from the
previous decoder's operation order and pinned `libm` version. The table adds
1 MiB of data. Table access and conversion are verified. Its opaque Verus
annotation prevents unnecessary unfolding of 262,144 constants; the initializer
is still checked and is not a trusted body. The host-only generator can reproduce
every constant. No production `libm` dependency remains.

## Reproduce the evidence

Source the pinned environment from Bash, then run:

```bash
source scripts/env.sh
scripts/verify.sh --triggers-mode silent
cargo test --offline --locked --features decoder,tokenizer
python3 scripts/check-native-arithmetic-proofs.py
python3 scripts/check-output-proofs.py
python3 scripts/check-weight-proofs.py
python3 scripts/check-transformer-proofs.py
python3 scripts/check-attention-proofs.py
python3 scripts/check-decoder-cache-proofs.py
python3 scripts/check-decoder-isolation-proofs.py
cargo run --offline --locked --release --manifest-path experiments/rope-generator/Cargo.toml -- --check src/rope_data.rs
# The instruction comparison is specific to macOS ARM64:
cargo build --offline --locked --release --example arithmetic_codegen
python3 scripts/check-arithmetic-codegen.py
```

The default verifier gate explicitly enables `decoder` and `tokenizer`, so the production path
cannot silently disappear behind its Cargo feature. Proof mutations must fail
an actual proof obligation; a parser or compiler error does not count. The full
host inference/reference pipeline is `scripts/check-inference.sh`. It does not
replace `tee/check-security.sh`, which additionally requires the tokenizer,
generation, text, protocol and service proof-regression groups. The numerical acceptance rule
remains `abs(actual-reference) <= 0.002 + 0.0002 * abs(reference)` for every
compared logit, with exact token continuations and finite outputs required.

`validation/arithmetic-integration.json` compares the prior executable with the
integrated decoder on public inputs. `validation/native-weight-performance.json`
records alternating original/verified matrix-kernel measurements. Neither a
small benchmark nor identical instruction words is a compiler correctness proof.
The production code-generation probe checks that the scalar and eight-lane
multiply/add kernels compile to the same native instructions as ordinary Rust.

## Recorded integration evidence

These historical receipts identify the observed source snapshots, compiler, executable, and
input scope. Runtime-test source fingerprints describe the workspace at
validation time; they do not independently attest which source produced an
arbitrary supplied executable. The separate proof receipt identifies the exact
committed decoder source, which passed 247 checks.

| Check | Result |
| --- | --- |
| [Committed source proof](../validation/native-arithmetic-proof.json) | 247 verified, zero errors, including actual step/reset/replay composition. |
| [Production code generation](../validation/native-arithmetic-codegen.json) | Scalar and eight-lane 64-element probes have identical instruction words to ordinary Rust (146 and 126 instructions respectively). |
| [Full reference](../validation/arithmetic-qwen-reference.json) | Eight cases, 240 positions, all compared logits and greedy continuations pass; maximum absolute logit error 0.000211. |
| [Full context](../validation/arithmetic-qwen-long-context.json) | Executes 2,048 tokens, comparing every logit at ten positions through 2047; maximum absolute error 0.000467; every sampled top-1 agrees. |
| [Generation](../validation/arithmetic-qwen-generation.json) | All 13 generation and error/lifecycle cases pass. |
| [History reuse](../validation/arithmetic-qwen-isolation.json) | All nine actual-Qwen history comparisons match a fresh request bit for bit. |
| [Prior decoder comparison](../validation/arithmetic-integration.json) | All logits and top-1 choices pass on 13 public tokens; maximum absolute change 0.0000296; repeated new outputs are bit-identical. |
| [Weight kernel benchmark](../validation/native-weight-performance.json) | Native/LE-FP32/BF16 outputs are bit-identical to the original loops; measured median runtime ratios 1.019/1.026/0.999. |
| [Build and runtime checks](../validation/arithmetic-build-checks.json) | 42 default and 89 decoder/tokenizer tests pass in debug and release; Linux x86-64 and ARM64 cross-builds pass. Cross-compilation does not establish execution on those targets. |
| [Production full-context timing](../validation/arithmetic-long-context-performance.json) | The exact production executable takes 271.23 seconds versus 287.27 for the prior decoder on the same 2,048-token fixture (ratio 0.944). All selected logits and top-1 choices pass against both the prior decoder and reference. |
| [Embedded executable](../validation/arithmetic-embedded-reference.json) | The self-contained 1,207,170,032-byte executable matches all four English, French, and Japanese text fixtures exactly, without external model/tokenizer paths. Cases use a requested 512 KiB worker stack; this is not a peak-stack measurement. |
| [Encrypted consumer](../validation/arithmetic-build-checks.json) | 55 ordinary TEE workspace tests pass. The separately enabled real-model service test verifies the exact response and empty cancellation response over local UnixStream encryption with test evidence; this does not test AWS/NSM or enclave hardware. |

The short end-to-end timing sample has a median new/old ratio of 0.964, with
substantial variation between individual runs. Timing receipts describe sampled
runs on a shared host; they do not establish a universal overhead bound.
The full-context receipt also preserves an earlier run under competing load and
a separately identified test-profile executable. Neither is substituted for the
final production-artifact timing.

## Remaining boundaries

This establishes source-level arithmetic and request-history independence for
the decoder under explicit assumptions. It does not prove the model's numerical
accuracy, quality, checkpoint identity, or absence of real-world information
leakage through timing, addresses, caches, power, or physical memory remnants.

Tokenizer, greedy-selection/generation loops, text orchestration, transport and
attestation orchestration have separate checked contracts composed with this
decoder theorem; see [service composition](service-composition.md) and
[observable confidentiality](observable-confidentiality.md). Native enclave,
cryptographic and callback implementations still require their declared premises.
`Drop` calls the verified reset routine in ordinary Rust; neither unwinding/abort
behavior nor guaranteed destructor execution is established by the decoder
theorem.

The optional `oblivious-embeddings` work is separate. The default gate and these
historical receipts verify the ordinary embedding path and do not claim a
whole-decoder access-oblivious theorem or validate that optional feature.

The OS/platform must provide private memory, valid Rust ownership, the required
floating-point environment, and handling of sticky status flags. The inference
crate does not set architectural FP controls; the Nitro service now has reviewed
native setup/readback, with the remaining stability and machine-proof scope
documented in [the service machine track](../proof/machine/README.md).
In particular, the current source proof does
not establish the original system-level claim that inputs and outputs can never
reach persistent storage. That claim also needs the caller, service, OS, and TEE
boundaries. See [the compiler/hardware bridge scope](compiler-hardware-bridge.md)
for the separate work required to reduce those assumptions, and the
[formal assurance plan](formal-assurance-plan.md) for the staged work across the
complete service.
