# Proof scope and assumptions

## Reproduction

Run `scripts/bootstrap.sh`, `scripts/verify.sh`, and `scripts/test.sh`.
The default verifier gate explicitly enables `decoder` and `tokenizer`, checking
the production kernels, tokenizer, generation and text composition with
`--no-cheating`. It first exports only the narrowly audited missing standard-library
contracts in `proof/stdlib`; those are explicit assumptions, not verified application
bodies. It also checks the base storage and arithmetic modules. The Cargo build compiles the same annotated bodies after proof erasure, using
the matching vstd source with its `std` and `alloc` features disabled.

Pinned versions:

- Verus: `0.2026.11.22.1ce6a59`
- Verus/vstd commit: `1ce6a59bd72713cf486a7660097fe5ac57519617`
- Rust: `1.100.0`
- Rustup bootstrap: `1.29.3`
- Rust dependencies: `Cargo.lock`

There is no separate hand-translated implementation for the prover. Source
contracts and loop invariants are colocated with executable statements.

This page describes the inference source proofs. The complete service argument
also uses the [boundary proof](tee/boundary/PROOF.md), [concrete producer](docs/service-composition.md),
and [observable-confidentiality proof](docs/observable-confidentiality.md).
`bash tee/producer/verify.sh` verifies and imports the current inference and
boundary sources before checking the producer. `bash tee/check-security.sh`
runs the larger proof, mutation and runtime suite; its development/release
requirements are documented in [tee/RELEASE.md](tee/RELEASE.md).

## Checked properties

| Component | Machine-checked contract |
| --- | --- |
| `element_count` | Returns the exact product when representable; otherwise identifies dimension overflow. |
| `dot` (private) | Every access is in bounds, index arithmetic is safe, the loop decreases, and the return follows an allowed multiply/add trace starting at positive zero. |
| `matvec` | Succeeds iff shapes are valid; exact prioritized shape errors; unchanged output on error; every active output has a complete dot trace; untouched tail and unchanged slice length. |
| `argmax` | Successful index is in bounds, all inputs are non-NaN, its specified representation key is maximal, and no earlier element ties. Errors mean empty input or a NaN. |
| `reset` | Same slice length; every cell has positive-zero bits afterward. |
| `linear_predict` | Scratch reset on every ordinary return; successful class is a first maximum of some complete allowed score trace from the request/model. |

These are deductive proofs with inductive loop invariants and decreasing
integer measures. They do not unroll one small matrix and generalize from it.
They establish source-level loop termination, not wall-clock completion under
an uncooperative scheduler or a bound on acceptable latency.

`matvec` accepts extra output capacity and preserves it. That tail can contain
old data, so a transport must never serialize it as new output.
`linear_predict` avoids this interface issue by requiring an exact-size
workspace and returning only an index before clearing the scores.

The spec for argmax is an explicit IEEE binary32 representation ordering:
negative encodings are inverted, nonnegative encodings have their sign bit
set, signed zeros share a key, and NaNs are rejected. The search is formally
proved against that key. A separate theorem equating this encoding with a
formal real-number/IEEE numeric order is not included. Runtime tests compare
against Rust's float comparisons, including infinities and subnormals.

## Production decoder and native arithmetic

The actual `Decoder::step` body is verified against a pure model of its full
28-layer computation. For valid state, token, context and output dimensions, it
returns exact logits determined only by immutable weights, the token, position,
and initialized current-request cache values. Previous activation and output
scratch do not enter this model. Raw NaN logits are canonicalized at the public
boundary, while internal hardware arithmetic is related modulo NaN payloads.

This theorem requires the explicit `native_float::native_model()` premise;
it is not an unconditional theorem about rustc or CPU instructions. The
`decoder_isolation` harness checks the actual entry points for paired steps,
reset after distinct histories, and multi-token replay. See
[the complete integration scope](docs/native-arithmetic-integration.md) and
[compiler/hardware bridge work](docs/compiler-hardware-bridge.md).

## Text request and service composition

The actual greedy runner refines a recursive current-prompt/model token sequence,
including prefill, feedback, first-tie selection, exact stop reasons, cancellation
and cleanup. The actual tokenizer and text orchestration refine fixed-table
current-input models. Paired successful-output lemmas establish equal response
bytes across unrelated prior buffers for identical current inputs and public
capacities. The separate `confined-producer` crate discharges the boundary's
concrete handler contract; handshake and record orchestration bind the selected
output to the approved session under explicit cryptographic primitives.

[The complete composition contract](docs/service-composition.md) documents the
checked path, exact relational guarantee, standard-library premises, release
gate and remaining platform/compiler/erasure boundaries. The producer's
`response_independent_of_history` also proves equality of the complete response
record for equal current inputs, public capacities and response status. It does
not require different cancellation or error outcomes to have the same status.

The [service confidentiality extension](docs/observable-confidentiality.md)
checks the actual protocol framing/write sequence, client approval capabilities,
one-use application transport counters, and one-shot lifecycle controller. Its
observer theorem proves symbolic non-deducibility, conditional on a real-to-ideal
cryptographic interpretation and native adapter contracts. These are additional
service proofs, not a claim that the inference library implements a network or
that Rust's generic callback and I/O traits enforce those contracts themselves.

## Original linear-model float semantics and request isolation

These older primitives' abstract trace contracts remain separate from the
stronger decoder theorem above.

Verus's `add_ensures` and `mul_ensures` are abstract relations describing native
float operations. `dot_trace` composes those relations. The implementation
really executes `f32` multiplication and addition; neither the arithmetic loop
nor matvec is hidden behind an `external_body` annotation.

This is enough for useful bounds, frame, and trace-composition proofs without
asserting false determinism about NaN payloads. It does not prove the numeric
value of a nonempty dot product or its error relative to real arithmetic.
The concrete implementation's numerical behavior is additionally tested.

The trace specification has no old workspace argument, and the executable
code initializes its accumulators, overwrites each active score, and resets
scratch in the request wrapper. However, membership in an abstract set of
allowed results is **not a relational noninterference theorem**: it does not
establish equal results/distributions across two histories. The latter needs
a suitable coupled float/execution semantics and a proof connecting both runs.
Tests using poisoned prior buffers are supporting evidence, not that theorem.

## Trusted boundary

1. **Verus, its encoding, solver, and standard specifications.** The standard
   Rust memory model, checked arithmetic, slice operations, and float primitive
   models are supplied by Verus/vstd, not re-proved in this project.
2. **Local library-specification assumptions:** `src/float_bits.rs` models
   `f32::to_bits` and `f32::from_bits` as preserving representations, and
   `core::hint::black_box` as returning its input, preserving invariants and not
   unwinding. These model documented value semantics only: no constant-time or
   optimization-resistance property of `black_box` is assumed. The module
   is explicitly `verus::trusted`; `--no-cheating` still checks all kernel bodies.
   Its macro-generated unsafe glue exists only in the proof build. Executable
   application code is compiled with `forbid(unsafe_code)`. The separate
   `proof/stdlib` premise crate specifies exact successful UTF-8 conversion and
   rejection of invalid input, and treats Rust's private `Utf8Error` representation
   as opaque. These declarations are assumed; tokenizer application bodies are
   checked using them.
3. **Rust compiler, proof erasure, linker, and hardware execution.** No
   machine-code refinement proof is supplied. Floating-point execution assumes
   the native model's rounding, subnormal, comparison and conversion behavior,
   with appropriate FP control/status state. These are explicit hypotheses;
   the crate does not configure the platform's architectural FP registers.
4. **Valid Rust references and the caller's memory ownership.** A hostile unsafe
   caller, compromised kernel, DMA, or persistent/shared backing memory is not
   ruled out by these source-level proofs. The platform must supply private RAM.

The native arithmetic premise is required by the relevant functions rather
than asserted as an axiom. No `admit`, `assume`, or trusted application bodies
are used. Reproducible source/tool pins help auditing but do not make a compiler
or verifier formally correct.

## What remains outside this proof

- **External effects:** the core has no I/O or heap allocation. The generation
  path invokes a caller-supplied cancellation callback whose boolean can suppress
  output but cannot choose a different successful body. The callback's external
  effects and platform adapters require review; this is not a proved whole-machine
  event trace. Absence of I/O does not follow merely from `no_std`.
- **Physical erasure:** ordinary reset stores can be optimized when dead, and
  do not erase compiler-created copies, stack spills, registers, or caches.
  The logical postcondition does not claim otherwise. Abort, process kill,
  power failure, and platform snapshots require separate treatment.
- **Confidentiality against observers:** the embedding extension below proves
  equality of an explicitly instrumented logical access trace. It does not prove
  constant-time machine code, complete language-level noninterference, or a
  hardware side-channel theorem. Protocol sequencing is checked under explicit
  crypto contracts, and the service additionally proves symbolic confidentiality
  of its permitted emissions. The real-to-ideal crypto bridge, PKI/Noise
  implementations, native adapters, OS, attestation hardware and isolation remain
  trusted. Successful-output content equivalence does not hide timing or metadata.
- **Numerical and environmental correctness:** no numerical-error bound or
  model-quality proof. Loader approval, compiler/hardware execution, standard
  library contracts and cryptographic primitives remain explicit premises.
  Decoder::step validation errors preserve prior output; the checked request
  wrappers clear their designated outputs on errors/cancellation. Unwinding
  guards are compatibility adapters; destructor execution and abort cleanup are
  not proved. See [service composition](docs/service-composition.md).

## Validation

`scripts/test.sh` runs the default-feature kernel, session/cache, layered-cache
and Qwen workspace integration tests, including rectangular matrices,
basis vectors, malformed sizes, bit-preserved tails, NaNs, signed zero,
infinities, subnormals, and request reuse, then builds the release library.
The matrix corpus covers 56 shapes, four tail sizes, and two prior-buffer
patterns. The argmax corpus checks all triples from 12 special values.

`cargo test --offline --locked --features decoder,tokenizer` additionally checks
decoder helpers, bounded generation/text lifecycle, and tokenizer behavior.

`scripts/check-proof-regressions.sh` verifies the baseline and rejects temporary
bad edits by actual proof failures. Storage mutations cover stale reads, retained
old prefixes, incorrect writes, skipped layers, cross-record/layer indexing,
omitted cleanup and budget underallocation; kernel mutations cover out-of-bounds
access, stale outputs, tie selection and arbitrary predictions. Logs are under
`target/proof-regressions/`. These tests check that important contracts are
active; they are not evidence of verifier soundness.

Linux x86-64 and AArch64 release-library cross-builds use the same sources.
Proof/test execution covers macOS ARM64 and native Linux AArch64. The Linux
baseline at `5873bd8` also passed the model/reference and embedded ELF checks. See [the exact Linux scope and receipts](docs/linux-validation.md).
Linux x86-64 remains cross-build only. These results do not establish behavior
on other Rust targets or validate subsequently added optional features.

Counts and runtime results belong to a particular source snapshot, not this
document's latest edit. See the [validation index](validation/README.md) for the
clean service receipt at `2f5991e` and the distinction between that baseline and
the separate embedding experiment. The [stronger assurance plan](docs/formal-assurance-plan.md)
sets acceptance criteria for reducing the remaining assumptions.

## Primary references

- [Verus assumptions and trusted components](https://verus-lang.github.io/verus/guide/tcb.html)
- [Pinned float operation specifications](https://github.com/verus-lang/verus/blob/1ce6a59bd72713cf486a7660097fe5ac57519617/source/vstd/std_specs/ops.rs)
- [Rust f32 representation conversion and NaN semantics](https://doc.rust-lang.org/std/primitive.f32.html)

## Qwen3 target extension

`qwen3::cache_index` verifies a fixed [28, 2048, 8, 128] K or V cache layout.
For arbitrary usize coordinates it returns Some exactly when every coordinate
is in range, and proves the exact flattened offset and its bound. No new
trusted specifications are introduced. This function does not read or write
cache data. Model dimension constants and weight-memory accounting are not
proofs of checkpoint compatibility; those still require a pinned checkpoint
and validated importer. The importer currently has runtime checks only.
Full Qwen inference is implemented in `src/decoder.rs` behind `decoder`.
Its production arithmetic and complete step are now checked under the native
model premise described above; numerical reference tests remain separate evidence.

## Request-storage extension

`session`, `cache`, `layered_cache`, and `layout` add current-request word
provenance, initialized read bounds, atomic record appends, strict layer order,
explicit full-capacity logical cleanup, and checked workspace-budget proofs.
`qwen3::workspace_plan` proves the exact cache/output allocation and budget for
supported Qwen request dimensions. These storage additions need no new trusted
assumptions. The actual decoder calls `LayeredCache`, and host adapters partition
storage using the verified plan. Generation's actual indexed writes and their
content are checked by its own refinement proof. These storage contracts alone
do not prove whole-machine external effects; the later decoder/text/producer
composition supplies the stronger current-response content theorem.
See [ISOLATION.md](ISOLATION.md) and
[docs/request-contract.md](docs/request-contract.md) for exact scope.


## Oblivious embedding extension

`src/embedding.rs` is checked by the default verifier run. With the Cargo feature
`oblivious-embeddings`, `Weights::embedding` calls this exact verified scan body;
there is no separate algorithm translated just for verification. The wrapper
checks nonzero width, whole rows, and a valid token before the call. That wrapper
and the complete decoder composition with this optional feature are outside the
deductive proof. The default direct-lookup decoder is verified separately; the
default proof scripts do not enable `oblivious-embeddings`. Runtime feature tests
do not discharge that integration gap.

For any table of complete rows, positive output width, and in-range token, the
proof establishes:

- All table/output accesses are in bounds; executable index arithmetic does not
  overflow; loops terminate in the source execution model.
- Every output word equals the corresponding selected row's exact FP32 bits,
  regardless of prior output contents. This includes signed zeros, infinities,
  subnormals and NaN payloads. BF16 expansion and little-endian FP32 decoding are
  checked against explicit bit representations, without float arithmetic.
- Initialization writes visit every output index in increasing order. Its loop
  guards are exactly `width` true decisions followed by one false decision.
- The instrumented scan trace is exactly `(i, i % width)` for every logical
  table index `i` in increasing order. Each pair represents one table-word read
  followed by the output read and write at the indicated column. The access
  primitive records the same indices it uses. Scan-loop guards are exactly
  `table.count()` true decisions followed by one false decision. The ghost guard
  observations use the actual booleans controlling both executable loops.
- `scan` returns the canonical `public_observations(n, width)` in ghost state.
  `same_public_shape_same_trace` establishes equality of all four observation
  sequences across valid tokens and prior output contents for identical public
  dimensions. The ghost state is erased from the executable.
- `attacker_cannot_distinguish` proves that every attacker function of those
  observations and a random tape returns the same decision in both worlds for
  every random tape. Consequently, for any common distribution of tapes, the
  distinguishing advantage is zero. The pointwise equality theorem is checked;
  no probability-distribution library is introduced.
- `request_traces_match` proves composition for a public sequence of invocation
  shapes. This covers embedding observations only, not intervening inference.
  `direct_lookup_distinguishable` is a negative control: in the direct-access
  model, the first table address distinguishes token 0 from token 1.

The observation model is explicit and limited. The association of instrumented
events with Rust operations is a reviewed modeling boundary, not an automatic
whole-language event semantics. Shape validation, storage-format dispatch,
implicit bounds checks, and primitive instruction execution are not included in
that trace. The two scan/initialization loop guards are included; this is not a
complete Rust control-flow trace theorem. In particular, adding an uninstrumented
branch or access would require updating and reviewing the observation model.
Storage format and memory layout must also be public/fixed to relate logical
indices to physical addresses.
The output is deliberately token-dependent; only the modeled addresses are
claimed independent. Invalid-input behavior is outside this trace claim.

Within this model, no function of the address/loop traces can distinguish the
token. This includes projections onto cache-line or page indices, under the
assumption that the observer learns only those address-derived events. A timing
model determined exclusively by the same observations and public state would
also give equal timing. Real timing, cache state, speculation, power and fault
behavior need not satisfy that assumption, so those are not hardware guarantees.
The observer must not receive private embedding values or output contents.

The compiler may transform bitwise selection into branches or skip work, even
with `black_box`. No machine-code refinement or hardware timing proof is supplied.
This does not prove the entire decoder side-channel-safe or hide sequence length.
The invocation count, dimensions and termination schedule must be public; EOS-
dependent stopping across calls is not covered by sequential composition.

Validation: run `scripts/verify.sh --triggers-mode silent`, then
`scripts/test.sh --features oblivious-embeddings,tokenizer`. The existing storage
test compares selection against direct indexing in all three representations.
`scripts/check-proof-regressions.sh` additionally rejects an inverted selection
predicate, stale output, replacing the sequential table address with a
secret-dependent address (which can preserve the selected values but violates
the trace invariant), a secret-dependent scan-loop guard, and incomplete
initialization. Proof logs are written under `target/proof-regressions/`.

## Scoped views and paired request-storage proofs

`Session::initialized_range`, `KvCache::record`, and `LayeredCache::record`
prove exact current-request immutable subranges; Rust lifetimes prevent concurrent
mutation/reset while the view is used. `request_isolation::reset_decoder_state`
verifies the actual helper used to clear the decoder cache and ten activation
buffers. The module also proves equal normalized storage observations for the
same operation/write trace across unrelated prior backing contents, and
compositional layered-cache coupling including scoped views. No new trusted
specification is introduced by these changes.

The same current writes/commands are a premise of these storage-only lemmas.
The later actual decoder/generation/tokenizer/text proofs establish the stronger
successful-response content relation; they still do not prove equal physical
traces or whole-machine erasure. See [service composition](docs/service-composition.md)
and [the storage contracts](docs/cache-views.md).
