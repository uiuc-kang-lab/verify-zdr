# verify-zdr

This repository contains the V1, V2, and V3 security experiments for attested Qwen inference on AWS Nitro. They ask what an adaptive host can learn about an honest client's request and answer. The versions differ in who can produce a fresh attestation and which observations the simulator receives.

| | V1 | V2 |
| --- | --- | --- |
| Fresh attestation | The simulator must produce an offer the stock client accepts under the pinned root for its fresh challenge. | Both experiments can call the same restricted measured responder. In the model, forwarding those calls adds **zero distinguishing advantage** through the handshake, including at a partial transfer or stop. |
| Application confidentiality | The complete real/ideal bound is **open**. Verified components cover current-request output dependence, attestation checks, protocol operations and receipt handling. | The padded, serial x86-64 profile has **conditional application bounds**. Its current deployment-wide upper bound is **1** on a scale from 0 to 1. The actual distinguishing advantage is unknown. |
| Specification and evidence | [V1 experiment](assurance/security-experiment.md) · [Fresh-offer lower bound](proof/ideal-attestation/README.md) | [V2 experiment](assurance/security-experiment-v2.md) · [Deployment bound and outstanding evidence](assurance/APPLICATION-PROOF.md#status-of-the-padded-x86-64-v2-claim) |

### V3 guarantee for bounded inference

V3 targets one authenticated Qwen3-0.6B request per enclave epoch, with at most 64 UTF-8 prompt bytes and two genuine generated tokens. Its goal is to return the genuine answer privately while hiding prompt length, token IDs, token count, end-of-sequence, private status, and response length. The full experiment includes timing, memory accesses, partial I/O and adaptive stops. Its end-to-end deployment guarantee remains open. [V3 specification and observation boundary](assurance/security-experiment-v3.md#experiment-and-observable-boundary)

**The checked application bound applies to an instruction-count observer.** At each observation, the host sees cumulative retired user instructions, public protocol events and the permitted readiness and receive bits. It can adapt or stop before a receipt. The first qualifying receipt carries its instruction count, and the decoded answer goes only to the addressed recipient. Wall time, instruction addresses, memory addresses and kernel activity fall outside this model. [Instruction-count experiment](assurance/security-experiment-v3.md#instruction-count-security-model)

The theorem combines both attested handshakes, four encrypted application packets, and the host and guest counts. On each arm, it charges the probability mass of executions without matching handshake evidence or a complete count certificate at every reached observation. When the two gaps overlap, that weight is charged once. Ideal transcript differences and cryptographic advantages contribute separately. **There is no established numerical bound for the deployment.** The hardware captures certify particular runs. A deployment bound also needs their probability weights and coverage of other executions, including failures and early stops. [Application theorem and overlap accounting](proof/v3-attested-key-law/README.md#shared-source-and-retirement-coverage) · [Physical count evidence](proof/v3-oblivious-inference/joined-physical-receipt.md)

The bounded inference implementation is available through the `v3-oblivious` Cargo feature. The port uses committed snapshot `f9fdc6111b866f22493bf06788f19cbd0301296e`. The earlier V3 experiment that disclosed response length is archived. Historical guest rebuilds that request an earlier Git revision accept `ZDR_HISTORICAL_SOURCE` pointing to a checkout containing those original objects. For byte-exact replay of the V1/V2 release before this port, use revision `cab1c929f645685734219922567c0cd76a8c297e`. [Inference proof and replay](proof/v3-oblivious-inference/README.md) · [Archived length experiment](assurance/security-experiment-v3-length-archived.md)

To replay the joined application proof and its mutation checks, run this from the repository root in the pinned Linux proof environment with Verus and Python's `cryptography` package.

```sh
proof/v3-oblivious-inference/verify_canonical_client.sh --relay-packet
```

### What V1 and V2 protect

The ideal service accepts at most one request per enclave epoch. A successful answer belongs to the addressed client and comes from its current request and the approved model and configuration. A host may delay, interrupt or suppress delivery. The checked source-level result establishes that, for equal current inputs, public capacities and status, earlier requests cannot change the successful response body. The security target also requires one efficient simulator per adversary to reproduce the host's public view at every permitted stop. [Ideal service and host powers](assurance/security-experiment.md#ideal-service-interface) · [Source proof scope](PROOF.md)

The host sees wire bytes, transfer sizes and timing, scheduling and failure events, control-flow and memory-access locations, resource use, and outputs disclosed by their owner. These observations can reveal information about private inputs. Both experiments assume an approved client and enclave, trusted platform isolation, and protection of secret-bearing memory until safe disposal. An interrupted execution can retain protected state indefinitely. Neither experiment proves physical erasure. [Observation boundary](assurance/security-experiment.md#exact-observation-boundary) · [Isolation assumptions](ISOLATION.md)

### Why the V1 and V2 results differ

**V1.** A host can run the public client and test whether it accepts an offer before sending a prompt. For a uniform fresh 256-bit challenge and a fixed archive of `m` previous issuer epochs, the proof bounds ideal approval by `m / 2^256 + δ`, where δ accounts for the stated issuance and cryptographic exceptions. Any excess in the real approval probability gives this test a distinguishing advantage. This leaves fresh issuance, as well as complete application simulation, open for V1. [Approval test and assumptions](proof/ideal-attestation/README.md#checked-lower-bound)

**V2.** From matched state, the checked forwarder preserves the responder's public history, protected successor and dispatch count at every handshake cut. Applying this result to a deployment requires the same observable responder behavior, including timing and failures, in both experiments. After prompt processing, V2 permits one public bit on the session indicating whether the client formed a request. After authenticated response decoding, a successful local receipt write marks internal client completion. Private delivery and service confirmation have separate conditions. [Handshake theorem](assurance/security-experiment-v2.md#fresh-attestation-simulator-and-result) · [Prompt bit](assurance/security-experiment-v2.md#prompt-acceptance) · [Receipt semantics](assurance/security-experiment-v2.md#trusted-client-response-completion)

The first V2 profile fixes the padded native x86 client, measured service and model, one enrolled session, serial fail-stop operations and a two-token client argument. Padding fixes the response record size on the admitted path. A host can still time its first positive read or observe a partial write. A tighter deployment-wide bound requires evidence for the real and ideal distributions of complete stopped executions, including those events. [Profile and conditional theorem](proof/padded-v2-fixed-profile/README.md) · [Native timing and partial-read evidence](assurance/APPLICATION-PROOF.md#status-of-the-padded-x86-64-v2-claim)

### Proof dependencies

Three earlier `proof/v3-*` directories supply pinned inputs to the V2 addressed-receipt replay. V2 uses their private queue and receipt semantics without granting the simulator the V3 response-length disclosure. [V2 proof dependency](proof/padded-private-return/README.md)

## Confined inference implementation

Portable `no_std` Rust inference with a working Qwen3-0.6B text pipeline and
conditional formal proofs for the production request path:

- **Verified under an explicit native-float premise:** weight reads, matrix
  products, normalization, RoPE, attention, activation, all 28 decoder layers,
  initialized request-local KV storage, exact successful-step output dependence,
  and paired request-reset/replay isolation.
- **Verified current-request composition:** tokenizer, chat formatting, actual
  greedy generation, bounded text orchestration and the concrete service producer.
  Successful response bytes depend only on current inputs, immutable model/tables
  and public capacities; non-success responses contain no body.
- **Conditional service confidentiality:** checked protocol writes, client-held
  approved-endpoint capabilities, one-use transport counters, one-shot lifecycle control,
  and a symbolic observer theorem, under explicit crypto and native-adapter
  contracts. Hardware and operating-system isolation remain assumptions.
- **Reference-tested:** tokenizer compatibility and model numerical behavior.
  Numerical accuracy and model quality are not deductive guarantees.

The library allocates no heap memory, performs no I/O itself, and forbids unsafe
application code. Callers supply the mutable buffers and immutable model view.
Host examples and packaging tools use `std`, allocate memory, and intentionally
read or write public test data. The embedded executable's linker adapter contains
a small unsafe boundary outside the safe library.

For production qualification on an authorized Nitro host, follow the
[standalone handoff](NITRO-HANDOFF.md).

The separate [Nitro service](tee/nitro/README.md) implements an attested encrypted
request path and release packaging. Both ARM64 development profiles passed offline checks of the EIF bytes,
bootstrap and PCR0–2. A fresh production session and guest lifecycle behavior
still require acceptance on the operator’s Nitro deployment.
[Release evidence](assurance/RELEASE-EVIDENCE.md)

Start with the [documentation index](docs/README.md), [privacy scope](LIMITATIONS.md),
[proof scope](PROOF.md), and [service confidentiality argument](docs/observable-confidentiality.md).
The [stronger formal assurance plan](docs/formal-assurance-plan.md) identifies
which remaining software assumptions can be reduced and how to validate that work.
The [assurance status](assurance/README.md) records the checked production
attestation path, NK implementation and service composition, stream/model/entropy
refinements, computational Noise models, trust inventory, limited arithmetic
proofs and the [production cleanup proof track](proof/native-wipe/README.md).
Whole-service computational and executable
refinement remain unfinished.
The concise [full application proof checklist](assurance/APPLICATION-PROOF.md)
separates completed source and primitive proofs from the remaining integration,
computational composition, compiled-code and deployment obligations.

The accepted inference contract and exact proof boundary are in
[docs/request-contract.md](docs/request-contract.md): plaintext stays in private
execution memory, successful response bytes are released only to the trusted
caller, and designated scratch is logically cleared. Timing/access-pattern
leakage and physical erasure remain outside this phase's claim.

## Model and text pipeline

The supported checkpoint is the post-trained
[Qwen/Qwen3-0.6B](https://huggingface.co/Qwen/Qwen3-0.6B), with FP32 computation
and KV caches, one request at a time, and at most **2,048 prompt plus generated
tokens**. Its revision and file hashes are pinned in
[models/qwen3-0.6b.json](models/qwen3-0.6b.json).

The decoder implements embedding lookup, residuals, RMSNorm and Q/K head norms,
RoPE, grouped-query causal attention, SiLU/SwiGLU, stable softmax, all 28 layers,
and tied output projection. The architecture has hidden width 1,024, intermediate
width 3,072, 16 query heads, eight KV heads, and 151,936 output slots. Its explicit
head width is **128**, not hidden width divided by query heads. Numerical kernels
use verified safe Rust with native FP32 hardware operations, a custom exponential
and integer square root, and a 1 MiB immutable RoPE table. There is no production
`libm` dependency. Proof annotations erase; matrix kernels preserve the original
eight-lane accumulation order. Only returned logits normalize NaN payloads.

The Rust tokenizer embeds its vocabulary, BPE merge ranks, NFC tables, and Unicode
categories. It supports UTF-8 encoding/decoding, incremental text decoding, and
the pinned non-thinking chat template. `text::chat` accepts **one user message
and an optional system message**. The `text::chat_bounded` entry additionally
enforces public raw-input byte, prompt-token, and response-byte limits. Tools,
multi-turn histories, sampling, and
thinking-mode control are not part of this interface.

Greedy generation feeds its own selected tokens back into the decoder, stops on
EOS or explicit output/context limits, and supports cooperative cancellation
between forward passes. Equal logits select the lowest token ID. NaN or infinite
logits cause an error. Details are in [docs/generation.md](docs/generation.md).

Text processing uses caller-owned bounded buffers. BPE and combining-mark
ordering have quadratic worst cases, so deployments must impose **raw input-byte
limits as well as token limits**. Control-token literals are recognized like the
reference; chat formatting does not establish role trust. The model has padded
output IDs `151669..=151935` without tokenizer entries: Rust decoding explicitly
rejects these instead of silently dropping them. See
[docs/tokenizer.md](docs/tokenizer.md) for capacities, compatibility, and lifecycle
semantics.

## Build and check the proofs

The bootstrap pins Verus and matching Rust/source versions, verifies download
hashes, and installs only in `.tools/`. It requires HTTPS, Bash, curl, tar, unzip,
and a system linker. It does not modify shell profiles or a global Rust install.

```sh
./scripts/bootstrap.sh
./scripts/verify.sh
./scripts/test.sh
./scripts/check-proof-regressions.sh
```

These commands check the inference library. The service gate also checks the
boundary, concrete producer, all required proof regression groups, and TEE tests:

```bash
source scripts/env.sh
cargo fetch --locked --manifest-path tee/Cargo.toml
bash tee/check-security.sh --allow-dirty
# Include encrypted inference with the validated BF16 model when available:
bash tee/check-security.sh --allow-dirty --model /absolute/path/weights.bf16
```

`--allow-dirty` is for development only. Release candidates require a clean tree;
production packaging additionally requires a trusted signing key and the model
test. See [release acceptance](tee/RELEASE.md). The bootstrap fetches root-crate
dependencies; the explicit TEE fetch prepares the separate workspace.

The proof-regression checker needs Python 3. It mutates indexing, initialization,
selection, cleanup, request boundaries, and budget checks in temporary copies,
and requires verification failures. Parse or compile errors do not count as
successful regression checks.

The original embedded linear-model demonstration remains available:

```bash
source scripts/env.sh
cargo run --offline --locked --release --example embedded
```

It prints `class=2; workspace reset` for scores `[1, 4, 13]`. This small example
uses the verified primitives; it is separate from the full-model executable.

## Prepare the checkpoint and reference environment

Use Python 3.12 and allow several GB for the checkpoint, converted weights,
build artifacts, and reference packages. Downloads happen during preparation;
the reference tests use local assets offline.

```sh
python3.12 -m venv .tools/reference
.tools/reference/bin/pip install -r scripts/reference-requirements.txt
.tools/reference/bin/python scripts/prepare-qwen.py
.tools/reference/bin/python scripts/prepare-tokenizer.py
```

The weight converter checks checkpoint hashes, tensor shapes, and tied output
weights before exporting a little-endian FP32 file. The layout is embeddings;
per-layer input norm, Q/K/V/O projections, Q/K norms, post-attention norm,
gate/up/down projections; then final norm. There are no biases. The tokenizer
generator verifies the pinned tokenizer and records the hashes of its emitted
tables in [models/tokenizer/manifest.json](models/tokenizer/manifest.json).

Weights and downloaded tools remain in ignored `.tools/`; the tokenizer tables
are checked in. Preserve the checkpoint's Apache-2.0 license when distributing
artifacts containing its weights or tokenizer data.

```bash
source scripts/env.sh
cargo fetch --locked
cargo build --offline --locked --release --features decoder,tokenizer \
  --example qwen_logits --example qwen_generate --example tokenizer_check
cargo test --offline --locked --features decoder,tokenizer
.tools/reference/bin/python scripts/compare-qwen.py
.tools/reference/bin/python scripts/long-context-qwen.py
.tools/reference/bin/python scripts/check-generation.py
.tools/reference/bin/python scripts/check-tokenizer.py
```

After installing the Linux compilation targets listed below,
`./scripts/check-inference.sh` runs the complete host workflow, including these
checks, cross-compilation, embedded packaging, and embedded text validation.

The optional `oblivious-embeddings` Cargo feature implies `decoder` and replaces
token-indexed embedding lookup with a full vocabulary scan for every prompt and
generated token. For example:

```bash
cargo build --offline --locked --release --features oblivious-embeddings,tokenizer --example qwen_generate
cargo test --offline --locked --features oblivious-embeddings,tokenizer
```

The default and current Nitro service remain direct lookup; the service has no
feature forwarding that enables this experiment. The scan supports native FP32, little-endian
FP32, and BF16 storage and selects embedding bits without floating-point
arithmetic. It allocates no additional heap storage. This is the simple per-token
scan, not batched prompt selection or fused output-projection selection.
It adds a full embedding-table read per token; performance has not been measured.
For valid IDs, source-level loop bounds and addresses are token-independent.
The scan body is formally verified for bounds, exact bit selection, and equality
of modeled initialization, logical access and loop-guard traces across tokens.
An attacker restricted to those observations cannot distinguish valid token IDs,
for fixed public dimensions; see [PROOF.md](PROOF.md) for the threat model.
The feature-specific wrapper and its composition with the decoder are not
included in the default decoder proof; that proof uses direct lookup.
The optimizer barrier is best effort: this does not guarantee constant-time
compiled code or hardware side-channel safety.
Binary validation for the deployed compiler/target remains necessary. It does
not hide prompt length, generation length, tokenization, or other decoder leaks.

The numerical reference is **Transformers 4.51.3 / PyTorch 2.7.1, CPU FP32 eager
attention**. Every compared logit must satisfy
`abs(rust-reference) <= 0.002 + 0.0002 * abs(reference)`; nonfinite values fail.
Token continuations must match exactly. Tokenizer reference versions and the
rest of the Python environment are pinned in
[scripts/reference-requirements.txt](scripts/reference-requirements.txt).

The integrated arithmetic is additionally checked against Transformers and the
previous decoder; see [the integration evidence](docs/native-arithmetic-integration.md).
The original baseline receipts below remain historical evidence for their recorded
sources and executables.

Historical evidence on macOS ARM64 (for each report's recorded inputs):

| Check | Coverage and result |
| --- | --- |
| [Original numerical reference](validation/qwen3-reference.json) | Eight cases, 240 positions, 36,464,640 logits, 64 continuation tokens. All pass; largest absolute error 0.000193. Repeated request is bit-identical. |
| [Full-context run](validation/qwen3-long-context.json) | Executes all 2,048 tokens; compares all 151,936 logits at 10 selected positions, including 2046 and 2047. All pass; largest absolute error 0.000480; all 10 top-1 choices match. |
| [Autonomous generation](validation/qwen3-generation.json) | 13 cases match the reference tokens and stop/error results, including EOS, output/context limits, invalid requests, repeated requests, and cancellation after partial output. Rust receives only prompt IDs. |
| [Request reuse](validation/qwen3-isolation.json) | Nine actual-Qwen histories match a fresh bounded text request exactly, including poisoned buffers, prior responses, rejection, and cancellation. Designated scratch/tails are checked after calls and cache after Drop. |
| [Tokenizer reference](validation/tokenizer-reference.json) | Exact agreement on 16,604 encoding cases, 6,564 decoding cases, and 16 chat-template cases. |
| [Embedded text executable](validation/embedded-reference.json) | Four complete text requests match Transformers exactly, including multilingual output and EOS, using Rust tokenization, embedded weights, generation, and UTF-8 decoding. |

These are finite empirical tests, not proofs of numerical correctness, Unicode
compatibility for all inputs, or confidentiality. The long-context test samples
logit positions; it does not compare all logits at all 2,048 positions. Its Rust
inference took 258.18 seconds with 2.66 GiB process peak RSS on the recorded host.
A [single sequential comparison](validation/cache-view-performance.json) measured
271 seconds for the scalar-cache process and 258 seconds for scoped views, with
bit-identical sampled logits. The roughly 5% wall-time improvement is one desktop
pair, without repetitions or a confidence interval. These are not enclave memory
or timing measurements.

The host validation helpers check checkpoint/converted-weight hashes and record
source and executable fingerprints. Reusing reference outputs additionally
checks input files, settings, package versions, and reference-script identity.
The current numerical, generation, full-context and embedded runs check their
assets before execution. Such metadata is build evidence, not remote attestation; see
[docs/embedding-review.md](docs/embedding-review.md).

Detailed generated fixtures are under `target/qwen-reference/`,
`target/qwen-long-context/`, and `target/qwen-generation/`. The host token APIs can
also be exercised directly:

```sh
target/release/examples/qwen_logits WEIGHTS.f32 INPUTS.txt OUTPUT_DIR
target/release/examples/qwen_generate WEIGHTS.f32 INPUTS.txt OUTPUT_DIR MAX_NEW CAPACITY
```

Each input line contains one request's space-separated token IDs. `qwen_logits`
writes next-token logit vectors; an optional fourth argument names a file of
selected zero-based positions. `qwen_generate` writes generated IDs and JSON stop
metadata per request; an optional final argument cancels at a specified callback
poll. These tools deliberately persist their inputs/results and are not serving
boundaries.

## Embedded-model executable

The safe decoder can borrow native FP32 weights or read little-endian weight
bytes directly, avoiding an alignment cast or a second model-sized resident
copy. The packaging path stores the checkpoint's original BF16 values losslessly
and reconstructs FP32 values on read; computation and caches remain FP32. The
packager checks that narrowing the expanded weights discards no nonzero bits.
`target/embedded/deployment-manifest.json` binds actual source/dependency hashes,
model/tokenizer hashes, build configuration and arguments, toolchain versions,
and the executable digest. The build rejects input changes during compilation.
This is local provenance evidence, not attestation or a proof of reproducible
binaries. See [docs/linux-validation.md](docs/linux-validation.md).

```sh
./scripts/build-embedded.sh
printf '%s' 'Name two planets.' | target/embedded/qwen-embedded 8
.tools/reference/bin/python scripts/check-embedded.py
```

The executable contains the model and tokenizer. Its host adapter reads one
bounded UTF-8 user message from stdin and writes the response to stdout. It uses
`std` and a separately reviewed unsafe linker-symbol reference in
[deployment/embedded.rs](deployment/embedded.rs); the library itself remains
safe `no_std` Rust. It is a demonstration of embedding and the text API, not an
enclave or IPC implementation. Linker sections, very large-image constraints,
and target-specific validation are documented in
[docs/embedding-review.md](docs/embedding-review.md).

The recorded macOS ARM64 artifact was **1,206,113,808 bytes** (about 1.12 GiB).
Its four embedded text cases reached a maximum child-process RSS of
**1,666,334,720 bytes** (about 1.55 GiB). Each ran on a worker requested with a
512 KiB stack; that is a configured stack budget, not a measured stack high-water
mark. These tests use the full-capacity cache allocation but short text requests;
the full 2,048-token numerical run above used the separate FP32 host harness.

The model has 596,049,920 unique parameters: 2,384,199,680 bytes as FP32 or
1,192,099,840 bytes in its original BF16 representation. Both full-capacity FP32
KV caches occupy 469,762,048 bytes. Tokenizer tables add 4,080,053 read-only bytes;
scratch, text buffers, stacks, loader/runtime, and protected-memory overhead are
additional. Storage accounting and host RSS do not establish a 4 GiB enclave
deployment budget.

## Library APIs and request lifecycle

| Features | Entry points |
| --- | --- |
| Default | `linear_predict`, `kernels::{matvec,argmax}`, `reset`, checked dimensions/cache coordinates, and the standalone verified storage/planner modules. |
| `decoder` | `Decoder::new` for native FP32 weights, `from_le_bytes` for FP32 bytes, `from_bf16_bytes` for original BF16 bytes, `step`, `reset`, and `generation::generate`. |
| `oblivious-embeddings` | Implies `decoder`; selects full-table embedding scans in `Weights::embedding`. Other decoder accesses and execution remain outside this experiment. |
| `tokenizer` | `encode`, `decode`, `TextDecoder`, `format_chat`, and checked scratch sizing. |
| `decoder,tokenizer` | `text::chat_bounded` with explicit `text::Limits`, caller-owned `text::Buffers`, and response storage; `text::chat` remains as a capacity-bound compatibility entry. |

Decoder constructors now take one `&mut [u32]` cache instead of separate K/V
float slices. Values preserve their FP32 bit patterns in checked records ordered
by token, layer, then K/V channel. Allocate cache and generated-ID storage with
`qwen3::workspace_plan` and split at its `output_start`; the host adapters show
this integration. The plan's byte budget excludes model data, decoder stack,
logits, tokenizer/text buffers, and platform overhead.

For the verified linear-model path:

```rust
use confined_inference::linear_predict;

static WEIGHTS: [f32; 6] = [1.0, 0.0, 0.0, 0.0, 2.0, 0.0];
let mut workspace = [0.0; 2];
let class = linear_predict(&WEIGHTS, 2, 3, &[1.0, 3.0, 2.0], &mut workspace)
    .expect("valid shape and finite scores");
// class == 1; all workspace cells contain +0.0 on return
```

`matvec` checks shapes before mutation, preserves extra output capacity, and
overwrites its entire result prefix. `argmax` returns the first maximum, treats
signed zeros as ties, accepts infinities, and rejects NaNs or empty input.
`linear_predict` requires exactly one workspace cell per row and clears the
entire workspace on every ordinary return, including errors.

The Qwen request APIs clear their designated buffers before reuse and at return.
`generation::generate` retains only successful token output; `text::chat` retains
only successful response text. Errors and cancellation discard partial output.
The decoder also resets on `Drop`; request guards handle Rust unwinding.
**Release builds use `panic=abort`**, so abort, process kill, and hardware failure
do not run cleanup. Input strings and any caller/transport copies remain the
caller's responsibility. Ordinary zero fills are logical clearing, not proof of
physical erasure of compiler temporaries, registers, or memory.

Model constructors check representation length; they do not authenticate
arbitrary supplied weights. A deployed service must establish artifact integrity
and private buffer ownership before calling these APIs, and constrain callbacks
and all transport behavior within its intended trust boundary.

## What the proof covers

Verus checks the scalar primitive contracts for bounds, integer overflow, loop
progress, shape errors, failure atomicity, output-tail preservation, allowed
float-operation traces, first-maximum selection under a specified bit ordering,
and reset. Proofs quantify over accepted sizes and arbitrary slice contents,
not only the demos or test corpus.

Native float arithmetic is represented by abstract relations, and decoder
determinism requires the explicit `native_float::native_model()` premise. Local
trusted specifications cover representation conversions, the value semantics
of `black_box`, and UTF-8 conversion. They do not assert numerical accuracy,
compiler correctness, or hardware timing properties. See [PROOF.md](PROOF.md)
for the complete trusted boundary and checked claims.

The decoder's actual K/V reads and writes pass through verified
`LayeredCache`/`KvCache`/`Session` operations. Its full transformer computation,
current-prompt prefill and selected-token feedback are checked against pure
models. Formatting/tokenization and text decoding compose with that result;
paired successful-output lemmas exclude old scratch/cache contents from the
released bytes. The concrete TEE producer imports these actual contracts and
connects them to the protocol's authenticated request and selected response.
See [service composition](docs/service-composition.md) for the exact theorem,
standard-library and cryptographic premises, and source-to-runtime bridge.

These are source-level content and logical-cleanup guarantees. They do not prove
physical erasure, constant-time machine code, metadata noninterference, absence
of every unmodeled external effect, or a TEE platform's security. `no_std` and
safe Rust alone do not establish those properties. The erasure audit and release
gate have separate [cleanup](tee/ERASURE.md) and [artifact](tee/RELEASE.md) scopes.

## Portability and remaining work

Runtime/reference testing and verifier execution cover macOS ARM64 and native
Linux AArch64, using Verus `0.2026.11.22.1ce6a59` and Rust `1.100.0`.
The Linux baseline at commit `5873bd8` passed the full suite in an Ubuntu 24.04
ARM64 VM with 4 KiB pages, including embedded text inference and ELF permission
checks. The release library with decoder and tokenizer also cross-compiles for
Linux x86-64 and AArch64:

```bash
source scripts/env.sh
rustup target add --toolchain 1.100.0 \
  x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu
./scripts/check-targets.sh
```

Linux x86-64 has cross-build evidence only. Other Rust targets and ARM64 kernels
with different page sizes remain unvalidated. Cross-compilation does not prove
target compiler/hardware behavior. Bootstrap has been exercised on macOS ARM64
and Linux AArch64. Upstream vstd emits warnings with this toolchain.

Run `./scripts/check-linux.sh` on a prepared native Linux host for numerical,
full-context, proof, embedded-executable, and ELF permission checks. It writes a
success receipt only after all checks pass. On Apple Silicon,
`scripts/check-local-linux.sh` provisions a workspace-local native Linux VM for
this suite. See [the Linux reproduction instructions and recorded evidence](docs/linux-validation.md).

The decoder, tokenizer, text lifecycle and attested service boundary are
implemented with conditional source proofs. For production, the operator must select and authorize the release,
distribute its trusted client policy, and complete [Nitro acceptance](tee/nitro/LIFECYCLE.md#validation-and-acceptance).
Reducing the remaining cryptographic, parser, native-adapter and compilation
assumptions is separate work in the [formal assurance plan](docs/formal-assurance-plan.md).
Historical receipts and new local evidence have distinct scopes; see the
[validation index](validation/README.md).
