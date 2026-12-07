# Current-request output and encrypted release

The prototype checks the actual executable path from the current text request
through formatting, tokenization, greedy generation, the concrete decoder,
text decoding, and protocol response selection. The guarantee concerns the
**content of successfully released responses** and empty non-success bodies.
It is conditional on the explicit arithmetic, standard-library, cryptographic,
compiler and platform premises below. It is not a whole-machine side-channel,
physical-erasure or model-quality theorem.

## Executable refinement chain

| Actual production component | Checked relationship |
| --- | --- |
| `Decoder::from_bf16_bytes` | The immutable model view is the exact BF16 interpretation of its supplied bytes; subsequent calls preserve that model. The loader authenticates those bytes separately. |
| `Decoder::step` | The complete 28-layer computation produces the model's exact raw logits for the current token, weights and initialized current-request cache, under `native_model`. |
| `generation::generate_checked` | Resets prior decoder/output/logit state; calls actual decoder steps for the prompt and selected-token feedback; returns the unique first-maximum greedy prefix with exact EOS/output/context stop conditions. Errors and cancellation clear the output, and ordinary returns clear decoder/logit state. |
| `format_chat`, `encode`, `decode` | Formatting, normalization, table lookup, BPE and the explicit UTF-8 repair algorithm refine pure current-input models with fixed compiled tables and public capacities. These request wrappers retain the exact successful prefix with a zero tail and clear output on error; `encode` clears its scratch. `decode` creates fresh incremental decoder state. |
| `text::chat_bounded_checked` | Enforces input/prompt/output limits, composes the actual formatter, tokenizer, generator and decoder calls, and clears every designated scratch buffer on ordinary return. |
| `confined-producer::Producer` | Parses the exact decrypted ZNR1 request, uses its bounded token budget and UTF-8 user bytes, supplies the fixed service policy, and discharges the real boundary `Handler` contract. |
| `confined-boundary` orchestration | Checks the exact offer, canonical hash inputs, authenticated policy and Noise binding; carries that session through handshake completion; opens the current encrypted record, validates it, invokes the concrete handler, selects only that completed result, and seals the exact response. Client request/response paths bind role, request ID and empty error bodies. |
| `confined-producer::service::serve` | Instantiates the network-effects theorem with the actual Producer: at most one invocation; each emitted response uses the same session that authenticated the receive-buffer prefix and contains its permitted current-request result. Every failed-write prefix remains covered. |

These cleanup and request-isolation contracts belong to the request wrappers.
Standalone normalization/BPE helpers retain workspace, and incremental
`TextDecoder::push` intentionally depends on its pending state until reset.
The decoding proof refines its explicit repair algorithm; equivalence to
Rust `from_utf8_lossy`, universal UTF-8 validity of its result, and equivalence
to the upstream tokenizer are not separate formal theorems. Reference and
decoder tests provide compatibility evidence.

The producer lives in its own crate so its proof imports the same inference and
boundary contracts used by the runtime. `tee/producer/verify.sh` verifies and
exports both dependencies from current sources, then checks the concrete trait
implementation. An arbitrary Rust callback satisfying only the erased trait
signature does not acquire this theorem. The Nitro service calls
`protocol::serve_model`, which calls the checked `confined_producer::service::serve`
with this concrete implementation. The generic `serve_producer` remains a
compatibility interface and does not establish arbitrary handlers' semantics.

At startup the worker authenticates an owned copy of `/model.bf16` against
the manifest's model digest. The worker borrows the immutable artifact's bytes,
and its workspace passes that slice to the checked producer constructor. The
startup proof composes the same loader, byte accessor, constructor and service.
The native forwarding calls are covered by source-inventory checks. The decoder weights equal the BF16 interpretation
of exactly the bytes received during the load. The model field in every
attempted offer (bytes 68 through 99) equals the hash of those bytes, and every
attempted encrypted response uses those weights. Load and constructor failures
produce no application protocol reads, writes or model invocations. The native
worker accepts a socket before constructing the producer. If the client
approves this same offer, its expected model digest equals the digest of the owned bytes.
Native file reads, protected allocation, SHA-256, manifest decoding and the
origin of the client's deployment policy remain explicit premises. [Startup proof](../tee/producer/src/startup.rs)

On a successful service return, the received stream appends four complete
length-prefixed frames. These carry the bound challenge, the initiator handshake,
the exact ciphertext opened for the producer, and the digest of the encrypted
response. The producer adds one invocation to its call history, with the body
of that opened request, the generated output buffer and its completion status.
That same invocation selects the sealed response's ID, status and body.
If response writing or receipt reading fails after an encrypted emission is
attempted, the invocation and response still match, and the public output is a
prefix of the permitted writes. The four-frame input equality applies on
success. [Service endpoint](../tee/producer/src/service.rs)

The paired verification driver runs the service and the client on their supplied
I/O streams. It constructs the sender witness from the actual producer history
and the terminal server read without requiring a model-output premise. The
client driver takes its opened response from the accepted network frame.
Given the matching responder send identified by the
packet-origin correspondence, its receipt hashes that responder ciphertext
and its opened plaintext is the permitted result of the responder's model
invocation. This includes a partial receipt write. The join uses the
ciphertext, plaintext, session and transcript fields shared by the two events.
The client and service fields supply the origin witness independently of digest equality. Applying the computational
correspondence to an actual machine execution still requires the packet game's
source and primitive interpretation. [Client receipt proof](../tee/producer/src/client_receipt.rs) · [Packet-origin model](../proof/noise-packets/README.md)

`generation_verified::success_unique`, `text::success_unique`, and
`confined_producer::successful_body_unique` give relational consequences:
with the same current request, immutable model and public capacities, any two
successful runs release the same bytes, independently of old scratch/cache/output
contents. Cancellation callbacks can suppress success but cannot choose a
different successful body. Status, timing, lengths, availability and callback
side effects are not included in this content-only equivalence. The later
`response_independent_of_history` theorem compares the full protocol response
record when status agrees, including empty bodies on non-success; it does not
force equal outcomes under differing cancellation decisions.

## Explicit trust boundaries

- `native_float::native_model()` is a required environmental premise for native
  arithmetic. It is not asserted by a trusted application body. See
  [compiler/hardware bridge](compiler-hardware-bridge.md).
- Verus/vstd, its SMT encoding/solver, Rust references and the compiler/linker
  remain trusted. The additional small standard-library specifications live in
  `proof/stdlib/src/lib.rs`. They describe missing standard APIs, not tokenizer
  implementation. The verifier exports that audited premise crate without
  `--no-cheating`, then checks the actual application bodies with `--no-cheating`.
- SHA-256, secure randomness and individual curve/signature/AEAD operations
  remain named primitive contracts. Checked certificate/COSE acceptance and
  production NK code compose their exact inputs, outputs and session relationships;
  they do not prove those primitive implementations. See the
  [boundary proof](../tee/boundary/PROOF.md). The separate
  [implementation reuse track](../proof/crypto-reuse/README.md) has passing
  ChaCha20-Poly1305 and ARM64 X25519 candidate replays, with SHA-2 incomplete;
  those artifacts are not selected by the current production adapter and do not
  discharge its primitive, linkage or erasure premises.
- The model loader's exact-copy/digest/EOF decisions and NSM entropy copying,
  wipe calls and poisoning are checked. Their native single-operation primitives,
  executable/tokenizer authentication, fixed allocation policy, entropy quality,
  polling callback and OS/I/O adapters remain reviewed integration boundaries. The constructor's byte-provenance theorem
  does not independently prove that a supplied model was operator-approved.
  The separate [native-wipe checker](../proof/native-wipe/README.md) certifies
  the linked cleanup helper and Noise adapter when its fresh replay passes.
  A separate replay proves both HMAC pads zero from caller entry to normal
  return under hash domain, return and frame premises. Discharging those
  premises and connecting other caller and lifetime obligations remain open.
- The deployment must provide private memory and genuine measured execution,
  trusted client policy, a correct guest kernel/bootstrap and no live-state
  snapshots or reuse. Nitro hardware acceptance remains necessary.

The ordinary public `generation::generate` and `text::chat_bounded` APIs retain
an unwind cleanup guard for compatibility. Their checked inner functions perform
all normal-return cleanup. The service is built with panic-abort; source proofs
do not assume destructors run after abort. Wiping designated logical state is
separate from physical erasure; see [the erasure inventory](../tee/ERASURE.md).

## Evidence and release

Run the default root proof, the boundary proof, and the concrete producer proof.
The release gate also runs executable mutation checks: temporary changes that
substitute requests/tokens/model inputs, retain stale/error output, bypass policy
or select the wrong prefix must fail actual proof obligations. Parse errors,
type errors, dependency failures and timeouts do not count as proof rejections.
Runtime/reference tests supplement these universal source contracts.

[Release receipts](../tee/RELEASE.md) bind source and dependency bytes, feature
configuration, tools, exact checks, logs and produced artifacts. Production
packaging requires an operator-pinned signing key and the real-model check.
Unsigned local evidence does not authorize deployment. [Internal independent
source reviews](service-composition-review.md) are recorded as such; no external security audit, compiler
correctness proof, reproducible EIF or Nitro hardware validation is implied.

## Observable effects and lifecycle extension

The [conditional confidentiality extension](observable-confidentiality.md) adds
checked network framing/orchestration, approved client release capabilities,
one-shot transport nonce budgets, the actual guest lifecycle controller,
full-response record independence, and a symbolic observer theorem. Its native
adapter and real-to-ideal cryptographic premises are explicit. This extends the
earlier response-content proof; it does not establish side-channel resistance,
physical erasure, or a computational security proof of the complete service.
The separate [CryptoVerif NK models](../proof/noise/README.md) supply conditional
protocol results; their concrete primitive instantiation and composition with
all service observations remain open.

The [documentation map](README.md) links the API, proof and deployment guides.
The [stronger formal assurance plan](formal-assurance-plan.md) identifies the
remaining implementation, cryptographic and compiled-execution refinements.
