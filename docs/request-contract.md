# Inference request contract

This is the selected contract for the inference stream. It permits plaintext in
private execution memory and releases the response to a trusted caller. It does
not claim that inference performs no writes: inference necessarily writes RAM.
The service must keep that memory inside its confidentiality boundary and
encrypt responses before sending them outside it.

## Boundary and permitted release

The service inference entry point is `text::chat_bounded_checked`;
`text::chat_bounded` wraps it with an unwind cleanup guard for library callers.
Its inputs are immutable model and tokenizer tables, the current system/user
text, explicit resource limits,
generation options, a cancellation callback, and exclusively borrowed request
buffers. All input text and all supplied buffers must already be private. The
decoder owns its private mutable working state for the duration of the call.
Private execution also includes the stack, registers, and compiler temporaries;
the implementation cannot promise that every transient copy resides in a
caller-named slice.

On success, the function returns a UTF8 response in `output[..completion.bytes]`
and leaves the rest of that output slice zero. Completion metadata contains the
generated token count and stop reason. The designated temporary buffers and
decoder state are logically cleared. On rejection or cancellation, no response
prefix is retained: the complete output and all designated temporary state are
cleared. The public compatibility wrapper also clears them on Rust unwinding;
the checked inner function has an ordinary-return contract. Cancellation returns
zero bytes and tokens. An
ordinary context or output limit is a successful, possibly truncated response.
Immutable input strings remain caller-owned; this API cannot erase them.

The authorized plaintext release is to the trusted owner of the output slice,
inside the same private domain. That owner is responsible for binding the result
to the authenticated request and encrypting it before IPC/network release. The
inference library does not implement authentication, encryption, attestation,
IPC, filesystem operations, or logging. A `no_std` build alone does not establish
those service-level properties.

For the external observer, timing, memory-access patterns, and ciphertext/response
length are permitted leakage in this version. Completion/error values are
private results for the service to encode in its authenticated encrypted reply;
exposing additional plaintext diagnostics is not implied by this contract.

## Request isolation target

For fixed weights, tokenizer tables, platform floating-point behavior, current
input, limits, options, and cancellation decisions, the current request's
response and status should be independent of earlier requests and previous
contents of reusable request buffers. Its elapsed time is outside this target.
Only initialized state from the current request may be used in cache reads.

Successful response bytes remain available to the trusted caller until it
consumes and clears them. That retention is intentional. The caller must not
hand the next tenant an old output buffer before the new request has initialized
it, and must manage the lifetimes of its own input copies and transport buffers.
The inference entry initializes its designated buffers even on a rejected call.

The checked inference path now establishes successful-content independence:
equal current inputs, immutable model and public capacities yield the same
successful response bytes, regardless of earlier scratch/cache/output contents.
The concrete producer extends this to the complete response record when status
also agrees; non-success bodies are empty. Arbitrary cancellation callbacks can
prevent success, and their effects are a separate adapter obligation. The proofs
do not claim equal status or availability for arbitrary callback schedules. See
[service composition](service-composition.md) and
[observable confidentiality](observable-confidentiality.md).

## Bounds and API

`text::Limits` has three independent public limits:

| Field | Meaning | Enforcement point |
| --- | --- | --- |
| `max_input_bytes` | Combined UTF8 byte length of system and user text | Before formatting or tokenization |
| `max_prompt_tokens` | Entire tokenized prompt, including the chat template | Before invoking generation |
| `max_output_bytes` | Maximum decoded UTF8 response length | During decoding into the retained output |

`generation::Options::max_new_tokens` bounds generated token count separately.
The decoder capacity bounds prompt plus returned tokens. A limit does not enlarge
a caller's buffer: insufficient storage still rejects the request. A decoded
response that exceeds its byte limit is discarded in full, not partially
returned. Overlong input returns `TextError::InputTooLong`; too many prompt tokens
returns `TextError::PromptTooLong`. Other capacity errors retain their tokenizer
or generation error type.

The tokenizer's NFC ordering and BPE can take quadratic time. Fixed byte limits
bound this work, but do not imply constant time or a measured worst-case deadline.
Limits must be service policy; accepting arbitrary allocation sizes or limits
from a client does not provide an operational resource bound. The cancellation
callback is polled by generation, not during tokenization or a forward pass.

The older `text::chat` entry remains available for compatibility. It bounds the
formatted prompt, prompt token storage, and output through the supplied buffer
capacities. The formatter rejects an oversized template before tokenization.
It does not impose a separate service policy on raw input bytes. New service
integrations should use `chat_bounded` with fixed limits.

The template is single-turn non-thinking Qwen chat. Literal control-token
spellings in user text are recognized just as in the reference tokenizer. This
contract does not assert that system instructions override untrusted user text,
that responses are semantically safe, or that the model cannot echo its input.

## What is proved and what is tested

| Component | Evidence and scope |
| --- | --- |
| `Session` | Verus proves the readable prefix contains exactly the words appended since the latest `begin`; errors preserve that history; `finish` revokes reads and logically zeroes every backing word. |
| `KvCache` | Verus proves fixed-width record bounds and indexing through the initialized current-request history. |
| `LayeredCache` | Verus checks token/layer append order, position advancement, bounded initialized reads, scoped immutable record views, and reset/finish invariants around the underlying records. |
| `request_isolation` | Verus checks the actual decoder reset helper and equal storage observations for the same operation/write trace across unrelated previous backing contents. This premise does not prove that the complete inference path produces the same trace. |
| `layout::plan` and `qwen3::workspace_plan` | Verus checks the designated cache/output/scratch word layout and byte-budget arithmetic. This excludes model data, execution stack, and runtime overhead. |
| Decoder integration | The actual 28-layer `Decoder::step` refines the exact current-token/model/cache algorithm under `native_float::native_model()`. Checked reset and paired-execution proofs exclude old scratch state from successful logits. |
| Generation integration | `generate_checked` proves current-request greedy selection, feedback and stop behavior, with zero output on errors/cancellation and ordinary-return decoder/logit cleanup. The public wrapper's unwind guard is tested ordinary Rust. |
| Text/tokenizer lifecycle | Actual formatting, normalization, BPE, decoding and `chat_bounded_checked` refine explicit algorithmic models and prove designated ordinary-return cleanup. Upstream compatibility, universal UTF-8 validity of repaired output and unwind behavior have separate test evidence. |
| Concrete service producer | The actual bounded decrypted request selects the checked text call. Successful bodies are uniquely determined by that request/model/public capacities; equal status gives equal complete response records across prior histories. |
| Service output and lifecycle | Checked protocol effects, approved endpoint capabilities, one-shot nonce budgets and the guest controller support the conditional symbolic confidentiality theorem under named crypto/native/platform premises. |

The normal Rust library forbids unsafe application code. Its proof annotations
are erased in executable builds. The concrete model host has a separately
reviewed unsafe borrow of an immutable linker-provided weights symbol; see
[embedding review](embedding-review.md). These boundaries do not prove a compiler
correctness theorem or machine-code information-flow property. The decoder
refines its specified algorithm; that does not prove mathematical accuracy,
model quality or agreement with an independently specified ideal transformer.

The text lifecycle test replays 96 seeded histories against fresh runs,
including normal completion, backend error, invalid generated IDs, cancellation,
callback unwinding, and prompt-policy rejection. Its private backend deliberately
depends on mutable state and checks initialized buffers, so omitted resets and
stale contents can change the result. This exercises the text composition without
loading model-sized weights. Separate model-reference tests cover real decoder
outputs.

The real-Qwen history runner additionally exercises nine poisoned-buffer and
prior-request scenarios through `chat_bounded`. See [scoped cache views and
isolation](cache-views.md) for the exact proved and tested boundaries.

Tokenizer tests compare 512 seeded arbitrary byte streams to Rust's independent
lossy UTF8 decoder, including incremental decoding and exact/short capacities.
Another 128 seeded Unicode inputs exercise five capacity configurations each,
comparing clean and poisoned scratch histories. Inputs to `encode` are valid
Rust strings; malformed UTF8 is exercised through byte-token decoding.

## Required service assumptions and excluded guarantees

The trusted service must keep input, output, scratch, decoder storage,
stack, and any copies in the configured private domain. The model weights are
public but their immutable approved identity must be preserved. The implemented
service attests its endpoint, binds requests and responses to the encrypted
session, enforces resource limits, and encrypts the authorized response. It does
not establish an external caller identity or tenant authorization policy; a
deployment requiring those must add them. Its cancellation callback must
implement only the approved cancellation behavior; an arbitrary callback can
perform I/O or access data it
captured independently of this API. Fixed model artifacts and the accepted
executable/configuration must be bound to the platform's attestation policy.

The runtime/allocator, compiler/toolchain, CPU, TEE implementation and narrow
native service adapters remain assumptions. The checked service composition
reduces the amount of application logic inside that trusted boundary. Which
OS components belong inside that boundary depends on the selected TEE profile;
an untrusted host OS is not automatically included among the trusted components.
The platform must establish the private-memory premise used by this contract.
The deployment must validate plaintext logging, swap, crash dumps, host-visible
shared memory, debug access and transport-copy handling. The Nitro adapter
implements descriptor/dump hardening and one-shot failure handling; actual
hardware acceptance remains outstanding. The standalone stdin/stdout example
is a validation harness and does not enforce these deployment obligations.

Logical zeroing means the designated memory cells contain zero at the specified
Rust boundary. It does not prove physical erasure of registers, compiler-created
copies, allocator remnants, or hardware buffers. Checked cleanup runs on normal
return; compatibility guards cover Rust unwinding. Neither runs on abort, process termination, or
power loss. Release builds use panic abort, so deployment failure handling must
discard the private instance without releasing its state. Timing/cache/page-fault
side channels, speculative execution attacks, physical remnants, availability,
and inference mathematical correctness are excluded from this version's claim.

Run the inference proof and lifecycle tests from Bash:

```bash
source scripts/env.sh
cargo test --offline --locked --features decoder,tokenizer
./scripts/verify.sh --triggers-mode silent
```

See [ISOLATION.md](../ISOLATION.md) and [PROOF.md](../PROOF.md) for exact storage
and verifier assumptions, and [README.md](../README.md) for model-reference and
deployment validation commands. The complete service proof and regression gate
is documented in [tee/RELEASE.md](../tee/RELEASE.md); the host inference runner
does not replace that release gate.
