# Privacy scope and limitations

This document defines the privacy target, exclusions, and limits of the implemented
inference and Nitro service. [PROOF.md](PROOF.md) describes the inference contracts;
the [service claim inventory](docs/observable-confidentiality.md) distinguishes
machine-checked properties from crypto, adapter and platform assumptions. The
[formal assurance plan](docs/formal-assurance-plan.md) describes future work to
reduce those assumptions. Nitro deployment acceptance remains outstanding.

## Intended privacy boundary

Subject to an explicitly approved platform profile, the untrusted parent OS,
host processes, relay and network must not directly access request or response
plaintext, keys, or private intermediate inference state. Other clients must not
obtain previous clients' request state or responses. For the Nitro backend, the
isolation hardware/firmware/hypervisor, AWS attestation PKI, measured guest kernel
and bootstrap are trusted, along with the build chain, runtime and crypto
dependencies. This is not protection against compromise of those trusted
components or misuse of a trusted signing authority.

The trusted boundary contains session termination, parsing, tokenization,
inference, generation, response encryption, and request memory management.
The client and its evidence verifier are trusted endpoints. The host transports
ciphertext and public artifacts only. Public model weights are not secrets.

Integrity is required insofar as it supports privacy: authenticate the deployment,
model/tokenizer/configuration, session endpoint, and messages; isolate state;
reject replay within a session; prevent host modification of private execution
state under the platform's protection model. This is not a separate promise of
correct answers, model quality, or verifiable numerical inference.

## Explicit exclusions

- **Denial of service and availability.** The host may stop, delay, restart,
  disconnect, or refuse to run the service. No uptime, completion, fairness, or
  cancellation-latency guarantee is required. Failure must nevertheless preserve
  privacy; resource bounds remain necessary for memory safety. A new invocation
  must use a fresh enclave memory epoch. Restarting a secret-bearing service in
  the same epoch is prohibited by the lifecycle assumptions.
- **Side channels and metadata.** No constant-time or access-pattern-oblivious
  claim. Timing, page/cache access, scheduling, ciphertext length, traffic volume,
  connection identity, and resource usage may be visible. Token-indexed embedding
  access, tokenization, and early stopping need separate analysis for any stronger
  claim. Such observations may reveal sensitive content; this scope does not
  promise that observers cannot infer plaintext indirectly.
- **Physical attacks outside the platform profile.** No universal protection
  against invasive probing, fault injection, compromised silicon, or unsupported
  firmware. Each backend must enumerate its hardware and firmware assumptions.
- **Compromised trusted endpoints or software.** Client compromise, compiler or
  dependency compromise, exploitable enclave bugs, and vendor attestation-root
  compromise are not solved by the TEE boundary. Pinning and review reduce risk;
  they do not prove the trusted code correct.
- **Global rollback resistance and exactly-once execution.** No persistent
  conversation state, sealed request history, or cross-restart exactly-once
  guarantee is planned. This exclusion does not permit session-key/nonce reuse
  or unsafe restoration of live sessions. Unsupported snapshots, migration, and
  resume must be prohibited. The current backend implements no live-session
  restore or migration path; a future design would need its own freshness proof.
- **Client-side retention and voluntary disclosure.** The client may retain its
  prompts and outputs. Model responses can repeat the current client's prompt.
  No prompt-role isolation, model-policy, or training-data privacy claim is made.

## Optional embedding experiment and future metadata mitigations

An experimental `oblivious-embeddings` Cargo feature now provides a full-table
embedding scan per prompt/generated token with bitwise selection. It removes
the direct token-indexed lookup at source level. Its scan body is now verified
for bounds, exact selection, and token-independent modeled initialization,
logical access and loop-guard traces. An attacker restricted to those observations
cannot distinguish valid token IDs for fixed public dimensions (see
[PROOF.md](PROOF.md#oblivious-embedding-extension)). Compiler transformations and
hardware observations still need validation; this is not a complete side-channel
noninterference proof. The Nitro service does not enable the feature. It does not
implement the length or timing mitigations below, which remain outside the agreed
prototype scope.

The following are candidate fixes, not implemented or validated guarantees. They
could narrow the side-channel and metadata exclusion for a specified public
request size, response size, and execution budget:

- **Prompt length:** pad requests on the client before encryption to a fixed
  size or public size bucket, keeping the true length inside the encrypted
  payload. Hiding token count also requires padded computation; transport padding
  alone does not hide tokenization or inference work.
- **Response length:** return fixed-size encrypted responses, or fixed-size
  streaming records with encrypted real/dummy indicators and completion metadata.
  Continue padding through the public transmission budget after logical EOS.
- **Streaming timing:** buffer output and release padded records on a public
  fixed schedule, including dummy records when no token is ready. A simpler first
  option is a buffered, padded response released at a scheduled time. The policy
  must also cover budget exhaustion and missed deadlines without revealing secret
  progress. A malicious host can still delay or suppress delivery.
- **Computation length:** evaluate fixed or bucketed sequence dimensions and a
  fixed generation-work budget, with dummy work after logical completion. Fixed
  tensor sizes alone do not establish secret-independent execution or memory
  access; masks, tokenization, cache operations, and output selection also need
  review under the chosen observation model.

Padding should preserve the logical inference semantics: exclude padded entries
from attention, preserve real-token positions (including RoPE positions), select
logits from the logical last token, and maintain the logical KV-cache contents
and generation state. Dummy work must not change returned tokens, stopping rules,
or the random-number stream used for real sampling. Appending ordinary tokens
or shifting positions without these safeguards can change the result. Different
floating-point execution shapes may still produce numerical differences and
occasionally different generated tokens; equivalence needs validation. Public
budgets must accommodate the supported logical context and output limits rather
than silently truncate them.

Connection identity, request occurrence, chosen public buckets, and host-induced
delays remain observable. These candidates do not resolve other cache, page,
speculative-execution, or hardware side channels. Their bandwidth, latency, and
compute costs remain to be measured.

## Storage, diagnostics, and erasure

The service must not deliberately persist plaintext, keys, prompts,
tokens, logits, KV state, or responses in logs, traces, crash reports, dumps,
host files, or shared buffers. Host-side disabling of dumps or swap is not a
security boundary against a malicious host. Any paging must preserve platform
confidentiality and integrity; plaintext paging outside the boundary is forbidden.
The implemented service disables dumps and dumpability, redirects standard
descriptors, closes other inherited descriptors before secrets, and serves at
most one request. Its checked controller requires private memory to remain
protected even after failed teardown. The actual guest/bootstrap configuration
must satisfy those contracts; see [lifecycle acceptance](tee/nitro/LIFECYCLE.md).

Logical clearing means designated buffers have been overwritten in the program's
memory model. Even optimizer-resistant clearing does not establish physical
erasure of registers, spills, caches, compiler copies, or media. Abort, kill,
and power loss may prevent cleanup from running. Privacy after abrupt termination
depends on the documented platform protection and teardown behavior, not on Drop.

Ciphertext can be retained indefinitely by the host. No unconditional future
unrecoverability claim is made. Session design must use ephemeral keys and avoid
persisting traffic secrets, with cryptographic assumptions documented separately.

## Current evidence and gaps

The code includes the full decoder/tokenizer/generation/text path, concrete
producer, encrypted attested channel, client verifier, one-shot Nitro service,
relay and release tooling. Source proofs check current-request content dependence,
protocol release decisions, application nonce-use limits, allowed network effects
and lifecycle sequencing. The observer theorem is symbolic: the correspondence
between real cryptography and its ideal model is an assumption. Native effect,
loader, crypto and attestation adapters are reviewed boundaries, not verified
implementations merely because they implement a Rust trait. The checked
attestation envelope/document/claim/signing-byte routines, restricted certificate
path and acceptance, stream loops, model loader and entropy loops narrow those
boundaries. Production NK scheduling and byte expressions are checked separately.
Native curve/signature arithmetic and individual transfer/allocation/hash/device/wipe
operations remain trusted. The full computational service simulator and
whole-executable preservation proof remain unfinished.
The [assurance components](assurance/README.md) add receipt, computational Noise
profile and compiled-arithmetic results without completing the end-to-end
cryptographic, implementation or full-executable proofs.
Local replays also accepted the pinned upstream x86-64 ChaCha20-Poly1305
and ARM64 X25519 proofs; SHA-2 replay remains resource-incomplete. Those
certificates do not cover the current linked production crypto implementations.
The [application proof checklist](assurance/APPLICATION-PROOF.md) states the
remaining integration and composition criteria.

Local software evidence includes the encrypted real-model route and Linux static
cross-builds. It does not include a genuine Nitro launch or accepted production
EIF. The remaining prototype work is signed packaging, trusted client-policy
distribution, real attestation and lifecycle qualification, and memory-capacity
measurement. Hardware tests do not prove the compiler, crypto implementations or
complete physical erasure. Historical reference data and commit-bound proof
evidence are described in the [validation index](validation/README.md).

At 2,048 tokens the FP32 KV cache occupies 469,762,048 bytes. Weights occupy
2,384,199,680 bytes as FP32 or 1,192,099,840 bytes in the BF16 representation used
by the service. The EIF's model storage and the service's private model copy
coexist, in addition to tokenizer data, scratch, stacks, executable and guest
runtime overhead. Neither a 4 GiB budget nor the launcher's initial 6 GiB allocation
has been validated on Nitro.

## Platform portability

The request protocol, lifecycle contract, and client policy abstractions can be
shared across backends. Evidence formats, launch measurements, protected memory,
runtime, teardown, and trusted components are backend-specific. Nitro is the
implemented backend; it trusts its measured guest OS while excluding the parent
OS. The repository does not implement an application-only enclave backend or
silently extend the Nitro assumptions to another platform.
