# Plan for stronger formal assurance

This is the full work plan; it does not claim that every phase is complete.
The [implementation status](../assurance/README.md) records the first completed
slices: security-experiment specification and trust inventory, checked COSE
envelope/payload/claim/signing-byte parsing and restricted certificate paths, stream loops, authenticated model
loading and entropy handling, checked NK scheduling and concrete service-effect
composition, receipt reduction, a computational Noise profile proof, and compiled
arithmetic checks for macOS ARM64 and Linux ARM64. It reduces the
software assumptions behind the [current confidentiality proofs](observable-confidentiality.md)
while retaining explicit hardware and guest-OS assumptions. The starting release
evidence is commit `2f5991e`: 402 inference/text, 107 boundary, and 9 concrete
producer proof obligations, with 26 release-check groups. That receipt covers
its recorded source snapshot, not subsequent edits or the separate embedding
work. Proof counts measure the checked snapshot; they do not measure security
strength or the size of the trusted computing base (TCB).

For a concise current checklist, see [Full application proof](../assurance/APPLICATION-PROOF.md).
The [2026-11-27 evidence summary](../assurance/evidence/crypto-reuse-2026-11-27.json)
records a later 40-group local gate, four accepted ChaCha20-Poly1305 theorem
comparisons, two accepted ARM64 X25519 theorems and an incomplete SHA-2 replay.
That gate allowed dirty source and omitted real-model acceptance; it is separate
from the older clean, real-model baseline above. Neither establishes the full
application theorem.

The recommended order is to specify the composed theorem and inventory the TCB,
then verify the attestation and native adapter implementations in parallel with
a computational cryptography pilot. Primitive implementation proofs and the
compiled-artifact bridge follow their own pilots. Finish by composing the
results and requiring the evidence in the release gate. Nitro acceptance can
proceed alongside this work; it cannot discharge software proof obligations.

## Target theorem and unchanged scope

The current `confidentiality::checked_trace_confidentiality` theorem proves
symbolic non-deducibility for the checked emission trace under an assumed
real-to-ideal cryptographic interpretation. The stronger target is a refinement
of the **actual approved executable** to a specified ideal service, with a
quantified computational bound on the gap.

Define an ideal functionality `F` that authenticates an approved service and
deployment, accepts one request per enclave lifetime, gives each client only
its own permitted response, and provides no access to another client's request,
intermediate state, or channel keys. It may reject, cancel, fail, or stop. Define
an explicit leakage interface `L` for the already permitted observations:
public model and deployment information, public attestation fields, traffic
lengths and timing, scheduling, access patterns, resource use, and availability.
Record exactly which observable statuses and connection failures belong to `L`.
Equal-status response-history independence remains the existing claim;
availability does not become deterministic success.

For each efficient classical active adversary `A` controlling the host/relay and other
clients, construct a simulator `S` using only `F` and `L`. For every admitted
environment `Z`, the intended theorem is of the form:

```text
| Pr[Z interacts with Real(approved artifact, A) and outputs 1]
  - Pr[Z interacts with Ideal(F, L, S) and outputs 1] |
    <= epsilon(time, sessions, hash queries, ciphertext bytes, forgery attempts)
```

The security experiment must specify honest endpoints, session identities,
adaptive interleaving, corruption restrictions, and all query bounds before
this statement is a theorem. `S` must be constructed and its simulation proved;
declaring that the deployed channel is confidential would simply restate the
desired result as an assumption. The leakage interface must also be executable
or mathematically precise: unrestricted disclosure through a vaguely defined
"metadata" oracle would make the statement vacuous.

Within that experiment, prove these component claims and their composition:

1. Every application write, including any partial failure prefix, refines a
   permitted message of the same session. No other application output sink
   exists on the approved path.
2. Honest client plaintext is released only after authentication of the exact
   approved key, measurement, deployment, and binding, except for the explicitly
   bounded cryptographic bad events.
3. Each application nonce is used at most once under its direction's key,
   including failures. Distinct-session key separation and handshake counters
   have their own deterministic/probabilistic arguments.
4. Each finite lifecycle trace keeps possible residuals inaccessible until the
   platform disposes of the protected memory epoch. No shutdown liveness is
   required.
5. Responses to attacker-owned sessions depend on their current request and
   permitted public inputs, not another request's prior private state, subject
   to the existing equal-status condition.

Timing, metadata, access-pattern leakage, availability, physical attacks outside
the platform contract, compromise of trusted components, trusted-client
retention, and global rollback beyond the live-session assumptions remain
excluded. This plan does not add client access control, model-quality claims,
training-data privacy, or a guarantee that a client will not disclose its own
answer. The no-live-snapshot/no-secret-bearing-restart premise remains explicit.
The optional `oblivious-embeddings` experiment is not part of this target or a
new side-channel requirement; its feature-specific composition needs separate
evidence if later selected for a production profile.

## Starting TCB ledger

The source-linked [machine-readable inventory](../assurance/tcb.json) now
implements the initial Phase A ledger. Its validator tracks source coverage,
anchors, premises and dependency profiles; mechanical effect/call closure and
final artifact qualification remain outstanding. The table below describes the
broader obligations; current component completion is recorded below and in the
linked inventory.
An ordinary Rust implementation of a Verus trait does not discharge its ghost
contracts. Likewise, `--no-cheating` on application modules does not verify all
imported library specifications or code outside the verifier's scope. Verus
documents that `external_body` trusts a body against its specification in its
[attribute reference](https://github.com/verus-lang/verus/blob/main/source/docs/guide/src/reference-attributes.md).

| Boundary and present implementation | Obligation to discharge | Residual premise after the planned proof |
| --- | --- | --- |
| `tee/boundary/src/attestation_{der,path,acceptance}.rs`; `tee/nitro/src/verify.rs`; `tee/src/channel.rs`: `ClientPrimitives::verify_evidence` | CBOR/COSE, inspected DER, restricted path/profile/time checks and acceptance are checked. Finish native primitive and wrapper correspondence so only the resulting claims reach `client::Primitives::authenticated`. | AWS root/signing authority and claim truthfulness; trusted clock/root/policy distribution; primitive security |
| `tee/boundary/src/noise_nk.rs`, `tee/src/noise.rs`, native client/server claim/entropy adapters | Production NK state transitions, transcript/prologue/key binding, HMAC/HKDF and direction/nonce selection are now checked over single-operation primitives. Finish native primitive and computational typed-byte correspondence. | Named mathematical security assumptions, then separately verified primitive implementations |
| `tee/nitro/src/nsm.rs`, vendored NSM driver and `NsmResolver` | Exact entropy/attestation request serialization, response selection, copying, bounds, cleanup and error behavior | NSM device authenticity, entropy distribution, truthful attestation and device syscall semantics |
| `tee/nitro/src/protocol.rs`: `StreamIo`, `ReceiptHash`; pinned `vsock`, standard I/O and SHA-256 | Real reads/writes/flushes and hashing implement `effects::Io`/`effects::Hash`; failures preserve the exact observed prefix | Documented kernel socket/syscall semantics and primitive security |
| `tee/nitro/src/bin/service.rs`: `LinuxPlatform`, `run`, `harden_before_fork` | Syscall argument/result mapping, descriptor ownership, signals/fork/wait races, single session, and no hidden effect in setup, cancellation, errors or abort routes | Linux/Nitro isolation and syscall behavior, protected-memory persistence and disposal |
| `tee/src/artifacts.rs`, `tee/nitro/src/config.rs`, `tee/nitro/src/inference.rs`, service loader | Authenticated bytes are the same immutable model/configuration consumed by the producer; allocations and cancellation preserve the effect frame | Correct filesystem/syscall primitives before private copying, allocator/runtime contract; digest security |
| `tee/src/memory.rs`, vendored Snow/NSM cleanup, crypto dependency internals | Precisely located software buffers are cleared on stated paths; enumerate copies and lifetimes | No universal destructor execution after kill/abort; platform protection of residuals |
| `proof/stdlib/src/lib.rs`; `src/float_bits.rs`; `src/native_float.rs` | `from_utf8`, float representation/conversion contracts and `native_model()` match executable library/instruction behavior; classify any current `black_box` identity contract separately | Architectural arithmetic/OS control-state semantics until artifact validation; no timing guarantee from `black_box` |
| Verus/vstd/SMT, proof erasure, rustc/LLVM, linker, libc, dependencies and bootstrap | Identify every assumed specification, unsafe/FFI path and source-to-artifact step; prove supported refinements or retain them by name | Proof-checker/model soundness and any unvalidated compilation/runtime portion |

The `external_body` on the opaque `Utf8Error` representation is not an assumed
tokenizer implementation. The actual behavioral premise there is
`assume_specification[core::str::from_utf8]`. Track explicit native-float
hypotheses, `assume_specification`, `verus::trusted`, external bodies, and
unverified native trait implementations separately; a grep count of one
annotation is not a complete TCB inventory. Record the transitive selected
dependency and feature graph, including assembly and build-generated code.

## A. Freeze the claim, artifact, and proof interfaces

**Current status.** The security experiment, reviewed trust inventory and source/dependency
checks are implemented. Final target/artifact approval and mechanically verified
call/effect closure remain open.

**Work.** Select one production target/ABI and exact compiler/dependency profile.
Inventory both client and enclave paths, approved feature flags, bootstrap,
loader, callbacks, panic/abort handling, descriptor destinations, and proof
imports. Specify `F`, `L`, all observations, the memory-epoch model, and primitive
security games. Give each trust assumption an identifier, an owner, its source
locations, and a disposition: prove, narrow, or retain as a platform premise.
Separate normative specifications from existing test observations.

**Deliverables.** A versioned security experiment; TCB/call/effect graph; source
and artifact manifest; interface contracts shared by tracks B–F; a proof-tool
pilot report. Candidate new proof packages must be imported by the release gate,
not merely stored beside the production code.

**Acceptance.** Every path from secret input to an observable sink or unverified
call appears in the graph. Every current theorem maps to a target component;
every unmet obligation has a named entry. No evidence from a different source
snapshot, feature profile, or architecture is accepted as proof of this one.

## B. Verify attestation parsing and acceptance

**Current status.** The production envelope and signed-payload grammar, original-byte
claim extraction, timestamp arithmetic, COSE signing-byte construction, inspected
DER and restricted Nitro certificate path are checked. Acceptance composes them
into one authenticated-evidence witness. Production no longer uses a native
X509 parser or whole-path verification call. Hash/curve/signature arithmetic,
native wrapper correspondence and current NSM deployment acceptance remain open.

**Implemented work.** The checked modules enforce bounded reads, complete
consumption of the inspected structures, original signed spans, unique typed
fields, supported algorithms, PCR/binding rules and freshness. The certificate
validator handles the ordered pinned-root path, exact DER name equality, dates,
basic constraints, key usage, path lengths and optional key identifiers.
Unknown extensions, including unsupported name constraints, fail closed.
Each certificate signature receives the original TBS bytes; no whole-path
validity axiom remains. The accepted language is the explicit
[restricted Nitro profile](../tee/boundary/ATTESTATION-ACCEPTANCE.md).

**Remaining work.** Prove the selected SHA/P384/ECDSA implementations and native
output/clock/root wrapper correspondence, then compose that result into
`client::Primitives::authenticated`. Confirm the restricted profile on the
current deployed NSM evidence. The historical AWS sample checks a real signed
chain and COSE signature, but its application fields are not this protocol.
AWS describes its certificate validation requirements in the
[root-of-trust documentation](https://docs.aws.amazon.com/enclaves/latest/user/verify-root.html).

**Deliverables.** Executable parser/validator proofs, precise accepted-profile
specification, `VerifiedEvidence` construction theorem, and a refinement into
`client::Primitives::authenticated`. Existing signed fixtures and malformed
inputs remain compatibility and regression tests.

**Acceptance.** All accepted bytes have a unique approved interpretation and
the authenticated claims come from exactly the signed bytes. All implementation
branches satisfy the profile, including malformed/oversized inputs. Live Nitro
fixtures satisfy the same versioned profile; any required compatibility change
is reviewed and re-proved rather than weakening checks silently. Remaining
signature arithmetic and AWS authority assumptions are individually listed.

## C. Prove executable native wrappers and effects

**Current status.** The production stream loops, authenticated private model loader and
NSM entropy-fill/poisoning logic are checked over narrow primitives. Native
syscall/device/allocation/hash/wipe effects and remaining lifecycle/bootstrap
adapters still need implementation refinement. The separate
[native-wipe checker](../proof/native-wipe/README.md) certifies the linked
`clear_bytes` helper and Noise wipe adapter when its fresh replay passes. The entry-to-return
HMAC theorem proves both 64-byte pads zero under native hash domain, return
and frame premises. Production discharge of the premises, cleanup access
traces and other callers remain open.

**Work.** Move deterministic adapter logic into checked modules where practical;
leave individual OS/device calls behind local contracts. Prove the actual
`StreamIo` mapping for the selected stream implementation, including partial
writes and error propagation. Generic `Read + Write` is insufficient: a custom
implementation could log secrets while satisfying ordinary Rust types. Extend
the effect accounting through loader/hash/crypto/entropy/allocator/cancellation
calls, destructors and abort diagnostics so there is no unmodeled output sink.

Refine `LinuxPlatform` to a process/descriptor/signal model covering the
`SIGCHLD` reset, `close_range`, standard-stream redirection, parent-death race,
same-child waiting, failed kill, and failed poweroff. Prove the concrete
`session -> run -> serve_producer` composition preserves lifecycle and output
frames. Prove model/configuration authentication and immutable-byte identity
through the concrete producer. Verify NSM response dispatch and random-buffer
copy/cleanup without assuming that the device call verifies its caller's code.

**Deliverables.** Checked adapter implementations or separately checked
refinement proofs for each production adapter, an explicit syscall/device ABI,
and an end-to-end application-effect theorem. Keep arbitrary compatibility
callbacks outside the production theorem unless they acquire checked contracts.

**Acceptance.** Each native implementation discharges the contract consumed by
the existing proof; no contract says merely "the session does not leak."
Every remaining external primitive is a named syscall, allocation/library
operation or crypto primitive with local input/output/effect semantics. Signals,
abort and failed cleanup preserve confinement without claiming execution of a
destructor or eventual shutdown.

## D. Prove protocol cryptography and the byte-to-symbolic bridge

**Current status.** The [CryptoVerif NK models](../proof/noise/README.md) prove active
bit secrecy and injective message correspondences for one key and a separate
no-compromise model with independent keys/public contexts, with explicit
parameterized bounds. Exact-byte production differential
tests pass. Production now executes checked fixed-profile NK code: byte
construction and state transitions implement the actual handshake/transport
traits. Packet encoding and the X25519 clamping/removed-bits bijection are also
checked. Native primitive correspondence, fixed-hash instantiation and the full
service simulator remain separate obligations. The computational model's exact
context scope and current results are recorded in its own report. The receipt
postprocessing reduction is separately checked.

**Work.** Model the exact `Noise_NK_25519_ChaChaPoly_SHA256` profile, including
the per-enclave generated responder key, attested challenge/deployment binding,
empty handshake payloads, HKDF/transcript processing, direction keys, and one
application message in each direction. Use the
[Noise specification](https://noiseprotocol.org/noise.html) as a protocol
specification, not as evidence that Snow implements it.

Connect the checked NK byte expressions and native primitive implementations to
that model.
Cover key generation/clamping, peer-key validation and failure behavior,
handshake-internal nonces, partial buffer mutation, transition to transport,
and failure-before/after nonce advancement. Connect the exact state and byte
relations to `incoming`, `outgoing`, `accepts`, `emits`, `session`, and the
approval capability. Public-message origin must be proved from generation and
signed/handshake data flow; a correct length cannot authorize arbitrary private
bytes as public.

Use a computational proof to replace the broad real-to-ideal interpretation
with reductions to **named mathematical** DH, hash/KDF, AEAD and signature
security games, plus quantified RNG assumptions. State any random-oracle or
idealized primitive model explicitly. Include active interleaving, wrong keys,
replay, altered attestation/prologue, and attacker-owned sessions. Treat the
public ciphertext receipt as a deterministic function of already observed
ciphertext, and cover actual truncated frame prefixes by post-processing.

**Deliverables.** A checked game-based protocol proof; production NK refinement;
an interpretation/simulation connecting byte-level executions to the existing
ideal observer theorem; and an explicit bound with its domain of validity.
Separate challenge/key collisions, signature/hash/AEAD forgery, key agreement,
and entropy failures. For example, a uniform independent 256-bit challenge
source gives the birthday bound `q(q-1)/2^257`; that calculation does not imply
the same bound for clamped X25519 scalars or derived session keys. Derive those
terms from their actual distributions and reduction. Do not label the result
"128-bit security" without accounting for all parameters and reduction losses.

**Acceptance.** Machine-checked game hops compose to the declared bound and
simulation. The executable wrapper refinement shares the proof's byte encoding,
error behavior and state transitions. No unproved axiom states the target
channel confidentiality/authentication theorem. Primitive hardness assumptions
and device entropy remain visible; no numerical guarantee is advertised before
its derivation and operational query limits are established.

## E. Verify selected primitive implementations

**Current status.** Two upstream primitive proof suites have completed local
replay, but the native primitive calls in the deployed service remain assumed.
Known-answer, differential and erasure tests are evidence of tested behavior,
not completion of this phase.

The [proof-reuse package](../proof/crypto-reuse/README.md) pins Intrinsic's
published RustCrypto SHA-2 and ChaCha20-Poly1305 proofs, their exact x86-64
wrapper profile, Lean toolchain and comparator. Its checker requires the real
proof library and kernel replay of every selected theorem; a preparation step
or partial build cannot produce a successful receipt. The isolated
[adapter](../proof/crypto-reuse/adapter/README.md) exercises those crate
versions through the production NK core. Its buffer-adaptation source proof
has four checked obligations and rejects 17 semantic mutations; native AEAD,
wipe execution and allocation remain premises. Production dependencies remain
unchanged. All four ChaCha20-Poly1305 theorem/kernel comparisons passed. SHA-2's
proof-library build stopped at the configured 20 GiB sampled footprint guard;
none of its twelve comparisons started. Completing it requires a suitable
proof host. The accepted replay establishes the pinned upstream wrapper claims
under their machine/call and local challenge-provenance premises. Linux service
linkage, stack cleanup and computational refinement remain separate obligations.

The [curve track](../proof/crypto-reuse/CURVES.md) identifies and pins
s2n-bignum's complete ARM64 X25519 object proofs; both correctness and
architectural safety theorems passed full local replay and independent receipt
validation. This object is not the production Dalek backend. The corresponding
x86 proofs and a HACL-Pulse P-384/SHA-384 verification contract have been
source-reviewed as candidates, without local replay or service integration.
P-384 arithmetic lemmas alone do not cover the complete ECDSA verification path.
X25519's RFC7748 correspondence also needs a separate
bridge to the computational model's typed group and scalar sampling. The
replay receipts, rather than this plan or a source-version match, determine
which upstream theorem runs have actually completed.
The accepted RustCrypto wrapper and X25519 certificates concern different
architectures. Select one target and obtain applicable proofs for every linked
primitive; their combined existence is not a certificate for one deployment.

**Work.** Prove the selected hash/HMAC/HKDF, X25519, ChaCha20-Poly1305 and
attestation signature operations implement the mathematical functions used in
D, including error checks, memory safety and the enabled optimized backends.
Connect exact byte order, counter/tag behavior and aliasing to caller contracts.
For certificate verification, include the actual algorithms allowed by the
proved profile, not only the document's ES384 signature.

Pilot the existing implementation before deciding whether to verify it or
replace a primitive with an implementation that already has applicable proofs.
A replacement requires checking the proof's exact revision, target, build
options, ABI, buffer contracts, and assumptions. The local Snow erasure changes
also need a refinement argument; an upstream certificate cannot cover later
edits automatically. Functional correctness and the computational hardness
assumption are separate obligations. Constant-time certification is not required
for the agreed leakage scope and must not be claimed from these proofs.

**Deliverables.** Per-primitive correctness/refinement certificates, a selected
backend manifest and a narrow remaining primitive-assumption ledger.

**Acceptance.** Every primitive call reachable in the release profile resolves
to a verified implementation matching D's mathematical specification. There
are no unchecked fallback/assembly paths. Unsupported targets/features fail
the assurance gate. Cryptographic hardness, proof-model soundness and any
unvalidated compilation steps remain explicitly conditional.

## F. Validate arithmetic, compilation, and scoped erasure

**Current status.** Eleven scalar wrapper instances per target are validated
for macOS ARM64 and Linux ARM64 with all-input SMT queries. The separate
[machine track](../proof/machine/README.md) checks exact arithmetic leaves in a
Linux ARM64 service feature build against a Verus decoder, bounded execution
model and imported source specifications; it inventories uncovered code.
Production FP setup/readback is implemented. Full service memory/control flow,
all call sites, compiler/linker preservation and machine-state erasure remain
open. The default optimized service has a separate arithmetic coverage entry.
Its [native-wipe checker](../proof/native-wipe/README.md) targets initialized-span
zeroing, return/frame properties and modeled event safety for the shared helper
and Noise adapter. The conditional theorem for the 292-byte HMAC caller
connects both pad wipes to function entry and restores the caller's state on
normal return. Production hash domain, return and frame premises remain open.
The theorem covers the two pads. The inline digest, hash-private stack and
state, register copies, abnormal termination and other callers have separate
cleanup obligations.

**Work.** Follow the [compiler/hardware bridge](compiler-hardware-bridge.md),
starting with one target. Implement a checked entry/foreign-call policy for the
floating-point environment, then prove scalar/vector instruction semantics
against `native_float::native_model()` and bit-conversion contracts, including
NaNs, signed zeros, subnormals, fusion and exceptional values. Validate native
kernels, then extend through control flow, memory, ABI, proof erasure, linking,
startup and the full approved executable. An MIR or LLVM proof leaves later
compiler stages trusted; a kernel certificate leaves surrounding code trusted.

Build a secret-storage inventory from [the erasure analysis](../tee/ERASURE.md).
For identified owned buffers and normal/error return paths, prove cleanup and
absence of later software reads. If stronger software erasure is required,
track stack copies, spills, registers, primitive temporaries and allocator
storage in the machine model, and prove the specified locations are overwritten
at a named boundary. These are separate claims with separate acceptance tests.
No software proof can require a killed process to execute its cleanup.

**Deliverables.** Target-specific instruction/ABI semantics and translation
validation certificates tied to artifact hashes; a compiler-coverage map;
and scoped source/machine storage-erasure theorems.

**Acceptance.** Each advertised artifact-level theorem covers all reachable
instructions and linkage transitions within its stated scope. Unsupported code
generation rejects the certificate. Residual unvalidated regions remain in the
TCB. Physical copies, cache/register disposal outside the machine model, kernel
copies and abnormal termination still rely on the platform's protected-memory
and disposal contract. Complete physical erasure is not a software milestone.

## G. Compose, review, and enforce the evidence

**Current status.** The local release gate requires the new source, computational
and applicable instruction checks and binds their tool inputs. The complete
real-to-ideal executable theorem and approved deployment certificate remain open.

**Work.** Compose B–F with the existing source proofs into the target experiment.
Check that all interface representations, assumptions, leakage definitions,
feature flags and artifact identities agree. Extend `tee/release/gate.py` and
its receipt schema to require each new proof certificate and its dependency
closure. Add semantic mutation checks for the new specifications; retain fuzzing
and integration tests to expose wrong models or integration mistakes. Such tests
support the proof process but do not replace universal proof obligations.

**Deliverables.** A composed theorem, reviewed assumption ledger, reproducible
proof commands, artifact-bound receipts, and an independent review of the
specifications, trusted boundary and composition. Record reviewer identity and
scope; the existing internal reviews are not an external audit.

**Acceptance.** A clean approved snapshot reproduces every proof; a mismatched
dependency/artifact or missing certificate fails closed. The published claim
lists any retained software assumptions. The artifact-level milestone is not
complete while the entire Rust compiler, native adapters, certificate validator,
or real-to-ideal channel theorem is still trusted wholesale.

## Tool pilots and stop conditions

Use the existing Verus toolchain for deterministic source wrappers and parsers
where its supported Rust subset fits. Pilot one real parser slice and one
native-adapter state machine before a broad port. The pilot must check executable
code, reject a semantic mutation, expose external assumptions, and preserve
production behavior. Unsupported FFI/unsafe/library features require a proved
alternative bridge or a documented retained assumption, not an `external_body`
around the entire difficult routine.

Phase D now uses the pinned [CryptoVerif computational NK model](../proof/noise/README.md),
with the exact adapted profile and explicit primitive assumptions. The protocol
queries pass; the accompanying runtime correspondence checks are tests, so the
universal implementation-refinement acceptance criterion remains unsatisfied.
A protocol-model result alone is not the end-to-end service theorem.

SAW/Cryptol is a candidate for selected primitive and intermediate-code checks.
Its [manual](https://galoisinc.github.io/saw-script/master/saw-user-manual/verifying-code.html)
describes Rust MIR and LLVM backends, which are different from a proof of the
final linked artifact. Pin a supported tool/compiler combination and demonstrate
ingestion of the actual chosen primitive, all buffer/aliasing side conditions,
and a semantic-mutant rejection. Compatibility with this repository's Rust
1.100 toolchain is not established by those documents and must be tested; do
not quietly prove a differently compiled surrogate. Select a separate checked
instruction-semantics/validation approach for F only after demonstrating one
real production kernel and its ABI. This plan does not presume a ready-made
whole-Rust-to-binary verifier.

For each pilot, record supported inputs, proof time/resource limits, unsupported
features, soundness assumptions and exact certificate coverage. Stop or narrow
that track if it needs the target property as an axiom, cannot represent the
production semantics, omits a reachable backend, or cannot reproduce its proof.
The resulting limitation stays in the assurance ledger; it is not counted as
completed formal verification.

## Dependencies, parallel work, and decisions

| Work track | Can start after | Completion dependency |
| --- | --- | --- |
| A: theorem, profile, ledger, pilots | Current repository audit | Agreed interfaces and supported pilot results |
| B: parsing and attestation | A's evidence/profile interfaces | E for eliminating signature implementation trust |
| C: native wrappers, effects, loader/lifecycle | A's effect/syscall interfaces | D/E to instantiate crypto calls; F for artifact claims |
| D: computational protocol and byte refinement | A's security experiment | B/C wrapper relations and E implementation certificates for the final executable theorem |
| E: primitives | A's suite/backend selection | D's exact primitive contracts; may proceed against provisional contracts in parallel |
| F: compiler/arithmetic/storage bridge | A's target/ABI and tool pilot | Final source/artifact snapshot; earlier kernel work can run independently |
| G: composition and release gate | Interfaces from A | Completed advertised B–F coverage and independent review |
| Nitro build/acceptance and operations | Existing local implementation | Actual EIF, policy/signing setup and Nitro access; separate from B–F proof completion |

B, C, D and the E/F pilots have disjoint natural ownership and can proceed in
parallel after A. They should share contract changes through a designated
integration owner, with separate commits for parser, adapters, cryptography and
artifact infrastructure. Defer a complete machine-code campaign until the
source and primitive profiles stabilize; otherwise its certificates churn with
each dependency change.

No user decision is needed to start the inventory, theorem specification or
pilots. Use the current suite and one-shot protocol. Select the first deployment
architecture from the actual Nitro VM configuration when available; the source
work can proceed before that selection. Decisions become necessary only if a
pilot shows that reducing trust requires replacing a crypto/parser dependency
or restricting the accepted evidence profile. The full artifact-level milestone
is the agreed objective; a compiler-conditional intermediate result does not
complete it. Present implementation/profile choices with the completed pilot
evidence and remaining TCB.

The [Nitro lifecycle acceptance checklist](../tee/nitro/LIFECYCLE.md) and
[release process](../tee/RELEASE.md) remain separate deliverables: genuine
attestation, image measurements, hardening/crash/teardown behavior, signed
release evidence, policy distribution, trust-root/image withdrawal and key
custody. Hardware tests validate the selected deployment configuration. They do
not prove universal isolation, physical erasure, parser correctness,
cryptographic reductions, or compiler refinement.
