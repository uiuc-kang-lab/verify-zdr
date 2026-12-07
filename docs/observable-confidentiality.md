# Conditional confidentiality of the service request path

This extension checks the executable decisions that select network writes,
release a client's request, reserve transport nonces, and run the one-shot guest
lifecycle. It also checks full response-record independence from prior model
scratch and an ideal-cryptography observer theorem. The hardware, guest OS,
cryptographic primitives and their narrow native adapters remain named premises.
The result is not a proof of Nitro silicon, Linux, Rust compilation, or the
computational security of the selected Noise implementation.

## Target and allowed observations

An untrusted relay/host may supply arbitrary bytes, disconnect, delay execution,
observe public attestation and handshake material, and observe traffic lengths,
timing, scheduling, access patterns, resource use and availability. These are the
existing permitted metadata/side channels. Public model weights are not secrets.
Trusted clients may retain and reveal their own prompts and responses.

The protected data are an honest client's application plaintext, channel keys,
and private inference intermediates. The host must not receive those through
an application write or later memory reassignment. Another client may receive
only the result of its own current request; current responses may reproduce the
current prompt. This is not a training-data privacy or prompt-policy theorem.

## Checked properties and concrete code

* **Network output confinement.** `boundary::effects` runs the actual framing and
  protocol sequence used by `nitro::protocol`. Its ghost emissions identify the
  exact public message or the actual pre-encryption transport, ciphertext and
  plaintext. The encrypted case requires that transport's `outgoing` relation;
  it is constructed from the postcondition of the actual checked request/serve
  call. Public origins are restricted by the protocol's per-phase contracts.
  A generic public descriptor's byte length alone is not evidence of privacy.
  The observed wire suffix is a prefix of the approved framed messages even if
  a write fails after emitting only some bytes. Error handling cannot fall back
  to sending plaintext. Read/flush primitives preserve the output trace.
* **Approved endpoint before request release.** `client::Accepted::finish`
  constructs a private, non-cloneable `Established` capability after completed
  handshake processing. The approval snapshot survives through the checked
  consuming request operation into `Awaiting`, and response validation retains
  the exact request identifier. There is no bare-transport escape from those
  capabilities. Attestation authentication and deployment-policy authenticity
  remain explicit premises; an arbitrary policy is not automatically approved.
* **No application nonce reuse.** Production `noise_nk::Channel` implements the
  checked transport and freshness contracts directly. It reserves each direction
  before its nonce-zero primitive call; repetition or failure poisons the channel.
  Each direction can perform at most one application encryption/decryption
  attempt. The checked NK core also selects handshake nonces and Split directions.
  This does not assert deterministic uniqueness of independently random keys.
  `freshness::Guarded` remains an optional adapter for other transports.
* **Confinement across failure and teardown.** `lifecycle` is the executable
  controller used by the service. It hardens and probes before the sole fork,
  requires child protection before entering the session, and prevents restart or
  a second worker/session. On a wait error the supervisor attempts to stop the worker before poweroff;
  failed teardown parks rather than returning to a restartable bootstrap. A
  failed kill does not imply that the worker or its memory is gone. Residuals
  may remain while private memory stays protected; disposal is a platform
  premise. The model explicitly allows residuals instead of equating exit or
  `Drop` with erasure.
* **No prior-request content in a subsequent response.**
  `confined_producer::response_independent_of_history` composes the actual
  producer relation with `composition::response_for`. For equal current request,
  immutable model, public capacities and response status, the entire response
  record (role, request ID, status and body) is equal across arbitrary prior
  cache/scratch/output histories. Success follows the full tokenizer/model/text
  theorem; all non-success bodies are empty. The lifecycle independently prevents
  serving another request in the same enclave lifetime. Cancellation and differing
  statuses are not silently converted into a deterministic-success guarantee.

## Observer theorem and cryptographic interpretation

`confidentiality::checked_trace_confidentiality` consumes the emission trace
proved by the executable I/O code. In the ideal-channel interpretation, public
messages remain public and encrypted records become opaque ciphertext terms
under protected session-key names, carrying the exact plaintext's private atom.
`observer_cannot_recover_private` proves by induction over arbitrarily long
finite adversary derivations that no private atom or protected key is derivable.
Private atoms do not model semantic inference or dictionary guessing from
permitted metadata/public information; those channels were explicitly excluded.
The adversary can observe/copy/replay messages, choose public values and its own
keys, build/split pairs, hash, and encrypt/decrypt with known keys. Decryption
requires the matching key; public hashing does not manufacture private atoms.

The theorem concerns honest sessions whose keys remain protected. An attacker
knows the keys and plaintext of its own sessions; those responses are authorized
current-request disclosures. The producer theorem supplies their independence
from a different client's old state. Giving the observer complete permitted
packets is conservative for partial-write failures, whose actual wire bytes are
only a prefix of those frames.

This is a **machine-checked symbolic confidentiality theorem**, not a
machine-checked computational reduction for the complete production
X25519/ChaChaPoly/SHA256 channel and service.
Mapping real ciphertext bytes and public handshake messages to the ideal terms
is an explicit cryptographic assumption. It includes authenticated key agreement,
directional key separation, secrecy under active attack, secure randomness,
correct counter handling, and attestation/binding integrity. The symbolic model
forbids guessing a protected key; real cryptography replaces that prohibition
with a small probability, not impossibility. Cross-session random collisions,
forgery and cryptanalysis likewise have probabilistic bounds. This repository
does not calculate or prove those end-to-end bounds. The separate
[receipt reduction pilot](../proof/crypto-pilot/README.md) proves that public
ciphertext-receipt postprocessing adds zero distinguishing loss to a base game;
it does not establish the base Noise security bound. A separate
[computational Noise model](../proof/noise/README.md) now proves component secrecy
and injective correspondences, and the [production NK core](../proof/noise-refinement/README.md)
has checked scheduling and local byte refinements. Native primitive correspondence,
fixed SHA256 instantiation and the complete service simulator remain open.
The separate [primitive reuse track](../proof/crypto-reuse/README.md) has passing
upstream ChaCha20-Poly1305 and ARM64 X25519 replays; SHA-2 replay remains
resource-incomplete. These implementation results do not replace the primitive
security assumptions or bind those candidates to the current production service.
The [Noise specification](https://noiseprotocol.org/noise.html)
defines the protocol and primitive responsibilities; it is not verification of
this implementation.

The bridge must also preserve the origin of public messages. No API is allowed
to relabel arbitrary private bytes as public merely because a buffer has a
handshake-sized length. The checked protocol creates public emissions only from
its generated challenge, canonical offer, empty-payload handshake operations,
and a digest of received ciphertext. Their cryptographic implementations must
satisfy the declared output and effect contracts.

## Assumption inventory

| Premise | Concrete obligation; what is not being assumed |
|---|---|
| Private memory epoch | Nitro/guest OS deny host reads of protected pages, registers and private kernel state while live or parked; freed memory is not exposed before platform disposal. We do not assume the application never writes plaintext. |
| Guest hardening | Core dumps, debugger access, swapping, crash reporting and host-backed secret storage are absent; standard descriptors are redirected and other inherited descriptors closed before secrets. Guest kernel/bootstrap and this syscall behavior are trusted. |
| Lifecycle primitives | Fork has its documented single-child semantics; parent-death guard, wait, kill and poweroff report truthful outcomes. No live session snapshot, rollback, migration or secret-bearing restart occurs. No eventual shutdown or availability guarantee is assumed. |
| Native effect adapters | `Read`/`Write`, crypto, evidence, loader and cancellation adapters perform only their specified effects. The production callback polls a descriptor; it is not an arbitrary logging callback. A third-party generic handler is not covered by the concrete producer theorem. |
| Attestation and policy | PKI/COSE verification authenticates genuine claims; report data binds the exact challenge/key/deployment; the trusted client receives an operator-approved policy and updates. A matching caller-supplied policy alone is not trustworthy. |
| Cryptography | Primitives implement their exact contracts and the real-to-ideal confidentiality/authentication interpretation described above; entropy is fresh and session/directional keys remain secret. |
| Program refinement | Rust/Verus/vstd/SMT, compiler/linker, standard-library contracts, native floating-point model and measured immutable loader/runtime mapping are sound. |

The remaining native primitives implement trait contracts outside Verus; trait
implementation syntax is not proof that those contracts hold. The production
[stream loops](../tee/boundary/STREAM.md) and
[attestation envelope parser](../tee/boundary/ATTESTATION-PARSER.md),
[signed-document/claim/signing-byte routines](../tee/boundary/ATTESTATION-DOCUMENT.md),
[restricted certificate/acceptance path](../tee/boundary/ATTESTATION-ACCEPTANCE.md),
and [model loader/entropy loops](../tee/boundary/ARTIFACT-ENTROPY.md) are checked.
Native single transfers, allocation/hash/wipe/device operations and P384/ECDSA arithmetic
remain explicit premises of these source contracts. The separate
[native-wipe checker](../proof/native-wipe/README.md) certifies the selected
production helper and Noise adapter when its fresh replay passes. Its pending
HMAC caller extension targets two 64-byte pads under explicit native hash domain,
return and frame premises; fresh acceptance and discharge of those premises
remain outstanding. Other cleanup paths and complete native effects remain open.
Their source mappings and target
builds must be reviewed, and Nitro hardware acceptance must validate the deployed
configuration. The lifecycle's `session` adapter connects to the separately
checked protocol/producer; it is not a proof of arbitrary code placed in that
callback. Any added output sink, callback, thread, restart path or crypto suite
requires revisiting this mapping.

The separate [crypto buffer bridge](../tee/boundary/CRYPTO-BRIDGE.md) proves its
capacity, exact authenticated copying, preserved-tail and wipe-call decisions.
Its native AEAD/wipe and allocation contracts remain premises, and its candidate
adapter tests do not establish that ordinary Rust adapter bodies, linked
primitive implementations or compiled cleanup satisfy them.

No global physical-erasure theorem is claimed. Confidentiality permits residual
bytes inside memory that remains inaccessible. To require destruction of every
physical copy, the platform premise must specifically guarantee that disposal,
including registers/caches and abnormal termination; ordinary buffer wipes and
successful hardware tests cannot establish it universally. Killing the supervisor
itself cannot execute a shutdown syscall; parent-death handling and persistent
private-memory/no-restart protection cover that stopped epoch. No liveness claim
is made for a killed supervisor or failed guest kernel.

## Verification

Run `bash tee/boundary/verify.sh` and `bash tee/producer/verify.sh` with the pinned
toolchain selected by `source scripts/env.sh`. Both check application code with
`--no-cheating`. The observer, client/freshness, effects and lifecycle regression
scripts reject mutations using actual failed proof obligations. Observer mutants
strengthen attacker rules (protected-key guessing, wrong-key decryption,
ciphertext projection); the other scripts mutate executable security decisions.
They test the strength of the specifications, not verifier soundness. The release
gate requires these checks and binds their source, tools and logs.

The [stronger formal assurance plan](formal-assurance-plan.md) separates future
proofs that can reduce the software assumptions from hardware/OS premises and
deployment acceptance. It does not expand the permitted-observation boundary
defined above.

See the [documentation map](README.md) for the inference contracts, historical
evidence and release/deployment guides.
