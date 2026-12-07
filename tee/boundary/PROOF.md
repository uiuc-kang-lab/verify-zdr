# Executable protocol composition

This crate verifies the actual Rust functions used by the TEE channel. Verus
checks the same source Cargo builds after erasing proof annotations. Verification
uses `--no-cheating`; this crate has no assumed/admitted proof obligations,
`external_body`, unchecked proof axioms, or unsafe blocks. The runtime method
`Gate::admit` is unrelated to Verus's forbidden proof-admission primitive.

The theorem is conditional on explicitly specified cryptographic primitives and
on the application's verified producer contract. Production NK scheduling and
restricted Nitro certificate/acceptance logic now have separate checked
implementations in this crate. Their native primitives, full computational
security, compiler behavior, Nitro hardware and physical erasure remain outside
these source proofs. Implementing a Rust trait alone does not discharge its
Verus contract.

The [claim inventory](../../docs/observable-confidentiality.md) states the full
observable-confidentiality theorem and its assumptions. The
[assurance plan](../../docs/formal-assurance-plan.md) describes the additional
proof work required to reduce the trusted implementation base.

## Actual checked path

`server::start` checks byte limits and the configuration digest, obtains a
keypair, computes the exact deployment and challenge/key/deployment binding,
builds the responder using that private key and prologue, and requests evidence
for that binding. Its private `Started` value encodes the exact public key,
deployment, limits, and evidence through the bounded canonical offer encoder.

`client::approve` parses the exact offer, checks limits and configuration digest,
computes the canonical binding for the current challenge, authenticates the
evidence through its verifier adapter, and runs the complete allowlist predicate.
The Nitro adapter invokes the checked
[restricted certificate and acceptance path](ATTESTATION-ACCEPTANCE.md);
its individual cryptographic operations and final field copies remain premises.
Only then does it build the initiator for the offered key and approved prologue
and emit the first Noise message. A private `Accepted` value carries the result.
Its checked `finish` consumes that approval to create a private `Established`
capability only after the peer's second handshake message is authenticated.
Consuming `Established::request` preserves the exact approval and request ID in
`Awaiting`; no public constructor, transport extraction or reset bypasses this
application authorization path.

`policy::check` is proved equivalent to its complete policy predicate: nonempty
platform and measurement, exact platform/measurement/deployment equality, debug
disabled, exact report-data binding, and the supported trusted-boundary/TCB
rules. Nitro requires `AwsManaged`; other platforms require an application
enclave and `UpToDate`. The Nitro acceptance proof links claims to the exact
signed bytes under the pinned root, conditional on native cryptographic
operations and AWS authority; the generic verifier interface retains that premise.

`handshake` executes the actual message sequencing. Client initiation writes
exactly 48 bytes; client completion reads exactly 48 bytes and requires an empty
payload. Server completion reads exactly 48 bytes with an empty payload before
writing its exact 48-byte response. Transport is exposed only after the required
Noise operations succeed. Failed or malformed handshakes consume their state.
The single-operation Noise adapters retain temporary decrypted handshake data in
a zeroizing buffer.

Every handshake and transport has a specified session identity (server public
key and binding), endpoint role, and exact handshake transcript. Individual
Noise primitive contracts preserve the identity and advance the transcript with
the actual bytes they read/write. Checked completion produces the matching
`[first, second]` transcript and empty send/receive histories. The agreement
lemmas prove that a client accepting the exact server offer for the same challenge
and deployment chooses the same responder identity; successful completion then
agrees on identity, transcript, opposite endpoint roles, and initial histories.
The primitives' hashes must denote the same SHA-256 function. Noise's guarantee
that these corresponding states have the correct peer keys/counters remains a
cryptographic implementation premise, not a consequence of metadata equality.

`composition::send_request` constructs the exact role, request identifier, and
body before encryption. `composition::serve` owns the actual server sequence:

1. Require a fresh gate and bounded, correctly sized staging buffers.
2. Authenticated-decrypt the supplied ciphertext and validate those exact bytes.
3. Admit once and invoke the producer once on precisely the authenticated body.
4. Select the producer's bounded success prefix, or an empty error body; copy the
   authenticated request ID and exact status into the response header.
5. Encrypt only that selected response record and return the exact ciphertext
   prefix. Close the gate permanently on all success/failure paths.

The proof couples each producer invocation to the exact plaintext returned by
that invocation's decrypt primitive. Its completed output must satisfy the
concrete producer's `allowed` predicate. A successful return encrypts exactly
that output's selected response with the matching request ID. The primitive
receive operation cannot alter the send-key/counter relation. Session identity
and handshake transcript are preserved across the whole operation.

`composition::receive_response` returns success only after authenticated
decryption, exact length validation, correct role, matching request ID, valid
status, and an empty body for every non-success status. The client exposes the
result only through this checked path.

The production channel calls these checked routines directly. It no longer
supplies a purported-authentication enum or decides whether to obey a returned
admission/release flag. Its remaining glue allocates bounded zeroizing staging
buffers, owns the primitive objects, and maps errors. The generic `handle`
closure API remains a compatibility path with unverified application semantics.
The concrete `handle_producer` path additionally needs a checked implementation
of `Handler::invoke` and its concrete `allowed` predicate. `Handler::ready` is a
required and preserved invariant; native-arithmetic/model premises belong in
that producer invariant, not in an assumed permission marker.

## Supporting exact predicates

The private `Gate` has no clone/reset operation and proves:

```
0 <= releases <= handler entries <= admissions <= 1
```

Terminal state is absorbing under arbitrary method calls. `serve` rejects an
already-used gate before decrypting, invoking, or encrypting. The sealed,
consuming `Release` permits only a success prefix bounded by initialized length
and capacity; rejection, cancellation, failure, and an invalid reported length
select zero bytes. The response staging buffer is entirely initialized and
cleared before invocation. Prefix selection alone does not prove what the
producer computed; the producer contract supplies that relation.

The record predicates cover exact roles, IDs, statuses, lengths, and the ZNR1
request's nonzero bounded big-endian token count. The offer parser/encoder
covers every key/deployment/limit/evidence byte and rejects trailing evidence
bytes. The SHA preimage functions prove every byte, including domain and Noise
protocol tags, field order, challenges, keys, and big-endian limits. Digest and
byte equality functions are exact equality predicates; they compare public
values and make no constant-time secret comparison claim.

## Explicit trust and exclusions

Primitive implementation obligations behind the channel composition are named
in its traits and the native adapters in `tee/src/channel.rs`, `tee/src/noise.rs`
and the selected evidence backend:

* Client PKI verification authenticates the exact evidence and extracts the
  stated claims; server evidence issuance binds the exact supplied report data.
* SHA-256 returns the digest of the exact supplied preimage. Collision resistance
  is an additional security assumption against substitution.
* Key generation returns the matching private/public key; protected entropy is
  fresh and unpredictable. The Noise builders use that key and exact prologue.
* Each Noise handshake read/write correctly processes the exact packet, reports
  its actual payload/message length, preserves session identity, advances its
  transcript/stage, and exposes transport only after completion. Key agreement,
  authenticated peer binding, key isolation, and correct initial counters remain
  Noise implementation assumptions.
* Transport decryption returns only authenticated plaintext for its current
  receive key/counter. Encryption produces ciphertext of the exact supplied
  plaintext under its current send key/counter. Successful operations append
  their exact plaintext histories; failures append nothing. Receive operations
  preserve the send relation, and both operations preserve session identity and
  the handshake transcript. Cryptographic confidentiality/authenticity,
  directional key separation and cross-session randomness remain primitive
  premises. Production directly uses the checked `noise_nk::Channel` and
  `noise_nk::Handshake`: exact HMAC/HKDF/transcript construction, empty handshake
  payloads, directional Split and handshake nonce-zero use are checked over
  primitive contracts. Each application direction is consumed before its AEAD
  call; failures poison the channel. `freshness::Guarded` remains an optional
  checked wrapper for separately justified adapters. No deterministic
  uniqueness theorem is claimed for independently random keys.

The crate also contains a [checked AEAD buffer bridge](CRYPTO-BRIDGE.md) exercised
by the nonproduction RustCrypto pilot. Its copying, capacity and cleanup-call
proofs assume the native AEAD/wipe contracts; the ordinary Rust pilot does not
prove those implementations. Production primitive selection is unchanged, and
upstream primitive replays do not automatically discharge these adapters.

No primitive contract grants an arbitrary application output permission. The
concrete producer must prove its `allowed` relation and preserve `ready`.
Verifying this crate without that concrete proof establishes protocol control
and conditional release, not model correctness or end-to-end inference.

The process loader must supply the approved immutable artifacts and truthful
policy. The executable `lifecycle` controller checks one-worker/session sequencing
and terminal poweroff/park under explicit OS contracts. The actual `effects`
protocol proves approved network writes, including failure prefixes. An outside
program can still allocate a new `Gate`; generic handlers and unrelated sinks
are not covered. Native adapter effect framing, logging/dump suppression,
timing/length/resource and microarchitectural side channels remain explicit
premises or exclusions.
Rust/Verus compilation, Verus/vstd/SMT soundness, platform isolation, the enclave
kernel, Nitro trust roots, and hardware teardown remain trusted. Logical state
and source-level clearing do not prove erasure of compiler copies, registers,
or physical memory.

## Reproduce

```sh
source scripts/env.sh
bash tee/boundary/verify.sh
cargo test --manifest-path tee/Cargo.toml -p confined-boundary -p confined-tee --locked --offline
python3 tee/boundary/check-proof-regressions.py
python3 tee/boundary/check-observer-proofs.py
python3 tee/boundary/check-client-freshness-proofs.py
python3 tee/boundary/check-lifecycle-proofs.py
python3 tee/boundary/check-effects-proofs.py
python3 tee/boundary/check-cbor-proofs.py
python3 tee/boundary/check-stream-proofs.py
```

Run these commands in Bash from the repository root after bootstrap. The
[release gate](../RELEASE.md) runs all of them alongside the concrete producer
proof, root proof and runtime checks.

Each mutation harness verifies the unchanged baseline, changes only temporary
copies of executable code, and requires an actual failed proof obligation.
Parser/type/tool errors do not count. Mutations cover gate reuse, wrong producer
input, unselected-tail encryption, policy and binding bypass, offer substitution,
wrong SHA preimages, nonempty/oversized handshake payloads, request-ID corruption,
record validation bypass, and the original release/record invariants. These
checks guard proof strength and are not substitutes for the universal proofs.

## Observable confidentiality extension

See [the full claim and assumption inventory](../../docs/observable-confidentiality.md)
for the checked `effects`, `lifecycle`, `freshness`, private client capabilities,
and `confidentiality` observer modules. The actual producer proves equality
of complete response records across prior scratch histories for the same current
request, model, public capacities and completion status. It does not prove that
cancellation/availability outcomes always agree. The symbolic
observer theorem excludes protected-key/private-atom deduction; mapping real
Noise bytes to that abstraction is an explicit cryptographic premise, not a
machine-checked refinement of the real implementation. A separate
[computational NK model](../../proof/noise/README.md) proves scoped protocol
queries; it does not close that implementation bridge. All these modules are included by the
normal boundary/producer proof commands. Their dedicated regression scripts
are required by the release gate.
