# Portable confidential-service components

This workspace contains the portable `confined-tee` library, the checked boundary
and producer crates, and the concrete [Nitro backend](nitro/README.md). Nitro adds
an inference service, client verifier, relay and deployment tools; its hardware
validation is pending. See the [documentation index](../docs/README.md) for the
repository's current proof, deployment and assurance documents.

The portable library implements the platform-independent parts of a confidential
request boundary. It delegates vendor evidence, model execution and enclave
deployment to the backend. The checked functions prove protocol sequencing,
exact input/output binding, approved network writes and one-session lifecycle
control under explicit primitive contracts. The symbolic observer theorem
depends on a cryptographic interpretation of those operations. These source
proofs do not establish a deployed hardware guarantee. The concrete producer
imports the checked inference/text contracts;
see [service composition](../docs/service-composition.md) and the
[release gate](RELEASE.md).

## Included components

- `boundary`: Verus-verified handshake/session and request/response composition,
  client approval capabilities, one-attempt application nonce budgets,
  admission/release gates, exact policy and record/binding encoders, network
  effects, lifecycle control and the symbolic observer theorem. See
  [the proof contract](boundary/PROOF.md) for theorems and composition assumptions.
- `producer`: the checked concrete bridge from decrypted application bytes through
  the actual bounded text pipeline to the handler's allowed-output relation.
- `policy`: exact deployment and application-enclave profile allowlisting, with
  debug, non-current TCB, unknown measurement, and substituted report-data rejection.
- `channel`: an attestation-bound Noise NK handshake followed by one encrypted
  request and one encrypted response. All endpoint transitions consume their state.
- `artifacts`: bounded copy into private owned memory followed by SHA-256
  authentication, with immutable access to the authenticated copy.
- `memory`: checked budget accounting and fixed-length, redacted, zeroizing buffers.
- `wire`: length-prefixed transport for ciphertext and public handshake data;
  bounds are checked before allocating a frame body.

The server-side channel, handler, loader, allocator, and cryptographic resolver
must run inside the measured enclave boundary. The host handles public artifacts
and ciphertext only. A normal process using this crate has no TEE protection.

## Build and test

Use Bash and the pinned Rust/Verus toolchain installed by
`bash scripts/bootstrap.sh`. From the repository root:

```sh
source scripts/env.sh
cargo fetch --manifest-path tee/Cargo.toml --locked
bash tee/boundary/verify.sh
cargo test --manifest-path tee/Cargo.toml --workspace --all-features --offline --locked
cargo doc --manifest-path tee/Cargo.toml --workspace --no-deps --offline --locked
# Complete local proof, mutation and runtime suite; a dirty receipt cannot authorize release:
bash tee/check-security.sh --allow-dirty
```

Dependencies are pinned in this workspace's `Cargo.lock`. The complete gate also
uses the root workspace and its lockfile; bootstrap installs its tools and
dependencies. No network access is required for the locked offline checks after
bootstrap and dependency fetching. `.tools` is ignored and must be available in
each checkout used for verification. See [release acceptance](RELEASE.md) for
clean candidates, the real-model check and production builds.

The integration tests use a private in-memory evidence registry to stand in for
an authenticated authority. That fixture exists only in `tests/`; no simulated
provider or permissive verifier is included in the library. Test success is
software evidence, not hardware attestation or a privacy proof.

## Channel API and wire protocol v1

Cryptography uses [`snow` 0.10.0](https://docs.rs/snow/0.10.0/snow/) and the standard
[`Noise_NK_25519_ChaChaPoly_SHA256`](https://noiseprotocol.org/noise.html) pattern.
There is no custom key exchange, cipher, or key schedule. The attestation binding
and record envelope below are this project's integration protocol. Internal
reviews and conditional proofs cover their composition; independent security
review and Nitro acceptance remain outstanding.

The [upstream primitive replays and candidate adapter](../proof/crypto-reuse/README.md)
are a separate assurance track. They leave these production dependency versions
and the selected resolver unchanged; native integration and cleanup still need
their own correspondence proofs.

1. `ClientStart::new(resolver)` generates a fresh 32-byte challenge. The client
   sends `challenge()` publicly. The object cannot be cloned or serialized.
2. `ServerHandshake::begin` generates a new responder static key for this single
   session. Its `EvidenceProvider` authenticates the report-data binding after
   the measured service has validated deployment artifacts. It returns a public
   offer alongside server handshake state.
3. `ClientStart::accept` calls the configured `EvidenceVerifier`, checks exact
   trusted client policy and configuration, and starts Noise. It returns the
   first 48-byte handshake message. No application plaintext is accepted here.
4. `ServerHandshake::finish` consumes that message and returns a server session
   and a 48-byte second handshake message. `ClientHandshake::finish` authenticates
   that message before creating a client session. Both handshake payloads are empty.
5. `ClientSession::request` consumes the session and encrypts a request ID plus
   bytes. `ServerSession::handle` consumes server state, authenticates the request,
   calls a trusted handler with private slices, and encrypts only the initialized
   output prefix. `ClientAwaitResponse::finish` consumes client state and verifies
   the response role, ID, and status before returning private response bytes.

The checked client capability carries the same approval through handshake
completion, request encryption and authenticated response validation. The actual
transport is `noise_nk::Channel`, whose checked implementation permits one
application encrypt/decrypt attempt per direction at nonce zero. It reserves
each attempt before the AEAD call and poisons the channel on failure. The same
checked module constructs NK's exact handshake/HMAC/HKDF/transcript bytes and
directional keys. Cross-session entropy, primitive implementations and the
computational model bridge remain separate obligations. `freshness::Guarded`
remains available for other separately justified transport adapters.

All failure paths burn that session. There is no retry using the same endpoint
state, resumption, 0-RTT, token streaming, persistent history, or multiplexing.
NK authenticates the server; this layer does not provide client identity or access
control. Privacy derives from independent session keys and state isolation, not
from treating the host as a trusted client-authentication service.

The report-data binding is SHA-256 of the exact concatenation:

```text
"confined-tee/attested-channel/v1\0"
"Noise_NK_25519_ChaChaPoly_SHA256"
client_challenge[32]
server_public_key[32]
deployment_digest[32]
```

This binding is also the Noise prologue. The deployment digest's canonical encoding
is documented in `policy::DeploymentIdentity::digest`. The executable artifact
hash and the vendor's enclave measurement are distinct values; both are checked.
Only a verified measurement of a loader that enforces the claimed identities
makes the reported artifact hashes meaningful.

The offer is `ZTO1`, server key (32 bytes), executable/model/tokenizer/configuration
SHA-256 digests (32 bytes each), maximum request and response lengths (u32 big
endian each), evidence length (u32 big endian), then exact evidence bytes. No
trailing bytes are accepted. Evidence is limited to 16 KiB; a backend requiring
more must revise this versioned contract before enabling it.

Application records are bounded by 60 KiB of body plus headers and the Noise
16-byte authentication tag. Encrypted request plaintext is role `1` (u8), request
ID (u64 big endian), then the body. Encrypted response plaintext is role `2`, the
same ID, status (u8), then the body. Status is complete `0`, rejected `1`, cancelled
`2`, or failed `3`. Non-success responses have no body. Invalid handler lengths
become an encrypted generic failure. Error details and unused output capacity are
never serialized. The Nitro inference adapter separately enforces token/text semantics;
this channel treats body bytes as opaque and only enforces their byte limits.

For stream transport, `wire` prefixes each public/ciphertext message with a u32
big-endian length. Use phase-specific maxima: 32 for the challenge (also require
exactly 32), `MAX_OFFER_BYTES` for an offer, 48 for handshake messages, and
`MAX_RECORD_BYTES` for application records. Fixed-length channel parsing supplies
additional checks. This layer does not provide sockets or trust IPC transport.

## Backend trust requirements and known gaps

`EvidenceVerifier` must verify vendor signatures, certificate chains, applicable
validity/profile requirements using trustworthy verifier time, and faithful
platform claims. Revocation behavior is platform-specific: the Nitro verifier
does not fetch CRLs/OCSP and relies on trusted image/root policy updates, as
recorded in [its attestation review](nitro/ATTESTATION-REVIEW.md).
The policy requires the exact production platform profile: Nitro uses its
explicit `AwsManaged` profile with a trusted guest kernel, while other supported
profiles require an application enclave and `UpToDate` TCB status. It must never
turn host-supplied JSON into `VerifiedEvidence` without verification. The
client's policy and trust roots come from a trusted source, not the offered peer.

`EvidenceProvider` must run after trusted artifact loading and must only attest
keys generated by the live measured service. Exposing an arbitrary host-callable
report-data signing/quoting endpoint would defeat the channel binding. The current
trait and identity objects express this contract but cannot enforce it alone.
The Nitro backend supplies a concrete provider and verifier; its hardware
validation is still pending.

Cryptographic resolvers are explicit. The portable library enables Snow's OS RNG
only in its test dependencies. The Nitro `client` feature also enables OS entropy
on the trusted client machine. Production enclave builds disable that feature
and use the NSM resolver. A backend must supply reviewed entropy protected from
the host, with fatal entropy failures.
There is no default fallback to host randomness. The whole library still uses
`std`/allocation and requires an enclave-compatible runtime or adaptation.

The pinned Snow patch clears retained DH/private keys, transport keys,
chaining state, hash objects, and owned key-derivation temporaries on ordinary
drop. The exact coverage, reviewed unsafe hash-object wipe, and tests are recorded
in [ERASURE.md](ERASURE.md). This is a bounded software-storage guarantee:
compression/arithmetic locals, compiler copies, registers, abort paths, and
platform memory teardown are not proven erased. Whole-guest one-request teardown
remains part of the Nitro lifecycle and requires hardware validation.

Normal request buffers clear on drop, including authentication failures and handler
errors/unwinding. In release, `panic = "abort"` prevents destructor cleanup. Handlers
must not log, persist, copy into host memory, or retain plaintext, and must clean
up their own inference buffers. This library cannot enforce arbitrary handler
behavior. The Nitro route uses the checked concrete producer; cancellation is
represented as an encrypted generic status and polled by its disconnect adapter.

Live session snapshot/restore, forked enclave state, and migration are unsupported.
A platform must prevent duplication of live traffic keys and counters under its
actual threat model. Consuming Rust APIs do not prevent a malicious hypervisor
from restoring state if the platform permits that. Dumps, swapping, crash reporting,
physical teardown, protected allocation, and loader measurements need concrete
backend enforcement. There are no claimed SGX or other platform measurements yet.

Timing, access patterns, traffic lengths, resource use, and denial of service are
out of scope. Budget accounting is not measured protected-memory usage. The Nitro
backend stores BF16 weights; the image's ramfs copy, private model copy, KV cache,
scratch and runtime allocations all contribute to capacity. No measured capacity
claim is established. The source proofs establish current-input response content
and symbolic non-disclosure under the [named premises](../docs/observable-confidentiality.md);
runtime tests do not establish whole-machine noninterference or hardware
isolation. The [stronger assurance plan](../docs/formal-assurance-plan.md) identifies
the implementation and compilation assumptions that remain to be discharged.
