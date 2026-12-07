# Nitro confidential inference service

This is the first concrete backend for `confined-tee`. It contains a Linux
service, a trusted client, an untrusted TCP/vsock relay, and EIF packaging tools.
Its concrete producer imports the checked decoder, tokenizer and text contracts.
The implementation has conditional executable proofs of request/protocol
composition, network effects, client approval and lifecycle control, a symbolic
confidentiality theorem, internal source reviews, and local regression tests.
An x86-64 hardware test exercised encrypted inference with a client-side
attestation parser change. Production hardware qualification and external
security review remain open. [Local-client hardware test](#local-client-hardware-test)
The [documentation index](../../docs/README.md) identifies the current
proof inventory and [stronger assurance plan](../../docs/formal-assurance-plan.md).

## Boundary and lifecycle

The trusted boundary comprises AWS Nitro hardware/firmware/hypervisor and its
attestation PKI, the measured enclave Linux kernel/bootstrap, this service,
Rust/compiler/runtime, the inference implementation, and crypto dependencies.
The parent instance OS, relay, and network are untrusted. The guest kernel is
trusted: this backend is not an SGX-style application-only boundary. The client,
its clock, its approved policy distribution, and its build/review environment
must be trusted. No parent IAM/KMS credentials are used.

The service verifies its executable, compiled tokenizer tables, and a private
owned copy of the validated BF16 model before generating attestation. Model
storage is BF16 with FP32 arithmetic, matching the existing lossless packaging.
The EIF contains the executable, manifest and public model; PCR0/1/2 bind the
image, kernel/bootstrap and application. Client policy also checks exact model,
tokenizer, executable and channel configuration identities. Limits are compiled
into the measured executable: 16 KiB user input, 2,048 total tokens, at most 256
new tokens, 60 KiB response. The single-turn non-thinking template has no
client-selected system prompt or file/runtime options.

After pre-secret process hardening, the binary requires a successful NSM device
probe; outside an enclave it exits without attempting guest poweroff. Only NSM
supplies server randomness. The attestation `user_data` is the
SHA256 binding of fresh client challenge, fresh Noise server key and deployment
identity. `nonce`/`public_key` are unused; their contents are already bound by that
hash. The client verifies the AWS root chain at its current time, the ES384 COSE
signature, a document age of at most five minutes (30 seconds forward skew),
nonzero exact PCR0/1/2, and the channel binding before accepting application input.
The root certificate fingerprint is pinned and tested. No system trust-store or
peer-supplied root is trusted. Optional PCR3/4 parent identity and PCR8 signer
allowlisting are not used; exact image identity is required. An `AwsManaged`
profile explicitly records that Nitro does not expose an SGX-style `UpToDate`
TCB/collateral status. This verifier does not perform online revocation queries;
it relies on AWS's attestation PKI lifecycle plus certificate validity and the
operator's image/root policy updates. Unknown profiles and ordinary non-current
TCB statuses remain rejected.

Each service invocation accepts **at most one connection and one request**.
Extending this to the entire enclave lifetime requires the pinned bootstrap
to prohibit restarts, including after supervisor or kernel failure.
A supervisor forks one worker before entropy, keys, model loading or plaintext
exist. The worker closes its listener on accept. The supervisor requests guest
poweroff after any worker exit, including abort or a fatal signal. If poweroff
is denied, it parks permanently without starting another worker. Parent death
kills the worker under the trusted Linux kernel contract. The measured bootstrap
must prohibit service restart even after supervisor or whole-guest failure.
There is no live-session fork, snapshot, resume, sealing or persistent history.
The parent launcher also terminates only the enclave it launched when its relay
ends; this is availability housekeeping, not privacy enforcement. Normal drops
zeroize owned allocations and inference resets designated state. Abort still
does not run destructors. See [the lifecycle audit](LIFECYCLE.md) for exact
failure coverage and hardware acceptance obligations.

The checked NK core owns secrets in zeroizing wrappers and calls native wipes
for its HMAC/HKDF temporaries; its Snow resolver primitives retain the pinned
cleanup patch. [The erasure inventory](../ERASURE.md)
records exact coverage and remaining primitive/compiler/abort gaps. One-request
enclave containment remains required. It makes no claim that every register,
stack spill, kernel copy or machine state is erased. Shutdown/no-restart and
physical memory disposition still require hardware validation.

The service disables core dumps and process dumpability, resets inherited
`SIGCHLD` auto-reaping, closes inherited descriptors above 2, redirects standard
descriptors to `/dev/null` before secrets exist, and installs a silent panic hook.
It contains no request logging or writable persistent storage. The scratch
image includes no shell or diagnostic agent. Ciphertext/public evidence alone
crosses vsock. A public hash receipt follows the encrypted response so an honest
client receives it before poweroff; it is not authentication and a hostile relay
can forge it only to cause denial of service. Disconnect cancellation is polled
between generation steps, not during tokenization or an individual forward pass.
No separately encrypted mid-request cancellation command is implemented.

Timing, access patterns, lengths, resource usage and denial of service remain
excluded. Client identity/access control and model semantic correctness are not
provided. The response-independence theorem compares complete response records
for the same current request, model, public capacities and completion status;
prior scratch/cache contents cannot select a different response. It does not
establish equal completion status, physical traces, metadata or availability.

## Executable proof scope

The [boundary proof](../boundary/PROOF.md) checks the actual handshake, policy,
canonical binding, session transcript and record/release orchestration. Private
client capabilities preserve approval through application use; the checked NK
transport permits one application attempt per direction at nonce zero, burning
failures. Its HMAC/HKDF, handshake and directional-key scheduling are checked
over individual native crypto primitives. The checked [network effects](../boundary/EFFECTS.md) tie every protocol
write, including a partial failed write, to its approved public or encrypted
origin. The [lifecycle controller](LIFECYCLE.md) checks pre-secret hardening,
one worker/session and terminal poweroff/park under explicit OS contracts. The
[concrete producer](../../docs/service-composition.md) proves that successful
released text follows from the exact current request and immutable model/tables;
errors and cancellation expose no body. The default proof workflow checks the
actual executable functions, including cross-crate trait contracts. The
[observer theorem](../../docs/observable-confidentiality.md) proves symbolic
non-deduction of protected secrets; the interpretation of real cryptographic
bytes as those terms remains a premise.

Native SHA, DH, AEAD and P384/ECDSA implementations and their byte-precise
primitive wrappers, native arithmetic, compiler/runtime and platform remain
explicit premises. Restricted certificate/path decisions and acceptance
composition are checked source; their primitive implementations remain trusted.
The separate upstream primitive replays do not change this production selection.
Source proofs do not establish physical erasure or hardware side-channel security.
The [attestation review](ATTESTATION-REVIEW.md) records its tested contract.
Noise NK authenticates the enclave; it does not provide a client identity allowlist.

## Local checks

Use Bash, Rust 1.100.0 and the repository's pinned Verus installation (see
[`scripts/bootstrap.sh`](../../scripts/bootstrap.sh)). Commands below run from
the repository root. Bootstrap/fetch dependencies before using the offline
checks. If builds run concurrently, give each a separate `CARGO_TARGET_DIR`.

```sh
source scripts/env.sh
bash tee/check-security.sh --allow-dirty
# Optional public-fixture Qwen test; no NSM/TEE is simulated as production evidence:
ZDR_NITRO_TEST_MODEL=/path/to/weights.bf16 cargo test \
  --manifest-path tee/Cargo.toml -p confined-nitro --release --all-features \
  --locked --offline --test session real_model_through_encrypted_service -- --ignored
```

The test-only private evidence registry is outside production code. Separately,
locally signed certificate/COSE fixtures exercise the actual verifier; their root
is inaccessible through its production API and is rejected by the AWS-root path.

For the trusted client on macOS/Linux:

```sh
cargo build --manifest-path tee/Cargo.toml -p confined-nitro --release \
  --locked --offline --bin nitro-client
# Run on the trusted user's machine. Policy must arrive out of band from a
# trusted/reviewed build, never be accepted from the relay merely on first use.
tee/target/release/nitro-client client-policy.json 127.0.0.1:8443 32 < prompt.txt
```

With the default Cargo target directory, this writes `tee/target/release/nitro-client`;
adjust the executable path if `CARGO_TARGET_DIR` is set. The client reads stdin
only after evidence approval and completed Noise authentication. It releases the
plaintext response to its stdout by design. Protect client input/output files and terminal history
according to the client's own policy; the parent relay must never run this client
with a confidential prompt.

## Build and launch on Linux

Prerequisites: a trusted Linux builder of the target architecture with Docker,
Nitro CLI, Python 3, OpenSSL, C build tools and the repository-local Rust toolchain;
launch additionally requires an enclave-enabled Nitro parent with allocated
CPUs/hugepages. The build script installs the matching musl Rust target and uses the locked Cargo
dependencies. The final image starts from `scratch`; it has no mutable base tag.
The EIF's kernel/bootstrap come from the installed Nitro CLI, whose version and
resulting EIF digest/PCRs are recorded. Bit-for-bit EIF reproducibility across
CLI/Docker versions has not been established.

```sh
bash scripts/bootstrap.sh
bash tee/nitro/deploy/build.sh /absolute/path/weights.bf16 \
  /trusted/signing-private.pem /trusted/pinned-signing-public.pem \
  /trusted/bin/nitro-client
# Verify the signed build/release receipts and distribute client-policy.json
# through a trusted channel before releasing private prompts.
bash tee/nitro/deploy/run-once.sh target/nitro 6144 2 127.0.0.1:8443
```

The fourth build argument binds the selected client executable to the signed release.
The application validator checks that executable against the selected ARM64 profile.
[Production qualification and witnessed capture](../../NITRO-HANDOFF.md)

The launcher does not provision EC2, edit allocator settings, enable debugging,
attach a console, or change firewall rules. Bind defaults to loopback for an SSH
forward; an explicit network bind can be supplied. One invocation serves one
client. A new request requires a new enclave launch. 6 GiB is an initial allocation
request, not a measured minimum or capacity guarantee: the image's ramfs and the
private model copy coexist, in addition to KV/scratch/runtime memory.

The build produces `service.eif`, `nitro-relay`, `measurements.json`,
`client-policy.json`, a public image context, `build-receipt.json`, and signed
`release-receipt.json` under `target/nitro`. See [release acceptance](../RELEASE.md)
for the operator-pinned key and exact source/dependency/artifact checks. ARM64 and x86-64 static service/relay binaries can also be built
locally before this step; Docker/Nitro CLI are still needed for the actual EIF.
Do not copy PCRs between architectures or builds.

## Local-client hardware test

On 2026-11-30, an ordinary Linux client on an x86-64 EC2 parent connected
over loopback TCP to the one-use relay. The relay forwarded the connection
over vsock to the measured inference service in a non-debug Nitro enclave.
The guest used two vCPUs, 5 GiB of memory, the validated BF16 model and the
AWS 6.6.79 bootstrap. The development EIF SHA-256 was
`bf91e78de761cd0a7aca6b572ce26280b2dc065c8174bdf9ab2177310ff9ff37`.
[AWS guest bootstrap](https://github.com/aws/aws-nitro-enclaves-sdk-bootstrap/releases/tag/v6.6.79)

The client built from `3f00697` rejected the first signed offer before reading
the prompt. Nitro emitted all nine attestation fields in a break-terminated
CBOR map. The updated client accepts that encoding and
verifies the signature over the original bytes. With that client, three fresh
enclave launches using the same EIF each returned `2 + 2 equals 4.` for the
public prompt `What is 2 + 2?`. The clients and relays exited successfully.
Two runs captured the public offers for offline verification against the test
policy at capture time. The third connected the client directly to the relay.
The test enclave was terminated and the temporary memory reservation released.
Tested client revision `0ffb6872d1d30c4870ea45f5d55a063642a9cd12`.

The ARM64 client built from `d05607e` also completed two fresh sessions with
this x86-64 guest. QEMU user-mode emulation ran the client on the parent.
One session captured the public challenge and offer; the other connected
directly to the relay. Both returned `2 + 2 equals 4.` and both relays
exited successfully. The ARM64 packaged verifier accepted the captured
offer at the recorded time with the exact development policy, and rejected
a different challenge, a stale offer and an altered signature.
The service used its original x86-64 image measurements throughout.
[Unsigned ARM64 client and verifier](../../proof/v2-arm64/README.md)

The archived ARM64 client selects the earlier grammar. An ARM64 release using
the revised client needs new client and verifier identities, proof selection,
operator approval, and a witnessed session for that release.
[Production handoff](../../NITRO-HANDOFF.md)

Hardware acceptance remains: production NSM evidence against this verifier,
vsock and receipt delivery, debug-image rejection, full-model peak memory,
normal/error/cancel/abort teardown, no bootstrap restart, and wrong-image/key/
model rejection. No hardware attestation, EIF launch, guest poweroff, or memory
capacity claim is implied by local checks.

References: [AWS attestation validation](https://docs.aws.amazon.com/enclaves/latest/user/verify-root.html),
[AWS PCR definitions](https://docs.aws.amazon.com/enclaves/latest/user/set-up-attestation.html),
[AWS NSM API](https://github.com/aws/aws-nitro-enclaves-nsm-api).
