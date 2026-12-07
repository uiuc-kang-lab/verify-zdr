# What erasure this implementation establishes

Complete erasure of a precisely identified software buffer is a reasonable
requirement: clear its entire owned allocation using writes the compiler must
preserve, and ensure every normal/error ownership path invokes that cleanup.
Erasing **every copy throughout a running machine** is a stronger claim. It also
covers primitive internals, compiler-created copies, registers, stack spills,
kernel memory and termination paths that do not run destructors. The current
prototype does not establish that stronger claim.

The local Snow patch fixes identifiable managed-key omissions rather than
accepting them as unavoidable. It does not change Noise messages, key derivation,
Curve25519 arithmetic, ChaCha20, Poly1305 or SHA-256 algorithms.

## Fixed software-owned copies

The selected suite is `Noise_NK_25519_ChaChaPoly_SHA256`, using Snow's default
resolver and the Nitro RNG on the server. The vendored Snow 0.10.0 source and
patch provenance live in [the Snow patch record](vendor/snow/PATCH.md).

The production handshake/transport state machine now lives in checked
`boundary::noise_nk`; it uses Snow's resolver primitives. Its native
`noise::Secret` owns a `Zeroizing<[u8;32]>` for seeds, shared secrets, chaining
keys, hashes and split keys. Checked HMAC/HKDF explicitly call the wipe primitive
on pad and expansion-input arrays. The native primitive adapter wipes its owned
seed/shared/hash staging buffers. Those calls and ownership decisions are
checked or directly visible. Explicit slice cleanup in the Noise adapter,
`SecretBuffer::clear` and NSM adapter delegates to `memory::clear_bytes`.
The separate [native-wipe checker](../proof/native-wipe/README.md) certifies that
helper and the Noise tail adapter in a fresh default Linux ARM64 service when
replay passes: the selected initialized span is zero on normal return, with
frame and modeled event-safety properties. A pending extension targets the
linked 292-byte HMAC caller and its two 64-byte pads, conditional on native hash
domain, return and frame contracts. Fresh acceptance and production discharge
of those contracts remain outstanding. The caller also contains inline digest
clearing; that is distinct from the proposed pad theorem. Hash-private stack
copies, SIMD/register copies, other callers, destructors and spare capacity
remain separate obligations. This does not establish erasure on abort.

The table records the retained vendor patch as well. Snow's builder, keypair,
handshake checkpoints, rekeying and PSK state are now exercised by reference and
compatibility tests rather than used for the selected production NK schedule.

| Storage | Cleanup implemented |
| --- | --- |
| `Keypair.private` returned by Snow (reference path) | `Drop` zeroizes the owned vector; the production adapter separately owns its generated private vector in `Zeroizing` |
| Default resolver's Curve25519 private key | `Zeroizing<[u8; 32]>` clears on replacement and drop |
| DH generation/set staging, DH output and returned Montgomery shared point | Zeroizing owners cover normal success and error return |
| Default resolver's ChaChaPoly transport/handshake key | `Zeroizing<[u8; 32]>`; the AEAD constructor borrows the key slice without an additional array-to-key conversion |
| Symmetric chaining key and rollback checkpoints | Zeroizing owners; checkpoint is an explicit clone, no longer an implicitly `Copy` secret state; each copy clears when dropped or replaced |
| HKDF outputs, split keys and HMAC `ipad`/`opad`, inner digest and temporary key | Zeroizing owners include early-return paths |
| Default cipher rekey temporary ciphertext/key | Zeroizing owners |
| SHA256/SHA512 result arrays in Snow's resolver | Explicit zeroization after copying the result to its caller |
| Retained SHA256/SHA512 hash object state/buffer | Two narrowly audited `Drop` implementations use `zeroize_flat_type` on the complete flat hash object; pinned field graph and static no-drop/size/alignment checks are recorded in the vendor patch |
| Snow's owned PSK array and builder staging | Zeroizing owners; the deployed NK suite does not use PSKs |
| RustCrypto Poly1305 state | Existing `zeroize` feature enabled, covering its selected software/architecture state destructor |
| RustCrypto Curve25519 state | Existing `zeroize` feature enabled; this activates only the cleanup explicitly implemented by upstream, not every arithmetic local |
| RustCrypto ChaCha20Poly1305 key and ChaCha20 core | Existing upstream key/core drop cleanup was already enabled; retained unchanged |
| Raw and decoded NSM entropy buffers | The narrow NSM patch wipes the raw CBOR heap allocation; the adapter wipes decoded entropy and zeroes partial output on RNG failure |

These are concrete cleanup mechanisms in the selected core and retained vendor
code; the rows above distinguish their production reachability. `zeroize`
provides the non-elidable clearing mechanism; Rust ownership/destructor behavior
and code outside the selected cleanup certificate remain part of the trusted base.
Stack moves and compiler copies made while creating a `Zeroizing` owner are not
covered merely because the final owner has a destructor.

## Trusted client prompt

After authenticating the enclave, the client reads its cloned stdin descriptor
into a single preallocated `Zeroizing<Vec<u8>>` of `MAX_INPUT + 1` bytes.
The Verus-checked `boundary::prompt::read_to_limit` loop retries interrupted
reads and appends short reads in order. EOF returns exactly the prefix received.
Filling the last byte rejects an oversized prompt without reading another byte.
A read error returns that error and leaves only the previously received prefix
in the input trace. The adapter rejects a count greater than the supplied slice.
The proof assumes the native read reports the bytes transferred and each error
transfers none. Repeated interruptions can prevent termination. Rust allocation,
descriptor behavior and the owner's eventual zeroization remain native premises.

## Trusted client response

The client checks the authenticated response status before opening stdout.
Only a complete response yields a `boundary::stdout::CompleteBody`. Its
checked `write_to` method emits the response body in order, retries interrupted
writes, and flushes once after the last byte, including for an empty body.
A zero-byte write or hard write error leaves a strict prefix accepted by the
descriptor and skips the flush. A flush error reports failure after all bytes
were accepted. The native adapter preserves the error and rejects impossible
write counts. The proof assumes each successful native write accepts its
reported prefix and each failed write accepts no bytes. The destination and
any copies retained there are under the trusted client's control.

To replay both client I/O proofs and the eight semantic mutations, source
`scripts/env.sh` and run `python3 tee/boundary/check-client-io-proofs.py`.

## Precisely identified remaining gaps

1. **SHA-2 primitive internals.** The locked `sha2` 0.10.9 has no zeroize feature.
   `BlockBuffer::reset` resets its position, not every byte of storage. The
   audited Snow destructor clears the retained `Sha256`/`Sha512` object and its
   buffer on drop; it does not cover transient compression schedules, copied
   working state or other key-derived locals inside `sha2`/`digest`/`block-buffer`
   invocations. Those require a deeper primitive/object-code erasure argument.
2. **Curve25519 primitive internals.** In `curve25519-dalek` 4.1.3,
   `MontgomeryPoint::mul_clamped` and `mul_base_clamped` take the scalar by value
   and construct a local scalar. Enabling `zeroize` does not give every such
   local a wiping destructor; `Scalar` remains `Copy`. Arithmetic working values
   and backend temporaries are not exhaustively cleared by this patch.
3. **Other primitive/backend working values.** ChaCha and Poly1305 retained
   objects have cleanup, but that is not a proof that all compression/multiply
   locals, vector registers or backend stack slots are cleared. No such claim is
   inferred from the existence of a `Drop` implementation.
4. **Compiler/runtime copies.** Rust move semantics do not promise to overwrite
   an object's previous stack location. Calling conventions can copy an array;
   optimization can spill secret values. A source ownership proof plus volatile
   clearing establishes neither a complete register scrub nor an exhaustive
   object-code memory-erasure theorem.
5. **Abnormal termination.** Release uses `panic = "abort"`; abort, forced kill,
   whole-guest OOM and power loss can skip destructors. The supervisor handles a
   worker exit by requesting guest shutdown, but does not execute a wipe of a
   dead worker's entire address space. Shutdown/no-restart and physical memory
   disposition still depend on the measured guest and Nitro guarantees.
6. **The rest of request execution.** The erasure patch is a crypto/key inventory,
   not an inventory of every tokenizer/inference intermediate, kernel copy or
   trusted-client copy. The designated request/output buffers have their own
   cleanup and confinement evidence. This document does not silently extend that
   evidence to every other allocation in the system.

The patch is scoped to the selected default-resolver suite. Alternative Snow
resolvers, optional cipher/KEM algorithms and raw-key-export APIs are not approved
by this review. Changing algorithms or enabling such APIs requires revisiting the
inventory and client-approved measurement.

The separate [upstream proof-reuse work](../proof/crypto-reuse/README.md) and
[candidate adapter](../proof/crypto-reuse/adapter/README.md) do not replace this
production dependency graph. The candidate matches the upstream SHA/AEAD build
features, including disabled optional zeroization; it also uses fresh SHA
finalization instead of the retained production hasher and its patched drop.
The checked buffer bridge covers staging/copying and cleanup calls under native
contracts. Functional primitive replay and that source proof do not establish
erasure of the candidate's native state, temporaries, stack or registers.

## Tests and what they demonstrate

The [native-wipe reproduction instructions](../proof/native-wipe/README.md)
describe the separate machine proof and its source/artifact-bound receipt.

`tests/crypto_erasure.rs` observes actual initialized key byte ranges immediately
before the allocator frees them. It checks the generated private-key vector,
default DH private array and default ChaCha key array after their real `Drop`
paths. The forwarding test allocator never inspects freed memory or arbitrary
padding. The ChaCha assertion is tied to the pinned resolver's single initialized
32-byte field, with size/alignment checked before observation.

The same tests reproduce upstream's X25519 known-answer result and its complete
`Noise_NK_25519_ChaChaPoly_SHA256` Cacophony vector, including both handshake
messages, final handshake hash and four transport ciphertexts. Existing service
tests exercise the patched dependency through authenticated requests and errors.
These tests detect specific cleanup or compatibility regressions. They are not
a formal proof that every stack/register/dependency copy has been erased.

Run the targeted tests in Bash from the repository root after bootstrap:

```sh
source scripts/env.sh
cargo test --manifest-path tee/Cargo.toml -p confined-tee \
  --test crypto_erasure --locked --offline
cargo test --manifest-path tee/Cargo.toml -p confined-tee \
  --test crypto_erasure --release --locked --offline
```

## What a stronger erasure claim would require

First define the claim's memory domain and termination conditions. For example,
“these owned software allocations are cleared on normal return” and “no prior
request can be recovered from any machine state after guest destruction” have
different proof obligations.

A complete claim for all live software state needs audited primitive cleanup,
closed allocation/ownership coverage, and code-generation/runtime guarantees
for the relevant target architectures. A claim covering abort also needs a
trusted mechanism outside the killed worker that disposes of its memory. A claim
covering physical memory, registers and hardware caches requires the platform's
specified teardown behavior and its trusted implementation. They cannot be
replaced by one more application-level `Drop` function.

Until those obligations are discharged, the enforceable policy remains one
request per enclave lifetime, with no live-session reuse and no bootstrap restart.
The process can remain safely confined even if an untrusted parent delays
termination. The [lifecycle proof](nitro/LIFECYCLE.md) keeps residual memory
private until platform teardown under its explicit OS/Nitro contracts; worker
exit and software wiping never imply complete erasure. The
[stronger assurance plan](../docs/formal-assurance-plan.md) describes how to
strengthen the software and compiled-code argument while retaining an explicit
platform teardown assumption.

In both recorded BF16 service images, 8,168 bytes of the final layer's temporary K/V record survive the normal decoder return. The linked reset clears the decoder's cache and activations. An immediate reset with a disjoint private frame preserves the retired temporary. Later stack reuse and deallocator-internal writes remain open. [Compiled K/V lifetime and scope](../proof/model-decoder/KV-LIFETIME.md)
