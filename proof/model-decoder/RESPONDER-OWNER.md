# Which key opens the first application request?

In the original service ELF, the first Snow decrypt call on a successfully established worker connection uses **T1 from that worker's own responder Split, with nonce zero**. The static private input comes from the first randomness call in the worker's server setup. The second randomness call supplies the responder's ephemeral secret. The responder accepts the first handshake record from the worker's stream, returns its second record to that stream, and borrows it again to read the application request. The native caller check starts after a successful challenge read, before the call to `server::start`. Its initial state contains a provider and preallocated worker buffers. It supplies no handshake state, handshake output or traffic key.

## Evidence across the service calls

| Original service address | Checked handoff |
| --- | --- |
| `0xb05984 → 0xb0e428` | The worker passes its challenge, deployment fields, original provider and request/response limits 16,392 and 61,440 to `server::start`. |
| `0xb080e0 → 0xb0e724` | The constructor receives the generated static scalar, its public key and the digest computed from this challenge, public key and deployment digest. It returns the same 56 provider bytes, initialized CK/H, static scalar/public, binding, waiting stage 4 and success discriminant 1. The evidence operation receives the same binding. The offer encoder receives the matching public key, deployment and evidence slice. |
| `0xb059a0 → 0xb05c14` | The worker saves all 632 bytes of this returned Started, reads the 48-byte first flight and restores the same 632 bytes for finish. The first flight, the offer writes, the second-flight write and the subsequent application frame all use the same worker stream borrow. |
| `0xb06660 → 0xb06eb8 → 0xb07528` | The empty-payload reader gets that exact wire, initialized CK/H and static seed. Its successful peer public key and updated CK/H are forwarded to the writer together with the second generated seed. The writer's committed CK reaches responder-role Split, and the writer's 48 bytes are used for the reply. |
| `0xb41e90 → 0xb41eac` | The worker's installed cipher object is set from channel offset 32 using the original linked method. All 32 bytes in that object at decrypt entry equal the first HKDF output. Nonce and AD length are zero. Wire and private destinations, along with their lengths, are those in the accepted-request proof. |

The byte-addressed interpreter executes 2,029 instruction or summarized-call transitions, including the original linked memcpy for both 408-byte moves and both 632-byte moves. Formal byte labels retain arbitrary seed, key, digest and packet values throughout the caller. The successful length branches are checked pointwise for every evidence length from 1 through 16,384 and, independently, every first encrypted request length from 25 through 16,417. Eleven one-instruction replacements each fail their indicated assertion. The checker binds both ELF digests, original vtable slots, protocol literals and the existing 59 native handshake image snapshots. It records the hashes of seven earlier HOL Light theorem statements. [Finish and Split](FINISHED-CHANNEL.md) · [Accepted-stream read and authenticated application input](ACCEPTED-REQUEST.md)

## Honest matching peer and the remaining boundary

Let `a` be an honest client ephemeral scalar, `s` the generated responder static scalar and `b` the generated responder ephemeral scalar. Suppose the client accepts this offer's public key and binding, the service receives the client's exact first record, and the client receives this server's exact reply. The role equations then predict the following values, using `pub(x) = X25519(x,9)`.

1. The first shared secret is `X25519(a,pub(s)) = X25519(s,pub(a))`. HKDF from the Noise protocol name yields the first updated CK and empty-payload handshake key.
2. The second shared secret is `X25519(b,pub(a)) = X25519(a,pub(b))`. HKDF from the first updated CK yields the final CK and the second empty-payload handshake key.
3. `HKDF(final CK, empty)` yields `(T1,T2)`. The client specification sends under T1 and receives under T2. The machine-checked service caller forwards T1 to decrypt and reserves T2 for sending.

The two equalities use the earlier honest-generated-key X25519 theorem. The role calculation uses equality and substitution of the same hash, HKDF and tag computations. Every application of a cryptographic or I/O summary in the caller checks its actual arguments. The caller result assumes the helpers' specified success, frame and memory effects, installed primitive objects, valid disjoint regions, an accepted deployment configuration, and successful nonempty evidence allocation. In particular, preimage construction, evidence production, offer encoding, I/O and cryptographic function values use their contracts. The article does not supply a deployment attestation observation. The accepted socket identifies a local owner. Associating a remote peer with that owner requires the honest-peer and exact-packet hypotheses above or a separate computational origin result.

The previously verified selected client has a universal first-flight writer theorem. The qualified service's honest-handshake theorem uses the service image's own native reader and writer for one flight. A universal selected-client second-flight reader, empty-input HKDF and installed-channel theorem at the following client addresses is still open. The QEMU evidence checks these selected-client routines on explicit inputs.

## Cross-image executions

Four deterministic client/static/ephemeral/binding tuples run on both QEMU `max` and `cortex-a53`. The original client `initiate` emits the first record. The original service `build_responder` and `Started::finish` consume it and return the second record and the 64 channel-key bytes. A fresh, identically seeded client runs its real `initiate` into the caller's handshake record, verifies the saved first record, and enters the success continuation of `effects::connect` at `0x3837c4` with the service reply. The guest then runs its actual `read_handshake` at `0x384398`, Split at `0x384cb4`, and key stores through `0x3838e4`. A read-only QEMU observer inspects those slots and the native rejection cut. The fixtures supply deterministic test entropy, the ordinary initiating state and the completed second-read buffer. They do not exercise live remote attestation or the full client network loop.

Both reciprocal key pairs, all 48 bytes in each message, and the first client's CK/H match an independent X25519, SHA-256, HMAC-SHA256 and ChaCha20-Poly1305 computation for all eight paired executions. Eight changed first tags return None from the service's native reader. Eight changed second tags and six replies from a different session take the native client's rejection branch. The receipt includes the packet and key digests by trial. [Replay receipt](responder-owner-evidence.json)

From the repository root with Capstone, Python cryptography, Clang, GNU-flavor LLD and qemu-aarch64 installed, run

```sh
python3 proof/model-decoder/check_responder_owner.py ORIGINAL_SERVICE_ELF SELECTED_CLIENT_ELF \
    --clang clang --lld ld.lld --qemu qemu-aarch64 --output /tmp/responder-owner.json
```
