# Matching first traffic keys and the application response

`traffic_application::completed` proves that the client-authorized output is the prefix of the actual handler’s produced bytes selected by its Complete result. The request, response, receipt and encrypted records agree on their respective executions. The theorem calls the checked duplex application theorem with both of its directional compatibility obligations proved for the reached ciphertext. [Application theorem](application.rs) · [Duplex predecessor](../duplex-application-response/README.md)

The application conditions retain ordinary successful endpoints, the two observed directional relay segments and the two scoped digest agreements. Each endpoint’s initial send and receive slots must realize the corresponding slots of one valid jointly constructed Noise NK pair. The endpoints can have different primitive types. The four individual provider interpretations are a sender’s numerical seal for its allowed records and a receiver’s numerical open for its one reached ciphertext, once in each direction. Each directional conclusion follows from the local arithmetic at the two methods.

## Packet and channel equations

The Verus model expands the RFC 8439 ChaCha quarter round, ten double rounds, counter addition, little-endian byte extraction, Poly1305 clamping and the accumulator modulo `2^130−5`. Block zero supplies the one-time authenticator key. The payload starts at block one. Both first application operations use nonce zero and empty associated data. The authenticated bytes are the ciphertext, zero padding to a 16-byte boundary, the 64-bit little-endian zero AD length and the 64-bit little-endian ciphertext length. The proof establishes the 16-byte tag boundary, equality of the complete recomputed tag and cancellation of each stream byte under XOR. It covers every payload allowed by the client or server role. The quarter-round sample from section 2.1.1 and byte-order and padding examples are checked by the verifier’s numerical evaluator. [Numerical proof](traffic.rs) · [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439)

The staged handoff uses the original `Opening::start`, `Opening::respond` and `Answer::complete` that pass the two real 48-byte flights between the source endpoints. The checked constructor suffices with matching DH shared secrets, public-key and hash widths, and a roundtrip restricted to the empty handshake plaintext with 32 bytes of associated data. The resulting pair has two 32-byte directional key equalities. Independently executed endpoints require evidence linking ownership of their key slots to this paired construction. [Source handoff](../noise-packets/source_transport_handoff.rs) · [Paired record corollary](pair.rs)

The actual `noise_nk::Channel::seal_once` preserves its receive key, receive-used bit and receive counter. Its trait-forwarding implementations preserve the incoming function at every ciphertext. The proof carries this equality through `Established::request`, `effects::request` and the retained `authorize` witness. Thus compatibility of the service reply transfers to the actual application’s post-send receive relation, even though its sent log has grown by one. The abstract History uses an existential post-send witness. The proof establishes its incoming answers. Any native-object identification remains a separate premise. [Joined staging](stage.py)

## Selected native methods

| Record | Sender | Receiver | Plaintext bytes |
| --- | --- | --- | --- |
| First request, T1 | Client `0x5138c8` | Service `0xb41eac` | 9–61,449 |
| First response, T2 | Service `0xb42330` | Client `0x5137d0` | 10–61,450 |

The method ranges produce request wire lengths of 25–61,465 and response wire lengths of 26–61,466. The selected service’s request caller admits at most 16,401 plaintext bytes. Its verified open provider admits 1–65,519. The client checks its own response cap. Source allocation, capacity, normal return, nonoverlap, vtable and CPU conditions from the four native proofs still apply. [Client send](../model-decoder/client_request_seal.md) · [Service receive](../model-decoder/TRANSPORT-PUBLIC-OPEN.md) · [Service send](../model-decoder/TRANSPORT-SEAL.md) · [Client receive](../model-decoder/client_response_open.md)

The checker rebinds seven common ChaCha and Poly1305 machine-code ranges to each actual ELF and the frozen client and service numerical receipts. It checks five common HOL statements on both client directions, the archived complete service-open kernel transcript and both native handoffs. The client’s receive slot moves from Established offset 32 to Awaiting offset 40. The source-level interpretation of the native numerical postconditions in the Verus model remains a cross-prover interface. These checks establish software facts under the stated memory and primitive conditions. Deployment key agreement, forgery probabilities and release identification require separate evidence. [Client handoff](../model-decoder/client_transport_handoff.md) · [Service handoff](../model-decoder/service_transport_handoff.md)

For each of the two frozen service images and both QEMU CPU profiles, an ordinary ARM64 fixture sends 79 public records in each direction. It passes the sender’s actual return buffer to the opposite image’s public open and checks the returned count and complete plaintext. All 64 ChaCha remainders, both application bounds, and the service request-cap boundary are exercised. A separate cryptography implementation checks the same wire returns. The fixture uses published deterministic test keys and caller-owned buffers. It emits only the returned payload. [Native runner](native.py) · [Public method fixture](provider.S)

## Replay

Use the pinned Verus release, the three recorded original ARM64 ELFs, Clang, LLD, QEMU and the repository’s numerical Python environment. The existing recorder checks each original ELF load segment, including permissions and zero fill, in the temporary executable. Run from the repository root with a scratch directory large enough for those files.

```sh
python proof/duplex-traffic-keys/check.py \
  "$CLIENT_ELF" "$ORIGINAL_SERVICE_ELF" "$FRAMED_SERVICE_ELF" \
  --verus "$ZDR_VERUS" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" --check
```
