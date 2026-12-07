# From the returned NSM document to the client's borrowed offer

For either selected service ELF, let `D` be the document in the successful native issuer return and `n = len(D)`. Given successful setup and writes, for `1 ≤ n ≤ 12,262` the service offers the following bytes on the accepted socket. The client's original offer decoder borrows exactly `D` from its own receive buffer when the ordered prefix arrives byte for byte. Sender and receiver may use different finite partitions for their successful transfers.

| Offset in the stream | Bytes | Value |
| ---: | ---: | --- |
| 0 | 4 | Big-endian length `176 + n` |
| 4 | 4 | ASCII `ZTO1` |
| 8 | 32 | Responder public key from the successful setup |
| 40 | 128 | Four deployment digests in their original order |
| 168 | 4 | Big-endian request limit 16,392 |
| 172 | 4 | Big-endian response limit 61,440 |
| 176 | 4 | Big-endian document length `n` |
| 180 | n | Bytes of the live returned allocation, in order |

A canonical empty document can be returned by the issuer. The worker takes its failure path before encoding or sending an offer. The protocol allows 16,384 evidence bytes. The selected NSM reply buffer holds 12,288 bytes including CBOR framing, which gives the smaller bound above. A full frame occupies 181 through 12,442 bytes.

## Native composition

* The accepted-descriptor result identifies the stream in the worker's stack slot at `SP+0x138` for each service image. The previous responder-owner proof establishes key, deployment and binding provenance for successful setup on the original service. This check takes the successful constructor output, public key, binding and deployment as inputs. It executes the worker's real setup call and stack allocation, then resumes at the successful constructor return at `0xb0e724` on both images.
* At the native call to `Nsm::evidence`, the checker verifies the binding bytes, hidden result pointer and return address `0xb0e780`. It instantiates the canonical-response rule with the exact Rust Vec `(n, p, n)`, including the empty sentinel. The actual aggregate copies and register/stack operations carry `(p, n)` to `offer::encode` at `0xb4c2dc`. The two worker writes take the length prefix and encoded body in that order. Failure at either write takes the worker's failure branch.
* The linked encoder produces all 176 header bytes. For `n ≥ 17` its vector loop copies `16 floor((n−1)/16)` bytes. The scalar loop copies the remaining 1 through 16 bytes. An induction step checks each exact load, store, value, offset, progress test and next PC for an arbitrary index and source value. The encoder restores SP and the callee-saved integer bank on its original return.
* For each of the two writes and two reads, an arbitrary cursor `i < extent` reaches the Linux syscall with that endpoint’s original socket descriptor, pointer `base+i` and remaining count `extent-i`. The service uses `sendto` with `MSG_NOSIGNAL` at `0xb8e08c`. The client uses `recvfrom` with flags zero at `0x56d9bc`. Both pass null peer-address arguments. A return count `0 < k ≤ extent−i` advances to `i+k`, and precisely `i+k = extent` completes the loop. A zero return stops the operation. At the application error classifier's return, Interrupted retries at the same cursor and a hard error stops. Induction on a finite successful sequence covers independent write/read splits. Transfer and retry preserve the caller's live registers and memory outside the identified spills, receive buffers and prefix initialization.
* The real client checks the big-endian announced length against its receive capacity. Its decoder at `0x524430` returns the public key, deployment, numerical limits and borrowed document `(body+176, n)` at `0x382c04`. At every position inside that slice, the copy induction, stream prefix property and receive induction identify the byte at the same position of the issuer's allocation.

The transfer rules require valid disjoint live buffers and stack frames, an uncancelled musl thread, ordinary Linux stream counts, and a received prefix that preserves byte order and values. Classified-error retry takes the native error classification as an input. A relay can delay, truncate, replace or replay data. Delivery and eventual progress are external conditions.

## What approval establishes

The selected-client approval proof consumes this exact slice in its canonical ES384 success domain, covering lengths 364 through 12,262 subject to its envelope, parser and certificate conditions. It checks the offered key, deployment, challenge-derived binding, measurement and policy before Noise initiation. Attributing an approved statement to the intended issuer additionally uses genuine issuance with the requested binding, the trusted root and certificate/signature/hash contracts, a trustworthy clock, and the challenge and policy assumptions. The byte-preserving result identifies the particular service allocation on an honest forwarded prefix. On another prefix, the verifier applies its own checks to the bytes actually received. A connected descriptor establishes a local socket association. The relay's identity and a live Nitro device require external evidence.

[Issuer response](../nsm-issuer/DEVICE-HANDOFF.md) · [Accepted socket](../model-decoder/accepted-socket-evidence.json) · [Responder setup](../model-decoder/RESPONDER-OWNER.md) · [Selected client approval](../client-approval/README.md)

## Replay

Use CPython 3.12 and the pinned Triton wheel in `proof/nsm-issuer/request-requirements.txt`. Both Z3 and Bitwuzla must discharge the symbolic negations. The lifter's fallback conditional-compare behavior and missing conditional-add semantics are handled at the bound CCMP/CCMN instructions using Arm's conditional NZCV rule. The whole-ELF and predecessor-evidence hashes select the exact three binaries. Each symbolic result records the ordered instruction-address and opcode digest.

```sh
python proof/offer-wire/check.py original "$ORIGINAL_SERVICE" "$SELECTED_CLIENT" --controls --clang "$CLANG" --lld "$LLD" --qemu "$QEMU"
python proof/offer-wire/check.py framed "$FRAMED_SERVICE" "$SELECTED_CLIENT" --controls --clang "$CLANG" --lld "$LLD" --qemu "$QEMU"
```

The paired QEMU control supplies a successful constructor context and a canonical kernel reply containing the historical AWS fixture. It runs the service's original worker, allocator, serializer/decoder, offer encoder and socket calls from the documented cutpoints. The test limits each real send at its syscall to force five short writes, captures those bytes from a local socketpair and forwards the captured buffer to the unchanged client over loopback TCP in six reads. Debugger observations compare the issuer allocation, both endpoints' memory, and the actual socket contents. The client rejects the historical document before Noise. Additional runs change the magic or truncate one tail byte. Eight instruction substitutions exercise pointer provenance, wire byte order, vector/scalar copying, cursor progress and the final borrowed slice. These runs use local sockets and a synthetic device response.

[Recorded results and replay fingerprints](evidence.json)
