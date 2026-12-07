# Seven frames on one client session

A successful ordinary client connection followed by a completed request yields seven framed application messages in chronological order. The same underlying I/O object and the established transport returned by the accepted handshake are used for the request. The verified frame journal records a successful send after its write and flush return and a successful receive after the full reader returns its payload. TCP segmentation, syscall boundaries, receipt delivery to the remote service, and service completion require separate evidence.

For prompt byte length `p`, completed response body byte length `r`, and offer payload length `o`, the payloads and offsets are as follows. Offsets are relative to the beginning of the corresponding direction of this exchange and include the four-byte big-endian headers. They are half-open.

| Phase | Client direction | Payload bytes | Range in that direction |
| --- | --- | --- | --- |
| Challenge | Send | 32 | [0, 36) |
| Offer | Receive | o | [0, 4 + o) |
| First handshake flight | Send | 48 | [36, 88) |
| Second handshake flight | Receive | 48 | [4 + o, 56 + o) |
| Encrypted request | Send | 33 + p | [88, 125 + p) |
| Encrypted response | Receive | 26 + r | [56 + o, 86 + o + r) |
| Receipt | Send | 32 | [125 + p, 161 + p) |

The generic offer carries a 176-byte header followed by 1 to 16,384 evidence bytes. The selected authority may impose a tighter signed-document limit. The ordinary client permits up to 16,384 UTF-8 prompt bytes and 61,440 output bytes. It reads and validates the prompt after connecting, constructs the `ZNR1` request, and uses an all-zero eight-byte request identifier. Its encrypted request contains an eight-byte application header, a nine-byte record header and a sixteen-byte encryption overhead. The authenticated response contains a ten-byte record header and sixteen bytes of encryption overhead. The final receipt is the native `ReceiptHash` SHA-256 of the response ciphertext payload, excluding the four-byte wire header. Confidentiality and the concrete cryptographic implementation retain their existing premises.

In the challenge envelope, the 32 bytes starting at offset 4 are the exact nonce sent to approval. In the offer envelope the magic occupies [4, 8), the responder key [8, 40), and the four deployment identifiers [40, 72), [72, 104), [104, 136), and [136, 168). The request and response limits start at offsets 168 and 172, and the evidence length starts at 176. The original evidence starts at offset 180. `offer_projection` connects these slices with the approval used by the established transport. For the ordinary Nitro adapter, `nitro_evidence` gives the existing authority authentication relation on those precise evidence bytes.

`exchange` uses the normal packet sequence with supplied successful buffers and an admitted prompt length and token count. The checker inserts the original executable bodies of `effects::connect` and `effects::request` into the journaled projection. Their frame reads and emissions delegate to the original frame reader and sender. The added state and chronology records are ghost-only. The staging adds two proof postconditions to the original accepted-client module, retaining its executable body. Source checks bind the projection to the normal client’s stream, prompt encoding, SHA-256 receipt adapter, status decoding and stdout authorization order. The native client constructs a fresh checked adapter around the same borrowed stream at the two call sites. Its verified constructor preserves both byte histories of the underlying stream. Native I/O assumes successful calls transfer the returned bytes. Only Complete authorizes unbuffered application output. An authenticated error status can also produce a receipt.

The replay inspects the two existing completed local model-answer peers. Both archives begin at an already approved handshake input, so they support the five-frame suffix. Each recorded ciphertext receipt is checked against that peer’s original encrypted response and the archived directional byte counts. The replay has no same-execution public challenge or attestation offer for those runs. The seven-frame result is a conditional source theorem. A deployed claim still needs an actual selected release and public capture, authenticated authority and Noise behavior, and a correspondence between those executions and the selected application.

`session_frames.check_lengths(lens, prompt_bytes, completed_response_bytes)` validates seven frame payload lengths against the ordinary Complete path. It returns the chronological tuple and raises `ValueError` on an invalid shape. The function does not authenticate the frames, check UTF-8 content or establish response completion.

```bash
source scripts/env.sh
python3 proof/client-session-frames/check.py --verus "$ZDR_VERUS"
```
