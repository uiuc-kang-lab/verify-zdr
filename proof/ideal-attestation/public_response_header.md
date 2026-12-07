# What the public response limit determines before a frame is complete

Once a response frame is selected, its four-byte big-endian header encodes the ciphertext size. A permitted response has ten bytes of record framing and sixteen bytes of transport overhead. For an actual response body of length `b`, the header encodes `26 + b`. With only the approved upper limit and an already acknowledged write cut, the executable prefix function emits the following bytes for every admitted response.

| Public maximum body length | Longest header prefix fixed by that maximum |
| --- | --- |
| Zero | All four bytes, `00 00 00 1a` |
| 1 through 229 | Three bytes, `00 00 00` |
| 230 through 61,440 | Two bytes, `00 00` |

The proof applies to the existing frame writer and the production big-endian codec. It covers an interrupted write, a short write and a stopped writer at any permitted cut within that prefix. Its inputs carry no private answer, ciphertext payload or future event. Selection of a frame and the time of each write are separate observations. [Prefix constructor and writer theorem](public_response_header.rs) · [Original frame writer](../noise-packets/application_frame.rs)

For each positive maximum, two in-range body lengths give the same forced prefix and disagree on the next byte. For a maximum up to 229, lengths zero and one suffice. At a maximum of 230 or above, lengths zero and 230 cross the first big-endian carry. If the scheduler has the same public information and random-coin law for both lengths, the proof shows that the sum of its two probabilities of *failing to emit the correct next byte when required* is at least one. This includes waiting when the byte is due. The conclusion concerns this prefix-only comparison. Establishing such indistinguishable prior histories for an actual deployment, accounting for other authorized observations and deciding when a byte is due all require additional evidence.

The ordinary Rust fixture checks accepted cuts against independently encoded lengths and exercises public maxima on both sides of the threshold. [Fixture](public_response_header_vectors.rs) · [Verification evidence](public_response_header_evidence.json)

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_public_response_header.py > /tmp/public-response-header.json
cmp /tmp/public-response-header.json proof/ideal-attestation/public_response_header_evidence.json
```
