# SHA-256 of the response ciphertext at both endpoints

The trusted client and both recorded AArch64 services compute the same reference SHA-256 for every admitted response ciphertext of 26 through 61,466 bytes. The client hashes the authenticated ciphertext received on its connection. Each service hashes the ciphertext it submitted to its writer. At both endpoints the slice includes the transport tag and excludes the four-byte header. When the two slices agree, their digest values agree. The client and service caller proofs establish the local slices independently. [Native wrapper cuts](response_digest_machine.py) · [Worker receipt check](service_receipt.md) · [Client response decision](client_application_verdict.md)

| Endpoint | Native digest entry | Destination, source, length | Receipt caller resumes at |
| --- | --- | --- | --- |
| Both services | `0xb07e10` | X0, X1, X2 | `0xb05d8c` |
| Trusted client | `0x38efa4` | X8, X0, X1 | `0x384348` |

The checker verifies both call instructions in the actual images. Each wrapper passes the original complete blocks, final padding blocks and preceding chaining state to its linked compressor. It writes all eight resulting words in big-endian order to the original destination and restores the caller's stack and preserved integer registers. The service and client wrappers have different entry code, and their linked compression, copy and zeroing routines have identical bytes at the recorded addresses.

Write the input length as `64k + r`, with `0 ≤ r < 64`. For positive `k`, the first compression uses the standard IV, original base pointer and exactly `k` blocks. For `k = 0`, the wrapper starts padding directly from that IV. The linked copy receives the suffix starting at byte `64k` and copies exactly `r` bytes. The native marker store then writes `0x80`. With a remainder of 63 it fills the last byte, and the wrapper proceeds directly to compression. For the other remainders the bounded zero operation fills the remaining bytes.

| Remainder | Final input to the compressor |
| --- | --- |
| 0 through 55 | A single block containing the suffix, marker, zero padding and original bit count in the last eight bytes. |
| 56 through 63 | A first block containing the suffix, marker and any remaining zeros. The next call uses that resulting state, 56 zero bytes and the original big-endian bit count. |

The checker enumerates the 102 reachable combinations of prefix presence and remainder for each ELF. Within each case the length, suffix contents, intermediate chaining words and live addresses are symbolic. The full-block prefix is represented by its memory extent and the state returned by its compression. Both solvers check argument and return cutpoints, block contents and output bytes. Eight instruction mutations per ELF exercise the count, copy source, marker, padding selection, length encoding and digest ordering. [Checker](check_response_digest.py) · [Evidence](response_digest_evidence.json)

The numerical conclusion composes these wrapper checks with the previously verified HOL Light contracts for the actual compression loop, bounded memcpy and zeroing, padded-message result and digest encoding. The checker verifies the recorded theorem fingerprints, ELF identities, IV and linked code ranges. Each compression successor in the wrapper check ranges over all 32-byte states, so it applies in particular to the exact numerical successor in the compression theorem. The Triton model of the two 16-byte `REV32` instructions uses the four architectural 32-bit lanes. The earlier independent HOL proof checks these two encodings directly at the service entry's return sequence. The client executes the same encodings. The combined certificate uses the AArch64 symbolic executor, SMT solvers and HOL evidence. The earlier single HOL subroutine theorem covers the positive multiples of 64. [Compression contract](../../experiments/static-sha256/compress_blocks.ml) · [Message-padding theorem](../../experiments/static-sha256/sha256_stream_spec.ml) · [Original wrapper proof](../owned-model-sha256/README.md)

The machine layout includes immutable correctly mapped code and IV, a live input slice of exactly the supplied length and a disjoint writable 32-byte output, and 528 bytes of aligned, non-overlapping stack for the wrapper and compressor. The execution assumes ordinary calls and returns and a stable source slice. This result concerns digest values and bytes. Timing and cache observations are separate properties.

```sh
python3 proof/model-decoder/check_response_digest.py "$ORIGINAL_ELF" "$FRAMED_ELF" "$CLIENT_ELF" > /tmp/response-digest.json
cmp /tmp/response-digest.json proof/model-decoder/response_digest_evidence.json
```
