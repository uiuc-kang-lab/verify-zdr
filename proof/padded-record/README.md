# Fixed-size encrypted application records

This experimental codec pads both directions to body limits chosen in the public authenticated profile before the private input is available. Each original record sits inside a new plaintext envelope. A four-byte big-endian length identifies the original record, and zeros fill the remainder. The length and zeros must go inside the Noise authenticated encryption. The outer TCP or vsock frame carries only the ciphertext size.

| Direction | Encrypted plaintext bytes | Ciphertext bytes | Total bytes including outer header, at the documented profile |
|---|---:|---:|---:|
| Request | request body limit + 13 | request body limit + 29 | 16,425 |
| Response | response body limit + 14 | response body limit + 30 | 61,474 |

The original request and response headers occupy nine and ten bytes respectively. The tag takes sixteen bytes. The selected configuration allows a 16,392-byte request body and a 61,440-byte response body. One complete request, response and 36-byte framed receipt therefore use 77,935 application-wire bytes, excluding handshake and transport overhead. An empty successful response and a canonical terminal-error response cost the same as any other response under the same cap. [Selected profile](../../tee/nitro/src/config.rs)

The codec proves that every structurally admissible original record has a canonical envelope and that decoding it recovers every original byte. A successful decode requires the exact negotiated extent, the right direction tag, an in-bounds original length, a valid status/body shape and all-zero fill. Both peers must still authenticate the full ciphertext first, run the existing original-record and expected-request-ID checks, and calculate the receipt over the complete padded ciphertext. [Codec](codec.rs) · [Original validators](../../tee/boundary/src/records.rs)

## Scope of the length guarantee

For the same role and public cap, the public header can be generated before the handler runs. The [header proof](../padded-header-scheduling/README.md) connects this calculation to this encoder at all four header offsets. Host-observable timing, allocation and memory accesses, cancellation, publication versus silence, partial-write progress, private deliveries and resource accounting need their own arguments. In particular, the codec's private copy and fill operations vary with the original size. Choosing the cap after seeing the input could itself reveal length.

## Integration with a release

The [candidate profile proof](../padded-profile-binding/README.md) binds the format to the authenticated configuration at both endpoints. A padded release needs that profile in its selected executables, sufficient ciphertext and buffer bounds (61,469 request / 61,470 response at a 61,440-byte body cap), and receipt handling on the padded ciphertext. Unauthenticated fallback to the old format would defeat the length claim. The original selected client and service still use their existing framing. Their archived proofs and the separately approved V3 early-disclosure theorem apply to the executables and experiments identified there. A padded release needs its own executable identities, verification of those changes, and stopped-execution comparison under its new byte costs.

The unsigned candidate routes the stock CLI’s `request` and the measured service’s `serve_model` through the padded session methods. It allocates wire and scratch buffers from the public caps and retains the original private wiping owners. The client checks a complete response before writing its full-ciphertext receipt and returning the private record. The service confirms the digest of its exact emitted ciphertext. The compatibility library’s other callers require their own routing review. [Candidate adapter sources and build](../padded-arm64/README.md) · [Caller-owned buffer proof](../padded-buffer/README.md)

In the repository's pinned proof environment run `python3 -B proof/padded-record/check.py` and compare its output with the qualification receipt.

The [local Noise replay](../padded-transport-replay/README.md) exercised both endpoints at the documented caps and checked the receipt over the full 61,470-byte response ciphertext. Smaller same-width cases covered distinct payload sizes, empty success, failure, wrong direction, wrong ID and malformed or unauthenticated input.

The [packet-game submission proof](../padded-packet-submission/README.md) constructs a canonical alternate plaintext using only the public role and cap. It proves equality of the real and alternate encoded lengths at both protected traffic send sites. Correspondence of the complete endpoints after a dummy open remains an application-level obligation.

For the selected CLI, the [stock parser specialization](../padded-stock-operands/README.md) uses an empty UTF-8 prompt and one token with the existing zero request ID. It supplies syntactically accepted equal-length alternates for the packet game. Returning the original private answer and matching model timing and cancellation still require the application proof.

The [buffered Noise operations](../padded-channel-operations/README.md) verify fixed-size frames on seal and open. The [receipt operations](../padded-delivery-receipt/README.md) hash the complete response ciphertext and clear private output on receipt failure. The [profile replay](../padded-profile-replay/README.md) exercised acceptance and refusal across all four peer pairings.
