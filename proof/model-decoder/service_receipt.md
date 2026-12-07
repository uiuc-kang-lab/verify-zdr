# Checking the receipt on the responder

Both selected ARM64 services hash the response ciphertext they submitted to the socket, including the authentication tag and excluding the frame header. The worker passes the original ciphertext pointer and extent from its response frame call to the linked SHA-256 routine. It reaches the success cleanup only after reading exactly 32 receipt bytes and comparing all of them equal to the digest. A mismatch or completed short receipt reaches the protocol-error cleanup with code 4. [Caller and comparison](service_receipt.py) · [Evidence for both service images](service_receipt_evidence.json)

| Native event | Work reached |
| --- | --- |
| The response write or flush returns an error | The worker propagates the error before opening the receipt reader. |
| The receipt frame reader returns an error | The worker propagates its error code before calling SHA-256. This includes an invalid header and a premature EOF. |
| A complete receipt body contains 1 through 31 bytes | The worker hashes the original response and rejects the length before comparing bytes. |
| A complete receipt body contains 32 bytes | The worker hashes the response. Four 64-bit pairs determine equality of the two 32-byte values. This controls the success or protocol-error branch. |

The worker calls the same checked frame reader on its retained stream with capacity and limit 32. Its four-byte unsigned big-endian header admits lengths 1 through 32. The linked reader's bounded-transfer, interrupt and error rules apply on that socket under the ordinary Linux ABI. The caller proof starts at the submission of the encrypted response frame and ends at entry to the appropriate cleanup. It relies on the checked frame routines' return and preservation contracts, live disjoint storage, and ordinary call and return behavior. Associating an incoming receipt with a remote client still needs the session and packet-origin result. [Response submission](RESPONSE-FRAME.md) · [Frame reader](ACCEPTED-REQUEST.md) · [Remote receipt origin](ADAPTIVE-RECEIPT-ORIGIN.md)

For every admitted response ciphertext length from 26 through 61,466, the caller proof identifies the hash arguments and checks the native comparison for arbitrary digest and receipt bytes with Z3 and Bitwuzla. Each profile rejects eight targeted instruction changes. The native caller receipt imports the digest theorem for positive multiples of 64. The [numerical receipt digest proof](response_digest.md) extends the result to every admitted byte length on both services and the client. The execution fixture also checks every remainder modulo 64 at both small and near-maximum message sizes against Python's SHA-256. It exercises 684 native worker suffixes across the two ELFs and two CPU profiles. The fixture begins after the read and redirects two post-decision cleanup transfers in its temporary guest to capture the result. [Digest theorem and domain](../owned-model-sha256/README.md) · [Execution fixture](service_receipt_vectors.py)

The hash call on a short body is relevant to the application's permitted timing and access observations. The proof establishes the order, argument and branch at this cut. Cycle counts, preemption and the complete machine trace require a platform model.

## Replay

Use the pinned native proof environment, Capstone, Triton, an AArch64-capable Clang and linker, and QEMU user mode.

```sh
python3 proof/model-decoder/check_service_receipt.py "$ORIGINAL_ELF" "$FRAMED_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" > /tmp/service-receipt.json
cmp /tmp/service-receipt.json proof/model-decoder/service_receipt_evidence.json
```
