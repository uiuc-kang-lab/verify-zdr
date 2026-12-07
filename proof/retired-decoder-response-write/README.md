# Retired decoder storage through the response write and receipt decision

Both selected ARM64 services preserve **all 8,168 bytes of the response-write-entry snapshot** through the ordinary response writer, receipt reader and final receipt decision. Thus the **88 bytes known to be zero after response encryption are still zero** when the worker accepts the receipt, rejects it, or propagates an ordinary frame I/O error. The post-encryption snapshot already includes at least 256 overwritten bytes. This result gives no additional zero credit for the other 8,080 bytes. [Earlier snapshot and coordinates](../retired-decoder-boundary/README.md) · [Machine receipt](evidence.json)

Let W be the worker's active stack pointer at its write BL. The old decoder interval is `[W−8840,W−672)`. Its 56-byte zero range is `[W−1040,W−984)`, and 32 further zero bytes lie at `W−800+4j` for `0 ≤ j < 32`. These are the same locations previously described relative to the caller of bounded chat. The service restored its 192-byte frame before the worker calls the writer.

| Ordinary native phase | Deepest private SP relative to W | Returned or decided at |
| --- | ---: | --- |
| Submit response header and ciphertext with `sendto` | −192 | Writer return at `0xb05d2c`. An error reaches `0xb05d38` before any receipt read. |
| Read the receipt header and body with `recvfrom` | −208 | Reader return at `0xb05d70`. A read or framing error reaches `0xb05d38` before hashing. |
| Hash the submitted ciphertext, for all admitted lengths 26 through 61,466 | −528 | Digest return at `0xb05d8c`. A short completed receipt reaches rejection at `0xb05de8`. |
| Compare a complete 32-byte receipt | 0 | A mismatch reaches `0xb05de8`. Equality reaches `0xb05da4`. |

**The closest direct stack write stays 144 bytes above the old interval.** The walker tracks SP, FP and expected return SP through the linked routines, including loops, tail calls, the cancellable libc syscall trampoline and each ordinary restore. It checks pointer-based stores separately. The worker's result, digest and receipt body have concrete addresses within its live frame. The local four-byte header and the socket wrapper's result record lie in their checked frames. The digest checker binds each compressor state and padding destination. The short copy and fill replay covers every length 0 through 63 and checks the exact byte extent for each. [Stack traversal](routes.py) · [Write destinations](footprints.py) · [All-length digest](../model-decoder/response_digest.md)

A Linux socket error becomes Rust's immediate OS-error representation in both branches of the actual conversion. If the current error-function table differs, the linked setter installs the selected table before classification. The checker resolves the callback, examines both read-only numeric error tables for all Linux errors 1 through 4,095, and verifies that only EINTR returns the retry classification. These representations exclude the generic heap-error destructor on this call chain. Both direct and cancellation-checked syscalls are included. Positive short transfers, zero progress, errors and repeated EINTR use the earlier frame inductions. The memory invariant holds for every finite ordinary retry prefix, with no eventual network-progress premise. [Error path](errors.py) · [Native writer and transfer semantics](../model-decoder/RESPONSE-FRAME.md) · [Worker decision](../model-decoder/service_receipt.md)

The result uses the two immutable service ELFs below, the prior admitted worker state and AAPCS64, a mapped nonwrapping worker stack and separate TLS and static data, ordinary syscall effects and exclusive execution. In particular, a positive receive writes no more than the supplied extent. The nonlocal musl thread-cancellation transfer at `0xb8dda8`, asynchronous interference, and cleanup after the decision cutpoints require separate treatment. Architectural byte equality here gives no physical-erasure or deployment guarantee. An accepted digest still requires the separate packet-origin argument for attribution to a client.

## Replay

Use Python, Capstone 5.0.6 and Z3 4.16.0. From the repository root run

```sh
python3 -B proof/retired-decoder-response-write/check.py \
  "$ORIGINAL_SERVICE_ELF" "$FRAMED_SERVICE_ELF" --z3 "$Z3"
```

| Image | Required SHA-256 |
| --- | --- |
| Original | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` |
| Inbound-framed | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` |

The checker compares the regenerated receipt, the five predecessor hashes and the bound instruction ranges. It verifies ten symbolic conditions, two satisfiable scope controls and seven rejected instruction/table mutations per image. The negative controls include a deeper private frame, corrupted saved hash-state pointer, altered OS-error callback and a one-byte copy overrun. The replay reads immutable binary files and never starts the service or inspects live process memory. For a sparse checkout, `--source-root` selects a full checkout with the frozen predecessor files.
