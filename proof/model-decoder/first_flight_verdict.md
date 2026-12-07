# Responder first-flight authentication

The selected reader receives a 48-byte frame containing a 32-byte peer value and its 16-byte tag. On the nonzero DH route it installs the second HKDF expand result and calls Snow with nonce zero, 32 bytes of transcript associated data, empty ciphertext and zero output capacity. Equality with the RFC 8439 tag returns the original peer and commits the first expand result and `SHA256(mixed transcript || received tag)`. A mismatch returns `None` with the old chain and transcript. Both returns clear all 32 bytes of the installed key and restore SP and X19 through X29. [Reader proof](first_flight_verdict.py) · [Input handoff](first_flight_responder-evidence.json)

The worker takes handshake error 4 after a mismatch, before response randomness. After a match it requests randomness and passes the generated secret and the received peer to the response writer. RNG and writer failures take handshake error 4. A successful writer followed by normal responder Split and cleanup reaches `write_frame` on the original socket with exactly the 48 returned bytes and limit 48. The release selector joins that call to the same service's generic frame writer. Partial successful writes advance through the four-byte big-endian header `00000030` and the response body. The peer's eventual receipt depends on I/O. [Worker proof](first_flight_verdict_worker.py) · [Frame proof](check_response_frame.py)

With `W` denoting the allocated worker SP, Snow uses `[W−4544,W−3488)` and its reader occupies the next 656 bytes. The checker requires enough valid writable stack, including the 448 bytes below the lower input checker’s modeled stack, ordinary 16-byte alignment, and a distinct 32-byte cipher object. It verifies all 51 pairwise layout conditions, the actual argument bytes, callee-saved registers and reader return slot at these relative addresses. It reruns the earlier native prefix with physical inputs and follows the remaining reader instructions with Z3 and Bitwuzla. The source of the original cold HOL run is the original service. The checker reads its full transcript and receipt, checks the five closed statements, and binds their 45 machine inputs and eleven constants or dispatch entries to each complete ELF. It specializes the Snow result to the bytes present on that same reader stack. The outer worker continuation consumes the reader’s established option, peer, committed state and ABI effects. [Native evidence](first_flight_verdict_evidence.json) · [Original kernel qualification](../../experiments/static-sha256/noise-transcript-evidence.json)

The proof assumes the checked input handoff, the normal live worker and stack, the documented SHA/HMAC/DH provider contracts, and the ordinary return contracts at response generation, writing, Split and cleanup. It relates the tag to the key and transcript supplied by this reader. Remote identity, elapsed time, deployed entropy and eventual delivery are additional application premises. The worker and layout joins use the linked instruction interpreter and the original HOL exports. A fresh whole-worker HOL run is outside this evidence.

## Replay

Run from the repository root with `triton-library`, the repository's Python proof dependencies, and an AArch64-capable Clang, LLD and QEMU user-mode runner. Supply the original and framed ELF matching the full digests in the evidence. The verifier compares the decompressed archived bytes with their original cold receipt hashes. It also runs twelve genuine writer/reader pairs per ELF in each of three cases, covering the honest peer, a changed tag and a different recipient. All eight mutation controls must fail for their assigned reason. [Checker](check_first_flight_verdict.py)

```sh
python proof/model-decoder/check_first_flight_verdict.py "$ORIGINAL_ELF" "$FRAMED_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" > /tmp/first-flight-verdict.json
cmp /tmp/first-flight-verdict.json proof/model-decoder/first_flight_verdict_evidence.json
```

Byte-identical reproduction uses the same tool binaries and Python Triton version recorded in the receipt.
