# Linked Poly1305 authentication loops

The detached ChaCha20-Poly1305 encryptor and decryptor process associated data and ciphertext in four native loops. Their ARM64 entry addresses are `0xb44a84` and `0xb446c0` in the candidate ELF with SHA-256 `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d`. The table gives byte offsets from those respective entries.

| Caller and region | First complete block | Remainder branch | Resume after padding |
| --- | ---: | ---: | ---: |
| Encrypt associated data | 212 | 236 | 292 |
| Encrypt ciphertext | 332 | 356 | 412 |
| Decrypt associated data | 184 | 208 | 264 |
| Decrypt ciphertext | 288 | 312 | 368 |

For each row, `*_BLOCKS_MOD` proves an ARM execution judgment for every count `n` with `16*n < 2^64`. It takes a little-endian snapshot of the source, a five-limb Poly1305 key and an incoming accumulator. On reaching the remainder branch the pointer has advanced by exactly `16*n`, the block counter is zero and the five stored accumulator limbs reconstruct the RFC 8439 recurrence modulo `2^130−5`. The integer conclusion requires the key and accumulator limb bounds in `poly1305_mod.ml`. The word-level `*_BLOCKS` results also cover arbitrary incoming limbs. At zero blocks they start at the remainder branch. The memory layout hypotheses separate the accumulator write span from live source and instructions.

For each `*_PADDING` judgment, the caller registers supply the original length, aligned-byte offset and remainder. Remainder zero skips the update. For remainders 1–15, the linked memset zeroes the suffix of the 16-byte stack slot, memcpy supplies the live prefix, and the linked Poly1305 backend absorbs that padded block once. These judgments cover the authentication loops between the stated cutpoints. The outer message dispatch, stream-cipher invocation and final tag processing have their own contracts.

Run the standalone checker with the recorded ELF and a dedicated proof-tools directory. The checker verifies the complete identities and code spans of both detached symbols, both Poly1305 functions, memcpy and memset. It checks the pinned six-class ARM instruction model and records the closed theorem statements and proof inputs.

```sh
python3 experiments/static-sha256/check_aead_blocks.py "$CANDIDATE_ELF" \
  --tools "$PROOF_TOOLS" --output target/static-aead-blocks --timeout-seconds 14400
```

For an independent comparison, `check_primitive_vectors.py` runs the linked candidate under QEMU against RFC 8439 Appendix A.5 and an external ChaCha20-Poly1305 implementation. Its encrypt, decrypt and rejection cases include lengths on both sides of 16- and 64-byte boundaries.
