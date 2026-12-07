# Native authentication of one AEAD input region

The detached encryptor and decryptor each authenticate two regions in order. The associated-data and ciphertext sections read an arbitrary byte length and feed its 16-byte blocks to Poly1305. When the final block is incomplete, the native callers copy the remaining bytes and zero the unused suffix. A zero-length region leaves the accumulator unchanged.

| Routine | Region | Length check | PC after the last update | Length bound |
| --- | --- | --- | --- | --- |
| Encrypt at `0xb44a84` | Associated data | +188 | +292 | `len < 2^63` |
| Encrypt at `0xb44a84` | Ciphertext | +308 | +412 | `len < 2^38` |
| Decrypt at `0xb446c0` | Associated data | +160 | +264 | `len < 2^63` |
| Decrypt at `0xb446c0` | Ciphertext | +264 | +368 | `len < 2^38` |

The `*_PADDED_INPUT_MOD` results use one snapshot of the original input bytes, a valid multiplier, and a bounded incoming accumulator. Their postconditions read the five native accumulator limbs and identify their residue modulo `2^130 - 5` with the RFC 8439 update for that region. The caller's length masks determine the length bounds. The judgments state the code and memory separation needed to preserve all live reads through both native updates and padding calls.

Run the focused checker with the recorded ELF and a dedicated proof-tools directory.

```sh
python3 experiments/static-sha256/check_aead_sections.py "$CANDIDATE_ELF" \
  --tools "$PROOF_TOOLS" --output target/static-aead-sections --timeout-seconds 21600
```

The complete decryptor authentication checker links the two regions, the encoded length block, the final tag computation and the caller's supplied-tag decision. [Native authentication in the detached decryptor](AEAD-AUTHENTICATION.md)
