# Native authentication in the detached decryptor

The ARM64 detached decryptor at `0xb446c0` authenticates associated data and ciphertext before releasing plaintext. The proof begins at the native function entry with its six ARM64 arguments, snapshots of both byte ranges, the supplied tag and the Poly1305 object. For an initialized one-time key, the object contains the clamped multiplier, the 128-bit additive pad and a zero accumulator.

| Offset from the function entry | Native result |
| --- | --- |
| 160 | The prologue has saved the incoming return address, accepted the ciphertext length and prepared the associated-data length check. |
| 264 | All associated data has been absorbed, including its zero-padded tail when present. |
| 368 | All ciphertext has been absorbed in the same way. |
| 384 | The final block containing both little-endian 64-bit byte lengths has been absorbed. |
| 420 | The 16 bytes at `sp + 64` hold the numerical RFC 8439 tag. |
| 828 | The result of comparing all 16 supplied tag bytes is in X0. |
| 1556 or 856 | A match calls the stream cipher on the ciphertext buffer. A mismatch reaches the error branch with X22 equal to one. |

The mathematical message consists of the associated data, its padding to a multiple of 16 bytes, the ciphertext, its padding, and the two encoded lengths. The checker connects each reference block to its exact little-endian memory read. It relates the native accumulator to reduction modulo `2^130 - 5` and the serialized tag to addition of the pad modulo `2^128`. The associated-data bound is `alen < 2^63`. The original function entry accepts ciphertext through `0x3fffffffbf` bytes. The later ciphertext authentication section uses a 38-bit length mask.

The memory layout keeps the stack scratch and accumulator writes separate from live instructions and input reads. The two input regions may overlap each other. Both tag decisions preserve the original ciphertext through the route to the stream call or the rejection branch. The authenticated-tag path starts with a populated Poly1305 object. The inbound Snow wrapper now connects its key and nonce to the native key setup, checks the counter-one stream call, and follows an invalid tag through the original public error return. The successful numerical stream and native return use separate machine judgments. [Nonempty service transport](../../proof/model-decoder/TRANSPORT-OPEN.md)

```sh
python3 experiments/static-sha256/check_aead_authentication.py "$CANDIDATE_ELF" \
  --tools "$PROOF_TOOLS" --output target/static-aead-authentication --timeout-seconds 21600
```

Supply `--fetch` when initializing an empty proof-tools directory.

The checker binds the detached encryptor and decryptor, the Poly1305 update and finalization routines and their wrappers, the byte-comparison helper, memcpy, and memset from the recorded ELF. It also records the block-loop and padding results and the four individual authentication sections for encryption and decryption.
