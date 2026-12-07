# Plaintext returned by a matching Noise transport record

`CANDIDATE_SNOW_TRANSPORT_OPEN_BYTES` proves what the original public Snow caller receives for any admitted nonempty record length. It begins at the pinned detached decrypt entry, checks the supplied tag against the RFC 8439 computation on the actual associated data and ciphertext, decrypts in place, and returns to the original public caller’s PC and SP with X19–X29 restored. The return record contains success at offset zero and the exact payload length at offset eight. The caller receives every plaintext byte from this single ARM execution. [Numerical byte theorem](../../experiments/static-sha256/snow_transport_plaintext.ml) · [Kernel transcript](snow-open-length-kernel.log.gz) · [Evidence](transport-open-length-evidence.json)

For offset `i < length`, the returned byte is the original ciphertext byte at `i` XOR byte `i mod 64` of ChaCha20 block `1 + floor(i/64)`. The first full block, every subsequent bulk block and the partial final block all use the same key and Snow sequence number as the one-time Poly1305 key from block zero. The proof derives the 32-bit words and trailing bytes used by ChaCha20 from the single ciphertext memory value already authenticated by Poly1305. It follows the original prologue’s saved stack slots for the two registers needed by the detached callback. [Ciphertext views](../../experiments/static-sha256/snow_transport_input_bytes.ml) · [Native call and return](../../experiments/static-sha256/snow_transport_length_return.ml) · [RFC tag and payload join](../../experiments/static-sha256/snow_transport_length_auth.ml)

At detached entry, the input state supplies the copied ciphertext, matching tag, initialized authenticator and fresh counter-one stream, plus the outer saved register bank. The theorem quantifies ciphertext, key, nonce, associated data and lengths. Its geometry requires aligned writable stack and disjoint live inputs, output, code and result, alongside the native counter and length checks. The service admits up to 16,401 ciphertext bytes under its receive limit. The proof provides concrete geometry for 1, 63, 64, 65, 16,401 and 65,519 bytes. The earlier public-entry and key-setup checks feed this boundary. A single ARM theorem starting before that initial copy and key setup remains open. The numerical mismatching-tag return is covered separately. [Public entry and rejection](TRANSPORT-OPEN.md) · [32-byte six-class proof](TRANSPORT-OPEN32.md)

The two qualified service ELFs have identical bytes for the thirteen native symbols used by this execution. The extended AArch64 model includes the linked tail instructions. For each image and each QEMU CPU profile, the public entry ran 139 matching and 139 altered-tag records, covering all 64 payload remainders. The external ChaCha20-Poly1305 reference supplied the ciphertext and tag. The guest checked the public result, full output, preserved wire and guard bytes, SP, and X19–X29. [Image binding](check_transport_open_length.py) · [Public-entry vectors](snow_open_length_vectors.py) · [Model supplement](../../experiments/static-sha256/arm-model/stream-lock.json)

```sh
python3 proof/model-decoder/check_transport_open_length.py /path/to/nitro-service
python3 proof/model-decoder/snow_open_length_vectors.py /path/to/nitro-service --qemu qemu-aarch64 --clang clang --lld ld.lld
python3 experiments/static-sha256/check_snow_transport_length.py /path/to/nitro-service \
  --sha256 SHA256_OF_SELECTED_ELF --tools /path/to/pinned-hol-and-s2n \
  --output /path/to/new-receipt --timeout-seconds 14400
```

The first command validates the archived kernel statements and directly checks code identity on the selected image. The last command rebuilds the cumulative obligations from the pinned HOL and instruction-model inputs.

The same entry now has a single numerical verdict for any received tag, including the public error and unchanged ciphertext. [Both tag outcomes](TRANSPORT-OPEN-VERDICT.md)
