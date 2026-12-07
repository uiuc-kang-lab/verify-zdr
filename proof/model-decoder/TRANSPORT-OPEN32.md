# Matching a 32-byte Snow transport record

`CANDIDATE_SNOW_TRANSPORT_OPEN32` follows one ARM execution from the original detached decrypt entry at `0xb446c0` through the original public caller’s return. For any 32-byte ciphertext, 256-bit key, 64-bit Snow sequence number, and associated-data slice satisfying the address and length conditions, the tag supplied in memory is the RFC 8439 tag for those bytes. The result contains the plaintext obtained by XOR with the first 32 bytes of ChaCha20 payload block one. Snow writes success at result offset zero and 32 at offset eight, restores X19–X29, and returns to the original caller link with its stack pointer. [Machine theorem](../../experiments/static-sha256/snow_transport_authenticated32.ml) · [Kernel transcript](snow-open32-kernel.log.gz) · [Evidence](transport-open32-evidence.json)

The input to this judgment includes the initialized Poly1305 state produced by ChaCha20 block zero, the initialized empty payload cache with counter one, and the public caller’s saved stack slots. Both states use the same key and sequence number. The proof runs the numerical authenticator, its tag comparison, the scalar 20-round block function, both 16-byte XOR iterations and both epilogues. Its six-class AArch64 model covers every instruction taken on this length. The layout guard has concrete witnesses for empty associated data and for 33 bytes of associated data. The earlier wrapper checks cover public entry, the initial copy, key setup and dispatch. Composing those earlier stages from the original public entry into this same kernel judgment remains open. The extended instruction model also proves matching records of arbitrary admissible length. [Payload stream](../../experiments/static-sha256/snow_transport_accept32.ml) · [Register and stack composition](../../experiments/static-sha256/snow_transport_accept_return.ml) · [Public entry](TRANSPORT-OPEN.md) · [Arbitrary-length theorem](TRANSPORT-OPEN-LENGTH.md)

The two qualified service images contain identical bytes for all 13 native symbols. On each image, the public-entry fixture runs 72 calls under each of two QEMU CPU profiles. The independent ChaCha20-Poly1305 reference supplies matching records, first- and last-byte ciphertext changes, tag changes, nonce changes and associated-data changes. The fixture checks the result discriminant and payload, guard bytes, unchanged wire record, SP and X19–X29. [Image checker](check_transport_open32.py) · [Vectors](snow_open32_vectors.py)

```sh
python3 proof/model-decoder/check_transport_open32.py /path/to/nitro-service
python3 proof/model-decoder/snow_open32_vectors.py /path/to/nitro-service --qemu qemu-aarch64 --clang clang --lld ld.lld
python3 experiments/static-sha256/check_snow_transport_accept.py /path/to/nitro-service \
  --sha256 SHA256_OF_SELECTED_ELF --tools /path/to/pinned-hol-and-s2n \
  --output /path/to/new-receipt --timeout-seconds 14400
```

The first command validates the recorded closed statements and binds the required symbols to the selected image. The last command builds the cumulative HOL proof from the pinned sources. The recorded kernel transcript uses the verified six-class prerequisite checkpoint and replays the new files, including the original stream instructions.
