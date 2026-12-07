# AES-256 on the selected client's returning reseed

The original ARM64 client computes all fifteen FIPS 197 AES-256 round keys from arbitrary 32-byte key material. Its hardware ECB routine encrypts one or three consecutive blocks with those round keys. These are the two sizes used by the measured private reseed's five three-block updates and three one-block updates. Both service profiles use client SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Post-reseed conditional law](../client-ctr-post-reseed-law/README.md)

## Native and mathematical checks

- The actual `aes_v8_set_encrypt_key` reaches its original return after 198 instructions for a nonnull 32-byte input, 256-bit selection and distinct 244-byte destination. The checker compares all sixty native output words with the AES-256 key expansion, checks the final write of the round count 14, and proves native return status zero.
- The one- and three-block paths of `aes_v8_ecb_encrypt` take 53 and 154 instructions. For arbitrary input bytes and arbitrary fifteen round keys they compute the standard AES-256 sequence with its distinct final round. Each path covers exact in-place and disjoint buffers. The key-schedule area must be live, distinct from the buffers, and contain the round count. The schedule proof supplies these round-key bytes for a raw AES-256 key.
- The original `EVP_CipherUpdate`, `EVP_EncryptUpdate`, provider block-update and hardware ECB wrappers forward precisely those input/output addresses, the byte length and the schedule at algorithm context offset 192. Starting with a fetched AES-256-ECB method, encryption enabled, 16-byte block size, empty internal buffer, initialized mode and the original hardware table, the call returns one, writes the complete output count and preserves the output and schedule outside the proved block operation. On the ARM AES capability bit, the selected table contains the measured hardware callbacks. The corresponding ECB and CTR key-install callbacks pass the original key address to the verified expansion, install the schedule in the same context, and return success. Both settings of the separate CTR acceleration bit are covered.
- Scalar/control instructions run through the pinned Triton semantics with Z3 and Bitwuzla checking register, address, frame and return assertions over symbolic, nonwrapping separated regions. A small Capstone-decoded SIMD interpreter handles the reached assembly operations including ARM AESE, AESMC, lane loads, word duplication and byte-table lookup. It uses ARM's AES substitution/row-shift and field-doubling semantics. The reference key schedule and cipher use the FIPS word recurrence, column matrix and row numbering. The byte normalizer treats substitution as one consistent function of its full input, encompassing the FIPS S-box. An independently generated bit-vector certificate checks the XOR and field-doubling normalization identities for every operation shape actually encountered. The theorem is relative to these instruction semantics, the original executable, and the checker/toolchain.
- All six public archived verifier inputs on each of QEMU's `cortex-a53` and `max` take these measured paths. The trace compares the original raw pointers at all three key installations and the exact context, schedule and buffer pointers at each of the eight ECB updates. It confirms reuse of the expansion schedule and that the last two contexts receive the same raw key. Receipt rows contain only public input hashes and normalized identities. Separate native known-answer executions compare the full expanded schedule, round count and exact ciphertext with published FIPS 197 and SP 800-38A vectors for in-place and disjoint buffers. [FIPS 197](https://doi.org/10.6028/NIST.FIPS.197-upd1) [SP 800-38A](https://doi.org/10.6028/NIST.SP.800-38A)

## Remaining premises

The symbolic installation theorem begins inside the selected provider's hardware key-initialization callback. The archived traces relate the higher-level EVP initialization arguments to this callback. The universal application still requires valid fetched contexts, the usual ownership and lifetime of the installed schedule between calls, and the reached provider state at entry. The check covers the CTR context's **key installation**. Its streaming keystream routine and the software-only fallback remain separate. Replacing real AES with an ideal cipher, the distribution of reached historical queries, physical entropy, and approval of a deployed release also remain separate.

## Replay

Use the pinned original client, Capstone/Triton, Clang, LLD, QEMU and Z3 from the parent evidence. Run from repository root

```sh
python3 -B proof/client-reseed-aes-physical/check.py \
  --elf "$CLIENT_ELF" --qemu "$QEMU" --clang "$CLANG" --lld "$LLD" --z3 "$Z3" \
  --check proof/client-reseed-aes-physical/evidence.json
```

The checker verifies all linked identities, repeats the native and symbolic cases, and requires the original failure for each instruction/byte-arithmetic mutation.
