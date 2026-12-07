# The native AES-256 stream in a 48-byte private draw

For the two selected service profiles' identical ARM64 client, write `Ei = AES-256(K, (V+i) mod 2^128)` with the counter in big-endian order. On the checked returning, no-additional-input generation path, the caller receives `E1 || E2 || E3`, the two cipher contexts receive the same new AES key `E4 || E5`, and the new DRBG counter is `E6`. The theorem starts with existing, owned, ready AES-256 contexts whose schedules match the DRBG key. It also applies to the next such call if these live objects and configuration fields persist. [Generator routing](../client-ctr-block-state/README.md) [Physical key expansion and ECB](../client-reseed-aes-physical/README.md)

## Checked implementation

* The original `EVP_CipherInit_ex` IV refresh reuses the fetched CTR context, reads the IV width, copies the caller's sixteen arbitrary bytes into the original and working IVs, clears buffering and preserves all 244 schedule bytes. Both the cached width of 16 and the observed initially uncached width of −1 reach the same result. The latter executes the provider's actual parameter construction, lookup for `ivlen`, conversion and cache write.
* `EVP_CipherUpdate`, `EVP_EncryptUpdate`, the stream provider, its hardware method and `CRYPTO_ctr128_encrypt_ctr32` execute their original instructions. With a zero buffered position and one to three full blocks, the wrapper partitions work at low-word wrap, passes the installed table at algorithm offset 192, updates the full 128-bit counter with carry, returns the exact byte count and leaves the buffered position at zero. The checked frames separate the stack, context, size output and ciphertext. The input and output spans may coincide exactly or be disjoint.
* The original CTR table selector returns the hardware table exactly when the ARM AES capability bit is set. The pinned installer links that table to the appropriate mode callback. For both physical ARM implementations, each output block is arbitrary plaintext XOR AES encryption of its counter. The lower 32 bits advance within a kernel batch. The wrapper proves that each lane gets the corresponding full counter at carry and at complete wrap. The EOR3 variant saves/restores the low halves of v8–v15 as required by AAPCS64. The incoming round table is arbitrary with round count 14. The pinned expansion theorem specializes the result to every AES-256 key.
* On rekey with a null IV, the original EVP code in ECB mode 1 and CTR mode 5 passes the exact 32 caller key bytes to the authenticated installer, leaves its schedule/callback storage outside surrounding wrapper stores, clears buffering, sets the key-usable bit and returns success. Both values of the previous IV-set bit are covered. The generator replay checks the original zero input, segment order, ECB counters, and shared rekey arguments for all four initial low-word classes.

The source-bound interpreter constrains addresses, loads, writes, branches and AAPCS64 state using both Z3 and Bitwuzla. The physical vector analysis reuses the selected AES instruction rules and FIPS specification and records an independent SMT certificate for all reachable XOR / finite-field byte normalization shapes. SIMD byte substitution remains a shared function in the symbolic identity, as in the parent. Nonzero published SP 800-38A F.5.5 ciphertexts supply additional concrete checks at all three widths, both buffer layouts, and both kernels.

The real archived signature verifier uses the base ARM CTR32 kernel on QEMU cortex-a53 **and** max for all twelve inputs. All twelve first IV refreshes use the uncached width path. Each run reaches the original two physical key installations with the same new-key pointer and returns the complete draw. The fast EOR3 kernel has a universal instruction-level proof on its admitted path and separate direct QEMU max known-answer execution. Fourteen public, deterministic two-draw runs compare the entire 192 bytes of successive outputs, new keys and counters to a separate AES implementation, including deliberately chosen carry inputs. Archive traces retain operation widths, choices and success only.

## Assumptions and limits

The fetched cipher and opaque algorithm must have the selected method tables, ARM AES capability, valid live objects, no ENGINE, unchanged encryption direction, fixed 32-byte key, matching provider and unexceptional options. The fast entry additionally requires the corresponding EOR3 capability. Inputs and stack must satisfy the checked ownership/separation conditions. The initial state has an empty stream position and a working ECB buffer at its covered boundary. This result covers the original three-block generation and rekey after that cut. General state construction, external concurrent mutation, arbitrary byte-fragment updates, software fallback, deployment entropy, AES replacement by an ideal cipher and operator issuance remain separate obligations.

## Replay

Use the pinned Capstone, Triton, Z3 and Bitwuzla environment of the physical AES parent. Provide the selected unstripped client, original static QEMU and the clang/LLD used by the parent.

```sh
python3 -B proof/client-drbg-ctr-stream/check.py \
  --elf "$TRUSTED_CLIENT_ELF" --qemu "$QEMU_AARCH64" --clang "$CLANG" \
  --lld "$RUST_LLD" --z3 "$Z3" --work "$SCRATCH" \
  --check proof/client-drbg-ctr-stream/evidence.json
```

Eight original-instruction substitutions must each fail its named semantic check, covering both kernels, low and high carry, physical key pointer, IV copy, key status, and the callee-saved vector frame.
