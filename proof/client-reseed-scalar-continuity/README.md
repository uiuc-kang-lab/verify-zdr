# The reseeded private generator and the P-384 scalar it supplies

The selected ARM64 client retains the same two physical AES schedules between a successful child reseed and the first following private draw. On each admitted 48-byte draw the three ciphertext blocks are distinct. This last fact holds for **any fixed table of fifteen round keys** on the checked ARM path, including a table with no known raw-key preimage. It requires the same table throughout that draw. Tables may change between draws. [Native stream](../client-drbg-ctr-stream/README.md) · [Reseed key derivation](../client-ctr-post-reseed-law/README.md)

The original sampler reads the three ciphertext blocks as one big-endian integer of at least `2^128+2`. It cannot restart its outer range call on zero. It consumes at most 100 returning attempts. Up to 99 imports are eligible for comparison. A valid in-range import is retained at its first eligible ordinal. An unavailable draw, failed import or the hundredth attempt can terminate unscaled. The range result concerns the coordinate-blinding scalar and its native source. Subsequent field arithmetic and the signature decision have their own success conditions. [Original range reader](../client-p384-native-blinding/README.md) · [Source history](scalar.rs)

## From the actual reseed to the first output

The source-bound checker augments the previously verified 32-byte seed-mixing path with an explicit store frame after its first final ECB rekey. It verifies that the two final `EVP_CipherInit_ex` calls select the distinct ECB and CTR contexts with exactly the same key address. It follows the remaining instructions to the actual return. The pinned physical key expansion and both high-level rekey postconditions supply matching schedules for the derived key. [Physical expansion](../client-reseed-aes-physical/README.md) · [Native handoff](continuity.py)

A continuous, two-solver execution begins at the taken reseed guard. The parent seed acquisition and returning inner reseed use their checked contracts. The checker then executes the intervening native code from that actual return, through the first IV call of that same child's draw. It follows the complete one-parameter parent epoch callback, its string comparison and typed value conversion, writes the completion metadata, clears the 32-byte seed and reaches ordinary `free` with precisely that pointer. The observed sole-parameter path also executes with a nonnull parent lock field. Successful clock access writes its stack timespec. Ordinary free must preserve other disjoint live allocations.

At the first IV request the old DRBG counter has advanced to `V+1`, the original output is zeroed, and both 244-byte schedules, their pointers, mode callbacks, buffer lengths and key-usable bits persist. The native checker verifies every nonstack write after the inner return. Independent replays of all four generator counter classes check that between successive output segments the caller can change only its stack, the output and the counter. The IV refresh and CTR update each preserve the physical schedule through the full draw. [Seed acquisition and guard](../client-ctr-reseed-transition/README.md) · [Original generator](../client-ctr-block-state/README.md)

## Why distinctness follows from the binary proof

The inverse certificate executes the same FIPS forward function used for the proved native kernels, on all 128 independent plaintext bits and 1,920 independent schedule bits. Its separately expressed inverse removes the round keys, inverts the column transformation and restores row/byte order over all fourteen rounds. Linear byte operations are exact XOR masks over independent bit symbols. Every substitution introduces a byte with its own producer. Cancellation invokes the inverse of the concrete FIPS S-box, checked for all 256 inputs against its independently calculated field inverse and affine transformation. All 224 substituted bytes are inverted and the original input is restored identically. This proves injectivity for each fixed schedule with the ARM AES instruction semantics used by the native parent. [Left inverse](permutation.py)

Strict Verus carries that identity into the original three-block import and range-history types. The full imports may have different counters and different schedules at each ordinal. It proves the lower bound for each retained value and a deterministic bound on returned attempts, including early failures and finite stopped histories. It makes no claim about the probability of individual scalars or the time taken to return. Initial cipher construction, unmatched dispatch configurations, software fallback, non-whole-block modes, entropy and operator release approval remain outside the result.

The native observation replays six historical signatures on QEMU Cortex-A53 and max. Within each original call it identifies the parent seed allocation and cleansing, both key schedule destinations, their use by the first CTR draw and the next-state ECB update, and the precise buffer passed to `BN_bin2bn`. It compares the destination BIGNUM identity through the range comparison, zero test and point-coordinate field encoding. The receipt retains status, lengths and object-equality results. [Archive replay](archive.py)

## Replay

Use the pinned Capstone, Triton, Z3, Bitwuzla and Verus toolchains from the predecessors. Supply the measured unstripped client and the previously used QEMU, Clang and LLD.

```sh
python3 -B proof/client-reseed-scalar-continuity/check.py \
  --elf "$TRUSTED_CLIENT_ELF" --verus "$VERUS" --qemu "$QEMU_AARCH64" \
  --clang "$CLANG" --lld "$RUST_LLD" --work "$SCRATCH" \
  --check proof/client-reseed-scalar-continuity/evidence.json
```

Controls change a real rekey target, the post-reseed IV source, a parent metadata store, the seed clearing opcode and the returned epoch. Additional controls change the concrete substitution/column inverse and strengthen the scalar bound and stopping theorem beyond their proved limits.
