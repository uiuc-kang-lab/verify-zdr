# P-384 signed-digit expansion in the ARM64 client

The original `bn_compute_wNAF` returns a least-significant-first signed-byte array. For every normalized, nonnegative scalar of up to 384 bits and each ordinary caller width, the weighted sum of the bytes equals the scalar. Every nonzero digit is odd. Its absolute value divided by two indexes the caller's odd-multiple table. The reported length equals the number of initialized digit bytes and lies between one and the scalar's bit length plus one, at most 385. Zero returns a separately allocated single zero byte.

| Scalar bit length | Width | Odd table entries |
| --- | --- | --- |
| 0–19 | 1 | 1 |
| 20–69 | 2 | 2 |
| 70–299 | 3 | 4 |
| 300–384 | 4 | 8 |

The native chooser starts at `0x3c921c` in `ossl_ec_wNAF_mul`. Its ordinary call to the recoder is at `0x3c9298` with the input BIGNUM in X0, selected width in W1 and address of the length slot in X2. `bn_compute_wNAF` starts at `0x3b57f0`. On success it returns the allocation in X0. The separate point-multiplication caller supplies the two scalar pointers and establishes whether the ordinary no-precomputed-generator route was reached. This component can be applied independently to each call.

**Native proof.** Triton's original-byte semantics and both Z3 and Bitwuzla check the prologue, one digit-store transition for each branch class and width, the exact write of the final count, and restoration of the ordinary callee-saved registers and SP. The memory obligations use the actual dynamic allocation size. A nonzero input requests exactly one more byte than its bit length. A zero input requests exactly one byte. The slices include the original sign, zero, bit-length and indexed-bit helpers. The indexed-bit helper checks indices through 389, including bits above the top limb, where it returns zero. The bit-length proof covers each top count 1 through 6, every nonzero most-significant limb, and arbitrary flags with `BN_FLG_CONSTTIME` clear. The zero path tests the top count directly.

**Arithmetic proof.** The strict Verus theorem `recoding::native_return(s,n,w,bytes,reported)` consumes the native transition relation, with the final native store reporting its cursor. It derives the exact sequence, reported count, signed reconstruction and table bounds. At each step the integer still to encode equals the current window plus the unconsumed high part multiplied by `2^(w+1)`. The proof covers the original positive-digit rule near the high end, including its effect on the stopping position. Its limb lemmas relate the low input word and each original bit lookup to the same scalar. Verus proves termination with the allocated number of bytes. The native transition checker and Verus use an explicit common arithmetic interface. The receipt records both checks.

The public, ordinary-bit-length path assumes normalized nonnegative BIGNUM storage, a stable readable magnitude, clear `BN_FLG_CONSTTIME`, a suitably aligned stack, a distinct writable length slot, and successful `CRYPTO_malloc` with a fresh owned array. Flag clearance is a caller object premise. The allocator follows the normal ABI and preserves live storage. Extending to a flagged object requires the corresponding `BN_num_bits` result under its flagged implementation. Point selection, elliptic-curve field arithmetic, and a deployed client measurement have separate proofs or evidence.

**Replay.** The checker builds an ordinary ARM64 runner containing every original PT_LOAD segment unchanged. It executes public small integers, scalar and width boundaries, and both scalar values from each archived product fixture under `cortex-a53` and `max`. The harness reads every reported digit and length, and checks both the signed expansion and the exact byte sequence. It also exercises zero. The checker compares the tool hashes to the frozen parent receipt and rejects semantic mutations to both layers.

```sh
source scripts/env.sh
python -B proof/client-p384-wnaf/check_wnaf.py "$CLIENT" --verus "$ZDR_VERUS" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" --check
```
