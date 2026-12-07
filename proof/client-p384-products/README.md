# The two P-384 verification products

The selected ARM64 client takes two ordinary modular multiplication calls on the successful ECDSA verification path. The first writes `u1 = BE48(digest) × w mod n` to the first context slot. The second writes `u2 = r × w mod n` into the slot that previously held `w`. Here `w` is the nonnegative inverse of the accepted signature scalar `s` modulo the selected P-384 group order `n`. The subsequent point multiplication uses the first slot for the generator scalar and the second for the public-point scalar. The two inputs to each multiplication are distinct BIGNUM objects, including when they contain equal numerical values. [Callback proof](../client-p384/SCALARS.md)

This article proves that both calls compute their exact, untruncated unsigned integer product, normalize it, and give that product to the original integer division. The native division returns the canonical modular result for every product below 2³⁸⁴ under the pinned narrow reduction proof. For larger products the result formula above is conditional on the successful division contract for that exact nonnegative dividend, which may occupy twelve limbs. At the modeled successful wide division boundary the helper has written the six order-width output limbs, a nonnegative sign and fixed top six. Its postcondition says those limbs represent the correct Euclidean remainder. The caller then strips leading zero limbs. The proof never substitutes a 384-bit truncation for the dividend.

## Word arithmetic and composition

| Native step | Checked result |
| --- | --- |
| `BN_mod_mul`, `BN_mul`, `bn_mul_fixed_top` | Fresh output scratch and distinct factors select ordinary multiplication. Both zero cases and every pair of operand widths from zero to six are covered, under separate result and result-overwrites-right layouts. The scratch allocation covers the sum of the two positive widths. |
| `bn_mul_words`, `bn_mul_add_words` | For each positive width one through six, the decoded instructions read the correct input words, produce exactly one ordered output word per input word and return the final carry. One helper multiplies by a word. The other also adds the previous output window. |
| `bn_mul_normal` | The actual calls select the longer input as multiplicand and visit the shorter input digits in order. The first row initializes the low output; subsequent rows add at their decoded one-limb offsets. Each carry lands in the next word. Integer reconstruction on the actual ordered reads and writes yields the full product. |
| `bn_correct_top` | All initial capacities up to twelve and all feasible leading-zero counts are covered. Input limbs remain unchanged. The top and nonnegative sign represent exactly the same integer afterwards. |
| `BN_div`, `bn_div_fixed_top` | The original order passes the nonzero checks. The division call receives a null quotient destination, the requested remainder destination, the separate exact product, the original six-word order and the same context. The right factor is intact until the product is finished. |

The bit-vector proof abstracts each pair of a native `MUL` and `UMULH` with the low and high halves of the *same* unsigned 128-bit product. It proves the corresponding built-in bit-vector multiplication identity and permits every product value up to (2⁶⁴−1)². This over-approximation preserves carry correlations within a product. Unrelated pairs can take independent values. The reference row uses 129-bit intermediates and checks the discarded overflow bit is zero. Exact integer identities reassemble the result from low words and carry. The register and pointer traces check every reached load, store, branch and callee operand in these selected routines under the parent machine model. [Word proofs](words.py) · [Native schedule and normalization](layout.py)

The narrow parent enters `BN_div` through `BN_nnmod`. The new check verifies that its separate-buffer branch and the modular-product call use the same argument roles at that common function, and that the ordinary wrapper preserves a nonnegative successful remainder. The second product writes into the preexisting inverse object. For all nine separate-buffer input classes, the checker reruns the original symbolic reduction with the output object’s old top, sign and limbs absent from the machine store. A premature load fails. All completed paths overwrite them before reading. This argument retains the valid allocation and successful storage-preserving expansion premises. The parent machine proof covers all unsigned 384-bit dividends. A separate integer query proves that subtracting the order once exactly when the dividend is at least the order gives its Euclidean remainder throughout this entire domain, including values above the P-384 field prime. [ABI and arithmetic bridge](binding.py) · [Narrow native reduction](../client-p384-remainder/README.md)

The model assumes the selected ordinary OpenSSL BIGNUM layout, known distinct aligned storage, sufficient capacity, a valid ABI stack and successful context management. Valid relocations preserve the modeled relative offsets and alias relationships. It does not establish process memory safety for arbitrary addresses. The input digest import, normalized nonnegative inverse, group-order binding, point multiplication and full application theorem have their own prerequisites.

## Public native replay

The public harness uses the existing fixture loader, which checks every original ELF load segment against the selected artifact. It calls the original `BN_mul` and `BN_mod_mul` on the ordinary nonnegative input pairs and reads the returned integers. It compares the 96-byte product and the 48-byte modular result for each of the two destination layouts with independent arbitrary-precision arithmetic. The corpus includes carry and width boundaries, zero, equal values in distinct objects, and both ECDSA products for each of six pre-existing signatures in the historical AWS fixture. The 93 operand pairs yield 93 checked full products and 186 checked modular outputs. Seven products occupy all 768 bits. For 52 pairs, truncating before reducing gives the wrong answer. These tests exercise the actual wide reduction on selected inputs. A universal proof still needs the wide division theorem for those widths.

The negative checks ask the solver about an incorrect carry or a reversed row weight, demand the opposite point-scalar ordering, and compare an incorrectly truncated dividend with native results. They operate on proof counterclaims and public observations.

The receipt records the input hashes, ordinary call sites, solver obligation counts and native outputs. [Replay receipt](evidence.json)

With the pinned client, Capstone, Z3, clang, LLD and QEMU available, run the checker.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/client-p384-products/check_products.py "$SELECTED_CLIENT" \
  --solver "$Z3" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" --tmpdir /dev/shm
```
