# P-384 coordinate blinding in the selected client

The secp384r1 wNAF multiplier calls the selected group's blinding method immediately after copying the first nonzero table point to the result. On a nonzero private field draw and successful arithmetic, this method replaces the decoded Jacobian coordinates with `(X·λ², Y·λ³, Z·λ)` and clears the cached unit-Z flag. The generated HOL Light article proves the before and after coordinates represent the same Weierstrass point in the selected prime field, including infinity. It also proves preservation of the Jacobian curve equation for a point on the curve. [Evidence](evidence.json) · [Caller](../client-p384-point-mul/README.md)

## The native operation

The checker starts at the wNAF call arguments and checks the success test in the native continuation. It follows the selected RELRO method entry into the blinder, and every arithmetic call through the field adapters into `BN_to_montgomery` or `BN_mod_mul_montgomery`. It recovers the arguments and output destinations from the instructions. There is one in-place encoding, one square and four multiplications. Each successful field cut has the same entry bytes and field Montgomery context as the frozen arithmetic receipts. The article is generated from the recovered arithmetic order. Its field identities state that decoding a product gives a product of decoded field elements and decoding the encoded draw recovers that draw. [Field context](../client-p384-mont-context/README.md) · [Encoder](../client-p384-mont-encode/README.md) · [Full-width multiplier](../client-p384-mont-product/README.md) · [Short products and squares](../client-p384-mont-short/README.md)

On the selected prime the private range routine asks for 384 bits with mode 2 and strength 0. The linked bit test reads bit 382 of the modulus. The native comparison, checked using bit-vector proofs over arbitrary unsigned input limbs, selects values strictly below the field prime. The first 99 successful draws in a range call can be compared. If all 99 are too large, a successful hundredth draw takes the exhaustion exit before comparison. A returned zero field element takes the outer retry edge, preserving the live caller, scratch frame and original point. The proof conditions on a finite prefix and any eventual nonzero draw. It does not need a probability assigned to the sampler. [Comparator proof](compare.py) · [Bit-length proof](../client-p384-scalar-flags/README.md)

| Path | Native return | Point postcondition |
| --- | --- | --- |
| Scratch frame cannot supply the second temporary | 0 | Original coordinates and flag |
| Range call returns failure | 1 | Original coordinates and flag |
| All field calls succeed after a nonzero draw | 1 | Same represented point and cleared flag |
| A field helper returns failure after a successful draw | Saved positive draw status | The caller cannot derive point preservation from this status. Earlier writes may already have completed. |

All failure classifications come from interpreting the original control flow with abstract helper returns. The native replay uses ordinary successful group operations. It records coordinates before and after blinding the published generator, its already-blinded representation, its double, its negation and infinity. For every finite sample it checks all three scaling equations using the ratio of the two Z coordinates. It checks the independently computed affine output for every sample. Only stable public outputs and case counts enter the receipt. [Native fixture](public.c)

## Premises

- A live selected group, valid nonnegative field BIGNUMs of physical top 0–6, canonical stored residues below the prime and valid coordinate metadata. The group, coordinate descriptors, their limb arrays and the two scratch objects have the ownership and separation required by the checked in-place calls. The interpreter uses a representative disjoint address layout with the original ABI offsets.
- BN_CTX supplies valid distinct temporaries on success, with sticky acquisition failure. Leaf calls obey their ABI and memory frame. Successful arithmetic assumes the capacity expansions and scratch allocations in the field proof receipts succeed. Concurrent mutation or memory corruption is outside this model.
- Successful `bnrand` supplies a normalized nonnegative at-most-384-bit value in the destination and preserves unrelated storage. RNG implementation, entropy quality, timing, system availability and termination of the outer zero retry remain external.
- This proves a local caller obligation on the pinned software ELF. It leaves other point operations, deployment measurement, release authority and end-to-end attestation acceptance to their respective proofs.

## Replay

Use the pinned ARM64 client, compiler, linker, QEMU, Capstone, Z3 and HOL Light tools selected by the predecessor receipts. In the repository root run the following command. The default Z3 path is `.tools/verus/verus-x86-linux/z3`. The `--openssl` argument points to the `openssl/crypto` directory within the locked `openssl-src-300.6.1+3.6.3` crate.

```sh
python -B proof/client-p384-point-blind/check.py "$CLIENT_ELF" \
  --hol "$HOLDIR" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" \
  --openssl "$OPENSSL_CRYPTO" --tmpdir "$TMPDIR" > "$TMPDIR/blind-evidence.json"
cmp "$TMPDIR/blind-evidence.json" proof/client-p384-point-blind/evidence.json
```

The cold replay uses the stock HOL Light definitions and rebuilds the prime certificate. The optional `--hol-fifo`, `--hol-shared` and repeatable `--hol-include` options select the same prepared ring checkpoint supported by the point-doubling checker. The semantic controls modify only the checker's in-memory instruction interpretation.
