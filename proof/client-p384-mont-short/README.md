# Short P-384 Montgomery products and squares

The selected ARM64 client returns the canonical residue `A × B × R⁻¹ mod M` for every pair of nonnegative canonical inputs stored in zero through six physical limbs when at least one input has fewer than six. Here `R = 2^384` and `M` is either the P-384 field prime or the group order. The proof covers distinct-source multiplication and same-source squaring, including the four-limb Comba square. For already encoded operands `A = xR mod M` and `B = yR mod M`, the result represents `xyR mod M`. The neighboring six-word proof covers the remaining width pair. [Checker](check_short.py) · [Six-word core](../client-p384-mont-product/README.md) · [Evidence](evidence.json)

| Case | Covered physical layouts |
| --- | --- |
| Distinct input descriptors | All 48 ordered top pairs in `{0,…,6}²` except `(6,6)`. The output may be distinct, overwrite the left input, or overwrite the right input. Equal numerical values in distinct descriptors follow this path too. |
| Identical input descriptor | All six tops from zero through five. The output may be distinct or overwrite the source. An ordinary zero-top square produces a zero-top temporary. |
| Input storage | A positive top may include high zero words. The arithmetic operates on the actual stored words and requires no leading-word normalization. |
| Native callers | Both moduli pass through the underlying fixed-top and public normalized wrappers. For the field, the checker also executes `ossl_ec_GFp_mont_field_mul` at `0x3cc888` and `ossl_ec_GFp_mont_field_sqr` at `0x3cc8e4`. They take the Montgomery context from the group at offset 120. |

For distinct positive widths, the proof executes the actual `bn_mul_normal` schoolbook loop. Every word-multiply or multiply-and-add call is checked against the longer input buffer and the particular word from the shorter input. The frozen word-row proof supplies the full result including carry. An unbounded integer reconstruction proves that the native sequence of writes represents the full product. A polynomial identity binds these row products to the two original, arbitrary operands. [Product and wrapper execution](short_route.py) · [Word-row proof](../client-p384-products/README.md)

Same-object tops 1, 2, 3 and 5 run through `bn_sqr_normal`. Top 4 selects the straight-line `bn_sqr_comba4` kernel. The checker executes the linked diagonal and cross-product operations, additions and carry propagation, including the saved and restored carry in the ordinary add-words helper. It pairs each `MUL` and `UMULH` with its actual source limb indices. Linear integer obligations prove the full output for arbitrary bounded word-product halves. Substitution of the true limb products and a separate polynomial identity identify the result as the unreduced input square. Each successful shape has a satisfiable concrete arithmetic witness. [Native square proof](square.py)

The wrapper checks bind the final computation to the original reduction at `0x3a83d4`. Its destination is the requested result BIGNUM, its writable scratch is a separate full product, and its Montgomery context is the one supplied to the wrapper. The scratch sign is zero and its old top is zero or the sum of the two physical widths, at most eleven for these short paths. Since the two inputs are below `M`, the product satisfies `0 ≤ T < M × R`. The pinned decoder theorem gives a six-word, nonnegative result. The normalized public wrapper then calls the linked top normalizer on that same destination. Every layout is checked for retained and relocated scratch/result limb storage when expansion can move the allocation. [Word-reducer proof](../client-p384-mont-decode/README.md) · [ABI checks](short_route.py)

The proof covers 792 combinations of width, output layout and entry point, with four storage-placement checks per class. Five explicit failure paths check error propagation and scratch cleanup. Two arithmetic mutations have concrete counterexamples, one in the four-word Comba cross terms and one in the ordinary diagonal assembly. Three further mutations are rejected at the call or descriptor boundary. All 1,584 QEMU calls matched independent modular arithmetic on the real linked value, top and sign. In 734 calls at least one operand contained a high zero limb within its physical top. [Native fixture](public.c) · [Vector generation](short_vectors.py)

The theorem requires valid BIGNUM descriptors and storage, nonnegative operand values below the selected modulus, successful scratch allocation/expansion, and a stable Montgomery context containing the six-word modulus and its matching negative low-word inverse. Distinct input and output objects have disjoint limb storage except for the stated aliases. The field adapter result requires the caller’s group to contain that context. Point-formula callers must still establish that their coordinates and temporaries satisfy these preconditions. The proof covers functional values and instruction-level dataflow.

## Replay

Use the selected client ELF, Capstone 5.0.6, Z3, clang, LLD and QEMU identified by the predecessor receipts. The checker verifies their hashes before replay. Supply a writable executable scratch filesystem.

```sh
python3 -B proof/client-p384-mont-short/check_short.py /path/to/nitro-client \
  --solver /path/to/z3 --clang /path/to/clang --lld /path/to/ld.lld \
  --qemu /path/to/qemu-aarch64 --tmpdir /path/to/scratch \
  > /tmp/p384-mont-short.json
cmp /tmp/p384-mont-short.json proof/client-p384-mont-short/evidence.json
```
