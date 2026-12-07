# One coordinate-blinding call per ordinary P-384 verification

For a completed ordinary two-row wNAF computation with valid signature scalars and correct scalar arithmetic and recoding, the selected ARM64 client copies one table point into the accumulator and invokes coordinate blinding exactly once. This holds for every SHA-384 digest and all 16 pairs of supported window widths. The remaining storage condition for the ECDSA equation applies at that single invocation. [HOL Light theorems](caller.ml) · [Caller receipt](evidence.json)

At each column the multiplier visits the public-key row Q before the generator row G. A zero or exhausted digit preserves its empty flag. An already populated accumulator handles a nonzero digit with addition. With an empty accumulator and a nonzero digit, the native instructions copy the selected positive odd multiple of the row's base and enter the blinding wrapper with the original group, accumulator and context. On a successful return they clear the empty flag. The six instructions from the successful copy return through the blinding call perform no stores or intermediate calls. The sign bookkeeping leaves that choice of copied point unchanged. The checker replays the 144 native row cases from the predecessor, including both row positions, inversion states, the empty/populated flag and all digit classes. It checks the call arguments at the public wrapper and at the selected method boundary, the copied point’s formal group coefficients and the resulting empty flag. [Native row checks](rows.py) · [Two-scalar multiplication](../client-p384-point-mul/README.md)

HOL Light counts these events over both padded rows in the actual high-to-low order. For signature component r satisfying 0 < r < n, and an inverse w with s·w ≡ 1 modulo n, the public-key scalar (r·w) mod n is nonzero. Its signed-digit expansion must therefore contain a nonzero digit. The proof of exactly one invocation uses this scalar fact and the caller transitions; it requires no mathematical claim about the coordinate updates inside the blinding method. An early-stopped computation can have zero calls.

The first selected table entry is a positive odd multiple with coefficient at most 15. In a prime-order group of order greater than 15, such a multiple of a finite nonidentity base remains finite. For P-384, the stock group facts, validated public key, generator and successful odd-table arithmetic establish those premises. Successful batch normalization then sets its finite Z to encoded one and its unit hint. The checked point copy preserves its coordinates and flag. Encoded one is 2³⁸⁴ mod p, a three-word integer. Consequently the ordinary valid BIGNUM contract guarantees storage for those three words. Whether additional writable capacity, frame slots and pool storage satisfy the stronger no-allocation condition at arithmetic entry remains open. The exact amount of spare storage cannot be inferred from the field value or the caller’s positive return. [Selected curve facts](../client-p384-equation/README.md) · [Normalization](../client-p384-batch-affine/README.md) · [Sufficient storage condition](../client-p384-blind-storage/README.md)

The public fixture replays the original signed-digit API on QEMU Cortex-A53 and Max. For the four certificate links and the COSE signature in the archived successful client run, it reconstructs the first visited nonzero row and coefficient from the emitted digit arrays. Both CPU models must reproduce the frozen arrays byte for byte. These observations concern the ordinary public recoder; the full client’s historical positive results are supplied by the pinned parent receipt. [Public replay](check_caller.py)

## Replay

Use the predecessor toolchain, the selected ELF, the stock HOL Light source and an executable scratch directory. The checker supports the same optional HOL checkpoint arguments as the point-doubling proof.

```sh
python3 -B proof/client-p384-blind-caller/check_caller.py /path/to/nitro-client \
  --clang /path/to/clang --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 \
  --hol /path/to/hol-light --check
```
