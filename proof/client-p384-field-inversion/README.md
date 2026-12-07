# P-384 field inversion in the selected ARM64 client

The original callback at `0x3cc9d8` computes the canonical ordinary inverse of its supplied numerical field residue. For every normalized, nonnegative `0 < a < p` it returns one with `a⁻¹ mod p` in the requested BIGNUM. For zero, modular exponentiation succeeds with zero and the field callback rejects that result. The proof covers separate output and in-place replacement, arbitrary input words at each normalized width from zero to six, including a positive value with a zero low word, and all possible normalized output widths. [Native proof](field_scan.py) · [Receipt](evidence.json)

The callback uses the caller's non-null BN_CTX, the field from group offset 64 and the attached field Montgomery context from offset 120. It writes two into the actual exponent scratch, subtracts it from the field modulus, and calls `BN_mod_exp_mont` with those same objects. The checked construction yields the exact six words of `p−2`, sign zero, and preserves the relevant descriptor flags. The field is `p = 2^384 − 2^128 − 2^96 + 2^32 − 1`; the context supplies the checked modulus, low inverse and physical six-word `R² mod p`, with `R = 2^384`. Construction and attachment retain the successful storage and allocator model specified by the context article. [Context binding](../client-p384-mont-context/README.md)

The native flag check reads bit value 4 on the exponent, base and modulus. The pool allocator’s successful return clears that bit on the exponent before use. The checker verifies every control-flow path passes either a null return or the clearing suffix, and verifies the actual suffix store for arbitrary incoming flag words. The four combinations of base and modulus bits therefore cover the callback. The numeric proof also covers all eight bit combinations for the generic exponentiation entry, with arbitrary other flag bits. The fixture exercises an independently flagged exponent through this generic entry. [Pool return proof](pooled_flags.py)

| Path | Native calculation |
| --- | --- |
| All three bits clear | The sliding-window implementation queries the linked `p−2` BIGNUM 387 times. It creates the 16 odd powers through 31, initializes the accumulator from the actual modulus words to `R−p`, and executes 460 six-word Montgomery products. The power attached to the same final accumulator is exactly `p−2`. The linked `BN_from_montgomery` writes its canonical ordinary result. |
| A tested bit set | The function passes the same six arguments to the fixed-window implementation. The existing instruction interpreter is instantiated with the field and its `n0` word. It checks 486 products and 77 gathers, four stack alignments, separate and aliased output, and the actual final conversion. The wrapper then normalizes that output. |

Each opaque Montgomery word belongs to a particular limb of the encoded power of the original base. The checker reads both complete source values before emitting an aliased product, checks the field context and records the native operand exponents at every product. HOL Light proves the seed, range, product and final-decoding facts for these labels, the zero test, and the field inverse theorem using the P-384 primality certificate. [Fixed-window specialization](flagged.py) · [Kernel article](field_power.ml) · [Montgomery product](../client-p384-mont-product/README.md) · [Encoding](../client-p384-mont-encode/README.md) · [Decoding](../client-p384-mont-decode/README.md)

For ordinary affine extraction the supplied residue is the already decoded Z, so the output is the ordinary inverse of Z. In batch affine conversion the supplied residue is the stored Montgomery prefix product, numerically `uR mod p`. The same callback returns the ordinary inverse of that number. The two later encodings supply the batch reverse pass with `u⁻¹R mod p`, as proved in the caller’s ring calculation. [Affine caller](../client-p384-affine/README.md) · [Batch caller](../client-p384-batch-affine/README.md)

The arithmetic proof requires valid distinct scratch objects, supported input/output aliasing, a sufficient stack, and the stated ordinary ABI and successful allocation, context and copy operations. The comparison cut uses the checked sign of the normalized unsigned magnitude comparison against p. The separating storage model exercises fresh null backing, retained capacity and growth to a different backing array. On modeled relocation, live words move with their descriptor and the old array becomes unreadable. The numerical reduction applies to successful returns. The checker also follows ten selected allocation, conversion and multiply failures through cleanup. Five semantic controls alter the verifier's interpretation of the exponent, identity, window table, final accumulator or flagged base. Only the original client load segments execute in the native fixture.

The fixture checks 160 cases on each of two ARM CPU profiles. It compares the generic exponentiation, the actual field callback and the double-encoded result against independent integer inverses. It includes zero, both output aliases, all eight generic flag combinations, each positive scalar width, radix-scaled prefix products, and values from the public AWS certificate and COSE fixture. [Fixture](public.c) · [Oracle](field_vectors.py)

```sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/client-p384-field-inversion/check_field_inversion.py \
  /path/to/nitro-client --hol /path/to/hol-light --clang /path/to/clang \
  --lld /path/to/rust-lld --qemu /path/to/qemu-aarch64 --tmpdir /dev/shm \
  > /tmp/field-inversion.json
cmp /tmp/field-inversion.json proof/client-p384-field-inversion/evidence.json
```

Use the parent articles' pinned Capstone, LLVM 19 decoder, Z3 and OCaml/HOL Light toolchain. The temporary filesystem must support execution of the freshly linked HOL article.
