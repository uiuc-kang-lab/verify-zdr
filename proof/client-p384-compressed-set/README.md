# Native P-384 compressed-coordinate setter

For the selected client’s ordinary secp384r1 group, the compressed setter takes a canonical X and a parity bit. With successful scratch acquisition and the numerical helper contracts below, it reaches the affine setter precisely when the following public computation admits a point. Here `p` is the field prime, `b` is the ordinary SEC 2 coefficient and all residues are canonical.

```text
a = (X³ − 3X + b) mod p
c = a^((p+1)/4) mod p
admit = (c² mod p == a) and (c != 0 or bit == 0)
Y = c if c mod 2 == bit else p − c
```

The affine call receives the original group and point, the full reduced X, the selected Y and the active context. The compressed setter returns one when the affine setter succeeds. Its output satisfies the curve equation and requested parity even under the weaker premise that exponentiation returned some canonical candidate, because the native path squares that candidate and compares it with the reduced right-hand side. The original single-word setter computes the zero and one fast paths directly, including normalized top and sign. [Arithmetic theorem](relation.rs) · [Native checker](native_set.py)

## Native evidence

| Linked code | Established behavior |
| --- | --- |
| `EC_POINT_set_compressed_coordinates` at `0x3c9ad0` | The selected method table and compatible point lead to the prime-field implementation at `0x3d0708`. The proof checks the method flags, field type, null custom compressed callback and the selected point's named or unspecified curve ID. |
| Curve right-hand side | The four distinct acquired BIGNUMs retain the saved X and the arithmetic temporaries. The checker reconstructs a polynomial from the operands at each reached native call. It checks the minus-three branch, the source of the Montgomery B coefficient and its callback at offset 288. Both the polynomial and the strict integer theorem reduce the caller’s sequence to the displayed right-hand side. |
| `BN_mod_sqrt` at `0x3ae070` | The selected prime passes the original oddness, magnitude and bit-one checks. Apart from zero and one, the code reduces its input, shifts the prime by two and adds one. Executing the actual `BN_rshift`, normalization and `BN_add_word` proves all six exponent words on entry to `BN_mod_exp` at `0x3ae2cc`, including an expansion that moves the scratch storage. |
| Verification of the candidate | The original `BN_mod_sqr` call at `0x3ae2e4` takes the returned candidate as input. The comparison at `0x3ae2f4` receives the square and the original reduced right-hand side. Separate native proofs of `BN_cmp` cover unequal physical tops, equality and every first differing word of two normalized nonnegative six-word-or-shorter magnitudes. A mismatch returns null. |
| Selection and handoff | A nonzero candidate of the opposite parity triggers the actual `BN_usub(Y,p,Y)` call. The setter rechecks the parity before calling `EC_POINT_set_affine_coordinates` at `0x3d09b4`. A zero root with requested odd parity rejects under all three classes of the diagnostic Kronecker return. |
| Resource failures | Both supplied and internally allocated contexts are covered. Resource and arithmetic failures in the selected route produce zero, with the corresponding context teardown. The native checker gives an arbitrary incoming error word on the documented and other square-root error paths. No destination coordinates are promised after a failed affine call. |

The conditional numerical leaves are successful ordinary `BN_nnmod`, `BN_mod_sqr`, `BN_mod_mul`, and `BN_mod_exp` at this field prime, with the exact operands described above. In particular the field-inversion exponent differs from this square-root exponent. The caller also needs the canonical doubling, addition, subtraction, nonzero ordered unsigned subtraction and Montgomery coefficient decoding results of the pinned predecessor articles. Pointer, allocator, context, and error-queue calls have their ordinary ABI and disjoint live-storage contracts. Packed proof witnesses zero-extend shorter values. Every original instruction that loads a limb from one of these witnesses must read within its normalized top. After the call boundary, point installation and membership validation depend on the affine setter. The accepted-candidate soundness result needs the numerical square and comparison and leaves the candidate generator unrestricted within the field range. The checker matches this native predicate, prime, coefficient and exponent with the pinned mathematical receipt. Its closed HOL theorems identify the unique point for each admissible canonical X and parity and prove the guard complete. Its P-384 curve theorem also excludes a zero ordinate, while the native proof covers the generic zero-root branch. [SEC 1 mathematics](../client-p384-sec1-math/README.md) [Field context](../client-p384-mont-context/README.md) · [Field subtraction](../client-p384-field-sub/README.md) · [Montgomery decoding](../client-p384-mont-decode/README.md)

The native setter starts by reducing X. The canonical 48-byte SEC 1 range check belongs to the calling decoder. The executable has separate diagnostics for integer X values `p` and `p+1`. Its canonical cases cover both parity bits, both context choices, field and limb boundaries, and public coordinates from the archived AWS sample. It compares the actual success flag, on-curve result, and all 96 returned affine bytes with independent integer arithmetic. Raw `BN_mod_sqrt` cases also check the exact returned integer for zero, one, quadratic residues and nonresidues. Both ARM64 CPU profiles run the original pinned loadable segments.

```sh
source scripts/env.sh
python -B proof/client-p384-compressed-set/check_set.py "$CLIENT" --verus "$ZDR_VERUS" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" --check
```
