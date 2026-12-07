# Two-scalar P-384 point multiplication in the ARM64 client

The selected client’s ECDSA callback calls `EC_POINT_mul(group,out,u1,Q,u2,ctx)` at `0x3cbc84`. On a successful return it passes **the same projective point** to the X-only affine getter at `0x3cbca0`. This article proves the native scheduler’s two-scalar group equation under the digit-recoding and point-operation contracts below. The ELF SHA-256 is `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Scalar products](../client-p384-products/README.md) · [Wide reduction](../client-p384-wide-remainder/README.md) · [Affine output](../client-p384-affine/README.md)

| Value | Native origin | Use |
| --- | --- | --- |
| u1 | Modular product called at `0x3cbc38` | Generator scalar, recoding row 1 |
| u2 | Modular product called at `0x3cbc54` | Public-key scalar, recoding row 0 |
| Q | Public point in callback register X23 | First odd-point table |
| G | `EC_GROUP_get0_generator` on the selected group | Second odd-point table |
| out | `EC_POINT_new` called at `0x3cbc60` | Accumulator and eventual affine-getter argument |

## Native selection and tables

The default P-384 group’s multiplication-method slot 224 is null. The public wrapper checks compatible point/group methods and curve IDs, puts Q and u2 into separate one-element arrays on the stack, and calls `ossl_ec_wNAF_mul` at `0x3c7ae8`. With both scalar pointers present, the ordinary group takes the variable-base windowed path. The selected path uses the group’s null precomputed-generator pointer. A native copy cut proves a source group with precomputation tag zero gives its duplicate a null pointer. All public fixtures independently check the actual attached group has a null pointer before and after multiplication.

The scheduler calls `BN_num_bits` twice at `0x3c9218`, then `bn_compute_wNAF` twice at `0x3c9298`, on u2 followed by u1. It supplies each result to the matching row and writes the lengths into distinct cells. For each scalar, bit lengths 0–19 select window 1, 20–69 select 2, 70–299 select 3 and 300–384 select 4. The checker executes preparation for all 16 pairs of windows, with symbolic bit lengths in each interval and independent symbolic digit lengths from 1 through 385. It checks the maximum length used by the main loop, both arrays, and the table metadata at loop entry.

For a window `w`, the original instructions allocate `2^(w−1)` slots, copy the correct base point into the first slot, double it once when more slots are needed and repeatedly add that double. The checker derives the exact table values `P,3P,5P,…,(2^w−1)P` by interpreting native calls on formal group coefficients. It checks the selected batch-normalization call receives the correct contiguous table and count. [Setup and operand checks](mulpath.py)

## Signed-digit induction

The native loop visits columns from high to low and visits Q before G within each column. Its logical accumulator equals the physical point with the sign indicated by its inversion flag. It starts logically at infinity. The first nonzero digit initializes the accumulator by point copy and projective blinding. Subsequent nonzero digits cause a point addition. A sign change calls in-place point inversion when a physical point exists. The table index is `floor(abs(digit)/2)`. Zero digits and exhausted rows leave the accumulator alone. After the last column, the original code corrects the outstanding sign or materializes infinity if both rows were zero.

At each row cut the checker represents the previous accumulator, Q and G by independent formal generators. Native point operations act linearly on their integer coefficients. It checks all 144 transitions from the two row indices, empty/populated accumulator, both sign flags, and 18 digit cases (zero, all 16 allowed signed odd values, or exhausted). The digit bounds imply the lookup is in the particular row’s table even at smaller windows. The column position and row length are symbolic; the checker verifies each byte load uses the correct column and proves exhausted rows bypass the load. Separate instruction checks establish column doubling, progress to the next lower index and final correction through cleanup and return to the affine caller. The resulting coefficient recurrence is `A ← 2A + dQ·Q + dG·G`. [Native induction](loop.py)

Stock HOL Light proves that starting at coefficient zero, the high-to-low recurrence over any list of signed integers equals its little-endian radix-two value. The paired theorem uses the actual maximum of the two returned lengths. It proves both padded lists have precisely that length and retain their original signed values. A separate theorem establishes that an indexed digit outside the original length contributes zero, exactly matching the native skipped load. Applied to the Q and G coefficients, this proves the conditional result `u1·G + u2·Q`. The kernel checks its axiom set, empty hypotheses and absence of free variables. [Horner theorems](horner.ml)

## Point operations and remaining contracts

The original copy wrapper and selected implementation pass the three projective coordinate BIGNUMs to `BN_copy` in order and copy the source’s Z-is-one flag and curve ID. The infinity setter clears Z’s BIGNUM top and sign as well as the point’s Z-is-one flag. The inversion implementation returns success without a coordinate change for infinity or zero Y; otherwise it tail-calls `BN_usub(Y,p,Y)`. Under canonical Montgomery field coordinates, this subtracts the encoded Y value from p and represents its additive inverse. The separate and in-place add and double wrappers dispatch to the pinned generic prime-field methods with the expected aliases. [Point-method cuts](points.py)

The scheduling theorem uses the following premises.

- The ordinary `BN_num_bits` result is the bit length of its normalized scalar. The separate recoder proof establishes this from the physical limbs on the ordinary flag-clear path. Its composition requires that `BN_FLG_CONSTTIME` is clear on both live input BIGNUMs, or a matching bit-length proof for their flagged layout. [Native recoder](../client-p384-wnaf/README.md)
- Each `bn_compute_wNAF` call on a nonnegative scalar below the group order returns a live, least-significant-first signed byte array of length 1 through 385. Its radix-two value equals the supplied scalar, and every nonzero digit is odd with magnitude below `2^w`.
- The ordinary group represents the selected P-384 curve with its standard generator and empty generator-precomputation cache. The public point is valid. Point copy and Y subtraction have their stated BIGNUM contracts. Successful `ossl_ec_GFp_simple_add` and `ossl_ec_GFp_simple_dbl` implement group addition and doubling for the input aliases and all reached cases, including infinity and cancellation. Batch affine normalization and coordinate blinding preserve each point and the representation required by the next call.
- The context, scratch, scalar, point and table objects are valid and suitably disjoint. The external helpers obey their ABI and memory frames. The induction concerns successful native calls. It does not establish universal allocation or randomness-provider success.
- Each finite output represents its claimed element in normalized projective coordinates accepted by the affine proof. This includes canonical Montgomery residues for the field prime and a canonical nonzero encoded Z. A six-limb Montgomery kernel by itself cannot discharge these point contracts. Input or output coordinates may be short or zero; no uniform physical top of six is assumed here. Use of any six-limb kernel requires separate proofs of its operand tops, modulus and Montgomery context, expansion, aliasing and bounds, as well as coverage of short-top fallback paths.

The original QEMU fixture supplies only predetermined public scalars and public keys under the ordinary group/key constructor. Seventeen cases cover both scalars zero, individual zero scalars, genuine cancellation to infinity, a cancellation to G, each native window boundary in both orders, and four full-width deterministic pairs. On both CPU profiles every finite result passes the native on-curve check and both affine coordinates match an independent host P-384 computation. Both infinity cases reject affine conversion. These concrete checks additionally exercise the lower arithmetic. [Public fixture](public.c) · [Expected results](mulvectors.py)

## Replay

Use the pinned ELF, Python with the repository’s Triton and cryptography dependencies, AArch64-capable clang and LLD, QEMU user mode, and the native-module HOL Light build at revision `096417cac706ff0818f739bbc19f2ed499e43283`. Activate its OCaml environment and choose a writable, executable `TMPDIR` with room for the linked client fixture. The checker verifies the pinned 2,201-file HOL Light source inventory and requires five semantic instruction substitutions to falsify their respective machine checks.

```sh
ulimit -s unlimited
python3 -B proof/client-p384-point-mul/check.py /path/to/nitro-client \
    --hol /path/to/hol-light --clang /path/to/clang \
    --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 \
    > /tmp/p384-point-mul.json
cmp /tmp/p384-point-mul.json proof/client-p384-point-mul/evidence.json
```
