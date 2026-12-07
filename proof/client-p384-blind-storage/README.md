# Storage for P-384 coordinate blinding

After the selected ARM64 client accepts a nonzero field draw, a concrete sufficient storage condition makes all six arithmetic calls finish without allocating heap memory. Under that condition the point-blinding theorem yields the same represented group point and a cleared unit-Z flag. The six calls encode λ, multiply Z by λ, square λ into the scratch BIGNUM, multiply X by that square, form λ³ in scratch, and multiply Y by λ³. [Caller and group-point theorem](../client-p384-point-blind/README.md) · [Receipt](evidence.json)

## Sufficient state at arithmetic entry

- The selected field Montgomery context has the verified modulus, inverse word and six-word physical RR. X, Y, Z and λ contain canonical nonnegative field values in the representations required by the caller. Each coordinate, λ and the live blinding temporary has six writable words. The ordinary aliasing is exact; these five BIGNUMs, the field constants and the next two pool records have disjoint descriptors and limb buffers. Each call has a valid aligned native stack for its checked frame and numerical kernels. The wrapper proof uses the predecessor’s disjoint address layout and valid relocations preserving the checked offsets and alias decisions. The reducer includes both supported relative orders of output and scratch.
- The outer blinding frame and its two temporaries are already live. The context has neither a pending frame error nor a sticky get failure. The pool and context use counts agree. Let `u` be this positive count. At least two additional allocated descriptors exist, `u ≤ 2^32−3`, and `1 ≤ u mod 16 ≤ 14`. Both next descriptors are consequently in the current 16-record pool block. The first has twelve writable words. The second needs a valid descriptor and may have zero limb capacity.
- The index stack has at least two spare frame slots and positive active depth at most `0x3ffffffd`. The reserved limbs and indexes are valid, disjoint storage throughout the call sequence. These sufficient bounds deliberately describe only the within-block case.

The fast six-by-six route requests six output words and uses no nested BN_CTX. Short multiplication and squaring open up to two frames. A short square can borrow the second temporary without using its limb backing. For a product with positive nonzero input tops the temporary first needs the sum of input widths, then the reducer requires twelve temporary words and six output words. A zero-top product still goes through the reducer's twelve-word and six-word requests. The checker runs the actual positive-capacity branch of `bn_wexpand`, discharges the scratch and output requests of the linked word reducer, and checks that all physical-width combinations preserve the resources for the next call. Actual ordinary inputs can produce different normalized output widths across successive calls. [Resource paths](routes.py) · [Word reducer](../client-p384-mont-decode/README.md)

The original `BN_CTX_start/get/end` instructions are checked by Z3 and Bitwuzla for the three nonempty nesting schedules at every represented block offset. The proof allows arbitrary unrelated live frame indexes and allocated counts satisfying the bounds. It checks the exact borrowed descriptor, preserved limb pointers and capacities, balanced counts on return, and a write footprint confined to the active frame, authorized bookkeeping and two temporary descriptors. The previously proved arithmetic kernels supply their results under the reached physical layouts. [Pool proof](pool.py) · [Short products](../client-p384-mont-short/README.md) · [Six-word products](../client-p384-mont-product/README.md)

## What ordinary setup establishes

The group constructor supplies the field constants. It does not reserve storage in a future caller's separately created context. On two ARM CPU profiles the unmodified generator copy and a fresh caller pool gave X, Y, Z, the blinding temporary and the next product temporary capacities of **6, 6, 3, 0 and 0** words. These are valid ordinary objects. After explicit successful reservation in the fixture, all six linked operations completed for ten public inputs on each profile with the same backing addresses. The resulting coordinates matched independent arithmetic. The fixture uses public values and runs the arithmetic sequence directly.

A wNAF call can inherit different retained buffers from earlier operations. This article leaves establishment of the sufficient state by that full caller open. It makes no assertion about allocation failure rates, the distribution or runtime of the private draw, or process deployment. The state applies after acceptance of the draw. [Native fixture](public.c)

## Replay

Use the pinned client, Triton/Bitwuzla/Z3, Capstone, clang, lld and QEMU.

```sh
source scripts/env.sh
python -B proof/client-p384-blind-storage/check_storage.py "$CLIENT" \
  --solver "$Z3" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" \
  --tmpdir /dev/shm > /dev/shm/blind-storage.json
cmp /dev/shm/blind-storage.json proof/client-p384-blind-storage/evidence.json
```
