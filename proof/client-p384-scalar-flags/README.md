# Both scalar bit-length paths in the ARM64 verifier

On the pinned client, `BN_num_bits` returns the exact bit length for either value of `BN_FLG_CONSTTIME` on a normalized P-384 scalar. This covers zero, each positive magnitude through 384 bits, and every valid nonnegative signed-32-bit capacity that holds its live limbs. The flag may differ on the two inputs to point multiplication.

For a fixed scalar and window, the ordinary and flagged calls return identical signed digit bytes and count. The formal join applies independently to the public-point scalar `u2` and generator scalar `u1`. Each returned sequence reconstructs its own scalar, indexes only the appropriate odd-multiple table, and occupies at most 385 bytes. The checker binds the actual caller's two slots and both calls to `BN_num_bits`, one for window selection at `0x3c9218` and one inside the recoder at `0x3b5888`. [Signed-digit theorem](../client-p384-wnaf/README.md) · [Two-scalar caller](../client-p384-point-mul/README.md)

## What the flag changes

| Flag and input | Original code and result |
| --- | --- |
| Clear, top zero | The function reads the descriptor and returns zero. |
| Clear, top positive | The existing six ordinary native cases read the highest active limb. Its significant width plus 64 times the count of lower limbs is the result. |
| Set, capacity zero | The function returns zero immediately. Valid storage implies the top count is zero. |
| Set, capacity positive | The function visits all allocated limbs, including spare capacity. For a nonzero input it adds 64 for each limb below the highest active limb, adds that highest limb's significant width once, and ignores the contents of subsequent limbs. For a zero input it returns zero after the scan. |

The original scan at `0x3a62e0` increments the zero-input accumulator by 64 per allocated limb in a 32-bit register. Its first wrap occurs after 67,108,864 iterations. The native one-step proof and Verus induction cover that wrap and all larger allowed capacities. A separate machine check instantiates the exact transition from `0xffffffc0` to zero. Runtime vectors use up to 128 allocated limbs.

## Checked interface

Both Z3 and Bitwuzla check native instructions for the original flag selection, the zero, lower, selected and spare limb transitions, the successor index and the result register. The proof checks the load address against the allocated capacity, prevents writes, and permits each spare limb to contain any 64-bit value. It relates the selected native width to each of the 64 possible mathematical bit-length intervals.

The strict Verus theorem `objects::native_recoder` imports the frozen `recoding::native_return` article, proves the flagged scan invariant for an arbitrary number of iterations, and derives the exact bit length from the scalar's highest limb. `objects::flags_agree` proves the two returned arrays and lengths agree even when the two capacities differ. The two tools meet at the stated scan invariant, native digit transitions and canonical little-endian representation.

Normalized BIGNUM layout, a stable descriptor, valid storage, the ordinary ABI, and successful allocation of the output array remain premises. The flagged branch reads all words through capacity, so those words must be readable and stable for that call. A zero with capacity zero can have a null data pointer. This removes the flag-clearance premise without requiring its producer to clear the flag. Elliptic-curve group arithmetic and deployment identity have separate obligations.

## Replay

```sh
source scripts/env.sh
python -B proof/client-p384-scalar-flags/check_flags.py "$CLIENT" --verus "$ZDR_VERUS" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" --check
```

The executable calls the original `BN_num_bits` and `bn_compute_wNAF` with each flag value on the same public BIGNUM. It compares the reported bit length, digit count and every signed byte to an independent reconstruction on both pinned CPU profiles. Inputs cover all 384 highest-bit positions, dirty spare limbs, empty and padded zeros, and the two archived reduced scalar values from each of six public verification fixtures. All model inputs, linked symbols, solvers, tools and receipts are pinned. [Evidence](evidence.json)
