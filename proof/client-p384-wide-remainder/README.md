# P-384 order reduction for both modular products

The selected AArch64 ECDSA callback makes two `BN_mod_mul` calls. Once multiplication succeeds, both pass their exact nonnegative product `T` to `BN_div(NULL, output, T, order, ctx)`. For every input of zero through twelve 64-bit limbs, the successful linked division writes the canonical remainder `T mod n`. Here `n` is the secp384r1 group order read from this client. The proof includes the second call’s already-populated output. Its original metadata and magnitude are unavailable to the arithmetic interpreter until written. [Product construction and call sites](../client-p384-products/README.md) · [Selected scalar equation](../client-p384/SCALARS.md)

Together with the exact product and callback proofs, taking `w` as the value supplied by inversion, the two resulting scalars are `BE48(digest)·w mod n` and `r·w mod n`. Two additional integer queries establish the division input bounds for both products before applying the per-product postconditions, and identify both resulting residues. The callback passes them in generator and public-key positions respectively. The proof assumes nonnegative input factors with the widths established by the caller and a successful ordinary OpenSSL scratch/expansion environment. It establishes the wide reduction for arbitrary valid operand values within those widths.

## One quotient digit

Let `B = 2^64`. Each seven-limb window contains `W = h·B^6 + j·B^5 + k·B^4 + tail`, with `0 ≤ W < Bn`. The order has leading limbs `B−1, B−1, B−1`. If `h = B−1`, the linked code saturates its digit estimate at `B−1`. Otherwise, its word division yields `e = floor((hB+j)/(B−1))`, equal to `h` or `h+1`. The native refinement uses the next numerator and divisor limbs to retain or decrement that estimate. For the resulting digit `d`, the integer proof establishes `(d−1)n ≤ W < (d+1)n`.

The six-limb multiplication writes the full seven-limb product `dn`. Seven-word subtraction returns the borrow for `W < dn`. The code subtracts this borrow from the estimate, masks the order by its negation, adds the masked six words, and adds carry into the high word. The integer and modular-word checks establish that the corrected quotient is `floor(W/n)`, the new window is `W mod n`, and its seventh limb is zero. [Arithmetic and quotient inference](kernel.py) · [Native correction and buffer/cursor checks](driver.py)

The general `bn_div_words` proof follows the actual two 32-bit digit passes. The hardware `UDIV` divisor on reachable branches is `2^32−1`. The checker verifies a word decomposition for that instruction and rejoins both quotient halves using their Euclidean identities. Separate coverage queries enumerate all feasible branches of each half and of the subsequent estimate refinement. Each path obligation ranges over every operand satisfying that path. [Corrected AArch64 conditional-compare semantics](../client-p384-remainder/machine.py)

## Whole division

The linked zero-shift copy and any required padding set up `max(1, t−5)` windows for input top `t`. This includes the NEON copy path for the wider inputs. The estimator and driver use the same entry check at all 34 reached windows. It checks the frame pointer at SP+0x60, the denominator descriptor spilled at SP+0x30 and the divisor limb at SP+0x18. All seven estimator paths are replayed at each of the seven actual window offsets. Both word-division halves use the reached stack layout and return address. The caller discards the inner helper’s private scratch contents at the cut. The add/subtract helpers produce identical symbolic outputs at each offset and preserve the callee-saved state. Two negative controls independently perturb the denominator spill and frame pointer on the second window. At each reached window the proof also checks the actual numerator and quotient cursors, the unchanged lower digits, the stored quotient digit, the add-back and the transition to the next iteration or exit. A separate integer recurrence starts from the untouched upper prefix, adds the next original digit, and reconstructs `T = Qn + R` with `0 ≤ R < n`. The division sets the fixed-top remainder to six words and sign zero. The final copy and the parent’s canonical-top lemma establish the actual destination and successful return. [Native loop and caller ABI](driver.py) · [Build, controls and verification command](check_wide.py)

The modeled stack, object regions and limb arrays have distinct representative addresses and sufficient stable storage under the checked expansion requests. The proof uses ordinary contracts for context frames, allocation, order copying and zero-fill, plus the corrected parent’s seven-way canonical-top theorem. The product receipt supplies exact separate-source multiplication and the two real call sites. Its six-word multiply-by-one-word proof is replayed over this artifact. Symbol decoding, the bounded instruction interpreter and the pinned Z3 are in the checking base. Allocation internals, general-purpose division by other moduli, inversion, group operations and deployment evidence have their own obligations.

## Replay

With the parent toolchain and Capstone 5.0.6 installed, the following command checks both pinned parents, the selected ELF and the wide proof. The QEMU runner embeds the unchanged load segments of that ELF. It tests the real null-quotient ABI and also requests the explicit quotient independently on the same public inputs, comparing against integer `divmod`. The cases cover all input widths, values adjacent to order multiples, maximal words and public products. [Native harness](wide.c) · [Input generation](native_wide.py) · [Replay receipt](evidence.json)

```sh
source scripts/env.sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/client-p384-wide-remainder/check_wide.py /path/to/nitro-client \
  --solver "$(dirname "$ZDR_VERUS")/z3" --controls --vectors \
  --clang clang --lld ld.lld --qemu qemu-aarch64 --tmpdir /dev/shm
```
