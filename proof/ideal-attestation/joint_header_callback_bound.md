# An application guessing bound for public headers and private callbacks

`joint_bound::application` bounds a finite observer's guesses about the deployed and ideal application. Both arms use the same observer, weighted setup law, game sampler and number of fair bits per round. One arm couples the deployed world to the real oracle and the other couples the ideal functionality to the dummy oracle. Each coupling can choose its own mask from the past raw bits.

Each arm's upper bound starts at zero. At each round it equals the previous upper bound times the number of fresh coin blocks, plus two charges on the same live prefixes.

- **Public.** On a listed visible key, a committed header suffix pays the calibrated upper bound on header misses and the exact residual public differences. Each unlisted key pays its actual public first differences. The plan accepts a certified discrepancy bound or derives one from partial coverage of the actual public chunk histogram, the reference histogram and the actual total weight. The private trace and hidden setup do not select the public offer.
- **Private.** When public observations still agree, the plan counts left withholding, right withholding, a concrete loader collision, disagreement between differently qualified inputs, and other addressed private differences. These five disjoint classes cover the full ordered private reply lists. A round with matching surrounding replies and comparable qualified inputs can select the exact unilateral missing-callback count. A simultaneous public and private difference contributes once to the public charge.

The verifier proves that the private charge equals the entire private increment from the prior public-header experiment. Thus the public calculation uses only its public component, including its own unlisted-key fallback. A stopped prefix and a prefix that has already diverged incur zero new charge. Multiplication by the fresh block count accounts for unused randomness on those earlier paths.

For setup weight `s`, width `w` and horizon `n`, the common denominator is `W = s × 2^(wn)`. If the two arm bounds are `L` and `R` and the common game advantage numerator is `ε`, the application acceptance gap is at most `(L + ε + R) / W`. A fair-bit guess in either direction succeeds with probability at most `1/2 + (L + ε + R) / (2W)`. The same oracle choice persists across all rounds.

## Finite replay

A three-round example enumerates 49,152 weighted tickets for each arm. It starts each sampled header with two common zero bytes already accepted, then calls the ordinary response writer and commitment code for the next one or two bytes. It combines those writes with addressed private replies, a host signal computed from earlier private feedback, early stops, partial histogram coverage, unlisted public keys, and a final unilateral-availability round. The callback records and colliding digest in this fixture belong to an explicitly finite toy model.

The deployed and ideal tests accepted 27,904 and 28,672 tickets, an observed gap of 768 tickets, or 1/64 of the finite law. The two game tests accepted 25,600 and 26,560. Exhaustive enumeration independently checked every first difference against the conditional recurrence. The arm bounds were 16,438 and 16,390, and the game gap was 960. The resulting application bound was 33,788 tickets. The checker also covers a zero-round horizon.

A deployment instance must provide the actual samplers, correspondence of observed header writes and private receipt witnesses, calibration or coverage on reached keys, and a game advantage in the same units. The finite example illustrates the theorem's accounting. Its numerical rates apply to its own toy setup.

Run with the pinned Verus toolchain from the repository root.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_joint_header_callback_bound.py --verus "$ZDR_VERUS"
```
