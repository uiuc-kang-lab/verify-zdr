# External trial constructors and the V2 acceptance bound

A deployment or simulator can construct a whole trial from an integer rank, including the initial state, environment, host, final test and full tape. This theorem compares two such constructors on a finite uniform space. For ranks below the roster mass `M`, the reference constructors are the actual [weighted roster sampler](../padded-trial-sampler/README.md) on each side. The new bound admits differences from those constructors and charges each affected rank to its own side. A difference in initial state or tape is sufficient to incur this conservative charge even if the observable run agrees.

For each excess rank `M+i`, the theorem evaluates both actual trials and charges one exactly when their final test bits differ. Two failures can therefore have zero cost even when the trials terminate in different internal states. With `F` excess ranks, all `M+F` attempts count in both denominators. Let `D_r` and `D_i` be the successful-range constructor mismatch counts, and `B` the excess-rank test disagreement count. The acceptance-probability gap is at most

```text
[H/K + R + E + U + D_r + D_i + B] / (M + F).
```

Here `H/K` is the roster cryptographic cost in acceptance-count units. `R` counts the paired discrepancy between the deployment and early-receipt model. `E` counts the original real-arm weight reaching a fresh receipt after the last response byte and before the observer's end probe. `U` counts alternate-arm weight outside the selected port certificate. The original proof supplies these three joint-history terms. [Early-receipt application bound](../padded-exact-fill-bound/README.md) · [Constructor comparison and tail accounting](coupling.rs)

The common rank is a coupling used in the proof. For an actual system the proposed constructors must each generate that experiment's prescribed law, including the adversary, test and observations available to it. A shared proof rank grants neither participant additional inputs. Device behavior and scheduler probabilities still need independent justification. A numeric claim also needs bounds for the indicated counts and cryptographic cost.

Run `python3 -B proof/padded-rank-coupling/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS` in the qualified verifier environment. The controls omit real constructor error and count one orientation of tail disagreement. [Verification receipt](evidence.json)
