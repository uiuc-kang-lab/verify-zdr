# A public reply mixture with imperfect component agreement

Fix one permitted public decision view and action. The real law in a hidden
case chooses its fast component with probability `p`. The public ideal
chooses fast with probability `m`. Let `df` and `ds` bound the differences
between the corresponding conditional laws for a common terminal test.
These differences can include correlations between a returned byte, its
time, a private delivery, and the successor used to generate later replies.
A uniform bound over tests follows if each component's total variation
distance is within the stated limit.

The following is a conservative upper bound on the absolute test gap.

```text
C(p,m) = |p − m| + min(p,m) df + min(1 − p,1 − m) ds
```

The first term charges draws on which the choice of component can differ.
Only the shared fast and shared slow probability masses pay their respective
component errors. A fast component absent in one arm contributes zero to
the shared fast charge. The same reasoning covers an absent slow component.
A silent return within a component retains its original probability and
its stop or continuation semantics. [Finite-law comparison](comparison.rs)

For a qualified range `l ≤ p ≤ h`, the worst certificate value for a fixed
`m` occurs at an endpoint. A public choice that minimizes this ceiling is

```text
m = (l (1 − df) + h (1 − ds)) / (2 − df − ds).
```

If both discrepancies are one, every choice has ceiling one. When they are
equal and below one, the formula gives the ordinary midpoint. This
optimizes the stated certificate; the exact distance between particular
finite laws can be smaller. [Public calibration proof](../padded-v2-calibrated-mixture/README.md)

## Evaluate a finite family

Run `python3 -B proof/padded-v2-approximate-mixture/evaluate.py FAMILY.json`.
The file identifies one public decision scope and supplies the two public
conditional laws and the original fast and slow population in each
hidden case. A minimal example has the following shape. Replace the
digest placeholders with lowercase 64-digit SHA-256 values.

```json
{
  "format": "fv-zdr/v2-finite-component-comparison/v1",
  "public_scope_sha256": "<scope digest>",
  "public_components": {
    "fast": [{"joint_outcome_sha256": "<first joint outcome>", "weight": 1}],
    "slow": [{"joint_outcome_sha256": "<second joint outcome>", "weight": 1}]
  },
  "original_cases": [
    {
      "fast": [{"joint_outcome_sha256": "<first joint outcome>", "weight": 3}],
      "slow": [{"joint_outcome_sha256": "<second joint outcome>", "weight": 1}]
    }
  ]
}
```

Each case and public component needs positive total weight. One component
of an original case may be empty. Repeated occurrences add their exact
original integer weights. The evaluator computes each component discrepancy
from normalized joint-outcome histograms, chooses one public mixing fraction
for all supplied cases, and checks its ceiling against the exact distance
on the supplied family. The exact distance sums the positive probability
excess on full joint outcomes. It is attained by the Boolean test selecting
these outcomes. If some successor or private fields are protected, the
lawful observer's gap can be smaller. [Finite-law event inequality](../../tee/boundary/src/receipt_public_law.rs)

For example, take a range of fast probabilities from 1/4 to 3/4, with
fast-component discrepancy at most 1/2 and exact slow-component agreement.
Choosing the public fast probability 7/12 gives a uniform ceiling of
11/24. The ordinary midpoint gives 1/2 under the same formula. The test
suite includes a finite family that attains the 11/24 ceiling and a case
where byte and successor marginals separately agree but their joint laws
have disjoint support. [Evaluator tests](test_evaluate.py)

Applying the certificate to V2 requires a complete hidden-case family
for the claimed scope and original, action-conditioned laws. Equal outcome
digests must refer to the same qualified full reply and corresponding
successor or terminal state, including the observation at a silent stop.
The public component laws, bounds, and mixing fraction must be available
using only information allowed by that decision. The evaluator reports the
input digest for review. Its arithmetic supplies no evidence of independent
selection or deployment correspondence. To compose retained agreement across
adaptive reads, the separate bridge checks a pairing with the original
ticket columns and continuation support at each credited cut. A single
histogram comparison alone does not establish that layout.
[Strict proof receipt](evidence.json) · [Adaptive ticket comparison](../padded-v2-adaptive-mixture/README.md)
