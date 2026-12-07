# Sampling the unclassified part of a fixed V2 population

The planner computes the smallest number of new, uniform draws without
replacement needed for one predeclared all-pass decision. Certified
units must have known identities and sound classifications for the exact
population and event being tested. A repeated row of weight four represents
four original units. Verifying its classification once can account for all
four units when that classification applies to each occurrence.

Let `N` be the total original unit count, `G` the certified passing
count, `B` the certified failing count, and `R = N − G − B`. For
charge budget `q`, the largest allowed failing count is `J = floor(qN)`.
If `B > J`, the budget is already violated. If `B + R ≤ J`, even
classifying every remaining unit as failing would fit the budget.
Otherwise an over-budget population must contain at least
`h = J + 1 − B` failures among the residual units.

The worst-case probability that all `n` new draws pass is
`C(R − h, n) / C(R, n)`. The equivalent ratio
`C(R − n, h) / C(R, h)` can be cheaper to evaluate. For a sample
to support a campaign decision, the roster, unit assignments, classifier,
sampling law, risk and stopping rule must be fixed before drawing.
Approval must require every scheduled draw in every covered stratum to
pass. If any stratum exceeds its budget, joint approval implies all
draws in that stratum passed. The same risk ceiling therefore applies
to false joint approval without assuming independence across strata.
[Finite sampling theorem](../padded-v2-zero-miss-budget/README.md)

For example, suppose 60,000 of 65,536 units are already certified passing
and none are certified failing. For `q = 1/65536`, two residual failures
would violate the budget. At 1% risk the minimum is **4,982 draws from
the remaining 5,536 units**. With no prior classifications the same
population and budget require 58,982 draws. These counts are illustrative.

```sh
python3 -B proof/padded-v2-residual-sampling/plan.py \
  --population 65536 --certified-good 60000 --certified-bad 0 \
  --charge-budget 1/65536 --false-approval-risk 1/100
```

The output gives the exact all-pass probabilities at the chosen count
and its predecessor. Large ratios use a compact `binomial_ratio` object
whose numerator and denominator each encode `[N, k]` for `C(N,k)`.
The search uses integer lower and upper bounds on products and falls
back to exact comparison when the bounds straddle the threshold.
[Verified rounding and threshold comparisons](../padded-v2-residual-probability-brackets/README.md) ·
[Planner tests](test_plan.py) · [Residual proof and strict receipt](evidence.json)

In the signed release checker, the packet classifier ranges over the
original singleton roster on one host tape. A row is bad if at least one
lawful policy yields differing original terminal votes for the selected
test. A passing sample must rule this out for every lawful policy on
that row. Testing one convenient policy cannot establish a pass.
[Original packet theorem](../padded-v2-policy-disagreement-envelope/README.md) ·
[Signed release integration](../padded-v2-serial-release-bound/README.md)
