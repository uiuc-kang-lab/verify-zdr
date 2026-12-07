# Exact risk decisions from integer probability brackets

The [residual planner](../padded-v2-residual-sampling/plan.py) can compare
large finite-population probabilities without first materializing the
binomial ratio. This article verifies the arithmetic it uses.

For a positive scale, integer division rounds each lower product down.
Adding the scale minus one before division rounds the upper product up.
The power theorem preserves this enclosure through the planner's
accumulator and repeated squaring, taking exponent bits from low to high.

The remaining passing fraction decreases with every distinct draw. The
last factor in a block gives the lower base and the first gives the
upper base. The verified segment endpoints partition the original factor
sequence without gaps. Multiplying the outward-rounded block intervals
in their original order encloses the entire falling-factorial ratio.
By the residual complement identity, choosing either factor count gives
the same probability.

An upper bound at or below the requested exact risk certifies acceptance.
A lower bound strictly above it certifies rejection. An inconclusive
bracket calls for the original exact comparison. That comparison accepts
equality. The proof assumes only a positive integer scale. Precision and
segment selection affect how often exact fallback is needed.

The checker pins the planner source reviewed against the Verus model and
checks the formal arithmetic with `--no-cheating --compile`. The negative
control replaces the upper ceiling with a floor and must fail verification.

```sh
python proof/padded-v2-residual-probability-brackets/check.py
```
