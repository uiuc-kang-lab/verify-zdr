# Normalize weighted V2 reply laws exactly

A conditional table can keep each complete outcome and its original integer
weight. Each deployment arm and its joint coupling may start with a
different total. To produce the uniform-ticket representation, use a positive
common width divisible by every stipulated original total. Multiply each
row weight by the integer factor for its own table. This retains every
duplicate, zero-weight row, full reply and actual successor with its
original probability. [Expansion and normalization](weights.rs)

The joint table must reproduce each original column's full distribution
before normalization. The proof checks their proportional weighted
expectations and preserves both marginal laws at every covered conditional
table. Equal denominators by themselves provide no guarantee about the
column probabilities. The resulting tables plug into the existing
envelope with the original supported-state relation and allowed actions.
They supply no distribution over host actions.

The branch credit can be computed directly on compact joint rows. Sum
each original row weight times its certified successor credit, then
multiply by that row population's expansion factor. The verifier proves
this gives the same count as the expanded representation. It also covers
zero credit for complete mismatches and unsupported successors through
the original branch rule. Deployment must still supply its actual
conditional laws, a valid pairing and its evidence for supported
successors. [Branch rule](../padded-branch-reply-envelope/README.md)

Replay with the pinned verifier.

```sh
python3.11 -B proof/padded-weighted-conditional-tickets/check.py
```

The controls reject ignoring a row's weight or allowing an incompatible
joint marginal. [Checker](check.py) · [Strict receipt](evidence.json)
