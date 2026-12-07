# Check conditional branch credit on compact V2 rows

Each conditional row carries its original weight and optionally names a
supported continuation reserve. The checker sums the weighted
continuations in one pass and applies the stipulated integer expansion
factor. Each action must account for the full normalized width. A missing
continuation earns zero, including when the corresponding native
observation or successor remains unresolved. The runtime checker rejects
an invalid index, width mismatch, or count overflow.
[Compact credit evaluator](credits.rs)

Each positive credit needs correspondence to the complete actual reply
and supported successor in the proposed pairing. The checked row
refinement proves that the compact count gives a safe lower bound on
the original branch allowance. Given a validated compact count for
each allowed action at every supported cut and matched weighted
conditional marginals, the theorem supplies the normalized system
and branch certificate consumed by the weighted application result.
[Weighted marginals](../padded-checked-marginal-audit/README.md) ·
[Branch bound](../padded-branch-reply-envelope/README.md)

Deployment supplies the original conditional laws, correspondence for
supported native successors, and the allowed-action coverage.

Replay with the pinned verifier.

```sh
python3.11 -B proof/padded-compact-branch-certificate/check.py
```

The negative control drops the conditional expansion factor.
[Checker](check.py) · [Strict receipt](evidence.json)
