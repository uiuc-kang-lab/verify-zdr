# Executable check of V2 weighted reply marginals

The verifier checks both projections of one proposed joint table against
the original conditional tables. A complete outcome has a dense integer
key. Repeated rows contribute their original weights. The implementation
accumulates each column in one pass, then cross-multiplies the per-key
counts by the opposite column totals. It performs no ticket expansion or
floating-point comparison. [Verified implementation](audit.rs)

A successful result proves the joint table has both original marginals
for every test of the encoded complete outcomes. The encoding must identify
the original successor and all reply fields in each arm. The caller owns
four equal-sized, zeroed workspaces within the two column comparisons. A
key outside its domain, a zero total or a total beyond unsigned 64-bit
range makes the check fail. Each cross product fits in 128 bits.
[Pointwise marginal theorem](../padded-pointwise-marginals/README.md)

This checks the shape and weights of a supplied deployment table. The
release must still justify that its input rows represent the deployed
conditional laws and authorized complete observations.

Replay with the pinned verifier.

```sh
python3.11 -B proof/padded-checked-marginal-audit/check.py
```

The control rejects accepting a mismatched normalized weight.
[Checker](check.py) · [Strict receipt](evidence.json)
