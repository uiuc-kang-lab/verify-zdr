# Pair replies without a search when the packet side is fixed

At any cut with equal ticket widths, pairing both original tables by index
preserves the two complete marginal laws. Every occurrence of a duplicate
reply or successor keeps its weight. The construction can be used throughout
an envelope, including cuts at which neither side is deterministic.

When the original packet table at a supported cut repeats one complete
successor-and-reply row, every valid pairing has the same continuation
credit. The verifier computes it by summing over the deployment table with
that fixed row. Each deployment row earns the certified reserve of its
successor pair if the complete observations agree and the pair qualifies.
Uncovered rows earn zero. Equality of the packet reply alone is insufficient
because different packet successors may have different reserves.
[Normalization and exact continuation sum](couple.rs)

For all supported state pairs and allowed actions, a one-sided sum covering
the current reserve therefore supplies the existing branch certificate for
the index pairing. No separate transport matching search is needed at these
deterministic packet cuts. The matched initial population, both conditional
tables and the actual complete deployment observations remain inputs.
[Original packet rows](../padded-deterministic-packet-tickets/README.md) ·
[Branch certificate](../padded-branch-reply-envelope/README.md)

Replay with the pinned toolchain.

```sh
python3.11 -B proof/padded-deterministic-reply-coupling/check.py
```

The control rejects replacing every right ticket with its first row.
[Checker](check.py) · [Strict receipt](evidence.json)
