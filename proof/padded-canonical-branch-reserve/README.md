# Derive V2 branch reserves from the conditional tables

At a supported cut, group each allowed action's paired rows separately.
Sum the next-depth reserves of rows with equal complete replies and a
supported successor. The current reserve is the smallest such sum or the
full remaining tape volume if that volume is smaller. A terminal cut has
one empty tape. With no allowed next action the full volume remains. An
unsupported successor still contributes zero to its parent's sum.
[Reserve construction](reserve.rs)

The verifier constructs the original branch certificate from this recurrence
and proves that it dominates every certificate for the same paired tables
and support relation at every cut. The original application composition can
use it at each weighted root. The host still chooses any permitted action
from its permitted history. This construction optimizes the branch
certificate. It does not identify the exact worst distinguishing test.
[Branch bound](../padded-branch-reply-envelope/README.md)

A verified executable scan computes a node's minimum in one pass when the
tape volume and successor sums fit in unsigned 64-bit integers. Its
refinement checks that the supplied sums cover every allowed action and
that each supplied sum comes from an allowed action. Repeated sums are
harmless. The mathematical reserve and its certificate use unbounded
naturals. Neither construction supplies the deployment's conditional
probabilities, its original marginals, or treatment of unresolved
observations.

Replay with the pinned verifier.

```sh
python3.11 -B proof/padded-canonical-branch-reserve/check.py
```

The controls reject skipping a possible reserve and ignoring a smaller
action total. [Checker](check.py) · [Strict receipt](evidence.json)
