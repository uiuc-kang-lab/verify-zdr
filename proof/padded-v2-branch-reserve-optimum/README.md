# Optimal reserves for a fixed qualified branch graph

The article models the arithmetic of the [release branch audit](../padded-v2-serial-release-bound/branch_audit.py).
Nodes are ordered with their checked continuation children first. The
original legal action registry and each node's qualification mode remain
fixed. Each action uses the original normalization factor and an ordered
sequence of nonnegative weighted arcs. An arc earns weighted child credit
when the original continuation qualifies and its complete reply survives
the timing exclusion. The phase, successor, history and public projection
checks remain premises of the supplied legal pairing class.

The audited recurrence gives a depth-zero node one unit. Missing
authority, an unqualified selected action, or an empty action minimum
gives zero. A separately qualified selected host Stop keeps the full
remaining ticket volume. An original selected action is a singleton.
For the complete-action route the recurrence takes the minimum over all
certified legal actions. The minimum is below the credit for each action
in that registry.

Every action credit is monotone in its child reserves. If a feasible
chosen action maximizes credit among the legal alternatives at the
chosen child vector, then no feasible alternative graph assignment has
a greater reserve at that node or at a parent. The proof fixes the
same graph and legal action registry throughout. Pointwise dominance
of every effective child coefficient proves the stronger action
comparison for every nonnegative child vector. The original weighted
root aggregation is also monotone, and a missing or unauthorized root
gives zero. Each replayed reserve stays within the original full volume.

The readout holds the original arm totals, packet term and both uncovered
terms fixed on each tape. Increasing either retained root mass decreases
the exact five-term upper bound. This ordering survives clipping at one,
averaging with the original tape weights, and taking the maximum over the
original positive tape support. The proof also covers clipping after
averaging the raw bounds.

The checker pins the reviewed release source and verifies the Verus
arithmetic model. A release certificate must establish that its
pairings, effective child coefficients, timing exclusions, and local
optimality claims describe the original fixed graph. The theorem
optimizes the reserve computed by this certificate model. It makes
no claim that the resulting bound is the true application advantage.

```sh
python -B proof/padded-v2-branch-reserve-optimum/check.py
```
