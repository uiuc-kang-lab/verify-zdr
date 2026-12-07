# Optimal continuation reserves in an optional-ticket branch

On the signed optional-ticket path, an eligible complete reply has exactly
one positive successor on each arm. The branch fixes the reached full and
public histories, so that reply can earn credit at only one eligible child
for that action. Different replies use disjoint portions of each original
marginal. These restrictions make unequal child reserves tractable.

At the branch ticket width, let `L[r]` and `R[r]` be the original left
and right weights returning the same complete reply `r`. Any coupling can
match at most `min(L[r], R[r])` tickets for that reply. Matching up to that
amount uses only tickets returning `r`. The prepared coupling attains
these bounds simultaneously for the eligible replies. Give a blocked
timing class, an absent reply, or a class without an eligible continuation
a reserve of zero. The largest possible action credit under these inputs is

```text
sum over eligible replies r of min(L[r], R[r]) × reserve(child[r]).
```

The proof allows every child to have a different nonnegative reserve.
The occurrence-indexed preparer preserves exact multiplicities. For a
compact competitor whose marginals aggregate identical successor and
reply values, the same bound applies on those grouped outcome keys.
[Reply-class bounds and simultaneous saturation](reserves.rs) ·
[Original coupling construction](../padded-v2-transport-cut/README.md)

At depth zero the checker assigns reserve one. At a covered nonterminal
node it takes the minimum across the complete authorized action set.
Missing coverage or an empty action set receives zero under this release
mode. Every action credit is monotone in the child reserves, so choosing
the local maximum at each node in increasing depth attains the largest
branch reserve available under the fixed eligibility, original marginal
tables and timing exclusions. This also maximizes the sum over roots with
their original nonnegative weights. [Finite branch optimum](../padded-v2-branch-reserve-optimum/README.md)

## Prepare a protected branch

Run `python3 -B proof/padded-v2-reply-reserves/prepare_branch.py request.json`
before the branch is committed and signed. The request has four fields.

- `branch` is the original projected compact branch. Every covered action
  supplies its original left and right conditional tables.
- `plans` is a list indexed by original branch node. Each covered action
  maps to an object with `eligible_children` (original child indices)
  and `blocked_replies` (complete-reply digests excluded by timing).
  Terminal and uncovered nodes use empty objects.
- `allowed_actions` maps each qualified public view to its exact list of
  legal action digests.
- `public_replies` maps complete replies to their authorized projections.

The program returns a replacement branch, per-action credits, node
reserves, proposed root reserves, their original weighted total and the
input digest. It checks every prepared action against the marginal
formula with the actual child reserves, then replays the whole prepared
graph using the ordinary branch checker. Its output is for protected
review. The signed release independently qualifies action authority,
timing exclusions, root authorization, deployment correspondence and
the actual selected branch. A different timing assignment may lower
the credit. Changes to an already committed coupling require fresh
qualification.

In the depth-two fixture the three children have reserves 3, 1 and 2.
The two allowed root actions can retain 7 and 6, giving a root reserve
of 6. A competing coupling with the same original marginals earns 4.
Excluding one fast reply for timing reduces the prepared root reserve
to 1. These are integer ticket counts for the fixture.
[Branch preparer](prepare_branch.py) · [Replay tests](test_prepare.py) ·
[Strict proof receipt](evidence.json)

To derive timing exclusions from the original occurrence samples before
preparing a branch, use the [timing-aware preparer](TIMING.md).
