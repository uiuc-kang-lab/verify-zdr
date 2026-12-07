# Timing credit on original exterior coupling occurrences

The selected timing assignment qualifies each arm's original ordered
outcome occurrence. An edge can retain its continuation only when
both of its original indices have certified timing. Equal reply values
may occur at different indices. Each index retains its own qualification
and weight. The timing adapter erases the continuation of an
unqualified edge and preserves both endpoint indices and the weight.
[Occurrence filter](../padded-v2-serial-release-bound/branch_timing_occurrences.py)
· [Signed timing column](../padded-v2-serial-release-bound/timing_audit.py)

The common branch width uses positive original integer scales for the
left column, right column, and joint table. At each occurrence index,
its original weight times its column scale equals the sum of all
incident original edge weights times the joint scale. This yields the
existing exact indexed transport on the normalized columns.
The proof preserves both original marginals for every column score
through the timing filter, including cases with duplicate values and
zero-weight rows.
[Normalized original coupling](coverage.rs)
· [Exact transport](../padded-v2-transport-columns/transport.rs)

The proof identifies the replayed reserve with the original joint
weight times the original child reserve, with the common joint scale
applied once. Every positive credit has two certified original
endpoints and a qualified child at the original next depth, regardless
of the order of the original node table. When the branch is evaluated
in depth order, the proof gives the existing reserve recurrence's
normality condition. The legacy branch
checker verifies the child against the matched complete reply,
original successor states, and full and public histories.
[Reserve semantics](coverage.rs)
· [Original branch checker](../padded-v2-serial-release-bound/branch_audit.py)
· [Branch recurrence](../padded-v2-branch-reserve-optimum/optimum.rs)

This proof uses the original ordered columns and the timing
certificates admitted by the selected release review. The external
clock observations and ordered-cut correspondence need their original
qualification.

## Replay

Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the pinned verifier and
tools directory.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-occurrence-timing-coupling/check.py
```

The checker strictly verifies the combined transport and reserve
articles with one worker. It rejects controls that credit a
one-sided certificate, drop original edge mass, or omit the joint
scale. The receipt also pins the runtime sources and replays the
occurrence timing tests. [Receipt](evidence.json)
