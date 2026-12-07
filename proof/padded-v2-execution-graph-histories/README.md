# V2 execution graph history reconstruction

`every_credited_path` reconstructs both full journals and the shared public
journal at every prefix of a positive matched path. Both evaluations of the
fixed finite test return the declared Boolean ballots at each prefix. Those
ballots can differ. An unknown evaluation earns no agreement.

A returned step appends the same selected action and the corresponding full
reply to each arm. Both replies must project to the same appended public reply.
A silent stop preserves all three journals and marks the child stopped. Every
incoming credited edge must reconstruct the same stored child. Credited edges
require positive matching keys in both original action laws, a live parent and
an action allowed by the parent’s public journal.

The typed initial full journals must separately project to the selected initial
public journal. Applying the theorem to the runtime audit also requires the
hash-named inputs to denote the typed original histories and laws and requires
the projection, policy and test to be those of the selected experiment. The
history checker verifies the digest recurrence and the declared finite-test
lookups under its supplied inputs.

Run `python3 proof/padded-v2-execution-graph-histories/check.py` with the selected
Verus toolchain. The receipt pins the runtime history checker and regressions,
replays the regressions and records the rejected proof mutations.
