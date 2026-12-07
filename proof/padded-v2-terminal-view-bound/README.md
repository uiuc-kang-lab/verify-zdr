# One bound for all tests of the stopped V2 journal

Fix the two original optional-reply tables, the host policy, an initial
journal, the weighted sequence of initial states and host tapes, and a
finite ticket width and depth. Run each arm on its own state and journal.
For comparison, feed both arms the same word sequence. Each sequence has
its original marginal weight in each arm. A host stop leaves every unused
suffix in the count. The host policy takes the existing public projection.
The terminal journal retains each action and both columns of its reply,
including addressed private deliveries.

Count the word sequences on which the two terminal journals differ for
each setup, then multiply by that setup's original weight and sum. Call
the sum $B$. For positive total setup weight $W$, ticket width $n>0$
and depth $d$, **every Boolean test of the full journal and host tape**
has absolute acceptance-probability gap at most

\[
 B / (W n^d).
\]

A qualified upper bound on the sum can replace its exact value. The
charge and the two transition tables are fixed before the test is chosen.
Tables can produce different actions once the public histories diverge.
Duplicate setups and early stops keep their original weights. A comparison
by matching word indices can give a loose bound when different indices lead
to the same distributions. [Weighted application theorem](application.rs) ·
[Original stopped-tape factorization](views.rs)

An absent ticket terminates the original runner and calls its own scorer
on the successor and unchanged history. To apply the journal bound to
that runner, each arm's scorer must agree with the test on the unchanged
journal at every absent ticket it can actually reach from a positive-weight
setup. A returned empty read, a pending observation, and a return carrying
private data each append their typed round. The generic theorem also
supports a different authorized terminal view for absence when that is
the experiment's scoring rule. [Reached absences](absence.rs) ·
[Both original weighted scores](source.rs)

The checked example has a single ticket in each arm. Both hosts see the
same action and public reply and stop after one return. The private
delivery differs, so a full-journal test accepts one arm with probability
one and the other with probability zero. The mismatch count attains the
bound. [Private-delivery example](fixture.rs)

The release must still bind the optional tables to the two actual execution
laws, establish their width and the reached-absence premises, and bound the
weight of differing complete journals. For a V2 claim across environments,
the ideal rows must come from the same efficient simulator for a fixed
adversary throughout those environments. This theorem supplies the
all-test step once those qualifications hold. It uses the existing
observation interface.

For the selected serial packet experiment, replacing its terminal test
preserves the timed journal at each machine prefix. Its existing licensed
packet coverage can be reused when the new absence scorer reads the
reached journal. [Selected driver test substitution](../padded-v2-terminal-test-substitution/README.md)

When full distributions are available, the exact finite-view comparison
can cancel matching journal mass across different word sequences. It
also gives an upper bound from partial per-view counts.
[Exact terminal-view distance](../padded-v2-terminal-view-distance/README.md)

## Replay

With the pinned Verus launcher and distribution configured, run

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-terminal-view-bound/check.py
```

The checker authenticates the original stopped-run and public-host modules
and the exact optional-table construction from the silent-stop proof. It
runs the joined article on one verifier thread. [Strict receipt](evidence.json)
