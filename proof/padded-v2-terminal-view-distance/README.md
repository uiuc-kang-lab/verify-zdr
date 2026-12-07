# Exact distinguishing gap for finite stopped views

Fix the two stopped experiments before selecting a terminal test. Group
each arm's original weighted outcomes by the **complete terminal view**.
Include the host tape whenever the test receives it, and retain the
ordered public and private parts of the journal. Words used internally to
draw tickets remain internal.

Let the masses for view $v$ be $L_v$ and $R_v$, with positive arm totals
$L$ and $R$. The largest absolute difference in test acceptance rates is

$$
\frac{\sum_v \max(0, R L_v - L R_v)}{L R}.
$$

The test accepting exactly those views with $R L_v > L R_v$ attains this
gap. Its complement attains the opposite sign. This is a statement about
all Boolean tests on the original view. The finite maximizing test need
not meet a deployment's computational budget. With equal masses on two
views in each arm, swapping the order of their rows gives distance zero
even though comparison at the same index can charge every row.
[Distance and maximizing test](distance.rs)

The application proof derives each view's mass from the original stopped
tape tally and ties the resulting score to the original votes. Each arm
may have its own ticket width and depth. A duplicate-free support must
cover every reachable terminal view, including views reached at early
stops. For an absent ticket the selected projection must reproduce the
original absence scorer wherever it is reached. [Stopped application
theorem](application.rs) · [Original absence qualification](../padded-v2-terminal-view-bound/absence.rs)

For a common weighted law of host tapes visible to the terminal test,
the exact gap is the weighted mean of the conditional distances. One
test attains the mean by evaluating the maximizing event for the tape it
received. Repeated occurrences of a tape keep their original weights
and use the same event for that tape. The stopped-application result
also covers mixtures of hidden setups by grouping across them on the
actual observable view. [Visible host-tape mixture](mixture.rs)

For the equal-mass case, suppose each original arm has total mass $N$ and
only lower counts $l_v$ and $r_v$ have been established. Then every test's
absolute gap is at most

$$
1 - \frac{\sum_v \min(l_v,r_v)}{N}.
$$

Unknown rows keep their original mass. With complete certified counts
the expression gives the exact distance. Tests of a source-qualified
full journal require evidence that view identities preserve everything
the selected test can distinguish. The release checker computes this
upper bound for the selected host policy from the two independently
qualified packet journals. [Release replay](../padded-v2-serial-release-bound/README.md)

## Replay

Run the joined strict proof with the pinned Verus tools configured.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-terminal-view-distance/check.py
```

[Checker](check.py) · [Strict receipt](evidence.json)
