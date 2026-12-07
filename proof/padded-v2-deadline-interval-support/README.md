# Compact deadline support in the original V2 ticket law

[`partition_covers`](interval.rs) covers every original integer deadline in a declared contiguous range using half-open intervals. The exclusive upper endpoint can be `2^64`, which lets the range include the last clock value. A threshold at an interval’s lower endpoint belongs to that interval. A threshold at a shared endpoint belongs to the interval that starts there. [`definite_in_band`](interval.rs) transfers a definite original bracket answer across an interval whose interior contains neither bracket endpoint.

The interval stores a conservative reserve. For each actual authorized action in that interval, [`selected_credit`](interval.rs) uses that action’s own exact original optional-table columns, complete returned reply, successors and child history. Counts and child bounds must qualify for each concrete action. The concrete deadline stays in the original action label. The authorized host sees its original public history, and the terminal test and absence ballots use their original complete histories. Interval data supplies certificate arithmetic.

At a positive-reserve cut, the registry covers the exact deadline of every allowed action there. A missing or uncovered interval contributes zero credit, while the original action remains available. [`all_deadline_policies`](interval.rs) descends by depth to bound the original paired survivor volume for an arbitrary lawful policy and tape, using the minimum over bands without materializing the concrete actions. [`original_ballots`](interval.rs) transfers the result to both original independent ticket-tape ballots.

Using this theorem requires an exact deadline projection from original lawful actions, original two-sided conditional ticket laws and action-specific populated credit. Static bracket classification alone supplies no equality of complete timed replies, packet successors or later journal entries. A scope with other allowed actions needs their separate coverage or uses zero reserve here.

The [strict checker](check.py) replays the original bracket, optional ballot, and pairing source. The [receipt](evidence.json) records the controls for an incomplete partition, an internal threshold, and positive credit outside coverage.

```sh
source scripts/env.sh
python3 -B proof/padded-v2-deadline-interval-support/check.py
```
