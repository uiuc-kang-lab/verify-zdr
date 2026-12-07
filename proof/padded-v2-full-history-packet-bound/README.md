# Full terminal history under every lawful adaptive policy

`full_history::terminal_history` proves that two closed original
deterministic transition tables finish with the same full typed journal for
any lawful policy and fixed tape. The common policy reads only the public
projection of the reached journal. The closure requires equality of the full
journal, including the private reply component. Every allowed action at a
related live pair must have a transition on each arm. Each transition debits
a positive amount of that arm's own remaining fuel. The two amounts may
differ. A pair of returns appends the original action and each full reply and
continues at related successors. Two licensed silent stops preserve the
reached journals and finish. Host Stop is immediate. Fuel exhaustion also
stops, and when only one arm is exhausted there can be no allowed live
action at a related cut. An omitted transition, an invalid debit, or a
return paired with silence cannot earn continuation credit.

`every_common_test` applies any common Boolean test to the equal terminal
journals and the same tape. `weighted_disagreement` bounds the original
weighted disagreement by the total weight of uncredited units. It preserves
each occurrence of repeated rows and their original multiplicities. A
credited positive-weight row supplies its own pair of closed original
tables, start positions, and exact match to both original scored ballots.
Rows outside closure may disagree and incur their full original weight.

The release replay uses protected identifiers for positions, replies, and
histories. The theorem uses their exact typed values. Applying it requires
qualified evidence connecting the signed original transitions to those
values, including the private fields read by the scorer, both original
fuel debits, the exact public action registry, and any silent-stop license.
The evidence must also bind the same tape and original weighted population.

```bash
python3.11 -B proof/padded-v2-full-history-packet-bound/check.py
```
