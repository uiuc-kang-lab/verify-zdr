# Comparing stopped source and packet votes under partial reads

Each row pairs one stopped source experiment with an adaptive packet-driver run
on the same arm. The source observer may inspect every returned byte, change
workers, or stop. The packet driver chooses actions and votes on its actual final
state. The two arms may use different row types, populations and total weights.
[Source evaluator](../padded-raw-history/experiment.rs) · [Packet machine](../padded-interleaved-roster/machine.rs)

The source cut includes the complete typed history and whether the environment
stopped before consuming the next tick. The packet run supplies a decoder of
its own final state into that same cut type. Each row incurs at most one unit
of exterior loss, in this order.

1. The source witness or the packet cut is unavailable. An unsupported source
   run retains its supplied actual decision on that row. Even two unavailable
   cuts incur the charge.
2. Both cuts are available and differ. This comparison includes the order,
   physical fragments, ordinary application events, signals, private replies
   and stopping decision.
3. The cuts agree but the two final votes differ. This covers a discrepancy
   in the final scoring of an otherwise identical history.

For total arm weights A and B, let EL and ER be the respective weighted counts
of these charged rows. If the normalized gap between the two packet-driver
acceptance probabilities is at most ε, the normalized exterior gap is at
most ε + EL/A + ER/B, for positive A and B. The theorem works with integers:
a positive price denominator d and a middle fee on denominator dAB. No
conditioning on compatible witnesses or completed sessions is required.
[Per-row construction and weighted composition](exterior.rs)

Application requires that each arm's paired population reproduce its true
source and packet marginals, including the true vote supplied on an unsupported
source row. Relating the native implementation to the source executor and bounding
the weights of charged rows are separate obligations. The theorem accepts any
packet driver and cut decoder; it yields a useful deployment bound only with
justified middle security and exterior losses. In particular, a host may
deliberately supply bytes that differ from an honest frame.

Run the strict checker with the qualified repository toolchain.

```sh
python3 -B proof/padded-raw-exterior/check.py > /tmp/raw-exterior.json
```

The controls remove an unsupported source vote, a missing-witness charge,
and the right arm’s loss. [Checker](check.py) · [Verification receipt](evidence.json)
