# Weighted loss at the first differing addressed read

The source and simulator follow the same adaptive host and environment for at most `n` activations. If their public read answers first differ, `locate` retains the source's cursor **before** that read, its queried worker ordinal, both answers and the activation index. A separate replay, `before`, uses only the source, schedule and row index. The proof shows that this replay recovers the cursor's phase and byte offset and that the original routing function returns the recorded source answer. The projected witness equals the one in the [weighted application bound](../padded-joint-schedule/BOUND.md). [Proof](loss.rs)

A bucket selects a worker ordinal and its phase at that read. Phases 0 through 4 denote offer, first and second handshake messages, request and response. A completed cursor has phase 5. An ordinal without a launched source cursor gets its own absent-cursor bucket. The read budget and the actual source and simulated answers remain in the witness, including zero-budget and missing-worker replies.

For any list of distinct buckets, the charged weight is the sum of the original product-row weights whose **first** mismatch falls in each listed bucket. Each such row belongs to exactly one bucket, even if a later discrepancy occurs on another worker. The remaining charge sums the mismatching rows outside the list. Rows with no mismatch contribute zero. The two charges add exactly to the original simulator loss for the bounded schedule.

For total row mass `M > 0` and target probability `p/d` with `d > 0`, let `C` be the sum for the listed buckets and `R` the remaining charge. The theorem characterizes meeting the target exactly: `d*C <= p*M` and `d*R <= p*M - d*C`. Proving zero loss in a phase removes its contribution. A numerical security claim still needs the weights of the selected source/simulator coupling, its marginal law and the other terms in the application bound.

To replay, run the checker with the same pinned boundary and roster exports used by the application bound.

```sh
python3 -B proof/padded-simulator-loss/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker runs the complete joined proof and applies three controls that report every reached cursor as the origin, omit the uncovered charge, or add an extra charge to every listed bucket. [Verification evidence](evidence.json)
