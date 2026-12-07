# Transfer from a representative V2 release to the target real experiment

Let the reference gap be reference real acceptance minus reference
simulator acceptance. Let the simulator change be target simulator
acceptance minus reference simulator acceptance. The target gap is
the reference gap plus the change in real acceptance, minus the change
in simulator acceptance.

The target and reference real ballot rosters have their original
separate denominators. Their qualified acceptance intervals give the
directed real change. An independently reviewed scalar real allowance
can further restrict both signs. The reference real and gap intervals
also imply a reference simulator probability interval. Clip it to
`[0,1]` and intersect it with any directly qualified interval derived
from alternate ballots and the installed response allowance. Adding
the simulator change and clipping again gives a target simulator
interval.

The final result intersects the signed algebraic transfer with the
difference of the clipped target real and simulator intervals. A
separately qualified target scalar allowance can restrict both signs.
Each intersection contains the actual target real minus target
simulator score when its independent premises hold.
[Transfer theorem](transfer.rs) · [Original two-roster bound](../padded-v2-middle-vote-intervals/README.md)

The simulator change may be supplied as a directed interval. When the
two installed simulator laws admit a qualified common coupling, the
proof also provides a symmetric interval given by the original mass
outside the certified equal-ballot occurrences. The weighted
normalization uses the entire original common population. Its marginal
correspondence and certified ballot equality are independent premises.

The host-tape theorem averages both signed endpoints of the per-tape
bounds using the original target host weights. It also averages the
per-tape reference simulator and simulator change intervals. Those
averages support a whole-host transfer with the independently
qualified whole-host real ballots and original reference gap. The final
whole-host interval intersects both routes. An additional theorem
averages the result over the original private tape weights.
[Whole-host and private mixture](transfer.rs)

Deployment use requires the same scoped reference and target votes
throughout the comparison. The signed evidence supplies the original
weights, correspondence of the reference host law, and common simulator
qualification. The proof permits independent real arm rosters.

## Replay

Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the pinned verifier and tools
directory.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-representative-real-transfer/check.py
```

The checker uses one verifier worker, strict compilation, and four
semantic controls. It also pins and replays the representative real
intake and signed arithmetic tests. [Receipt](evidence.json)
