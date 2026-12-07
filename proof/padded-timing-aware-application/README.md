# Weighted V2 application bound for the timing-aware session

Both packet orientations use the same timing-aware driver, initialized
with an empty outstanding receive slot and no pending clock sample.
The typed test receives the complete authorized journal and the host
chooses its next action from the corresponding public view. The fee
prices this exact driver and total fuel. Equal permitted views and the
same host tape yield the same next action.
[Application theorem](timing_application.rs) · [Timing-aware driver](../padded-native-timing-aware-session/README.md)

The two exterior laws keep their original setup and conditional weights.
Covered attachments must identify exact journal cuts and actual packet
ballots. Each uncovered attachment can contribute either ballot, so
its full original weight enters its arm's allowance. The signed
application bound includes both allowances, the exterior losses and the
qualified packet price.
[Uncovered weight proof](../padded-partial-packet-realization/README.md) · [Exact pricing](../padded-v2-release-pricing/README.md)

Using the result for the selected release requires independent native
custody and timing authority, qualified real and ideal laws, and a
resource-qualified fee covering the full-view host and test work.

```sh
python3.11 -B proof/padded-timing-aware-application/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The replay authenticates both preceding strict proofs and their common
warmed exports. The mutation tries to use the real packet orientation
for ideal-cut coverage. [Verification receipt](evidence.json)
