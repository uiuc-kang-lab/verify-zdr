# Directed bounds from two original stopped vote rosters

Each arm keeps its own original ordered occurrence roster and weights.
A qualified slot records a known true or false stopped ballot. An
unresolved slot admits either value. A compatible completion assigns one
ballot to every original slot and agrees with all qualified ballots.
Repeated occurrences and zero-weight rows remain in the roster.

For each arm the lower acceptance weight sums known true slots. The
upper weight adds all unresolved slots. Both use the total weight of
the original arm, including known false slots. Write the resulting rate
intervals as `[L₀,U₀]` and `[L₁,U₁]`. Their totals are independently
positive and may differ.

The directed gap, left rate minus right rate, lies in
`[L₀−U₁,U₀−L₁]`. Both endpoints are attainable under the stated
compatibility relation. Fill unresolved slots with false on the left
and true on the right for the lower endpoint. Exchange those fill
values for the upper endpoint. These are mathematical completions of
the supplied partial ballots. A deployment with additional constraints
on unresolved outcomes may attain a smaller interval. No row alignment,
coupling, or shared random tape is needed for this comparison.
[Original tally and tightness](intervals.rs)

On one host tape the reviewed real-to-reference-ideal and alternate-
to-installed allowances surround the directed middle interval. The
composition subtracts both allowances from its lower endpoint and
adds both to its upper endpoint, clipping to `[-1,1]`. The comparison
uses the same exact stopped ballot in each adjoining term and needs
independent qualification of both original rosters.
[Directed composition](intervals.rs)
· [Original adjoining allowances](../padded-v2-response-continuation/README.md)

The completed-rate bound separately expands the reference ideal and
alternate ballot intervals by their respective allowances and clips
both resulting probability intervals to `[0,1]`. Their directed
difference is intersected with the composed middle bound. Original
host-tape weights then average lower and upper endpoints separately.
This preserves cancellation across tapes when the direction is known.
A qualified scalar tape contributes its symmetric interval, and an
unsupported tape contributes `[-1,1]`.
[Probability clipping](completed.rs) · [Original roster and mixture](application.rs)

## Replay

Use the pinned Rust and Verus environment. Set `ZDR_VERUS` and
`ZDR_VERUS_TOOLS` to the selected verifier and its tools directory.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-middle-vote-intervals/check.py
```

The checker recompiles the arithmetic and the authenticated response
continuation bridge with one worker under strict mode. The mutation
controls drop unresolved weight, use the other arm's denominator,
drop the lower middle endpoint, select the wrong simulator endpoint,
and waive an unsupported tape. The receipt also pins and replays
the selected middle-vote calculator tests.
[Receipt](evidence.json)
