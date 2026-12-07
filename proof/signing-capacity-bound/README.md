# Capacity and unfinished executions in the adaptive receipt bound

A stopped monitor can hide a later successful verification. This proof charges its tape weight once, regardless of the number of discarded checks. It also keeps credit for an alarm observed before a capacity stop. The result applies to the adaptive receipt observer on the source population and to its comparison with an independent registry game. [Collector](capture.rs) · [Weighted proof](bound.rs)

## Actual observations

`signing_capture::collect` calls the verified incremental `drive` with unit fuel and forwards each reply to the same source. The private capture stores the stop reason, last admitted alarm, continuation feedback, and a proof-only view of the retained prefix. On overflow it keeps the alarm from just before the rejected insertion. Zero fuel yields a limit stop. The capture keeps no runtime copy of the prefix. The monitor uses its existing fixed buffers for enrolled keys and prior signing inputs. [Monitor and event definition](../incremental-signing-monitor/README.md)

Each weighted law row supplies its complete ordered registry observations and an optional capture. The checked decision compares the retained prefix with that row. It assigns exactly one class.

| Class | Evidence |
| --- | --- |
| Alarm | The capture witnessed an alarm on a matching prefix. The registry flag remains set on the full tape. |
| Clear | The source returned EOF, the retained observations equal the entire row, and the flag was clear. |
| Unknown | Evidence is absent or inconsistent, the run stopped at capacity or fuel without a witnessed alarm, or EOF covers only a proper prefix. |

For an observed deployment the EOF evidence must describe the same run through its actual end. A read that currently returns no event, or a shorter recorded transcript, establishes only the matching prefix. Relating those records and their occurrence weights to the selected deployment law requires external evidence. The collector receives no future events.

## Weights and denominators

Write `A`, `C` and `U` for witnessed-alarm, clear and unknown mass. `L` is the actual alarm mass among unknown tapes. The partition proves `A+C+U = total`, `L ≤ U` and full registry alarm mass exactly `A+L`. An already witnessed alarm never also incurs an unknown charge. The conservative upper bound uses only `A+U`.

On source tapes, the exceptional mass and absolute real/ideal observer gap are each at most the original other-first-hit mass plus `A+U`. On an independent game law with total `V`, let `W` be the source total, `G=A+U` use game weights, and `O` be the source other-first-hit mass. The scaled loss bound is `O×V + G×W + Δ`, with the original discrepancy on ordered equality patterns. If only partial lower counts of source patterns are known, the existing certified overlap gives the alternative discrepancy ceiling `W×V − credit`. Both inequalities allow unequal totals, duplicate traces and zero weights. Probability normalization requires positive totals. [Existing pattern and overlap theorem](../signing-registry-pattern/README.md)

The result prices monitoring capacity and unfinished observations. Generating the chosen game law, connecting its keys, signatures and inputs to deployment, and bounding primitive loss remain separate obligations.

## Replay

From the repository root run

```sh
source scripts/env.sh
python3 -B proof/signing-capacity-bound/check.py > /tmp/signing-capacity-bound.json
cmp /tmp/signing-capacity-bound.json proof/signing-capacity-bound/evidence.json
```

The checker runs strict Verus with one worker, five targeted mutations, and an optimized erased Rust regression. The runtime fixture includes eight identical discarded verification events, an earlier witnessed alarm, fuel expiry, a truncated zero-weight EOF and a complete clear tape. Its source and game totals are four and seven. It checks the full pattern discrepancy and a partial overlap credit independently.
