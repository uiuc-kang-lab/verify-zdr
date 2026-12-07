# All-action execution-kernel graph

Fix one original host tape and one arm, real or ideal. Pair the actual
deployment with its reviewed model using the original normalized initial
and conditional laws. The two projections must hold for every local
probe, and all positive successors remain in the original coupled
support. Each local state contains its full original execution record,
complete authorized host view, and stopped status.

The finite graph assigns each credited paired state a level and a reserve.
Positive common initial rows enter level zero. Each live node follows all
exact registered actions for its view. Every positive common successor
of every such action must be a registered node at the next level.
`every_reachable_registered` proves this for any common path, regardless of
which action a particular policy selects.

A graph can discard all credit for an initial law or action by supplying
an empty common table. Otherwise its common table is the exact marked
subdistribution of the original joint law, without renormalization. A
marked pair agrees on the complete authorized view and stop status.
Off-diagonal or otherwise uncredited outcomes retain their original
weights and follow arbitrary qualified kernels with exact marginals.
Preparing canonical exact-equal columns can use the separately
[checked finite overlap coupling](../padded-v2-execution-kernel-overlap/README.md).
Its complete outcome identities and corresponding graph states must be
bound to the original conditional laws at each history and action.

The local recurrence assigns the following credit.

- At the fuel boundary, use equality of the original terminal ballots.
- At an already stopped node with fuel remaining, use equality of the
  ballots at the stopped nodes.
- At a live node with fuel remaining, take the minimum of the actual
  Stop-ballot agreement and each allowed action's weighted sum of child
  reserves.

The original operational Stop latches and preserves each local record
and view through the rest of the horizon. For a single serialized ballot
field to witness both the fuel and Stop cases, the selected original
test must give the appropriate ballot on both records. This follows
when the test depends only on the same bound full history and latching
adds no observation.

On credited paths the same fixed tape and policy select the same action
on both sides. A chosen action is therefore covered by the all-action
minimum. The `graph_survivor` induction lower-bounds original terminal
ballot agreement by the sum of initial common weights times their node
reserves. It also uses the checked complete-path marginals to bound the
original deployed-to-modeled test gap by one minus this reserve. No
probability for host choices enters the bound.

`deployment_graph_gap` adds the independent real and ideal discrepancy
caps to the reviewed model gap and clips the result at one. The
[original-tape averaging theorem](../padded-v2-execution-law-transfer/README.md)
lifts the resulting per-tape bound to the common weighted tape law.
Physical deployment correspondence, complete action authority, full
views, and the original terminal test remain qualification premises.

The [strict replay receipt](evidence.json) pins the proof, its imported
original-law theorem, and the executable graph arithmetic and tests for
source identity. Set `ZDR_VERUS` to the qualified executable or launcher
and `ZDR_VERUS_TOOLS` to the qualified Verus distribution directory.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3 -B proof/padded-v2-execution-kernel-graph/check.py
```
