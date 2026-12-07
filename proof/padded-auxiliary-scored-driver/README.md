# Score authorized auxiliary cuts in the V2 packet machine

The scored machine takes its next typed action from the authorized host
view and the supplied host tape. An auxiliary request that the authority
accepts executes as one original machine `Local` command. Its full typed
journal records the public reply. The step preserves the projected raw
packet state, channel phases and packet-step count, with no environment
delivery. It consumes one unit of the scored machine's total fuel.
[Auxiliary transition](scored.rs) · [Typed observation authority](../padded-auxiliary-packet-cuts/README.md)

A selected packet action has to match the original ordinary observer's
current action and signal. The transition delegates the selected command
and its actual machine event to the original ordinary observer. Its
projection equals the original machine step on the same channels. The
wrapper retains the selected packet action across internal ordinary steps
and publishes the original addressed reply when the raw history appends
its row. An unexpected append cannot supply a substitute reply.
[Packet projection and journal](scored.rs) · [Original raw driver](../padded-raw-ordinary/ordinary.rs)

The scored vote evaluates the supplied test on the complete typed journal.
If the host stops after an auxiliary reply at a visible boundary, or
the total machine fuel is exhausted there, this is the actual machine
vote even when the raw observer would have continued. The packet fee
specialization uses the original roster and this exact driver with its
augmented fuel and explicit worker qualification. [Stopped ballot and fee](scored.rs) · [Worker fee](../padded-sensitive-worker-cost/README.md)

During the internal steps of a held packet action, the adapter follows
the original ordinary selection. A native clock, failure, or interruption
that the host can observe during that interval still needs a source
correspondence and an actual reached observation boundary. The ordinary
observer recomputes its own action from its original inputs. An enriched
view that drives a different raw action requires a matching observer or
a further refinement. Deployment laws, qualification of the augmented
tester cost, and the two exterior marginals remain separate inputs.

Replay with the pinned Verus environment and the authenticated boundary
and roster exports listed by the typed auxiliary cut proof.

```sh
python3.11 -B proof/padded-auxiliary-scored-driver/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
