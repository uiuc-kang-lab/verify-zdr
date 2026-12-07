# Record authorized V2 auxiliary observations during a physical receive

While a physical receive is outstanding, the outer policy can select its
ordinary `Auxiliary(Observe(q))` action. The existing typed observation
authority must grant that request and return an `Observed` value. The
authority sees the authorized public view and the current auxiliary
state. An unavailable or incompatible grant stops the outstanding cut,
and an outer stop still stops. [Observation admission](active_aux.rs)

One `Local` step appends the exact typed action and public reply with
no private delivery. It consumes one unit of total machine fuel. The
original invocation, latest pending sample, raw state, held action,
packet-step count and channel phases stay at the reached cut. Erasing
the auxiliary row preserves the packet journal, and the existing typed
test scores the appended history. [Exact journal return](active_aux.rs)

Other actions use the original repoll driver. A later matching packet
action uses the frozen receive and rechecks the native return grant in
the current authority state. The verified lower bound on the native
return time still uses the same latest pending sample. The observation
does not add a new kind of public reply or permit another physical
invocation while this slot remains outstanding.
[Return delegation](active_aux.rs) · [Repoll driver](../padded-native-pending-repoll/README.md)

Application use needs an actual reached physical slot and an authorized
native observation at the cut where the outer action is selected. The
deployment laws and worker qualification must describe this exact driver
with its full typed journal and total fuel.

Replay with the pinned Verus toolchain and the authenticated warm
boundary and roster exports from the repoll receipt.

```sh
python3.11 -B proof/padded-native-pending-auxiliary/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
