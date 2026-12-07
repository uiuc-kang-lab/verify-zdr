# Record an authorized pending V2 invocation at a held cut

The pending cut records a distinct public `Pending` notice for the raw
action already held by the session. The pacing policy can request the
notice at a reached held cut. The driver checks that the ordinary raw
state has the same held action and a healthy raw turn. A separate source
permit must grant that request. The original raw input stays in the
held turn. [Driver and source permit](pending_cut.rs)

The proof checks one actual `Local` step. It debits one unit of total
machine fuel and appends exactly the typed pending action and reply at
the first journal change, with no private delivery. It preserves the
raw packet state, channel phases, raw step count and held turn. The
scorer sees the appended typed history. A fresh host policy cannot
create this notice, a hold alone supplies no permit, and a permit for
an unmatched hold cannot trigger the step.
[Pending cut proof](pending_cut.rs) · [Journal cut requirements](../padded-generic-scored-application/typed_application.rs)

This seam starts at a reached held boundary. Applying it to a native
session requires a source permit for an actual host-visible observation
of the outstanding invocation at that boundary. The source must bind its
permit to that invocation instance even when the same command repeats.
Raw internal progress, a lack of bytes or a socket deadline alone supplies
no such permit.
The outer schedule must select the pending action at a genuinely visible
cut. A preceding packet choice cannot be relabeled as a pending action
to meet the journal's first-append condition. Each deployment needs
the exact native input and observation correspondence and the qualified
driver and fuel on both exterior arms.
[Held pacing](../padded-held-scored-observations/README.md) · [Issued input accounting](../pending-packet-activations/README.md)

Replay with the pinned Verus toolchain and the warm boundary and roster
exports authenticated by the session driver receipt.

```sh
python3.11 -B proof/padded-explicit-pending-session/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
