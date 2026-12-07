# Auxiliary observations in the weighted V2 application bound

`scored_application::application` uses the real and ideal orientations of the
original packet roster and the actual auxiliary-scored driver. The authorized
terminal test receives the full typed history, including auxiliary observations and
environment deliveries. Host action selection uses the public view only. The
weighted middle rates and packet fee all use the same
driver, initial state and augmented machine fuel. An auxiliary Local step consumes
machine fuel and leaves the projected packet state, original packet-step count and
environment-private delivery unchanged.
[Scored driver](../padded-auxiliary-scored-driver/scored.rs) · [Application theorem](scored_application.rs)

For each positive-weight attached roster row, `covered` requires an exact start on
that row's oriented channels and the same policy, fixed host tape and terminal test
as the scored setup. `follow` runs the actual machine commands under the selected
action until the first complete typed row is appended. `reached` checks the consumed
fuel, successor cursor, complete appended row and packet journal projection. A
packet operation may hold its action over internal steps while the history stays
unchanged. An explicit pending reply qualifies when the machine records the
corresponding typed row, with the signal, reply and delivery preserved. An operation
that never appends a row cannot qualify as a completed outer cut, even when the
internal machine consumes fuel. The table's `Unavailable` fallback is excluded
from covered executions. A native adapter must align stopping and any observable
pending or unavailable response with the corresponding machine event. In particular,
an outer depth limit may stop a covered run only at a machine stop or exhausted
augmented fuel. At a packet boundary the ordinary observer must select the same
packet action and signal as the auxiliary-aware host. An observer that cannot
recover a host decision based on auxiliary data needs a native correspondence or
an observer refinement.
[Scored cut coverage](scored_application.rs)

The checked roster join also needs balanced kernel attachment and conditional
tables that repeat the canonical scored transition. The exterior bound additionally
needs both branch certificates, their separate reserves, positive roster mass and
precision, and the scored fee qualification on the augmented experiment. It bounds
both signs of the exterior advantage; the two arms may use different weights and
ticket widths. Native event/authority correspondence, held-operation and pending
row realizability at every supported cut, and concrete instantiation of the exterior
branch certificates remain premises of an application to a deployment.
[Weighted roster rate](../padded-packet-roster-bridge/packet_rate.rs) · [Branch certificates](../padded-branch-reply-envelope/branch.rs)

Replay with `python3 -B check.py BOUNDARY_EXPORT_DIR ROSTER_EXPORT_DIR` and
the toolchain named in `evidence.json`. The checker authenticates the imported
exports and qualified predecessor sources, uses two Verus threads, and rejects a
premature-stop mutation and an ideal-orientation mutation.

[Checker](check.py) · [Verification receipt](evidence.json)
