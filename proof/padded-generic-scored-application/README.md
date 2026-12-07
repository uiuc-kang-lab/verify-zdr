# Weighted application endpoint for a typed scored driver

`typed_application::application` uses one actual machine driver, initial state,
and fuel budget for the weighted real and ideal packet scores and their fee.
The experiment supplies a typed journal on the driver's local state, a host
policy on the permitted public view, and a terminal test on the full typed
journal. Drivers with different internal states or observation rules can reuse
the theorem through those interfaces. [Application theorem](typed_application.rs)

At each positive-weight attached roster row, the start cursor must use the
correctly oriented packet channels, exact initial machine state and full fuel.
The row's right conditional tickets must agree with its guide on the reached
path. Each guide cut must run a positive number of actual machine steps and
debit exactly that fuel. The typed journal stays unchanged inside the cut and
appends exactly the selected action and complete reply at its end. The reply
includes any separate environment delivery. At the end of the outer trace,
the machine has stopped or spent its fuel, and its vote equals the supplied
test on the actual journal. These obligations allow a held action to span
internal steps and require a pending, failed or paced response to be recorded
if it appears as a separate outer round. If a packet choice is followed by a
pacing observation before its packet reply, a native adapter must account for
the observation at a permitted boundary and match the outer action that actually
produced it. A stop before any reply also needs a matching outer stop.
[Cut certificate](typed_application.rs)

The theorem derives exact normalized middle scores using the weighted roster
identity and certifies the selected driver with the existing worker fee. It
requires balanced attachments, both exterior branch certificates with their
separate reserves, positive precision and roster mass, and worker
qualification for that exact experiment. Its conclusion bounds both signs of
the exterior acceptance gap. A deployment instantiation must supply a typed
journal that corresponds to its authorized event sources and delivery rules,
the reached row correspondence, and the two branch certificates.
[Weighted rate](../padded-packet-roster-bridge/packet_rate.rs) · [Fee](../padded-sensitive-worker-cost/sensitive.rs) · [Exterior branches](../padded-branch-reply-envelope/branch.rs)

Replay with the qualified Verus toolchain and the authenticated boundary and
roster exports.

```sh
python3.11 -B proof/padded-generic-scored-application/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
