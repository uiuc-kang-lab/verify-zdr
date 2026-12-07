# Record repeated authorized V2 pending samples

The repoll driver keeps the original physical receive and its work trace
in the native-scored slot. A repoll needs an outer `Auxiliary(Pending)`
for that exact action and request, plus a separate source grant. The
record must identify the same native request and entry sample and still
show a pending receive. Its sample can stay equal or advance. Equal
samples still require independently authorized observations, since
multiple observations may have the same clock tick.
[Repoll admission](repoll.rs) · [Physical pending adapter](../padded-native-pending-scored/README.md)

One `Local` step adds the exact typed pending event with no private
delivery and consumes one unit of total machine fuel. The frozen slot,
raw state, packet-step count and channel phases stay at the same cut.
The first-return scanner observes the new row in one step, and the
existing typed test scores the resulting journal. A stale or unavailable
repoll cannot make the slot progress. An outer stop still stops.
[Journal and stop proofs](repoll.rs)

A matching licensed return still uses the original physical receive
and its existing typed packet row. After a repoll it must report a native
return at or after the latest authorized pending sample. The saved sample
clears when the invocation slot clears. The native return sample and
return time remain checked inputs to the packet transition. A typed host
that observes the full native timing needs the corresponding typed
observation proof. [Return guard](repoll.rs)

Deployment needs a source that binds each grant to the actual native
invocation and reached public sample. Start with an empty slot and no
saved sample, or supply a previously reached licensed prefix with its
correct latest sample. Both weighted exterior laws and the worker fee
must use the same driver and fuel. Arbitrary work interleaved with the
physical receive needs a further correspondence.

Replay with the pinned toolchain and authenticated warm boundary and
roster exports from the native-scored predecessor.

```sh
python3.11 -B proof/padded-native-pending-repoll/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
