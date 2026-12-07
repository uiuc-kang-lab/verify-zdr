# Record a licensed physical pending receive in the V2 scored journal

The adapter uses the typed session driver when the outer action matches
its ordinary or paced choice. An outer stop or action mismatch stops the
adapter. An explicit `Auxiliary(Pending)` uses a separate path. The typed
host must have selected the same original physical `Receive`, and a
source authority must supply the matching pending record. The invocation
checker validates the addressed lane, frame prefix and original
environment input and signal. [Adapter](native_scored.rs) · [Physical invocation](../padded-native-pending-invocation/README.md)

One `Local` step records exactly that authorized pending row in the
scored history. It consumes one unit of total machine fuel and preserves
the original raw state, channel phases and packet-step count. The row
has no private delivery, and erasing it preserves the packet journal.
The session stores the original receive and its work trace in a physical
slot. This transition works while the ordinary raw turn hold is empty.
[Pending first return](native_scored.rs)

An outer packet action can return the slot only with the same frozen
action and a second source authorization. The original receive checks
the matching native request, entry sample, return and lane geometry. It
supplies the exact next scored packet row with its original signal,
public reply and private fields. This clears the slot. The first-return
scanner sees that row as one actual cut. The return receipt's native
sample and after timestamps are validation inputs. The original packet
reply has its existing shape, so a timed observation of those fields
needs its own correspondence. A different command, a repeated
pending probe or an unavailable return stops with the outstanding call
intact. Interleaving other work while the slot is held needs an additional
correspondence. [Frozen receive return](native_scored.rs) · [First-return scanner](../padded-session-typed-application/README.md)

Application use needs independently licensed native entry and return
records for the same invocation, and an empty initial slot or a proved
earlier admission. Both exterior laws and the worker qualification must
use this exact driver and journal. The proof covers these two cuts and
the ordinary delegation step.

Replay with the pinned Verus toolchain and the warm boundary and roster
exports authenticated by the physical invocation and session receipts.

```sh
python3.11 -B proof/padded-native-pending-scored/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
