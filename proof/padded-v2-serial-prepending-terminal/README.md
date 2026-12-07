# Check a V2 serial failure before the first pending observation

A protected terminal receipt identifies the selected fresh
`Packet(Receive)` and the committed callback failure, interruption or
timeout. The original observer supplies the private input and signal.
Admission checks that signal, the enrolled address, the native request
and its ordinal, and the actual raw lane, demand and frame prefix.
The trusted source supplies
evidence that the original callback was admitted and that the terminal
outcome committed. [Receipt and original selection](prepending_terminal.rs)

For a source-qualified silent outcome, one internal `Local` step records
the original admission and terminal commit in the protected ledger and
retires the gate. The raw state, timed journal, channel phases and ballot
stay at the exact reached cut. This step emits no pending notice, return
row or timing metadata. Subsequent execution stops.
[Silent terminal step](prepending_terminal.rs)

An independently observable failure remains unresolved. A supplied
terminal receipt at a fresh cut blocks direct success when the terminal
receipt is invalid or observable. The coverage guard rejects that cut,
even when a competing source would authorize a direct return. A weighted
application must leave these rows uncovered or model the authorized
observable result. Passing the guard is only one premise. A silent
terminal latch can still lack the first append expected by the existing
cut guide. It needs a qualified stopping-law correspondence or must
retain its original uncovered weight.
[Unresolved cuts](prepending_terminal.rs) · [Original-weight allowance](../padded-partial-packet-realization/README.md)

Other cases use the existing direct driver. The source must justify the
terminal outcome and its visibility from the actual native experiment.
The protected ledger records callback admission, and any claim about
kernel entry or cancellation requires separate evidence. The weighted
application must use the augmented driver, actual journal and fuel.
[Direct receive](../padded-v2-serial-direct-receive/README.md)

Replay with the pinned Verus environment and authenticated warm exports
from the direct receive receipt.

```sh
python3.11 -B proof/padded-v2-serial-prepending-terminal/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
