# Custody for a pending physical V2 receive

The physical invocation slot binds a freshly fed `Receive(k)` to the selected
ordinary input and environment signal, the original open raw lane and independently
published frame, and a licensed native stop row for the outstanding upstream
receive. The native row binds the session address, call ordinal, socket leg,
demand, entry sample and stop sample. The selected upstream ticket is the phase-4
response header or payload ticket of the fixed x86 profile. The row carries no
returned bytes. A missing native row or a mismatched or unlicensed row cannot
supply a pending observation.
[Admission](invocation.rs) · [Native observation](../padded-native-typed-stop-rows/project.py)

At the nominated cut, the pending driver records the exact native typed row in
one Local step, supplies no private delivery, and spends one unit of machine fuel.
It preserves the entire ordinary raw state and machine phases, including the
raw cursor, tape, frame bank and absent ordinary hold. Its stopped test reads
the typed journal. This slot is separate from the stored ordinary application
turn used to pace protected packet microsteps.
[Pending step](invocation.rs) · [Ordinary hold](../padded-raw-ordinary/ordinary.rs)

A licensed return must belong to the same address, call ordinal, demand and
entry sample, with a post-return sample at or after the pending stop. The return
must match the still-current selected ticket, frame and original model geometry.
It executes the original Receive transition, preserves the original signal
and returned byte slice, and clears the slot. A returned zero-byte read is EOF.
A full physical ticket still requires the separate logical Finish transition.
[Raw return](../padded-native-stop-successor/successor.rs) · [Logical Finish](../padded-raw-return-driver/driver.rs)

The proof covers a nominated pending-to-return pair. Deployment must provide
authenticated observer and session custody for both observations, the original
selection and frame, and the full successor correspondence at reached outer
cuts. The native conditional laws still require qualification, and the
checked archived pending case was derived from the retained fixture.

Replay with the pinned Verus toolchain and the authenticated boundary and roster
exports.

```sh
python3.11 -B proof/padded-native-pending-invocation/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
