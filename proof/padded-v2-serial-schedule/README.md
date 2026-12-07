# Check serial admission at the V2 schedule boundary

The schedule starts with one enrolled address and one epoch. Each
licensed admission at that address receives the next ordinal and
retains the original operation in its token. The gate accepts a commit
only for that exact token. A pending operation blocks a second
admission. Repeated licensed views of a pending operation preserve the
same original token and leave the ledger untouched.
[Schedule and invariant](serial.rs)

At a paired cut, equal enrollment, gate mode, occupancy, and authorization
give the same admission decision. These are premises about the reached
gate states. If a denial or timing difference is visible, it still enters
the original comparison.

A committed success clears the pending slot and enables the next
admission. A committed failure, interruption or timeout records its
original token and outcome and irrevocably retires the gate. A hostile
stop preserves the exact completed rows and the unresolved token, if
one was admitted. Every later proposal leaves the stopped or retired
state unchanged. [Commit and stop proofs](serial.rs)

The token records an admission at the trusted schedule boundary. Its
fields describe the ledger available to the proof. External disclosure
still follows the existing authorization rules. A deployment needs to
show that its gate enforces this order and that its licensed native
observations correspond to the original operations and reached cuts.
Actual syscall entry, cancellation, timing and backend completion
remain source-evidence requirements.

Replay with the pinned Verus environment.

```sh
python3.11 -B proof/padded-v2-serial-schedule/check.py
```

[Checker](check.py) · [Verification receipt](evidence.json)
