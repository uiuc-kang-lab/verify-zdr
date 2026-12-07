# Authorized environment signal before the host choice

The original raw experiment lets the environment prepare a private input and
its authorized signal before the host chooses an action. An envelope
controller can represent these as two cuts. The first cut forwards the
actual signal. The next policy call derives the preceding completed host
history and the current signal from the reached typed view. It invokes the
same original host with those arguments and its original tape. The prepared
input stays available to the execution step and has no field in the host
view. No additional notice is inferred from it. [Cut and policy](signal.rs)

At a completed command the projection recovers the exact original signal,
action, public reply and environment-only reply. The same-run theorem checks
the original and staged executions on each tape. They reach the same state
and completed history, including when the host stops after a signal or the
environment terminates before invoking the host. The internal end indicator
only stops the coordinator. It never invokes the original host. The result
gives equality for tests of the projected original state and history under
any joint law of the original tape. An empty tape performs no consultations.

The raw proof supplies the concrete driver step and its selected signal.
Deployment must identify the real signal cut and give the conditional
signal and command-reply tables with their original probabilities. If those
stages differ across experiments, the existing envelope includes the
first differing reply. [Conditional comparison](../padded-common-host-envelope/README.md)

Replay with the pinned Rust and Verus toolchain.

```sh
python3.11 -B proof/padded-environment-signal-cut/check.py
```

The mutation control rejects bypassing the original host choice after a signal.
[Checker](check.py) · [Strict receipt](evidence.json)
