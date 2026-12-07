# Use the typed V2 host choice throughout the scored session

One scored machine driver serves the whole session. At every reached
fresh packet boundary, it installs the typed host's choice at the actual
raw public view and matching original environment signal. The next
machine step projects to the ordinary driver step for that choice and
consumes one machine unit. The original environment still supplies the
private input. An ineligible raw packet boundary stops the machine at
its current state. [Session boundary and reach proofs](session.rs) · [Per-cut observer override](../padded-typed-raw-choice/README.md)

An already-held turn keeps its stored input, signal and action. When the
driver resumes it, the projected raw step uses that stored decision.
An optional pacing policy at the held cut can request an authorized
typed observation or stop. The session delegates that step to the
existing held driver, which preserves the pending packet and the raw
projection when it records a licensed auxiliary reply. The same typed
scorer evaluates the final typed history in every case.
[Held behavior](session.rs) · [Paced observation proof](../padded-held-scored-observations/README.md)

The observer override takes its decision work from the host tape, the
authorized public typed view and the selected action. The fee theorem
uses this exact session driver, initial state and total machine fuel
under explicit worker qualification. Deployment still needs to qualify
the decision work, the original signal's availability to the host and
the native observation and stop cuts. In particular, an auxiliary reply
recorded during a held packet needs a corresponding application cut
before an outer transcript can group it as an independently observable
action. [Session worker fee](session.rs) · [Worker qualification](../padded-sensitive-worker-cost/README.md)

Replay with the pinned Verus toolchain and the warm boundary and roster
exports authenticated by the per-cut and held-driver receipts.

```sh
python3.11 -B proof/padded-session-typed-driver/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
