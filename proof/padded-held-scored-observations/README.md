# Pace authorized observations while a V2 packet action is held

The adapter wraps the scored V2 driver at a cut where a packet action
is held. The pacing callback takes the host tape, the held action and
the authorized host view. Given the same inputs and the same broken
state flag, it makes the same pacing decision across different raw
states, private deliveries and packet-step counts. At an ordinary
visible boundary or when the callback resumes, both drivers select the
same machine command, perform the same machine step and use the same
vote. [Pacing decision and resume proof](held.rs) · [Scored driver](../padded-auxiliary-scored-driver/README.md)

The existing typed authority must accept an observation request before
the machine takes a `Local` step. That step consumes one unit of total
fuel and appends the typed public reply. It preserves the channel
phases, raw packet state and packet-step count. The held action and the
original command that would resume it are also preserved. A denied
request stops the machine without a local transition.
[Observation and authority proofs](held.rs)

A stop at the held cut leaves the local state at that cut and scores
the typed history. If the stop follows an accepted observation, the
machine scores the history including that reply. The same result holds
when the observation consumes the last available unit of fuel.
[Held stop proofs](held.rs)

The callback observes a later time or scheduling condition through an
authorized reply already present in the typed view. If resuming raw work
leaves the held action and public view unchanged, the pacing decision
stays the same. Application correspondence still needs to identify the
actual native operations and public cuts that support these decisions,
including any stop or newly available observation during raw progress.
The augmented fuel and this driver's worker qualification must be
instantiated for the selected session before applying the worker fee.

Replay with the warm boundary and roster exports authenticated by the
scored driver receipt and the same pinned Verus toolchain.

```sh
python3.11 -B proof/padded-held-scored-observations/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
