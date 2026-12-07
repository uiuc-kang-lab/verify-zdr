# Weighted bound for the whole-session V2 driver

`session_application::application` applies the weighted exterior bound to the
state-dependent session driver, including its precise choice feed-forward and
optional held pacing. The application binds that driver to the actual typed
journal, host policy, tape, terminal test, initial state, and total machine
fuel. Both packet orientations and the qualified fee use that same experiment.
[Application theorem](session_application.rs) · [Session driver](../padded-session-typed-driver/session.rs)

The cut guide advances the actual machine until the first typed journal change,
including internal steps whose journal stays fixed. The checked cursor records
the exact consumed fuel and retained machine state. A cut can supply a reply
only when that first change appends exactly one complete row whose action
matches the outer policy's action. Environment deliveries come from that
original row. A malformed, absent or differently labelled first row fails
coverage. A covered stop requires the machine to have stopped or spent its
fuel, and the terminal test uses its actual journal. [Cut guide](session_application.rs)

Each arm requires an exactly oriented start on each positive-weight attached
roster row, balanced attachment, and conditional tickets that agree with the
guide across the reached path. The resulting normalized scores and reserves
bound both signs of the exterior acceptance gap using the exact session
worker fee, subject to fee qualification and the two branch certificates.
[Weighted endpoint](../padded-generic-scored-application/typed_application.rs)

A deployment must show the reached native cuts match this journal and the
supports, tickets and exterior certificates. In particular, a pacing observation
that precedes the requested packet's first journal reply needs its own matching
public boundary. An interruption before any reply also needs an observable stop
or response permitted by the adapter. The theorem cannot merge those cases
into a later packet result or assign the observation to a different outer action.

Replay with the qualified Verus toolchain and authenticated boundary and roster
exports.

```sh
python3.11 -B proof/padded-session-typed-application/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
