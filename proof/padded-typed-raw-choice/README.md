# Feed a typed V2 host decision into the original raw observer

The typed host selects a packet action from its tape and the authorized
public view. The same view and tape give the same selection even when
the histories carry different private deliveries. At a ready raw cut,
the adapter binds this choice to the current raw public view and the
signal supplied by the original environment. A mismatched or absent
signal leaves the cursor in place. The application still has to show
that the chosen signal was available to the typed host at selection.
[Choice and eligibility](feed.rs)

The wrapper supplies the selected action and the caller's work trace at
that exact pair of public view and signal. Every other pair follows the
original host observer. The original environment function, input and
signal, geometry, source platform and raw scorer are preserved. Once
the ordinary machine holds a turn, its stored input, signal and action
determine its command and transition even if the host override changes.
[Observer scope and held transition](feed.rs)

The per-cut proof uses the original `causal::follow` and `ordinary::driver`.
It preserves the actual reached cursor, fuel and appended row checks.
The scored driver also chooses this command at the cut, projects the
same original machine step and retains the typed scorer. Successful
completion still depends on the original action semantics and available
fuel. These claims apply to a single cut and the next scored step. A
whole-session driver must install each choice at the reached boundary
and qualify the actual typed decision work and augmented fuel.
[Raw cut and scored step](feed.rs) · [Original causal cut](../padded-causal-packet-guide/causal.rs)

Replay with the pinned Verus toolchain and the warm boundary and roster
exports authenticated by the scored driver receipt.

```sh
python3.11 -B proof/padded-typed-raw-choice/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
