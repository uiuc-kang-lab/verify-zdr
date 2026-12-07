# Whole-trace work of the integrated V2 serial controller

The checked wrappers call the original `Integrated::turn` and
`Integrated::notice` and return their original results with erased
trace witnesses. Each witness records the original application state
and typed prompt predecessor before and after the call. A reached turn
takes the actual next `common::step` using the installed program
lowered at that predecessor. Its next witness uses the returned typed
journal. A closed turn preserves fuel and state. The trace theorem
joins these exact witnesses under one fixed installation, source and
channel enrollment.
[Run witnesses and accounting](run_cost.rs)
· [Original integrated controller](../padded-v2-reserved-serial-controller/README.md)

Every fresh original consultation makes one host call. A held action
uses its existing choice, and a closed turn makes no host call. The
proof sums the original availability decrease at every reached
transition, including when the typed journal has changed. Fresh calls
are bounded by the original cut count and by the difference in
available original consultations. Each selected ordinary action makes
one route call. A physical receive or finish skips routing and may
write a raw public descriptor. Each retained request and response
selection is charged to its actual branch. The proof counts original
own moves and enabled send attempts from the original journals.

Every reached cut consumes one reserved fuel unit. A write uses one
existing descriptor slot. The raw prefix length plus remaining fuel
fits the same initialized descriptor capacity at every recorded
boundary. The notice latch retains at most one enrolled prompt notice
and extends only the typed journal. Each notice check, including a
duplicate or foreign one, still incurs its separately counted check.
A runner that exits on its first closed result makes at most one
closed check. The general theorem counts each closed call that actually
occurred.

For nonnegative integer prices in a common source-level unit, the bound charges
the original fuel for the per-cut allowance and separately charges
the exact closed and notice-check counts. It charges fresh host calls
through the original availability bound and at most one retained
notice for a fresh latch. The per-cut allowance uses the larger of
the mutually exclusive request and response prices. Exact trace
counts support a smaller allowance when known.

The proof counts invocations and logical journal operations.
Callback execution, route and fallback computation, initialization,
retained backing bytes, crypto, and native I/O need independent
prices or bounds. The original caller supplies authenticated notice
ordering, lawful stops, and matching selected actions and observations.
The work witnesses are erased and the wrapper uses the original
public observation surface.

## Replay

Use the authenticated boundary and roster exports and pinned Verus
toolchain of the integrated controller.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-integrated-run-cost/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker authenticates the original source and strengthens the
router and storage contracts in the staged graph with erased
specifications. It rechecks the original executable bodies under
those contracts. The controls omit fresh host work, credit a
discarded notice, and omit a reserved history write.
[Receipt](evidence.json)
