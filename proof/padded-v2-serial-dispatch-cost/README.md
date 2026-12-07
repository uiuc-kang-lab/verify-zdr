# Constant-state dispatch for one enrolled V2 seat

The original common simulator's dispatch checks its own move sequence
to count launches and find prior marks, sends and returns.
`Slot` retains seven Boolean fields for the fixed stock seat at ordinal
zero. Its executable `choose` uses a fixed number of decisions and
`commit` updates at most one field. There is no allocation, log traversal
or dependence on log length in either operation. A corrupt return
passes the offered frame by reference. The dispatch does not traverse
or copy its bytes.

The cache represents the original own-move sequence with at most one
start and no move addressed to another seat. `original_dispatch`
proves equality to the original `common::ask` at each selected ordinary
action. Launch reserves the original corrupt-before-honest mark
precedence. A halt yields the original public move. A physically
selected or stopped cut appends no own move. A refusal spends a
request or response slot exactly like a positive send. The existing
order requires a spent request slot before a response, including when
the request was a refusal. A repeated corrupt return, wrong address,
missing registration and repeated send take the original public
fallback. `Offer::Other` represents every proposal the original
singleton dispatcher would ignore because it targets a foreign seat
or is outside its send and return proposal types. The adapter need
not materialize a foreign return's bytes.

`step` is the executable selection and update with an erased proof of
the same exact move and updated representation. `original_transition`
links the representation to the actual original candidate step,
including its own-move and attempt journals. Start with
`initial_representation` and apply the invariant once per selected
step. The caller supplies the original selected action and, where the
old dispatch would need it, the existing designator or emission
proposal. This proof prices the dispatch gate. The host policy,
public route, geometry, callbacks, actual sender and network behavior
retain their separate execution and cost obligations.

The original dispatch in isolation can propose a mark for ordinal one
after the sole seat has started. `choose` reports that exact move. A
single-seat prefix excludes committing it. The one-seat boundary and
the original selected-action correspondence are explicit premises.
Wire addresses retain their independent enrollment and ingress binding.

## Replay

Use the original response-risk proof's authenticated boundary and
roster exports and qualified Verus launcher and tools.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-serial-dispatch-cost/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The strict checker compiles the executable cache and checks mutations
to response order, response spending and mark precedence using one
worker. [Strict receipt](evidence.json)
