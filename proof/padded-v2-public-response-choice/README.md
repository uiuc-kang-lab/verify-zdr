# An installed public actuator at the V2 padded response cut

The selected response decision has two parts. The original route must
select the reached honest response seat and presented request frame.
Then the protected source checks its enrolled address, exact presented
frame, retained request, queue custody and a valid prepared result. The
source's original move is the addressed response move with its enable
bit set exactly when these checks produce a response record.
[`original_move`](response_choice.rs)

This enable bit concerns preparation of a wire record. The ordinary
encoder can put producer rejection, cancellation or failure into a
valid padded response record after an admitted invocation. The
actuator receives none of those outcomes, the prepared record, or the
private client's later completion event. It uses the existing public
route and one installed prediction rule over the seed, reached public
history and signal, selected action, and its own preceding moves.
[Protected preparation](../padded-interleaved-application/interleaved.rs) ·
[Original response encoding](../../tee/boundary/src/composition.rs)

`pick` provides one constant-work executable prediction rule for an
already routed address. It compares one word to an installed threshold.
The threshold can select all words, no words, or an integer prefix.
`threshold` gives its rule in the proof. `installed` fixes the route
and rule per adversary before the environment is supplied, and keeps
the base program's seed law. Other routes retain the base decision,
including a separately installed request gate. The original dispatch
guards retain honest registration, request-before-response ordering,
one-shot response selection, stop and launch behavior.
[Installed common program](../padded-raw-common-simulator/README.md)

At a qualified original reached cut, `response_cut` identifies the
actuator's own move and exact attempt journal. A negative prediction
records the move without a positive wire attempt. If the prediction
agrees with the original protected choice, the original alternate
packet state and the simulator's next application state agree. This
uses the original enrolled stock-frame sender and preserves the
protected delivery state. A differing prediction is the exact
original first control discrepancy at that cut, with the original
fuel, address and source transition. The whole-run comparison keeps
the established first-discrepancy charge, including other control or
source differences. [Original fixed sender](../padded-online-ideal-publication/README.md)

`opposite_preparations` proves the requirement on any two actual
selected response cuts with equal authorized decision input and the same
seed. If both source moves have the same address and opposite enable
bits, one common actuator necessarily differs from at least one source
move. The theorem is conditional on such cuts. It gives neither their
frequency nor a deployment lower bound. A cross-environment positive
result needs qualified, bounded response prediction error for the same
installed rule and the original timing, access, transfer and scheduling
laws. Published prefixes and later receipts cannot retrospectively
supply the predecision input.

## Replay

Use authenticated boundary and roster exports from the original causal
prompt request check and its qualified Rust toolchain and Verus launcher.
Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to their pinned locations.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-public-response-choice/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The replay uses one verifier worker and checks two semantic mutations.
[Strict receipt](evidence.json)
