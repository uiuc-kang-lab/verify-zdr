# The stock request controller uses its reached prompt journal

At a selected stock request cut, the wrapper takes the prior typed journal as its public input. Erasing the prompt events and the controller's recorded selections gives the original raw history, including its signal and observation rows. The per-session gate folds the typed journal. On the stock route, a pending or spent gate selects the public no-send move. Request emission after completion still follows the original registered one-shot rule. [Controller and typed projection](request.rs) · [Typed notice history](../padded-causal-prompt-history/README.md)

At a certified predecessor, the journal is the reached capture ending at the same original raw history. The checked reconstruction gives the public gate state of the trusted client slots at that cut. This discharges the prior stock-request proof's notice condition using the journal. The same accepted or rejected request move follows from the recorded completion and the original operand. The successor theorem identifies the resulting application state with the selected step of the original alternate packet machine. It also checks that recording the addressed selection spends the gate, keeps the raw projection at the send cut and matches the call appended by the original controller. [Reached-cut bridge](request.rs) · [Original request refinement](../padded-prompt-acceptance/application.rs)

The wrapper binds one evaluation to its reached predecessor. Deployment and the whole-run composition still have to feed that wrapper the original ordered raw records, trusted addressed completion and own selections, preserving the original routing, callback and channel premises. The notice supplies the bit at the decision. The private payload remains with the trusted client. [Native event source](../padded-native-v2-live-events/README.md)

Run with the pinned Verus environment and the fixture's Python dependencies.

```sh
python3.11 -B proof/padded-causal-prompt-request/check.py
```

The default replay rebuilds the qualified imports. The recorded run reused freshly verified boundary and roster exports from the same proof workspace while correcting a mutation harness. Their exact hashes are in the receipt. The full graph verifies the original prompt application and typed history together with the wrapper. The controls reject ignoring the reached journal or using it on a different raw prefix. [Replay checker](check.py) · [Strict evidence](evidence.json)
