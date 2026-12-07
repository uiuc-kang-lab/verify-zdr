# Selected checkpoint at the private delivery call

The verified wrapper calls the original registry client capability once. For a valid registry, the resident primitive laws, and one public checkpoint whose hash equals the registry’s selected digest, its actual return determines the following result.

| Return | Verified conclusion |
| --- | --- |
| `None` | The addressed row lacks a live submitted account with a matching grant and a released response. The rows and event log are unchanged. |
| `Unmatched(response)` | The caller receives exactly the previously released pending record. Its ID and status validate for this grant, the row becomes `ValidatedOnly`, and no Complete event is logged. The original pre-delivery account supplies a source failure. |
| `Qualified(response)` | The caller receives exactly the previously released pending record. Its owner’s three-event history ends in Complete with those exact bytes and its own submitted body. The actual loader suffix supports this response. Either that suffix equals the selected checkpoint and the response is permitted for its BF16 weights, or the two distinct byte strings have the same model hash. |

A source failure means that the retained Submit and the two directional sends and opens lack the required addressed chronology, that a source send fails its numerical comparison, or that the original request or response receiving key accepted ciphertext different from its designated send at nonce zero. These alternatives apply to the actual unmatched return. They require no supplied mismatch verdict and make no probability claim.

The same call also has a positive result. Once the owner’s response is released, faithful addressed sends with the required chronology and the same request and response wires force a qualified return containing the designated responder bytes. Unique public matches to both enrolled sends at their receive indices establish these wire equalities. Other owners may share a request ID. The registry frames their rows and projected event histories across the call.

## Proof and replay

The staging checker validates the registered-checkpoint, private-delivery origin and public-origin receipts. It reconstitutes the two private predecessors, combines their actual scheduler and producer sources, and verifies the combined tree. The new registry postconditions use the account removed from the selected row immediately before calling `Account::deliver`. The model wrapper uses the registry's returned value and the projected completed event. Three ghost observation definitions connect the production handler and its forwarding wrappers to their verified call history.

Run the checker from the repository root with the pinned compiler, Verus and cached Cargo dependencies.

```sh
source scripts/env.sh
python proof/noise-packets/check_selected_private_delivery.py > /tmp/selected-private-delivery.json
cmp /tmp/selected-private-delivery.json proof/noise-packets/selected_private_delivery_evidence.json
```

The erased registry schedules exercise actual Noise operations, repeated request IDs, differing private outputs, qualified and unmatched deliveries, and retirement. The separate erased digest gate uses SHA-256 and two selections. The universal selected-model result comes from the strict producer and registry proofs. Platform approval, measurements, the source-to-native correspondence, the primitive laws and service progress retain their separate obligations.
