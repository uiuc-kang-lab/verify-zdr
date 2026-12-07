# Selected private delivery in a joint observation

A client that holds a registered capability calls `deliver` once. The executable wrapper returns the optional private response. Its ghost witness retains the grant, the actual internal delivery classification, and the event log immediately before and after the call.

The environment sees the existing `PrivateReply` with the grant’s address and the complete returned record. The authorized observation is the existing `completion_delta` applied to that grant’s filtered history across the same call. The proof also establishes that this value agrees with the delta of the whole event log.

| Actual return | Private observation | Change to the grant’s authorized history |
| --- | --- | --- |
| None | Empty | No change, including when a previous call already completed |
| Unmatched | One addressed record | No change. The exact previous account, application log and journal satisfy the established source-failure disjunction |
| Qualified | One addressed record | Exactly one new Complete with the same grant and record. Its original request and authenticated producer satisfy the selected checkpoint explanation |

The source-failure disjunction covers a chronology failure, an unfaithful send, or different accepted bytes on the request or response path. The qualified explanation binds the original submitted body to the BF16 weights from the authenticated loader. Either the selected bytes justify the record or those loaded bytes form a distinct pair with the same model hash.

`deliveries` executes an arbitrary finite list of capability references against the same registry, including repetitions. Its ghost state sequence retains the exact registry snapshots for each call. Given the same finite sequence of public signals and feedback, the two projections have identical host histories. Their joint observations differ at index *i* exactly when the actual call at *i* returned Unmatched.

The theorem uses the source registry, the resident primitive laws and a fixed model digest. Public feedback is an input to this finite comparison. Efficient simulation, probabilities of source failures, native refinement and operator-approved measurements require their own evidence.

Run the clean checker from the repository root with the pinned toolchain.

```sh
source scripts/env.sh
TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 RUST_MIN_STACK=67108864 \
  python3 proof/ideal-attestation/check_selected_delivery_observation.py \
  --output /tmp/selected-delivery-observation.json
cmp /tmp/selected-delivery-observation.json proof/ideal-attestation/selected_delivery_observation_evidence.json
```
