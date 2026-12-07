# Bounding incorrect attribution of a released answer under active delivery

For a monitored client that releases an answer and a nominated ordinary service return, the proof checks whether the service handled the client’s request and produced the completed output. Application ciphertexts can arrive in any order and can differ from those emitted on the associated connection. The theorem uses the actual first send and open records from the client and, when the service reached the third emission, from the service. Local arithmetic and the association of the endpoints with a genuine Noise handshake pair remain prerequisites. [Source endpoints](../active-record-exchange/README.md) · [Application theorem](events.rs)

## Events that can explain a discrepancy

Four marked operations contribute the sender or receiver site, both original handshake flights, the static key and prologue, both directional key slots, nonce zero, ciphertext and selected plaintext. For a service that returns before response sealing, its unretained operations can appear among the other recorded events. The service contributes no marked response send. All the other calls in the game remain visible for counting. Replacing a marked record with another ciphertext changes its projection.

The complete game records are supplied independently. On matching histories, failure to attribute an answer to its nominated handler has three possible explanations.

- The initiator-receive correspondence fails on the game execution.
- The responder-receive correspondence fails on the game execution.
- Another send occurrence matches all thirteen query fields for the discrepant reception. The theorem identifies the direction and the matching occurrence. The complete-run correspondence permits a matching occurrence later in the trace. Chronological attribution needs the prefix result or a separate causal argument.

A count failure measures CryptoVerif’s injective correspondence for a particular field tuple. A missing match is sufficient. Two receptions sharing one send also violate the query. The packet-event interpretation and its separate chronological theorem are checked independently. [Query interpretation](../packet-authentication-origin/README.md)

## A bound on a selected population

A common finite weighted law contains complete game histories and any number of nominated calls per trial. A trial can have no release, multiple interleaved releases, or a release whose source evidence is unresolved. The source population may be a selected subset, for example the real-message arm of the game with its common random bit. Every positive-weight selected trial supplies the observed calls meeting the endpoint contracts. A selected release lacking that evidence is charged as unresolved. Completeness of this record and faithful sampling of both populations require deployment evidence.

Let **W** be the mass of the entire game population, **V** the selected mass and **L** the mass charged for unresolved releases, disagreement between native and game event histories, or a matching other send. Those three local categories count each selected trial at most once. The target counts a trial once if any selected answer lacks attribution to its nominated service, including an unresolved release. For the two justified receive risks **eᵢ** and **eᵣ**, the checked upper bound in whole tickets is

```text
min(V, L + min(W, floor(W × eᵢ)) + min(W, floor(W × eᵣ)))
```

Dividing by positive V gives the conditional probability bound. V = 0 gives an empty selected population. Each directional risk uses its own original 40-term CryptoVerif expression, scheduler caps and primitive assumptions. Both are charged on W even when only one arm is selected. No independence assumption between directions or calls is needed. [Weighted theorem](bound.rs) · [Exact cost expressions](../packet-authentication-cost/README.md)

## Replay and inputs

```sh
source scripts/env.sh
python3 -B proof/application-authentication-bound/check.py --check
python3 -B proof/application-authentication-bound/evaluate.py law.json response-assumptions.json request-assumptions.json
```

The law document has schema 1, the packet game's SHA-256, the cost template’s budget object and a list of trials. Each trial supplies its integer weight, selection flag, unresolved flag, complete `game` event sequence and `calls`. Each call is a full sequence of `{source, event}` observations of that execution. Its four possible source markers are `client_send`, `client_open`, `service_open`, and `service_send`; intervening calls use `other`. Each source emits at most its one marked pair in local program order. The evaluator checks the sites and first counter, recomputes full event multiplicities, compares complete histories, and rejects a proposed cost that fails to cover either observed full-run count. [Executable calculator](evaluate.py) · [Finite input example](examples.py)

An event contains `site`, `fields`, and `receipt`. The field order is static key, prologue, initiator ephemeral, first payload, encrypted first payload, responder ephemeral, second payload, encrypted second payload, initiator send slot, responder send slot, counter, ciphertext and selected plaintext. The sole integer field is the counter. All other values use equality-preserving tokens within their game types. The receipt is an optional token. A proof-side representation can preserve these equalities without publishing native secrets. Raw sample frequencies alone do not establish the required law, computational costs, faithful occurrence labels, or applicability of either CryptoVerif inequality to a physical deployment. The checked example uses symbolic events and illustrative costs.
