# Adaptive environment and private delivery

The application experiment lets the environment see what its honest clients receive and choose its next request from those results. A host observes the wire and the permitted side channels. Identical public observations can accompany delivery to the wrong client, even when the response record and its eight-byte request ID are identical. The checked two-round example has the environment disclose its next decision to the host. The first difference is the private delivery, although the second round also differs publicly. [Experiment](../../assurance/security-experiment.md) · [Driver and examples](joint_environment.rs)

## What the finite bound proves

Each weighted trial fixes the environment, host and final test, together with the initial state and a bounded tape for each world. Strategies may incorporate private randomized choices through the sampled trial. Worlds run separately on their own column of the tape. At each round the environment sees its ordered public and private history, supplies a private command and can explicitly send a message to the host. The host receives that message and its own public history. The ideal simulator can schedule the functionality and publish the functionality's permitted release. It receives neither the private command nor the private replies through that interface. The functionality controls the address and bytes of each private reply. Holding the release, host action, simulator state and simulator coins fixed preserves its public output and next state.

For any such finite coupling with positive total weight, the absolute difference between the two environment acceptance probabilities is at most the probability of a first public difference plus the probability of a first private difference while the public observations still agree. A round with differences on both interfaces contributes once. Stopping and exhaustion of the shared step budget both preserve the existing transcript. The two acceptance numerators use the actual projected laws of the supplied trials, with their original ticket weights. The theorem does not assert that an arbitrary coupling has the deployed marginals.

The local refinement theorem lets two worlds have different protected states. For related states with admitted paired coins, each step whose public responses agree must preserve the relation and the entire addressed private result, or raise an identified local failure. The environment bound then charges the probability of encountering that failure before a public divergence. This local condition must be proved for the chosen implementation and functionality. [Local refinement and weighted bound](joint_routing.rs)

## Source of private results

The checked adapter invokes the scoped account's delivery operation once. Its client-visible return carries the account's actual address and the complete record released after the receipt flush. Qualifying a record appends a single Complete to the private ledger. The ideal result for that operation reads the newly appended event. A retry cannot reuse a previous event.

An authenticated response that differs from the invoked handler's result still reaches the client. The adapter proves that the actual return differs from the new authorized completion exactly on this unmatched branch. The production producer specialization ties each qualifying Complete to `permitted_response` for its weights, the submitted request and those response bytes. The registration policy, approved model binding and probability of unmatched returns still require deployment and cryptographic evidence. [Source and model proof](../noise-packets/ideal_port_events.md) · [Delivery adapter](joint_port_delivery.rs) · [Strict replay and four semantic controls](joint_port_delivery_evidence.json)

Run `python3 proof/ideal-attestation/check_joint_port_delivery.py` with the toolchain from `scripts/env.sh` to replay the adapter.

For a shared registry pinned to one checkpoint, a finite sequence of deliveries can include repeated calls to the same capability. With identical public feedback, each unmatched return contributes its full record to the actual private history, and every qualified return agrees with the newly appended completion for that grant. The proof retains the source of an unmatched record at the precise registry state that released it. [Selected delivery and addressed observations](selected_delivery_observation.md)

On the ideal side, the verified producer retains the authorized answer under its true owner and request ID. The wire exchange uses an approved dummy channel and a request length. A successful receipt flush lets that owner release the retained record exactly once. The responder can consume the authorized response length as public metadata. The time at which this metadata becomes available still needs to agree with the deployment's permitted observations. [Ideal private completion](ideal_private_completion.md)

## Deployment obligations

Using this result requires constructing the two worlds from the selected executables, fixing the permitted release to the stated leakage function, and proving that the sampled strategies and cryptographic/device coins have their required joint marginals and independence. The shared-bit composition uses a separate within-arm discrepancy on each side of the computational game, where joint views can be compared directly. It charges a single guessing term for the change of game arm. The private term still needs the concrete authorization, same-client routing, failure and suppression cases. [Shared-bit composition](JOINT-GAME.md) One function of the approved inputs and the public interface must implement the simulator for all honest inputs.

## Replay

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_joint_environment.py
```

The checker verifies the complete article and the repository's finite-law arithmetic under strict Verus settings, then requires semantic failures for nine changed claims or implementations. [Recorded result](joint_environment_evidence.json)
