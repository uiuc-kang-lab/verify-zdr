# Stopping on a partial public relay delivery

The two honest QEMU schedules use the selected client, the original and framed services, and the same fixture inputs. On the `max` and `cortex-a53` CPU configurations their archived **relay observations** agree on all 156 events, including ten full frame reads and 146 returned writes carrying 429 bytes. The model-answer schedule on `max` supplies a separate input case. The archive starts after the fixture provides the peer approval and binding. [Native producer and fixture scope](../model-decoder/interleaved_peers.md) · [Addressed scheduler replay](../noise-packets/native_relay.md)

```sh
python3 proof/ideal-attestation/native_relay_stopping.py honest max --after-writes first framed/service 2
```

This monitor stops after the second write group to the framed service in the first flight. It observes four events. The relay has read both complete first frames and returned from two three-byte writes to the framed service. The six delivered bytes cross the four-byte frame header. Each event carries the direction, phase, addressed endpoints and exact bytes. The group sizes describe the relay’s successful `sendall` calls. Individual guest receive boundaries, socket timing, private peer outputs and microarchitectural observations require other evidence.

## Lower counts on terminal observations

For each listed observable cell, supply a justified lower bound on its ticket weight in each arm. The cells have distinct keys. Their shared weight `C` is the sum of the smaller lower bounds. At common whole-application ticket weight `W`, the acceptance-probability gap is at most `(W-C)/W` for a common observer. Uncovered tickets can receive arbitrary votes. Counts that already include suffix randomness use their original whole-ticket units. [Censored application theorem](censored_application.md)

A `closed` key uses a complete setup history on which the common gate closed, with an empty suffix. With `credit_stops` enabled, a `stopped` key can also represent an actual final observation at a stop. It includes the already completed prefix, the already observed suffix and the entire observation in progress, including any visible side information. A `prefix_only` row records incomplete evidence and earns zero credit. A deployed observer can use bytes, prior observations or side channels absent from a reduced archive. Its stopped cell requires the full record in that observer’s model.

```sh
python3 proof/ideal-attestation/check_censored_native_replay.py --example > /tmp/verify-zdr-censored-case.json
python3 proof/ideal-attestation/replay_censored_application.py /tmp/verify-zdr-censored-case.json
```

The example assigns one ticket to each of three public monitor settings on each CPU archive. The first stops before reading, the second stops after two writes, and the third reads to the end of the archive. The public setting accompanies the observed result. The monitor genuinely stops in the first two cases. The archived native sessions themselves ran to completion. Treating the third observation as unfinished evidence gives `C=2`, an acceptance-gap bound of `1/3` and fair-bit guessing success of at most `2/3`. The two fixed-input archives have identical relay bytes. The `1/3` is the allowance retained for the ticket without terminal credit. These constructed weights describe the monitor experiment.

The JSON input includes `schema`, `total`, `credit_stops`, `cells` and `populations`. Each cell has an `observation` key and integer `left` and `right` lower counts. Optional populations contain disjoint weighted occurrences for each arm in the declared common units. With the default full coverage, the checker sums repeated occurrences and verifies each lower bound and total. Setting `populations.coverage` to `subset` permits unequal observed masses across the arms and reports the unobserved weight in each. The subsets must embed as disjoint occurrences in their respective full laws. Each lower count is checked against observed evidence in the original units. With `populations: null` the output marks the lower-count evidence as external. Overlapping reports about a single occurrence require a separate disjointness argument before their weights can be added. Empty laws yield null probabilities.

Qualification requires the real population weights, common observer and public gate, the actual stopping policy and correspondence between its live execution and the records. Archive exhaustion describes the input boundary of the monitor. Fresh native runs or a prefix-correspondence proof are needed to transfer these observations to a relay that actually terminates a connection at the selected point.
