# Observable waits in the confirmed application experiment

A stopped test now receives the complete sequence of public signals, waits, addressed returns, faults, corrupt-party outputs and private replies. The host can change its next read, poll, receipt action or decision to halt after any public event. The environment can also use earlier private replies. The original joint game supplies these interfaces and compares the complete histories. [Verified experiment](timed.rs) · [Joint game](../ideal-attestation/joint_environment.rs)

For the weighted real and ideal trials formed by `pairs`, the theorem `application` bounds the scaled difference in their acceptance counts by

```text
worker cryptographic cost for the full stopped test
+ scale × (real first-disagreement mass + ideal first-disagreement mass).
```

The worker comparison runs the same confirmed application, timing policy, authorized corrupt-party interface, initial policy state and policy tape on both arms. Each within-arm comparison charges a row at most once. A changed wait, completion status or read address is a timing difference. Different payloads returned for the same key are a returned-read difference. Other changeable public values, including corrupt outputs, have their own public charge. If the public observations agree, a different sequence of private recipients or replies is a private charge. `first` records the position at which the histories first diverge. An application-specific claim must identify the actual external trial laws with these row projections and price or bound these components. [Roster comparison](../padded-worker-population/workers.rs) · [Confirmed worlds](../padded-eager-confirmation/confirmation.rs)

The lifted source computes each completed read through the confirmed source world. The lifted ideal runs the confirmed world with the original port generator for its state and private result, and publishes the payload actually reported by the physical completion. A pending, denied or failed poll does not perform that read transition. Theorems `begin` and `poll` call the existing executable ticket controller and connect the outcome of its selected physical operation to the lifted public event. They assume the selected policy reports the same outcome. Phase-zero and other local reads remain available through the ordinary action. An ordinary read cannot bypass the ticket path when the original generator issues a fragment command. [Ticket controller](../padded-outstanding-read/pending.rs) · [Original generator](../padded-simulator-port/port.rs)

The terminal proof compares publishing the physical and logical payloads on the same schedule. Their full histories agree exactly when no reached terminal payload differs from the corresponding core reply. At the first disagreement it identifies the physical answer, expected core event, addressed key and round. Subsequent decisions can depend on that difference. Relating the protected core’s state to a deployed continuation after an inconsistent completion requires a separate discrepancy argument. The verified source of ready bytes is the enrolled registry. [Current registry image](../padded-online-registry-reads/online.rs)

The `Extra` action lets a model of corrupt parties publish its own public operation or result. It receives its state, the host-selected input and permitted coins. The policy’s private-delivery hook can consume only replies whose addresses belong to its fixed set of corrupt recipients. The shared host history excludes all private fields. The environment and stopped test retain the full original private sequence, including honest deliveries. The deployment argument must bind the corrupt-recipient set to the actual registration and supply an authorized behavior for these hooks. Network delays, the occurrence of each wait and any further wall-clock leakage are additional platform inputs.

The checker reuses the existing native qualification and stages the original confirmation rules with the pending controller. The six negative controls target wait visibility, physical payload substitution, exposure of honest replies, continuation after halt, omission of a private first difference and misclassification of a returned payload.

```sh
python3 -B proof/padded-wait-experiment/check.py
```
