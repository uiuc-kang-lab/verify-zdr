# Account histories under a shared private event log

The registry owns one verified private-event ledger and every actual Account issued by it. Each client receives a non-cloneable handle carrying the full immutable grant from admission and the scheduler's invariant Rust lifetime. Client submit, delivery and retirement take that handle. A public caller gets a fixed-row wire borrow. The original admission, submit, serve, finish, flush and delivery methods still perform the protocol work. [Private port events](ideal_port_events.md)

For every issued row, the global log filtered by its full grant agrees with that row's state. Filtering uses the seat, attempt, responder context and request ID together. Every event in the global log names an issued row. While the account remains live, the sequence of projected event kinds equals the actual Account's local history. A submitted account's retained request equals the body of its projected Submit. The following cases describe the projection through later transitions.

| Private state | Global projection for this grant |
| --- | --- |
| Connected | Exactly one Connect with its registered grant, session and transcript |
| Submitted | Connect followed by one Submit with the original body |
| Validated only | The same Connect and Submit, with no ideal Complete |
| Completed | Connect, Submit and one Complete containing the original submitted body and the qualified delivered record |

Connecting, submitting, or delivering for another owner preserves the complete selected row and its projection. Public wire progress and service calls preserve every row and the global private-event log. Each change is an invariant-preserving transition, so the same result applies to finite interleavings and their stopped prefixes.

Explicit retirement consumes the handle and removes the actual Account while retaining its last phase, submitted body and qualified record in ghost state. It can occur before a receipt flush. Public wire work can still run for that lane. Rust's ordinary `drop(handle)` discards the external authority without invoking the scheduler or changing the event log. Its stored account becomes inaccessible to client submit and delivery. Physical erasure and operating-system resource reclamation remain separate obligations.

The real Noise/Snow fixture uses identical request IDs for distinct attempts and contexts. It checks independent request bodies and outputs, drop immediately after Connect, retirement before receipt flush, qualified versus unmatched returns and retirement after private delivery. The compile-fail controls exercise private handle fields, public-view isolation and consumed handles.

```sh
source scripts/env.sh
python proof/noise-packets/check_shared_port_history.py > /tmp/shared_port_history_evidence.json
diff proof/noise-packets/shared_port_history_evidence.json /tmp/shared_port_history_evidence.json
```
