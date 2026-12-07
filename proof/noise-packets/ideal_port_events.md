# Private Connect, Submit and Complete accounting

A private ledger records transitions from actual operations on the scoped ports. The calling environment supplies a request body at submission. It cannot supply a proposed completion, output record, or authentication verdict. The ledger is a proof and execution harness for the source scheduler. Its private history is erased from Rust. The harness retains copies of the pending submitted body and the handler's actual input, output buffer and completion for checking delivery.

| Event | Requisite |
| --- | --- |
| Connect | The actual registrar accepts the resident endpoint pair. The event carries the minted grant, session and exact two-flight transcript. Rejection preserves both the ledger and source pool. |
| Submit | The same client's request lane moves from request input to writing a protected request frame. The addressed game's new input is exactly the request role, admitted ID and supplied body. |
| Complete | The same client's receipt flush has released an authenticated pending record. The service actually invoked its handler on the recorded submitted body. The delivered status and body equal the bytes selected from that invocation under the production response rule. |

A request above the absolute or admitted limit creates no Submit. If an operation returns `Applied(true)` while failing to queue request ciphertext, it also creates no Submit. The local capability remains in its prior accounting phase. The underlying scheduler can already have closed the lane, so retry success depends on the scheduler's actual state. A live account has a verified transition history of Connect, at most one Submit, and at most one Complete. Every new event appends to the global private history; an event at a different seat leaves the selected grant's projection unchanged. Stopping before a qualifying transition leaves a finite prefix.

Private delivery distinguishes two outcomes. Both wrap the exact record returned by the grant's validated, receipt-flush-gated private delivery. `Qualified` appends a Complete event. `Unmatched` consumes the wire delivery and records no Complete. An unmatched return remains available to a private-output observer. It cannot be silently dropped when relating joint real and ideal observations.

The generic Complete contract records the actual invoked handler, original input, full output buffer and completion in its ghost witness. A second theorem, compiled in the production producer crate with the same boundary and event-scheduler dependencies, instantiates the ledger with its actual `Producer`. Every Complete in that ledger satisfies `permitted_response` for that producer's weights and shape, the submitted request and the specific privately delivered record. For status zero the producer relation covers the specified tokenizer, decoder and generation result. The executable fixture uses deterministic test handlers to exercise the matched and unmatched branches. [Production producer contract](../../tee/producer/src/lib.rs) · [Scoped private ports](private_ports.md)

Interpreting a Connect as policy-approved requires the actual session and measurement to satisfy the deployment's client admission policy. The model theorem uses the invoked producer's weights. Their binding to the approved deployment artifact remains a separate obligation. A multiworld coupling must also explain any unmatched private observation and align cancellation, scheduling, and other public observations. This construction provides typed events and precise per-return conditions for that work.

## Replay

```sh
source scripts/env.sh
python proof/noise-packets/check_ideal_port_events.py > /tmp/ideal_port_events_evidence.json
diff proof/noise-packets/ideal_port_events_evidence.json /tmp/ideal_port_events_evidence.json
```

The checker verifies the boundary, scheduler, original inference source and specialized production producer theorem. It imports the existing standard-library UTF-8 contract. Six semantic mutations challenge event issuance, accepted submission, body retention, the original handler input, unmatched delivery and terminal one-use accounting. Five real Noise/Snow schedules cover two interleaved owners, oversize and repeated input, stopped prefixes, failed flush, three qualified deliveries and an authenticated but unmatched status-zero return.
