# Row-scoped private client and service authority

Successful source-backed admission produces a private client port, a private service port, and the public wire address. The client port can submit a request and collect its released response. The service port can select an authorized response for its handler. Both methods take the hub and use the immutable binding minted by admission. Callers supply neither a target row nor a request ID at use time.

The registrar must supply the original scheduler's completed source-pool attempt, responder context, handler, request ID and limits. The Verus proof links the resulting ports to the exact resident endpoints consumed by admission, the registered context and the addressed public handshake transcript. Rejected admission preserves both the pool and the shared scheduler. The port binding includes the private row index, attempt, context and eight-byte request ID. Each operation compares that binding to the live parked owner before it reaches the scheduler.

Private submit appends only the addressed request record under the admitted ID. Service work retains the previous handler and response authorization theorem. Private delivery can return only the authenticated pending record for that port after its own successful receipt flush. Delivery consumes the row. A spent or mismatched private port leaves the entire hub untouched. The frame postconditions preserve all foreign private rows, and the underlying protected transition preserves their full wire lanes. Public wire work uses the existing sealed borrowed view. [Shared conversation proof](shared_conversations.md)

## Why identical indices in two hubs are safe

The safe Rust entry point `with_private_ports` introduces an invariant lifetime through a higher-ranked callback. It hands the caller one factory. Binding consumes the factory and creates one hub and registration authority for that scope. All factories, hubs, registrars and private ports have private fields and the same invariant lifetime marker. A callback nested inside another callback receives a distinct scope even if both schedulers have identical addresses, IDs and handshake inputs.

The eight operational functions and their mapping and state-preservation contracts are checked by Verus. The one-line higher-ranked constructor is compiled by ordinary Rust. Scope freshness, invariant lifetimes, private fields, and consumption of the factory rely on safe Rust's type system. The compiled controls exercise this boundary with two live nested hubs, including attempted lifetime shortening and escape.

The trusted admission caller transfers the client port to the intended client and the service port to the intended service. Possession of a port grants its authority. The proof covers routing and access after this handoff. Identity authentication, delegation policy, process isolation and native network ingress require their own evidence.

## Executable checks

The fixture prepares actual resident Noise endpoints and a matching public Snow game. Two distinct private grants occupy the outer hub. A nested hub independently admits a grant at the same index with identical addressing and request ID. The test swaps the two live outer client handles, submits each handle's own body, and stages receipt flushes separately. The holder of the still-pending grant cannot collect the other response. Each grant receives only its own ID and handler output once.

Fourteen Rust compile-fail controls cover cross-hub client, service and registration authority, factory reuse and escape, private delivery retargeting, lifetime shortening, and facade privacy. Five semantic mutations change the slot used for issue, submit, delivery or service, or remove the original request-ID check.

```sh
source scripts/env.sh
python proof/noise-packets/check_private_ports.py > /tmp/private_ports_evidence.json
diff proof/noise-packets/private_ports_evidence.json /tmp/private_ports_evidence.json
```
