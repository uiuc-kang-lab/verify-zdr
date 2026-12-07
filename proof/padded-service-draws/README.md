# Service key generation across starts

The selected service accepts one connection per worker. It drops the listener, runs the model protocol once, and returns. The lifecycle controller permits at most one worker session per launch. The supervisor handles termination and shutdown. A subsequent service launch that reaches key generation creates a new resolver and invokes generation again. The responder static key belongs to that connection. [Service worker](../../tee/nitro/src/bin/service.rs) · [Lifecycle](../../tee/boundary/src/lifecycle.rs) · [Staged ARM64 service route](../padded-arm64/service.in)

The checked startup and finish bodies record the actual generation calls with erased verification state. They establish these positions in each worker’s sequence of attempted 32-byte Noise seed fills.

| Point reached | Events appended |
| --- | --- |
| Worker fails before startup, nonce read fails, or startup rejects the limits or configuration digest | None |
| Eligible startup calls the static generator | One static event, including a failed generation |
| Static succeeds but responder setup, attestation, offer output, first-frame input, or first-flight authentication fails | The static event only |
| The responder authenticates the first flight and attempts ephemeral generation | Static followed by ephemeral, including failed ephemeral generation or a later DH failure |
| The responder returns a transport | Static followed by a successful 32-byte ephemeral. The returned second packet begins with that seed’s modeled public key |

For a returned startup, the recorded static public value equals the issued session key. For each reached finish, a wrong-size first packet, failed DH, zero shared value, or unacceptable first-flight tag prevents the ephemeral call. The single-use responder state also means later output, application, or receipt failures cannot trigger another handshake draw within this worker. [Instrumented source staging](stage.py) · [Original service adapter](../../tee/src/channel.rs) · [Noise engine](../../tee/boundary/src/noise_nk.rs)

The run-order theorem places each worker’s events immediately after the sum of the preceding workers’ actual event counts. A run may contribute zero, one, or two attempts. It preserves a failed call at its actual position, and a later start can repeat the same returned bytes. The composition takes an external order of separate workers and their reached call-site observations. Application to deployed workers requires a justified boot policy, ordering model for overlapping workers, and a separate entropy law. [Order and prefix lemmas](order.rs)

A recorded seed-fill attempt is one call to the Noise resolver’s 32-byte fill. A fill may use several NSM GetRandom responses. The source also opens a resolver and issues attestation operations independently of these events. The earlier fill and sampling theorems cover returned chunks and their overshoot under their explicit source laws. [NSM adapter](../../tee/nitro/src/nsm.rs) · [Fill law](../entropy-sampling/README.md)

Run `python3 -B proof/padded-service-draws/check.py EXPORTS` in the pinned verifier environment. [Verification receipt](evidence.json)
