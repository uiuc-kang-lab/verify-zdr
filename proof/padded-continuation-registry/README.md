# From measured issuance to the same epoch's continuation

A single registry owns the configured service provider, fixed approval policy, launch limit and the enrolled endpoints. Each admitted challenge receives the next unused socket ordinal and consumes one launch slot, including a failed issuance. A refusal at the launch limit preserves the registry. The public offer is copied from the original padded provider’s advertised bytes. Inside the registry, the retained handshake is bound to that challenge, deployment identity and the padded capacities of 16,392 and 61,440 bytes. The service primitive contract attributes the report to the resulting binding. [Original provider](../padded-simulator-offer/provider.rs) · [Registry](registry.rs)

| Trusted operation | Ownership and stream behavior |
| --- | --- |
| Approve | Consume the selected offer’s affine responder. The client uses the registry’s pinned policy and that slot’s stored challenge. |
| Reply | Consume exactly the stored first flight. Success retains the approved client, the matching responder transport and its two-message transcript in the same slot. |
| Handoff | Consume the stored second flight. The client publishes the stock request through the client I/O endpoint enrolled at launch. The continuation retains the exact server transport from that slot. |
| Service | After the addressed request boundary, consume the response capability once and publish the resulting ciphertext through that slot’s enrolled service I/O endpoint. |
| Flight or application fragment | The handshake reader returns addressed saved public flight bytes. The application reader uses the held published lane and leaves the issuer and both network sinks unchanged. |

The slots are append-only. Each operation preserves other slots and their sinks. Repeating approval, reply or handoff after consuming its input cannot start a new session. The caller supplies a socket ordinal at handoff; the registry supplies the retained packet, transport, policy, destination lane and I/O endpoints. A partial first or second flight can produce observable public bytes while preventing the corresponding next stage from completing. [Flight cut semantics](../padded-simulator-flights/flights.rs) · [Continuation dispatch and publication](../padded-continuation-port/README.md)

These are trusted scheduler operations. The public view consists of the enrolled wire values and allowed dispositions; internal success flags are not a new public oracle. A deployment still needs to bind the provided issuer implementation to the approved measured image, authorize admission, associate the enrolled client and service I/O with their physical sockets and account for stops, time, partial writes and permitted side observations. The handoff and read procedures establish source ownership. Comparing the full real and ideal distributions and the effects of corrupt peers requires the original V2 experiment assumptions. [V2 setup](../../assurance/security-experiment-v2.md#shared-setup-and-allowed-operations)

Use the same native proof environment as the continuation-port checker. From the repository root, run the following command.

```sh
source scripts/env.sh
python3 -B proof/padded-continuation-registry/check.py > /tmp/continuation-registry.json
```

The checker rebuilds its imports from the pinned source and compiles the full endpoint graph with Verus `--no-cheating`. Its controls reuse the first epoch ordinal, alter the approved flight’s socket, substitute a different retained second flight, and switch the request writer to the service sink. [Checker](check.py) · [Strict proof receipt](evidence.json)
