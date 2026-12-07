# First V2 qualification with a serial, fail-stop boundary

Use the selected native x86 client and Nitro service with a trusted
controller that owns the enrolled observation and operation boundary.
Admit one session for a qualification run. At the boundary, admit one
outstanding application operation at a time. While it is pending, the
host can inspect the same invocation or stop, and a second operation
cannot begin. Peer execution can continue so the outstanding operation
can return. Both enrolled socket legs use the same gate. Each admitted
transfer invokes the socket API once and retains the returned bytes or
the accepted send prefix. [Selected artifacts](../padded-v2-fixed-profile/README.md) ·
[Socket adapter](../../tee/release/serial_v2_sockets.py)

Retire the session on a failure or interruption reported at that boundary.
The terminal record retains the already committed prefix and identifies
the original pending invocation at a hostile stop. A later retry requires
a separately enrolled session. The underlying certificate continues to
account for previously visible bytes, timing, and unfinished results.
The gate journal is for the trusted controller. Any bytes that become
visible before a racing stop still need the actual transport observation.
The adapter freezes its journal before shutting down and closing both
legs. Only the existing V2 projection determines what is disclosed.
[Serial schedule proof](../padded-v2-serial-schedule/README.md) ·
[Stopped records](../padded-native-v2-stop-capture/README.md)

This scope simplifies the first proof by removing other operations while
the slot is occupied and eliminating recovery transitions after a terminal
failure. It reduces interleaving and recovery available to the host.
Deployment must show that the trusted controller exclusively owns the
enrolled route, gates every admitted operation, and captures interruptions
before retiring it.

The archived parent relay copies in two directions and retries VSOCK
connection setup. The selected endpoints can also handle internal
interruption. Those events still enter the conditional native laws when
observable. Proving that all lower-level I/O is serial or aborts on each
internal interruption would require a new trusted path or separately
qualified endpoint instrumentation. The archived x86 witness carries no
qualification for the new boundary gate.

The protected capture and signed review bind both gate legs and the
exact stopped record to this selected profile.
[Authorized capture and review](../padded-native-v2-serial-qualification/README.md)

Guarded capture binds the upstream loopback TCP peer to the authorized
relay lifetime and pinned executable at enrolled samples. The protected
review ties those samples to the original operation ordinals. With a
signed enclave CID it also checks the relay's actual connected VSOCK
peer against the launch record and selected guest port. Deployment
must establish exclusive route ownership and qualify the selected
hardware samples and their timing.
[Upstream relay custody](../padded-native-upstream-relay-custody/README.md) ·
[VSOCK peer custody](../padded-native-vsock-peer-custody/README.md)

```sh
python3.11 -B proof/padded-v2-serial-profile/check.py
```

[Profile receipt](evidence.json)
