# Enrolling a V2 socket from its issued offer

The executable registry appends one slot per launch and calls the padded offer issuer with that ordinal, the selected nonce, deployment and capacities. A refused issuance leaves a closed slot. A later launch appends a new ordinal and preserves all earlier entries. The host supplies read commands consisting of an ordinal, phase, offset and budget. There is no interface to install an externally supplied transport or change the ordinal of an existing session. [Registry and contracts](enrollment.rs)

A positive-budget first-flight read at offset zero invokes approval on the retained offer. The second-flight transition consumes the first flight from that same entry. A phase-three read at offset zero consumes the retained second flight and starts the original role-local request operation. If a transition fails, its slot closes. Reads from a retained flight can return prefixes; a missing socket or an ineligible application read returns a tagged pending result. A read at the current application cursor must supply a decoded answer. This last condition rules out a dispatcher that always probes socket zero and silently returns pending for an enrolled socket with bytes available.

For each successful application fragment, the proof identifies its bytes and end flag as the selected slice of the addressed lane’s own frame. The original request retains the session identity of the state that issued this socket’s offer. Under the sampled row’s key, operand and seal correspondences, the answer agrees with that worker’s alternate traffic slot. An application read preserves the client handshake provider. Issuance requires a service capability which the application read and receipt methods never receive.

Receipt activation uses the response and waiting client retained at the selected ordinal. An eligible attempt consumes that waiting state even if the writer fails. Only a prefix of the framed digest of this response ciphertext may be written; a completed write emits the whole frame. An idle attempt preserves the entries and the observed writer bytes. Every other socket keeps its original state.

This registry implements the public, fixed-dummy endpoint operations. The launch and read schedule, including when it is legal to request the next phase, still comes from the outer experiment. Relating the logical ordinal and receipt writer to physical descriptors, recording partial calls and private deliveries, and giving these runs the correct joint probability law remain necessary for the release theorem. [Application comparison](../padded-session-routing/README.md) · [Definition of the endpoint operations](../padded-simulator-session/README.md)

Run the checker with the two qualified exports used for the retained-session proof. It rechecks the endpoint bodies, including the stronger receipt postconditions used here. [Export setup](../padded-session-port/README.md) · [Verification receipt](evidence.json)

```sh
source scripts/env.sh
python3 -B proof/padded-session-enrollment/check.py "$boundary" /tmp/v2-replay/roster
```
