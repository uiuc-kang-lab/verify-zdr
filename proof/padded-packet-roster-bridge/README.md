# Match conditional tables to the original V2 packet roster

Each modeled arm identifies its original packet roster row and retains the
original machine state and remaining fuel. One selected host action may span
several original machine steps. A certificate connects the next modeled state
to that exact run segment and checks the terminal vote at the original stop or
fuel boundary. The split theorem preserves the original stopped run through
each segment. The deterministic ticket theorem then gives the same vote on
every modeled system tape for that row, including unused choices after a stop.
[Run segments](packet_chunks.rs) · [Deterministic tickets](../padded-deterministic-packet-tickets/README.md)

Each arm may attach a different weighted setup kernel to the original roster.
The existing balanced-kernel theorem preserves each positive roster weight
up to the same factor within that arm. Multiplication by the modeled tape
volume scales both its vote count and denominator by that factor. The proof
derives equality of the normalized vote rates from the packet cut certificates
and original roster weights. It calls the original worker hybrid on that same
driver, initial state and fuel, with the original real and ideal bit
orientations. The resulting fee and both outer reply bounds enter the checked
application comparison. [Original packet score and joined application](packet_rate.rs) ·
[Worker fee](../padded-sensitive-worker-cost/sensitive.rs) ·
[Signed composition](../padded-host-envelope-composition/README.md)

Use at the native release requires a correspondence for the actual reached
cuts. That correspondence supplies the complete reply at each modeled cut,
the original packet state and step count, and the authorized terminal test.
The theorem proves equality of the intermediate ballot rates from those
local certificates. Deployment still supplies the conditional native reply
laws, correspondence for the retained successor pairs and the primitive
bounds that determine the fee.

Replay from the pinned Verus and Python environment.

```sh
python3.11 -B proof/padded-packet-roster-bridge/check.py
```

The checker rebuilds the boundary and roster once, stages the original packet
proof graph and conditional envelope, and checks the joined proof with
`--no-cheating --compile`. A mutation dropping the normalization of the two
rates is rejected. [Checker](check.py) · [Strict receipt](evidence.json)
