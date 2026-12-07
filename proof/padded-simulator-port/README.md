# One public port for the padded V2 schedule

The generator has two public commands. Issue carries a socket ordinal and 32-byte challenge. Fragment carries the socket, phase, byte offset and budget. Replies carry the actual offer, a tagged fragment or a public disposition. The port interface exposes no session keys, genuine prompts, genuine results or complete worker views. Receipt processing still uses the original protected functionality. [Implementation and theorems](port.rs)

| Reached operation | Behavior |
| --- | --- |
| Admitted launch | Issue on the restricted responder and store the selected public offer prefix for the newly launched socket. The local adapter obtains the actual Ready bytes from the protected provider and retains its affine responder. |
| Offer read | Select bytes from that socket’s saved offer and update its routing cursor. |
| Positive-budget read in phases 1–2 | Read only the tagged fragment from the public Flight produced by the approved client or retained responder. |
| Positive-budget read in phases 3–4 | Address the public Buffer created by the stock application endpoints. Check its owner, phase and current offset before advancing it. |
| Zero budget, missing worker or finished socket | Resolve the answer from reached public state. |
| Receive, Poll or Confirm | Use the existing ideal receipt plan, public write state and private addressed queue. |

Numerical indices must fit the executable command fields. Each nonlaunch activation preserves the offer storage. The fragment decoder checks the tag, byte count and EOF flag. An unavailable command, malformed reply or pending operation cannot discharge the premise for a returned fragment. To model a returned absent slot or a missing application, the provider must return its appropriate tagged disposition. General laws of pending calls, admission and adversarial delays remain separate obligations.

**Exact-fill reads.** When a read exactly fills its budget, a following positive-budget probe can produce a public EOF. A responder-owned application buffer must also observe that probe before the response or receipt operation can advance. The generator forwards that probe and the executable adapter calls the original buffer reader. The earlier public [reader](../padded-simulator-reader/README.md) can predict the same bytes locally. The two generators can therefore have different responder states and different later losses. The offset check added in the original buffer’s defining module observes only its public cursor. [Public buffer](../padded-simulator-activation/README.md)

**What is proved.** For every finite schedule with matched tape lengths, `histories` equates the original joint histories under an explicit correspondence on reached port calls. A launch must bind this socket’s source offer to the result of the issue operation on the same challenge and rule. An actual fragment return must match the addressed source slot at that offset and budget. The proof derives the equality of complete histories, including subsequent host actions influenced by private deliveries. It places no condition on unreached phase outputs. `sampled` specializes the conclusion to a supported, in-range row of the actual alternate roster and the source’s online scheduler.

`flight_row` derives the numerical flight-slot correspondence under the existing handshake alignment and public-cut conditions. `traffic_row` uses the matching enrolled channels, split keys, stock operands and sealing equations to derive the selected application slot. The executable fragment adapters return the corresponding bytes from the actual Flight or Buffer. Correct enrollment, provisioning, phase activation, observation of failures, faithful restricted responder execution and the marginal distributions of its randomness and the two coupled tapes still need deployment evidence. [Flight source](../padded-simulator-flights/README.md) · [Stock traffic source](../padded-simulator-traffic/README.md)

Run `python3 -B proof/padded-simulator-port/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS` in the pinned verifier environment. [Verification receipt](evidence.json)
