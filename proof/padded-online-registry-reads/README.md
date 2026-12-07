# Online reads from an enrolled registry

A fragment reply is determined by the registry at the instant of the read. The projection contains each seat’s currently retained first and second handshake flights, and the live application lane’s owner, phase, offset, end marker and emitted bytes. `direct` calls the actual registry flight or fragment reader and returns its raw wire reply. The proof identifies **both** the decoded answer and the successor projection with the transition `step(image,key)`. The issuer state, enrolled socket objects and all other seats are preserved. These reads make no measured-provider call. [Reader and refinement](online.rs) · [Original registry](../padded-continuation-registry/registry.rs)

| Addressed read | Decoded result and next state |
| --- | --- |
| Saved handshake flight, positive budget and offset at or before its end | The requested slice and end flag. The flight stays in place and can be reread. |
| Published application lane, exact live cursor and positive budget | The requested slice. Only that lane advances by the successful byte count. A read filling its budget leaves the lane open. |
| Positive-budget application probe exactly at the end | Empty bytes with the end flag. The lane becomes ended, so repeating the same probe returns pending. |
| Missing seat or phase, stale application offset, wrong phase, zero budget or ended lane | No decoded fragment. The projected state stays unchanged. |

`drive` runs the actual reader in a loop. An adaptive host can select its next command from the entire prior decoded history or halt at any step. For every finite fuel bound the concrete final registry projection and reply history equal the recursive transition on the initial projection. A host can interleave addresses, resend probes and stop with a partially read frame. The implementation constructs each result on demand; its only inputs are the current registry, host and bound.

## Eager read intervals

The existing wire-port generator inspects only the decoded public answer when finishing a delegated read. `generator_read` establishes that equality for every raw reply and also covers local reads. The proof-only `Decoded` port lets the eager world operate on this projection. `serve_eager` calls the real registry and identifies its returned answer and updated projection with the eager event and successor. `ready_histories` proves identical public histories between the ordered application and the eager world on arbitrary adaptive read intervals for which the selected row’s visible bytes agree with the current retained phase. This agreement is checked as a condition on reached states; the theorem takes no preassembled future observations. Public-memory ingestion uses the existing eager logic and read steps emit no private outputs. [Generator](../padded-simulator-port/port.rs) · [Earlier history-based bridge](../padded-registry-reads/README.md)

Enrollment, approval, handshake advancement, request handoff and service publication can change which phases exist. Each ends a read-only interval. The next interval projects the registry after that trusted operation. The theorem does not predict the producer's return time or promise that a future phase will become available. A physical wait does not complete a public read. When applying a ticket controller, the single terminal result must correspond to the selected registry projection and apply the step once. The original eager generator maps an undecodable pending reply to `Absent` if it is passed in as a completed activation. A wait, physical fault or unobserved return therefore cannot establish the ready-interval premise.

## Reproduce

From the repository root, use the pinned Rust and Verus environment with the native proof dependencies. Set `ZDR_VERUS` to the verifier and `ZDR_VERUS_TOOLS` to its binary directory when using a launcher.

```sh
python3 -B proof/padded-online-registry-reads/check.py > /tmp/padded-online-registry-reads.json
```

The checker reuses the eager-registry staging, strengthens the existing registry fragment's ghost contract to expose preservation of both saved flights, and verifies its unchanged executable body. It rebuilds the boundary, base and roster and compiles the joined article with strict verification. Five controls switch the saved flight, reset the application cursor, reopen an ended lane, drop a host observation and treat pending as an end marker. [Checker](check.py) · [Strict receipt](evidence.json)
