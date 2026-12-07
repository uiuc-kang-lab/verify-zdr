# Public reads of the first and second padded Noise flights

A freshly issued offer retains its measured responder. The client runs the original padded approval with the Nitro authority and initiator implementation, the expected deployment and the same nonce. On success, the first packet comes from that accepted Noise session. A public prefix rule visits the four-byte header and the 48-byte payload in order. Only a complete first prefix enables the retained responder to process that same packet. Its reply is the second packet of its returned Noise transport's transcript. Only a complete second prefix enables the accepted client to finish with that exact reply. The two resulting endpoints have matching sessions and ordered transcripts. Entropy and private transport state stay with the roles. The public API exposes addressed flight fragments. [Endpoint operations](flights.rs) · [Fresh responder](../padded-simulator-offer/provider.rs)

The restricted-port command contains the worker ordinal, phase, offset and read budget. On a reached first or second flight the generator requests that public fragment. It accepts byte replies with matching coordinates, length and short-read flag. Otherwise it returns absence; other phases delegate to the supplied generator. For a protected port that dispatches the stored flight at those coordinates, the checked step has the same public and private outputs as the original application and preserves the shared-state invariant. The read does not change the generator's local scratch bytes. A budget exactly equal to the remaining length returns a full read. A later positive probe at that endpoint returns an empty short read. [Generator and dispatch](network.rs)

The first packet's roster correspondence requires the successful first Noise write, its reached public key and DH input, and agreement with the selected row and its first-prefix rule. The second packet requires the reached second write and its row's corresponding public key and DH input. Under those premises the numerical roster's public slot equals the prefix generated from the actual packet. The first-slot proof applies even when the first cut prevents any second write. The simulator's executable code does not receive these ghost witnesses or the numerical source row. [Roster refinement](operands.rs)

A complete deployment bound still requires the correctly provisioned authority and responder, the worker-to-connection assignment, the joint law of role draws, the private/public port implementation and its failures, and agreement of stopping rules. These proofs establish equality for matched reached transitions. They supply no numerical probability for missing cuts, failed approval, missing ports or unequal trial laws.

In the pinned verifier environment run:

```sh
python3 -B proof/padded-simulator-flights/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker qualifies the joined application, staged padded client and service, provider, and port generator. Its controls attempt to execute the responder after a short first flight, read each fragment at offset zero, ask the wrong worker, and project the first payload in place of the second. [Evidence](evidence.json)
