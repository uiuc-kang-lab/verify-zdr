# Attributing a real padded response after active stream changes

For an already-issued pair, a private client release identifies the enrolled attempt, context and socket, the actual response ciphertext read on that socket, and the exact plaintext accepted by its receive key at nonce zero with empty associated data. The original padded reader consumes the supplied stream. Its successful receipt writer gates copying the decoded private record. Modified and replayed bytes take the same path. [Endpoint composition](origin.rs) · [Reader](../padded-client-read/client_read.rs) · [Receipt gate](../padded-delivery-receipt/receipt.rs)

The service capability starts with the actual issued handler invocation. It retains exactly the encoded response record allowed for that invocation, submits it through the issued channel, and records a service publication only after its enrolled I/O accepts the complete frame. A ghost observation captures the exact plaintext stored by the original channel at sealing. The strengthened postconditions retain the length encoded in both padded plaintext headers. When the full send and open fields match, the two private records therefore match byte for byte. The original call bodies and length checks are strictly reverified together. [Staging and ghost observations](stage.py) · [Original issued operation](../padded-issued-session/issued.rs)

The trusted enrollment input binds the two genuine capabilities and I/O objects to one address. The pairing predicate requires the client and responder roles, same approved handshake session and two flights, equal response caps, and reciprocal traffic keys. These premises identify channels and their ownership. They place no constraint on the incoming response bytes or on whether the open succeeds. The client and service independently derive the 13 fields used by the original packet game. [Field projection](../application-authentication-bound/events.rs) · [Injective authentication queries](../packet-authentication-origin/README.md)

## What an accepted response implies

For the prefix ending at the accepted open, the proof gives three possible witnesses.

- An earlier completed, issued service publication for the same address matches all 13 fields, including both directional keys, exact ciphertext and full padded plaintext.
- Another earlier responder send matches all 13 fields. This includes a send on an aliased epoch, or one represented only as an external event. The association with the nominated handler is unresolved in that case.
- The original injective `InitiatorReceives` count fails on this stopped prefix.

If every preceding responder send on the numerical response key is accounted for by an issued publication on that address, the second case is excluded. This isolation condition concerns key ownership and the coverage of source occurrences. An honest byte-for-byte replay can identify an earlier authorized send. With only one matching send, two accepted occurrences fail the injective query. With just one nominated send and one receive, changing the ciphertext makes the query fail directly. [Attribution, isolation, and replay lemmas](origin.rs)

The full-run theorem separately allows a later matching send. Such a send can satisfy whole-run counts while leaving causal attribution unresolved. The article constructs the existing coverage release row from the source-derived observations and proves its soundness. Its `weighted` theorem then applies the original finite partial-coverage bound to the native rows and complete game population, preserving the uncovered, censored and alternate-source charges. Using the original game costs requires an independently justified association, the genuine population weights, directional caps and admissible adversary. A whole-run cost does not automatically bound a stopped-prefix failure. [Original coverage accounting](../application-authentication-coverage/README.md)

Physical application additionally requires trusted enrollment of the actual sockets and epoch, the selected provider and approved handshake correspondence, a faithful ordering and complete capture of relevant packet occurrences, and registration or accounting for key aliases. An incomplete or failed service write may still have invoked encryption. Such an occurrence needs to be represented among the other events when the game exposes it. The proof supplies no deployment forgery rate.

## Reproduce

Use the pinned Rust and Verus environment. Set `ZDR_VERUS` to the verifier executable, and set `ZDR_VERUS_TOOLS` to its binary directory when using a launcher.

```sh
python3 -B proof/padded-active-response-origin/check.py > /tmp/padded-active-response-origin.json
```

The checker rebuilds the boundary from source and strictly verifies the full endpoint, packet-event and coverage modules. Five semantic controls misroute the socket or recipient, change the opened ciphertext, substitute the handler's record, and remove the later-send charge. [Checker](check.py) · [Strict receipt](evidence.json)
