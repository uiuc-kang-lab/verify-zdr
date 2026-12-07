# First Noise records on the owned client and service exchange

For a successfully returned client capability and service capability, `completed` derives the two directional opening relations used by the duplex application proof. It uses the endpoints’ actual captured channels, the directional slots of a verified Noise handshake pair, and local interpretations of ChaCha20-Poly1305. The theorem carries the approval-decision snapshot, handler history, completed output and receipts on those same capabilities. [Theorems](exchange.rs) · [Endpoint constructors](../owned-duplex-session/README.md) · [Packet arithmetic](../duplex-traffic-keys/README.md)

## Reached records

The client request ciphertext equals numerical sealing of its exact request record under the client send slot. Numerical opening with the service receive slot yields that record. The corresponding service send and client receive slots seal and open the exact response. Both are first-direction records with nonce zero and empty associated data. The client’s post-send receive state accepts that response.

The handler’s new call is on the original client body. Its completion length equals the client output length, and the output equals that prefix of the handler’s produced buffer. The client and service receipts digest the same encrypted response. The decision-time approval, offer, challenge, responder key and deployment all refer to this exchange. With the supported authentic issuer snapshot, one observed epoch uniquely owns the transport or the original decision snapshot exhibits one of the five ownership exceptions. Those alternatives cover a binding digest collision, responder-key reuse, issuance without a provisioned signing record, a delegation enrollment gap, and a missing prior signing input. [Ownership evidence](../monitored-session-owner/README.md)

## Pairing and provider conditions

The specialization `exact` uses one provider type and requires the captured initial channels to be the actual two members of a valid source-constructed `Pair`. That gives all slot correspondences directly. The more general `completed` admits different provider types when each endpoint’s two slots correspond to its local slots in the chosen verified pair. Explicitly establishing this association remains necessary in a deployment. Matching public traffic alone does not identify independently captured secret slots.

Each sender supplies its arithmetic seal interpretation on admitted record sizes. Each receiver supplies its arithmetic open interpretation on the actual peer ciphertext. The parent proves the first-packet numerical round trip for every key and message in its model and compares the selected native implementations on its published public corpus. Universal agreement of the selected native providers with that arithmetic remains an external interface. Both endpoints also require complete relayed stream segments and digest agreement on the two reached binding inputs.

## Source integration and replay

The request path preserves the independent receive operation when it consumes the send slot. The arithmetic parent proves this condition for the staged Noise channel and propagates it through the guarded transport, request state and successful I/O. The ordinary monitored authorization and its decision-capture specialization each select a post-send receive witness. This stage makes both choices retain that preservation condition. The checker compares the erased tokens of each body with its frozen parent, validates every independently staged parent source hash, and checks that all other changes belong to the expected modules. An external implementation of the strengthened transport interface must satisfy its receive-preservation postcondition. [Staging](stage.py)

```sh
source scripts/env.sh
python3 -B proof/owned-noise-exchange/check.py --check
```

The strict replay uses one Verus worker. Its controls swap a handshake slot, use the wrong ciphertext for an opening premise, remove the actual responder from the exact-channel specialization, and erase the receive-preservation clause from the decision-capture caller without changing its executable tokens.
