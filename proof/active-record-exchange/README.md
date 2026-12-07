# Which record did each endpoint authenticate?

For a successful monitored client and any ordinary return from the selected service call, the proof identifies one of three outcomes.

1. The service handled the client's original body. The recorded handler completed, and the client released exactly the completed prefix of its output buffer.
2. The client successfully opened a first response record under the paired service send key. Its ciphertext differs from the target service's sealed response, or that service returned before recording any response emission.
3. The service successfully opened a first request record under the paired client send key. Its ciphertext differs from the client's emitted request.

These conclusions hold with independently supplied application traffic on the two endpoints. No delivery, stream-prefix, application-record equality, successful service return, or final receipt agreement is a premise. A service response emission records the already sealed ciphertext, including when its subsequent socket write stops. [Theorems and record accessors](exchange.rs) · [Client capability](../owned-duplex-session) · [Service capability](../interrupted-service-response)

## Reading the result

The two fields of each `Records` value identify that endpoint's actual outbound and accepted inbound records. Each record contains its directional key, ciphertext and plaintext as proof-only observations. `client_records` obtains them from the one monitored authorization that released the client output. `response(s)` reads the service's own third emission and is absent if the call returned earlier. On reaching that emission, `service_records(attempt(s).exchange)` gives both the accepted service request and its sealed response. A return before the third emission can occur after a request open or handler call. In that case the conclusion uses the client’s observed response open. `same_attempt` proves that any two witnesses for this return agree on both records, the produced buffer and the handler completion. It uses two prefixes of the service's own read history, independent of how the client was connected. [Source](exchange.rs)

The client inbound record passes the raw RFC 8439 opening function in every outcome. Its post-request transport actually accepted that ciphertext. Even if the selected service emitted nothing, the opening key equals the server send key of the supplied valid Noise pair. Each reached sender's ciphertext is its numerical seal, and each reached receiver's numerical open yields its actual plaintext. For equal ciphertexts in both directions, the first-record round trip under the corresponding keys gives equality of both plaintexts. The authenticated response status and handler transition then identify the released body. Each operation uses transport nonce zero and empty associated data. [First-record arithmetic](../duplex-traffic-keys)

## Pair association and scope

The generic theorem `authorized` requires the initial client channel's send and receive key slots, handshake session and transcript to match the corresponding client member of an honestly constructed pair. If the service emitted a response, its captured transport must similarly match the server member. The exact specialization `exact` takes object equality with those members. The four numerical provider agreements are local to reached operations. On an early service return, only the client's seal and open interpretations and its association with the pair are required. The checker adds one erased proof accessor exposing the handshake relation already inside the pair's invariant. [Handshake handoff](../noise-packets/source_transport_handoff.md) · [Staging](stage.py)

A differing accepted record is a comparison with the selected peer's first application record. Another call could already have sealed exactly those bytes under the same key. Global ordering, previous encryptions, reuse of keys, and cryptographic probability require further evidence. The pairing premise also leaves authentication of the prior handshake against an active network to the surrounding argument. [Owned exchange](../owned-noise-exchange)

## Replay

```sh
source scripts/env.sh
python3 -B proof/active-record-exchange/check.py --check
```

The checker reconstructs the complete predecessor's staged sources and checks every module. The two source changes add an erased handshake accessor and register the new proof. The semantic controls change the ciphertext used for the client open, drop the absent-response case, drop the differing-request case, detach the client's receive slot, and detach a service witness from its own recorded read. [Checker](check.py)
