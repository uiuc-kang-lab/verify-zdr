# Client authorization when the responder stops during the exchange

A successful monitored client returns exactly the authorized prefix of the buffer produced by the responder's handler on the original client body. The service may stop during the response write or flush, or while reading the receipt. Its ordinary return can be an I/O error even though the response frame was fully written and the client released its output. [Application theorem](exchange.rs) · [Returning service](../interrupted-service-response) · [Monitored client](../owned-noise-exchange)

## Which calls and bytes are related

`authorized` takes a client success capability and a witness for a service that reached its encrypted response emission. The witness fixes the service's handler states, bytes, flushes and actual return value. `on_pair` takes the returning service capability itself and a witness linked to its recorded third emission. It takes the handler states, flushes and return value from that capability and uses the two actual channels of the supplied handshake pair. [Service capability](../interrupted-service-response/wrapper.rs)

The relay condition compares two directions separately. Each endpoint's bytes read during its call form a prefix of the peer's bytes written during the peer's call. The endpoints can start with different stream histories and lengths. Four-byte big-endian frame lengths and bounded packed lengths make parsing unique. Three complete incoming client frames therefore force the entire response frame to be present in the service writes. The first three complete service reads equal the client's challenge, first flight and encrypted request. The remaining service input can be any prefix of the client's framed receipt. [Prefix cancellation](frames.rs)

## Handler, approval and receipt

Both first application records use the corresponding directional keys of the source-constructed Noise pair, with counter zero and empty associated data. Numerical opening recovers the exact request body and response record on the same channels. The recorded handler call is allowed on the original client body and yields a `Complete` length. That length equals the client's output length, and its bytes equal that prefix of the handler's produced buffer. The client approval binds this offer, deployment, nonce and responder key at its own captured decision. With the supported issuer history, an epoch uniquely owns this exchange or the decision snapshot contains a binding collision, key reuse, unexplained prior issuance, a delegation enrollment gap, or a missing prior signing input. [Owned channel and issuer history](../owned-duplex-session) · [First-record arithmetic](../duplex-traffic-keys)

The client digests the actual service response ciphertext. The service's receipt specification names the digest of those same bytes under its provider. The proof admits the following possibilities.

| Recorded service phase | Consequence after client release |
| --- | --- |
| Response write or flush stopped | The service wrote the complete frame, recorded no successful response flush and read zero receipt bytes. |
| Receipt read stopped | The service flushed the response, then reported I/O after reading 0 through 35 bytes of the 36-byte receipt frame. |
| Complete receipt rejected | The service received the client's entire 32-byte digest. Its own digest of the same ciphertext differed. |
| Receipt confirmed | The service consumed all 36 frame bytes and its digest equaled the client's. |

Consequently, agreement of the response digest providers on this one ciphertext rules out the protocol rejection. A stopped write or read may return before the service computes its digest. [Phase contracts](../interrupted-service-response/attempt.rs)

## Premises and replay

The reached response emission, the two relay prefixes and the association between the privately captured channels and the supplied handshake pair are explicit premises. The generic theorem accepts four local slot correspondences. The exact-pair theorem obtains them by equality with the actual endpoint objects. Both forms require the local numerical interpretations of the two seals and two opens, equality of the client and service digests on the two reached attestation-binding inputs, and the parent I/O, handler and authority contracts. Identifying an unobserved peer, proving universal native cipher correspondence, and authenticating the operational signing-history feed remain deployment obligations. [Provider premises](../owned-noise-exchange/README.md)

```sh
source scripts/env.sh
python3 -B proof/interrupted-client-exchange/check.py --check
```

The checker uses one Verus worker, reconstructs both frozen predecessor stages, and compares the entire interrupted service routine and its frame-writing helpers with the separately checked service stage. It checks rejected semantic mutations and exercises every receipt prefix against every response-frame byte cut for a small independent framing example. [Checker](check.py) · [Byte-prefix examples](examples.py)
