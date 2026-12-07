# Response delivery and service confirmation on the enrolled sockets

The pool owns the addressed exchange and its socket routes. A run takes a selector and handler. It looks up the full address and consumes the selected route once. A mismatched selector preserves the pool and handler. The transfer uses the retained client and service sockets, and the returned request bytes must equal the exchange’s outstanding frame before publication. The handler therefore runs on the protected input attached to the selected order. Other sockets keep their routes. [Completion](completion.rs) · [Socket enrollment](../padded-socket-enrollment/README.md)

After publication, the service writes and flushes the 61,474-byte response. A failed write can expose a prefix, including the full frame if the subsequent flush failed. The client reads the fixed width, compares those bytes with the emitted response and calls the checked addressed poll. A successful poll returns the genuine private record produced by that invocation, while the client’s public write is exactly the framed digest of the published ciphertext. A short response read consumes fewer than 61,474 bytes and writes no receipt. Receipt rejection allows a prefix of the framed digest, including all 36 bytes on flush failure. [Private result registry](../padded-enrolled-exchange/README.md) · [Client receipt](../padded-delivery-receipt/README.md)

`Run::split` returns the client result and a separate single-use service confirmation capability. Once a full response write and flush succeeded, the service can call `confirm` on the same socket and retained frame even when the client reported a later error. The service reads at most 36 bytes, extends only its read history and returns success only after receiving the exact framed digest. An incomplete service read can therefore follow a genuine client release. Conversely, a client receipt-flush error can deny private release after enough bytes reached the service for confirmation. The caller schedules this service read independently. A live stream that has supplied neither bytes nor EOF may block according to its I/O implementation.

The pool drives a single selected operation at a time. It proves exact bytes for successful operations and prefix or count bounds for specified stops. Comparing public timing or scheduling distributions and qualifying the production signer remain outside this local experiment.

## Replay

The checker strictly recompiles the upstream socket, registry, receipt and private-return articles and forwards their established I/O facts through the public contracts. The native fixture uses actual loopback TCP streams, locally signed offers and deterministic I/O stops. It enrolls eight independent sessions under the same policy, runs them out of order, probes a mismatched address and checks that every consumed route refuses a second run. [Formal evidence](evidence.json) · [Local TCP results](native-evidence.json)

| TCP outcome | Client private release | Service confirmation |
| --- | --- | --- |
| Full response and receipt | Yes | Yes |
| Response write ends at seven bytes | No | No |
| Response flush fails after the full write | No | No |
| Client reads only eleven response bytes | No | No |
| Receipt write ends at 35 bytes | No | No |
| Receipt flush reports failure after 36 bytes were written | No | Yes |
| Service reads only 35 receipt bytes | Yes | No |

```sh
python3 -B proof/padded-socket-completion/check.py "$EXPORTS"
python3 -B proof/padded-socket-completion/native.py
```
