# Paired stopped reads at the padded endpoints

Two approved clients with the same response cap attempt reads of the same public width, or two issued servers with the same request cap do the same on their request side. The two sessions, cryptographic implementations, server handlers, supplied ciphertext prefixes and prior private buffer contents may differ. The input buffers must have the approved width. Each finite stream starts with a supply strictly shorter than that width, and the two supplies have the same byte count.

Each execution consumes its entire supply in one failed read. The verified I/O log is exactly `Read(width, supplied_bytes, false)`. The returned endpoints emit zero bytes. Both clients stop with no receipt and no private result. Both servers stop before any handler call, encryption or response write. The relevant private buffers are cleared on each side. This covers an empty supply, a cut within the four-byte header and a stop immediately before the last ciphertext or tag byte.

The read direction, requested width, returned byte count, failure status and lack of outgoing bytes agree. The full byte observations agree exactly when the supplied prefixes agree. For an arbitrary test on the observed incoming and outgoing bytes and any supplied finite coupling, the weighted acceptance difference in either direction is bounded by the weight of rows with different observed prefixes. No coupling or ciphertext-indistinguishability estimate for a deployed network is supplied by this result.

The stream implements the project's real `effects::Io` interface. A read consumes as many bytes as available up to the requested width. Writes append their bytes and flush succeeds. The canonical generic reader and both generic endpoint methods are compiled together with their concrete finite-stream specializations. The checker derives the concrete methods from the pinned original source, preserving the runtime operations and their order. It changes the I/O type and static dispatch to expose the finite read contract at the call sites, and adds proof-only postconditions. The real trait's `read_exact` forwards to that same finite read implementation. This specialization is needed because the general I/O contract also permits stopping after fewer bytes than the available supply.

Replay using the pinned verifier and qualified boundary exports.

```sh
python3 -B proof/padded-stopped-pair/check.py /graph/applications/exports
```
