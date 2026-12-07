# Resuming a worker from the other socket’s exposed request bytes

Worker A pauses after its request. Its public handshake and request select B’s caller and policy. B’s request reader receives a public budget and can decide to stop before each byte from the prefix already seen. The service can choose a response only after receiving the stock request width of 16,425 bytes. A’s resume decision and the final test receive B’s public handshake and exposed request prefix. They can distinguish a stop before application entry, an absent request and an attempted read of zero bytes. [Prefix experiment](prefix.rs) · [Adaptive cut](../padded-adaptive-read/read.rs)

For stock-width requests, replacing any unobserved suffix or B’s response leaves the exposed view, B’s response selection, A’s resume decision and the final vote unchanged. The computational proof derives the actual two-launch counts with both operand bits set consistently. It charges both replacements under the original independent row weights, including the cost of the tester that runs the other worker. The normalization and numerical primitive estimates have the same requirements as the interleaved two-launch bound. [Two-launch reduction](../padded-interleaved-starts/interleave.rs)

The socket bridge calls the original enrolled route’s request transfer. It recovers the service’s addressed read label, including its bytes, width and success flag. For the local read-length policy, A’s observed request is 16,425 bytes wide. The two outcomes then give these decisions. [Source bridge](socket.rs) · [Local TCP results](../padded-interleaved-starts/native-evidence.json)

| B’s service read | B’s transfer result | A’s resume decision | A’s response |
| --- | --- | --- | --- |
| Short read of 11 bytes | Failed | Withhold | Absent |
| Full matching read of 16,425 bytes | Succeeded | Resume | A seals its selected response with its retained directional key |

The 11-byte decision agrees even if the short socket read returned different bytes of the same length. Equality for a test inspecting their **contents** requires that they came from B’s transmitted request in order. A full matching transfer proves this directly. For an arbitrary adaptive test, the schedule must also supply the selected number of bytes to the addressed read. The charged observation here covers the service’s request read. The sender’s complete write arguments, private receipt delivery, other scheduling decisions and elapsed time need separate treatment in a full application bound. [Original socket trace](../padded-socket-request-stop/README.md)

Run `python3 -B proof/padded-interleaved-prefix/check.py EXPORTS` with the pinned verifier environment. The checker recompiles the original labelled socket transfer and the numerical experiment, then verifies their correspondence against both compiled interfaces. [Checker](check.py) · [Verification receipt](evidence.json)
