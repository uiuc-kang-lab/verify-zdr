# Native response publication at an interleaved application cut

The service opens the presented request on its issued channel, invokes its authorized handler, seals the resulting response record and writes and flushes the framed ciphertext. For a successful stock publication, the proof identifies the handler call, its completion, the encoded record, the original channel's response key and the actual bytes appended to the writer. After the write a comparison routine prepares the packet tester's response operand from the same private response buffer. The two encoders agree on every byte, including the two length bytes and the entire padding suffix. The additional comparison computation belongs to the verification driver. [Native publication and operand identity](source.rs)

The application theorem follows the original-arm packet machine's next step at a reached response cut. It uses the retained approved request, the actual service admission and the registered address. When the request is attributed to that publication, the step emits the exact native response frame, parks the authorized record for that address and preserves every other seat. Another matching request sender or a failure of the responder authentication test by this cut remains an explicit alternative. The original handler and writer run before the stock identifier check, so a successful publication for another identifier has its own outcome. [Application step](source.rs) · [Request attribution](../padded-active-request-origin/README.md)

Applying the theorem requires the real execution's routing decision, unused recipient slot, protected handler choice at the cut, directional epoch and agreement between the provider and packet-game seal on the selected operand. The result covers a completed publication. A failed or pending writer, partial output, a different handler choice or an unobserved send still needs its place in the release's stopped history and probability law. [Interleaved application](../padded-interleaved-application/README.md) · [Physical transfer prefixes](../padded-transfer-frontier/README.md)

With the pinned Rust and Verus environment set, run the following command from the repository root.

```sh
python3 -B proof/padded-real-response-publication/check.py > /tmp/padded-real-response-publication.json
```

The checker rebuilds the endpoint graph with strengthened postconditions for the response key preserved across request opening and the encoding used at response publication, then compiles the interleaved application with that endpoint proof. The controls change the comparison operand, bypass the writer, exchange the recipient coordinates and substitute the request key at publication. [Checker](check.py) · [Strict receipt](evidence.json)
