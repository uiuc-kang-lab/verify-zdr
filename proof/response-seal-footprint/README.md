# Response length at the service's completed plaintext copy

On either reference ARM64 service, the Snow encryptor first copies the response plaintext into its output buffer. If both executions complete that copy and later reach the response writer, equal sets of destination bytes written by those copies imply equal ciphertext lengths in their four-byte headers. A body of length `b` produces a record of length `10 + b`. Snow appends a 16-byte tag, so the header encodes `26 + b`. A response with an empty body still copies ten bytes. [Response record](../model-decoder/RESPONSE-RECORD.md) · [Selected service handoff](../model-decoder/service_transport_handoff.md) · [Service seal](../model-decoder/TRANSPORT-SEAL.md) · [Frame writer](../model-decoder/RESPONSE-FRAME.md)

The machine proof bounds every payload-copy store within the destination and covers every byte in the record. Its short paths cover lengths through 128. Its longer paths handle all 16 destination alignments, each 64-byte loop step and the overlapping tail. The interval proof composes coverage across those steps, permits repeated writes and proves that a paired store and its two adjacent fields cover the same bytes. The selector retains the minimum address and maximum exclusive end in constant space. On a supplied completed-copy event, it returns the body and ciphertext lengths for a span in the admitted range. A supplied stop returns no lengths. Six ordinary Rust cases cover empty input, overlapping and repeated stores, an exclusive end at 2⁶⁴, a stop, and the admitted size limits. [Selector](selector.rs) · [Ordinary fixture](vectors.rs)

The checker reconstructs the exact archived machine reports for record construction, sealing and framing on each image. It compares their digests with both the per-image records and the corresponding service handoff. The native judgments retain their ordinary-return, valid nonwrapping slice and separated-buffer premises. [Native copy proof](../model-decoder/transport_memcpy.py) · [Interval proof](footprint.rs) · [Evidence](evidence.json)

Applying this result requires the fixed leakage policy to authorize and deliver exact destination addresses and widths for this service invocation by the response-header deadline. Association with the worker, the correct copy and its completed return must come from that public history. Other calls to the same copy routine can occur, including another copy later in the detached encryptor. If execution stops during copying, the observed footprint can be incomplete. Even after the copy returns, the worker can stop before it writes the header. The timing of a write and its returned prefix require separate evidence. [Seal call and return](../model-decoder/transport_seal_state.py) · [Permitted observations](../../assurance/security-experiment.md#exact-observation-boundary)

## Replay

From the repository root with the pinned Linux verification toolchain, run

```sh
source scripts/env.sh
python3 -B proof/response-seal-footprint/check.py > /tmp/response-seal-footprint.json
cmp /tmp/response-seal-footprint.json proof/response-seal-footprint/evidence.json
```

The default output records both archived profile results. To check local machine-code bytes as well, pass `--elf /path/to/nitro-service` once per available image. The checker validates the whole-file identity and rebinds the executable bytes of the Snow encryptor and the linked copy routine. The additional `directly_rebound_elf_sha256` field names exactly the supplied profiles. [Checker](check.py)
