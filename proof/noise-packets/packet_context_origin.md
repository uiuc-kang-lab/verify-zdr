# The public responder key and its packet context

The selected Noise NK process generates a fresh responder scalar for each context and publishes its group element on `c_publickeys`. The caller then supplies the prologue, raw challenge and raw offer to that same context. Four exact CryptoVerif correspondences connect this handoff to the first Noise flights and the client receipt. The proof uses one secret bit shared by all contexts and leaves the context and session replication counts symbolic. [Checker](check_packet_context_origin.py) · [Verification receipt](packet_context_origin_evidence.json)

| Reached operation | What the structural proof establishes |
| --- | --- |
| Public setup | Each registered context has a distinct earlier key announcement in that context. The two ready outputs are exactly the frame of its submitted challenge and the frame of its submitted offer, in that order. |
| Initiator sends the first flight | The key and prologue used by the successful first-flight operation, and the raw challenge and offer carried from its context, agree with an earlier registration. |
| Responder opens the first flight | The responder uses the registered key and prologue. The public image of the scalar used for its Diffie–Hellman operation equals the key announced by the same context. |
| Client produces a receipt | The same initiator attempt previously emitted a first flight with that context, key, prologue, challenge and offer. Multiple attempts may use one registered context. |

The checker instruments the existing process with proof events and carries the two public setup strings to later events. It checks their actual operands at key generation, framing and the Noise calls. Removing the instrumentation and restoring the original queries and proof script reproduces every byte of the pinned process. The four new correspondences hold with collision elimination disabled and zero probability loss. Five controls change only event arguments and check the exact queries affected. The original process retains its separate bit-secrecy bound and authentication proofs. [Packet security bound](packet_advantage_bound.md)

The process accepts three inputs at registration. Establishing that the offer encodes the published key and that the prologue was derived from the approved offer requires the application bootstrap. Relating the group element to native X25519 bytes also requires the selected encoding and key-distribution correspondence. A genuine Nitro signature over the fresh challenge and those bytes requires a restricted issuer with the right provenance. This article proves the subsequent packet operations keep using the registered context. [Measured application and platform premises](../ideal-attestation/unconditioned_packet_application.md)

Run the exact structural checks from the repository root with the pinned CryptoVerif installation.

```sh
python3 proof/noise-packets/check_packet_context_origin.py > /tmp/packet-context-origin.json
cmp /tmp/packet-context-origin.json proof/noise-packets/packet_context_origin_evidence.json
```
