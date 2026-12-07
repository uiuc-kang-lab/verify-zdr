# Native private delivery at an exact response fill

The executable `release` wrapper invokes the verified post-publication VM2 reader and splits its returned operation. The caller binds the enrolled source address to the public worker ordinal, identifies the source’s published 61,474-byte response with the frame stored in public memory, and binds the shared queue’s parked record to the record at that source address. The public cursor has reached the exact fill, the worker has no earlier receipt activation, and the model writer succeeds under the selected receipt policy. [Joined article](delivery.rs) · [VM2 source](../padded-vm2-interruption-proof/socket.rs) · [Eager ideal receiver](../padded-eager-simulator/eager.rs)

On a successful authenticated source writer, the eager ideal world delivers exactly one reply to the same recipient with the bytes returned by the source. Its public receipt equals the source client’s new writes, including the four-byte length header and SHA-256 of the response ciphertext body. Both protected queues consume the addressed entry. A repeated model receive is refused and leaves state unchanged. The original reader transfers its service socket into a single-use capability which the wrapper binds to that worker. These claims also cover distinct workers with byte-identical response frames.

Receipt confirmation is an independent action. Immediately after the early delivery, a model confirmation at phase four returns a refusal. When the corresponding faithful cursor receives the qualified positive-budget EOF probe, the ordinary public schedule appends an empty, short return and advances the response phase. For a separately scheduled successful source confirmation, supplying its returned receipt bytes to the ideal service produces the same accepted receipt, zero private replies, and removal of the pending confirmation. A second confirmation is refused. The theorem conditions this correspondence on a successful native service read and the identified source capability. [Exact-fill probe](../padded-exact-fill-order/order.rs)

This covers one reached successful writer and a later successful service confirmation under the stated bindings. The verifier imports the source and the ideal experiment through a common strictly compiled boundary. Socket-to-ordinal mapping, public exposure of the frame, writer-policy correspondence, and the choice of activation times are caller premises. The proof does not infer a deployment frequency or a complete ELF-to-history correspondence.

## Reproduce

Use the same pinned Verus, Rust, Python and `cryptography` environment as the [cutoff checker](../padded-cutoff-schedule/README.md). Run from the repository root.

```sh
python3 -B proof/padded-eager-delivery/check.py > /tmp/eager-delivery.json
```

The three semantic controls discard the approved private result, bind the confirmation to a different attempt, and try to confirm before the public response-boundary probe. [Checker](check.py) · [Strict proof receipt](evidence.json)
