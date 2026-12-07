# Which client request and model did the server use?

For a successfully observed client response, the forward Noise event theorem identifies the **server’s authenticated request** with the request the original client encrypted. The source theorem calls the application’s `effects::request` with the caller’s eight-byte identifier and body. Given an associated pair of observations and the injective Noise correspondence, the server opens exactly `0x01 || id || body`, and its input ciphertext equals the client’s first encrypted emission. A second theorem obtains the server’s model field from the issued attestation binding. Together these results discharge the two session correspondences used by the selected-checkpoint theorem. [Verus article](forward_request_origin.rs) · [Selected checkpoint](APPROVED-CHECKPOINT.md)

## Forward authentication

CryptoVerif 2.13 proves that each `rcvd_msg_responder` has its own earlier `sent_msg_initiator` with the same thirteen arguments. The tuple includes the responder static key, prologue, both public handshake keys, both plaintext and encrypted handshake payloads, the two transport keys, counter, transport ciphertext and plaintext. The checker validates the exact argument order and the placement of the responder event immediately after successful `process_msg`. The recorded result includes the symbolic loss and all of its dependent time expressions. [Replicated game](../noise-packets/prepare_packets.py) · [Replay and controls](check_forward_request_origin.py)

The source monitor separately associates a client send with its own encrypted emission and a server open with the ciphertext and plaintext of that server operation. To identify a particular client, it requires that every earlier send with the server’s observable selector be at the chosen client index. That selector uses the static key, prologue, both wire messages, zero counter and ciphertext. Duplicate sends, missing origins or a misassociated operation can fail that test. The proof uses equality of the complete game tuple only after finding the earlier send. The client and server association assumptions contain no cross-party equality of request plaintexts or ciphertexts. The local record also identifies this as the first application request of the empty-handshake-payload profile. [Source request](../../tee/boundary/src/effects.rs) · [Selector](adaptive_receipt_origin.rs)

## Attested model selection

From the successful original `service::serve` contract, `issued_by_server` projects the bound session, challenge and four deployment fields accompanying the model exchange. On the client side the proof uses the actual parsed offer prefix and established endpoint. A matching response origin gives a common session prologue. If the two advertised model fields differ, the proof exhibits two distinct inputs with equal digest for at least one of the following hash evaluations.

- The deployment preimages contain the server and client model digests at bytes 63 through 94.
- The outer attestation-binding preimages contain the respective deployment digests at bytes 129 through 160.

The proof requires the client and server binding-hash primitives to agree on the server’s two evaluated inputs. The artifact hash used for the model weights remains a separate primitive. An independent selected checkpoint with the policy’s model hash can differ from the authenticated loader suffix only under the explicit artifact-collision event. These deductions leave the separately transmitted offer bytes unconstrained outside the checked model field. [Server model delivery](../../tee/producer/src/service.rs) · [Preimages](../../tee/boundary/src/preimage.rs) · [Client approval](../../tee/boundary/src/client.rs)

## Finite weighted sessions

Fix the checkpoint before sampling any run. Each draw may contain many observed sessions sharing a single forward event log. For positive total weights, `finite_checkpoints` yields

```text
Pr[any observed wrong private checkpoint response]
  ≤ Pr[any observed missing reverse origin, inconsistent forward association,
       attestation-preimage collision or artifact collision]
    + TV(source equality patterns, serialized game equality patterns)
    + Pr[the game’s injective forward query fails].
```

The proof accepts different source and game supports and weights. Its normalized positive-excess term compares only event order and equality with earlier sends. Serialization may collapse different game tuples. CryptoVerif’s symbolic loss applies when the supplied game table represents its execution law and the primitive assumptions hold. The reverse direction has a separate receipt-origin reduction. [Finite-law operations](../../tee/boundary/src/receipt_public_law.rs) · [Reverse direction](ADAPTIVE-RECEIPT-ORIGIN.md)

The source population includes observed successful receipts satisfying the prior application capture, loader history and issued-field conditions, with evidence from the same service invocation. Existing machine results cover both server binaries’ finished-channel key and vtable handoff and parts of the nonempty transport provider. Identifying every source observation with a machine execution, accounting for ambiguous associations, and bounding the source/game marginal gap and cryptographic collision probabilities remain open. [Service channel](FINISHED-CHANNEL.md) · [Native transport authentication](TRANSPORT-OPEN.md) · [Native owned loader](OWNED-LOADER.md)

Run both commands from a checkout containing the pinned tools.

```sh
python proof/model-decoder/check_forward_request_origin.py --phase packet --controls
python proof/model-decoder/check_forward_request_origin.py --phase source --controls
```

[Recorded proof results, bounds and semantic controls](forward-request-origin-evidence.json)
