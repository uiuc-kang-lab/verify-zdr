# Two native application sessions on distinct sockets

The selected ARM64 client uses an all-zero eight-byte request ID. Two simultaneous clients in this replay therefore have identical IDs, even when their model requests and private results differ. The distinguishing state comes from each session’s responder key, binding, handshake flights and resulting directional transport keys. [Client handoff](client_transport_handoff.md)

Each schedule runs four QEMU processes. One client exchanges frames with the original service image, and the other with the framed image. The relay collects each pair of frames, then delivers the first flights and requests in reverse session order and the second flights and responses in forward order. It fragments the header and body into writes of at most three bytes. Both clients and both workers continue in their original processes across handshake and application traffic. The fixture supplies independent test seeds, a previously approved peer key and binding, a model descriptor and socket descriptors. The application code receives the channel returned from its own handshake. The fixture has no input for transport keys.

The client runs its linked Ready continuation and then its actual request function at `0x383ef8` using the same borrowed socket. The service constructs a real responder, uses its linked reader and enters the ordinary worker at `0xb05c14`. That worker finishes the handshake, sends its second flight, opens the request, calls the model handler, seals and writes its response, then reads and checks the receipt. Each service maps the pinned 1,192,099,840-byte model and constructs its decoder. The harness observes the final verdict at three cleanup transfers after the relevant decisions. The assembly at those exits prints the verdict and terminates the fixture. [Service entry and observability points](paired_worker.S) · [Client continuation](paired_client_request.S)

| Relay schedule | What the native endpoints observed |
| --- | --- |
| Both records delivered to their own sessions | One valid request was cancelled and the other contained invalid UTF-8. The clients returned private statuses 2 and 1 respectively. Both services accepted their receipts. |
| Encrypted responses exchanged between sessions | Both clients returned authentication error 1 and sent no receipt. The services observed EOF after the relay closed its write side. |
| Only the receipt frames exchanged | Both clients returned their own private records. Both services rejected the other ciphertext’s digest with protocol error 4. |

All six schedules across the `max` and `cortex-a53` CPU profiles check each emitted frame against an independent X25519, HKDF, ChaCha20-Poly1305 and SHA-256 computation. They also check the total bytes submitted and received, and the descriptor used by every data syscall. The replay records each complete frame read by the relay, its destination, and the sizes of all successful relay writes. These cut positions describe the relay’s socket operations. A native reader can divide the same byte stream differently at its header boundary. The private record in each test observation comes directly from the client return. The cancellation fixture uses an inherited descriptor whose peer has closed. [Protocol replay](interleaved_peers_evidence.json)

The inference replay keeps both cancellation probes on the corresponding live application sockets. Each service answers the eight-token request “What is 2 + 2?” from the pinned weights. The comparison uses the full private body, ciphertext and receipt independently on each connection. [Inference replay](interleaved_model_answers_evidence.json)

The Rust application scheduler also replays these recorded relay operations with its own Snow implementation. Across all seven schedules it generates the same 66 framed messages and reproduces the native private records and receipt decisions. [Native relay to scheduler comparison](../noise-packets/native_relay.md)

The observed runs start at previously established attestation inputs. Linking a live challenge, NSM document, trusted client policy and kernel-managed vsock to these operations requires deployment evidence. The finite schedules exercise specific event orders and ordinary application returns. The universal claims on key direction, state ownership and scheduler interleavings are in the source and native proofs. [Service handoff](service_transport_handoff.md) · [Application proof ledger](../../assurance/APPLICATION-PROOF.md)

To replay with the selected artifacts and tools, run from the repository root. The scripts use the numerical Python dependencies of the native proof suite and require Linux socket pairs, ARM64 QEMU, clang and LLD.

```sh
python3 proof/model-decoder/check_interleaved_peers.py "$CLIENT" "$ORIGINAL" "$FRAMED" "$WEIGHTS" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" > cases.json
cmp cases.json proof/model-decoder/interleaved_peers_evidence.json
python3 proof/model-decoder/check_interleaved_peers.py "$CLIENT" "$ORIGINAL" "$FRAMED" "$WEIGHTS" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" --model-answer > inference.json
cmp inference.json proof/model-decoder/interleaved_model_answers_evidence.json
```
