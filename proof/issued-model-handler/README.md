# Model results on an issued service connection

The issued service owns a production `confined_producer::Producer`. Its application port reads a ciphertext from that connection, opens it, passes the authenticated body to the producer and seals the resulting record with that channel. The proof identifies the invocation by the last entry of the producer's actual call history. The returned record contains the authenticated request ID, status and permitted body. The output slice length follows from the production call with `&mut response[10..]` and the checked frame sizes.

`run_model` calls the ordinary public scheduling driver. After a matched receipt, a stop before the receipt, or a refused receipt, the proof identifies the same sealed model call and its original enrollment. A matched receipt accounts for the framed digest of that particular ciphertext. The other two outcomes leave different input histories. On earlier returns the invocation count stays between zero and one. [Issued service](../transparent-issued-service/README.md)

The same typed producer runs behind the causal participant in `resume_model`. The peer retains its private request while the public participant emits an authorized header prefix. A complete delivery with reciprocal session keys and first-use AEAD correctness binds the opened input and private reply to that exact call. `private_native_agreement` then identifies the private reply and sealed record with the captured answer for the honest client’s own request. The equality covers this addressed byte projection. V1 scheduling, the availability of a legitimate protected endpoint, AEAD correctness and the capture assumptions are recorded separately. [Causal participant](../causal-issued-application/README.md)

For two reached model calls, the public capacity, model, workspace shape, private input and **actual returned status** determine whether the record comparison applies. When the reached keys and scheduled cut also align, the directed bytes and addressed private record agree. The finite weighted theorem bounds every test of those observations by the mass of uncovered pairs. It requires the joint law as input.

For a successful call, `native_agreement` compares the record with a native inference capture on the same packed BF16 model, authenticated input and verified workspace shape. The release bound supplies the output extent through the invocation. The existing deterministic text theorem makes the full successful record equal across the two computations. Rejected or cancelled requests carry their own status and an empty body. A corresponding native execution trace, the primitive contracts and the native arithmetic model remain explicit premises. [Native application result](../model-decoder/APPLICATION-RESULT.md)

The ordinary Rust fixture uses the selected full Qwen3 weights, the production workspace constructor and pinned Snow. A peer with fixed public test coins opens the service response. The successful case requests eight tokens for `What is 2 + 2?` and compares the entire returned record with the previously recorded answer `2 + 2 = 4.`. The other cases exercise a malformed inference envelope, cooperative cancellation, a stop before sending a request to the producer, a stop after the response and a short receipt. The fixture uses an intentionally invalid development evidence marker. It supplies no deployment attestation. [Independent reference answer](../receipt-interruption-replay/README.md)

Run the following in the repository with the pinned Rust and Verus tools, the offline dependencies and the packed model. Set `TMPDIR` to a scratch volume with room for the build.

```sh
source scripts/env.sh
python3 -B proof/issued-model-handler/check.py --weights /path/to/weights.bf16 > /tmp/issued-model-handler.json
cmp /tmp/issued-model-handler.json proof/issued-model-handler/evidence.json
```
