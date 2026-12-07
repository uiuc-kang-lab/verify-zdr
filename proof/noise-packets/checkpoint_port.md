# Selected checkpoint for private ledger completions

Fix one public checkpoint byte string before observing the shared ledger. Suppose its model hash is the digest required by the actual client policies for the completions under consideration. For every qualified completion, the verified code establishes one of two outcomes.

- The bytes authenticated by the service loader equal the selected checkpoint. The exact logged response, including its ID, status and body, is permitted for the selected BF16 weights, the original submitted request, and the invoked producer's workspace and completion.
- The loader's actual new input suffix and the selected public checkpoint are different byte strings with the same model hash. The proof retains both strings as the collision witness.

The `qualified` theorem applies per event. The `history` theorem fixes one selection outside the index quantifier and covers arbitrary interleavings and prefixes. Both use the actual pre-invocation handler captured by the private ledger. A failed, cancelled, or rejected inference can have a permitted status response. The theorem grants no delivery or generation progress.

## How model identity reaches the event

`checkpoint_port::load` calls the original `artifact_loader::load` with deployment slot 1. On success, its sealed receipt owns the authenticated model, relates the contents to the exact new suffix of the loader's receive history, and records EOF. The loader can start with an arbitrary earlier receive history.

`approve` runs the original client approval against the supplied nonce, offer and policy. It emits the first flight and returns a token that owns the accepted handshake. The client can pass its first flight to the scheduler before admission. Later, `admit` consumes that same token, compares the loaded digest to bytes 68 through 99 of that exact offer, and compares the public key, binding and first flight with the fresh resident row at the requested slot and calls `Accepted::finish` on that resident's second flight. The receipt retains both the approved client’s completed transport session and transcript and the addressed resident’s matching values. Admission uses the original accepted handshake retained in the token and the matching resident transcript. The actual negotiated limits flow to the original scoped admission.

Only after these checks does `Producer::from_authenticated` construct the model handler from the owned authenticated buffer. The adapter passes it directly to `Ledger::connect`. Each `Handler::invoke` delegates to the unchanged production `Producer::invoke` body. Its verified postcondition preserves the BF16 weights and shape. The ledger's qualification check then records the actual invocation input, returned status and selected bytes. The handler's checked permission predicate carries the loader and approval provenance into the event.

## Replay and scope

From the repository root, select the pinned Verus toolchain and run

```sh
source scripts/env.sh
python proof/noise-packets/check_checkpoint_port.py > /tmp/checkpoint-ports.json
cmp /tmp/checkpoint-ports.json proof/noise-packets/checkpoint_port_evidence.json
```

The replay validates the original ideal-ledger source tree against its published receipt, verifies the decoder, and rechecks the boundary, scheduler, producer and application theorem. It adds two read-only public-session projections in a temporary build. It strengthens the staged production invocation's postcondition without changing its body. It also checks semantic mutations against the affected proof functions. The collision predicate is taken from the accepted selected-checkpoint receipt.

This is a source-level composition. The loader's hash primitive, the client's platform-evidence and crypto primitives, and the production arithmetic model retain their contracts. Release selection, native binary refinement, real platform attestation and service availability have separate evidence.
