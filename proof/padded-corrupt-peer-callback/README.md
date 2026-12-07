# An ordinary corrupt peer’s authenticated callback

At a response-ready handoff, enroll one ordinary Noise NK initiator under a corrupt party ID already present in the mixed roster and its private state map. The initiator retains its channel after sending its request. Its receive direction is fresh. At this callback the existing FIFO for that party is empty. The program selects the response profile, expected request ID, limit, callback algorithm and public command encoding before the response arrives.

The Verus entry point `returned` consumes this seat and reads a complete length-prefixed frame. For the original response profile it calls the boundary channel’s nonce-zero authenticated open and the original response validator. For the padded profile it calls the existing padded endpoint operation, including its request ID, length and zero-padding checks. On success the theorem identifies the result of the original `actors::invoke`. Its callback receives the caller’s existing private state, expected request ID and **exact bytes accepted by that physical read**. Its returned value is the public `Ran` output. Its next state replaces only that party’s entry. [Verified adapter](peer.rs) · [Mixed invocation](../padded-mixed-wait-application/actors.rs) · [Padded receiver](../padded-channel-operations/operations.rs)

The fixed authorizer decrypts the public command’s ciphertext under the 32-byte receive key stored at the enrollment handoff. The private state representation prefixes that key to the party’s previous private bytes. The callback itself receives those previous bytes. The theorem quantifies over callback algorithms, so their output can depend on the authenticated record. The verified functions do not acquire an honest approval grant or publish a private reply through an honest endpoint. [Noise transport](../../tee/boundary/src/noise_nk.rs) · [Record validator](../../tee/boundary/src/records.rs)

The native adapter takes ownership of the registered party’s ordinary Snow transport and local state. It checks the initiator role and zero receive nonce. A successful `read_message` and record validation invoke the callback once with the registered owner, local state and returned bytes. The local replay exercises two independent response profiles with fresh NK pairs and eleven refusals, including a different peer’s receive state, a modified ciphertext, a wrong request ID and malformed authenticated padding. [Adapter](snow.rs) · [Cases](vectors.rs) · [Native receipt](native-evidence.json)

The earlier issued-model run sends the original unpadded records to an unregistered Snow peer. Its archived replay checked success, rejection and cancellation. The optional selected-model staging now moves that same peer straight into the enrolled adapter after the handler returns. The original status, receipt and cancellation assertions still consume its result. This checkout matched the original fixture digest against the archived run and parsed the extended fixture with Rust 1.100.0. Repeating the full model execution requires the pinned 1,192,099,840-byte checkpoint, which was unavailable for this run. [Original returned services and peer](../shared-responder-v2/opaque_selected_vectors.rs.in) · [Historical replay](../shared-responder-v2/anonymous-application-evidence.json) · [Callback staging](selected.py) · [Staged digest](selected-stage.json)

The scope is a single successful callback after explicit enrollment. The original experiment still needs a run-level binding between its corrupt roster ID, its particular physical channel and the public delivery of this ciphertext at that command. The existing `initial`/`policy` have no transition that installs a live channel key into the modeled private state. The historical public-model run alone also supplies no such identity. The original Snow provider, native process scheduling and replay distribution retain their usual implementation and experiment assumptions. The authorizer emits one abstract local work item; relating that charge to native time or cryptographic work requires a cost interpretation. The verified result on successful authenticated reads leaves failure scheduling and later activations open.

## Reproduce

Use the repository’s pinned Verus wrapper and tool directory in `ZDR_VERUS` and `ZDR_VERUS_TOOLS`. The strict checker rebuilds the boundary and native roster exports. The standalone native replay uses Rust 1.100.0, the vendored Snow source and cached Cargo packages from the release lock.

```sh
python3 -B proof/padded-corrupt-peer-callback/check.py > /tmp/enrolled-proof.json
cmp /tmp/enrolled-proof.json proof/padded-corrupt-peer-callback/evidence.json
python3 -B proof/padded-corrupt-peer-callback/native.py > /tmp/enrolled-native.json
cmp /tmp/enrolled-native.json proof/padded-corrupt-peer-callback/native-evidence.json
python3 -B proof/padded-corrupt-peer-callback/selected.py > /tmp/enrolled-stage.json
cmp /tmp/enrolled-stage.json proof/padded-corrupt-peer-callback/selected-stage.json
```

With the original checkpoint and the archived model checker’s dependencies, run `python3 -B proof/padded-corrupt-peer-callback/selected.py --weights .tools/qwen3/weights.bf16` to execute the callback in the original selected-model fixture.
