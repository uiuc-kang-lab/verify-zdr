# Registering an ordinary corrupt client before the mixed run

A reservation names an existing corrupt roster ID, its callback, the request ID, response profile and limit. Provisioning consumes that reservation and the ordinary client’s retained Noise initiator channel. The channel has a fresh receive direction and one recorded outgoing request with the reserved request ID. The resulting trial configuration installs the channel’s receive key and previous private state only at the reserved ID, arms its callback, and preserves the honest/corrupt registration and private recipient map. Commands for every other ID keep their prior encoder and invocation semantics. [Provisioning and registration](registration.rs) · [Existing mixed actors](../padded-mixed-wait-application/actors.rs)

The original mixed experiment starts at the enrolled configuration’s initial state and empty history. An arbitrary prefix that neither commands this ID nor enqueues private mail for it leaves its callback ready. At its first addressed command, a successful read on the retained channel supplies the exact authenticated record to the authorizer and callback. The algorithm receives its original private state and request ID. The mixed round publishes its returned output and updates only its saved entry. Its next state retires the receive key. Later calls with an empty inbox pass no authenticated result, even on a replay of the same frame. The existing FIFO still takes priority when a different private delivery is pending. For arbitrary stopped runs, the original host, environment, timed world, state replay and final observer operate on this same configuration. [Prefix, read, round and stopped-run proofs](registration.rs) · [Authentication and validation](../padded-corrupt-peer-callback/peer.rs)

The source theorem is conditional on the physical provisioner delivering the named party’s own retained channel from the intended offer, connection and epoch. The command’s public ciphertext must be the received frame’s body. These identity and delivery assumptions do not include a proposed plaintext or callback output. In the mixed numerical bound the result specializes the fixed-config theorem to each enrollment. Averaging over random enrollment would additionally require a common setup law and bounds valid for that law; this article does not assert independence between the registered key and honest worker tapes. Native error scheduling, resource failures and wall-clock costs retain their separate obligations.

The native replay reserves one of two entries before creating its ordinary Snow NK initiator, sends the named request on that transport, and returns a running roster. Its responder decrypts the request and constructs a response using its actual record ID and prompt bytes. For both original and padded profiles, an unknown ID is refused, an unrelated callback runs with its own saved state, the enrolled callback receives the authenticated record, and a repeated command receives no record. [Native roster](native_run.rs) · [Cases](vectors.rs) · [Native receipt](native-evidence.json)

## Reproduce

Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the pinned Verus executable (or native wrapper) and tool directory. The checker rebuilds the boundary and roster, recompiles the joined crate with `--no-cheating`, and runs semantic substitutions. The native replay uses Rust 1.100.0, vendored Snow and the cached packages in the release lock.

```sh
python3 -B proof/padded-corrupt-run-registration/check.py > /tmp/registration-proof.json
cmp /tmp/registration-proof.json proof/padded-corrupt-run-registration/evidence.json
python3 -B proof/padded-corrupt-run-registration/native.py > /tmp/registration-snow.json
cmp /tmp/registration-snow.json proof/padded-corrupt-run-registration/native-evidence.json
```
