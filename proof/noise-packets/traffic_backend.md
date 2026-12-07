# Addressed application queries on the first-flight game

`Sessions::application(id, input)` submits one owned input to the same game instance that generated and received the first flights. The verified contract covers arbitrary interleavings and all `TrafficOracle` implementations satisfying its contracts. Initiator calls use the attempt ID. Responder calls use the context ID. The query driver supplies the full channel, context and session label.

| Input | Game port | Possible output |
| --- | --- | --- |
| `Finish(FirstFlight)` | `c_resp2init_recv` | `FinishOk`, `Silent` |
| `Request(bytes, use_original)` | `c_N_init_send_config` | `Ciphertext(bytes)`, `Silent` |
| `Response(bytes, use_original)` | `c_N_resp_send_config` | `Ciphertext(bytes)`, `Silent` |
| `ReceiveRequest(ciphertext)` | `c_N_resp_recv` | `Silent` |
| `ReceiveResponse(ciphertext)` | `c_N_init_recv` | `Receipt([u8; 32])`, `Silent` |

The interface selects counter zero for traffic and retains the caller’s `use_original` choice on each send. The concrete game adapter supplies that counter. `None` means the driver refused the call. `Some(AppResult)` means it spent exactly the addressed slot and the owned game appended the exact call, input and returned output to its application history. First-flight histories, cursors, buffered read slots and accounting are preserved. The staged first-flight methods also preserve the application history.

The driver records output or abandonment for finish, send and initiator receive. Responder receive remains pending after the submitted ciphertext. Its public output is silent in both cases, so only the responder game state can establish whether a subsequent send produces ciphertext. On initiator receive the public result can carry the game’s 32-byte receipt digest. Network publication additionally requires application-record validation and framing.

The check stages hash-pinned copies of the five original scheduling modules, strengthens their specifications and appends implementations within the original module privacy scopes. Verus rechecks the original executable bodies together with the additions. The first-flight `control` API still accepts setup and handshake feedback. A consuming application scheduler must constrain that feedback to actual handshake outcomes.

The constructive oracle in `traffic_backend_witness.rs` exercises the generic contracts with a deterministic recorder. A concrete Noise implementation needs its own cryptographic refinement to the game. The checker regenerates the selected game and checks its hash and query schedule against the existing CryptoVerif evidence. It verifies 96 items under `--no-cheating`, rejects nine semantic mutations, compiles the erased scheduling code with `rustc` and exercises 36 addressed calls across four schedules.

From the repository root, replay and compare the result with the recorded evidence.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_traffic_backend.py > /tmp/traffic-backend-replay.json
cmp /tmp/traffic-backend-replay.json proof/noise-packets/traffic_backend_evidence.json
```
