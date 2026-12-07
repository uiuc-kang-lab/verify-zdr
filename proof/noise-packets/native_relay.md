# Native relay correspondence with the application scheduler

Seven recorded ARM64 executions replay on the erased Rust application scheduler. Each execution uses one `Scheduler<SnowGame, Cofactor, Sha>` with two simultaneously enrolled contexts and two attempts. The original service occupies context 0 and the frame-qualified service occupies context 1. The checker consumes the native relay transcript in its recorded order and compares every emitted byte, every relay write size, the private client results, the final worker verdicts and the four endpoint socket byte totals. [Native executions](../model-decoder/interleaved_peers.md) · [Machine-readable replay evidence](native_relay_evidence.json)

| Guest CPU | Native schedule | Original client | Frame-qualified client | Service verdicts |
| --- | --- | --- | --- | --- |
| `max`, `cortex-a53` | Honest | Cancelled, status 2 | Rejected, status 1 | Both accepted the matching receipt (`ff`) |
| `max`, `cortex-a53` | Crossed responses | Authentication failure | Authentication failure | Both observed EOF waiting for a receipt (`03`) |
| `max`, `cortex-a53` | Crossed receipts | Cancelled, status 2 | Rejected, status 1 | Both rejected the other session’s digest (`04`) |
| `max` | Concurrent model answers | `2 + 2 = 4.`, status 0 | `2 + 2 = 4.`, status 0 | Both accepted the matching receipt (`ff`) |

Across the seven executions, 66 frames carried 2,892 bytes. The relay made 986 writes, which the scheduler consumed in 1,052 reads. Nine altered observations were rejected, including a changed response tag, a different write partition of the same bytes, a fabricated private result after authentication failure, and a changed model answer with the original status and length.

## From sockets to addressed operations

The checker pins the 213-item scheduler evidence and the vendored Snow game evidence, stages their verified sources and compiles the erased Rust interfaces against the application lockfile. It changes only the test game’s deterministic key and prologue inputs. For each case and context, SHA-256 of `native paired session <case>/<context>/<role>` supplies the responder static secret, initiator ephemeral, responder ephemeral and full 32-byte binding. Snow performs the NK handshake, derives the directional keys and authenticates the request and response at nonce zero. Both clients use the same all-zero application request ID. The per-context responder and per-attempt initiator hold distinct channels. [Frozen scheduler](protected_receipt_work_evidence.json) · [Snow game](snow_traffic.rs) · [Replay source](native_relay_vectors.rs)

At each native emission the addressed scheduler writer produces the complete framed flight, request, response or receipt. The checker compares all four header bytes and all payload bytes to the recorded `frame`. At each relay delivery it takes the previously generated frame from the recorded origin and passes its bytes to the recorded destination. The relay writes three bytes at a time, with a shorter final write when needed. Its second write straddles the four-byte frame header. The scheduler reader requests the last header byte first and receives the remaining two bytes at the next body read. Each replay preserves every relay write boundary and all byte order. The native socket observations give aggregate successful syscall byte counts. Kernel buffering may merge or split relay writes before a guest `recvfrom` returns. [Native relay implementation](../model-decoder/check_interleaved_peers.py) · [Replay checker](check_native_relay.py)

A server response requires a successful Snow opening on the addressed server. The fixture passes the opened request to the production request validators, gate and response encoder. A closed cancellation descriptor, rejected UTF-8 or the known eight-token model result supplies the completion in these fixtures. On the client, the production `validate_response` checks a successfully opened record against that client’s ID. Only a successful private decision enables a receipt. The fixture retains the validated status and record until that client's receipt write and flush complete. The server dispatch uses the scheduler’s observed receipt path. Each dispatched receipt causes SHA-256 over the addressed server’s complete retained response ciphertext, excluding its frame header, and a 32-byte comparison. The native EOF path closes the service before this dispatch. [Production validators](../../tee/boundary/src/records.rs) · [Response encoder](../../tee/boundary/src/composition.rs) · [Receipt observation](service_receipt_observation.md)

These are finite executable comparisons for the recorded relays. The Rust fixture supplies the handler result and exercises the private gate directly on the shared scheduler. The native model report records the two actual Qwen inferences. Arbitrary schedules, OS timing, other prompts, hardware behavior and an operator’s attested release require separate evidence. The single-conversation proof separately establishes private ownership and delivery through its restricted ticket API. [Native model report](../model-decoder/interleaved_model_answers_evidence.json) · [Private ticket proof](protected_conversation.md)

## Replay

From the repository root in Bash, run the following with the repository toolchain and cached Cargo dependencies. The checker accepts fresh native results through `--case-report` and `--model-report`.

```bash
source scripts/env.sh
python proof/noise-packets/check_native_relay.py > /tmp/zdr-native-relay.json
cmp /tmp/zdr-native-relay.json proof/noise-packets/native_relay_evidence.json
```
