# Peer reads during an outstanding application send

A request or response can reach its peer while its sender is still inside a native write. This adapter keeps the sender’s last returned count, the reached kernel acceptance count and the peer’s observed count separately. The reached count can advance several times during one call. The peer may then read beyond the last sender return, up to the reached count, on the same registered socket and direction. [Adapter and theorems](overlap.rs)

| Reached operation | Evidence and state change |
| --- | --- |
| Begin an outstanding send | The retained stock endpoint is writable. The selected direction of a legal relay history agrees with both raw stream histories and the current frame offsets. |
| Kernel accepts bytes | The existing relay sends from the remaining original ciphertext at the reached offset. The accepted bytes enter the ordered journal immediately. The native sender count and peer cursor stay fixed. |
| Native peer read returns bytes | The adapter compares the real returned count and bytes with an actual receive from the selected relay direction. On agreement it returns those bytes, advances the peer cursor and proves the original roster answer and next cursor at that transfer length. A disagreement retains the native bytes as an unmatched observation and closes the comparison. |
| Peer operation is pending, interrupted or closed | Pending preserves the whole state. Interruption preserves both cursors. Returned zero or error closes the peer side while allowing the outstanding send to return later. |
| Sender is still pending or the execution stops | Pending preserves the flight. Stopping returns both native streams, the reached journal and both reached offsets, including any read-ahead. It drops custody of the application endpoint. |
| Native sender returns | The original physical writer supplies its actual disposition and count. If its returned total equals the journal’s reached count, the adapter advances the original buffer cursor by the already observed peer bytes. The journal and peer stream are unchanged. A disagreement returns the physical streams, journal and native disposition without issuing a continuation. |

For example, suppose a call starts at frame offset 10. The kernel accepts five further bytes, and the peer has read through offset 13 before the send returns. A native return of five reconciles at sender offset 15 and peer offset 13. Only the original write return updates the raw sender history. The journal already contains the five bytes, and reconciliation performs no second peer read. If a returned interruption, zero or failure claims no progress, reconciliation succeeds only when the journal has accepted zero new bytes for that call. A matched full write still awaits the original flush. [Original physical publication gate](../padded-physical-publication/README.md)

## Physical premise

The two native raw endpoint contracts describe individual returned calls. Independent raw objects cannot determine whether an unreturned write has already crossed into a particular kernel socket queue. The joint premise binds a single outstanding offer, its socket epoch and direction to one ordered journal. Each reached acceptance step supplies a budget for that point in the internal execution. The peer check uses only bytes that are already present. When the sender returns, the journal for that offer must have advanced by exactly the return count, or by zero for a native error or interruption. The adapter dynamically distinguishes agreement from a conflicting observation. Its acceptance and read interfaces take no future return count. [Ordered relay](../multiplexed-session-relay/relay.rs) · [Native stream contract](../../tee/boundary/src/stream.rs)

The ordered journal gives a concrete witness for the earlier physical interval theorem, including cuts that stop permanently. The measured prefix provider remains unchanged. This comparison covers one outstanding writer on the selected direction. Relating internal budgets to a deployment kernel, simultaneous writers sharing the same directional stream, or probability laws over schedules requires additional evidence.

## Reproduce

The checker authenticates the physical-publication receipt, rebuilds native exports and compiles the joined source under strict Verus. Its controls perturb actual accepted counts, socket routing, peer bytes, call-return order, settlement and cursor accounting. [Checker](check.py) · [Receipt](evidence.json) · [Toolchain setup](../padded-rank-joint-law/README.md#reproduce)

```sh
source scripts/env.sh
python3 -B proof/padded-overlapping-publication/check.py > /tmp/overlapping-publication.json
```
