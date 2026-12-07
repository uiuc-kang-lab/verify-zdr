# Queued native client cipher observations

One shared packet scheduler can realize the **public issue and return order** of the two observed clients through every delivered instruction prefix. At native encrypt entry the adapter releases the selected client's ordinary `SendRecord` with the supplied record and flag. At decrypt entry it releases the selected client's `Dispatch`. At a matching return it delivers the genuine buffered result for that client's own earlier handle. The two-slot decoder consumes the original controller selections and watched instructions. The queue word is independently decoded from the original arbiter's release and delivery history, including the owner, submitted operation, returned value and prior handle. The verified invariant equates these two ordered words. [Projection](projection.rs) · [Original queue](../overlapping-packet-arbiter/README.md) · [Native monitor](../client-access-monitor/README.md)

| Delivered messages | Pending on client 0 | Pending on client 1 | Cipher work completed by the fixture scheduler |
| ---: | --- | --- | ---: |
| 11 | — | — | 0 |
| 12 | Encrypt | — | 0 |
| 23 | Encrypt | — | 0 |
| 24 | Encrypt | Encrypt | 0 |
| 30 | Decrypt | Encrypt | 1 |
| 35 | Decrypt | — | 2 |
| 36 | Decrypt | Decrypt | 2 |
| 45 | — | — | 4 |

Both CPU profiles supplied the full public word and native watchpoint certificate. At every one of their 46 cuts the executable compares the handles actually waiting, running or buffered on the arbiter to the recorded owner and cipher phase. It also replays each shorter prefix from its initial state. Earlier cuts at live method-entry breakpoints can precede delivery of the watched instruction itself. The 45-message cut includes both clients' later application events. A matched cipher return by itself says nothing about a subsequent native acceptance decision. [Native acquisition](../two-client-access-observation/README.md) · [Receipt](evidence.json)

## Service and cut semantics

`Queue::feed` previews one supplied public token using the genuine monitor. A missing request operand, busy owner, wrong handle, unavailable result or invalid monitor transition leaves both matched frontiers untouched. A retry can consume the same token after a genuine service completion. Every other legal native observation advances the monitor while preserving the queue's cipher edges. The prefix and silence theorems cover arbitrary valid earlier cuts and finite continuations of public selections and observations with zero cipher edges. An empty suffix makes no progress. A run that remains blocked can end at its last matched frontier. [Checked adapter](projection.rs)

`Queue::work` runs the original arbiter on its single owned quota scheduler. It compares the selected direction's actual port count across the call and checks both the buffered application result and the resulting lane phase. The retained row at delivery belongs to the same client session and original operation, and has precisely `Class::Application(true)` on the initiator send or receive port. On the send path the original scheduler records the submitted record and selection flag, and the oracle supplied a ciphertext. On the receive path the ordinary dispatcher submits the retained complete response frame body and the oracle supplied a receipt. The checked source postconditions pass this fact from the actual application oracle through the lane, scheduler, quota, worker and arbiter. The causal service decision may consult a newly delivered native return observation before servicing that handle. This realizes a projection of supplied observations. An autonomous simulator that has to predict when a native caller will return needs an additional timing law. [Source contract extensions](source.py) · [Governed scheduler](../pending-packet-activations/README.md)

`Worker::wire` passes reads, writes and flushes through the ordinary client stream code. It preserves the game call and return histories and their seven port counts. It can still consume a command allowance or stop. With the public fixture, a zero-quota refusal leaves the first send count at zero. A silent send consumes one charge and closes the lane. The first native return remains unmatched at cut 25 in either execution. Withholding the authorized request operand ends the matched prefix at 11. [Executable controls](vectors.rs)

## Native scope and replay

For each public slot the replay reconstructs the five existing honest fixture frames and checks all five SHA-256 values against the earlier native receipt. Its deterministic test oracle checks the supplied first and second flight, request record, and response ciphertext, and returns the corresponding pre-enrolled fixture result. The ordinary scheduler emits the recorded framed request bytes. The fixture supplies the response frame at the recorded outer open entry. Each measured trace supplies public schedules and watched instruction addresses. The fixture also needs separately enrolled operands, public frame contents and role assignments. The test witness is an existence result for these fixed inputs. It does not infer arbitrary protected operands, actual native cipher outputs, complete socket timing, or a hidden native packet order from an instruction word. The lower bound for exact projection of the original internal backend events still applies. [Native lower bound](../native-overlap-projection/README.md) · [Fixture reconstruction](fixture.py)

Using the projection for a security bound requires a joint law for the native public events, operand releases, protected setup, actual cryptographic results and the online scheduler, plus resource and runtime coverage on that law. The fixture ledger includes two first flights, two responder operations, two finishes and the four cipher operations. Its populated rows describe one test schedule. Live operator approval and a production probability remain open.

Run from a full checkout with the pinned Verus toolchain and the fixture's Python dependencies. A sparse checkout can pass `--source-root` pointing to the full pinned sources.

```sh
source scripts/env.sh
python3 -B proof/queued-native-access/check.py --check
```
