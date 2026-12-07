# Predicting an encrypted record’s origin from earlier public sends

The source scheduler now has a public predictor for an incoming request or response. It runs after the addressed receive has been scheduled and before the game backend is invoked. This ordering matters for service receives, whose backend result is silent. The predictor consults the incoming ciphertext and earlier public send outputs. It never takes a private request, service output, transport key, receipt or current oracle result as an operand. The qualification harness retains a public record for each executed application call. A refused call leaves the history unchanged. [Predictor](public_origin.rs) · [Scheduler instrumentation](check_public_origin.py)

An eligible source is an earlier successful send of the same ciphertext in the opposite endpoint's send role and the same responder context. The responder's session index must be zero on the responder side. The returned index identifies the actual send call, including the initiating attempt where applicable. A comparison on a request identifier would not suffice because multiple clients can use the same identifier.

| Public result for an executed receive | Meaning |
| --- | --- |
| `Missing` | No earlier eligible send emitted those bytes. |
| `Unique(i)` | Call `i` is the only earlier eligible send that emitted those bytes. |
| `Ambiguous` | At least two distinct earlier eligible sends emitted those bytes. |
| No result | The requested index was outside the executed history, or the call was not a recognized receive. |

The result for a call is immutable under future history extensions. The scan takes at most one pass over the preceding application calls. If a proved authenticated origin identifies a particular earlier send, the predictor names that index or exhibits two matching sends. Guessing the sender when the inputs are ambiguous would lose the assurance provided by this rule. The filter alone supplies no authenticity or freshness assumption.

## Replay

```sh
source scripts/env.sh
python3 proof/noise-packets/check_public_origin.py
```

The checker instruments the normal scheduler entry point, verifies the history invariant, and exercises interleaved sessions using two Snow peers, identical request IDs and partial frame transfers. The five schedules include intact traffic, crossed requests, crossed responses, and a changed byte in each direction. [Recorded results](public_origin_evidence.json)
