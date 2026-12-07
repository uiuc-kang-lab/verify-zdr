# Receipt activation after an exact-fill response read

The selected client reads a fixed 61,474-byte framed response before attempting its receipt write. The joint observer can read exactly that many bytes and still have a phase-4 cursor. Its next positive-budget read produces an empty fragment with an end indication and advances the cursor to phase 5. The live TCP connection may remain open. The proof identifies this boundary from the addressed cursor, the observed frame and its header. The empty-fragment result uses a faithful observed prefix and correctly framed worker views. [Client socket completion](../padded-socket-completion/README.md) · [Public reader](../padded-simulator-reader/README.md) · [Ordering proof](order.rs)

## Comparing two orders

In the original joint schedule, a response-boundary probe followed by a client receive produces the same probe result as a client receive followed by that probe. The chronological public logs always differ because the read and delivery rounds exchange positions. Comparing the receipt results by action gives a more precise answer. [Original schedule](../padded-joint-schedule/schedule.rs) · [Two-action theorem](order.rs)

| Comparison | Exact condition for a difference |
| --- | --- |
| Public receipt result or final cursor, queue, observed-frame and confirmation data taken together | The probe addresses the receipt socket, the full receipt address matches the registered worker and published view, and this address has no earlier writer decision. |
| Private receipt output | The condition above holds, the selected receipt writer completes, and the addressed queue contains a record awaiting receipt. The delivered record is that entry’s genuine reply. |

A fresh eligible receive records a writer decision even on a writer failure or when there is no pending record. An unregistered address or an already recorded writer decision yields a refusal. [Receipt transitions](../padded-joint-schedule/ideal.rs)

## Comparing worlds on one adaptive schedule

The early-receipt world retains the same read actions, observer cursor, signals and round history convention. It permits a client receive at the fixed-size boundary immediately before the observer’s end probe; the receipt transition itself uses the original queue and delivery plan. All other actions use the original transitions. Starting from the same state with the recorded launch count equal to the cursor count, two bounded executions have identical joint histories exactly when the original path never schedules a fresh matching receive in that interval. When it does, the first difference occurs on the public receipt row. Both public and private output may change on that row; the original V2 first-difference function checks public output first. The host may choose later actions from the public history. [Adaptive and weighted theorems](order.rs) · [Original joint game](../ideal-attestation/joint_environment.rs)

For a finite law of matched initial pairs with empty histories and no launched workers, common host and environment, and one tester, the V2 joint loss equals the total row weight of those paths. Either tester’s acceptance count is at most the other count plus that weight. Dividing by a positive total weight gives the corresponding probability bound. A schedule that always completes the observer probe before a fresh eligible receive incurs zero loss from this change. Applying the result to a deployment requires a coupling from its receipt activation and observation schedule to these two models and a bound on the resulting path weight. The theorem leaves operating-system timing and unmodeled runtime events as deployment obligations.

Run `python3 -B proof/padded-exact-fill-order/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS` in the repository’s pinned verifier environment. The checker compiles the graph with strict verification and requires rejection of changes to duplicate handling, private writer completion and cross-socket ordering. [Checker](check.py) · [Verification receipt](evidence.json)
