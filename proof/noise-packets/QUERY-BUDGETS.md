# Query budgets for the public Noise packet driver

The driver schedules the replicated length-dummy NK experiment under two public limits. Let `E` be the maximum number of responder contexts and `A` the maximum total number of initiator attempts across those contexts. Each attempt acquires one existing owner at enrollment and keeps it. Let `C = A` when `E > 0`, and `C = 0` otherwise. A prefix of `K` commands includes enrollments, feedback and refusals. The following bounds hold for both choices of the shared secrecy bit and every ordering of those commands. [Verified driver](query_driver.rs)

| Game inputs | Number of submissions |
| --- | --- |
| Start | At most 1 |
| New context, public prologue | At most E each |
| Configure initiator, receive responder flight, initiator send, initiator receive | At most C each |
| Receive initiator flight, responder receive, responder send | At most E each |
| Seven traffic inputs together | At most min(K, 4C + 3E) |
| All ten inputs together | At most min(K, 1 + 4C + 5E) |

Each per-input count is also bounded by K. `dispatch` charges the addressed input when it forwards it, even if no output arrives. A submitted slot stays spent after success, leakage or abandonment. The bounded runner dispatches through the same interface into a concrete queue. Its queue contains every forwarded call in order, with no duplicate call. The single-command interface permits adapting the next input to previously released public outputs. The caller supplies feedback. Execution against the intended game requires routing inputs to their addressed instances and interpreting the game's actual public outputs. [Verified dispatch and queue](query_driver.rs) · [Interleaving and refusal cases](query_driver_vectors.rs)

The checker binds the ten executable port names to the generated process, its role replications and its four independent application branches. The process uses `n_C = max(1,E)`, `n_S = max(1,C)` and `n_M = 1`. Addresses use one-based indices. An initiator attempt uses its global enrollment index plus one under its owner. Each responder uses session one of its context. An application send or receive uses slot one in its own branch. Responder receive has no public success output. The driver permits a responder send after the receive submission, with no inference about whether the responder authenticated that input. A leaked responder flight closes the lane. [Game generator](prepare_dummy_game.py) · [Port and resource bindings](query_resources.py)

The specialization prints a symbolic maximum of the original secrecy expression over seven integer call counts, each from zero to its proved cap. It substitutes all three replication parameters throughout the expression and its 35 reachable time definitions. This retains the signed collision terms, primitive advantages, message lengths and adversary runtime. For zero traffic budgets the allowed traffic counts are zero. A positive replication parameter still provides the game instance, and supplies no extra submission to the driver. The CryptoVerif result and this specialization apply to a caller restricted to these game inputs and budgets. A deployment advantage additionally needs a joint source-to-game coupling and bounds for the remaining primitive and time terms. [Original packet proof](LENGTH-DUMMY-GAME.md) · [Checked results](query-driver-evidence.json)

## Replay

Install the repository's Verus and CryptoVerif toolchains, then run from the repository root.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_query_driver.py
python3 proof/noise-packets/query_resources.py --epochs 2 --attempts 3 --commands 40
```

The checker strictly verifies the driver, executes the compiled prefix vectors, requires each semantic mutation to fail verification and reproduces the underlying packet proof and its plaintext-disclosure control. The second command emits the full specialized expression. Omitting `--commands` uses only the two enrollment budgets.
