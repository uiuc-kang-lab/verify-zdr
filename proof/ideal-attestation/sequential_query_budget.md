# Finite query budgets for the sequential application

The signed packet expression counts seven traffic input channels. The checked setup loop submits only Start, Context and Prologue. As a result, each signed traffic count is bounded by both its scheduler limit and the number of suffix rounds. The case of a zero setup horizon has zero traffic at every suffix horizon because the public gate cannot open on an empty history.

Let `E` and `C` be the configured epoch and global client-attempt limits, `K` the setup-attempt horizon and `R` the suffix round horizon. Set `B = 0` if `K = 0`, and `B = R` otherwise. Let `S = C` if `E > 0`, and `S = 0` otherwise.

| Signed calculator fields | Verified ceiling |
| --- | --- |
| InitiatorReceive, InitiatorSend, InitiatorFirst, InitiatorFinish | `min(S,B)` each |
| ResponderReceive, ResponderSend, ResponderFlight | `min(E,B)` each |
| Replications `n_C`, `n_M`, `n_S` | `max(1,E)`, `1`, `max(1,S)` |

These per-channel maxima can exceed the realizable number of simultaneously forwarded calls when summed. Each suffix command can forward at most one call. The calculator retains its signed expression and finite parameter domain. The verified `signed_caps` function returns the ten fields in the calculator's sorted order. The receipt compares eight public parameter vectors against the signed projection of the original calculator, including a case near the unsigned 64-bit limit. For example, `E = 80, C = 30, K = 1, R = 2` gives seven traffic ceilings of two and replications `80, 1, 30`.

## Whole-program accounting

For `K > 0`, setup submits at most one Start, `K` Context and `K` Prologue calls. It can issue up to `2 + 5*K` scheduler commands, including local enrollment and feedback. Setup submits at most `1 + 2*K` packet calls in total. At `K = 0`, all these setup counts are zero. The theorem adds at most `B` suffix commands and forwarded calls. The total traffic submissions are at most `min(B, 4*S + 3*E)`. The total calls across all ten channels are at most `min(reserve(K) + B, 1 + 4*S + 5*E)`, where `reserve(0) = 0` and `reserve(K) = 1 + 2*K` for positive K. Each channel remains subject to its original scheduler cap. A silent response still consumes its forwarded call, and a closed handoff adds no suffix calls. A previously enrolled context remains available on a later handoff.

The original calculator's `--commands` applies to the whole program, including setup. A valid whole-program ceiling is zero at `K = 0` and `2 + 5*K + R` otherwise. Invoking that original calculator with `B` separately reproduces the seven signed traffic fields only. Its aggregate, setup and command limits from that invocation cannot be used as whole-program evidence. Mathematical totals may exceed the calculator's unsigned argument domain even when each input fits in 64 bits.

## The application theorem

`sequential_budget::finish` calls the same previously verified prefix-to-suffix implementation. The returned queue obeys the finite envelope for its actual attained state and vote. Its public scheduling commands come from the setup journal and the retained suffix replay. `sequential_budget::execute` applies the result to each source-checked draw. `sequential_budget_application::complete` uses the same two arm laws, public observer and oriented votes as the previous full application theorem. The checker restores its two envelope arguments and compares the complete transfer theorem byte for byte. The finite envelope changes the resource premise for the signed expressions. Exact signed CryptoVerif program and cost agreement, model/deployment laws and real issuer evidence remain external.

Run `python3 proof/ideal-attestation/check_sequential_query_budget.py --verus "$ZDR_VERUS"` in the pinned proof environment. The ordinary typed executions cover zero setup, zero suffix, an early public stop, silence, denial, and returning to the first enrolled context after the second setup.
