# Runtime for repeated public stopping decisions

An application experiment can call the one-pass public observer several times. Each invocation has its own selector, terminal marker, vote polarity and stopping point. Let C bound the number of invocations on one run and let N bound the sum of the numbers of tokens they observe. Replaying a token for two observers counts twice. Empty invocations still construct their program, test the initial threshold and vote.

| Operation | Whole-run upper bound |
| --- | --- |
| Compile the selector and vote | C |
| Test the occurrence threshold | C + N |
| Construct a prefix view | 0 |
| Visit a token | N |
| Read a first payload byte | N when any invocation may probe, otherwise 0 |
| Accept a token | N |
| Return the vote | C |

The [Verus theorem](incremental_observer_budget.rs) adds the counters of the [one-pass implementation](incremental_stop.md). Actual per-operation costs can differ across invocations. All costs for a class must fit the supplied common-unit upper price. Any order of invocations satisfying the two whole-run caps is covered. The totals use mathematical integers. Each concrete invocation still needs representable Rust counters and the called adapter's preconditions.

The evaluator takes the weighted sum of the seven bounds, adds the rest of the adversary and environment, and checks it against the time interval in the [sequential packet runtime template](../noise-packets/sequential_packet_calculator.md). An unassigned upper endpoint receives the calculated total. A predeclared interval retains both endpoints, including lower bounds used in signed time expressions. The complete template is validated against its original game, setup and suffix budgets before the 35 time expressions are evaluated.

The caller must establish C and N for every admitted execution in each arm. The scheduler's command cap by itself does not give a token cap. The prices must cover the selected one-pass implementation on the claimed machine. Decoding wire events, collecting or retaining a transcript, any other observer, and all remaining adversary and environment operations belong in the supplied remaining-work bound. The historical prefix rescanner and its Python tuple copies have their [own cost calculation](stop_observer_cost.md).

## Replay

From the repository root, run the strict verifier, semantic controls and signed packet replay.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_incremental_observer_budget.py
```

For a separate application, supply the observer budget and a populated sequential runtime template.

```sh
python3 proof/ideal-attestation/incremental_observer_budget.py observer.json sequential-runtime.json
```

The observer budget has schema `fv-zdr-one-pass-matches-budget-v1`, integer fields `invocation_cap` and `total_token_cap`, a boolean `payload_probe_possible`, a `unit_upper` price for each of the seven named classes, and `remaining_adversary_environment_upper`. Write prices as nonnegative exact rational strings such as `"1/2"`. The [checked example](incremental_observer_budget_evidence.json) runs three independent observer selections over the same archived honest input. They examine 0, 4 and 122 tokens, respectively. The associated prices illustrate the arithmetic. Deployment prices and admissible observation laws require separate evidence.
