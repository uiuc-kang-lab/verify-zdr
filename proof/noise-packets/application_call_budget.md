# Application calls over a complete schedule

For every finite prefix of the addressed application scheduler, let `E` be the configured responder-epoch capacity and `A` the client-attempt capacity. Starting with the scheduler's empty game log, the number of recorded application calls is at most **`min(K, 3C + 2E)`**, where `K` counts scheduling operations and `C = A` if at least one epoch is permitted, or zero otherwise. The bound applies to the actual log of the game owned by the scheduler. A submission whose result is silent still consumes its port. [Log and budget theorem](application_call_budget.rs) · [Finite schedule execution](application_budget_schedule.rs)

| Address in the log | Counted application ports | Maximum calls |
| --- | --- | ---: |
| One client attempt | Finish handshake, send request, receive response | 3 |
| One responder epoch | Receive request, send response | 2 |
| One of those ports at one lane identifier | Its own submission | 1 |
| One scheduling operation | Any application port | 1 |

Every recorded row has a channel matching its input. For each port and lane, the proof bounds the number of rows by the corresponding single-use slot's spent bit. It also bounds each channel's total by the query count in the same underlying driver. The driver's retained spent slots prevent retries, refusals, late feedback, new handshakes or interleaved connections from replenishing an earlier allowance. The port partition counts all application rows, including Finish and all four protected traffic directions. Unmatched responders can emit the public second flight and then close. Their protected ports remain unused. [Query driver](QUERY-BUDGETS.md) · [Scheduler transitions](APPLICATION-SCHEDULER.md)

The staged article strengthens the existing nested invariants and proves that the constructor's public capacities agree with the limits of the owned driver. Its erased proof changes preserve the scheduler's executable methods. The additional schedule entry point executes a finite list in order through the public bootstrap, first-flight and application operations. Read-only status and window queries preserve the entire state. A replay may also begin from a valid nonempty scheduler, in which case the number of **additional** log entries is at most the supplied number of operations. The proof covers the selected scheduler and its game interface. A bound on a deployed socket experiment additionally requires correspondence between its operations and this scheduler. [Original application scheduler](application_scheduler.rs)

To reproduce the recorded strict verification, Rust execution and semantic mutations, run from the repository root.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_application_call_budget.py > /tmp/application_call_budget_evidence.json
diff -u proof/noise-packets/application_call_budget_evidence.json /tmp/application_call_budget_evidence.json
```

The fixture reaches all ten ports for two clients and two responder epochs, once by individual steps and once by replaying the whole schedule. It checks every observed port/lane for uniqueness, retries terminal lanes, and exercises zero epochs with a maximum client-attempt capacity. The mutations lower the symbolic client allowance to two, charge distinct responder epochs to session zero, and allow an extra send inside one scheduling operation. [Rust schedules](application_budget_vectors.rs) · [Checker](check_application_call_budget.py) · [Verification evidence](application_call_budget_evidence.json)
