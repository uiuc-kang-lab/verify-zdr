# Traffic oracle budgets for the packet scheduler

The ordinary scheduler charges one input when it invokes the initiator, responder or application backend. A silent first flight, a responder that returns no flight, and an application call that returns `Out::Silent` each cost one input. An unavailable lane and a refused dispatch cost zero. A partial read, failed flush or receipt decision retains every earlier charge. The executable meter keeps seven integers. The addressed call sequence used to verify them is ghost state. [Source instrumentation](stage.py) · [Meter](meter.rs)

| Array index | CryptoVerif input | Scheduler call |
| --- | --- | --- |
| 0 | `c_N_init_recv` | Initiator receives a response |
| 1 | `c_N_init_send_config` | Initiator submits a request |
| 2 | `c_N_resp_recv` | Responder receives a request |
| 3 | `c_N_resp_send_config` | Responder submits a response |
| 4 | `c_config_initiator` | Initiator asks for a first flight |
| 5 | `c_init2resp_recv` | Responder receives a first flight |
| 6 | `c_resp2init_recv` | Initiator receives a second flight |

The verifier propagates the exact sequence through the first-flight stream, the session pool and each owning lane. Its conclusion for ordinary `Scheduler::perform` says that one scheduler step either preserves the entire sequence or appends one call on the port permitted by the operation and the lane’s entry state. A scheduled read of a complete frame still needs a subsequent dispatch. Setup has its own three input ports in the original game. The two receive cost expressions contain the seven traffic counts above. [Transition contracts](contracts.py) · [Original game mapping](../noise-packets/query_resources.py)

## Enforcing a bound before the run

`Quota::new(game, epochs, attempts, quotas, commands)` installs the seven quotas and an optional command limit before executing any operation. `tick` accepts the ordinary `Scheduled` operation. On admission it invokes the same concrete scheduler entry once and returns its result in `Some(PublicStep)`. The caller can adapt to that result and to the original read-only scheduler queries. When the next operation could charge a port whose quota has been reached, or when no commands remain, the wrapper returns `None` before entering the operation. Subsequent ticks return `None` and preserve the scheduler. A charged port can reach its quota while unrelated ports and local I/O continue to run. Every admitted scheduler operation, including a refusal, consumes one available command. [Pre-step gate](quota.rs)

Eligibility for an initiation or responder dispatch is conservative. An exhausted first-flight quota can stop a retry on an unavailable lane before the kernel would refuse it. A conditional execution of an existing ungated policy through this gate therefore needs prefix and stopping agreement, or a proof that no such cutoff occurs along that policy’s reachable support. Results and status exposed by this API belong to the reduction-facing scheduler. A deployed host policy needs its own correspondence to that interface.

## From a governed run to a receive cost

For E epochs and A attempts, C equals A for positive E and zero otherwise. Each port count is bounded jointly by its predeclared quota, the optional command horizon, and its existing capacity of C for initiator ports or E for responder ports. The original replication parameters stay fixed at `n_C=max(1,E)`, `n_M=1` and `n_S=max(1,C)`. These replication bounds are parameters of the experiment even when a run stops early. [Per-port and machine bounds](quota.rs)

`authentication_mass` takes a finite weighted law of complete runs. Every positive-weight row supplies its addressed call sequence from a valid scheduler with the common configuration. For each port the theorem takes its maximum across all positive-weight rows. Different maxima may occur on different rows. Zero-weight rows impose no machine-state witness. It proves the maxima fit the enforced caps, then applies the original `auth_tickets::failure_mass` to the covered 10-coordinate assignment and the corresponding nonnegative cost polynomial. The result bounds the total directional failure mass by `min(W, floor(W × numerator / denominator))` for positive total weight W. The staged crate rechecks the exact original arithmetic bodies used by this implication. [Population and ticket proof](probability.rs) · [Original receive-cost theorem](../packet-authentication-cost/tickets.rs)

Application of either numerical bound requires the complete unconditioned game law for one feasible adversary with the original common bit, including each early stop as an outcome. Each forwarded call must realize the indicated game input once with the permitted replication indices, and auxiliary reduction activity must fit the same resource bound. Rows must cover the entire support and mark the corresponding whole-run injective receive failure. Primitive risks must hold uniformly on the original time, size and integer query domain, including the runtime of the actual reduction. The calculator preserves that whole domain and tightens only the outer factors. These premises remain to be supplied for a production deployment. The executable vectors use a deterministic test backend and the numerical tests use explicitly synthetic primitive risks.

## Replay

From a full checkout run the following commands. The checker accepts `--source-root` for a sparse worktree that shares the pinned predecessor files with a full checkout.

```sh
source scripts/env.sh
python3 -B proof/packet-schedule-resources/check.py > /tmp/packet-schedule-evidence.json
cmp /tmp/packet-schedule-evidence.json proof/packet-schedule-resources/evidence.json
```

To evaluate a predeclared quota, use a filled assumptions document from the original cost calculator for the same query, epochs, attempts and optional command horizon. Supply a JSON object mapping all seven port names in the table to unsigned 64-bit counts.

```sh
python3 -B proof/packet-schedule-resources/evaluate.py \
  /tmp/receive-cost.json /tmp/declared-quotas.json --weight 1000000
```

The compiled Rust fixture compares the meter against an independent backend call list after every scheduler input. Its cases include two addressed contexts, a failed first flush, a silent first flight, a silent responder, a rejected Finish, a completed receipt, port exhaustion and command exhaustion. The cost checker independently evaluates each original expression tree at the selected caps and confirms that wide quotas reproduce the previous calculator. [Rust fixture](vectors.rs) · [Replay and semantic controls](check.py)
