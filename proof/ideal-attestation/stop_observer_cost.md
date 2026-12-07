# Cost of the public stopping observer

The verified adapter takes a borrowed archive of typed public transfers and a selector for kind, phase, destination, occurrence and an optional first payload byte. It constructs the selector and the final vote polarity, then returns the original `Matches` rule’s answer in that polarity. It also returns the length of the observed prefix and the original rule and terminal flags. A stop on the empty prefix, an explicit terminal token, and a simultaneous rule and terminal stop have the same semantics as the original monitor.

## What incurs cost

Let `n` be the number of transfers observed. Let `T(n) = n(n+1)/2`. The verified Rust adapter returns the following counts.

| Operation unit | Count |
| --- | --- |
| Construct the lifted program from its five selector fields and vote polarity | 1 |
| Invoke the prefix predicate, including its loop setup and final threshold test | n + 1 |
| Borrow a prefix slice | n + 1 |
| Visit a token in a predicate scan | T(n) |
| Inspect a payload byte | 0 with the probe disabled. With it enabled, a nonempty token at one-based position j contributes n − j + 1 reads |
| Observe a new token and check its terminal flag | n |
| Compute the final vote and return the result | 1 |

The empty prefix gets its own predicate invocation and borrowed view. The rule rescans every element of each subsequent prefix, including the final prefix on a terminal observation. `Matches` checks the first payload byte before its metadata conjunction, so a nonempty token with mismatched metadata still incurs a byte inspection when the probe is enabled. Each visit unit covers the fixed selector/length checks, at most three metadata comparisons, match bookkeeping and its loop work. A view is a borrowed slice descriptor. The adapter copies zero token references and zero payload bytes to construct it. This accounting starts at the typed archive boundary.

The existing Python archive reader passes `tuple(history)` to each predicate. On the same cut, those tuple constructions copy exactly `0 + 1 + … + n = T(n)` references. A list append also occurs once per observed token. An implementation using that path must separately price the tuple copies, allocation, list growth, and any archive construction or serialization. The native replay verifies the Python prefix and counts against the checked Rust observer. Its fixture decoder materializes a complete archive before the observer runs.

The uniform token ceiling must cover all executions admitted by a proposed computational claim. The executable requires the input length to fit its target’s `usize`, the number of checks to fit `u64`, and the triangular visit count to fit `u64`. On the pinned 64-bit target the exact largest length is 6,074,000,999. Its triangular count is 18,446,744,070,963,499,500. One more token exceeds the counter capacity. Verus proves this characterization and the evaluator tests both boundary values arithmetically.

## Packet runtime

The interval theorem applies the existing packet runtime proof to seven charge classes. The common-unit price for each class must bound its actual average unit cost, or uniformly bound the underlying operations across the selected domain. The price for program construction includes creating the six-field lifted program and initializing its counters. It is charged once per invocation of this adapter. Executing another public test on the returned prefix or compiling a different test requires its own bound.

The caller supplies a separate upper bound for the rest of Adversary & Environment in the same units. This includes the initial setup, capture or decoding and public projection, other host and vote logic, and any costs of the concrete implementation outside the seven classes. The remaining work and the observer bound together must fit the selected challenger cutoff on all applicable traces and both arms. Cycle, wall-clock or machine-code conversion needs evidence for the supplied prices and code path. The arithmetic fixture uses declared rational prices without assigning real-world timings.

The evaluator fills the `time` interval of the existing signed packet resource template when its upper bound is unassigned. When the caller supplies an interval, it checks that the computed workload fits the existing upper bound and retains both endpoints. This preserves lower-bound contributions from signed coefficients. The other packet resource coordinates, primitive bounds, and the computational admissibility of the chosen public observation remain application premises.

The cost JSON has four fields. `token_cap` is a nonnegative integer, `payload_probe` is a boolean, `unit_upper` maps each of `compile`, `predicate`, `prefix_view`, `scan_visit`, `payload_read`, `arrival` and `vote` to an exact nonnegative rational string, and `remaining_adversary_environment_upper` is another rational string. Use a true probe flag for a family that may inspect payloads.

```bash
source scripts/env.sh
python3 proof/ideal-attestation/check_stop_observer_cost.py --verus "$ZDR_VERUS"
python3 proof/ideal-attestation/stop_observer_cost.py costs.json --packet packet-resources.json
```
