# Combined native relays with detached caller counters

The collector ran the same signed private-completion service and origin with both host relays using the pinned native byte-transfer loop. The detached caller had a separate inherited user-instruction PMU. Fresh two-guest lifetimes served each public fixture. The launcher prepared the caller before proxy birth and read the fixture after that opening. Four causal receipt markers were recorded for each successful exchange. [Native loop and instruction counts](../native-serial-service.md) · [Caller PMU scope](../detached-caller-pmu.md) · [Signed receipt ordering](../signed-receipt-order.md)

The native helper's successful trace costs 30 instructions per call and 20 per transferred byte. Disjoint host roles execute the inner and outer helpers. The report subtracts their exact full-session prices from the measured launcher-tree interval and retains every other host instruction as residual work. At the qualified receipt, the last request byte and first response byte constrain the outer helper's own cumulative retirement to an interval 51 instructions wide. That bound covers only the outer native helper under same-stream grants and the enrolled origin's source order. The independent launcher and detached caller PMUs provide intervals for the broader host observation. The guests require separate accounting. [Combined report](verified.json) · [Source enrollment](source-order.json)

## Retired user instructions

The opening is the service proxy birth and the closing cut is the first recipient teardown CLI birth. The detached wrapper exited within the cut. In both arms, Docker CLI and enclave manager roles retired zero measured user instructions during this interval.

| Opening through teardown | Admitted | Refused |
| --- | ---: | ---: |
| Launcher root | 5,021,995 | 5,019,567 |
| Serial service proxy | 1,372,574 | 1,244,297 |
| Whole launcher tree | 6,394,569 | 6,263,864 |
| Outer native helper | 858,930 | 858,930 |
| Inner native helper | 240,030 | 239,990 |
| Launcher tree outside both helpers | 5,295,609 | 5,164,944 |
| Detached caller | 112,196,267 | 112,228,107 |
| Launcher plus detached caller | 118,590,836 | 118,491,971 |

The public service offer contained 4,670 bytes for admitted and 4,669 for refused. One additional byte passing through both native inner copies accounts for the entire 40-instruction difference between their helper counts. The residual launcher work differed by 130,665 instructions. The proxy contributed 128,277 instructions to the difference in the full launcher tree. Between the outer request and response markers, the proxy retired 1,303,368 instructions for admitted and 1,174,822 for refused. The other two phases together offset 269 instructions of that difference. The PMU records localize the variation to this protocol phase while leaving its cause unresolved.

| Opening through origin signing | Admitted | Refused |
| --- | ---: | ---: |
| Outer native helper | 199,306–199,357 | 199,306–199,357 |
| Launcher tree | 1,823,005–3,365,079 | 1,822,457–3,235,374 |
| Launcher tree outside the outer helper | 1,623,648–3,165,773 | 1,623,100–3,036,068 |
| Detached caller | 53,280,591 | 53,271,350 |
| Launcher plus detached caller | 55,103,596–56,645,670 | 55,093,807–56,506,724 |

The previous signed pair used the native inner relay and a Python outer relay with the same caller instrumentation. Its launcher trees retired 155,639,087 and 155,643,382 instructions through teardown. Changing the outer relay reduced the measured launcher work to about four percent of those totals on these fixtures. A proof for all admitted and refused inputs still requires an argument for the remaining work. [Previous pair](../detached-caller-pmu-fixture/verified.json)

To collect on the qualified Nitro host, use `private_completion_hardware.py collect --native-outer --native-serial-service --count-detached --response-prefix-cut` on each public arm with fresh enclave lifetimes. Replay the archive in the pinned proof environment:

```sh
python3 -B proof/v3-oblivious-inference/private_detached_completion_pair.py --native-outer \
  proof/v3-oblivious-inference/native-outer-caller-fixture \
  /path/to/verify-private-ingress /path/to/verify-public-offer /path/to/verify-private-completion
```

## Excluded qualification attempt

The first admitted caller independently verified its signed completion, and the host restored both enclave allocations, the original CPU pool and online CPUs, and the hugepage allocation. The launcher trace failed strict per-lifetime exit replay. Recipient manager task 2731050's cloned task 2731183 had a ptrace exit notice of 0 and a final wait status of 2816 (normal exit code 11). The manager itself reported 2816 both times. The retained format has no thread-group identifier to resolve the discrepancy. The archive retains the original raw trace, host report, signed-action evidence and transfers alongside the rejection. The qualified-pair counts use only the two accepted captures. [Rejected capture](diagnostics/admitted-attempt-01/host-lifecycle.raw.json) · [Diagnostic replay](../rejected_completion_capture.py)

The accepted admitted retry's serial proxy reported its final exit notification immediately after the teardown birth cut. Both hardware samples bracketing that cut already equaled its terminal count of 1,372,574 and the proxy exited successfully. Monotonicity therefore gives zero user instructions after the cut. Lowering either the early sample alone or both samples by one still permits a valid lifecycle trace and causes the exchange verifier to reject the cutoff. [PMU zero-tail theorem](../host_sweep_bounds.rs) · [Counter verifier](../private_completion_counts.py)
