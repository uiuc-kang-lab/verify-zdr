# Detached caller retirement in two signed Nitro exchanges

The launcher enrolled the live Docker wrapper's socket identity and enabled its pinned inherited user instruction counter before provisioning either guest. The caller and its descendants then performed the actual private submission and verified the signed result. Both public synthetic fixtures used the same caller executable, the same origin and service images, a fixed-byte outer Python relay and the native serial service relay. Each Nitro run used fresh guest identities and a fresh host-selected challenge bound into the completion signature. [Capture and filters](../detached-caller-pmu.md) · [Signed replay](verified.json)

| Fixture | Caller at proxy birth | Caller from proxy birth to signed receipt | Launcher from proxy birth to signed receipt | Launcher and caller from proxy birth to signed receipt | Caller from enrollment to wrapper exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Admitted | 0 | 53,517,868 | 35,659,959–37,408,419 | 89,177,827–90,926,287 | 112,497,997 |
| Refused | 0 | 53,379,625 | 35,664,184–37,406,176 | 89,043,809–90,785,801 | 112,447,345 |

The refused caller retired 138,243 fewer instructions by completion and 50,652 fewer through wrapper exit. The public origin offers measured 4,670 and 4,669 bytes, and both upstream offer lengths and session challenges differed. These two trials therefore leave the causal contribution of the private fixture unresolved. The joint launcher and caller intervals overlap.

The byte cuts bracket origin completion between forwarding the last request byte and receiving the first response byte. Equal caller readings across both markers fix the caller component at every cut between them. The launcher's event sweeps bracket its concurrently running tasks. The host supplied the PMU records, which the replay joins to the independently verified guest signatures by challenge, launch identity, boot, process lifetime and marker order. Guest user instructions, kernel work, other host tasks and elapsed time are outside these sums. [Source-order pins](source-order.json) · [Verus count bounds](../host_counter_prefix.rs)

The collector exited successfully in both epochs and confirmed that both new enclaves terminated. CPU pool `1,33`, online CPUs `0,2-32,34-63` and zero small hugepages were restored. [Admitted host record](admitted/host.json) · [Refused host record](refused/host.json)

Collect fresh arms with `private_completion_hardware.py collect` and the options `--count-detached --receipt-cuts --fixed-relay --native-serial-service --response-prefix-cut` under `host_task_lifecycle.py capture --count-user --birth-sweeps`. Rebuild the three relying-party verifiers with the enrolled service and private-completion build scripts. Replay the stored pair from the repository root:

```sh
python3 -B proof/v3-oblivious-inference/private_detached_completion_pair.py \
  proof/v3-oblivious-inference/detached-caller-pmu-fixture \
  /path/to/verify-private-ingress /path/to/verify-public-offer /path/to/verify-private-completion
```
