# Host retirement during the signed exchange

The counted admitted and refused runs each have 28 host task lifetimes. The host lifecycle order places nine entire lifetimes before the proxy thread is born and seven after teardown begins. Those 16 tasks contribute zero instructions between those two events. The three relay lifetimes fit entirely between the events. Only nine other lifetimes can contribute an unknown partial count. This removes more than 91 billion pre-exchange instructions from the uncertainty about the host's work during each exchange. [Counted fixture](recipient-pair-v2-fixture/counted-host-comparison.json) · [Reproducer](host_exchange_envelope.py)

| Host user instructions | Admitted | Refused |
| --- | ---: | ---: |
| Nine lifetimes completed before opening | 91,082,020,205 | 91,082,022,238 |
| Seven lifetimes starting after closing | 12,425,853 | 12,425,248 |
| Three relay lifetimes included in full | 850,095 | 852,107 |
| Upper bound on nine crossing contributions | 3,655,934,791 | 3,652,253,685 |
| Bounds over the whole exchange bracket | 850,095–3,656,784,886 | 852,107–3,653,105,792 |

The opening is the host kernel's creation event for the adapter's sole proxy thread, event 70 in both recordings. The closing is the first teardown subprocess creation, event 84 for admitted and 85 for refused. In the fixture's host program, the adapter submits the proxy before sending the challenge and fixture selector, receives the signed completion, and waits for the proxy before starting teardown. The two proxy children handle the bidirectional stream. Their counters and the proxy's counter all stop before closing. The tracer can reap a thread later; the last user-mode counter sample supplies the relevant endpoint. The signed completion and service offer authenticate the guest identities and challenge association. Host role assignment, chronology, launch PIDs and counter readings rely on the host kernel and operator. [Host program](recipient_pair_host.py) (fixture revision `d831b9b8`) · [Lifecycle protocol](host-task-lifecycle.md)

The crossing set includes the adapter and the host manager process for each guest. Suppose their per-task PMU **differences** were available at the two cuts. For the complete bracket, add the three differences to the known relay subtotal. Only **55,134** further instructions are possible in the admitted run and **55,098** in the refused run. For any earlier stop within the bracket, the same three differences from opening to stop leave at most **905,229** and **907,205**, respectively, including the partially completed relay work. The archived counters provide lifetime totals. These conditional reductions would require coherent interior samples. They quantify these two recordings only.

The Verus theorem permits any division of the bracket into an observed prefix and a remainder. It derives the host bounds from faithful lifetime counters, task placement and any supplied interval differences. The two-guest physical theorem keeps service and recipient guest-user instruction counts as separate terms. Equality at adaptive stops and both guest counts still require independent evidence. [Formal bounds](host_exchange_window.rs)

The replay takes the same enrolled completion and offer verifiers as the signed terminal comparison.

```sh
archive=proof/v3-oblivious-inference/recipient-pair-v2-fixture
python3 proof/v3-oblivious-inference/host_exchange_envelope.py \
  "$archive" "$archive/guest-image.json" "$recipient_verifier" "$service_verifier"
```
