# Bounded FIFO replay at the stopped native cut

The executable `ring_driver::run` drives the original bounded dispatcher and hands the selected returned bytes directly to its public observer. It checks the observer before requesting another notice. The caller supplies a finite notice slice. The loop makes no dispatch or observer publication for its unprocessed suffix. A stop may leave an owned read pending, a sibling connection active, or unread committed bytes in the rings. The result reports the number of processed notices and the sum of the actual byte-copy loop returns for that prefix. [Consuming loop](drive.rs) · [Bounded dispatcher](../bounded-committed-reader/README.md)

A successful positive read publishes the returned portion of the actual mutable scratch buffer. An accepted, qualified EOF for this connection and direction publishes one empty read. A commit, pending issue, half-close or action on a different lane never calls the observer. The `Retained::resume` constructor replays the supplied prior through the original literal adapter and exports the same rule and cut, including an already observed terminal. The rule can inspect its complete retained history on later reads. The included `ByteGate` also gives a constant-storage example that consumes borrowed fragments. The loop starts with drained, correctly registered lanes or can replay public commits into them before the first selected read. The lane association and the existing qualification for EOF form part of its input contract.

## Discrepancy and resource bounds

`ring_transfer::stopped` proves that the first discrepancy with the original coded word retains its index and cause when the physical suffix after a reached public stop is removed. It also covers an earlier wrong byte that would cause the model to choose a different later stop. The charged comparisons use the entire retained public history needed by the full-byte rule. The ring does not introduce a stopping point at a hidden enqueue, and it discards no future item before a true stop unless the captured input itself has ended.

`ring_transfer::population` applies this result to a weighted finite population of qualified receipts. Both the schedule-ticket and payload-ticket counts from the stopped-reader application are exactly equal to their bounded-dispatch values. Physical votes equal the original passive FIFO votes, and the two acceptance inequalities use the same modeled word, generator, public rule and final Boolean test. This identity substitutes directly into the full two-arm application theorem's existing arm costs and one packet term. The checker compiles the exact finite-law and executable modules used by that application. Its pinned parent carries the full application replay. [Population theorem](transfer.rs) · [Original two-arm application bound](../stopped-reader-schedule-loss/README.md)

On the same receipt, dispatcher copy iterations equal `2R + Q`, where `R` counts returned bytes across **all** registered lanes on the consumed prefix and `Q` counts unread bytes in those lanes at that cut. Source-ticket input budgets that cover `R ≤ b` give `2b + K`, with `K` the sum of the actual addressable ring capacities. For a population of weight `A`, the weighted work sum is at most `A(2b + K)`. A final stop can leave positive `Q`. The implementation uses a representable `u128` work counter and requires sufficient scratch and queue space on reached operations only.

The work unit is one iteration of the dispatcher's commit or return copy loop. Original ciphertext generation, notice validation and dispatch overhead, allocator work, and any storage, copying or classification charged to the caller's observer retain separate costs. In particular, `Retained` allocates its output history. External generation or scheduling that responds to an observed stop still needs a faithful causal prefix realization on each positive source ticket.

A caller trying an operation with insufficient space can use `ring_capacity::try_one` on its addressed lane. A real `NoRoom` or `ShortOutput` return performs zero byte-copy iterations, preserves both the lane and caller scratch, and supplies an explicit resource outcome. A successful attempt has already consumed the notice. The ordinary qualified theorem needs no resource-failure allowance when all reached operations fit. A public fallback on other tickets can change acceptance by at most the weight of the failed tickets, provided the successful votes agree. Applying this bound requires a justified failure mass and the actual earlier observer state. [Capacity failure theorem](capacity.rs)

## Replay

```sh
. scripts/env.sh
python3 -B proof/stopped-ring-schedule/check.py --check
```

The fixture passes literal bytes from the archived proper TCP header cuts through concurrent addressed lanes. It runs the original stopped-reader simulator and classifier on the complete physical views and again on the bounded reader's actual emitted fragments. It compares first causes, native and coded votes, and the modeled publication. An independent FIFO tally checks notice counts, copies and unread bytes at each stop. The native TCP receipt supplies the archived read counts and peer-peek commitments. The injected cross-lane order and ticket weights are choices of this executable example.

| Maximum selected returns | Ticket weight | Weighted delivered bytes | Weighted unread bytes | Weighted ring copies | Schedule loss | Payload loss |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 31 | 0 | 0 | 0 | 0 | 0 |
| 1 | 31 | 61 | 93 | 215 | 3 | 2 |
| 9 | 31 | 143 | 31 | 317 | 14 | 7 |

At the one-return cutoff, some foreign bytes have already been committed but their later reads have not run. Charging twice the bytes delivered by that point would miss 93 weighted copy iterations. Separate controls force an actual full-ring rejection and an actual short output, then verify that a retry returns the original two bytes.
