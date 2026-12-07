# Cumulative work of the two-ready packet scheduler

On every finite execution prefix the incremental scheduler's admission scans can cost quadratic work, even when the worker has not started. The choice among ready replies has a much smaller bound. After D deliveries it has looked up at most D+1 public owners in total, regardless of the number of polls. Both results account for observations on the original #416 control path.

## Exact prefix accounting

Let R count accepted releases, F refused releases, I worker selections, S genuine stored returns, D deliveries and W waiting polls. Write O=1 when a member of a two-ready pair was delivered and its sibling is still owed, and 0 otherwise. A separate in-flight bit accounts for I−S. Every quantity below starts at zero on the new empty board.

| Source operation | Quantity on the reached prefix |
| --- | --- |
| Admission row-owner inspections | R(R−1)/2 plus the actual inspections on refused releases |
| Refused-release inspections | At most FR. An owner conflict stops on the first still-outstanding row for that owner. A complete scan visits all retained rows, including old delivered rows. |
| Management polls | I+D+W. An incomplete worker call can leave I=S+1. |
| Indexed owner reads for choices | Two when the current two-ready pair is first compared, zero on every other choice. Total reads + single deliveries = D+O, where a single delivery is outside a compared pair. |
| Retained vector appends | R slot appends and M=R+I+S+D management-mark appends. Waits and refusals append nothing. |
| Sum of lengths immediately before appends | R(R−1)/2 for slots and M(M−1)/2 for management marks. |

The D+1 bound can be attained at a cutoff immediately after the first reply in a pair. If no sibling is owed, at most D choice-owner reads have occurred. Polling a blocked worker 37 times can therefore increase W by 37 without reading another owner. A wait still costs a decision using fixed-size counters, comparisons and branches. A release checks each visited row's owner once and consults its state tag only when the owner matches. These admission checks are separate from access to the selected job or reply during dispatch and delivery.

`CostBoard::prefix_budget` proves the cumulative equalities and bounds. Its release, advance and finish methods maintain them on the same operation that mutates the original board and passes the actual job or stored reply. `ready-policy-cost` adds a per-operation integer for measured row inspections and uses ghost unbounded integers for the cumulative proof. Each reported machine count starts at zero and fits in usize. The sealed board starts empty; split execution retains the same worker and routes genuine completions back to their originating board. The owner's completion time or output size does not enter the scheduling decision.

## Source binding and copy costs

The checker pins the #416 two-ready policy and all its staged sources. It derives measured variants of ten original methods, including the admission loop, release, selection, store, delivery and incremental decision. A visit increments the count immediately before the original indexed owner access. A wrapper around the original vector push records the previous length. Erasing the hooks and restoring the unmeasured call names reproduces each frozen method body and its original proof statements and invariants. All original methods and the measured variants verify in the same strict crate. The compatibility implementation `ReadyPriority::select` can replay the full trace; these bounds apply to the incremental `ReadyBoard` path.

`relocated_bytes` covers any two sequences of physical old-element moves for which each push moves at most the prior number of elements. Under that allocator interface, multiplying the two prior-length sums by their respective element sizes gives a conservative upper bound on bytes of existing slot and mark storage moved. This worst-case allowance covers a relocation on every push. It does not establish Rust allocator growth, actual reallocation counts, heap allocation or deallocation time, movement of separately owned payload bytes, or platform copy throughput. The stored vector lengths and the source sums are unconditional within the checked model.

With representable vectors, constant-time indexed accesses and fixed-size management words, scheduling choices add O(I+D+W) word work. The admission loop adds O(R²+FR+R+F). Original queue slot updates, the charged oracle ports, genuine request/response processing, output framing and byte movement, the public driver, and allocator behavior have their own costs. A computational simulator needs legal resource bounds on all of them and a bound on external arrivals and polling. The historical fixtures supply neither elapsed execution cost nor a production probability.

## Replay and finite cases

```bash
source scripts/env.sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/ready-policy-cost/replay.py
```

Use `--source-root` for a separate full checkout and `--work` for scratch. The positive run verifies the complete crate with cheating disabled. Each semantic mutation must fail at the changed method for a proof obligation. Separate source-erasure controls add a gratuitous lookup and change the second lookup's owner.

The executable replays the two pinned honest profiles' common archived first-flight inputs through one worker and checks both source reply frames. The three-owner run measures successful and refused scans, reaches the odd-delivery credit, and drains with 12 retained marks. A held-worker fixture measures 37 polls at a finite blocked prefix and resumes the original worker. A final prefix admits 32 distinct public responder owners with no dispatch and attempts 17 duplicate admissions against the last row. It measures 496 successful and 544 refused row inspections. The last prefix tests the admission interface before any claim about whether the underlying packet scheduler will serve an individual handle.
