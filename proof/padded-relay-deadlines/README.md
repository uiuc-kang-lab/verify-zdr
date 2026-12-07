# What an ARM64 relay journal determines at a deadline

The collector brackets each returned socket call with two monotonic clock readings. Given a sequence of integer-nanosecond deadlines, the question is which ordered prefix of returned calls each deadline could contain. A zero-byte EOF remains an event. A return exactly at a deadline is included. Each worker issues its calls in order, and the brackets on that worker do not overlap except possibly at their endpoints. [Collector and observation boundary](../padded-successor-nitro/INTERRUPTION-COLLECTOR.md)

For one return bracketed by `[before, after]`, its first observable deadline can range from the first deadline at or after `before` through the first at or after `after`, inclusively. The index just beyond the final deadline means that none observed the return. For any choice in that range, the proof constructs one return time consistent with **all** the deadlines. It takes the later of the starting time and one nanosecond past the last excluded deadline, using the starting time alone if there was no excluded deadline. Nonoverlapping call brackets put these witnesses in program order, including for empty histories and deadlines after the last call. The executable binary search implements exactly these bounds. [Implementation and proof](deadlines.rs)

For two runs with the same ordered, tagged call results, a common history at all selected deadlines exists exactly when the two ranges intersect for every call. In a finite weighted pairing, the weight of pairs with a disjoint range lower-bounds the weight with differing observed histories. The weight of pairs allowing unequal indices upper-bounds it. The difference in accepting weights of any common Boolean test on these observations is at most the actual differing weight. Division by the positive total mass gives a probability statement. The lower bound concerns differing histories and need not be attained by a tester. The pairing, cut list, actual returns and their weights must come from the experiment.

## Recorded development sessions

The replay checked 123 TCP and VSOCK calls across three pairs of ARM64 workers. It retained the two workers’ clock origins, distinct socket roles, returned counts, frame positions and all six EOFs. It ran the verified search at every bracket boundary, the nanosecond before it, and every collector gate. In each pair, 117 of those 170 selected deadlines admitted multiple histories on at least one worker, and 34 admitted multiple histories on both. These counts use deliberately chosen deadlines and give no estimate of a deployment probability.

At the interrupted-outcome gate both relays had already received all 61,474 response bytes from their respective guests. The interrupted worker’s completed sends toward the client accounted for exactly 3, 4, or 61,473 bytes according to the case. The healthy worker’s sends accounted for zero response bytes at that gate. The final gate included the healthy client’s 36-byte framed receipt. The sender counts concern calls that returned to the parent. Client consumption, kernel progress within a call, and private delivery are different observations. [Hardware transcript audit](../padded-successor-nitro/interruption-audit.json) · [Deadline replay evidence](evidence.json)

The theorem characterizes the stated bracket model for each addressed stream. Additional causal constraints across workers, exact times, call starts, or private events can distinguish schedules with identical returned-call prefixes. The V2 theorem must retain such observations wherever the experiment exposes them and justify the joint law of both arms. [V2 joint comparison](../padded-session-routing/README.md)

Run the checker in the repository's pinned Linux verification environment with Python 3.11 or later.

```sh
source scripts/env.sh
python3 -B proof/padded-relay-deadlines/check.py > /tmp/relay-deadlines.json
cmp /tmp/relay-deadlines.json proof/padded-relay-deadlines/evidence.json
```
