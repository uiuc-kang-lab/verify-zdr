# Fixed workspace for the stopped stream simulator

The simulator can recover a returned public fragment by keeping only the unread bytes on its addressed connection and direction. Give each public lifetime and direction a preallocated lane and give the caller a scratch buffer large enough for the largest lane. A commit appends to the lane. A positive read copies bytes from its head to the caller and immediately makes those slots available again. The same program works for any representable bank and every admitted history whose backlogs fit. Total traffic over a connection’s lifetime can exceed its lane capacity. [Ring buffer](ring.rs) · [Dispatcher and source correspondence](bounded.rs)

At every reached call, `bounded::dispatch` directly indexes the lane by public lifetime and direction. On the original observer’s valid rows, it reconstructs the same read, preserves the caller’s unused output bytes and leaves other lanes intact. The source can stop with unread bytes, a pending read or a half-closed stream. Its read-only stopping rule still sees exactly the original second-flight observations. Provisioning starts from an empty bank or the state reached by replaying the actual public history. An under-sized lane or output buffer is an explicit failure with unchanged state. A deployment that can reach these failures needs an allowance for the affected trials. [Original stopped observer and qualification](../stopped-committed-reader/README.md)

## Cost at a stopping point

Each committed or consumed byte takes one iteration of its respective copy loop. If the admitted prefix consumed `R` bytes and still holds `Q` unread bytes across all registered lanes, the total is **2R + Q**. The proof also identifies this count with the length of the source relay’s byte journal. If those delivered reads fit the experiment’s input budget `b` and the lanes expose a total of `K` storage cells, the loop count is at most **2b + K**. A stop before the first read can have a positive `Q`. A budget on delivered input alone does not cover that work. Control-only operations perform constant dispatch and validation work. [Budget theorem](bounded.rs) · [Experiment budgets](../../assurance/security-experiment.md)

The implementation writes into the supplied byte storage and performs no heap allocation while processing a notice. Allow for lane metadata, the reusable output scratch, any backing capacity beyond the addressable lane lengths, construction and the caller’s retained public history. The bound is in source copy-loop iterations. A deployed time estimate needs operation costs, a bound on the number of notices, simulator provisioning and the cost of generating the original public wire. Queue ownership, the return schedule and the observation law keep their original premises.

## Replay

The checker compiles the bounded dispatcher together with its predecessor using strict Verus. A compiled comparison replays all 53 pairs of half-closed TCP prefix cases, checks the archived hashes of every preloaded prefix and consumes the actual per-connection syscall counts. Its interleaving of the two per-connection words is a test schedule. A second fixture forces repeated wraparound, short-output and full-buffer retries on four independent seven-byte lanes. The previous native run supplies the TCP observations. [Fixture](replay_cases.py) · [ARM64 TCP evidence](../committed-tcp-reader/README.md)

```sh
source scripts/env.sh
python3 -B proof/bounded-committed-reader/check.py --check
```
